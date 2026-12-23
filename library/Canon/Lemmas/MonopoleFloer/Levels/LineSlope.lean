/-
The functional of one time along monopoles on moving cylinders.
-/
import Canon.Lemmas.MonopoleFloer.Levels.MovingEquation
import Canon.Lemmas.MonopoleFloer.Levels.NearSlopes
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Equation
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The functional along moving cylinders

A monopole on a cylinder whose metric moves along a path of data is a path of pairs.  It follows the
gradients of the functionals, up to gauge transformations and a term which comes from the motion of
the frames.  So the derivative of the functional of one time along this path is a scalar product of
gradients.

## Main definition

* `FurtherProofs.MonopoleKnot.DataPath.rate`: the rates of the frames.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.IsLineSolution.timeDeriv_add`: monopoles on moving
  cylinders.
* `FurtherProofs.MonopoleKnot.DataPath.exists_norm_rateTerm_le`: the term which comes from the
  motion.
* `FurtherProofs.MonopoleKnot.DataPath.hasDerivAt_functional_transfer`: the functional.
-/

open scoped ContDiff Manifold Matrix Quaternion
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The derivative of a function along a path of pairs: if its gradient is orthogonal to the gauge
orbit, infinitesimal gauge transformations do not matter. -/
private theorem hasDerivAt_comp_of_add_orbitDirection {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] [CompactSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {u : (x : Y) → TangentSpace (𝓡 3) x}
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (SeibergWitten.direction he u))
    {f : MonopoleFloer.Field Y → ℝ} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hf : IsGradientOf e f q) (hq : IsSmoothMap q) {z : ℝ → MonopoleFloer.Field Y}
    (hz : IsSmoothFamily z) {t : ℝ} {c : Y → ℝ} (hc : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ c)
    (hq0 : fieldInner e (q (z t)) (orbitDirection he u (z t) c) = 0) {w : MonopoleFloer.Field Y}
    (hw : timeDeriv 1 z t + orbitDirection he u (z t) c = -w) :
    HasDerivAt (fun s => f (z s)) (-fieldInner e (q (z t)) w) t := by
  refine (hf.hasDerivAt_comp he hq hz t).congr_deriv ?_
  have h (z : ℝ → MonopoleFloer.Field Y) (hz : IsSmoothFamily z) : IsSmoothField (z t) :=
    ⟨hz.1.comp (contMDiff_const.prodMk contMDiff_id),
      hz.2.comp (contMDiff_const.prodMk contMDiff_id)⟩
  have h1 := fieldInner_add_right he (isSmoothField_apply hq (h z hz))
    (h _ (MonopoleFloer.isSmoothFamily_timeDeriv hz 1))
    (isSmoothField_orbitDirection (he := he) hc hdir (h z hz))
  rw [hw, hq0, add_zero] at h1
  rw [← h1, fieldInner, fieldInner, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, inner_neg_right, mul_neg,
    Finset.sum_neg_distrib, neg_add_rev]
  exact add_comm _ _

/-- The functional along a path of pairs: infinitesimal gauge transformations do not matter. -/
private theorem SliceDatum.hasDerivAt_functional_comp (D : SliceDatum)
    {z : ℝ → MonopoleFloer.Field D.Slice} (hz : IsSmoothFamily z) {t : ℝ} {c : D.Slice → ℝ}
    (hc : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ c) {w : MonopoleFloer.Field D.Slice}
    (hw : timeDeriv 1 z t + orbitDirection D.isLocalFrameOn D.field (z t) c = -w) :
    HasDerivAt (fun s => D.functional (z s)) (-fieldInner D.frame
      (gradient D.isLocalFrameOn D.field D.perturbation (z t)) w) t := by
  have hdir := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
    D.field_ne_zero
  exact hasDerivAt_comp_of_add_orbitDirection D.isLocalFrameOn hdir D.isGradientOf_functional
    (isSmoothMap_gradient hdir D.isTame.smooth) hz hc
      (fieldInner_gradient_orbitDirection hc D.contMDiff_field D.field_ne_zero D.isTame
        ⟨hz.1.comp (contMDiff_const.prodMk contMDiff_id),
          hz.2.comp (contMDiff_const.prodMk contMDiff_id)⟩) hw

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {P : DataPath Y}

/-- The rates of the frames at the time `t`, in terms of the frames at this time. -/
def rate (P : DataPath Y) (t : ℝ) (y : Y) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => deriv (fun s => frameMatrix (P.isLocalFrameOn t) (P.frame s) y i j) t

/-- The rates are smooth. -/
theorem contMDiff_rate (P : DataPath Y) (i j : Fin 3) :
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun q : ℝ × Y => P.rate q.1 q.2 i j := by
  have h1 : IsSmoothFamily fun r =>
      ((fun y => frameMatrix (P.isLocalFrameOn 0) (P.frame r) y i, 0) : MonopoleFloer.Field Y) :=
    ⟨contMDiff_pi_space.2 (P.contMDiff_frameMatrix 0 i), contMDiff_const⟩
  have h2 (k : Fin 3) (y : Y) : Differentiable ℝ fun r =>
      frameMatrix (P.isLocalFrameOn 0) (P.frame r) y i k :=
    ((P.contMDiff_frameMatrix 0 i k).comp
      (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp)
  have h3 (k : Fin 3) : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun q : ℝ × Y => deriv (fun r =>
      frameMatrix (P.isLocalFrameOn 0) (P.frame r) q.2 i k) q.1 := by
    refine (contMDiff_pi_space.1 (MonopoleFloer.isSmoothFamily_timeDeriv h1 1).1 k).congr
      fun q => ?_
    rw [timeDeriv_one]
    exact (congrFun (deriv_pi fun k => h2 k q.2 q.1) k).symm
  have h4 (k : Fin 3) : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun q : ℝ × Y =>
      frameMatrix (P.isLocalFrameOn q.1) (P.frame 0) q.2 k j := by
    refine (SeibergWitten.contMDiff_inv_frameMatrix_family (P.isLocalFrameOn 0) P.isLocalFrameOn
      (P.contMDiff_frameMatrix 0) k j).congr fun q => congrFun (congrFun ?_ k) j
    refine (Matrix.inv_eq_left_inv ?_).symm
    rw [P.frameMatrix_mul, SeibergWitten.frameMatrix_self]
  refine (contMDiff_finsetSum (t := Finset.univ) fun k _ => (h3 k).mul (h4 k)).congr fun q => ?_
  refine HasDerivAt.deriv ((HasDerivAt.fun_sum fun k _ =>
    (h2 k q.2 q.1).hasDerivAt.mul_const _).congr_of_eventuallyEq (.of_forall fun r => ?_))
  exact (congrFun (congrFun (P.frameMatrix_mul q.1 0 r q.2) i) j).symm

/-- The term which comes from the motion is smooth. -/
theorem contMDiff_rateTerm (P : DataPath Y) : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
    fun q : ℝ × Y => rateTerm (P.rate q.1 q.2) := by
  refine (contMDiff_finsetSum (t := Finset.univ) fun i _ => contMDiff_finsetSum (t := Finset.univ)
    fun j _ => (P.contMDiff_rate i j).smul (contMDiff_const (c := rateTerm (.single i j 1)))).congr
      fun q => ?_
  conv_lhs => rw [Matrix.matrix_eq_sum_single (P.rate q.1 q.2)]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Eq.trans ?_
    (map_smul rateTerm (P.rate q.1 q.2 i j) _)
  rw [Matrix.smul_single, smul_eq_mul, mul_one]

section Family

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The term which comes from the motion** is bounded by the speed. -/
theorem exists_norm_rateTerm_le (P : DataPath Y V) (t : V) : ∃ ρ > 0, ∃ C ≥ 0, ∀ {σ : ℝ → V}
    (hσ : ContDiff ℝ ∞ σ) {τ : ℝ}, ‖σ τ - t‖ ≤ ρ → ∀ y,
      ‖rateTerm ((P.comp hσ).rate τ y)‖ ≤ C * ‖deriv σ τ‖ := by
  let F (q : V × V) (y : Y) (i j : Fin 3) := frameMatrix (P.isLocalFrameOn q.2) (P.frame q.1) y i j
  have hF : ContMDiff (𝓘(ℝ, V × V).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) ∞
      fun p : (V × V) × Y => F p.1 p.2 := by
    have h1 {f : V × V → V} (hf : ContDiff ℝ ∞ f) : ContMDiff (𝓘(ℝ, V × V).prod (𝓡 3))
        (𝓘(ℝ, V).prod (𝓡 3)) ∞ fun p : (V × V) × Y => (f p.1, p.2) :=
      (hf.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    refine contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 fun j => ?_
    refine (contMDiff_finsetSum (t := Finset.univ) fun k _ => ((P.contMDiff_frameMatrix t i k).comp
      (h1 contDiff_fst)).mul ((SeibergWitten.contMDiff_inv_frameMatrix_family (P.isLocalFrameOn t)
        P.isLocalFrameOn (P.contMDiff_frameMatrix t) k j).comp (h1 contDiff_snd))).congr fun q => ?_
    have h2 : (frameMatrix (P.isLocalFrameOn t) (P.frame q.1.2) q.2)⁻¹ =
        frameMatrix (P.isLocalFrameOn q.1.2) (P.frame t) q.2 := by
      refine Matrix.inv_eq_left_inv ?_
      rw [P.frameMatrix_mul, SeibergWitten.frameMatrix_self]
    show frameMatrix (P.isLocalFrameOn q.1.2) (P.frame q.1.1) q.2 i j = _
    rw [← P.frameMatrix_mul q.1.2 t q.1.1, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => congrArg (_ * ·) (congrFun (congrFun h2.symm k) j)
  obtain ⟨K, U, hU, hK⟩ := exists_lipschitzOnWith_of_contMDiff hF (t, t)
  obtain ⟨A, B, hA, htA, hB, htB, hAB⟩ := mem_nhds_prod_iff'.1 hU
  obtain ⟨ρ, hρ, h1⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (Filter.inter_mem (hA.mem_nhds htA) (hB.mem_nhds htB))
  refine ⟨ρ, hρ, K * ∑ i, ∑ j, ‖rateTerm (.single i j 1)‖, by positivity,
    fun {σ} hσ {τ} hτ y => ?_⟩
  obtain ⟨h2, h3⟩ := h1 (mem_closedBall_iff_norm.2 hτ)
  have h4 (i j : Fin 3) : |(P.comp hσ).rate τ y i j| ≤ K * ‖deriv σ τ‖ := by
    let g (v : V) := F (v, σ τ) y i j
    have h5 : LipschitzOnWith K g A := .of_dist_le_mul fun v hv w hw => by
      refine ((dist_le_pi_dist _ _ j).trans ((dist_le_pi_dist _ _ i).trans
        ((hK y).dist_le_mul _ (hAB ⟨hv, h3⟩) _ (hAB ⟨hw, h3⟩)))).trans_eq ?_
      simp [Prod.dist_eq]
    have h6 : DifferentiableAt ℝ g (σ τ) := ((P.contMDiff_frameMatrix (σ τ) i j).comp
      (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp) _
    have h7 : (P.comp hσ).rate τ y i j = fderiv ℝ g (σ τ) (deriv σ τ) :=
      fderiv_comp_deriv τ h6 (hσ.differentiable (by simp) τ)
    rw [h7]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (norm_fderiv_le_of_lipschitzOn ℝ (hA.mem_nhds h2) h5) (norm_nonneg _))
  conv_lhs => rw [Matrix.matrix_eq_sum_single ((P.comp hσ).rate τ y)]
  simp only [map_sum]
  rw [mul_right_comm, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [Finset.mul_sum]
  refine norm_sum_le_of_le _ fun j _ => ?_
  rw [show Matrix.single i j ((P.comp hσ).rate τ y i j) =
    (P.comp hσ).rate τ y i j • Matrix.single i j 1 by rw [Matrix.smul_single, smul_eq_mul, mul_one],
    map_smul, norm_smul]
  exact mul_le_mul_of_nonneg_right (h4 i j) (norm_nonneg _)

variable {P : DataPath Y V} {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) (s t : V)
include hz

theorem isSmoothFamily_transfer : IsSmoothFamily fun r => P.transfer s t (z r) := by
  refine ⟨contMDiff_pi_space.2 fun i => contMDiff_finsetSum (t := Finset.univ)
    (f := fun j (p : ℝ × Y) => frameMatrix (P.isLocalFrameOn s) (P.frame t) p.2 i j *
      (z p.1).1 p.2 j) fun j _ => ContMDiff.mul ?_ (contMDiff_pi_space.1 hz.1 j), hz.2⟩
  exact (Manifold.contMDiff_frameMatrix (P.isLocalFrameOn s) (P.isLocalFrameOn t) i j).comp
    contMDiff_snd

theorem timeDeriv_transfer (r : ℝ) :
    timeDeriv 1 (fun r => P.transfer s t (z r)) r = P.transfer s t (timeDeriv 1 z r) := by
  rw [timeDeriv_one, timeDeriv_one]
  refine Prod.ext (funext fun y => ?_) rfl
  have h1 : DifferentiableAt ℝ (fun s => (z s).1 y) r :=
    (hz.1.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp) r
  exact ((Matrix.mulVecLin (frameMatrix (P.isLocalFrameOn s) (P.frame t)
    y)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r h1.hasDerivAt).deriv

omit hz
variable [ConnectedSpace Y]

/-- Infinitesimal gauge transformations at different times. -/
theorem transfer_orbitDirection (x : MonopoleFloer.Field Y) (c : Y → ℝ) :
    P.transfer s t (orbitDirection (P.isLocalFrameOn s) (P.datum s).field x c) =
      orbitDirection (P.isLocalFrameOn t) (P.datum t).field (P.transfer s t x) c := by
  refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
  · have h := frameDeriv_eq_sum_frameMatrix_smul (P.isLocalFrameOn s) (P.frame t) k c y
    simp only [transfer, orbitDirection, Matrix.mulVec, dotProduct, h, Finset.mul_sum, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  · simp only [transfer, orbitDirection, direction_datum]

end Family

variable [ConnectedSpace Y] (t : ℝ)

private theorem contMDiff_field (P : DataPath Y) (t : ℝ) :
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ fun y : Y =>
      (⟨y, ∑ k, P.direction y k • P.frame t k y⟩ : TangentBundle (𝓡 3) Y) :=
  (P.datum t).contMDiff_field

private theorem field_ne_zero (P : DataPath Y) (t : ℝ) (y : Y) :
    ∑ k, P.direction y k • P.frame t k y ≠ 0 := (P.datum t).field_ne_zero y

/-- The pair on the cylinder of a function and a path of pairs, in the frame at the time `t`. -/
private abbrev pathAt (P : DataPath Y) (t : ℝ) (c : ℝ → Y → ℝ) (z : ℝ → MonopoleFloer.Field Y) :
    ℝ × Y → PairSpace :=
  toPath (P.isLocalFrameOn t) (P.contMDiff_field t) (P.field_ne_zero t) c z

/-- The component in the direction of the line of a pair `v` on the moving cylinder. -/
def height (P : DataPath Y) (v : ℝ × Y → PairSpace) : ℝ → Y → ℝ :=
  ((P.datum 0).pathEquiv.symm v).1

variable {v : ℝ × Y → PairSpace}

private theorem pathAt_slice : P.pathAt t (P.height v) (P.slice v) = v :=
  (congrFun (congrArg DFunLike.coe (pathEquiv_datum (P := P) (Q := P) rfl 0 t)) _).symm.trans
    ((P.datum 0).pathEquiv.apply_symm_apply v)

private theorem stretchPair_pathAt (c : ℝ → Y → ℝ) (z : ℝ → MonopoleFloer.Field Y) :
    stretchPair (P.stretchAt t) (P.pathAt t c fun s => P.transfer s t (z s)) = P.pathAt t c z := by
  refine (stretchPair_toPath (P.isLocalFrameOn t) (P.contMDiff_field t) (P.field_ne_zero t)
    (A := fun s y => frameMatrix (P.isLocalFrameOn t) (P.frame s) y) (fun _ => rfl) _ _).trans ?_
  refine congrArg (P.pathAt t c) (funext fun s => ?_)
  exact (transfer_transfer (P := P) (r := s) (s := t) (t := s)).trans transfer_self

section Smooth

variable (hv : P.lineSpinors.pairs.IsSmooth v)
include hv

/-- A smooth pair on the moving cylinder is a smooth path. -/
theorem contMDiff_slice : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) ∞
    fun p : ℝ × Y => (P.height v p.1 p.2, (P.slice v p.1).1 p.2, (P.slice v p.1).2 p.2) := by
  have h1 : P.lineSpinors.pairs.IsSmooth (P.pathAt 0 (P.height v) (P.slice v)) := by
    rwa [pathAt_slice]
  exact (isSmooth_toPath (P.isLocalFrameOn 0) (P.contMDiff_field 0) (P.field_ne_zero 0)).1
    (SpincBundle.isSmooth_pairs_stretch.1 h1)

private theorem isSmooth_pathAt :
    (cylinderSpinors (P.isLocalFrameOn t) (P.contMDiff_field t) (P.field_ne_zero t)).pairs.IsSmooth
      (P.pathAt t (P.height v) fun s => P.transfer s t (P.slice v s)) := by
  refine SpincBundle.isSmooth_of_stretchPair (G := P.stretchAt t) ?_
  rw [stretchPair_pathAt]
  exact (isSmooth_toPath (P.isLocalFrameOn t) (P.contMDiff_field t) (P.field_ne_zero t)).2
    (contMDiff_slice hv)

/-- The equations in the frame at the time `t`. -/
private theorem theory_equation_lineSpinors (q : ℝ × Y) :
    P.lineSpinors.theory.equation 1 v q = ((cylinderSpinors (P.isLocalFrameOn t)
      (P.contMDiff_field t) (P.field_ne_zero t)).stretch (P.stretchAt t)).equation v q := by
  refine (P.lineSpinors.theory_equation_eq hv (.of_forall fun _ => rfl)).trans ?_
  have h1 := (isIdentification_stretch_stretch (P.isLocalFrameOn 0) (P.isLocalFrameOn t)
    (P.contMDiff_field 0) (P.field_ne_zero 0) (P.contMDiff_field t) (P.field_ne_zero t)
    (funext fun y => (direction_datum (P := P) t y).trans (direction_datum (P := P) 0 y).symm)
    (G := P.stretchAt 0) (G' := P.stretchAt t) isOpen_univ fun p _ i =>
      (P.frame_stretchAt t i p).trans (P.frame_stretchAt 0 i p).symm).1
  exact (SpincBundle.equation_comp h1 (mem_univ q) (hv.isDiffAt q)).symm

end Smooth

namespace IsLineSolution

variable {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hv : P.IsLineSolution p v)
include hv

/-- The slices of a monopole in the frames at one time are a smooth path. -/
theorem isSmoothFamily_slice : IsSmoothFamily fun s => P.transfer s t (P.slice v s) := by
  have h := (isSmooth_toPath (P.isLocalFrameOn t) (P.contMDiff_field t) (P.field_ne_zero t)).1
    (isSmooth_pathAt t hv.isField.1)
  exact ⟨(contDiff_fst.comp contDiff_snd).comp_contMDiff h,
    (contDiff_snd.comp contDiff_snd).comp_contMDiff h⟩

theorem contMDiff_height : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (P.height v t) :=
  (contDiff_fst.comp_contMDiff (contMDiff_slice hv.isField.1)).comp
    (contMDiff_const.prodMk contMDiff_id)

theorem isSmoothField_slice : IsSmoothField (P.slice v t) := by
  have h := contMDiff_slice hv.isField.1
  have h' : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : Y => (t, y) :=
    contMDiff_const.prodMk contMDiff_id
  exact ⟨((contDiff_fst.comp contDiff_snd).comp_contMDiff h).comp h',
    ((contDiff_snd.comp contDiff_snd).comp_contMDiff h).comp h'⟩

/-- **Monopoles on moving cylinders** follow the gradient, up to an infinitesimal gauge
transformation and a term which comes from the motion. -/
theorem timeDeriv_add : timeDeriv 1 (fun s => P.transfer s t (P.slice v s)) t +
    P.slope t (P.slice v t) (p t (P.slice v t)) +
      orbitDirection (P.isLocalFrameOn t) (P.datum t).field (P.slice v t) (P.height v t) =
        (0, fun y => rateTerm (P.rate t y) * (P.slice v t).2 y) := by
  refine timeDeriv_add_of_equation_stretch (P.isLocalFrameOn t) (P.contMDiff_field t)
    (P.field_ne_zero t) (G := P.stretchAt t) (t := t) (w := p t (P.slice v t))
    (A := fun s y => frameMatrix (P.isLocalFrameOn t) (P.frame s) y) (fun _ => rfl)
    (P.contMDiff_frameMatrix t) (SeibergWitten.frameMatrix_self (P.isLocalFrameOn t))
    (isSmooth_pathAt t hv.isField.1) ((stretchPair_pathAt t _ _).trans (pathAt_slice t))
    transfer_self fun y => ?_
  have h2 := hv.equation_eq_zero (t, y)
  rw [theory_equation_lineSpinors t hv.isField.1] at h2
  have h3 := congrFun (congrFun (congrArg DFunLike.coe (pathEquiv_datum (P := P) (Q := P) rfl t 0))
    (0, fun τ => p τ (P.slice v τ))) (t, y)
  exact (congrArg (_ + ·) h3).trans h2

/-- The values of the perturbation are smooth. -/
theorem isSmoothField_perturbation : IsSmoothField (p t (P.slice v t)) := by
  have hx := hv.isSmoothField_slice t
  have h1 := hv.timeDeriv_add t
  rw [← zero_add (p t _), slope_add] at h1
  have h2 {a b c r w : MonopoleFloer.Field Y} (h : a + (b + w) + c = r) (ha : IsSmoothField a)
      (hb : IsSmoothField b) (hc : IsSmoothField c) (hr : IsSmoothField r) : IsSmoothField w := by
    have h3 : w = r - (a + b + c) := by
      rw [← h]
      abel
    exact h3 ▸ ⟨hr.1.sub ((ha.1.add hb.1).add hc.1), hr.2.sub ((ha.2.add hb.2).add hc.2)⟩
  have hy : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : Y => (t, y) :=
    contMDiff_const.prodMk contMDiff_id
  have ha := MonopoleFloer.isSmoothFamily_timeDeriv (hv.isSmoothFamily_slice t) 1
  have hb : IsSmoothField (P.slope t (P.slice v t) 0) :=
    P.isSmoothField_slope t hx ⟨contMDiff_const, contMDiff_const⟩
  have hc : IsSmoothField (orbitDirection (P.isLocalFrameOn t) (P.datum t).field (P.slice v t)
      (P.height v t)) :=
    isSmoothField_orbitDirection (hv.contMDiff_height t) (SeibergWitten.contMDiff_direction
      (P.isLocalFrameOn t) (P.datum t).field (P.datum t).contMDiff_field
        (P.datum t).field_ne_zero) hx
  have ha1 := ha.1.comp hy
  have ha2 := ha.2.comp hy
  have hd := contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (P.contMDiff_rateTerm.comp hy) hx.2
  exact h2 h1 ⟨ha1, ha2⟩ hb hc ⟨contMDiff_const, hd⟩

end IsLineSolution

/-- **The functional of the time `t`** along monopoles on moving cylinders. -/
theorem hasDerivAt_functional_transfer {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : DataPath Y V} {σ : ℝ → V} (hσ : ContDiff ℝ ∞ σ) {p v}
    (hv : (P.comp hσ).IsLineSolution p v) (t : V) (τ : ℝ) :
    let x := (P.comp hσ).slice v
    HasDerivAt (fun τ => (P.datum t).functional (P.transfer (σ τ) t (x τ)))
      (-fieldInner (P.datum t).frame (P.slope t (P.transfer (σ τ) t (x τ)) (P.form t, 0))
        (P.transfer (σ τ) t (P.slope (σ τ) (x τ) (p τ (x τ))) +
          (0, fun y => -rateTerm ((P.comp hσ).rate τ y) * (x τ).2 y))) τ := by
  intro x
  let z : ℝ → MonopoleFloer.Field Y := fun s => (P.comp hσ).transfer s τ (x s)
  have hz : IsSmoothFamily z := hv.isSmoothFamily_slice τ
  have hzτ : z τ = x τ := transfer_self
  have h1 (s : ℝ) : P.transfer (σ s) t (x s) = P.transfer (σ τ) t (z s) :=
    (transfer_transfer (P := P) (r := σ s) (s := σ τ) (t := t)).symm
  have h2 : timeDeriv 1 z τ + P.slope (σ τ) (x τ) (p τ (x τ)) + orbitDirection
      (P.isLocalFrameOn (σ τ)) (P.datum (σ τ)).field (x τ) ((P.comp hσ).height v τ) =
        (0, fun y => rateTerm ((P.comp hσ).rate τ y) * (x τ).2 y) := hv.timeDeriv_add τ
  have h3 : timeDeriv 1 (fun r => P.transfer (σ τ) t (z r)) τ + orbitDirection (P.isLocalFrameOn t)
      (P.datum t).field (P.transfer (σ τ) t (z τ)) ((P.comp hσ).height v τ) =
        -(P.transfer (σ τ) t (P.slope (σ τ) (x τ) (p τ (x τ))) +
          (0, fun y => -rateTerm ((P.comp hσ).rate τ y) * (x τ).2 y)) := by
    have h4 := congrArg (P.transfer (σ τ) t) h2
    rw [transfer_add, transfer_add, transfer_orbitDirection] at h4
    rw [timeDeriv_transfer hz, hzτ]
    have h5 {a b c r r' : MonopoleFloer.Field Y} (h : a + b + c = r) (h' : r + r' = 0) :
        a + c = -(b + r') := by
      rw [eq_neg_iff_add_eq_zero, ← h', ← h]
      abel
    refine h5 h4 (Prod.ext (funext fun y => ?_) (funext fun y => ?_))
    · show _ *ᵥ (0 : Fin 3 → ℝ) + (0 : Fin 3 → ℝ) = 0
      rw [Matrix.mulVec_zero, add_zero]
    · show rateTerm ((P.comp hσ).rate τ y) * (x τ).2 y +
        -rateTerm ((P.comp hσ).rate τ y) * (x τ).2 y = 0
      rw [neg_mul, add_neg_cancel]
  have h4 := (P.datum t).hasDerivAt_functional_comp
    (isSmoothFamily_transfer (P := P) hz (σ τ) t) (t := τ) (hv.contMDiff_height τ) h3
  simp only [h1]
  exact h4

end DataPath

end FurtherProofs.MonopoleKnot
