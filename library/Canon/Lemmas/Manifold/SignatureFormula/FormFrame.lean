/-
Dirac frame data acting on the coefficients of forms.
-/
import Canon.Lemmas.Manifold.HodgeDecomposition.FrameConnection
import Canon.Lemmas.Manifold.SignatureFormula.ImmersedFrame
import Canon.Lemmas.Riemannian.Weitzenbock.Frame

/-!
# The Dirac frame data of forms

In an orthonormal frame of an immersed open set of `ℝⁿ` the Levi-Civita connection acts on the
coefficients of forms by minus the derivation of its connection form, and the frame by Clifford
multiplication.  These are Dirac frame data, and their curvature on forms is minus the derivation of
the curvature of the frame.

## Main definitions

* `Supplements.formFrame`: the frame data.
* `Supplements.curvatureMap`: the curvature of the frame.

## Main results

* `Supplements.IsImmersedFrame.isDiracFrame`: they satisfy the conditions.
* `Supplements.IsImmersedFrame.spinCurvature_eq`: the curvature on forms.
-/

open Set FormCoeff Riemannian.Weitzenbock
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Supplements

variable {n : ℕ}

/-- Clifford multiplication of forms satisfies the Clifford relations. -/
theorem isClifford_clifford : IsClifford (clifford : Fin n → Coeff n →L[ℝ] Coeff n) := fun a b =>
  ContinuousLinearMap.ext fun v => ext_inner_left ℝ fun u => by
    have h := inner_clifford_add_inner a b u v
    rw [inner_clifford_left, inner_clifford_left] at h
    simp only [add_apply, mul_apply_eq_comp, inner_add_right, smul_apply,
      one_apply_eq_self, real_inner_smul_right]
    split_ifs at h ⊢ <;> linarith

/-- The derivation of a map, as a linear function of the map. -/
def derivationMap : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
    (Coeff n →L[ℝ] Coeff n) :=
  LinearMap.toContinuousLinearMap
    { toFun := derivation
      map_add' := fun A B => ContinuousLinearMap.ext fun u => by
        simp only [derivation_apply, add_apply, PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r A => ContinuousLinearMap.ext fun u => by
        simp only [derivation_apply, smul_apply, PiLp.smul_apply, smul_eq_mul, mul_smul,
          Finset.smul_sum, RingHom.id_apply] }

/-- The value of `derivationMap`. -/
theorem derivationMap_apply (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    derivationMap A = derivation A :=
  rfl

/-- The coordinates of a composite of two maps. -/
theorem mul_apply_basis (X Y : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (k m : Fin n) :
    (X * Y) (stdBasis n k) m = ∑ l, Y (stdBasis n k) l * X (stdBasis n l) m := by
  show X (Y (stdBasis n k)) m = _
  conv_lhs => rw [← (stdBasis n).sum_repr (Y (stdBasis n k))]
  simp [map_sum]

/-- **Derivations reverse commutators.** -/
theorem derivation_mul_sub (A B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    derivation A * derivation B - derivation B * derivation A = -derivation (A * B - B * A) := by
  refine ContinuousLinearMap.ext fun u => ?_
  have h1 : derivation A (derivation B u) = derivation B (derivation A u) +
      ∑ k, ∑ l, B (stdBasis n k) l • (∑ m, A (stdBasis n m) k • wedge m (contraction l u) -
        ∑ m, A (stdBasis n l) m • wedge k (contraction m u)) := by
    rw [derivation_apply B, derivation_apply B]
    simp only [map_sum, map_smul, derivation_wedge, derivation_contraction, map_sub,
      ← Finset.sum_add_distrib, ← smul_add]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => congrArg _ ?_
    abel
  have h2 : ∀ X Y : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      derivation (X * Y) u = ∑ k, ∑ m, ∑ l, (Y (stdBasis n k) l * X (stdBasis n l) m) •
        wedge k (contraction m u) := fun X Y => by
    simp only [derivation_apply, mul_apply_basis, Finset.sum_smul]
  have h3 : derivation (A * B - B * A) = derivation (A * B) - derivation (B * A) :=
    map_sub derivationMap _ _
  show derivation A (derivation B u) - derivation B (derivation A u) = _
  rw [h1, add_sub_cancel_left, h3, neg_sub]
  refine Eq.trans ?_ (congrArg₂ (· - ·) (h2 B A) (h2 A B)).symm
  simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
  congr 1
  · rw [Finset.sum_congr rfl fun k _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]
  · exact Finset.sum_congr rfl fun k _ => Finset.sum_comm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The frame data of forms** for the frames `P` of the open set `U` immersed by `φ`. -/
def formFrame (φ : EuclideanSpace ℝ (Fin n) → F)
    (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) :
    DiracFrame (Fin n) (EuclideanSpace ℝ (Fin n)) (Coeff n) where
  domain := U
  vec a z := P z (stdBasis n a)
  coeff a b c z := frameConnection φ P z (P z (stdBasis n a)) (stdBasis n b) c
  cliff a _ := clifford a
  conn a z := -derivation (frameConnection φ P z (P z (stdBasis n a)))

/-- The curvature of the frames `P` of an immersed open set in two of their directions. -/
def frameCurvature (φ : EuclideanSpace ℝ (Fin n) → F)
    (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (a b : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  Manifold.localCurvature (frameConnection φ P) univ z (P z (stdBasis n a)) (P z (stdBasis n b))

variable {φ : EuclideanSpace ℝ (Fin n) → F}
  {P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
  {U : Set (EuclideanSpace ℝ (Fin n))} (h : IsImmersedFrame φ P U)
include h

namespace IsImmersedFrame

/-- The connection form is skew in coordinates. -/
theorem frameConnection_skew {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ U)
    (v : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    frameConnection φ P z v (stdBasis n i) j = -frameConnection φ P z v (stdBasis n j) i := by
  have hb : ∀ (w : EuclideanSpace ℝ (Fin n)) (k : Fin n), ⟪w, stdBasis n k⟫ = w k := fun w k => by
    simp [EuclideanSpace.inner_single_right]
  rw [← hb, ← hb, h.inner_frameConnection_left hz, real_inner_comm]

/-- The fields of the frame are smooth. -/
theorem contDiffOn_vec (a : Fin n) : ContDiffOn ℝ ∞ ((formFrame φ P U).vec a) U :=
  h.contDiffOn_frame.clm_apply contDiffOn_const

/-- The connection form along the frame is smooth. -/
theorem contDiffOn_connection (a : Fin n) :
    ContDiffOn ℝ ∞ (fun z => frameConnection φ P z (P z (stdBasis n a))) U :=
  h.contDiffOn_frameConnection.clm_apply (h.contDiffOn_vec a)

/-- The coefficients of the connection are smooth. -/
theorem contDiffOn_coeff (a b c : Fin n) : ContDiffOn ℝ ∞ ((formFrame φ P U).coeff a b c) U :=
  (EuclideanSpace.proj (𝕜 := ℝ) c).contDiff.comp_contDiffOn
    ((h.contDiffOn_connection a).clm_apply contDiffOn_const)

/-- The connection on forms is smooth. -/
theorem contDiffOn_conn (a : Fin n) : ContDiffOn ℝ ∞ ((formFrame φ P U).conn a) U :=
  (derivationMap.contDiff.comp_contDiffOn (h.contDiffOn_connection a)).neg

/-- **The data of forms are Dirac frame data.** -/
theorem isDiracFrame : IsDiracFrame (formFrame φ P U) where
  isOpen := h.isOpen
  contDiffOn_vec a := (h.contDiffOn_vec a).of_le (WithTop.coe_le_coe.mpr le_top)
  contDiffOn_coeff a b c := (h.contDiffOn_coeff a b c).of_le (WithTop.coe_le_coe.mpr le_top)
  contDiffOn_conn a := (h.contDiffOn_conn a).of_le (WithTop.coe_le_coe.mpr le_top)
  contDiffOn_cliff _ := contDiffOn_const
  independent z hz := by
    have hi : Function.Injective (P z : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :=
      LinearMap.injective_iff_surjective.2 (h.surjective_frame hz)
    exact (stdBasis n).linearIndependent.map' _ (LinearMap.ker_eq_bot.2 hi)
  coeff_skew a b c z hz := h.frameConnection_skew hz _ b c
  torsion_free a b z hz := by
    have hP := ((h.contDiffOn_frame.contDiffAt (h.isOpen.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt
    have hv : ∀ a v, fderiv ℝ (fun y => P y (stdBasis n a)) z v = fderiv ℝ P z v (stdBasis n a) :=
      fun a v => by
        rw [(hP.clm_apply (hasFDerivAt_const (stdBasis n a) z)).fderiv]
        simp
    refine ((congrArg₂ (· - ·) (hv b _) (hv a _)).trans (h.torsion_free hz _ _).symm).trans ?_
    set w := frameConnection φ P z (P z (stdBasis n a)) (stdBasis n b) -
      frameConnection φ P z (P z (stdBasis n b)) (stdBasis n a) with hw
    conv_lhs => rw [← (stdBasis n).sum_repr w]
    simp only [map_sum, map_smul]
    rfl
  clifford _ _ := isClifford_clifford
  conn_skew a z hz u v := by
    show ⟪(-derivation _) u, v⟫ = -⟪u, (-derivation _) v⟫
    rw [neg_apply, neg_apply, inner_neg_left, inner_neg_right,
      inner_derivation_left fun i j => h.frameConnection_skew hz _ i j]
  compatible a b z hz := by
    have hs := h.frameConnection_skew hz (P z (stdBasis n a))
    have h0 : (formFrame φ P U).dv a ((formFrame φ P U).cliff b) z = 0 := by
      show fderiv ℝ (fun _ => clifford b) z _ = 0
      simp
    rw [h0, zero_add]
    refine ContinuousLinearMap.ext fun u => ?_
    show -derivation _ (clifford b u) - clifford b (-derivation _ u) = _
    rw [derivation_clifford hs, map_neg]
    simp only [hs _ b, _root_.sum_apply, smul_apply]
    simp [formFrame]

/-- The derivative of the connection form along a field of the frame. -/
theorem hasFDerivAt_connection {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ U) (b : Fin n) :
    HasFDerivAt (fun y => frameConnection φ P y (P y (stdBasis n b)))
      (fderiv ℝ (fun y => frameConnection φ P y (P y (stdBasis n b))) z) z :=
  (((h.contDiffOn_connection b).contDiffAt (h.isOpen.mem_nhds hz)).differentiableAt
    (by simp)).hasFDerivAt

/-- **The curvature of the frame** in terms of the connection form along its fields. -/
theorem frameCurvature_eq {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ U) (a b : Fin n) :
    frameCurvature φ P a b z =
      fderiv ℝ (fun y => frameConnection φ P y (P y (stdBasis n b))) z (P z (stdBasis n a)) -
        fderiv ℝ (fun y => frameConnection φ P y (P y (stdBasis n a))) z (P z (stdBasis n b)) +
        frameConnection φ P z (P z (stdBasis n a)) * frameConnection φ P z (P z (stdBasis n b)) -
        frameConnection φ P z (P z (stdBasis n b)) * frameConnection φ P z (P z (stdBasis n a)) -
        ∑ c, (formFrame φ P U).structFun a b c z • frameConnection φ P z (P z (stdBasis n c)) := by
  have hω := ((h.contDiffOn_frameConnection.contDiffAt (h.isOpen.mem_nhds hz)).differentiableAt
    (by simp)).hasFDerivAt
  have hv : ∀ b, HasFDerivAt (fun y => P y (stdBasis n b))
      (fderiv ℝ (fun y => P y (stdBasis n b)) z) z := fun b =>
    (((h.contDiffOn_vec b).contDiffAt (h.isOpen.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt
  have hd : ∀ b v, fderiv ℝ (fun y => frameConnection φ P y (P y (stdBasis n b))) z v =
      fderiv ℝ (frameConnection φ P) z v (P z (stdBasis n b)) +
        frameConnection φ P z (fderiv ℝ (fun y => P y (stdBasis n b)) z v) := fun b v => by
    rw [(hω.clm_apply (hv b)).fderiv]
    simp [add_comm]
  have ht : frameConnection φ P z (fderiv ℝ (fun y => P y (stdBasis n b)) z (P z (stdBasis n a))) -
      frameConnection φ P z (fderiv ℝ (fun y => P y (stdBasis n a)) z (P z (stdBasis n b))) =
        ∑ c, (formFrame φ P U).structFun a b c z •
          frameConnection φ P z (P z (stdBasis n c)) := by
    rw [← map_sub]
    refine (congrArg (frameConnection φ P z) (h.isDiracFrame.torsion_free a b z hz)).trans ?_
    simp only [map_sum, map_smul]
    rfl
  rw [frameCurvature, Manifold.localCurvature, fderivWithin_univ, hd, hd, ← ht]
  abel

/-- **The curvature coefficients of the data** are those of the frame. -/
theorem riemann_eq {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ U) (a b c d : Fin n) :
    (formFrame φ P U).riemann a b c d z = frameCurvature φ P a b z (stdBasis n c) d := by
  have hd : ∀ a b, (formFrame φ P U).dv a ((formFrame φ P U).coeff b c d) z =
      fderiv ℝ (fun y => frameConnection φ P y (P y (stdBasis n b))) z (P z (stdBasis n a))
        (stdBasis n c) d := fun a b => by
    have e := (EuclideanSpace.proj (𝕜 := ℝ) d).hasFDerivAt.comp z
      ((h.hasFDerivAt_connection hz b).clm_apply (hasFDerivAt_const (stdBasis n c) z))
    refine (congrArg (fun K => K (P z (stdBasis n a))) e.fderiv).trans ?_
    simp
  rw [DiracFrame.riemann, hd, hd, h.frameCurvature_eq hz]
  simp only [sub_apply, add_apply, PiLp.sub_apply, PiLp.add_apply, mul_apply_basis,
    _root_.sum_apply, smul_apply, Finset.sum_sub_distrib, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply, smul_eq_mul]
  simp only [formFrame]
  ring

/-- **The curvature on forms** is minus the derivation of the curvature of the frame. -/
theorem spinCurvature_eq {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ U) (a b : Fin n) :
    (formFrame φ P U).spinCurvature a b z = -derivation (frameCurvature φ P a b z) := by
  have hd : ∀ a b, (formFrame φ P U).dv a ((formFrame φ P U).conn b) z = -derivation
      (fderiv ℝ (fun y => frameConnection φ P y (P y (stdBasis n b))) z (P z (stdBasis n a))) :=
    fun a b => congrArg (fun K => K (P z (stdBasis n a)))
      (derivationMap.hasFDerivAt.comp z (h.hasFDerivAt_connection hz b)).neg.fderiv
  have hm := derivation_mul_sub (frameConnection φ P z (P z (stdBasis n a)))
    (frameConnection φ P z (P z (stdBasis n b)))
  rw [h.frameCurvature_eq hz, DiracFrame.spinCurvature, hd, hd]
  simp only [← derivationMap_apply, map_sub, map_add, map_sum, map_smul] at hm ⊢
  simp only [formFrame, ← derivationMap_apply, neg_mul_neg, smul_neg, Finset.sum_neg_distrib]
  rw [← sub_eq_zero] at hm ⊢
  rw [← hm]
  abel

end IsImmersedFrame

end Supplements
