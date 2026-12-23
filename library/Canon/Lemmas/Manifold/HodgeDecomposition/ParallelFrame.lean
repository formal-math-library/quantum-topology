/-
Positive orthonormal frames parallel at one point, and the Hodge-de Rham operator read in them.
-/
import Canon.Lemmas.Manifold.HodgeDecomposition.Operator
import Canon.Lemmas.Manifold.LeviCivita
import Canon.Lemmas.Riemannian.Weitzenbock.SkewExp

/-!
# Frames parallel at a point

At any point of an oriented Riemannian manifold there is a smooth positive orthonormal frame,
read in the chart at the point, whose covariant derivative vanishes at the point. In such a frame
the exterior derivative and the sum of it with the codifferential have no term of order zero at
the point: they are the wedge and the Clifford multiplication applied to the derivatives of the
coefficients along the frame.

## Main definitions

* `Manifold.chartFrameMap c F z`: a frame given in the coordinates, as a map to the tangent space.
* `Manifold.frameReading c F s z`: the coefficients of forms in such a frame.

## Main results

* `FormCoeff.sum_wedge_fderiv_pull`: pullbacks of constant forms along a symmetric derivative are
  closed at the point.
* `Manifold.exists_parallelFrame`: the frame parallel at the point exists.
* `Manifold.pointCoeff_totalD_parallel`: the exterior derivative at the point.
* `Manifold.pointCoeff_totalOperator_parallel`: the derivative plus the codifferential there.
-/

open Module Set Filter
open scoped Manifold ContDiff Topology Bundle RealInnerProductSpace

noncomputable section

namespace FormCoeff

variable {n : ℕ}

/-- A symmetric combination of products of two wedges is zero. -/
theorem sum_wedge_wedge_eq_zero {B : Fin n → Fin n → ℝ} (hB : ∀ i k, B i k = B k i)
    (u : Coeff n) : ∑ i, ∑ k, B i k • wedge i (wedge k u) = 0 := by
  set T := ∑ i, ∑ k, B i k • wedge i (wedge k u)
  have h : T = -T := by
    simp only [T, ← Finset.sum_neg_distrib]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hB k i, eq_neg_of_add_eq_zero_left (wedge_wedge_add k i u), smul_neg]
  refine PiLp.ext fun S => ?_
  have := congrArg (fun w : Coeff n => w S) h
  simp only [PiLp.neg_apply, PiLp.zero_apply] at this ⊢
  linarith

/-- Wedging with the derivative of a pullback gives zero when the derivative of the linear map
is symmetric, as it is for the derivative of a map. -/
theorem sum_wedge_fderiv_pull {X : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n)} (hX : DifferentiableAt ℝ X z)
    (hsymm : ∀ v w, fderiv ℝ X z v w = fderiv ℝ X z w v) (v : Coeff n) :
    ∑ i, wedge i (fderiv ℝ (fun y => pull (X y) v) z (stdBasis n i)) = 0 := by
  have hP : ∀ u : Coeff n, DifferentiableAt ℝ (fun y => pull (X y) u) z := fun u =>
    (((contDiff_pull (n := n)).differentiable (by simp)).differentiableAt.comp z hX).clm_apply
      (differentiableAt_const u)
  have key : ∀ S : Finset (Fin n),
      ∑ i, wedge i (fderiv ℝ (fun y => pull (X y) (algCoeff (monomial S))) z (stdBasis n i)) =
        0 := by
    intro S
    induction S using Finset.induction_on_min with
    | empty =>
      have h : (fun y => pull (X y) (algCoeff (monomial (∅ : Finset (Fin n))))) =
          fun _ => algCoeff (1 : FormAlgebra n) := funext fun y => by
        show algCoeff (ExteriorAlgebra.map (X y).toLinearMap.dualMap
          (ofCoeff (algCoeff (monomial ∅)))) = _
        rw [ofCoeff_algCoeff, monomial_empty, map_one]
      simp [h]
    | insert a S h ih =>
      set w : Coeff n := algCoeff (monomial S)
      set e := stdBasis n
      have hins : algCoeff (monomial (insert a S)) = wedge a w := by
        rw [monomial_insert h, algCoeff_covector_mul]
      have hg : ∀ k, HasFDerivAt (fun y => X y (e k) a)
          ((EuclideanSpace.proj a).comp ((ContinuousLinearMap.apply ℝ
            (EuclideanSpace ℝ (Fin n)) (e k)).comp (fderiv ℝ X z))) z := fun k =>
        (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp z
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) (e k)).hasFDerivAt.comp z
            hX.hasFDerivAt)
      have hh : ∀ k, HasFDerivAt (fun y => wedge k (pull (X y) w))
          ((wedge k).comp (fderiv ℝ (fun y => pull (X y) w) z)) z := fun k =>
        (wedge k).hasFDerivAt.comp z (hP w).hasFDerivAt
      have hd : HasFDerivAt (fun y => ∑ k, X y (e k) a • wedge k (pull (X y) w)) _ z :=
        HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) fun k _ => (hg k).smul (hh k)
      have hfun : (fun y => pull (X y) (algCoeff (monomial (insert a S)))) =
          fun y => ∑ k, X y (e k) a • wedge k (pull (X y) w) := by
        funext y
        rw [hins, pull_wedge]
      have hv : ∀ i, fderiv ℝ (fun y => pull (X y) (algCoeff (monomial (insert a S)))) z (e i) =
          ∑ k, (X z (e k) a • wedge k (fderiv ℝ (fun y => pull (X y) w) z (e i)) +
            fderiv ℝ X z (e i) (e k) a • wedge k (pull (X z) w)) := fun i => by
        rw [hfun, hd.fderiv, sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rfl
      simp only [hv, map_sum, map_add, map_smul, Finset.sum_add_distrib]
      have h1 : ∑ i, ∑ k, X z (e k) a • wedge i (wedge k
          (fderiv ℝ (fun y => pull (X y) w) z (e i))) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun k _ => ?_
        simp only [fun i => eq_neg_of_add_eq_zero_left
          (wedge_wedge_add i k (fderiv ℝ (fun y => pull (X y) w) z (e i))), smul_neg,
          Finset.sum_neg_distrib, ← Finset.smul_sum, ← map_sum, ih, map_zero, smul_zero,
          neg_zero]
      have h2 := sum_wedge_wedge_eq_zero (B := fun i k => fderiv ℝ X z (e i) (e k) a)
        (fun i k => congrArg (· a) (hsymm (e i) (e k))) (pull (X z) w)
      rw [h1, h2, add_zero]
  have hv : v = ∑ S, v S • algCoeff (monomial S) := by
    ext T
    simp [algCoeff_monomial, Pi.single_apply]
  have hQ : DifferentiableAt ℝ (fun y => pull (X y)) z :=
    ((contDiff_pull (n := n)).differentiable (by simp)).differentiableAt.comp z hX
  have hQ' : ∀ (w : Coeff n) e, fderiv ℝ (fun y => pull (X y) w) z e =
      fderiv ℝ (fun y => pull (X y)) z e w := fun w e => by
    rw [fderiv_clm_apply hQ (differentiableAt_const w)]
    simp
  simp only [hQ'] at key ⊢
  rw [hv]
  simp only [map_sum, map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun S _ => ?_
  rw [← Finset.smul_sum, key S, smul_zero]

end FormCoeff

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {o : Manifold.Orientation (𝓡 n) M}

/-- A frame given in the coordinates of the chart at `c`, as a map to the tangent space at the
point with coordinates `z`. -/
def chartFrameMap (c : M) (F : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace (𝓡 n) ((extChartAt (𝓡 n) c).symm z) :=
  (tangentCoordChange (𝓡 n) c ((extChartAt (𝓡 n) c).symm z) ((extChartAt (𝓡 n) c).symm z)).comp
    (F z)

/-- The coefficients of forms in a frame given in the coordinates of a chart. -/
def frameReading (c : M) (F : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (s : ∀ x : M, FormsAt n x) (z : EuclideanSpace ℝ (Fin n)) : FormCoeff.Coeff n :=
  pointCoeff (chartFrameMap c F z) (s ((extChartAt (𝓡 n) c).symm z))

/-- A positive frame is an isometry. -/
theorem IsPosOrthoFrame.inner_apply {x : M}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace (𝓡 n) x} (hL : IsPosOrthoFrame g o x L)
    (u v : EuclideanSpace ℝ (Fin n)) : g.inner x (L u) (L v) = ⟪u, v⟫ := by
  obtain ⟨B, hLB, hon, -⟩ := hL
  have hs : ∀ u, L u = ∑ i, (FormCoeff.stdBasis n).repr u i • B i := fun u => by
    conv_lhs => rw [← (FormCoeff.stdBasis n).sum_repr u]
    simp only [map_sum, map_smul, hLB]
  rw [hs, hs]
  simp [map_sum, map_smul, hon, PiLp.inner_apply, mul_comm]

/-- A positive frame turned by an orthogonal map of positive determinant is a positive frame. -/
theorem IsPosOrthoFrame.comp_orthogonal {x : M}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace (𝓡 n) x} (hL : IsPosOrthoFrame g o x L)
    {R : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hR : ∀ u v, ⟪R u, R v⟫ = ⟪u, v⟫) (hd : 0 < R.det) :
    IsPosOrthoFrame g o x (L.comp R) := by
  have hiso := hL.inner_apply
  obtain ⟨B, hLB, -, ho⟩ := hL
  have : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  let Φ := (FormCoeff.stdBasis n).equiv B (Equiv.refl _)
  have hΦ : ∀ v, L v = Φ v := LinearMap.congr_fun ((FormCoeff.stdBasis n).ext
    (f₁ := L.toLinearMap) (f₂ := Φ.toLinearMap) fun i => by
      rw [LinearEquiv.coe_coe, Basis.equiv_apply]
      exact hLB i)
  let Re : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.ofInjectiveEndo R.toLinearMap fun u v h => by
      have h0 : R (u - v) = 0 := by rw [map_sub]; exact sub_eq_zero.2 h
      have := hR (u - v) (u - v)
      rw [h0, inner_zero_left, eq_comm, inner_self_eq_zero, sub_eq_zero] at this
      exact this
  let Ψ : TangentSpace (𝓡 n) x ≃ₗ[ℝ] TangentSpace (𝓡 n) x := Φ.symm.trans (Re.trans Φ)
  have hB : ∀ i, Ψ (B i) = L (R (FormCoeff.stdBasis n i)) := fun i => by
    rw [hΦ, ← hLB i, hΦ]
    simp [Ψ, Re]
    rfl
  refine ⟨B.map Ψ, fun i => (hB i).symm, fun i j => ?_, ?_⟩
  · rw [Basis.map_apply, Basis.map_apply, hB, hB, hiso, hR]
    exact orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal i j
  · rw [← ho, show (B.map Ψ).reindex (finCongr finrank_euclideanSpace_fin.symm) =
      (B.reindex (finCongr finrank_euclideanSpace_fin.symm)).map Ψ from
        Basis.eq_of_apply_eq fun i => by simp]
    refine ((Basis.orientation_comp_linearEquiv_eq_iff_det_pos _ Ψ).2 ?_)
    rw [show LinearMap.det (Ψ : TangentSpace (𝓡 n) x →ₗ[ℝ] TangentSpace (𝓡 n) x) =
      LinearMap.det R.toLinearMap from LinearMap.det_conj _ Φ]
    exact hd

/-- A statement about the point with the coordinates of the centre is one about the centre. -/
theorem chartFrameMap_center {β : Sort*} (c : M)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (Φ : ∀ q : M, (EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace (𝓡 n) q) → β) :
    Φ ((extChartAt (𝓡 n) c).symm (extChartAt (𝓡 n) c c))
        (chartFrameMap c F (extChartAt (𝓡 n) c c)) =
      Φ c (F (extChartAt (𝓡 n) c c)) := by
  have key : ∀ q : M, q = c →
      Φ q ((tangentCoordChange (𝓡 n) c q q).comp (F (extChartAt (𝓡 n) c c))) =
        Φ c (F (extChartAt (𝓡 n) c c)) := by
    rintro q rfl
    exact congrArg (Φ q)
      (ContinuousLinearMap.ext fun v => tangentCoordChange_self (mem_extChartAt_source q))
  exact key _ (extChartAt_to_inv c)

variable [NeZero n]

variable (g o) in
/-- **A positive orthonormal frame parallel at the centre of a chart.** -/
theorem exists_parallelFrame (c : M) :
    ∃ (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (O : Set (EuclideanSpace ℝ (Fin n))), IsOpen O ∧ extChartAt (𝓡 n) c c ∈ O ∧
      O ⊆ (extChartAt (𝓡 n) c).target ∧ ContDiffOn ℝ ∞ F O ∧
      (∀ z ∈ O, IsPosOrthoFrame g o ((extChartAt (𝓡 n) c).symm z) (chartFrameMap c F z)) ∧
      ∀ v w, fderiv ℝ F (extChartAt (𝓡 n) c c) v w =
        -Riemannian.christoffel (leviCivita.chartMetric g c) (extChartAt (𝓡 n) c c) v
          (F (extChartAt (𝓡 n) c c) w) := by
  set z₀ := extChartAt (𝓡 n) c c with hz₀
  set T := (extChartAt (𝓡 n) c).target
  have hT : IsOpen T := isOpen_extChartAt_target c
  have hz₀T : z₀ ∈ T := mem_extChartAt_target c
  set P := positiveFrameInChart g o c
  have hP : ContDiffOn ℝ ∞ P T := contDiffOn_positiveFrameInChart c
  set G := leviCivita.chartMetric g c with hGdef
  have hG : DifferentiableAt ℝ G z₀ := leviCivita.differentiableAt_chartMetric g c
  have hP₀ : HasFDerivAt P (fderiv ℝ P z₀) z₀ :=
    ((hP.differentiableOn (by simp)).differentiableAt (hT.mem_nhds hz₀T)).hasFDerivAt
  have hinv : (P z₀).IsInvertible := isInvertible_positiveFrameInChart hz₀T
  have hframe : ∀ z ∈ T, IsPosOrthoFrame g o ((extChartAt (𝓡 n) c).symm z)
      ((tangentCoordChange (𝓡 n) c ((extChartAt (𝓡 n) c).symm z)
        ((extChartAt (𝓡 n) c).symm z)).comp (P z)) := fun z hz => by
    have hx := (extChartAt (𝓡 n) c).map_target hz
    have h := isPosOrthoFrame_positiveFrameMap (g := g) (o := o) hx
    rw [positiveFrameMap_eq hx, (extChartAt (𝓡 n) c).right_inv hz] at h
    exact h
  have hiso : ∀ z ∈ T, ∀ u w, G z (P z u) (P z w) = ⟪u, w⟫ := fun z hz u w =>
    (hframe z hz).inner_apply u w
  have hrel : ∀ v u w,
      G z₀ (fderiv ℝ P z₀ v u + Riemannian.christoffel G z₀ v (P z₀ u)) (P z₀ w) +
        G z₀ (P z₀ u) (fderiv ℝ P z₀ v w + Riemannian.christoffel G z₀ v (P z₀ w)) = 0 := by
    intro v u w
    have hu : HasFDerivAt (fun z => P z u) _ z₀ :=
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) u).hasFDerivAt.comp z₀ hP₀
    have hw : HasFDerivAt (fun z => P z w) _ z₀ :=
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) w).hasFDerivAt.comp z₀ hP₀
    have hd := (hG.hasFDerivAt.clm_apply hu).clm_apply hw
    have hc : (fun z => G z (P z u) (P z w)) =ᶠ[𝓝 z₀] fun _ => ⟪u, w⟫ :=
      (hT.eventually_mem hz₀T).mono fun z hz => hiso z hz u w
    have h := congrArg (fun K : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => K v)
      (hd.unique ((hasFDerivAt_const (⟪u, w⟫ : ℝ) z₀).congr_of_eventuallyEq hc))
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.apply_apply, zero_apply] at h
    have hcompat := Riemannian.fderiv_eq_christoffel (leviCivita.chartMetric_symm g c)
      (leviCivita.isInvertible_chartMetric g c) v (P z₀ u) (P z₀ w)
    simp only [map_add, add_apply, ← hGdef, ← hz₀] at hcompat ⊢
    linarith
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    -((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n)) (P z₀).inverse).comp
      (fderiv ℝ P z₀ + ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).flip (P z₀)).comp
          (Riemannian.christoffelCLM G z₀)))
  have hA : ∀ v w, P z₀ (A v w) =
      -(fderiv ℝ P z₀ v w + Riemannian.christoffel G z₀ v (P z₀ w)) := fun v w => by
    have : A v w =
        -(P z₀).inverse (fderiv ℝ P z₀ v w + Riemannian.christoffel G z₀ v (P z₀ w)) := rfl
    rw [this, map_neg, hinv.self_apply_inverse]
  have hskew : ∀ v u w, ⟪A v u, w⟫ = -⟪u, A v w⟫ := fun v u w => by
    rw [← hiso z₀ hz₀T, ← hiso z₀ hz₀T, hA, hA, map_neg, map_neg]
    simp only [neg_apply, neg_neg]
    linarith [hrel v u w]
  let R := fun z => NormedSpace.exp (A (z - z₀))
  have hR : ContDiff ℝ ∞ R := Riemannian.Weitzenbock.contDiff_exp_clm.comp
    (A.contDiff.comp (contDiff_id.sub contDiff_const))
  have hR₀ : R z₀ = 1 := by simp [R]
  have hR' : HasFDerivAt R A z₀ := by
    have h1 : HasFDerivAt (fun z => A (z - z₀)) A z₀ :=
      (A.hasFDerivAt.comp z₀ ((hasFDerivAt_id z₀).sub_const z₀)).congr_fderiv
        (ContinuousLinearMap.ext fun v => rfl)
    have h0 : HasFDerivAt NormedSpace.exp
        (1 : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) (A (z₀ - z₀)) := by
      rw [sub_self, map_zero]
      exact hasFDerivAt_exp_zero
    have := h0.comp z₀ h1
    rwa [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp] at this
  refine ⟨fun z => (P z).comp (R z), T ∩ {z | 0 < (R z).det},
    hT.inter ((isOpen_lt continuous_const (ContinuousLinearMap.continuous_det.comp hR.continuous))),
    ⟨hz₀T, ?_⟩, inter_subset_left, ?_, fun z hz => ?_, fun v w => ?_⟩
  · show 0 < (R z₀).det
    rw [hR₀, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_one, map_one]
    exact one_pos
  · exact (hP.mono inter_subset_left).clm_comp hR.contDiffOn
  · show IsPosOrthoFrame g o _ ((tangentCoordChange (𝓡 n) c _ _).comp ((P z).comp (R z)))
    rw [← ContinuousLinearMap.comp_assoc]
    exact (hframe z hz.1).comp_orthogonal
      (Riemannian.Weitzenbock.inner_exp_map (hskew (z - z₀))) hz.2
  · rw [(hP₀.clm_comp hR').fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.flip_apply, hR₀, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply,
      hA]
    abel

section Parallel

variable {c : M} {O : Set (EuclideanSpace ℝ (Fin n))}
  {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
  {s : ∀ x : M, FormsAt n x}

omit [NeZero n] in
/-- The reading in a frame is the pullback of the coefficients in the coordinates. -/
theorem frameReading_eq (c : M)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (s : ∀ x : M, FormsAt n x) (z : EuclideanSpace ℝ (Fin n)) :
    frameReading c F s z = FormCoeff.pull (F z) (chartCoeff c s z) :=
  pointCoeff_comp (x := (extChartAt (𝓡 n) c).symm z) _ _ _

omit [NeZero n] in
/-- The coefficients in the coordinates of smooth forms are smooth. -/
theorem contDiffOn_chartCoeff (hs : ∀ q, IsSmoothForm (𝓡 n) fun x => s x q) (c : M) :
    ContDiffOn ℝ ∞ (chartCoeff c s) (extChartAt (𝓡 n) c).target :=
  contDiffOn_euclidean.2 fun S =>
    (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ℝ
      (FormCoeff.stdBasis n ∘ FormCoeff.enum S)).contDiff.comp_contDiffOn (hs S.card c)

omit [NeZero n] in
/-- The reading of smooth forms in a smooth frame is differentiable. -/
theorem differentiableAt_frameReading (hs : ∀ q, IsSmoothForm (𝓡 n) fun x => s x q)
    (hO : IsOpen O) (hOT : O ⊆ (extChartAt (𝓡 n) c).target) (hF : ContDiffOn ℝ ∞ F O)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ O) :
    DifferentiableAt ℝ (frameReading c F s) z := by
  rw [show frameReading c F s = fun z => FormCoeff.pull (F z) (chartCoeff c s z) from
    funext (frameReading_eq c F s)]
  exact (((FormCoeff.contDiff_pull.comp_contDiffOn hF).clm_apply
    ((contDiffOn_chartCoeff hs c).mono hOT)).differentiableOn (by simp)).differentiableAt
      (hO.mem_nhds hz)

omit [NeZero n] in
/-- **The exterior derivative in a frame parallel at the point.** -/
theorem pointCoeff_totalD_parallel (hs : ∀ q, IsSmoothForm (𝓡 n) fun x => s x q)
    (hO : IsOpen O) (hz : extChartAt (𝓡 n) c c ∈ O) (hOT : O ⊆ (extChartAt (𝓡 n) c).target)
    (hF : ContDiffOn ℝ ∞ F O)
    (hpos : ∀ z ∈ O, IsPosOrthoFrame g o ((extChartAt (𝓡 n) c).symm z) (chartFrameMap c F z))
    (hder : ∀ v w, fderiv ℝ F (extChartAt (𝓡 n) c c) v w =
      -Riemannian.christoffel (leviCivita.chartMetric g c) (extChartAt (𝓡 n) c c) v
        (F (extChartAt (𝓡 n) c c) w)) :
    pointCoeff (x := c) (F (extChartAt (𝓡 n) c c)) (totalD s c) =
      ∑ k, FormCoeff.wedge k (fderiv ℝ (frameReading c F s) (extChartAt (𝓡 n) c c)
        (F (extChartAt (𝓡 n) c c) (FormCoeff.stdBasis n k))) := by
  set z₀ := extChartAt (𝓡 n) c c
  set u := frameReading c F s
  set J := fun z => (F z).inverse
  have hinv : (F z₀).IsInvertible := by
    have h := hpos z₀ hz
    rw [chartFrameMap_center c F fun q L => IsPosOrthoFrame g o q L] at h
    exact h.isInvertible
  have hFd : DifferentiableAt ℝ F z₀ :=
    (hF.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hz)
  have hev : ∀ᶠ z in 𝓝 z₀, (F z).IsInvertible :=
    hFd.continuousAt.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds hinv)
  have hJ : DifferentiableAt ℝ J z₀ :=
    ((hinv.contDiffAt_map_inverse (n := ∞)).differentiableAt (by simp)).comp z₀ hFd
  have hJ' : ∀ v w, fderiv ℝ J z₀ v w =
      J z₀ (Riemannian.christoffel (leviCivita.chartMetric g c) z₀ v w) := fun v w => by
    have hc : (fun z => F z (J z w)) =ᶠ[𝓝 z₀] fun _ => w :=
      hev.mono fun z hi => hi.self_apply_inverse w
    have hJw : HasFDerivAt (fun z => J z w) _ z₀ :=
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) w).hasFDerivAt.comp z₀ hJ.hasFDerivAt
    have h := congrArg (fun K : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => K v)
      ((hFd.hasFDerivAt.clm_apply hJw).unique ((hasFDerivAt_const w z₀).congr_of_eventuallyEq hc))
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.apply_apply, zero_apply, hder, J, hinv.self_apply_inverse] at h
    exact (hinv.inverse_apply_eq.2 (add_neg_eq_zero.1 h).symm).symm
  have hsymm : ∀ v w, fderiv ℝ J z₀ v w = fderiv ℝ J z₀ w v := fun v w => by
    rw [hJ', hJ', Riemannian.christoffel_comm (leviCivita.chartMetric_symm g c)]
  have hcc : chartCoeff c s =ᶠ[𝓝 z₀] fun z => FormCoeff.pull (J z) (u z) :=
    hev.mono fun z hi => by
      show _ = FormCoeff.pull (J z) (frameReading c F s z)
      rw [frameReading_eq, FormCoeff.pull_pull, show (F z).comp (J z) =
          ContinuousLinearMap.id ℝ _ from
          ContinuousLinearMap.ext fun v => hi.self_apply_inverse v, FormCoeff.pull_id]
  have hu : DifferentiableAt ℝ u z₀ := differentiableAt_frameReading hs hO hOT hF hz
  have hQ : DifferentiableAt ℝ (fun z => FormCoeff.pull (J z)) z₀ :=
    ((FormCoeff.contDiff_pull (n := n)).differentiable (by simp)).differentiableAt.comp z₀ hJ
  have hQ' : ∀ v w, fderiv ℝ (fun z => FormCoeff.pull (J z)) z₀ v w =
      fderiv ℝ (fun z => FormCoeff.pull (J z) w) z₀ v := fun v w => by
    rw [fderiv_clm_apply hQ (differentiableAt_const w)]
    simp
  have hzero := FormCoeff.sum_wedge_fderiv_pull hJ hsymm (u z₀)
  rw [← chartFrameMap_center c F fun q L => pointCoeff L (totalD s q),
    show pointCoeff (chartFrameMap c F z₀) (totalD s ((extChartAt (𝓡 n) c).symm z₀)) =
      frameReading c F (totalD s) z₀ from rfl,
    frameReading_eq, chartCoeff_totalD hs c (hOT hz), hcc.fderiv_eq, fderiv_clm_apply hQ hu]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, map_add,
    Finset.sum_add_distrib, hQ', hzero, add_zero]
  simp only [map_sum, FormCoeff.pull_wedge, FormCoeff.pull_pull]
  rw [show (J z₀).comp (F z₀) = ContinuousLinearMap.id ℝ _ from
    ContinuousLinearMap.ext fun v => hinv.inverse_apply_self v, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_rhs => rw [← (FormCoeff.stdBasis n).sum_repr (F z₀ (FormCoeff.stdBasis n k))]
  simp [map_sum, map_smul, FormCoeff.pull_id]

/-- **The derivative plus the codifferential in a frame parallel at the point.** -/
theorem pointCoeff_totalOperator_parallel (hs : ∀ q, IsSmoothForm (𝓡 n) fun x => s x q)
    (hO : IsOpen O) (hz : extChartAt (𝓡 n) c c ∈ O) (hOT : O ⊆ (extChartAt (𝓡 n) c).target)
    (hF : ContDiffOn ℝ ∞ F O)
    (hpos : ∀ z ∈ O, IsPosOrthoFrame g o ((extChartAt (𝓡 n) c).symm z) (chartFrameMap c F z))
    (hder : ∀ v w, fderiv ℝ F (extChartAt (𝓡 n) c c) v w =
      -Riemannian.christoffel (leviCivita.chartMetric g c) (extChartAt (𝓡 n) c c) v
        (F (extChartAt (𝓡 n) c c) w)) :
    pointCoeff (x := c) (F (extChartAt (𝓡 n) c c)) (totalD s c + totalCodiff g o s c) =
      ∑ k, FormCoeff.clifford k (fderiv ℝ (frameReading c F s) (extChartAt (𝓡 n) c c)
        (F (extChartAt (𝓡 n) c c) (FormCoeff.stdBasis n k))) := by
  set z₀ := extChartAt (𝓡 n) c c
  have hL : IsPosOrthoFrame g o c (F z₀) := by
    have h := hpos z₀ hz
    rwa [chartFrameMap_center c F fun q L => IsPosOrthoFrame g o q L] at h
  have hev : frameReading c F (totalStar g o s) =ᶠ[𝓝 z₀]
      fun z => FormCoeff.star (frameReading c F s z) :=
    (hO.eventually_mem hz).mono fun z hz' => (hpos z hz').formCoeff_pointStar _
  have hd : fderiv ℝ (fun z => FormCoeff.star (frameReading c F s z)) z₀ =
      FormCoeff.star.comp (fderiv ℝ (frameReading c F s) z₀) :=
    (FormCoeff.star.hasFDerivAt.comp z₀
      (differentiableAt_frameReading hs hO hOT hF hz).hasFDerivAt).fderiv
  rw [map_add, hL.pointCoeff_totalCodiff,
    pointCoeff_totalD_parallel hs hO hz hOT hF hpos hder,
    pointCoeff_totalD_parallel (isSmoothForm_totalStar hs) hO hz hOT hF hpos hder, hev.fderiv_eq,
    hd]
  simp only [ContinuousLinearMap.comp_apply, map_sum, FormCoeff.clifford, sub_apply,
    FormCoeff.contraction_eq, Finset.sum_sub_distrib, ← sub_eq_add_neg]
  rfl

end Parallel

end Manifold

end
