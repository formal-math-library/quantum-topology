import Canon.Manifold.Morse
import Canon.Lemmas.Analysis.SecondDerivative
import Canon.Lemmas.Manifold.BoundaryLine
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Canon.Lemmas.Manifold.Morse.Basic

/-!
# Critical points read in a chart

Lemmas on `Manifold.IsCriticalPoint`, `Manifold.IsNondegenerateCriticalPointB` and
`Manifold.morseIndexB`, read in the preferred chart.

* `Manifold.not_isNondegenerateCriticalPoint_of_isBoundaryPoint`: no boundary point is a
  non-degenerate critical point.
* `Manifold.boundaryDirections_halfSpace`: at a boundary point of a manifold modelled on the
  closed half-space, the directions tangent to the boundary are the vectors `v` with `v 0 = 0`.
* `Manifold.morseIndex_eq_sigNeg_restrict`: the index at a boundary point (the number of negative
  eigenvalues of the restriction of the Hessian to the directions tangent to the boundary);
  `Manifold.morseIndex_comp_val_halfSpace`: the index at a boundary point of the half-space.
* `Manifold.morseIndex_const_sub_add`: the indices of `f` and of `c - f` at a non-degenerate
  critical point in the interior add up to the dimension.
-/

open scoped Manifold
open Filter Topology Set

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### The two cases of the definition -/

section Cases

variable {I} {f : M → ℝ} {x : M} [FiniteDimensional ℝ E] [IsManifold I 2 M]

/-- A point of the boundary is not a non-degenerate critical point. -/
theorem not_isNondegenerateCriticalPoint_of_isBoundaryPoint (hx : I.IsBoundaryPoint x) :
    ¬ IsNondegenerateCriticalPointB I f x :=
  fun h => (I.isBoundaryPoint_iff_not_isInteriorPoint x).1 hx h.1

/-- A function is differentiable at its non-degenerate critical points. -/
theorem IsNondegenerateCriticalPointB.mdifferentiableAt (h : IsNondegenerateCriticalPointB I f x) :
    MDifferentiableAt I 𝓘(ℝ, ℝ) f x :=
  h.2.1.1

/-- A non-degenerate critical point in the interior is a critical point. -/
theorem IsNondegenerateCriticalPointB.isCriticalPoint (h : IsNondegenerateCriticalPointB I f x)
    (hx : I.IsInteriorPoint x) : IsCriticalPoint I f x :=
  ((isNondegenerateCriticalPoint_iff_of_isInteriorPoint hx).1 h).1

/-- At a non-degenerate critical point in the interior, no non-zero vector pairs to zero with
every vector under the Hessian. -/
theorem IsNondegenerateCriticalPointB.exists_chartHessian_ne_zero
    (h : IsNondegenerateCriticalPointB I f x) (hx : I.IsInteriorPoint x) {u : E} (hu : u ≠ 0) :
    ∃ v : E, chartHessianB I f x u v ≠ 0 :=
  ((isNondegenerateCriticalPoint_iff_of_isInteriorPoint hx).1 h).2 u hu

/-- A critical point in the interior at which the Hessian is non-degenerate is a non-degenerate
critical point. -/
theorem IsCriticalPoint.isNondegenerateCriticalPoint (h : IsCriticalPoint I f x)
    (hx : I.IsInteriorPoint x) (hnd : ∀ u : E, u ≠ 0 → ∃ v : E, chartHessianB I f x u v ≠ 0) :
    IsNondegenerateCriticalPointB I f x :=
  (isNondegenerateCriticalPoint_iff_of_isInteriorPoint hx).2 ⟨h, hnd⟩

/-- A critical point that is non-degenerate is an interior point. -/
theorem IsNondegenerateCriticalPointB.isInteriorPoint (h : IsNondegenerateCriticalPointB I f x)
    (_hc : IsCriticalPoint I f x) : I.IsInteriorPoint x :=
  h.1

/-- A critical point is non-degenerate exactly when it is an interior point at which the
Hessian, read in the preferred chart, is a non-degenerate bilinear form. -/
theorem IsCriticalPoint.isNondegenerateCriticalPoint_iff (hc : IsCriticalPoint I f x) :
    IsNondegenerateCriticalPointB I f x ↔
      I.IsInteriorPoint x ∧ ∀ u : E, u ≠ 0 → ∃ v : E, chartHessianB I f x u v ≠ 0 :=
  ⟨fun h => ⟨h.isInteriorPoint hc, fun _ hu =>
    h.exists_chartHessian_ne_zero (h.isInteriorPoint hc) hu⟩,
    fun h => hc.isNondegenerateCriticalPoint h.1 h.2⟩

end Cases

variable {I}

/-- At a boundary point of a manifold modelled on the closed half-space `{y | 0 ≤ y 0}`, the
directions tangent to the boundary are the vectors of the boundary hyperplane. -/
theorem boundaryDirections_halfSpace {n : ℕ} [NeZero n] {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace n) W] {x : W} (hx : (𝓡∂ n).IsBoundaryPoint x) :
    boundaryDirections (𝓡∂ n) x = {v | v 0 = 0} := by
  ext v
  exact eventually_add_smul_mem_frontier_range_halfSpace_iff (isBoundaryPoint_halfSpace_iff.1 hx)

/-! ### The index -/

section Signature

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- A quadratic form without negative values has no negative-definite subspace. -/
theorem sigNeg_eq_zero_of_nonneg {Q : QuadraticForm ℝ V} (h : ∀ u, 0 ≤ Q u) : sigNeg Q = 0 := by
  obtain ⟨W, hW, hneg⟩ := exists_finrank_eq_sigNeg_and_negDef Q
  rw [← hW]
  by_contra hne
  obtain ⟨w, hw⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (Nat.pos_of_ne_zero hne)
  have h1 := hneg w hw
  have h2 := h w
  simp only [QuadraticMap.restrict_apply, neg_apply] at h1
  exact h1.not_ge (neg_nonpos.2 h2)

/-- A negative-definite quadratic form has as many negative eigenvalues as the dimension. -/
theorem sigNeg_eq_finrank_of_neg {Q : QuadraticForm ℝ V} (h : ∀ u, u ≠ 0 → Q u < 0) :
    sigNeg Q = Module.finrank ℝ V := by
  refine le_antisymm ?_ ?_
  · have := sigPos_le_finrank (-Q)
    simpa using this
  · have hT : ((-Q).restrict (⊤ : Submodule ℝ V)).PosDef := by
      intro w hw
      have hw' : (w : V) ≠ 0 := fun h0 => hw (Subtype.ext h0)
      have := h w hw'
      simp only [QuadraticMap.restrict_apply, neg_apply]
      exact neg_pos.2 this
    have := le_sigNeg_of_negDef Q hT
    simpa using this

/-- The number of negative eigenvalues of the restriction of a quadratic form to a subspace `K`
is the largest dimension of a subspace of `K` on which the form is negative definite. -/
theorem isGreatest_sigNeg_restrict (Q : QuadraticForm ℝ V) (K : Submodule ℝ V) :
    IsGreatest {n : ℕ | ∃ W : Submodule ℝ V, Module.finrank ℝ W = n ∧ W ≤ K ∧
      ∀ v ∈ W, v ≠ 0 → Q v < 0} (sigNeg (Q.restrict K)) := by
  constructor
  · obtain ⟨W, hW, hneg⟩ := exists_finrank_eq_sigNeg_and_negDef (Q.restrict K)
    refine ⟨W.map K.subtype, ?_, ?_, ?_⟩
    · rw [← hW]
      exact (Submodule.equivSubtypeMap K W).symm.finrank_eq
    · rintro _ ⟨w, -, rfl⟩
      exact w.2
    · rintro _ ⟨w, hw, rfl⟩ hne
      have h := hneg ⟨w, hw⟩ fun h0 => hne (by
        have h1 : w = 0 := congrArg Subtype.val h0
        rw [h1]
        rfl)
      simpa using h
  · rintro n ⟨W, rfl, hle, hW⟩
    have hneg : ((-(Q.restrict K)).restrict (W.comap K.subtype)).PosDef := by
      intro w hw
      have h := hW (w : K) w.2 fun h0 => hw (Subtype.ext (Subtype.ext h0))
      simpa using h
    have h := le_sigNeg_of_negDef (Q.restrict K) hneg
    rwa [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at h

end Signature

/-- At a boundary point the index is the largest dimension of a subspace of directions tangent
to the boundary on which the Hessian is negative definite. -/
theorem morseIndex_eq_sSup_of_isBoundaryPoint (f : M → ℝ) {x : M} (hx : I.IsBoundaryPoint x) :
    morseIndexB I f x = sSup {n : ℕ | n ≤ Module.finrank ℝ E ∧ ∃ V : Submodule ℝ E,
      Module.finrank ℝ V = n ∧ (V : Set E) ⊆ boundaryDirections I x ∧
        ∀ v ∈ V, v ≠ 0 → chartHessianB I f x v v < 0} := by
  unfold morseIndexB
  congr 1
  ext n
  exact and_congr_right fun _ => exists_congr fun V => and_congr_right fun _ =>
    and_congr_left fun _ => ⟨fun h => h hx, fun h _ => h⟩

/-- At a boundary point where the directions tangent to the boundary form the subspace `K`, the
index is the number of negative eigenvalues of the restriction of the Hessian to `K`: the
largest dimension of a subspace of `K` on which the Hessian is negative definite. -/
theorem morseIndex_eq_sigNeg_restrict [FiniteDimensional ℝ E] (f : M → ℝ) {x : M}
    (hx : I.IsBoundaryPoint x) {K : Submodule ℝ E} (hK : boundaryDirections I x = K) :
    morseIndexB I f x = sigNeg ((LinearMap.BilinMap.toQuadraticMap
      (chartHessianB I f x).toLinearMap₁₂).restrict K) := by
  rw [morseIndex_eq_sSup_of_isBoundaryPoint f hx, hK]
  have h := isGreatest_sigNeg_restrict
    (LinearMap.BilinMap.toQuadraticMap (chartHessianB I f x).toLinearMap₁₂) K
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · obtain ⟨W, hW, hle, hneg⟩ := h.1
    exact ⟨hW ▸ W.finrank_le, W, hW, hle, hneg⟩
  · rintro n ⟨-, W, hW, hle, hneg⟩
    exact h.2 ⟨W, hW, hle, hneg⟩

/-- On a finite-dimensional model space the index at a boundary point is attained: it is the
largest dimension of a subspace of directions tangent to the boundary on which the Hessian is
negative definite. -/
theorem isGreatest_morseIndex_of_isBoundaryPoint [FiniteDimensional ℝ E] (f : M → ℝ) {x : M}
    (hx : I.IsBoundaryPoint x) :
    IsGreatest {n : ℕ | ∃ V : Submodule ℝ E, Module.finrank ℝ V = n ∧
      (V : Set E) ⊆ boundaryDirections I x ∧ ∀ v ∈ V, v ≠ 0 → chartHessianB I f x v v < 0}
      (morseIndexB I f x) := by
  rw [morseIndex_eq_sSup_of_isBoundaryPoint f hx]
  set S := {n : ℕ | n ≤ Module.finrank ℝ E ∧ ∃ V : Submodule ℝ E, Module.finrank ℝ V = n ∧
    (V : Set E) ⊆ boundaryDirections I x ∧ ∀ v ∈ V, v ≠ 0 → chartHessianB I f x v v < 0} with hS
  have hbdd : BddAbove S := ⟨Module.finrank ℝ E, fun n hn => hn.1⟩
  have h0 : (0 : E) ∈ boundaryDirections I x := by
    refine Eventually.of_forall fun t => ?_
    rw [smul_zero, add_zero]
    exact hx
  have hne : S.Nonempty := ⟨0, Nat.zero_le _, ⊥, finrank_bot ℝ E, fun v hv => by
    rw [SetLike.mem_coe, Submodule.mem_bot] at hv
    rw [hv]
    exact h0, fun v hv hv0 => absurd ((Submodule.mem_bot ℝ).1 hv) hv0⟩
  exact ⟨(Nat.sSup_mem hne hbdd).2, fun n ⟨V, hV, hVK, hneg⟩ =>
    le_csSup hbdd ⟨hV ▸ V.finrank_le, V, hV, hVK, hneg⟩⟩

/-- On a normed space the index is the number of negative eigenvalues of the second
derivative. -/
theorem morseIndex_eq_sigNeg_fderiv (f : E → ℝ) (x : E) :
    morseIndexB 𝓘(ℝ, E) f x =
      sigNeg (LinearMap.BilinMap.toQuadraticMap (fderiv ℝ (fderiv ℝ f) x).toLinearMap₁₂) := by
  rw [morseIndex_eq_sigNeg f BoundarylessManifold.isInteriorPoint, chartHessian_eq_fderiv_fderiv]

/-- The index of the quadratic function `v ↦ B v v`, at any point, is the number of negative
eigenvalues of the symmetric form `(u, v) ↦ B u v + B v u`. -/
theorem morseIndex_bilin_self (B : E →L[ℝ] E →L[ℝ] ℝ) (x : E) :
    morseIndexB 𝓘(ℝ, E) (fun v => B v v) x =
      sigNeg (LinearMap.BilinMap.toQuadraticMap (B + B.flip).toLinearMap₁₂) := by
  rw [morseIndex_eq_sigNeg_fderiv, SecondDerivative.fderiv_fderiv_bilin_self]

/-- The index is at most the dimension. -/
theorem morseIndex_le_finrank (f : M → ℝ) (x : M) : morseIndexB I f x ≤ Module.finrank ℝ E :=
  csSup_le' fun _ hn => hn.1

/-- The index vanishes where the Hessian has no negative value. -/
theorem morseIndex_eq_zero_of_nonneg {f : M → ℝ} {x : M}
    (h : ∀ u : E, 0 ≤ chartHessianB I f x u u) : morseIndexB I f x = 0 := by
  refine Nat.eq_zero_of_le_zero (csSup_le' ?_)
  rintro n ⟨-, V, rfl, -, hV⟩
  have hsub : Subsingleton V := ⟨fun a b => by
    by_contra hab
    have hne : ((a - b : V) : E) ≠ 0 := fun h0 => hab (sub_eq_zero.1 (Subtype.ext h0))
    exact absurd (hV _ (a - b).2 hne) (not_lt.2 (h _))⟩
  exact (Module.finrank_zero_of_subsingleton (R := ℝ) (M := V)).le

/-- At an interior point the index is the dimension where the Hessian is negative definite. -/
theorem morseIndex_eq_finrank_of_neg [FiniteDimensional ℝ E] {f : M → ℝ} {x : M}
    (hx : I.IsInteriorPoint x) (h : ∀ u : E, u ≠ 0 → chartHessianB I f x u u < 0) :
    morseIndexB I f x = Module.finrank ℝ E := by
  rw [morseIndex_eq_sigNeg f hx]
  exact sigNeg_eq_finrank_of_neg fun u hu => by simpa using h u hu

/-- At an interior point the index of `c - f` is the number of positive eigenvalues of the
Hessian of `f`. -/
theorem morseIndex_const_sub (f : M → ℝ) {x : M} (hx : I.IsInteriorPoint x) (c : ℝ) :
    morseIndexB I (fun y => c - f y) x =
      sigPos (LinearMap.BilinMap.toQuadraticMap (chartHessianB I f x).toLinearMap₁₂) := by
  rw [morseIndex_eq_sigNeg _ hx, chartHessian_const_sub, ← sigNeg_neg]
  congr 1

/-- At an interior point where `f` is of class `C²`, the Hessian in the preferred chart is
symmetric. -/
theorem chartHessian_comm {f : M → ℝ} {x : M} (hx : I.IsInteriorPoint x)
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x) (u v : E) :
    chartHessianB I f x u v = chartHessianB I f x v u := by
  have hp : range I ∈ 𝓝 (extChartAt I x x) := mem_interior_iff_mem_nhds.1 hx
  have hp' : extChartAt I x x ∈ range I := mem_range_self _
  have hg : ContDiffAt ℝ 2 (f ∘ (extChartAt I x).symm) (extChartAt I x x) := by
    have h := (contMDiffAt_iff.1 hf).2
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at h
    exact h.contDiffAt hp
  have h2 := (SecondDerivative.fderivWithin_fderivWithin_eq I.uniqueDiffOn hp' hg
    (EventuallyEq.refl _ _)).2
  rw [chartHessianB, h2]
  exact (hg.isSymmSndFDerivAt (by simp)) u v

/-- **The index of the reversed function.**  At a non-degenerate critical point in the interior,
the indices of `f` and of `c - f` add up to the dimension. -/
theorem morseIndex_const_sub_add [FiniteDimensional ℝ E] [IsManifold I 2 M] {f : M → ℝ} {x : M}
    (hx : I.IsInteriorPoint x) (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x)
    (hnd : IsNondegenerateCriticalPointB I f x) (c : ℝ) :
    morseIndexB I (fun y => c - f y) x + morseIndexB I f x = Module.finrank ℝ E := by
  rw [morseIndex_const_sub f hx, morseIndex_eq_sigNeg f hx]
  set Q := LinearMap.BilinMap.toQuadraticMap (chartHessianB I f x).toLinearMap₁₂ with hQ
  have hrad : Q.radical = ⊥ := by
    rw [QuadraticMap.radical_eq_ker_polarBilin, LinearMap.ker_eq_bot']
    intro u hu
    by_contra hne
    obtain ⟨v, hv⟩ := hnd.exists_chartHessian_ne_zero hx hne
    have h1 : QuadraticMap.polar Q u v = 0 := by
      have := LinearMap.congr_fun hu v
      simpa using this
    have h2 : QuadraticMap.polar Q u v = 2 * chartHessianB I f x u v := by
      have e1 : ∀ w : E, Q w = chartHessianB I f x w w := fun w => rfl
      rw [QuadraticMap.polar, e1, e1, e1]
      simp only [map_add, add_apply]
      rw [chartHessian_comm hx hf v u]
      ring
    rw [h2] at h1
    exact hv (by linarith)
  have h := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  rw [hrad, finrank_bot] at h
  simpa using h

/-- **The index at a boundary point of the half-space.**  Let `F` be a function of class `C²` on
`ℝⁿ` and `x` a point of the boundary hyperplane `y 0 = 0` of the closed half-space
`{y | 0 ≤ y 0}`.  Then the index at `x` of the restriction of `F` to the half-space is the number
of negative eigenvalues of the restriction of the second derivative of `F` at `x` to the boundary
hyperplane. -/
theorem morseIndex_comp_val_halfSpace {n : ℕ} [NeZero n]
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanHalfSpace n} (hx : x.1 0 = 0)
    (hF : ContDiffAt ℝ 2 F x.1) :
    morseIndexB (𝓡∂ n) (fun y : EuclideanHalfSpace n => F y.1) x =
      sigNeg ((LinearMap.BilinMap.toQuadraticMap
        (fderiv ℝ (fderiv ℝ F) x.1).toLinearMap₁₂).restrict
          (LinearMap.ker (EuclideanSpace.projₗ (0 : Fin n) :
            EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ))) := by
  have hpt : extChartAt (𝓡∂ n) x x = x.1 := by simp [chartAt_self_eq]
  have hb : (𝓡∂ n).IsBoundaryPoint x := isBoundaryPoint_halfSpace_iff.2 (by rw [hpt, hx])
  have hev : (fun y : EuclideanHalfSpace n => F y.1) ∘ (extChartAt (𝓡∂ n) x).symm
      =ᶠ[𝓝[range (𝓡∂ n)] (extChartAt (𝓡∂ n) x x)] F :=
    eventuallyEq_of_eventually_eq_comp (Eventually.of_forall fun y => by simp [chartAt_self_eq])
  have hK : boundaryDirections (𝓡∂ n) x = ((LinearMap.ker (EuclideanSpace.projₗ (0 : Fin n) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))) := by
    rw [boundaryDirections_halfSpace hb]
    ext v
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    rfl
  rw [morseIndex_eq_sigNeg_restrict _ hb hK, chartHessian_eq_of_eventuallyEq (hpt ▸ hF) hev, hpt]

end Manifold
