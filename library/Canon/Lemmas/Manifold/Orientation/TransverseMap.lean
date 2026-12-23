/-
Maps between hypersurfaces that are induced by nonlinear maps of the ambient space.
-/
import Canon.Lemmas.Manifold.Orientation.Transverse

/-!
# Nonlinear ambient maps and transverse orientations

A map between two hypersurfaces of a vector space which is induced by an ambient map of positive
Jacobian determinant preserves the orientations given by transverse vector fields, as soon as
the differential of the ambient map carries the field to the same side.

## Main results

* `Manifold.Orientation.preservesAt_ofTransverse_of_fderiv`
-/

open scoped Manifold Topology ContDiff
open Module Filter

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A map between two hypersurfaces with transverse fields preserves the transverse orientations
at `x` when it is induced near `x` by an ambient map whose differential `D` has positive
determinant and carries the field of the source to the same side of the tangent hyperplane as
the field of the target; the side is told by a linear form `ν` that vanishes on that
hyperplane. -/
theorem Orientation.preservesAt_ofTransverse_of_fderiv
    (b : Basis (Fin (finrank ℝ E + 1)) ℝ F)
    {ι : M → F} (hι : ContMDiff I 𝓘(ℝ, F) 1 ι) {N : M → F} (hNc : Continuous N)
    (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, F) ι x))
    (hN : ∀ x, N x ∉ Set.range (mfderiv I 𝓘(ℝ, F) ι x))
    {ι' : M' → F} (hι' : ContMDiff I 𝓘(ℝ, F) 1 ι') {N' : M' → F} (hNc' : Continuous N')
    (hinj' : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, F) ι' x))
    (hN' : ∀ x, N' x ∉ Set.range (mfderiv I 𝓘(ℝ, F) ι' x))
    {f : M → M'} {x : M} (hf : MDifferentiableAt I I f x) {Φ : F → F} {D : F →L[ℝ] F}
    (hΦ : HasFDerivAt Φ D (ι x)) (hfΦ : ∀ᶠ y in 𝓝 x, ι' (f y) = Φ (ι y))
    (hdet : 0 < LinearMap.det (D : F →ₗ[ℝ] F)) (ν : F →L[ℝ] ℝ)
    (hν : ∀ v, ν (mfderiv I 𝓘(ℝ, F) ι' (f x) v) = 0) (hνN' : 0 < ν (N' (f x)))
    (hνN : 0 < ν (D (N x))) :
    (Orientation.ofTransverse b hι hNc hinj hN).PreservesAt
      (Orientation.ofTransverse b hι' hNc' hinj' hN') f x := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : FiniteDimensional ℝ (TangentSpace I (f x)) := inferInstanceAs (FiniteDimensional ℝ E)
  set L : TangentSpace I x →ₗ[ℝ] F := ContinuousLinearMap.toLinearMap
    (show TangentSpace I x →L[ℝ] F from mfderiv I 𝓘(ℝ, F) ι x) with hL
  set L' : TangentSpace I (f x) →ₗ[ℝ] F := ContinuousLinearMap.toLinearMap
    (show TangentSpace I (f x) →L[ℝ] F from mfderiv I 𝓘(ℝ, F) ι' (f x)) with hL'
  -- the differentials of the inclusions intertwine the two differentials
  have hkey : ∀ v, L' (mfderiv I I f x v) = D (L v) := fun v => by
    have h1 : MDifferentiableAt I 𝓘(ℝ, F) ι' (f x) := (hι' (f x)).mdifferentiableAt one_ne_zero
    have h2 : MDifferentiableAt I 𝓘(ℝ, F) ι x := (hι x).mdifferentiableAt one_ne_zero
    have h4 := mfderiv_comp x h1 hf
    have h5 := mfderiv_comp x hΦ.hasMFDerivAt.mdifferentiableAt h2
    have h3 : ι' ∘ f =ᶠ[𝓝 x] Φ ∘ ι := hfΦ
    rw [h3.mfderiv_eq, h5, hΦ.hasMFDerivAt.mfderiv] at h4
    exact (congrArg (fun T : TangentSpace I x →L[ℝ] F => T v) h4).symm
  have hDinj : Function.Injective D := by
    have h1 := (LinearMap.equivOfDetNeZero (D : F →ₗ[ℝ] F) hdet.ne').injective
    have h2 : ⇑(LinearMap.equivOfDetNeZero (D : F →ₗ[ℝ] F) hdet.ne') = D :=
      funext fun w => congrArg (fun T : F →ₗ[ℝ] F => T w) (LinearEquiv.coe_ofIsUnitDet _)
    rwa [h2] at h1
  have hfinj : Function.Injective (mfderiv I I f x) := fun v w hvw => hinj x (hDinj (by
    change D (L v) = D (L w)
    rw [← hkey, ← hkey, hvw]))
  let A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I (f x) :=
    LinearMap.linearEquivOfInjective
      (ContinuousLinearMap.toLinearMap (mfderiv I I f x)) hfinj rfl
  refine ⟨A, fun v => LinearMap.linearEquivOfInjective_apply hfinj rfl v, ?_⟩
  -- the tangent hyperplane is the kernel of `ν`
  have hrange : LinearMap.range L' = LinearMap.ker (ν : F →ₗ[ℝ] ℝ) := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact hν v
    · have hne : (ν : F →ₗ[ℝ] ℝ) ≠ 0 := fun h =>
        hνN'.ne' (congrArg (fun T : F →ₗ[ℝ] ℝ => T (N' (f x))) h)
      have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero hne
      have h2 : finrank ℝ F = finrank ℝ E + 1 := by
        rw [finrank_eq_card_basis b, Fintype.card_fin]
      have h3 : finrank ℝ (LinearMap.range L') = finrank ℝ E :=
        LinearMap.finrank_range_of_inj (hinj' (f x))
      omega
  set c := ν (D (N x)) / ν (N' (f x)) with hc
  have hc0 : 0 < c := div_pos hνN hνN'
  obtain ⟨u, hu⟩ : D (N x) - c • N' (f x) ∈ LinearMap.range L' := by
    rw [hrange, LinearMap.mem_ker]
    simp only [ContinuousLinearMap.coe_coe, map_sub, map_smul, smul_eq_mul, hc]
    field_simp
    ring
  have hdecomp : D (N x) = c • N' (f x) + L' u := by rw [hu]; abel
  refine reindex_map_rayOfNeZero_eq _ A _ _ (div_pos hdet hc0) fun v => ?_
  change b.det (Fin.cons (N' (f x)) fun i => L' (mfderiv I I f x (v i))) =
    LinearMap.det (D : F →ₗ[ℝ] F) / c * b.det (Fin.cons (N x) fun i => L (v i))
  have h1 : LinearMap.det (D : F →ₗ[ℝ] F) * b.det (Fin.cons (N x) fun i => L (v i)) =
      b.det (Fin.cons (D (N x)) fun i => L' (mfderiv I I f x (v i))) := by
    rw [← Basis.det_comp]
    congr 1
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp
    · simp [hkey]
  -- the tangential part of `D (N x)` does not count
  have h0 : b.det (Fin.cons (L' u) fun i => L' (mfderiv I I f x (v i))) = 0 := by
    refine b.det.map_linearDependent _ fun hli => ?_
    have hspan : LinearIndependent ℝ (Fin.cons u fun i => mfderiv I I f x (v i) :
        Fin (finrank ℝ E + 1) → TangentSpace I (f x)) := by
      refine LinearIndependent.of_comp L' ?_
      have hcomp : L' ∘ (Fin.cons u fun i => mfderiv I I f x (v i) :
          Fin (finrank ℝ E + 1) → TangentSpace I (f x)) =
          Fin.cons (L' u) fun i => L' (mfderiv I I f x (v i)) :=
        funext fun j => Fin.cases rfl (fun i => rfl) j
      rw [hcomp]
      exact hli
    have h2 := hspan.fintype_card_le_finrank
    rw [Fintype.card_fin] at h2
    exact absurd h2 (not_le.2 (Nat.lt_succ_self _))
  have h2 : b.det (Fin.cons (D (N x)) fun i => L' (mfderiv I I f x (v i))) =
      c * b.det (Fin.cons (N' (f x)) fun i => L' (mfderiv I I f x (v i))) := by
    rw [hdecomp]
    change b.det.curryLeft (c • N' (f x) + L' u) (fun i => L' (mfderiv I I f x (v i))) = _
    rw [map_add, map_smul]
    simp only [AlternatingMap.add_apply, AlternatingMap.smul_apply, smul_eq_mul]
    change c * _ + b.det (Fin.cons (L' u) fun i => L' (mfderiv I I f x (v i))) = _
    rw [h0, add_zero]
    rfl
  rw [div_mul_eq_mul_div, h1, h2, mul_div_cancel_left₀ _ hc0.ne']

end Manifold
