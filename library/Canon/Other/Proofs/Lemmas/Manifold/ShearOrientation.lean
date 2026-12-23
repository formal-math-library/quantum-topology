import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Manifold.ProductOrientation
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# Orientations and shears along a line

A map `(p, t) ↦ (ψ p, w (p, t))` of products with the line preserves the product orientations
exactly when `ψ` does, if `w` increases along the line with positive derivative.

## Main results

* `preservesOrientation_triangular`;
* `preservesOrientationAt_shear_iff`.
-/

noncomputable section

open Module
open scoped Manifold ContDiff

namespace Canon

section Linear

variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [AddCommGroup E']
  [Module ℝ E'] [FiniteDimensional ℝ E'] {A : E →ₗ[ℝ] E'}
  {o : Orientation ℝ E (Fin (finrank ℝ E))} {o' : Orientation ℝ E' (Fin (finrank ℝ E'))}

/-- Adding a functional of the first factor to the second preserves every orientation: such a map
is the square of another. -/
theorem preservesOrientation_shear (a : E →ₗ[ℝ] ℝ)
    (p : Orientation ℝ (E × ℝ) (Fin (finrank ℝ (E × ℝ)))) :
    PreservesOrientation ((LinearMap.fst ℝ E ℝ).prod
      (a ∘ₗ LinearMap.fst ℝ E ℝ + LinearMap.snd ℝ E ℝ)) p p := by
  rw [preservesOrientation_self_iff_det_pos]
  set S : (E →ₗ[ℝ] ℝ) → (E × ℝ →ₗ[ℝ] E × ℝ) := fun b =>
    (LinearMap.fst ℝ E ℝ).prod (b ∘ₗ LinearMap.fst ℝ E ℝ + LinearMap.snd ℝ E ℝ)
  have hsq : S a = S ((1 / 2 : ℝ) • a) ∘ₗ S ((1 / 2 : ℝ) • a) :=
    LinearMap.ext fun v => Prod.ext rfl (by simp [S]; ring)
  have hu : IsUnit (LinearMap.det (S ((1 / 2 : ℝ) • a))) := by
    refine IsUnit.map LinearMap.det (IsUnit.of_mul_eq_one (S (-((1 / 2 : ℝ) • a))) ?_)
    exact LinearMap.ext fun v => Prod.ext rfl (by simp [S])
  show 0 < LinearMap.det (S a)
  rw [hsq, LinearMap.det_comp]
  exact mul_self_pos.2 hu.ne_zero

/-- A triangular map with a positive entry on the line preserves the product orientations if its
first entry preserves orientations. -/
theorem preservesOrientation_triangular (hA : PreservesOrientation A o o') (a : E →ₗ[ℝ] ℝ) {c : ℝ}
    (hc : 0 < c) :
    PreservesOrientation ((A ∘ₗ LinearMap.fst ℝ E ℝ).prod
      (a ∘ₗ LinearMap.fst ℝ E ℝ + c • LinearMap.snd ℝ E ℝ))
      (prodOrientation o realOrientation) (prodOrientation o' realOrientation) := by
  have hscale : PreservesOrientation (c • LinearMap.id : ℝ →ₗ[ℝ] ℝ) realOrientation
      realOrientation := by
    rw [preservesOrientation_self_iff_det_pos]
    simpa using hc
  convert (preservesOrientation_shear (c⁻¹ • a) _).comp (hA.prodMap hscale) using 1
  refine LinearMap.ext fun v => Prod.ext rfl ?_
  simp [mul_add, hc.ne']

/-- Conversely, such a triangular map preserves the product orientations only if its first entry
preserves orientations. -/
theorem preservesOrientation_of_triangular (hA : Function.Bijective A) (a : E →ₗ[ℝ] ℝ) {c : ℝ}
    (hc : 0 < c)
    (h : PreservesOrientation ((A ∘ₗ LinearMap.fst ℝ E ℝ).prod
      (a ∘ₗ LinearMap.fst ℝ E ℝ + c • LinearMap.snd ℝ E ℝ))
      (prodOrientation o realOrientation) (prodOrientation o' realOrientation)) :
    PreservesOrientation A o o' := by
  refine (preservesOrientation_or_neg hA o o').resolve_right fun hn => ?_
  have := preservesOrientation_triangular hn a hc
  rw [prodOrientation_neg_left] at this
  exact h.not_neg this

end Linear

section Manifold

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I 1 F]
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold J 1 F']
  {o : ManifoldOrientation I F} {o' : ManifoldOrientation J F'}
  {ψ : F → F'} {w : F × ℝ → ℝ} {z : F × ℝ}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I 1 F] [IsManifold J 1 F'] in
/-- The differential of a shear is triangular. -/
theorem differential_shear (hψ : MDifferentiableAt I J ψ z.1)
    (hw : MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) w z) :
    ∃ a : E →ₗ[ℝ] ℝ,
      (differential (I.prod 𝓘(ℝ)) (J.prod 𝓘(ℝ)) (fun y => (ψ y.1, w y)) z).toLinearMap =
        ((differential I J ψ z.1).toLinearMap ∘ₗ LinearMap.fst ℝ E ℝ).prod
          (a ∘ₗ LinearMap.fst ℝ E ℝ +
            (differential (I.prod 𝓘(ℝ)) 𝓘(ℝ) w z (0, 1) : ℝ) • LinearMap.snd ℝ E ℝ) := by
  refine ⟨(differential (I.prod 𝓘(ℝ)) 𝓘(ℝ) w z).toLinearMap ∘ₗ LinearMap.inl ℝ E ℝ, ?_⟩
  have h := ((hψ.hasMFDerivAt.comp z (hasMFDerivAt_fst z)).prodMk hw.hasMFDerivAt).mfderiv
  rw [differential, show (fun y : F × ℝ => (ψ y.1, w y)) = fun y => ((ψ ∘ Prod.fst) y,
    w y) from rfl,
    h]
  refine LinearMap.ext fun v => Prod.ext rfl ?_
  show differential (I.prod 𝓘(ℝ)) 𝓘(ℝ) w z v = differential (I.prod 𝓘(ℝ)) 𝓘(ℝ) w z (v.1, 0) +
    (differential (I.prod 𝓘(ℝ)) 𝓘(ℝ) w z (0, 1) : ℝ) * v.2
  conv_lhs => rw [show v = (v.1, (0 : ℝ)) + v.2 • ((0 : E), (1 : ℝ)) by ext <;> simp]
  rw [map_add, map_smul, smul_eq_mul, mul_comm]

/-- A shear with positive speed along the line preserves the product orientations exactly when its
first entry preserves orientations. -/
theorem preservesOrientationAt_shear_iff (hψ : MDifferentiableAt I J ψ z.1)
    (hψb : Function.Bijective (differential I J ψ z.1))
    (hw : MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) w z)
    (hc : 0 < (differential (I.prod 𝓘(ℝ)) 𝓘(ℝ) w z (0, 1) : ℝ)) :
    PreservesOrientationAt (o.prod ManifoldOrientation.real) (o'.prod ManifoldOrientation.real)
      (fun y => (ψ y.1, w y)) z ↔ PreservesOrientationAt o o' ψ z.1 := by
  obtain ⟨a, ha⟩ := differential_shear hψ hw
  unfold PreservesOrientationAt
  rw [ha]
  exact ⟨preservesOrientation_of_triangular hψb a hc,
    fun h => preservesOrientation_triangular h a hc⟩

end Manifold

end Canon
