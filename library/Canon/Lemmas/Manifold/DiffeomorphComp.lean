import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Local diffeomorphisms and composition with a diffeomorphism

Composing a map with a diffeomorphism, on either side, does not change whether it is a local
diffeomorphism. These are the companions for `IsLocalDiffeomorphAt` and `IsLocalDiffeomorph` of
Mathlib's `Diffeomorph.contMDiff_comp_diffeomorph_iff` and
`Diffeomorph.contMDiff_diffeomorph_comp_iff`. They serve to move statements about a map between
a manifold and a copy of it charted over another model space, where the identity map is a
diffeomorphism.
-/

open scoped Manifold

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']
  {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {I' : ModelWithCorners 𝕜 E' H'} {J : ModelWithCorners 𝕜 F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] {n : WithTop ℕ∞}

/-- Composing on the right with a diffeomorphism `Φ` does not change whether a map is a local
diffeomorphism at a point: `f ∘ Φ` is one at `x` exactly when `f` is one at `Φ x`. -/
theorem isLocalDiffeomorphAt_comp_diffeomorph_iff (Φ : M ≃ₘ^n⟮I, I'⟯ M') {f : M' → N} {x : M} :
    IsLocalDiffeomorphAt I J n (f ∘ Φ) x ↔ IsLocalDiffeomorphAt I' J n f (Φ x) := by
  constructor
  · intro hf
    have h1 : IsLocalDiffeomorphAt I' I n Φ.symm (Φ x) := Φ.symm.isLocalDiffeomorph (Φ x)
    have h2 : IsLocalDiffeomorphAt I' J n ((f ∘ Φ) ∘ Φ.symm) (Φ x) :=
      IsLocalDiffeomorphAt.comp J N h1 (by simpa using hf)
    have h3 : (f ∘ Φ) ∘ Φ.symm = f := by
      funext y
      simp
    rwa [h3] at h2
  · intro hf
    exact IsLocalDiffeomorphAt.comp J N (Φ.isLocalDiffeomorph x) hf

/-- Composing on the left with a diffeomorphism `Φ` does not change whether a map is a local
diffeomorphism at a point. -/
theorem isLocalDiffeomorphAt_diffeomorph_comp_iff (Φ : M ≃ₘ^n⟮I, I'⟯ M') {g : N → M} {y : N} :
    IsLocalDiffeomorphAt J I' n (Φ ∘ g) y ↔ IsLocalDiffeomorphAt J I n g y := by
  constructor
  · intro hg
    have h2 : IsLocalDiffeomorphAt J I n (Φ.symm ∘ (Φ ∘ g)) y :=
      IsLocalDiffeomorphAt.comp I M hg (Φ.symm.isLocalDiffeomorph _)
    have h3 : Φ.symm ∘ (Φ ∘ g) = g := by
      funext z
      simp
    rwa [h3] at h2
  · intro hg
    exact IsLocalDiffeomorphAt.comp I' M' hg (Φ.isLocalDiffeomorph _)

/-- Composing on the right with a diffeomorphism does not change whether a map is a local
diffeomorphism. -/
theorem isLocalDiffeomorph_comp_diffeomorph_iff (Φ : M ≃ₘ^n⟮I, I'⟯ M') {f : M' → N} :
    IsLocalDiffeomorph I J n (f ∘ Φ) ↔ IsLocalDiffeomorph I' J n f := by
  constructor
  · intro hf y
    have h := Φ.isLocalDiffeomorphAt_comp_diffeomorph_iff.1 (hf (Φ.symm y))
    simpa using h
  · intro hf x
    exact Φ.isLocalDiffeomorphAt_comp_diffeomorph_iff.2 (hf (Φ x))

/-- Composing on the left with a diffeomorphism does not change whether a map is a local
diffeomorphism. -/
theorem isLocalDiffeomorph_diffeomorph_comp_iff (Φ : M ≃ₘ^n⟮I, I'⟯ M') {g : N → M} :
    IsLocalDiffeomorph J I' n (Φ ∘ g) ↔ IsLocalDiffeomorph J I n g :=
  forall_congr' fun _ => Φ.isLocalDiffeomorphAt_diffeomorph_comp_iff

end Diffeomorph
