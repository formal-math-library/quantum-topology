/-
Local diffeomorphisms into open subsets.
-/
import Canon.Lemmas.Manifold.GluedManifold

/-!
# Local diffeomorphisms into open subsets

## Main results

* `Manifold.isLocalDiffeomorph_codRestrict_opens`: a local diffeomorphism with values in an open
  subset is a local diffeomorphism into the open subset.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {n : WithTop ℕ∞}

/-- A local diffeomorphism all of whose values lie in an open subset is a local diffeomorphism
into that open subset. -/
theorem isLocalDiffeomorph_codRestrict_opens {f : N → M} (hf : IsLocalDiffeomorph J I n f)
    (U : Opens M) (hU : ∀ x, f x ∈ U) :
    IsLocalDiffeomorph J I n fun x => (⟨f x, hU x⟩ : U) := by
  intro x
  obtain ⟨Φ, hx, hΦ⟩ := hf x
  obtain ⟨Ψ, hy, hΨ⟩ := isLocalDiffeomorph_subtype_val (I := I) (n := n) U ⟨f x, hU x⟩
  have hval : ∀ m ∈ Ψ.target, ((Ψ.symm m : U) : M) = m := fun m hm => by
    have h1 : Ψ.symm m ∈ Ψ.source := Ψ.symm.map_source hm
    rw [hΨ h1]
    exact Ψ.right_inv hm
  refine ⟨Φ.trans Ψ.symm, ⟨hx, ?_⟩, ?_⟩
  · change Φ x ∈ Ψ.target
    rw [← hΦ hx]
    have h1 : f x = Ψ ⟨f x, hU x⟩ := hΨ hy
    rw [h1]
    exact Ψ.map_source hy
  · rintro y ⟨hy1, hy2⟩
    have hy2' : Φ y ∈ Ψ.target := hy2
    apply Subtype.ext
    change f y = ((Ψ.symm (Φ y) : U) : M)
    rw [hval _ hy2', hΦ hy1]

end Manifold
