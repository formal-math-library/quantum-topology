import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.Kahler

/-!
# The paths of almost complex structures for Floer's equation

In a closed Kähler submanifold of a Hermitian space the paths that Floer's equation admits are the
smooth paths of almost complex structures that are compatible with the Kähler form and agree with
the complex structure of the submanifold outside a compact set.

## Main result

* `EmbeddedKahler.isFloerPath_iff`
-/

open Set HeegaardFloer FloerAnalysis SeidelSmith
open scoped Manifold ContDiff

namespace EmbeddedKahler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E}

/-- **The paths of Floer's equation** are the smooth paths of almost complex structures that are
compatible with the Kähler form and agree with the given complex structure outside a compact
set. -/
theorem isFloerPath_iff (hι : @IsKahlerEmbedding E _ _ d M _ _ ι)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} :
    IsFloerPath ι J ↔ IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ x, ∀ v w : Fin d → ℂ,
        kahlerForm ι x (J s x v) (J s x w) = kahlerForm ι x v w ∧
          (v ≠ 0 → 0 < kahlerForm ι x v (J s x v))) ∧
      ∃ K : Set M, IsCompact K ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∉ K, J s x = complexStructure M x :=
  ⟨fun h => ⟨h.1, h.2.1, exists_eq_complexStructure h⟩, fun ⟨h, h', K, hK, hJ⟩ =>
    ⟨h, h', ⟨K, hK, fun s hs x hx => (eq_complexStructure_iff hι).1 (hJ s hs x hx)⟩, hι⟩⟩

end EmbeddedKahler
