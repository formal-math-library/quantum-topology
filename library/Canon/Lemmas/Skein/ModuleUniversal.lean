import Canon.Lemmas.Skein.ModuleLift

/-!
# The universal property of the Kauffman bracket skein module

The linear maps out of the Kauffman bracket skein module are the functions of framed links that are
invariant under isotopy and satisfy the two skein relations.

## Main results

* `Skein.SkeinModule.existsUnique_linearMap_iff`.
-/

open scoped Manifold ContDiff

namespace Skein.SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ)
  {N : Type*} [AddCommGroup N] [Module R N]

/-- **The universal property of the skein module.**  A function `f` of framed links extends to a
linear map on the skein module, and then to exactly one, if and only if it is invariant under
isotopy and satisfies `f L₊ = A • f L₀ + A⁻¹ • f L∞` for every skein triple and
`f (L ⊔ O) = -(A² + A⁻²) • f L` for every union with a trivial framed knot. -/
theorem existsUnique_linearMap_iff (f : FramedLink I M → N) :
    (∃! T : SkeinModule o R A →ₗ[R] N, ∀ L, T (mk o R A L) = f L) ↔
      (∀ L L' : FramedLink I M, L.IsotopicB L' → f L = f L') ∧
      (∀ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li →
        f Lp = (A : R) • f L0 + ((A⁻¹ : Rˣ) : R) • f Li) ∧
      ∀ L L' : FramedLink I M, IsTrivialUnion o L L' →
        f L' = -(((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • f L) := by
  simp only [pow_two]
  constructor
  · rintro ⟨T, hT, -⟩
    refine ⟨fun L L' h => ?_, fun Lp L0 Li h => ?_, fun L L' h => ?_⟩
    · rw [← hT, ← hT, mk_eq_of_isotopic o R A h]
    · rw [← hT, ← hT, ← hT, mk_skeinTriple o R A h, map_add, map_smul, map_smul]
    · rw [← hT, ← hT, mk_trivialUnion o R A h, map_neg, map_smul]
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨lift o R A f h₁ h₂ h₃, lift_mk o R A f h₁ h₂ h₃, fun T hT =>
      hom_ext o R A fun L => (hT L).trans (lift_mk o R A f h₁ h₂ h₃ L).symm⟩

end Skein.SkeinModule
