import Canon.StableMappingClass.Forget
import Canon.Surface.ToHomeoMod

/-!
# Forgetting marked points and forgetting smoothness

Marked points can be forgotten for mapping classes of diffeomorphisms and for mapping classes of
homeomorphisms.  Forgetting smoothness takes one homomorphism to the other.

## Main statement

* `StableMappingClass.toHomeoMod_forgetMarked`.
-/

open scoped Manifold ContDiff

namespace StableMappingClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S)

/-- `StableMappingClass.forgetMarked` and `Surface.HomeoMod.forget` agree: for a mapping class of
diffeomorphisms, forgetting the marked points and then smoothness gives the same class as
forgetting smoothness and then the marked points. -/
theorem toHomeoMod_forgetMarked (φ : Surface.Mod o P) :
    Surface.Mod.toHomeoMod o ∅ (forgetMarked o P φ) =
      Surface.HomeoMod.forget o P (Surface.Mod.toHomeoMod o P φ) := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  rfl

end StableMappingClass
