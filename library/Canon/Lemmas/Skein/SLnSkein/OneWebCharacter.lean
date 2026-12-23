/-
The character of the stated skein algebra of 1-webs.
-/
import Canon.Skein.SLn.Stated

/-!
# The character of `1`-webs

For `n = 1` there is only one state and every relation equates a web with the empty one, so the
stated skein algebra has the character with the value `1` on every web.

## Main results

* `Skein.StatedSLnSkein.exists_algHom_mk_eq_one`: the character.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {R : Type*} [CommRing R]

/-- The stated skein algebra of `1`-webs has the character with the value `1` on every web. -/
theorem StatedSLnSkein.exists_algHom_mk_eq_one (o : Manifold.Orientation I S) (v : Rˣ) :
    ∃ φ : StatedSLnSkein 1 o R v →ₐ[R] R, ∀ W, φ (StatedSLnSkein.mk o R v W) = 1 := by
  let g : FreeAlgebra R (FramedWeb I S 1) →ₐ[R] R := FreeAlgebra.lift R fun _ => (1 : R)
  have hg : ∀ W, g (FreeAlgebra.ι R W) = 1 := fun W => FreeAlgebra.lift_ι_apply _ _
  refine ⟨RingQuot.liftAlgHom R ⟨g, fun {x y} h => ?_⟩,
    fun W => (RingQuot.liftAlgHom_mkAlgHom_apply R g _ _).trans (hg W)⟩
  rcases h with ⟨W, W', -, rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨W, W', W'', -, rfl, rfl⟩
  · rw [hg, hg]
  · rcases hc with (((⟨W, -, rfl⟩ | ⟨W, -, rfl⟩) | ⟨W, -, rfl⟩) | ⟨W₀, W, -, rfl⟩) |
      (((⟨b, W₀, W, -, rfl⟩ | ⟨b, i, j, W, -, rfl⟩) | ⟨b, W₀, W, -, rfl⟩) |
        ⟨b, i, j, W, -, rfl⟩) <;>
      simp [Finsupp.linearCombination_single, hg, FramedWeb.arcConstant,
        Subsingleton.elim _ (0 : Fin 1), Fin.rev]
  · rw [hg, map_one]
  · rw [map_mul, hg, hg, hg, mul_one]

end Skein
