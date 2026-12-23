import Canon.CategoryTheory.Monoidal.TensorCategory.GrCategory
import Canon.HigherFusion.FusionTwo.GradedTwoVect.Cocycle
import Canon.Lemmas.GroupCohomology.Cocycle

/-!
# The three forms of a 3-cocycle of a group

Let a group `G` act by automorphisms on a commutative group `M`, written multiplicatively. The
library has cocycles of every degree `n`, functions on `Fin n → G`, and twice those of degree `3`:
as maps on `G × G × G`, with an action, and as functions of three arguments, normalised by
`ω g 1 h = 1`. They are the same.

* `isMulActionCocycle₃_iff`: the maps on `G × G × G` are the cocycles of degree `3`.
* `isNormalizedMulCocycle₃_iff`: a 3-cocycle with `ω g 1 h = 1` is `1` as soon as one of its three
  arguments is, so that it is a normalised cocycle in the sense of every degree.
* `isNormalized₃_iff`: so is one with `ω g 1 1 = 1` and `ω 1 1 g = 1`.
-/

open groupCohomology

namespace SharedLemmasB.ThreeCocycles

variable {G M : Type*} [Group G] [CommGroup M]

/-- **A 3-cocycle on `G × G × G`** for the action through `ρ` is a cocycle of degree `3`. -/
theorem isMulActionCocycle₃_iff (ρ : G →* MulAut M) (ω : G × G × G → M) :
    (letI := MulAction.compHom M ρ; IsMulActionCocycle₃ ω) ↔
      IsMulCocycleOf ρ fun g : Fin 3 → G => ω (g 0, g 1, g 2) := by
  rw [isMulCocycleOf_three_iff]
  let _ : MulAction G M := MulAction.compHom M ρ
  exact ⟨fun h => h.cocycle, fun h => ⟨h⟩⟩

/-- **A normalised 3-cocycle** is `1` on every triple with an entry `1`. -/
theorem isNormalizedMulCocycle₃_iff (ω : G → G → G → M) :
    IsNormalizedMulCocycle₃ ω ↔
      HigherFusion.IsNormalizedCocycle fun g : Fin 3 → G => ω (g 0) (g 1) (g 2) := by
  constructor
  · rintro ⟨h, h1⟩
    refine ⟨h.isMulCocycleOf, fun g ⟨i, hi⟩ => ?_⟩
    fin_cases i
    · have := h 1 1 (g 1) (g 2)
      simp_all
    · exact (congrArg (ω (g 0) · (g 2)) hi).trans (h1 _ _)
    · have := h (g 0) (g 1) 1 1
      simp_all
  · intro h
    exact ⟨h.isMulCocycleOf.isMulCocycle₃B, fun g k => h.apply_eq_one ![g, 1, k] ⟨1, rfl⟩⟩

/-- The other normalisation, `ω g 1 1 = 1` and `ω 1 1 g = 1`, is the same for a 3-cocycle. -/
theorem isNormalized₃_iff {ω : G → G → G → M} (h : IsMulCocycle₃B ω) :
    (IsNormalized₃ fun p : G × G × G => ω p.1 p.2.1 p.2.2) ↔ IsNormalizedMulCocycle₃ ω :=
  ⟨fun h1 => ⟨h, fun g k => (h.map_one_mid g k).trans
      ((congrArg₂ (· * ·) (h1 g).1 (h1 k).2).trans (one_mul 1))⟩,
    fun h1 g => ⟨h1.2 g 1, h1.2 1 g⟩⟩

end SharedLemmasB.ThreeCocycles
