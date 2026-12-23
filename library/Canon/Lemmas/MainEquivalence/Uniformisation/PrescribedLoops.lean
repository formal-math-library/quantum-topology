import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.SimplePoleSpan
import Canon.Lemmas.MainEquivalence.Torsors.RationalPlaces
import Canon.Lemmas.MainEquivalence.Uniformisation.MovedFrames

/-!
# Bundles with given loops

For each loop at finitely many points of a curve there is a bundle with a rational frame that
differs by these loops from frames on the discs at the points of the curve.

## Main results

* `SatakeTheory.MainEquivalence.exists_forall_isLoop`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicSet ClassicalLanglands Opposite
open LanglandsStatement (hopfGroup)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {t : ∀ x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X, X.left.presheaf.stalk (ratPointImage x)}

/-- **Bundles with given loops.** -/
theorem exists_forall_isLoop (ht : ∀ x, IsUniformizerAt x (t x))
    {g : (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) → LoopGroup k H k}
    (hg : {x | g x ≠ 1}.Finite) :
    ∃ (T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k))))
      (s : RationalFrame X ⟨.of k k, T⟩),
      ∀ x, ∃ r : DiscFrame (ht x) ⟨.of k k, T⟩, IsLoop s r (g x) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset _, ∀ x ∉ S, g x = 1 :=
    ⟨hg.toFinset, fun x hx => by simpa using hx⟩
  induction S using Finset.induction_on generalizing g with
  | empty =>
    have : Infinite (Place k (FunctionField X)) := CurveField.infinite_place
    obtain ⟨x, -⟩ := FunctionField.exists_place_eq (Classical.arbitrary (Place k (FunctionField X)))
    obtain ⟨T, s, hr, h⟩ := exists_isLoop_eq_one_off (ht x) (1 : LoopGroup k H k)
    refine ⟨T, s, fun y => ?_⟩
    rw [hS y (Finset.notMem_empty y)]
    obtain rfl | hy := eq_or_ne y x
    · exact hr
    · exact h (ht y) hy
  | insert x S hx ih =>
    obtain ⟨T, s, h⟩ := ih (g := Function.update g x 1) (hg.subset fun y hy => by
      obtain rfl | hyx := eq_or_ne y x
      · exact (hy (Function.update_self _ _ _)).elim
      · simpa [Function.update_of_ne hyx] using hy) fun y hy => by
      obtain rfl | hyx := eq_or_ne y x
      · exact Function.update_self _ _ _
      · rw [Function.update_of_ne hyx]
        exact hS y (by simp [hyx, hy])
    obtain ⟨r, hr⟩ := h x
    rw [Function.update_self] at hr
    obtain ⟨F⟩ := Glueing.nonempty ((OffPoint.ofFrame (C := pointCover (ht x)) ⟨.of k k, T⟩ r.hom
      r.hom_proj).move (loopSection k H (.of k k) (g x)⁻¹))
    obtain ⟨s', h₁, h₂⟩ := exists_rationalFrame_move s F
    refine ⟨F.torsor, s', fun y => ?_⟩
    obtain rfl | hy := eq_or_ne y x
    · exact ⟨_, by simpa using h₁ 1 hr⟩
    · obtain ⟨r, hr⟩ := h y
      obtain ⟨r', hr'⟩ := h₂ (ht y) hy r
      rw [Function.update_of_ne hy] at hr
      exact ⟨r', hr' _ hr⟩

end SatakeTheory.MainEquivalence

end
