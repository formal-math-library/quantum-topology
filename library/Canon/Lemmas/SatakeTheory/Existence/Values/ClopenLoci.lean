import Canon.Lemmas.LanglandsTheory.Kashiwara.Equations

/-!
# Loci that are open and closed

Let the maps of a prestack in groupoids keep and reflect a set of points.  Over algebras that are
not zero the set is cut out, with complementary locus its complement, and so is its intersection
with any cut-out locus.

## Main results

* `SatakeTheory.cutOut_inter`: the intersection with a cut-out locus.
* `SatakeTheory.cutOut_clopen`: the set is cut out.
-/

universe u

open CategoryTheory DerivedGeometry
open LanglandsTheory.Kashiwara (CutOut)

namespace SatakeTheory

variable {k : Type u} [CommRing k] {W : ClassicalPrestack k} {S L M : Set W.obj}
  (hS : ∀ {a b : W.obj}, (a ⟶ b) → (a ∈ S ↔ b ∈ S))

include hS

/-- **A cut-out locus meets a set of points that maps keep and reflect** in one. -/
theorem cutOut_inter (h : CutOut W L M) :
    CutOut W {a | (Nontrivial (W.p.obj a) → a ∈ S) ∧ a ∈ L}
      {a | (Nontrivial (W.p.obj a) → a ∉ S) ∨ a ∈ M} := by
  have h₀ (b : W.obj) : ¬Nontrivial (W.p.obj b) ↔ (1 : W.p.obj b) = 0 :=
    not_nontrivial_iff_subsingleton.trans (subsingleton_iff_zero_eq_one.symm.trans eq_comm)
  have h₁ (b : W.obj) (hb : IsReduced (W.p.obj b)) (hb₀ : (1 : W.p.obj b) = 0) :
      b ∈ L ∧ b ∈ M := by
    have := subsingleton_of_zero_eq_one hb₀.symm
    obtain ⟨t, ht⟩ := h b hb
    exact ⟨(ht b (𝟙 b) hb).1.2 fun _ _ => Subsingleton.elim _ _,
      (ht b (𝟙 b) hb).2.2 (Subsingleton.elim _ _)⟩
  intro a ha
  by_cases haS : a ∈ S
  · obtain ⟨t, ht⟩ := h a ha
    refine ⟨t, fun b φ hb => ?_⟩
    rw [← (ht b φ hb).1, ← (ht b φ hb).2]
    simpa [(hS φ).1 haS, h₀] using fun h => (h₁ b hb h).2
  · refine ⟨{1}, fun b φ hb => ?_⟩
    simpa [mt (hS φ).2 haS, h₀] using fun h => (h₁ b hb h).1

/-- **Sets of points that maps keep and reflect are cut out.** -/
theorem cutOut_clopen :
    CutOut W {a | Nontrivial (W.p.obj a) → a ∈ S} {a | Nontrivial (W.p.obj a) → a ∉ S} := by
  have h₀ (b : W.obj) : ¬Nontrivial (W.p.obj b) ↔ (1 : W.p.obj b) = 0 :=
    not_nontrivial_iff_subsingleton.trans (subsingleton_iff_zero_eq_one.symm.trans eq_comm)
  intro a _
  by_cases haS : a ∈ S
  · exact ⟨∅, fun b φ _ => by simp [(hS φ).1 haS, Ideal.eq_top_iff_one, h₀]⟩
  · exact ⟨{1}, fun b φ _ => by simp [mt (hS φ).2 haS, h₀]⟩

end SatakeTheory
