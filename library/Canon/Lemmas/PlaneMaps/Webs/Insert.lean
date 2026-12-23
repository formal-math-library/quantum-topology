/-
A closed part of a graph on the sphere is moved to its outside.
-/
import Canon.Lemmas.PlaneMaps.Cyclic

/-!
# Closed parts of a graph on the sphere

A closed part between the strands of a graph on the sphere may be moved away from all of them.

## Main results

* `CategoryTheory.PivotalCategoryB.exists_forall_mk_eq`: the part stands below a drawing that does
  not depend on it.
-/

open CategoryTheory MonoidalCategory StringDiagram Autonomous BordismPresentation.StringNets

universe r w t v u

namespace BordismPresentation.StringNets.LetterPairing

variable {ι : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] {o : ι → C} {flip : ι → ι}
  {P : LetterPairing o flip}

/-- On the sphere a closed value between the legs of a value may be moved away from the legs. -/
theorem IsSpherical.exists_forall_closed_eq (hP : P.IsCyclic) {T : Type r}
    {Φ : (listObj o [] ⟶ listObj o []) → T} (hΦ : P.IsSpherical Φ) :
    ∀ (p q : List ι) {L M : List ι} (h : L = p ++ ([] ++ q)) (e : M = revFlip flip L)
      (g : listObj o [] ⟶ listObj o L) (c : listObj o [] ⟶ listObj o M),
      ∃ w : listObj o [] ⟶ listObj o [], ∀ m : listObj o [] ⟶ listObj o [],
        Φ (P.closed e (g ≫ inWord p q h h m) c) = Φ (m ≫ w)
  | [], q, L, M, h, e, g, c => by
    obtain rfl : L = q := h
    refine ⟨P.closed e g c, fun m => ?_⟩
    have hg : g ≫ inWord [] L rfl rfl m = m ≫ g := by
      rw [← inWord_exchange_values (A := []) rfl (by simp) rfl rfl m g, inWord_whole]
      simp
    rw [closed, closed, hg, Category.assoc]
  | a :: p, q, L, M, h, e, g, c => by
    have h' : L = [a] ++ (p ++ ([] ++ q)) := h
    have k : M = revFlip flip (p ++ ([] ++ q)) ++ revFlip flip [a] := by rw [e, h', revFlip_append]
    obtain ⟨w, hw⟩ := hΦ.exists_forall_closed_eq hP p (q ++ [a]) (by simp) (by simp)
      (P.turn [a] (p ++ ([] ++ q)) h' rfl g)
      (P.turn (revFlip flip (p ++ ([] ++ q))) (revFlip flip [a]) k rfl c)
    refine ⟨w, fun m => ?_⟩
    rw [← hw, ← P.turn_comp (U := [a]) (T := p) (W := q) (A := a :: p) h' rfl h' rfl h h rfl _ _ rfl
      rfl rfl]
    exact hΦ.closed_turn hP _ _ _ _ _ _ _ _

end BordismPresentation.StringNets.LetterPairing

namespace CategoryTheory.PivotalCategoryB

open GraphParts

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  {obj : L → C} {K : Empty → SignedCoupon obj}

/-- A closed drawing between two ends of a row. -/
def putBetween (p q : List (L × Bool)) (M : drawingRow K [] ⟶ drawingRow K []) :
    drawingRow K (p ++ q) ⟶ drawingRow K (p ++ q) :=
  (leftStrands p).map ((rightStrands q).map M)

/-- **A closed part of a graph on the sphere is moved to its outside**: the part stands below a
drawing that does not depend on it. -/
theorem exists_forall_mk_eq [PivotalCategoryB C] (p q : List (L × Bool))
    (A : drawingRow K [] ⟶ drawingRow K (p ++ q)) (B : drawingRow K (p ++ q) ⟶ drawingRow K []) :
    ∃ D : drawingRow K [] ⟶ drawingRow K [], ∀ M : drawingRow K [] ⟶ drawingRow K [],
      Quot.mk (SphereMove K) (A ≫ putBetween p q M ≫ B) = Quot.mk (SphereMove K) (M ≫ D) := by
  obtain ⟨w, hw⟩ := (graphPairing_isSpherical K).exists_forall_closed_eq (graphPairing_isCyclic K)
    p q rfl (List.append_nil _) (wordPart K A) ((graphPairing K).unbend (wordPart K B))
  obtain ⟨D, rfl⟩ := exists_wordPart w
  refine ⟨D, fun M => ?_⟩
  rw [← graph_wordPart, ← graph_wordPart, wordPart_comp K M, ← hw, LetterPairing.closed,
    LetterPairing.bend_unbend, Category.assoc, ← wordPart_strands]
  exact congrArg _ ((wordPart_comp K A _).trans (congrArg _ (wordPart_comp K _ B)))

end CategoryTheory.PivotalCategoryB
