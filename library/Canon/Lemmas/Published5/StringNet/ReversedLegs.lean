import Canon.Lemmas.BordismPresentation.StringNet.Moves.EraseData
import Canon.Lemmas.BordismPresentation.StringNet.ReversedAgree
import Canon.Lemmas.Published5.StringNet.StrandPieces

/-!
# Legs in the other direction

When all edges of a graph with legs are reversed, its legs run in the other direction and have dual
colours.

## Main definitions and results

* `Published5.StringNet.reverseStrand`: a coloured strand in the other direction.
* `Published5.StringNet.agreeOutside_reverse_strands`: the graph of the strands.
* `Published5.StringNet.isLegFamily_reverse`: the legs of reversed graphs.
-/

namespace Published5.StringNet

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets
open scoped Manifold

universe s v u

variable {C : Type u} {S : Type s}

/-- A coloured strand in the other direction, with the colour `D X` for the dual of `X`. -/
def reverseStrand (D : C → C) (p : (ℝ → S) × C) : (ℝ → S) × C :=
  (fun t => p.1 (1 - t), D p.2)

/-- Legs in the other direction are legs. -/
theorem isLegFamily_reverse [TopologicalSpace S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {U : Set S} {V : List ((ℝ → S) × C)}
    (h : IsLegFamily U V) (D : C → C) : IsLegFamily U (V.map (reverseStrand D)) := by
  have hr : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hi : ∀ p : (ℝ → S) × C, (reverseStrand D p).1 '' Icc 0 1 ⊆ p.1 '' Icc 0 1 := by
    rintro p _ ⟨t, ht, rfl⟩
    exact mem_image_of_mem _ (hr ht)
  refine ⟨h.1, List.pairwise_map.2 (h.2.1.imp fun {p q} hpq => hpq.mono (hi p) (hi q)), ?_⟩
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  intro p hp
  obtain ⟨h1, h2, h3⟩ := h.2.2 p hp
  refine ⟨isPLPath_reverse h1, fun t ht t' ht' he => ?_, ?_⟩
  · have : 1 - t = 1 - t' := h2 (hr ht) (hr ht') he
    linarith
  · simpa [reverseStrand] using h3.symm

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [Preadditive C] {D : C → C} (θ : ∀ X : C, (Xᘁ : C) ≅ D X)

/-- **The graph of strands in the other direction.** -/
theorem agreeOutside_reverse_strands (V : List ((ℝ → S) × C)) (K : Set S) :
    (reverseData θ (strands V)).AgreeOutside (strands (V.map (reverseStrand D))) K := by
  have hl : V.length = (V.map (reverseStrand D)).length := (List.length_map ..).symm
  have hp : ∀ i : Fin V.length, (V.map (reverseStrand D))[Fin.cast hl i] = reverseStrand D V[i] :=
    fun i => List.getElem_map _
  have key : ∀ (i : Fin V.length) (b : Bool),
      (strands (V.map (reverseStrand D))).vertex (strandEnd _ (Fin.cast hl i) (!b)) =
        (reverseData θ (strands V)).vertex (strandEnd V i b) ∧
      (reverseData θ (strands V)).halfEdges (strandEnd V i b) = [(i, !b)] ∧
      (reverseData θ (strands V)).ends (strandEnd V i b) =
        (strands (V.map (reverseStrand D))).ends (strandEnd _ (Fin.cast hl i) (!b)) ∧
      (reverseData θ (strands V)).vertexColour (strandEnd V i b) = 0 ∧
      ∀ t, (strands (V.map (reverseStrand D))).germ (Fin.cast hl i, !b) t =
        (reverseData θ (strands V)).germ (i, !b) t := by
    intro i b
    have h1 : (reverseData θ (strands V)).halfEdges (strandEnd V i b) = [(i, !b)] :=
      congrArg (List.map fun a : Fin V.length × Bool => (a.1, !a.2)) (halfEdges_strandEnd V i b)
    refine ⟨?_, h1, ?_, Limits.zero_comp, fun t => congrFun (congrArg Prod.fst (hp i)) _⟩
    · refine (vertex_strandEnd _ _ _).trans ((congrFun (congrArg Prod.fst (hp i)) _).trans
        (Eq.trans ?_ (vertex_strandEnd V i b).symm))
      cases b <;> simp [reverseStrand]
    · refine (congrArg (List.map fun a : Fin V.length × Bool => (D V[a.1].2, a.2)) h1).trans
        (Eq.trans ?_ (congrArg (List.map fun a : Fin (V.map (reverseStrand D)).length × Bool =>
          ((V.map (reverseStrand D))[a.1].2, a.2)) (halfEdges_strandEnd _ _ _)).symm)
      exact congrArg (fun X => [(X, !b)]) (congrArg Prod.snd (hp i)).symm
  constructor
  · refine occursOutside_of_affine (fun i a b h0 hab h1 _ => ⟨Fin.cast hl i, 0, 1, one_pos,
      by linarith, by linarith, congrArg Prod.snd (hp i), fun t _ => ?_⟩) fun v _ => ?_
    · rw [zero_add, one_mul]
      exact congrFun (congrArg Prod.fst (hp i)) t
    · obtain ⟨i, b, rfl⟩ := exists_strandEnd V v
      obtain ⟨h1, h2, h3, h4, h5⟩ := key i b
      refine ⟨_, h1, h3, ?_, fun n a ha => ?_⟩
      · rw [h4]
        exact Limits.zero_comp
      · rw [h2] at ha
        obtain ⟨rfl, rfl⟩ : n = 0 ∧ (i, !b) = a := by
          rcases n with _ | n
          exacts [⟨rfl, Option.some.inj ha⟩, nomatch ha]
        refine ⟨(Fin.cast hl i, !b), by rw [halfEdges_strandEnd]; rfl, 1, one_pos, fun t _ _ => ?_⟩
        rw [one_mul]
        exact h5 t
  · refine occursOutside_of_affine (fun i a b h0 hab h1 _ => ⟨Fin.cast hl.symm i, 0, 1, one_pos,
      by linarith, by linarith, (congrArg Prod.snd (hp (Fin.cast hl.symm i))).symm, fun t _ => ?_⟩)
      fun v _ => ?_
    · rw [zero_add, one_mul]
      exact (congrFun (congrArg Prod.fst (hp (Fin.cast hl.symm i))) t).symm
    · obtain ⟨i, b, rfl⟩ := exists_strandEnd _ v
      obtain ⟨i, rfl⟩ : ∃ j, Fin.cast hl j = i := ⟨Fin.cast hl.symm i, rfl⟩
      obtain ⟨b, rfl⟩ : ∃ b', (!b') = b := ⟨!b, Bool.not_not b⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := key i b
      refine ⟨_, h1.symm, h3.symm, ?_, fun n a ha => ?_⟩
      · rw [h4]
        exact Limits.zero_comp
      · rw [halfEdges_strandEnd] at ha
        obtain ⟨rfl, rfl⟩ : n = 0 ∧ (Fin.cast hl i, !b) = a := by
          rcases n with _ | n
          exacts [⟨rfl, Option.some.inj ha⟩, nomatch ha]
        refine ⟨(i, !b), by rw [h2]; rfl, 1, one_pos, fun t _ _ => ?_⟩
        rw [one_mul]
        exact (h5 t).symm

end Published5.StringNet
