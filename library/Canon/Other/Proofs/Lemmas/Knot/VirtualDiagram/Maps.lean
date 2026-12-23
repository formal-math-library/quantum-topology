import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Basic
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Erasing crossings and mapping diagrams

A cycle of a diagram in which some crossings are erased is a cycle of the diagram itself, and its
intersection numbers change only by the straight passages through the erased crossings. A map of
points that commutes with the circles and respects the crossings, erased ones being allowed on the
source where the mate falls outside the image, keeps cycles and intersection numbers.
-/

noncomputable section

open Function

namespace Canon.PairedPoints

variable {Q : Type*} (G : PairedPoints Q) (τ : Equiv.Perm Q)

section Keep

variable (p : Q → Prop) [DecidablePred p] (hp : ∀ q, p (G.mate q) ↔ p q)

@[simp] lemma keep_mate (q : Q) : (G.keep p hp).mate q = if p q then G.mate q else q := rfl

@[simp] lemma keep_flips (q : Q) : (G.keep p hp).flips q = G.flips q := rfl

@[simp] lemma keep_weight (q : Q) : (G.keep p hp).weight q = G.weight q := rfl

/-- A cycle of the diagram with some crossings erased is a cycle of the diagram. -/
lemma cycles_keep_le : (G.keep p hp).cycles τ ≤ G.cycles τ := fun c hc => by
  refine (G.mem_cycles τ).2 fun q => ?_
  by_cases h : p q
  · have := ((G.keep p hp).mem_cycles τ).1 hc q
    simpa [netFlow_apply, h] using this
  · have h₁ := (G.keep p hp).apply_symm_of_mem_cycles τ hc (q := q) (by simp [h])
    have h₂ := (G.keep p hp).apply_symm_of_mem_cycles τ hc (q := G.mate q) (by simp [hp q, h])
    rw [netFlow_apply, h₁, h₂]; ring

/-- The straight passages through an erased visit. -/
def passTerm (q : Q) (a b : Q →₀ ℚ) : ℚ :=
  2 * G.weight q * (a q * b (G.mate q) - b q * a (G.mate q))

/-- On cycles of the diagram with erased crossings the two intersection numbers differ by the
straight passages through the erased visits. -/
lemma crossTerm_keep {a b : Q →₀ ℚ} (ha : a ∈ (G.keep p hp).cycles τ)
    (hb : b ∈ (G.keep p hp).cycles τ) (q : Q) :
    G.crossTerm τ q a b =
      (G.keep p hp).crossTerm τ q a b + if p q then 0 else G.passTerm q a b := by
  by_cases h : p q
  · simp [crossTerm, turnFlow_apply, totalFlow_apply, h]
  · have h' : (G.keep p hp).mate q = q := by simp [h]
    have hm : (G.keep p hp).mate (G.mate q) = G.mate q := by simp [hp q, h]
    rw [(G.keep p hp).crossTerm_eq_zero τ ha hb h', if_neg h, zero_add, crossTerm, passTerm]
    simp only [turnFlow_apply, totalFlow_apply,
      (G.keep p hp).apply_symm_of_mem_cycles τ ha hm,
      (G.keep p hp).apply_symm_of_mem_cycles τ hb hm]
    ring

/-- The two intersection numbers differ by the sum of the straight passages. -/
lemma inter_keep {a b : Q →₀ ℚ} (ha : a ∈ (G.keep p hp).cycles τ)
    (hb : b ∈ (G.keep p hp).cycles τ) :
    G.inter τ a b = (G.keep p hp).inter τ a b + ∑ᶠ q, if p q then 0 else G.passTerm q a b := by
  have hfin : (support fun q => if p q then 0 else G.passTerm q a b).Finite := by
    refine (a.support.finite_toSet.union (b.support.finite_toSet)).subset fun q hq => ?_
    by_contra hn
    simp only [Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff, not_or, not_not] at hn
    exact hq (by simp [passTerm, hn.1, hn.2])
  rw [inter_apply, inter_apply,
    ← finsum_add_distrib ((G.keep p hp).support_crossTerm_finite τ a b) hfin]
  exact finsum_congr (G.crossTerm_keep τ p hp ha hb)

end Keep

/-- A map of diagrams: injective on points, commuting with the circles, keeping the directions of
turning, and carrying mates to mates, except that a point on no crossing may go to a visit whose
mate lies outside the image. -/
structure Embeds {Q' : Type*} (G' : PairedPoints Q') (τ' : Equiv.Perm Q') (j : Q' → Q) : Prop where
  injective : Injective j
  map_next : ∀ q, j (τ' q) = τ (j q)
  map_flips : ∀ q, G.flips (j q) = G'.flips q
  map_mate : ∀ q, G.mate (j q) = j (G'.mate q) ∨ (G'.mate q = q ∧ G.mate (j q) ∉ Set.range j)

namespace Embeds

variable {G τ} {Q' : Type*} {G' : PairedPoints Q'} {τ' : Equiv.Perm Q'} {j : Q' → Q}
  (hj : G.Embeds τ G' τ' j)

include hj

lemma map_next_symm (q : Q') : τ.symm (j q) = j (τ'.symm q) := by
  rw [Equiv.symm_apply_eq, ← hj.map_next, Equiv.apply_symm_apply]

lemma symm_not_mem_range {x : Q} (h : x ∉ Set.range j) : τ.symm x ∉ Set.range j := by
  rintro ⟨q, hq⟩
  exact h ⟨τ' q, by rw [hj.map_next, hq, Equiv.apply_symm_apply]⟩

lemma apply_map (c : Q' →₀ ℚ) (q : Q') : Finsupp.mapDomain j c (j q) = c q :=
  Finsupp.mapDomain_apply hj.injective _ _

omit hj in
lemma apply_of_not_mem (c : Q' →₀ ℚ) {x : Q} (h : x ∉ Set.range j) :
    Finsupp.mapDomain j c x = 0 :=
  Finsupp.mapDomain_of_notMem_range c x h

lemma apply_symm_map (c : Q' →₀ ℚ) (q : Q') :
    Finsupp.mapDomain j c (τ.symm (j q)) = c (τ'.symm q) := by
  rw [hj.map_next_symm, hj.apply_map]

/-- Maps of diagrams carry cycles to cycles. -/
lemma map_mem_cycles {c : Q' →₀ ℚ} (hc : c ∈ G'.cycles τ') :
    Finsupp.mapDomain j c ∈ G.cycles τ := by
  refine (G.mem_cycles τ).2 fun x => ?_
  have main : ∀ q, G.netFlow τ (j q) (Finsupp.mapDomain j c) = 0 := fun q => by
    rw [netFlow_apply, hj.apply_map, hj.apply_symm_map]
    rcases hj.map_mate q with h | ⟨hq, h⟩
    · rw [h, hj.apply_map, hj.apply_symm_map, ← netFlow_apply, (G'.mem_cycles τ').1 hc]
    · rw [apply_of_not_mem c h, apply_of_not_mem c (hj.symm_not_mem_range h),
        G'.apply_symm_of_mem_cycles τ' hc hq]
      ring
  by_cases hx : x ∈ Set.range j
  · obtain ⟨q, rfl⟩ := hx; exact main q
  by_cases hm : G.mate x ∈ Set.range j
  · obtain ⟨q, hq⟩ := hm
    rw [← G.mate_mate x, ← hq, netFlow_mate]; exact main q
  · rw [netFlow_apply, apply_of_not_mem c hx, apply_of_not_mem c hm,
      apply_of_not_mem c (hj.symm_not_mem_range hx), apply_of_not_mem c (hj.symm_not_mem_range hm)]
    ring

/-- Maps of diagrams keep intersection numbers. -/
lemma inter_map {a b : Q' →₀ ℚ} (ha : a ∈ G'.cycles τ') (hb : b ∈ G'.cycles τ') :
    G.inter τ (Finsupp.mapDomain j a) (Finsupp.mapDomain j b) = G'.inter τ' a b := by
  set a' := Finsupp.mapDomain j a
  set b' := Finsupp.mapDomain j b
  have hout : ∀ x, x ∉ Set.range j → G.crossTerm τ x a' b' = 0 := fun x hx => by
    by_cases hm : G.mate x ∈ Set.range j
    · obtain ⟨q, hq⟩ := hm
      have hmate : G.mate (j q) = x := by rw [hq, G.mate_mate]
      rcases hj.map_mate q with h | ⟨h, -⟩
      · exact (hx ⟨G'.mate q, by rw [← h, hmate]⟩).elim
      · simp only [a', b', crossTerm, turnFlow_apply, totalFlow_apply, apply_of_not_mem _ hx,
          ← hq, hj.apply_map, hj.apply_symm_map, G'.apply_symm_of_mem_cycles τ' ha h,
          G'.apply_symm_of_mem_cycles τ' hb h]
        ring
    · simp [a', b', crossTerm, turnFlow_apply, totalFlow_apply, apply_of_not_mem _ hx,
        apply_of_not_mem _ hm, apply_of_not_mem _ (hj.symm_not_mem_range hm)]
  have hin : ∀ q, G.crossTerm τ (j q) a' b' = G'.crossTerm τ' q a b := fun q => by
    rcases hj.map_mate q with h | ⟨hq, h⟩
    · simp only [a', b', crossTerm, turnFlow_apply, totalFlow_apply, h, hj.apply_map,
        hj.apply_symm_map, weight, hj.map_flips]
    · rw [G'.crossTerm_eq_zero τ' ha hb hq]
      simp only [a', b', crossTerm, turnFlow_apply, totalFlow_apply, hj.apply_map,
        apply_of_not_mem _ h, apply_of_not_mem _ (hj.symm_not_mem_range h)]
      ring
  rw [inter_apply, inter_apply, ← finsum_congr hin,
    ← finsum_mem_range (f := fun x => G.crossTerm τ x a' b') hj.injective]
  classical
  refine finsum_congr fun x => ?_
  by_cases h : x ∈ Set.range j
  · rw [finsum_eq_if, if_pos h]
  · rw [finsum_eq_if, if_neg h, hout x h]

end Embeds

end Canon.PairedPoints
