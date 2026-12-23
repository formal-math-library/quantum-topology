import Canon.Other.Proofs.Lemmas.Knot.Erasure
import Canon.Other.Proofs.Lemmas.LinkHomology.ContractedCircles
import Canon.Other.Proofs.Lemmas.LinkHomology.Transport

/-!
# Smoothing away a bigon

If `a` gets the `A`- and `b` the `B`-smoothing, the two corners of a removable bigon whose side
from `(a, s)` starts on the lower strand join the four outer ends in the same pairs as straight
passage does: exchanging the two ends of the sides at each corner turns one into the other. So the
circles of that mixed state that meet no other crossing are as many as the free circles left when
the bigon is erased.
-/

namespace Canon.UnorientedDiagram

open Equiv (swap)

variable (D : UnorientedDiagram)

/-- Steps through `a` and `b` by the smoothing in which `b` alone has the `B`-smoothing, and
stays put at the other crossings. -/
def bigonStep (a b : Fin D.numCrossings) (x : Fin D.numCrossings × Fin 4) :
    Fin D.numCrossings × Fin 4 :=
  if x.1 ∈ ({a, b} : Finset _) then D.smoothPartner {b} x else x

/-- Exchanges the two ends of the sides of a bigon at each of its corners. -/
def bigonSwap (a b : Fin D.numCrossings) (s t : Fin 4) :
    Equiv.Perm (Fin D.numCrossings × Fin 4) :=
  swap (a, s) (a, s + 3) * swap (b, t) (b, t + 1)

variable {D} {D₀ : UnorientedDiagram} {a b : Fin D.numCrossings} {s t : Fin 4}
  {e : Fin D₀.numCrossings → Fin D.numCrossings}

theorem bigonSwap_of_ne {x : Fin D.numCrossings × Fin 4} (ha : x.1 ≠ a) (hb : x.1 ≠ b) :
    D.bigonSwap a b s t x = x := by
  have h : ∀ (c : Fin D.numCrossings) (u : Fin 4), x.1 ≠ c → x ≠ (c, u) := fun c u hc h =>
    hc (congrArg Prod.fst h)
  rw [bigonSwap, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (h b _ hb) (h b _ hb),
    Equiv.swap_apply_of_ne_of_ne (h a _ ha) (h a _ ha)]

theorem bigonSwap_left (hab : a ≠ b) (u : Fin 4) :
    D.bigonSwap a b s t (a, u) = (a, swap s (s + 3) u) := by
  rw [bigonSwap, Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (a := (b, t)) (x := (a, u)) (by simp [hab]) (by simp [hab])]
  exact (Prod.mk_right_injective a).swap_apply _ _ _

theorem bigonSwap_right (hab : a ≠ b) (u : Fin 4) :
    D.bigonSwap a b s t (b, u) = (b, swap t (t + 1) u) := by
  rw [bigonSwap, Equiv.Perm.mul_apply, (Prod.mk_right_injective b).swap_apply,
    Equiv.swap_apply_of_ne_of_ne (by simp [hab.symm]) (by simp [hab.symm])]

theorem bigonSwap_bigonSwap (hab : a ≠ b) (x : Fin D.numCrossings × Fin 4) :
    D.bigonSwap a b s t (D.bigonSwap a b s t x) = x := by
  obtain ⟨c, u⟩ := x
  by_cases ha : c = a
  · subst ha; rw [bigonSwap_left hab, bigonSwap_left hab, Equiv.swap_apply_self]
  by_cases hb : c = b
  · subst hb; rw [bigonSwap_right hab, bigonSwap_right hab, Equiv.swap_apply_self]
  rw [bigonSwap_of_ne (x := (c, u)) ha hb, bigonSwap_of_ne (x := (c, u)) ha hb]

theorem IsBigon.bigonSwap_edge (h : D.IsBigon a b s t) (x : Fin D.numCrossings × Fin 4) :
    D.bigonSwap a b s t (D.edge x) = D.edge (D.bigonSwap a b s t x) := by
  obtain ⟨hab, h₁, h₂, -⟩ := h
  have h₁' : D.edge (b, t) = (a, s) := by rw [← h₁, D.edge_edge]
  have h₂' : D.edge (b, t + 1) = (a, s + 3) := by rw [← h₂, D.edge_edge]
  have inner : ∀ y : Fin D.numCrossings × Fin 4,
      y = (a, s) ∨ y = (a, s + 3) ∨ y = (b, t) ∨ y = (b, t + 1) →
        D.bigonSwap a b s t (D.edge y) = D.edge (D.bigonSwap a b s t y) := by
    rintro y (rfl | rfl | rfl | rfl) <;>
      simp [bigonSwap_left hab, bigonSwap_right hab, h₁, h₂, h₁', h₂']
  by_cases hx : x = (a, s) ∨ x = (a, s + 3) ∨ x = (b, t) ∨ x = (b, t + 1)
  · exact inner x hx
  have hx' : ¬ (D.edge x = (a, s) ∨ D.edge x = (a, s + 3) ∨ D.edge x = (b, t) ∨
      D.edge x = (b, t + 1)) := by
    rintro (h | h | h | h) <;> refine hx ?_ <;> rw [← D.edge_edge x, h] <;>
      simp [h₁, h₂, h₁', h₂']
  simp only [not_or] at hx hx'
  rw [bigonSwap, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne hx'.2.2.1 hx'.2.2.2,
    Equiv.swap_apply_of_ne_of_ne hx'.1 hx'.2.1,
    Equiv.swap_apply_of_ne_of_ne hx.2.2.1 hx.2.2.2,
    Equiv.swap_apply_of_ne_of_ne hx.1 hx.2.1]

theorem IsBigon.bigonSwap_passThrough (h : D.IsBigon a b s t) (hs : (s : ℕ) % 2 = 0)
    (x : Fin D.numCrossings × Fin 4) :
    D.bigonSwap a b s t (D.passThrough {a, b} x) =
      D.bigonStep a b (D.bigonSwap a b s t x) := by
  obtain ⟨hab, -, -, hpar⟩ := h
  have ht : (t : ℕ) % 2 = 0 := hpar.symm.trans hs
  obtain ⟨c, u⟩ := x
  by_cases ha : c = a
  · subst ha
    simp only [passThrough, bigonStep, opposite, smoothPartner, bigonSwap_left hab,
      Finset.mem_insert_self, if_true, Finset.mem_singleton, hab, if_false, Prod.mk.injEq,
      true_and]
    clear ht hpar
    revert s u
    decide
  by_cases hb : c = b
  · subst hb
    simp only [passThrough, bigonStep, opposite, smoothPartner, bigonSwap_right hab,
      Finset.mem_insert_of_mem, Finset.mem_singleton_self, if_true, Prod.mk.injEq, true_and]
    clear hs hpar
    revert t u
    decide
  have hS : c ∉ ({a, b} : Finset _) := by simp [ha, hb]
  simp [passThrough, bigonStep, bigonSwap_of_ne (x := (c, u)) ha hb, hS]

/-- The mixed smoothing joins two slots exactly if passage joins their images. -/
theorem IsBigon.bigonStep_rel_iff (h : D.IsBigon a b s t) (hs : (s : ℕ) % 2 = 0)
    (x y : Fin D.numCrossings × Fin 4) :
    generatedSetoid D.edge (D.bigonStep a b) x y ↔
      D.throughSetoid {a, b} (D.bigonSwap a b s t x) (D.bigonSwap a b s t y) := by
  constructor <;> intro hxy
  · refine generatedSetoid_map (D.bigonSwap a b s t) (fun z => ?_) (fun z => ?_) hxy
    · exact .rel _ _ (Or.inl (h.bigonSwap_edge z).symm)
    · refine .rel _ _ (Or.inr ?_)
      rw [← (D.bigonSwap a b s t).injective.eq_iff, h.bigonSwap_passThrough hs,
        bigonSwap_bigonSwap h.1, bigonSwap_bigonSwap h.1]
  · have := generatedSetoid_map (f' := D.edge) (g' := D.bigonStep a b) (D.bigonSwap a b s t)
      (fun z => .rel _ _ (Or.inl (h.bigonSwap_edge z).symm))
      (fun z => .rel _ _ (Or.inr (h.bigonSwap_passThrough hs z).symm)) hxy
    rwa [bigonSwap_bigonSwap h.1, bigonSwap_bigonSwap h.1] at this

theorem bigonSwap_map (he : D.IsErasure {a, b} D₀ e) (y : Fin D₀.numCrossings × Fin 4) :
    D.bigonSwap a b s t (Prod.map e id y) = Prod.map e id y := by
  have := he.apply_not_mem y.1
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
  exact bigonSwap_of_ne this.1 this.2

/-- The two ends of an edge left by erasing the bigon are joined by the mixed smoothing at the
corners. -/
theorem IsBigon.bigonStep_rel_edge (h : D.IsBigon a b s t) (hs : (s : ℕ) % 2 = 0)
    (he : D.IsErasure {a, b} D₀ e) (y : Fin D₀.numCrossings × Fin 4) :
    generatedSetoid D.edge (D.bigonStep a b) (Prod.map e id y)
      (Prod.map e id (D₀.edge y)) := by
  rw [h.bigonStep_rel_iff hs, bigonSwap_map he, bigonSwap_map he]
  exact he.rel y

theorem isStopAt_bigonStep (hab : a ≠ b) (he : D.IsErasure {a, b} D₀ e)
    {B : Finset (Fin D.numCrossings)} (ha : a ∉ B) (hb : b ∈ B) :
    IsStopAt (D.smoothPartner B) (D.bigonStep a b) (Prod.map e (id : Fin 4 → Fin 4)) where
  kept y := if_neg (he.apply_not_mem y.1)
  other x hx := by
    have hS : x.1 ∈ ({a, b} : Finset _) := by
      by_contra hc
      exact hx ((he.mem_range_map x).2 hc)
    rw [bigonStep, if_pos hS]
    have hsame : x.1 ∈ ({b} : Finset _) ↔ x.1 ∈ B := by
      rcases Finset.mem_insert.1 hS with h | h
      · simp [h, ha, hab]
      · rw [Finset.mem_singleton.1 h]
        simp [hb]
    simp only [smoothPartner, hsame]
  map_kept y := (he.mem_range_map _).2 (he.apply_not_mem y.1)

/-- The circles of the mixed state at a bigon that pass through no other crossing are as many as
the free circles left by erasing it. -/
theorem IsBigon.card_circle_avoiding (h : D.IsBigon a b s t) (hs : (s : ℕ) % 2 = 0)
    (he : D.IsErasure {a, b} D₀ e) :
    Nat.card {C : D.Circle {b} // ∀ c u, D.circleThrough {b} (e c, u) ≠ C} =
      D₀.numFreeCircles := by
  have H := isStopAt_bigonStep h.1 he (B := {b}) (by simp [h.1]) (Finset.mem_singleton_self b)
  let L := {q : Quotient (generatedSetoid D.edge (D.bigonStep a b)) //
    ∀ y, q ≠ Quotient.mk _ (Prod.map e id y)}
  let L' := {q : Quotient (D.throughSetoid {a, b}) // ∀ y, q ≠ Quotient.mk _ (Prod.map e id y)}
  let σ : Quotient (generatedSetoid D.edge (D.bigonStep a b)) ≃ Quotient (D.throughSetoid {a, b}) :=
    Quotient.congr (D.bigonSwap a b s t) (h.bigonStep_rel_iff hs)
  have hL : Nat.card L = Nat.card L' := Nat.card_congr <| σ.subtypeEquiv fun q => by
    refine forall_congr' fun y => not_congr ?_
    rw [← σ.injective.eq_iff]
    exact iff_of_eq (congrArg (σ q = ·) (congrArg (Quotient.mk _) (bigonSwap_map he y)))
  have lost : ∀ x : Fin D.numCrossings × Fin 4,
      (∀ y, Quotient.mk (generatedSetoid D.edge (D.bigonStep a b)) x ≠
        Quotient.mk _ (Prod.map e id y)) →
      ∀ z, ¬ generatedSetoid D.edge (D.bigonStep a b) x (Prod.map e id z) :=
    fun x hx z hz => hx z (Quotient.sound hz)
  let F : L ⊕ Fin D.numFreeCircles →
    {C : D.Circle {b} // ∀ c u, D.circleThrough {b} (e c, u) ≠ C} :=
    Sum.elim
      (fun q => ⟨D.circleThrough {b} q.1.out, fun c u hcu => by
        have hl := lost q.1.out fun y hy => q.2 y (by rw [← hy, Quotient.out_eq])
        exact hl (c, u) (H.rel_of_lost hl (.symm _ _ ((D.circleThrough_eq_iff _).1 hcu)))⟩)
      fun i => ⟨.inr i, fun c u => Sum.inl_ne_inr⟩
  have hF : Function.Bijective F := by
    constructor
    · rintro (q | i) (q' | i') hqq <;> have hqq := congrArg Subtype.val hqq <;>
        simp only [F, Sum.elim_inl, Sum.elim_inr] at hqq
      · refine congrArg Sum.inl (Subtype.ext ?_)
        have hl := lost q.1.out fun y hy => q.2 y (by rw [← hy, Quotient.out_eq])
        rw [← q.1.out_eq, ← q'.1.out_eq]
        exact Quotient.sound (H.rel_of_lost hl ((D.circleThrough_eq_iff _).1 hqq))
      · exact absurd hqq Sum.inl_ne_inr
      · exact absurd hqq Sum.inr_ne_inl
      · exact congrArg Sum.inr (Sum.inr_injective hqq)
    · rintro ⟨C, hC⟩
      rcases C with ⟨S, hS⟩ | i
      · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hS
        have hl : ∀ y, Quotient.mk (generatedSetoid D.edge (D.bigonStep a b)) x ≠
            Quotient.mk _ (Prod.map e id y) := fun y hy => hC y.1 y.2
          ((D.circleThrough_eq_iff _).2 (.symm _ _ (H.le (Quotient.exact hy))))
        refine ⟨.inl ⟨⟦x⟧, hl⟩, Subtype.ext ?_⟩
        exact (D.circleThrough_eq_iff _).2 (H.le (Quotient.mk_out x))
      · exact ⟨.inr i, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_sum, Nat.card_fin, he.numFreeCircles_eq,
    hL, add_comm]
  rfl

end Canon.UnorientedDiagram
