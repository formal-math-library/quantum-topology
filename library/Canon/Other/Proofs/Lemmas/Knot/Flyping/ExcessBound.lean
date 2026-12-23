import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Regions
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.RelativeEuler
import Canon.Other.Proofs.Lemmas.Knot.Flyping.State

/-!
# The excess of the state of a surface

A connected surface of triangles cut along a graph whose sides lie on the curves of a state has
no more regions than there are curves in the two spheres. So the Euler characteristic of the
surface bounds the excess of the state from below.

## Main results

* `Canon.Flyping.State.eulerChar_add_le_excess`
-/

namespace Canon.Flyping.State

open TriangleSurface

variable {C : Type*} {F : Frame C} (S : State F) {α : Type*} [DecidableEq α]
  {T Z : Finset (Finset α)}

/-- **The excess bound.** Let the points of a state in either sphere be given triangles of a
connected surface, constant off the graph `Z` along each curve and together reaching every
triangle. If the graph has Euler characteristic at most `-k` less the number of chords in black
faces, then the excess plus the number of components is at least the Euler characteristic of the
surface plus `k`. -/
theorem eulerChar_add_le_excess [Finite C] (h3 : ∀ t ∈ T, t.card = 3)
    (hd : ∀ e ∈ edges T, degree T e ≤ 2) (hT : IsConnected T) (hZT : Z ⊆ edges T)
    (hne : Z.Nonempty) (topTri : S.TopPoint → Finset α) (botTri : S.Point → Finset α)
    (htop : ∀ a b, S.TopStep (.inl a) (.inl b) →
      Relation.ReflTransGen (Adj T (· ∉ Z)) (topTri a) (topTri b))
    (hbot : ∀ a b, S.BottomStep a b →
      Relation.ReflTransGen (Adj T (· ∉ Z)) (botTri a) (botTri b))
    (hcover : ∀ t ∈ T, (∃ p, Relation.ReflTransGen (Adj T (· ∉ Z)) (topTri p) t) ∨
      ∃ p, Relation.ReflTransGen (Adj T (· ∉ Z)) (botTri p) t)
    {k : ℕ}
    (hgraph : ((vertices Z).card : ℤ) - Z.card + k + (Nat.card S.HoleItem / 2 : ℕ) ≤ 0) :
    eulerChar T + k ≤ S.excess + S.numComponents := by
  have joined : ∀ {γ : Type _} {r : γ → γ → Prop} (f : γ → Finset α),
      (∀ a b, r a b → Relation.ReflTransGen (Adj T (· ∉ Z)) (f a) (f b)) →
      ∀ a b, Relation.EqvGen r a b → Relation.ReflTransGen (Adj T (· ∉ Z)) (f a) (f b) := by
    intro γ r f hf a b h
    induction h with
    | rel x y h => exact hf x y h
    | refl => exact .refl
    | symm x y _ ih => exact reflTransGen_adj_symm ih
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  let A := Quotient (Relation.EqvGen.setoid fun a b : S.TopPoint => S.TopStep (.inl a) (.inl b))
  let B := Quotient (Relation.EqvGen.setoid S.BottomStep)
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  have h := eulerChar_le_graph_add_card h3 hd hT hZT hne
    (Sum.elim (fun q : A => topTri q.out) fun q : B => botTri q.out) fun t ht => by
      rcases hcover t ht with ⟨p, hp⟩ | ⟨p, hp⟩
      · exact ⟨.inl (Quotient.mk _ p), .trans (joined topTri htop _ _
          (Quotient.exact (s := Relation.EqvGen.setoid _) (Quotient.out_eq (Quotient.mk _ p)))) hp⟩
      · exact ⟨.inr (Quotient.mk _ p), .trans (joined botTri hbot _ _
          (Quotient.exact (s := Relation.EqvGen.setoid _) (Quotient.out_eq (Quotient.mk _ p)))) hp⟩
  rw [Fintype.card_sum, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at h
  simp only [excess, numTop, numBottom, classCount]
  simp only [A, B] at h
  push_cast at h hgraph ⊢
  omega

end Canon.Flyping.State
