import Canon.Other.Proofs.Lemmas.Combinatorics.Farey.Circle
import Canon.Other.Proofs.Lemmas.Combinatorics.Farey.Cover
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Deck
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.SideEnds

/-!
# The Farey covering of a triangulated surface

Sheets are words of the free product: a word over a face is the Farey triangle to which the face is
lifted, and crossing an edge turns the oriented Farey edge round. The cusps of this covering are
cusps of the tessellation, left multiplication by words acts on it, and the sheets developed from
one dart are kept by the crossings.
-/

noncomputable section

open Set

namespace Canon.IdealTriangulation

open ModularWord TriangleGluing

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- The chosen dart of an edge. -/
def primaryDart (i : Fin T.numEdges) : Fin T.numFaces × Fin 3 :=
  (show (T.gluing.incidences i).Nonempty from nonempty_of_ncard_ne_zero (by
    rcases T.gluing.ncard_incidences i with h | h <;> rw [TriangleGluing.incidences, h] <;>
      norm_num)).some

/-- The chosen dart lies on its edge. -/
lemma side_primaryDart (i : Fin T.numEdges) :
    T.side (T.primaryDart i).1 (T.primaryDart i).2 = i := by
  have h : (T.gluing.incidences i).Nonempty := nonempty_of_ncard_ne_zero (by
    rcases T.gluing.ncard_incidences i with h | h <;> rw [TriangleGluing.incidences, h] <;>
      norm_num)
  exact h.some_mem

open Classical in
/-- The word by which a sheet of a face passes into the star of one of its sides. -/
def crossingWord (f : Fin T.numFaces) (k : Fin 3) : ModularWord :=
  rotGen ^ (k : ℕ) * if (f, k) = T.primaryDart (T.side f k) then 1 else flipGen

/-- The cocycle of the Farey covering. -/
def fareyCocycle (f : Fin T.numFaces) (k : Fin 3) : Equiv.Perm ModularWord :=
  Equiv.mulRight (T.crossingWord f k)

@[simp] lemma fareyCocycle_apply (f : Fin T.numFaces) (k : Fin 3) (a : ModularWord) :
    T.fareyCocycle f k a = a * T.crossingWord f k := rfl

/-- Crossing an edge turns the oriented Farey edge round. -/
lemma crossingWord_eq {p q : Fin T.numFaces × Fin 3} (hne : p ≠ q)
    (h : T.side p.1 p.2 = T.side q.1 q.2) {a b : ModularWord}
    (hab : a * T.crossingWord p.1 p.2 = b * T.crossingWord q.1 q.2) :
    b * rotGen ^ (q.2 : ℕ) = a * rotGen ^ (p.2 : ℕ) * flipGen := by
  have hp : T.primaryDart (T.side p.1 p.2) = p ∨ T.primaryDart (T.side p.1 p.2) = q := by
    by_contra hn
    push Not at hn
    exact hne (T.gluing.eq_of_third_dart (p := T.primaryDart (T.side p.1 p.2))
      (T.side_primaryDart _).symm (h.symm.trans (T.side_primaryDart _).symm) hn.1.symm hn.2.symm)
  rcases hp with hp | hp
  · rw [crossingWord, crossingWord, if_pos hp.symm, if_neg (by rw [← h, hp]; exact hne.symm),
      mul_one, ← mul_assoc] at hab
    rw [hab, mul_assoc, flipGen_mul_self, mul_one]
  · rw [crossingWord, crossingWord, if_neg (by rw [hp]; exact hne), if_pos (by rw [← h, hp]),
      mul_one, ← mul_assoc] at hab
    exact hab.symm

/-- Turning an edge round exchanges its ends, the corners at them. -/
lemma corner_of_turn {a b : ModularWord} {k l : Fin 3}
    (h : b * rotGen ^ (l : ℕ) = a * rotGen ^ (k : ℕ) * flipGen) :
    corner b l = corner a (k + 1) ∧ corner b (l + 1) = corner a k := by
  refine ⟨?_, ?_⟩
  · rw [corner_succ, corner, h, mul_smul, flipGen_smul_infty]
  · rw [corner_succ, h, mul_smul, flipGen_smul_zero, corner]

/-- The cusp of the tessellation of a cusp of the Farey covering. -/
def cuspFarey : T.Cusp T.fareyCocycle → FareyCusp :=
  Quot.lift (fun p => corner p.2 p.1.2) <| by
    rintro ⟨⟨f, n⟩, a⟩ ⟨⟨g, m⟩, b⟩ ⟨k, l, hn, hm, hs, he, hw⟩
    simp only [fareyCocycle_apply] at hn hm hs he hw ⊢
    rcases eq_or_ne (f, k) (g, l) with hfk | hfk
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hfk
      obtain rfl : a = b := mul_right_cancel hw
      congr 1
      have hk := T.sideEnd_succ f k
      rcases hn with rfl | rfl <;> rcases hm with rfl | rfl
      · rfl
      · rw [hk] at he
        rcases T.sideEnd_eq_zero_or_one f n n with h' | h' <;> rw [h'] at he <;> norm_num at he
      · rw [hk] at he
        rcases T.sideEnd_eq_zero_or_one f m m with h' | h' <;> rw [h'] at he <;> norm_num at he
      · rfl
    · obtain ⟨c₁, c₂⟩ := corner_of_turn (T.crossingWord_eq hfk hs hw)
      have o₁ := T.sideEnd_eq_of_side_eq (p := (f, k)) (q := (g, l)) hfk hs
      have o₂ := T.sideEnd_succ f k
      have o₃ := T.sideEnd_succ g l
      rcases hn with rfl | rfl <;> rcases hm with rfl | rfl
      · rw [← o₁, he] at o₃
        rcases T.sideEnd_eq_zero_or_one g m m with h' | h' <;> rw [h'] at o₃ <;> norm_num at o₃
      · exact c₂.symm
      · exact c₁.symm
      · rw [o₂, o₃] at he
        simp only at o₁
        rw [o₁, o₃] at he
        rcases T.sideEnd_eq_zero_or_one g l l with h' | h' <;> rw [h'] at he <;> norm_num at he

@[simp] lemma cuspFarey_cuspMk (f : Fin T.numFaces) (n : Fin 3) (a : ModularWord) :
    T.cuspFarey (T.cuspMk T.fareyCocycle f n a) = corner a n := rfl

/-- Left multiplication commutes with the crossings. -/
lemma commute_mulLeft (γ : ModularWord) (f : Fin T.numFaces) (k : Fin 3) :
    Commute (Equiv.mulLeft γ) (T.fareyCocycle f k) :=
  Equiv.ext fun a => by simp [mul_assoc]

/-- Left multiplication moves cusps as words move cusps. -/
lemma cuspFarey_cuspMap (γ : ModularWord) (c : T.Cusp T.fareyCocycle) :
    T.cuspFarey (cuspMap (T.commute_mulLeft γ) c) = γ • T.cuspFarey c := by
  induction c using Quot.ind with
  | _ p =>
    show corner (γ * p.2) p.1.2 = γ • corner p.2 p.1.2
    simp [corner, mul_smul]

/-! ### The sheets developed from one dart -/

variable (d : Fin T.numFaces × Fin 3)

/-- The sheets over a face developed from the dart `d`. -/
def IsNode (f : Fin T.numFaces) (a : ModularWord) : Prop := T.gluing.develop d a = (f, 0)

/-- The sheets in the star of an edge developed from the dart `d`. -/
def IsStarNode (i : Fin T.numEdges) (b : ModularWord) : Prop :=
  T.gluing.develop d b = T.primaryDart i

open Fin.NatCast in
/-- Over a face and over the star of a side the developed sheets correspond. -/
lemma isNode_iff_isStarNode (f : Fin T.numFaces) (k : Fin 3) (a : ModularWord) :
    T.IsNode d f a ↔ T.IsStarNode d (T.side f k) (a * T.crossingWord f k) := by
  have hk : T.gluing.develop d a = (f, 0) ↔
      T.gluing.develop d (a * rotGen ^ (k : ℕ)) = (f, k) := by
    rw [develop_mul, develop_rotGen_pow, Fin.cast_val_eq_self, Prod.ext_iff, Prod.ext_iff]
    simp only [add_eq_right]
  rw [IsNode, hk, IsStarNode, crossingWord, ← mul_assoc]
  split_ifs with h
  · rw [mul_one, ← h]
  · rw [develop_mul _ d (a * rotGen ^ (k : ℕ)) flipGen, develop_flipGen]
    have ho : T.gluing.oppDart (f, k) = T.primaryDart (T.side f k) :=
      T.gluing.oppDart_eq (T.side_primaryDart _) (Ne.symm h)
    exact ⟨fun e => by rw [e, ho], fun e => by
      rw [← T.gluing.oppDart_oppDart (T.gluing.develop d (a * rotGen ^ (k : ℕ))), e, ← ho,
        T.gluing.oppDart_oppDart]⟩

/-- Deck transformations keep developed sheets. -/
lemma isNode_mul_iff {γ : ModularWord} (hγ : γ ∈ T.gluing.deck d) (f : Fin T.numFaces)
    (a : ModularWord) : T.IsNode d f (γ * a) ↔ T.IsNode d f a := by
  rw [IsNode, IsNode, T.gluing.develop_deck_mul hγ]

end Canon.IdealTriangulation

end
