/-
Closing the strands of a chord diagram to one circle.
-/
import Canon.Lemmas.ChordDiagram.LineWord
import Canon.Lemmas.StrandChord.RawFourTerm
import Mathlib.Data.Prod.Lex

/-!
# The closure of chord diagrams on strands

Join the strands of a chord diagram end to start, in a given order, to one closed curve.  The
diagram becomes a chord diagram on a circle, and the four-term relations of the strands go to
four-term relations of the circle, so this defines a linear map from the algebra of chord
diagrams on strands to the space of chord diagrams on a circle.

The closed curve runs through each strand from its end to its start, that is downwards, so that
in a product the first factor is met first: this is the order in which the closure of a braid,
read from the first letter of a braid word, meets the chords.

* `StrandChord.Diagram.closureWord`: the Gauss word of the closure of a diagram.
* `StrandChord.ChordAlgebra.closure`: the closure as a linear map.
-/

namespace StrandChord

open ChordDiagram

variable {ι : Type*} [DecidableEq ι]

/-- The place of a point of the strands on the closed curve that runs through the strands in the
order of the list `o`, each strand downwards: first the number of the strand in the list, then
the height, the greater heights first. -/
def walkKey (o : List ι) (z : ι × ℕ) : ℕ ×ₗ ℕᵒᵈ :=
  toLex (o.idxOf z.1, OrderDual.toDual z.2)

/-- A point comes before another on the closed curve when its strand comes first in the list,
or they lie on strands with the same number and it is the higher one. -/
theorem walkKey_lt_walkKey {o : List ι} {x y : ι × ℕ} :
    walkKey o x < walkKey o y ↔
      o.idxOf x.1 < o.idxOf y.1 ∨ (o.idxOf x.1 = o.idxOf y.1 ∧ y.2 < x.2) := by
  unfold walkKey
  rw [Prod.Lex.toLex_lt_toLex]
  simp

/-- When the list contains every strand, different points have different places on the closed
curve. -/
theorem walkKey_injective {o : List ι} (ho : ∀ s, s ∈ o) : Function.Injective (walkKey o) := by
  intro x y h
  have h' := toLex.injective h
  have h1 : o.idxOf x.1 = o.idxOf y.1 := (Prod.mk.inj h').1
  have h2 : x.2 = y.2 := OrderDual.toDual.injective (Prod.mk.inj h').2
  exact Prod.ext ((List.idxOf_inj (ho x.1)).1 h1) h2

/-- The chords of a valid raw chord set, placed on the closed curve, form a chord set. -/
theorem isChordSet_image_walkKey {o : List ι} (ho : ∀ s, s ∈ o) {S : Finset (Sym2 (ι × ℕ))}
    (hS : Raw.IsValid S) : IsChordSet (S.image (Sym2.map (walkKey o))) := by
  refine ⟨fun c' hc' => ?_, fun c₁' h₁ c₂' h₂ z hz₁ hz₂ => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
    induction c using Sym2.ind with
    | _ x y =>
      rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
      exact fun h => hS.1 _ hc (Sym2.mk_isDiag_iff.mpr (walkKey_injective ho h))
  · obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp h₂
    obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.mp hz₁
    obtain ⟨b, hb, hba⟩ := Sym2.mem_map.mp hz₂
    rw [walkKey_injective ho hba] at hb
    rw [hS.eq_of_mem hc₁ hc₂ ha hb]

namespace Diagram

/-- The Gauss word of the closure of a chord diagram on strands: the strands are joined to one
closed curve in the order of the list `o`, the end points of the chords are read along the
curve, each strand downwards, and every end point is named by the place in the word where its
chord is first met. -/
def closureWord (o : List ι) (D : Diagram ι) : List ℕ :=
  lineWord (D.chords.image (Sym2.map (walkKey o)))

/-- The Gauss word of the closure of the diagram of a valid raw chord set is read off the raw
chord set. -/
theorem closureWord_ofRaw {o : List ι} (ho : ∀ s, s ∈ o) {S : Finset (Sym2 (ι × ℕ))}
    (hS : Raw.IsValid S) : (ofRaw S).closureWord o = lineWord (S.image (Sym2.map (walkKey o))) := by
  unfold closureWord
  rw [chords_ofRaw_of_isValid hS, Raw.normalize, Finset.image_image, ← Sym2.map_comp]
  refine lineWord_image_congr S (walkKey o) (walkKey o ∘ Raw.rank (Raw.points S))
    (Raw.points S : Set (ι × ℕ)) (fun c hc x hx => Raw.mem_points.mpr ⟨c, hc, hx⟩)
    (walkKey_injective ho).injOn ?_
  intro x _ y hy h
  rw [Function.comp_apply, Function.comp_apply, walkKey_lt_walkKey]
  rw [walkKey_lt_walkKey] at h
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, Raw.rank_lt_rank hy ((List.idxOf_inj (ho y.1)).1 h1.symm) h2⟩

/-- The Gauss word of the closure of a diagram is a Gauss code on one circle. -/
theorem isCode_closureWord {o : List ι} (ho : ∀ s, s ∈ o) (D : Diagram ι) :
    IsCode (fun _ : Fin 1 => D.closureWord o) :=
  (isChordSet_image_walkKey ho D.isValid_chords).isCode_lineWord

/-- The classes of the closures of the four diagrams of a four-term quadruple satisfy the
four-term relation. -/
theorem closureWord_fourTerm (R : Type*) [CommRing R] {o : List ι} (ho : ∀ s, s ∈ o)
    {T : Fin 4 → Diagram ι} (hT : IsFourTermQuad T) :
    Space.ofWords R (fun _ : Fin 1 => (T 0).closureWord o)
        + Space.ofWords R (fun _ : Fin 1 => (T 2).closureWord o)
      = Space.ofWords R (fun _ : Fin 1 => (T 1).closureWord o)
        + Space.ofWords R (fun _ : Fin 1 => (T 3).closureWord o) := by
  obtain ⟨S, P, Q, X, hS, hmod, hPQ, hX, rfl⟩ := hT
  set κ := walkKey o with hκ
  have hinj : Function.Injective κ := walkKey_injective ho
  have hP : P ∈ Raw.points S := Raw.mem_points.mpr ⟨_, hPQ, Sym2.mem_mk_left P Q⟩
  have hQ : Q ∈ Raw.points S := Raw.mem_points.mpr ⟨_, hPQ, Sym2.mem_mk_right P Q⟩
  have hPm := hmod P hP
  have hQm := hmod Q hQ
  -- the class of each of the four diagrams
  have term : ∀ Y : ι × ℕ, (Y.2 % 4 = 1 ∨ Y.2 % 4 = 3) →
      Space.ofWords R (fun _ : Fin 1 => (ofRaw (insert s(X, Y) S)).closureWord o)
        = Space.ofLine R (insert s(κ X, κ Y) (S.image (Sym2.map κ))) := by
    intro Y hY
    rw [closureWord_ofRaw ho (isValid_insert_of_mod hS hmod hX hY), Finset.image_insert]
    rfl
  -- the points of the line other than the moving end
  have hA : ∀ z ∈ insert (κ X) (chordPoints (S.image (Sym2.map κ))),
      ∃ z₀ : ι × ℕ, z₀.2 % 4 ≠ 1 ∧ z₀.2 % 4 ≠ 3 ∧ κ z₀ = z := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨X, by omega, by omega, rfl⟩
    · obtain ⟨c', hc', hz'⟩ := mem_chordPoints.mp hz
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
      obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.mp hz'
      have := hmod a (Raw.mem_points.mpr ⟨c, hc, ha⟩)
      exact ⟨a, by omega, by omega, rfl⟩
  have hnew : ∀ Y : ι × ℕ, (Y.2 % 4 = 1 ∨ Y.2 % 4 = 3) →
      κ Y ∉ insert (κ X) (chordPoints (S.image (Sym2.map κ))) := by
    intro Y hY h
    obtain ⟨z₀, h1, h3, hz⟩ := hA _ h
    rw [hinj hz] at h1 h3
    omega
  have hXS : κ X ∉ chordPoints (S.image (Sym2.map κ)) := by
    intro h
    obtain ⟨c', hc', hz'⟩ := mem_chordPoints.mp h
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
    obtain ⟨a, ha, hax⟩ := Sym2.mem_map.mp hz'
    have := hmod a (Raw.mem_points.mpr ⟨c, hc, ha⟩)
    rw [hinj hax] at this
    omega
  have before : ∀ P' : ι × ℕ, P'.2 % 4 = 2 →
      ∀ z ∈ insert (κ X) (chordPoints (S.image (Sym2.map κ))),
        z < κ (P'.1, P'.2 + 1) ↔ z < κ P' := by
    intro P' hP' z hz
    obtain ⟨z₀, h1, h3, rfl⟩ := hA z hz
    rw [hκ, walkKey_lt_walkKey, walkKey_lt_walkKey]
    constructor
    · rintro (h | ⟨h, h'⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h, by simp only at h'; omega⟩
    · rintro (h | ⟨h, h'⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h, by simp only; omega⟩
  have after : ∀ P' : ι × ℕ, P'.2 % 4 = 2 →
      ∀ z ∈ insert (κ X) (chordPoints (S.image (Sym2.map κ))),
        κ (P'.1, P'.2 - 1) < z ↔ κ P' < z := by
    intro P' hP' z hz
    obtain ⟨z₀, h1, h3, rfl⟩ := hA z hz
    rw [hκ, walkKey_lt_walkKey, walkKey_lt_walkKey]
    constructor
    · rintro (h | ⟨h, h'⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h, by simp only at h'; omega⟩
    · rintro (h | ⟨h, h'⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h, by simp only; omega⟩
  have key := Space.ofLine_fourTerm R (isChordSet_image_walkKey ho hS)
    (Finset.mem_image.mpr ⟨s(P, Q), hPQ, rfl⟩ : s(κ P, κ Q) ∈ S.image (Sym2.map κ)) hXS
    (hnew (P.1, P.2 + 1) (Or.inr (by simp only; omega))) (before P hPm)
    (hnew (P.1, P.2 - 1) (Or.inl (by simp only; omega))) (after P hPm)
    (hnew (Q.1, Q.2 + 1) (Or.inr (by simp only; omega))) (before Q hQm)
    (hnew (Q.1, Q.2 - 1) (Or.inl (by simp only; omega))) (after Q hQm)
  have t0 := term (P.1, P.2 - 1) (Or.inl (by simp only; omega))
  have t1 := term (P.1, P.2 + 1) (Or.inr (by simp only; omega))
  have t2 := term (Q.1, Q.2 - 1) (Or.inl (by simp only; omega))
  have t3 := term (Q.1, Q.2 + 1) (Or.inr (by simp only; omega))
  show Space.ofWords R (fun _ : Fin 1 => (ofRaw (insert s(X, (P.1, P.2 - 1)) S)).closureWord o)
      + Space.ofWords R (fun _ : Fin 1 => (ofRaw (insert s(X, (Q.1, Q.2 - 1)) S)).closureWord o)
    = Space.ofWords R (fun _ : Fin 1 => (ofRaw (insert s(X, (P.1, P.2 + 1)) S)).closureWord o)
      + Space.ofWords R (fun _ : Fin 1 => (ofRaw (insert s(X, (Q.1, Q.2 + 1)) S)).closureWord o)
  rw [t0, t1, t2, t3]
  rw [sub_add_eq_add_sub, sub_sub, sub_eq_zero] at key
  exact key.symm

end Diagram

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R]

open Classical in
/-- The closure of chord diagrams on strands, as a linear map to the space of chord diagrams on a
circle: the class of a diagram goes to the class of the diagram on a circle got by joining the
strands to one closed curve in the order of the list `o`, each strand run through downwards.
When the list does not contain every strand the map is zero. -/
noncomputable def closure (o : List ι) : ChordAlgebra R ι →ₗ[R] ChordDiagram.Space R 1 :=
  if ho : ∀ s, s ∈ o then
    liftLinear R (fun D => Space.ofWords R fun _ : Fin 1 => D.closureWord o)
      fun _ hT => closureWord_fourTerm R ho hT
  else 0

/-- The closure of the class of a diagram is the class of its Gauss word. -/
theorem closure_of_eq_ofWords {o : List ι} (ho : ∀ s, s ∈ o) (D : Diagram ι) :
    closure R o (of R ι D) = Space.ofWords R fun _ : Fin 1 => D.closureWord o := by
  unfold closure
  rw [dif_pos ho, liftLinear_of]

/-- The closure of the class of a diagram is the class of the diagram on a circle with its Gauss
word. -/
theorem closure_of {o : List ι} (ho : ∀ s, s ∈ o) (D : Diagram ι) :
    closure R o (of R ι D)
      = Space.of R (OnCircles.mk (fun _ : Fin 1 => D.closureWord o) (D.isCode_closureWord ho)) := by
  rw [closure_of_eq_ofWords R ho, Space.ofWords_of_isCode]

end ChordAlgebra

end StrandChord
