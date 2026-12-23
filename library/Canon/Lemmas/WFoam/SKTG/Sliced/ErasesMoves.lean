/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Links3.Tangle.WordEquivalence
import Canon.Lemmas.WFoam.SKTG.Sliced.Erases

/-!
# Moves of slices that remove marks

Two opposite crossings are removed, a strand is moved across a vertex, and a strand that turns up
and down again is straightened. In each case some marks of the sliced diagram disappear, and its
pieces change as if these marks were erased.
-/

namespace WFoamB.SKTG.Sliced

open WFoamB.Diagram Published3 _root_.Diagram.Layered

variable {I : Type*} {bot top : ℕ → List (TangleEnd I)} {s t : List (TangleEnd I)}
  {B C : List (SimpleTangle I ℕ × ℕ)} {n : ℕ}

theorem rest_append (n : ℕ) (L : List Foot) (B C : List (SimpleTangle I ℕ × ℕ)) :
    rest n L (B ++ C) = pieces L B ++ rest n (row L B) C := by
  rw [rest, rest, pieces_append, row_append, List.append_assoc]

/-- The marks below some simple tangles do not stand at them. -/
theorem number_ne (hB : Fits (start s) B) {i : ℕ} (hi : i ∉ B.map Prod.snd) {p : Port}
    (hp : p ∈ places (pieces (start s) B) ∨ p ∈ (row (start s) B).map Prod.fst) :
    number p ≠ some i := by
  rcases mem_or_made hB hp with h | h
  · rw [map_fst_start] at h
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 h
    exact fun h => by cases h
  · rcases p with ⟨x, k⟩ | e
    · exact fun hx => notMem_coloured hi hx h
    · exact fun h => by cases h

/-- The lower ends of the pieces at a place in a word. -/
theorem exists_row (hbot : ∀ v, (bot v).length = 3) (htop : ∀ v, top v = [])
    (h : IsPath TangleEnd.flip bot top s ((B ++ C).map Prod.fst) t) :
    ∃ u, Fits (start s) B ∧ (row (start s) B).map Prod.snd = u.map Prod.snd ∧
      IsPath TangleEnd.flip bot top u (C.map Prod.fst) t := by
  rw [List.map_append] at h
  obtain ⟨u, h1, h2⟩ := SlicedWord.isPath_append_iff.1 h
  obtain ⟨h3, h4⟩ := fits_of_isPath hbot htop h1 (map_snd_start s)
  exact ⟨u, h3, h4, h2⟩

/-- Two opposite crossings are erased. -/
theorem erases_pair (hbot : ∀ v, (bot v).length = 3) (htop : ∀ v, top v = [])
    {p q : List (TangleEnd I)} {x y : TangleEnd I} {o : Bool} {i j : ℕ}
    (h : IsPath TangleEnd.flip bot top s ((B ++ ((p, .inr (.inr (.inr (x, y, o))), q), i) ::
      ((p, .inr (.inr (.inr (y, x, !o))), q), j) :: C).map Prod.fst) t)
    (hn : ((B ++ ((p, .inr (.inr (.inr (x, y, o))), q), i) ::
      ((p, .inr (.inr (.inr (y, x, !o))), q), j) :: C).map Prod.snd).Nodup) :
    Erases [pieceMark o i, pieceMark (!o) i, pieceMark (!o) j, pieceMark (!(!o)) j]
      (rest n (start s) (B ++ ((p, .inr (.inr (.inr (x, y, o))), q), i) ::
        ((p, .inr (.inr (.inr (y, x, !o))), q), j) :: C)) (rest n (start s) (B ++ C)) := by
  obtain ⟨u, hB, hL, hu, h3, h4⟩ := exists_row hbot htop h
  have hu : u = p ++ ([x, y] ++ q) := hu.trans (List.append_assoc ..)
  rw [hu, List.map_append] at hL
  obtain ⟨P, R, hR, hP, hR'⟩ := List.map_eq_append_iff.1 hL
  obtain ⟨⟨a, _⟩, R, rfl, rfl, hR₁⟩ := List.map_eq_cons_iff.1 hR'
  obtain ⟨⟨b, _⟩, Q, rfl, rfl, hQ⟩ := List.map_eq_cons_iff.1 hR₁
  have hP' := length_eq_of_map hP
  have hQ' : Q.map Prod.snd = q.map Prod.snd := hQ
  simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons, List.mem_cons,
    not_or] at hn
  have hi : i ∉ B.map Prod.snd := fun hi => hn.2.2 i hi i (.inl rfl) rfl
  have hj : j ∉ B.map Prod.snd := fun hj => hn.2.2 j hj j (.inr (.inl rfl)) rfl
  have hm := fun k (hk : k ∉ B.map Prod.snd) p => number_ne hB hk (p := p)
  rw [rest_append, rest_append, hR]
  rw [hR] at hm
  have hm' : ∀ k, k ∉ B.map Prod.snd → ∀ r ∈ P ++ (b, y.2) :: (a, x.2) :: Q, number r.1 ≠ some k :=
    fun k hk r hr => hm k hk _ (Or.inr (List.mem_map_of_mem (by simp at hr ⊢; tauto)))
  refine Erases.cross (W := _ :: C) ?_ hP' ?_ (fun r hr => hm i hi r (Or.inl hr)) (hm' i hi)
    (by simpa using hn.2.1.1)
  · refine Erases.cross (.nil (.refl _)) hP' ?_ (fun r hr => hm j hj r (Or.inl hr)) ?_ hn.2.1.2.1
    · exact fun L hL' => (fits_of_isPath hbot htop h4 (hL'.trans (by
        simp [hP, hQ', Layer.cod, Piece.cod]))).1
    · exact fun r hr => hm' j hj r (by simp at hr ⊢; tauto)
  · exact fun L hL' => (fits_of_isPath (W := _ :: C) hbot htop ⟨h3, h4⟩ (hL'.trans (by
      simp [hP, hQ', Layer.cod, Piece.cod]))).1

/-- A strand that crosses the three strands below a coupon is moved to the other side of the
coupon. -/
theorem erases_slide (hbot : ∀ v, (bot v).length = 3) (htop : ∀ v, top v = [])
    {p q : List (TangleEnd I)} {z x₀ x₁ x₂ : TangleEnd I} {o : Bool} {v i j k l : ℕ}
    (h : IsPath TangleEnd.flip bot top s ((B ++
      ((p, .inr (.inr (.inr (z, x₀, o))), x₁ :: x₂ :: q), i) ::
      ((p ++ [x₀], .inr (.inr (.inr (z, x₁, o))), x₂ :: q), j) ::
      ((p ++ [x₀, x₁], .inr (.inr (.inr (z, x₂, o))), q), k) ::
      ((p, .inl v, z :: q), l) :: C).map Prod.fst) t)
    (hn : ((B ++
      ((p, .inr (.inr (.inr (z, x₀, o))), x₁ :: x₂ :: q), i) ::
      ((p ++ [x₀], .inr (.inr (.inr (z, x₁, o))), x₂ :: q), j) ::
      ((p ++ [x₀, x₁], .inr (.inr (.inr (z, x₂, o))), q), k) ::
      ((p, .inl v, z :: q), l) :: C).map Prod.snd).Nodup) :
    Erases [pieceMark o i, pieceMark (!o) i, pieceMark o j, pieceMark (!o) j, pieceMark o k,
      pieceMark (!o) k]
      (rest n (start s) (B ++
        ((p, .inr (.inr (.inr (z, x₀, o))), x₁ :: x₂ :: q), i) ::
        ((p ++ [x₀], .inr (.inr (.inr (z, x₁, o))), x₂ :: q), j) ::
        ((p ++ [x₀, x₁], .inr (.inr (.inr (z, x₂, o))), q), k) ::
        ((p, .inl v, z :: q), l) :: C))
      (rest n (start s) (B ++ ((p ++ [z], .inl v, q), l) :: C)) := by
  obtain ⟨u, hB, hL, hu, h3, h4, h5, h6⟩ := exists_row hbot htop h
  have hu : u = p ++ ([z, x₀, x₁, x₂] ++ q) := hu.trans (by simp [Layer.dom, Piece.dom])
  rw [hu, List.map_append] at hL
  obtain ⟨P, R, hR, hP, hR'⟩ := List.map_eq_append_iff.1 hL
  obtain ⟨⟨a, _⟩, R, rfl, rfl, hR₁⟩ := List.map_eq_cons_iff.1 hR'
  obtain ⟨⟨b₀, _⟩, R, rfl, rfl, hR₂⟩ := List.map_eq_cons_iff.1 hR₁
  obtain ⟨⟨b₁, _⟩, R, rfl, rfl, hR₃⟩ := List.map_eq_cons_iff.1 hR₂
  obtain ⟨⟨b₂, _⟩, Q, rfl, rfl, hQ⟩ := List.map_eq_cons_iff.1 hR₃
  have hP' := length_eq_of_map hP
  have hQ' : Q.map Prod.snd = q.map Prod.snd := hQ
  simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons, List.mem_cons,
    not_or] at hn
  have hi : i ∉ B.map Prod.snd := fun hi => hn.2.2 i hi i (.inl rfl) rfl
  have hj : j ∉ B.map Prod.snd := fun hj => hn.2.2 j hj j (.inr (.inl rfl)) rfl
  have hk : k ∉ B.map Prod.snd := fun hk => hn.2.2 k hk k (.inr (.inr (.inl rfl))) rfl
  have hm := fun k (hk : k ∉ B.map Prod.snd) p => number_ne hB hk (p := p)
  rw [rest_append, rest_append, hR]
  rw [hR] at hm
  have hm' : ∀ k ∉ B.map Prod.snd, (∀ r ∈ P, number r.1 ≠ some k) ∧ number a ≠ some k ∧
      number b₀ ≠ some k ∧ number b₁ ≠ some k ∧ number b₂ ≠ some k ∧
        ∀ r ∈ Q, number r.1 ≠ some k := fun k hk => by
    have := fun r hr => hm k hk _ (Or.inr (List.mem_map_of_mem (a := r) hr))
    simpa only [List.forall_mem_append, List.forall_mem_cons] using this
  have e₁ : P ++ (b₀, x₀.2) :: (a, z.2) :: (b₁, x₁.2) :: (b₂, x₂.2) :: Q =
      (P ++ [(b₀, x₀.2)]) ++ (a, z.2) :: (b₁, x₁.2) :: (b₂, x₂.2) :: Q := by simp
  have e₂ : (P ++ [(b₀, x₀.2)]) ++ (b₁, x₁.2) :: (a, z.2) :: (b₂, x₂.2) :: Q =
      (P ++ [(b₀, x₀.2), (b₁, x₁.2)]) ++ (a, z.2) :: (b₂, x₂.2) :: Q := by simp
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hm' i hi
  obtain ⟨j1, j2, j3, j4, j5, j6⟩ := hm' j hj
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hm' k hk
  refine Erases.cross (W := _ :: _ :: _ :: C) ?_ hP' ?_ (fun r hr => hm i hi r (Or.inl hr)) ?_ ?_
  · rw [e₁]
    refine Erases.cross (W := _ :: _ :: C) ?_ (by simp [hP']) ?_ (fun r hr => hm j hj r (Or.inl hr))
      ?_ ?_
    · rw [e₂]
      refine Erases.cross (W := _ :: C) (.nil (.of_eq ?_)) (by simp [hP']) ?_
        (fun r hr => hm k hk r (Or.inl hr)) ?_ ?_
      · have e₃ : P ++ (a, z.2) :: (b₀, x₀.2) :: (b₁, x₁.2) :: (b₂, x₂.2) :: Q =
            (P ++ [(a, z.2)]) ++ (b₀, x₀.2) :: (b₁, x₁.2) :: (b₂, x₂.2) :: Q := by simp
        have hP₁ : (P ++ [(a, z.2)]).length = (p ++ [z]).length := by simp [hP']
        rw [List.append_assoc, e₃, rest, rest, pieces_of_length hP', row_of_length hP',
          pieces_of_length hP₁, row_of_length hP₁]
        simp [ending, feet]
      · exact fun L hL' => (fits_of_isPath (W := _ :: C) hbot htop ⟨h5, h6⟩ (hL'.trans (by
          simp [hP, hQ', Layer.cod, Piece.cod]))).1
      · simp only [List.forall_mem_append, List.forall_mem_cons]
        exact ⟨⟨k1, k3, k4, fun _ h => absurd h List.not_mem_nil⟩, k5, k2, k6⟩
      · simpa using hn.2.1.2.2.1
    · exact fun L hL' => (fits_of_isPath (W := _ :: _ :: C) hbot htop ⟨h4, h5, h6⟩ (hL'.trans (by
        simp [hP, hQ', Layer.cod, Piece.cod]))).1
    · simp only [List.forall_mem_append, List.forall_mem_cons]
      exact ⟨⟨j1, j3, fun _ h => absurd h List.not_mem_nil⟩, j4, j2, j5, j6⟩
    · simpa using hn.2.1.2.1
  · exact fun L hL' => (fits_of_isPath (W := _ :: _ :: _ :: C) hbot htop ⟨h3, h4, h5, h6⟩
      (hL'.trans (by simp [hP, hQ', Layer.cod, Piece.cod]))).1
  · simp only [List.forall_mem_append, List.forall_mem_cons]
    exact ⟨i1, i3, i2, i4, i5, i6⟩
  · simpa using hn.2.1.1

/-- A strand that turns up and down again is straightened, with the turn on its left. -/
theorem erases_zigzag_left (hbot : ∀ v, (bot v).length = 3) (htop : ∀ v, top v = [])
    {p q : List (TangleEnd I)} {x : TangleEnd I} {i j : ℕ}
    (h : IsPath TangleEnd.flip bot top s ((B ++ ((p, .inr (.inr (.inl x)), x :: q), i) ::
      ((p ++ [x], .inr (.inl x), q), j) :: C).map Prod.fst) t)
    (hn : ((B ++ ((p, .inr (.inr (.inl x)), x :: q), i) ::
      ((p ++ [x], .inr (.inl x), q), j) :: C).map Prod.snd).Nodup) :
    Erases [.over i] (rest n (start s) (B ++ ((p, .inr (.inr (.inl x)), x :: q), i) ::
      ((p ++ [x], .inr (.inl x), q), j) :: C)) (rest n (start s) (B ++ C)) := by
  obtain ⟨u, hB, hL, hu, h3, h4⟩ := exists_row hbot htop h
  have hu : u = p ++ ([x] ++ q) := hu.trans (by simp [Layer.dom, Piece.dom])
  rw [hu, List.map_append] at hL
  obtain ⟨P, R, hR, hP, hR'⟩ := List.map_eq_append_iff.1 hL
  obtain ⟨⟨a, _⟩, Q, rfl, rfl, hQ⟩ := List.map_eq_cons_iff.1 hR'
  have hP' := length_eq_of_map hP
  have hQ' : Q.map Prod.snd = q.map Prod.snd := hQ
  simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons, List.mem_cons,
    not_or] at hn
  have hi : i ∉ B.map Prod.snd := fun hi => hn.2.2 i hi i (.inl rfl) rfl
  have hm := fun p => number_ne hB hi (p := p)
  rw [rest_append, rest_append, hR]
  rw [hR] at hm
  have hm' : (∀ r ∈ P, number r.1 ≠ some i) ∧ number a ≠ some i ∧ ∀ r ∈ Q, number r.1 ≠ some i := by
    have := fun r hr => hm _ (Or.inr (List.mem_map_of_mem (a := r) hr))
    simpa only [List.forall_mem_append, List.forall_mem_cons] using this
  refine Erases.foot (P := P) (a := (a, x.2)) (Q := Q) (.nil (.refl _)) ?_ ?_ ?_ ?_ ?_ ?_
  · have e : P ++ (.inl (.over i, x.2), x.2) :: (.inl (.over i, !x.2), !x.2) :: (a, x.2) :: Q =
        (P ++ [(.inl (.over i, x.2), x.2)]) ++ (.inl (.over i, !x.2), !x.2) :: (a, x.2) :: Q := by
      simp
    have hP₁ : (P ++ [((.inl (.over i, x.2), x.2) : Foot)]).length = (p ++ [x]).length := by
      simp [hP']
    rw [rest, pieces_of_length hP', row_of_length hP']
    simp only [ending, feet, List.nil_append]
    rw [e, pieces_of_length hP₁, row_of_length hP₁]
    simp only [ending, feet, rest, List.append_assoc, List.cons_append, List.nil_append]
    exact List.perm_middle
  · exact (fits_of_isPath hbot htop h4 (by simp [hP, hQ', Layer.cod, Piece.cod])).1
  · exact ne_of_number hm'.2.1 rfl _
  · exact fun h => hm _ (Or.inl h) rfl
  · exact fun b hb => ne_of_number ((List.mem_append.1 hb).elim (hm'.1 b) (hm'.2.2 b)) rfl _
  · exact notMem_coloured hn.2.1.1.2 rfl

/-- A strand that turns up and down again is straightened, with the turn on its right. -/
theorem erases_zigzag_right (hbot : ∀ v, (bot v).length = 3) (htop : ∀ v, top v = [])
    {p q : List (TangleEnd I)} {x : TangleEnd I} {i j : ℕ}
    (h : IsPath TangleEnd.flip bot top s ((B ++ ((p ++ [x.flip], .inr (.inr (.inl x)), q), i) ::
      ((p, .inr (.inl x), x.flip :: q), j) :: C).map Prod.fst) t)
    (hn : ((B ++ ((p ++ [x.flip], .inr (.inr (.inl x)), q), i) ::
      ((p, .inr (.inl x), x.flip :: q), j) :: C).map Prod.snd).Nodup) :
    Erases [.over i] (rest n (start s) (B ++ ((p ++ [x.flip], .inr (.inr (.inl x)), q), i) ::
      ((p, .inr (.inl x), x.flip :: q), j) :: C)) (rest n (start s) (B ++ C)) := by
  obtain ⟨u, hB, hL, hu, h3, h4⟩ := exists_row hbot htop h
  have hu : u = p ++ ([x.flip] ++ q) := hu.trans (by simp [Layer.dom, Piece.dom])
  rw [hu, List.map_append] at hL
  obtain ⟨P, R, hR, hP, hR'⟩ := List.map_eq_append_iff.1 hL
  obtain ⟨⟨a, _⟩, Q, rfl, rfl, hQ⟩ := List.map_eq_cons_iff.1 hR'
  have hP' := length_eq_of_map hP
  have hQ' : Q.map Prod.snd = q.map Prod.snd := hQ
  simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons, List.mem_cons,
    not_or] at hn
  have hi : i ∉ B.map Prod.snd := fun hi => hn.2.2 i hi i (.inl rfl) rfl
  have hm := fun p => number_ne hB hi (p := p)
  rw [rest_append, rest_append, hR]
  rw [hR] at hm
  have hm' : (∀ r ∈ P, number r.1 ≠ some i) ∧ number a ≠ some i ∧ ∀ r ∈ Q, number r.1 ≠ some i := by
    have := fun r hr => hm _ (Or.inr (List.mem_map_of_mem (a := r) hr))
    simpa only [List.forall_mem_append, List.forall_mem_cons] using this
  refine Erases.foot (P := P) (a := (a, x.flip.2)) (Q := Q) (.nil (.refl _)) ?_ ?_ ?_ ?_ ?_ ?_
  · have e : P ++ (a, x.flip.2) :: Q = (P ++ [(a, x.flip.2)]) ++ Q := by simp
    have hP₁ : (P ++ [((a, x.flip.2) : Foot)]).length = (p ++ [x.flip]).length := by simp [hP']
    have e' : (P ++ [(a, x.flip.2)]) ++ (.inl (.over i, x.2), x.2) ::
        (.inl (.over i, !x.2), !x.2) :: Q = P ++ (a, x.flip.2) :: (.inl (.over i, x.2), x.2) ::
        (.inl (.over i, !x.2), !x.2) :: Q := by simp
    have h5 : piece (a, x.flip.2) (.inl (.over i, !x.flip.2)) =
        piece (.inl (.over i, x.2), x.2) a := by
      rw [show x.flip.2 = !x.2 from rfl, Bool.not_not, piece_not]
    rw [e, rest, pieces_of_length hP₁, row_of_length hP₁]
    simp only [ending, feet, List.nil_append]
    rw [e', pieces_of_length hP', row_of_length hP', h5]
    simp only [ending, feet, rest, List.cons_append, List.nil_append]
    exact List.perm_middle
  · exact (fits_of_isPath hbot htop h4 (by simp [hP, hQ', Layer.cod, Piece.cod])).1
  · exact ne_of_number hm'.2.1 rfl _
  · exact fun h => hm _ (Or.inl h) rfl
  · exact fun b hb => ne_of_number ((List.mem_append.1 hb).elim (hm'.1 b) (hm'.2.2 b)) rfl _
  · exact notMem_coloured hn.2.1.1.2 rfl

end WFoamB.SKTG.Sliced
