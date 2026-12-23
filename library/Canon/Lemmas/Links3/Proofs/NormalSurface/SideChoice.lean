/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurface.Gluing.PieceArcs
import Canon.Lemmas.NormalSurfaces.Crushing.FlatCollar
import Canon.Lemmas.Topology.TetrahedralGluing.MoveSequences
import Canon.Published3.NormalSurface.TransverseOrientation

/-!
# Choices of sides of a flat surface are transverse orientations

The product neighbourhood of a flat normal surface is built from a choice of sides of its discs, a
value in `ZMod 2` for each disc, that agrees across the arcs.  The official notion names a side by
the corners of the tetrahedron on it.  The two notions agree.

## Main definitions and results

* `Published3.Links.SideChoice.sides`: the sides that the values name.
* `Published3.Links.SideChoice.isSideChoice_iff`: the values are a choice of sides exactly when
  these sides are an official transverse orientation.
* `Published3.Links.SideChoice.isTransverseOrientation_iff`: all official transverse orientations
  are of this form.
-/

open NormalSurface NormalSurfaces

namespace Published3.Links.SideChoice

open Published3.NormalSurface

variable {n : ℕ}

/-- The type of squares with an arc around the corner `c` of the face opposite to `a`. -/
def squareType : Fin 4 → Fin 4 → Fin 7 :=
  ![![4, 4, 5, 6], ![4, 4, 6, 5], ![5, 6, 4, 4], ![6, 5, 4, 4]]

/-- The discs of the type `k`. -/
def discs (y : Fin n × Fin 7 → ℕ) (t : Fin n) (k : Fin 7) : List (Σ k, Fin (y (t, k))) :=
  (List.finRange (y (t, k))).map (Sigma.mk k)

/-- The discs with an arc around a corner: the triangles, then the squares of one type. -/
theorem arcDiscs_eq (y : Fin n × Fin 7 → ℕ) (t : Fin n) {a c : Fin 4} (h : c ≠ a) :
    arcDiscs y t a c = discs y t (c.castLE (by norm_num)) ++
      if c ∈ discSide (squareType a c) then discs y t (squareType a c)
      else (discs y t (squareType a c)).reverse := by
  refine Eq.trans ?_ (congrArg _ (List.append_nil _))
  fin_cases a <;> fin_cases c <;> first | exact absurd rfl h | rfl

/-- There are as many discs of a type as the coordinates say. -/
theorem length_discs (y : Fin n × Fin 7 → ℕ) (t : Fin n) (k : Fin 7) :
    (discs y t k).length = y (t, k) := by
  simp [discs]

/-- The discs of a type in their order. -/
theorem getElem?_discs {y : Fin n × Fin 7 → ℕ} {t : Fin n} {k : Fin 7} {i : ℕ}
    {D : Σ k, Fin (y (t, k))} : (discs y t k)[i]? = some D ↔ D.1 = k ∧ D.2.val = i := by
  rw [discs, ← List.ofFn_eq_map, List.getElem?_ofFn]
  constructor
  · intro h
    split_ifs at h with hi
    obtain rfl := Option.some.inj h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rw [dif_pos D.2.isLt]

/-- The discs of a type in the opposite order. -/
theorem getElem?_reverse_discs {y : Fin n × Fin 7 → ℕ} {t : Fin n} {k : Fin 7} {i : ℕ}
    {D : Σ k, Fin (y (t, k))} :
    (discs y t k).reverse[i]? = some D ↔ D.1 = k ∧ y (t, k) - 1 - D.2.val = i := by
  by_cases hi : i < y (t, k)
  · rw [List.getElem?_reverse (by rwa [length_discs]), length_discs, getElem?_discs]
    refine and_congr_right ?_
    rintro rfl
    have := D.2.isLt
    omega
  · rw [List.getElem?_eq_none (by simpa [length_discs] using hi)]
    refine iff_of_false (by simp) ?_
    rintro ⟨rfl, rfl⟩
    have := D.2.isLt
    omega

/-- The types with an arc around a corner of a face. -/
theorem arcNumber_eq_one_iff : ∀ (k : Fin 7) {a c : Fin 4}, c ≠ a →
    (arcNumber (k.castLE (by norm_num)) a c = 1 ↔
      k = c.castLE (by norm_num) ∨ k = squareType a c) := by
  decide

/-- Squares are numbered upwards at the corners on their marked side. -/
theorem mem_discSide_squareType_iff : ∀ {a c : Fin 4}, c ≠ a →
    (squareType a c).val ≠ c.val ∧ (c ∈ discSide (squareType a c) ↔
      c.val = 0 ∨ c.val = (squareType a c).val - 3) := by
  decide

variable {τ : Type} (e : τ ≃ Fin n) (x : τ × Fin 10 → ℕ)

/-- The coordinates of the triangles and squares, in a numbering of the tetrahedra. -/
def discCoordinates (p : Fin n × Fin 7) : ℕ :=
  x (e.symm p.1, p.2.castLE (by norm_num))

/-- The discs at a corner are in the order of their arcs. -/
theorem getElem?_arcDiscs {t : Fin n} {a c : Fin 4} (h : c ≠ a) {i : ℕ}
    {D : Σ k, Fin (discCoordinates e x (t, k))} :
    (arcDiscs (discCoordinates e x) t a c)[i]? = some D ↔
      IsPieceArc x (e.symm t, D.1.castLE (by norm_num), D.2) a c i := by
  obtain ⟨k, j, hj⟩ := D
  obtain ⟨h₂, h₃⟩ := mem_discSide_squareType_iff h
  have h₄ := (squareType a c).isLt
  have hkc : k = c.castLE (by norm_num) ↔ k.val = c.val := Fin.ext_iff
  have hkq : k = squareType a c ↔ k.val = (squareType a c).val := Fin.ext_iff
  have hx : discCoordinates e x (t, c.castLE (by norm_num)) =
    x (e.symm t, c.castLE (by norm_num)) := rfl
  have hk : discCoordinates e x (t, k) = x (e.symm t, k.castLE (by norm_num)) := rfl
  have hj' := hk ▸ hj
  simp only [IsPieceArc, arcNumber_eq_one_iff k h, pieceLayer, Fin.val_castLE, hj', true_and]
  rw [arcDiscs_eq _ _ h, List.getElem?_append, length_discs, hx]
  have hc : k.val = c.val →
      x (e.symm t, k.castLE (by norm_num)) = x (e.symm t, c.castLE (by norm_num)) := fun h => by
    rw [← hk, hkc.2 h, hx]
  have hq : k.val = (squareType a c).val →
      discCoordinates e x (t, squareType a c) = x (e.symm t, k.castLE (by norm_num)) := fun h => by
    rw [← hk, hkq.2 h]
  by_cases hi : i < x (e.symm t, c.castLE (by norm_num))
  · rw [if_pos hi, getElem?_discs, hkc, hkq]
    dsimp only
    split_ifs <;> omega
  · rw [if_neg hi]
    by_cases hm : c ∈ discSide (squareType a c)
    · rw [if_pos hm, getElem?_discs, hkc, hkq]
      have := h₃.1 hm
      dsimp only
      split_ifs <;> omega
    · rw [if_neg hm, getElem?_reverse_discs, hkc, hkq]
      have := mt h₃.2 hm
      dsimp only
      split_ifs <;> omega

/-- The corners on the side of a disc that a value names: zero names the marked side. -/
def sides (ν : τ × Fin 10 × ℕ → ZMod 2) (t : Fin n)
    (D : Σ k, Fin (discCoordinates e x (t, k))) : Finset (Fin 4) :=
  if ν (e.symm t, D.1.castLE (by norm_num), D.2) = 0 then discSide D.1 else (discSide D.1)ᶜ

variable {e x}

/-- A side is read in the same way at an arc of the disc. -/
theorem mem_sides_iff {ν : τ × Fin 10 × ℕ → ZMod 2} {t : Fin n}
    {D : Σ k, Fin (discCoordinates e x (t, k))} {a c : Fin 4}
    (h : arcNumber (D.1.castLE (by norm_num)) a c = 1) :
    c ∈ sides e x ν t D ↔ ν (e.symm t, D.1.castLE (by norm_num), D.2) +
      layerReversal (D.1.castLE (by norm_num)) c = 0 := by
  have key : ∀ (k : Fin 7) (a c : Fin 4), arcNumber (k.castLE (by norm_num)) a c = 1 →
      (c ∈ discSide k ↔ layerReversal (k.castLE (by norm_num)) c = 0) := by
    decide
  have hadd : ∀ v w : ZMod 2, v ≠ 0 → (¬w = 0 ↔ v + w = 0) := by
    decide
  rw [sides]
  split_ifs with hν
  · rw [hν, zero_add, key _ _ _ h]
  · rw [Finset.mem_compl, key _ _ _ h, hadd _ _ hν]

/-- **Choices of sides are transverse orientations.** -/
theorem isSideChoice_iff {g : TetrahedralGluing τ} (hx : IsFlatCoordinates g x) (e : τ ≃ Fin n)
    (ν : τ × Fin 10 × ℕ → ZMod 2) :
    IsSideChoice g x ν ↔ IsTransverseOrientation (g.reindex e).toPartialGluing
      (discCoordinates e x) (sides e x ν) := by
  have hdisc {t : Fin n} {a c : Fin 4} {i : ℕ} {q : τ × Fin 10 × ℕ} (hq : IsPieceArc x q a c i)
      (ht : q.1 = e.symm t) : ∃ D : Σ k, Fin (discCoordinates e x (t, k)),
        q = (e.symm t, D.1.castLE (by norm_num), D.2.val) := by
    obtain ⟨_, k, j⟩ := q
    obtain rfl := ht
    have hk : k.val < 7 := by
      by_contra hk
      have := hq.1
      rw [hx.octagon _ _ (not_lt.1 hk)] at this
      exact absurd this (Nat.not_lt_zero _)
    exact ⟨⟨⟨k, hk⟩, j, hq.1⟩, rfl⟩
  have hlen (t : Fin n) {a c : Fin 4} (h : c ≠ a) :
      (arcDiscs (discCoordinates e x) t a c).length =
        TetrahedralGluing.arcSum x (e.symm t, a) c := by
    refine eq_of_forall_lt_iff fun i => ?_
    constructor
    · intro hi
      exact ((getElem?_arcDiscs e x h).1 (List.getElem?_eq_getElem hi)).lt_arcSum
    · intro hi
      obtain ⟨q, hq, ha⟩ := hx.compatible.exists_isPieceArc hi
      obtain ⟨D, rfl⟩ := hdisc ha hq
      exact (List.getElem?_eq_some_iff.1 ((getElem?_arcDiscs e x h).2 ha)).1
  have hall (t a c) (hc : c ≠ a) (u b d) (hd : d ≠ b)
      (h : TetrahedralGluing.arcSum x (e.symm t, a) c =
        TetrahedralGluing.arcSum x (e.symm u, b) d) :
      List.Forall₂ (fun D E => c ∈ sides e x ν t D ↔ d ∈ sides e x ν u E)
        (arcDiscs (discCoordinates e x) t a c) (arcDiscs (discCoordinates e x) u b d) ↔
      ∀ p q i, p.1 = e.symm t → q.1 = e.symm u → IsPieceArc x p a c i → IsPieceArc x q b d i →
        ν p + layerReversal p.2.1 c = ν q + layerReversal q.2.1 d := by
    have hz : ∀ v w : ZMod 2, (v = 0 ↔ w = 0) ↔ v = w := by decide
    rw [List.forall₂_iff_get, and_iff_right (by rw [hlen t hc, hlen u hd, h])]
    constructor
    · intro H p q i hp hq hpa hqa
      obtain ⟨D, rfl⟩ := hdisc hpa hp
      obtain ⟨E, rfl⟩ := hdisc hqa hq
      obtain ⟨h₁, e₁⟩ := List.getElem?_eq_some_iff.1 ((getElem?_arcDiscs e x hc).2 hpa)
      obtain ⟨h₂, e₂⟩ := List.getElem?_eq_some_iff.1 ((getElem?_arcDiscs e x hd).2 hqa)
      have := H i h₁ h₂
      rwa [List.get_eq_getElem, List.get_eq_getElem, e₁, e₂, mem_sides_iff hpa.2.1,
        mem_sides_iff hqa.2.1, hz] at this
    · intro H i h₁ h₂
      have a₁ := (getElem?_arcDiscs e x hc).1 (List.getElem?_eq_getElem h₁)
      have a₂ := (getElem?_arcDiscs e x hd).1 (List.getElem?_eq_getElem h₂)
      rw [List.get_eq_getElem, List.get_eq_getElem, mem_sides_iff a₁.2.1, mem_sides_iff a₂.2.1, hz]
      exact H _ _ i rfl rfl a₁ a₂
  -- the arcs of two glued faces, read in the numbering
  have hglue (t a c) (hc : c ≠ a) := hall t a c hc ((g.reindex e).partner (t, a)).1
    ((g.reindex e).partner (t, a)).2 ((g.reindex e).vertexMap (t, a) c)
    (by
      rw [← (g.reindex e).vertexMap_self]
      exact ((g.reindex e).vertexMap (t, a)).injective.ne hc)
    (by simp [hx.matching (e.symm t, a), TetrahedralGluing.reindex])
  constructor
  · intro h
    refine ⟨fun t D => ?_, fun t a u σ hp c hc => ?_⟩
    · rw [sides]
      split_ifs <;> simp
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp)
      refine (hglue t a c hc).2 fun ⟨_, p⟩ q i hp hq hpa hqa => ?_
      obtain rfl := hp
      exact h _ q _ _ _ hc.symm hpa (by simpa [TetrahedralGluing.reindex] using hq) hqa
  · rintro ⟨-, h⟩ ⟨p₁, p⟩ q a b i hab hp hq hqa
    obtain ⟨t, rfl⟩ := e.symm.surjective p₁
    exact (hglue t a b hab.symm).1 (h t a _ _ rfl b hab.symm) _ q i rfl
      (by simpa [TetrahedralGluing.reindex] using hq) hp hqa

/-- Every official transverse orientation comes from a choice of sides. -/
theorem isTransverseOrientation_iff {g : TetrahedralGluing τ} (hx : IsFlatCoordinates g x)
    (e : τ ≃ Fin n) (s : ∀ t, (Σ k, Fin (discCoordinates e x (t, k))) → Finset (Fin 4)) :
    IsTransverseOrientation (g.reindex e).toPartialGluing (discCoordinates e x) s ↔
      ∃ ν, IsSideChoice g x ν ∧ sides e x ν = s := by
  classical
  refine ⟨fun h => ?_, fun ⟨ν, hν, hs⟩ => hs ▸ (isSideChoice_iff hx e ν).1 hν⟩
  let ν (p : τ × Fin 10 × ℕ) : ZMod 2 := if ∃ t D, p = (e.symm t, D.1.castLE (by norm_num), D.2) ∧
    s t D = discSide D.1 then 0 else 1
  have hν : sides e x ν = s := by
    refine funext fun t => funext fun D => ?_
    by_cases hD : s t D = discSide D.1
    · rw [sides, if_pos (if_pos ⟨t, D, rfl, hD⟩), hD]
    · rw [sides, if_neg, (h.1 t D).resolve_left hD]
      refine fun h0 => one_ne_zero ((if_neg ?_).symm.trans h0)
      obtain ⟨l, m⟩ := D
      rintro ⟨t', ⟨k, j⟩, hp, hs⟩
      simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Fin.castLE_inj] at hp
      obtain ⟨rfl, rfl, hm⟩ := hp
      obtain rfl := Fin.ext hm
      exact hD hs
  exact ⟨ν, (isSideChoice_iff hx e ν).2 (hν ▸ h), hν⟩

end Published3.Links.SideChoice
