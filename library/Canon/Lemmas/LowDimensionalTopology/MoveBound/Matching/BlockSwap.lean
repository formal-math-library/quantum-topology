/-
Exchanging two blocks of the binding of a surface given by chord systems.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Relabel

/-!
# Exchanging two blocks of the binding

Three cuts in gaps divide the binding, read from the first of them, into three intervals.  The
last two are exchanged.  When at every level one of these two is closed under the pairing, no
crossings appear: the parity of the changed pairs between two chords is even.  So the sheet is
relabelled to one on the rim with the vertices permuted, as heavy and as spherical as before.

## Main definitions

* `LowDimensionalTopology.Matching.BlockCuts`: the cuts, with `order` the new order along the binding and
  `vertexPerm` the new numbering of the vertices.

## Main results

* `LowDimensionalTopology.Matching.Sheet.exists_blockSwap`: the relabelled sheet exists.
-/

namespace LowDimensionalTopology.Matching

open Equiv

/-- Three cuts of the binding of `n` vertices in gaps: one before the vertex `j`, and two more with
`a`, respectively `b` vertices between the first cut and them. -/
structure BlockCuts (n : ℕ) where
  /-- The number of the gap of the first cut, plus one. -/
  j : ℕ
  /-- The number of vertices up to the second cut. -/
  a : ℕ
  /-- The number of vertices up to the third cut. -/
  b : ℕ
  /-- The place of the first cut. -/
  i : ℤ
  /-- The place of the second cut. -/
  i₁ : ℤ
  /-- The place of the third cut. -/
  i₂ : ℤ
  /-- The first cut follows a vertex. -/
  one_le : 1 ≤ j
  /-- The first cut is in a gap. -/
  j_le : j ≤ n
  /-- The cuts follow one another. -/
  a_le : a ≤ b
  /-- The cuts follow one another within one turn. -/
  b_le : b ≤ n

variable {n : ℕ}

namespace BlockCuts

variable (C : BlockCuts n) (x y : ℤ ×ₗ ℤ)

/-- The place lies before the first cut. -/
def isBefore : Bool := decide (x < toLex (2 * (C.j : ℤ) - 1, C.i))

/-- The site read from the first cut. -/
def site : ℤ := (ofLex x).1 + if C.isBefore x then 2 * (n : ℤ) else 0

/-- The place read from the first cut. -/
def rot : ℤ ×ₗ ℤ := toLex (C.site x, (ofLex x).2)

/-- The place lies in the second interval. -/
def inFirst : Bool :=
  decide (toLex (2 * ((C.j : ℤ) + C.a) - 1, C.i₁) ≤ C.rot x ∧
    C.rot x < toLex (2 * ((C.j : ℤ) + C.b) - 1, C.i₂))

/-- The place lies in the third interval. -/
def inSecond : Bool :=
  decide (toLex (2 * ((C.j : ℤ) + C.a) - 1, C.i₁) ≤ C.rot x) && !C.inFirst x

/-- The new site read from the first cut. -/
def newSite : ℤ :=
  C.site x + if C.inFirst x then 2 * ((n : ℤ) - C.b)
    else if C.inSecond x then 2 * (C.a : ℤ) - 2 * C.b else 0

/-- The interval of a place in the exchanged order. -/
def blockRank : ℤ := if C.inFirst x then 2 else if C.inSecond x then 1 else 0

/-- The exchanged order read from the first cut. -/
def swapKey : ℤ ×ₗ (ℤ ×ₗ ℤ) := toLex (C.newSite x, toLex (C.blockRank x, (ofLex x).2))

/-- The new site passes the end of the line. -/
def isWrapped : Bool := decide (2 * (n : ℤ) ≤ C.newSite x)

/-- The new site. -/
def orderSite : ℤ := C.newSite x - if C.isWrapped x then 2 * (n : ℤ) else 0

/-- The place of the interval among those meeting at one site. -/
def rank : ℤ := C.blockRank x + if C.isWrapped x then 0 else 3

/-- The new order along the binding. -/
def order : ℤ ×ₗ (ℤ ×ₗ ℤ) := toLex (C.orderSite x, toLex (C.rank x, (ofLex x).2))

variable {x y}

/-- Being in the second interval, read from the first cut. -/
theorem inFirst_iff : C.inFirst x = true ↔
    (2 * ((C.j : ℤ) + C.a) - 1 < C.site x ∨
        2 * ((C.j : ℤ) + C.a) - 1 = C.site x ∧ C.i₁ ≤ (ofLex x).2) ∧
      (C.site x < 2 * ((C.j : ℤ) + C.b) - 1 ∨
        C.site x = 2 * ((C.j : ℤ) + C.b) - 1 ∧ (ofLex x).2 < C.i₂) := by
  simp [inFirst, rot, Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_lt_toLex]

/-- Being in the third interval, read from the first cut. -/
theorem inSecond_iff : C.inSecond x = true ↔
    (2 * ((C.j : ℤ) + C.a) - 1 < C.site x ∨
        2 * ((C.j : ℤ) + C.a) - 1 = C.site x ∧ C.i₁ ≤ (ofLex x).2) ∧
      ¬ (C.site x < 2 * ((C.j : ℤ) + C.b) - 1 ∨
        C.site x = 2 * ((C.j : ℤ) + C.b) - 1 ∧ (ofLex x).2 < C.i₂) := by
  simp [inSecond, inFirst, rot, Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_lt_toLex]
  omega

/-- The second and the third interval are apart. -/
theorem inSecond_of_inFirst (h : C.inFirst x = true) : C.inSecond x = false := by
  simp [inSecond, h]

/-- The site read from the first cut lies within one turn. -/
theorem site_bounds (hx : 0 ≤ (ofLex x).1 ∧ (ofLex x).1 < 2 * n) :
    2 * (C.j : ℤ) - 1 ≤ C.site x ∧ C.site x ≤ 2 * C.j - 1 + 2 * n := by
  have := C.one_le; have := C.j_le
  obtain ⟨⟨x₁, x₂⟩, rfl⟩ := toLex.surjective x
  simp only [site, isBefore, ofLex_toLex, Prod.Lex.toLex_lt_toLex, decide_eq_true_eq] at hx ⊢
  split <;> omega

/-- The exchanged sites lie within one turn. -/
theorem newSite_bounds (hx : 0 ≤ (ofLex x).1 ∧ (ofLex x).1 < 2 * n) :
    2 * (C.j : ℤ) - 1 ≤ C.newSite x ∧ C.newSite x ≤ 2 * C.j - 1 + 2 * n := by
  have := C.a_le; have := C.b_le
  obtain ⟨h₁, h₂⟩ := C.site_bounds hx
  unfold newSite
  by_cases hw : C.inFirst x = true
  · have := C.inFirst_iff.1 hw
    rw [if_pos hw]; omega
  · rw [if_neg hw]
    by_cases hy : C.inSecond x = true
    · have := C.inSecond_iff.1 hy
      rw [if_pos hy]; omega
    · rw [if_neg hy]; omega

/-- The new sites lie on the line. -/
theorem orderSite_bounds (hx : 0 ≤ (ofLex x).1 ∧ (ofLex x).1 < 2 * n) :
    0 ≤ C.orderSite x ∧ C.orderSite x < 2 * n := by
  have := C.one_le; have := C.j_le
  obtain ⟨h₁, h₂⟩ := C.newSite_bounds hx
  unfold orderSite
  by_cases h : C.isWrapped x = true
  · rw [if_pos h]; simp only [isWrapped, decide_eq_true_eq] at h; omega
  · rw [if_neg h]; simp only [isWrapped, decide_eq_true_eq] at h; omega

/-- An even site goes to an even site. -/
theorem orderSite_emod_two : C.orderSite x % 2 = (ofLex x).1 % 2 := by
  simp only [orderSite, newSite, site]
  split_ifs <;> omega

/-- The changed pairs between the second and the third interval. -/
def swapped (x y : ℤ ×ₗ ℤ) : Bool :=
  (C.inFirst x && C.inSecond y) != (C.inSecond x && C.inFirst y)

/-- Reading from the first cut changes the pairs separated by it. -/
theorem decide_rot_lt (hx : 0 ≤ (ofLex x).1 ∧ (ofLex x).1 < 2 * n)
    (hy : 0 ≤ (ofLex y).1 ∧ (ofLex y).1 < 2 * n) :
    decide (C.rot x < C.rot y) = (decide (x < y) != (C.isBefore x != C.isBefore y)) := by
  have := C.one_le; have := C.j_le
  obtain ⟨⟨x₁, x₂⟩, rfl⟩ := toLex.surjective x
  obtain ⟨⟨y₁, y₂⟩, rfl⟩ := toLex.surjective y
  simp only [rot, site, ofLex_toLex] at hx hy ⊢
  by_cases hb : C.isBefore (toLex (x₁, x₂)) = true <;>
    by_cases hb' : C.isBefore (toLex (y₁, y₂)) = true <;>
    (try simp only [Bool.not_eq_true] at hb hb') <;> simp [hb, hb', Prod.Lex.toLex_lt_toLex] <;>
    simp only [isBefore, decide_eq_true_eq, decide_eq_false_iff_not, Prod.Lex.toLex_lt_toLex]
      at hb hb' <;>
    (try rw [Bool.eq_iff_iff]) <;>
    (try simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not]) <;> omega

/-- The exchange changes the swapped pairs. -/
theorem decide_swapKey_lt (hx : 0 ≤ (ofLex x).1 ∧ (ofLex x).1 < 2 * n)
    (hy : 0 ≤ (ofLex y).1 ∧ (ofLex y).1 < 2 * n) :
    decide (C.swapKey x < C.swapKey y) = (decide (C.rot x < C.rot y) != C.swapped x y) := by
  have := C.a_le; have := C.b_le
  obtain ⟨hx₁, hx₂⟩ := C.site_bounds hx
  obtain ⟨hy₁, hy₂⟩ := C.site_bounds hy
  have hW := C.inFirst_iff (x := x)
  have hY := C.inSecond_iff (x := x)
  have hW' := C.inFirst_iff (x := y)
  have hY' := C.inSecond_iff (x := y)
  simp only [swapKey, newSite, blockRank, rot, swapped]
  by_cases h₁ : C.inFirst x = true <;> by_cases h₂ : C.inSecond x = true <;>
    by_cases h₃ : C.inFirst y = true <;> by_cases h₄ : C.inSecond y = true <;>
    (try simp only [Bool.not_eq_true] at h₁ h₂ h₃ h₄) <;>
    simp [h₁, h₂, h₃, h₄, Prod.Lex.toLex_lt_toLex] at hW hY hW' hY' ⊢ <;>
    (try rw [Bool.eq_iff_iff]) <;>
    (try simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not]) <;> omega

/-- **The new order changes the swapped pairs and those separated by the two ends of the line.** -/
theorem decide_order_lt (hx : 0 ≤ (ofLex x).1 ∧ (ofLex x).1 < 2 * n)
    (hy : 0 ≤ (ofLex y).1 ∧ (ofLex y).1 < 2 * n) :
    decide (C.order x < C.order y) =
      ((decide (C.rot x < C.rot y) != C.swapped x y) != (C.isWrapped x != C.isWrapped y)) := by
  rw [← C.decide_swapKey_lt hx hy]
  have := C.one_le; have := C.j_le
  obtain ⟨hx₁, hx₂⟩ := C.newSite_bounds hx
  obtain ⟨hy₁, hy₂⟩ := C.newSite_bounds hy
  have hr : ∀ z, 0 ≤ C.blockRank z ∧ C.blockRank z ≤ 2 := fun z => by
    unfold blockRank; split_ifs <;> omega
  have := hr x; have := hr y
  simp only [order, orderSite, rank, swapKey]
  by_cases h₁ : C.isWrapped x = true <;> by_cases h₂ : C.isWrapped y = true <;>
    (try simp only [Bool.not_eq_true] at h₁ h₂) <;> simp [h₁, h₂, Prod.Lex.toLex_lt_toLex] <;>
    simp only [isWrapped, decide_eq_true_eq, decide_eq_false_iff_not] at h₁ h₂ <;>
    (try rw [Bool.eq_iff_iff]) <;>
    (try simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not]) <;> omega

/-- Different places have different new places. -/
theorem order_injOn (hx : 0 ≤ (ofLex x).1 ∧ (ofLex x).1 < 2 * n)
    (hy : 0 ≤ (ofLex y).1 ∧ (ofLex y).1 < 2 * n) (h : C.order x = C.order y) : x = y := by
  obtain ⟨⟨x₁, x₂⟩, rfl⟩ := toLex.surjective x
  obtain ⟨⟨y₁, y₂⟩, rfl⟩ := toLex.surjective y
  simp only [order, toLex_inj, Prod.mk.injEq, ofLex_toLex] at h hx hy
  obtain ⟨hs, hr, rfl⟩ := h
  obtain rfl : x₁ = y₁ := by
    simp only [orderSite, rank, blockRank, newSite, site, ofLex_toLex] at hs hr
    split_ifs at hs hr <;> omega
  rfl

/-- The new site of a vertex. -/
def vertexSite (s : Fin n) : ℤ := C.orderSite (toLex (2 * (s : ℤ), 0))

/-- The block data of a vertex do not depend on the lifted level. -/
theorem of_vertex (s : Fin n) (l : ℤ) :
    C.orderSite (toLex (2 * (s : ℤ), l)) = C.vertexSite s ∧
      C.rank (toLex (2 * (s : ℤ), l)) = C.rank (toLex (2 * (s : ℤ), 0)) := by
  have hb : C.isBefore (toLex (2 * (s : ℤ), l)) = C.isBefore (toLex (2 * (s : ℤ), 0)) := by
    simp only [isBefore, decide_eq_decide, Prod.Lex.toLex_lt_toLex]; omega
  have hs : C.site (toLex (2 * (s : ℤ), l)) = C.site (toLex (2 * (s : ℤ), 0)) := by
    simp [site, hb]
  have hev : C.site (toLex (2 * (s : ℤ), 0)) % 2 = 0 := by
    simp only [site, ofLex_toLex]; split <;> omega
  have hf : C.inFirst (toLex (2 * (s : ℤ), l)) = C.inFirst (toLex (2 * (s : ℤ), 0)) := by
    simp only [inFirst, rot, ofLex_toLex, hs, decide_eq_decide, Prod.Lex.toLex_le_toLex,
      Prod.Lex.toLex_lt_toLex]
    omega
  have hg : C.inSecond (toLex (2 * (s : ℤ), l)) = C.inSecond (toLex (2 * (s : ℤ), 0)) := by
    simp only [inSecond, hf, rot, ofLex_toLex, hs, Prod.Lex.toLex_le_toLex]
    congr 1
    rw [decide_eq_decide]
    omega
  have hn : C.newSite (toLex (2 * (s : ℤ), l)) = C.newSite (toLex (2 * (s : ℤ), 0)) := by
    simp only [newSite, hs, hf, hg]
  have hw : C.isWrapped (toLex (2 * (s : ℤ), l)) = C.isWrapped (toLex (2 * (s : ℤ), 0)) := by
    simp only [isWrapped, hn]
  simp only [vertexSite, orderSite, rank, blockRank, hn, hw, hf, hg, and_self]

/-- Different vertices have different new sites. -/
theorem vertexSite_injective : Function.Injective C.vertexSite := fun s t h => by
  have hs : 0 ≤ (2 * (s : ℤ)) ∧ 2 * (s : ℤ) < 2 * n := by omega
  have ht : 0 ≤ (2 * (t : ℤ)) ∧ 2 * (t : ℤ) < 2 * n := by omega
  have e₁ := C.newSite_bounds (x := toLex (2 * (s : ℤ), 0)) hs
  have e₂ := C.newSite_bounds (x := toLex (2 * (t : ℤ), 0)) ht
  have f₁ := C.orderSite_emod_two (x := toLex (2 * (s : ℤ), 0))
  have f₂ := C.orderSite_emod_two (x := toLex (2 * (t : ℤ), 0))
  simp only [vertexSite, orderSite, ofLex_toLex] at h f₁ f₂
  have hn : C.newSite (toLex (2 * (s : ℤ), 0)) = C.newSite (toLex (2 * (t : ℤ), 0)) := by
    split_ifs at h f₁ f₂ <;> omega
  have a₁ := C.site_bounds (x := toLex (2 * (s : ℤ), 0)) hs
  have a₂ := C.site_bounds (x := toLex (2 * (t : ℤ), 0)) ht
  have hst : C.site (toLex (2 * (s : ℤ), 0)) = C.site (toLex (2 * (t : ℤ), 0)) := by
    have := C.a_le; have := C.b_le
    have hW := C.inFirst_iff (x := toLex (2 * (s : ℤ), 0))
    have hY := C.inSecond_iff (x := toLex (2 * (s : ℤ), 0))
    have hW' := C.inFirst_iff (x := toLex (2 * (t : ℤ), 0))
    have hY' := C.inSecond_iff (x := toLex (2 * (t : ℤ), 0))
    have p₁ : C.site (toLex (2 * (s : ℤ), 0)) % 2 = 0 := by
      simp only [site, ofLex_toLex]; split <;> omega
    have p₂ : C.site (toLex (2 * (t : ℤ), 0)) % 2 = 0 := by
      simp only [site, ofLex_toLex]; split <;> omega
    simp only [newSite] at hn
    split_ifs at hn <;> simp_all <;> omega
  simp only [site, ofLex_toLex] at hst
  exact Fin.ext (by split_ifs at hst <;> omega)

/-- The new numbering of the vertices. -/
noncomputable def vertexPerm : Perm (Fin n) :=
  Equiv.ofBijective (fun s => ⟨(C.vertexSite s / 2).toNat, by
    have := C.orderSite_bounds (x := toLex (2 * (s : ℤ), 0)) (by simp)
    unfold vertexSite
    omega⟩) <| Finite.injective_iff_bijective.1 fun s t h => by
    have e₁ := C.orderSite_bounds (x := toLex (2 * (s : ℤ), 0)) (by simp)
    have e₂ := C.orderSite_bounds (x := toLex (2 * (t : ℤ), 0)) (by simp)
    have f₁ := C.orderSite_emod_two (x := toLex (2 * (s : ℤ), 0))
    have f₂ := C.orderSite_emod_two (x := toLex (2 * (t : ℤ), 0))
    simp only [Fin.mk.injEq, ofLex_toLex] at h f₁ f₂
    refine C.vertexSite_injective ?_
    unfold vertexSite at h ⊢
    omega

/-- The number of a vertex is half its new site. -/
theorem two_mul_vertexPerm (s : Fin n) : 2 * (C.vertexPerm s : ℤ) = C.vertexSite s := by
  have := C.orderSite_bounds (x := toLex (2 * (s : ℤ), 0)) (by simp)
  have := C.orderSite_emod_two (x := toLex (2 * (s : ℤ), 0))
  simp only [vertexPerm, Equiv.ofBijective_apply, vertexSite, ofLex_toLex] at *
  omega

end BlockCuts

/-- The sites of the points are in range. -/
theorem Rim.key_bounds (R : Rim n) (p : Point n) :
    0 ≤ (ofLex (R.key p)).1 ∧ (ofLex (R.key p)).1 < 2 * n := by
  rcases p with x | x <;> simp only [Rim.key, ofLex_toLex] <;> omega

/-- A change counted at both comparisons with one point cancels. -/
theorem bne_bne_shift (x x' u v w : Bool) :
    ((x != (u != w)) != (x' != (v != w))) = ((x != x') != (u != v)) := by
  cases x <;> cases x' <;> cases u <;> cases v <;> cases w <;> rfl

/-- Changes of two comparisons are collected. -/
theorem bne_bne_comm (x x' u v i i' w : Bool) :
    (((x != (u != w)) != i) != ((x' != (v != w)) != i')) =
      (((x != x') != (i != i')) != (u != v)) := by
  cases x <;> cases x' <;> cases u <;> cases v <;> cases w <;> cases i <;> cases i' <;> rfl

namespace Sheet

variable {R : Rim n} (S : Sheet R) (C : BlockCuts n)

/-- The interval is closed under the pairing of a level. -/
def IsClosedAt (k : ZMod n) (B : ℤ ×ₗ ℤ → Bool) : Prop :=
  ∀ p ∈ R.levelPts S.pts k, B (R.key (S.mate k p)) = B (R.key p)

/-- **Exchanging two blocks.** When at every level one of the two intervals is closed under the
pairing, the interior points can be moved so that the sheet relabels to one in the new order. -/
theorem exists_blockSwap (hC : ∀ k, S.IsClosedAt k C.inFirst ∨ S.IsClosedAt k C.inSecond) :
    ∃ π : Perm (Fin n × ℤ), S.NoCrossingUnder C.vertexPerm π ∧
      ∀ x ∈ S.pts, 2 * ((π x).1 : ℤ) + 1 = C.orderSite (R.key (.inl x)) ∧
        ∀ y ∈ S.pts, (π x).1 = (π y).1 → ((π x).2 < (π y).2 ↔
          C.order (R.key (.inl x)) < C.order (R.key (.inl y))) := by
  classical
  let o : Fin n × ℤ → ℤ ×ₗ (ℤ ×ₗ ℤ) := fun x => C.order (R.key (.inl x))
  let cnt : Fin n × ℤ → ℤ := fun x => ((S.pts.filter fun y => o y < o x).card : ℤ)
  let φ : Fin n × ℤ → Fin n × ℤ := fun x => (⟨(C.orderSite (R.key (.inl x)) / 2).toNat, by
    have := C.orderSite_bounds (R.key_bounds (.inl x)); omega⟩, cnt x)
  have hcnt : ∀ x ∈ S.pts, ∀ y ∈ S.pts, o x < o y → cnt x < cnt y := fun x hx y hy h => by
    refine Int.ofNat_lt.2 (Finset.card_lt_card ⟨fun z hz => ?_, fun hsub => ?_⟩)
    · simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans h⟩
    · exact lt_irrefl (o x) (Finset.mem_filter.1 (hsub (Finset.mem_filter.2 ⟨hx, h⟩))).2
  have hoinj : ∀ p q : Point n, C.order (R.key p) = C.order (R.key q) → p = q := fun p q e =>
    R.key_injective (C.order_injOn (R.key_bounds p) (R.key_bounds q) e)
  have hφ : ∀ x ∈ S.pts, ∀ y ∈ S.pts, φ x = φ y → x = y := fun x hx y hy e => by
    have e₂ : cnt x = cnt y := congrArg Prod.snd e
    by_contra hne
    rcases lt_trichotomy (o x) (o y) with h | h | h
    · exact (hcnt x hx y hy h).ne e₂
    · exact hne (Sum.inl_injective (hoinj _ _ h))
    · exact (hcnt y hy x hx h).ne e₂.symm
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair (fun x : S.pts => x.1) (fun x => φ x.1)
    Subtype.val_injective fun x y e => Subtype.ext (hφ _ x.2 _ y.2 e)
  have hπ' : ∀ x ∈ S.pts, π x = φ x := fun x hx => hπ ⟨x, hx⟩
  have hgap : ∀ x ∈ S.pts, 2 * ((π x).1 : ℤ) + 1 = C.orderSite (R.key (.inl x)) := fun x hx => by
    have h₁ := C.orderSite_bounds (R.key_bounds (.inl x))
    have h₂ := C.orderSite_emod_two (x := R.key (.inl x))
    simp only [hπ' x hx, φ, Rim.key, ofLex_toLex] at *
    omega
  -- the new key follows the new order
  have hkey : ∀ k, ∀ p ∈ R.levelPts S.pts k, ∀ q ∈ R.levelPts S.pts k,
      (R.relabel C.vertexPerm).key (relabelPt C.vertexPerm π p) <
          (R.relabel C.vertexPerm).key (relabelPt C.vertexPerm π q) ↔
        C.order (R.key p) < C.order (R.key q) := by
    rintro k (x | ⟨s, l⟩) hp (y | ⟨t, m⟩) hq <;>
      simp only [Rim.inl_mem_levelPts, relabelPt_inl, relabelPt_inr, Rim.key, Rim.relabel,
        symm_apply_apply] at hp hq ⊢
    · have hg₁ := hgap x hp
      have hg₂ := hgap y hq
      simp only [Rim.key] at hg₁ hg₂
      simp only [BlockCuts.order, Prod.Lex.toLex_lt_toLex, ← hg₁, ← hg₂]
      refine or_congr_right (and_congr_right fun e => ?_)
      rw [hπ' x hp, hπ' y hq]
      constructor
      · intro h
        rcases lt_trichotomy (o x) (o y) with h' | h' | h'
        · simpa [o, BlockCuts.order, Rim.key, Prod.Lex.toLex_lt_toLex, ← hg₁, ← hg₂, e] using h'
        · exact absurd (congrArg cnt (Sum.inl_injective (hoinj _ _ h'))) h.ne
        · exact absurd (hcnt y hq x hp h') h.not_gt
      · intro h
        refine hcnt x hp y hq ?_
        simpa [o, BlockCuts.order, Rim.key, Prod.Lex.toLex_lt_toLex, ← hg₁, ← hg₂, e] using h
    · have hg₁ := hgap x hp
      simp only [Rim.key] at hg₁
      simp only [BlockCuts.order, (C.of_vertex t _).1, ← C.two_mul_vertexPerm,
        Prod.Lex.toLex_lt_toLex, ← hg₁]
      constructor <;> rintro (h | ⟨h, -⟩) <;> omega
    · have hg₂ := hgap y hq
      simp only [Rim.key] at hg₂
      simp only [BlockCuts.order, (C.of_vertex s _).1, ← C.two_mul_vertexPerm,
        Prod.Lex.toLex_lt_toLex, ← hg₂]
      constructor <;> rintro (h | ⟨h, -⟩) <;> omega
    · simp only [BlockCuts.order, (C.of_vertex s _).1, (C.of_vertex t _).1, (C.of_vertex s _).2,
        (C.of_vertex t _).2, ← C.two_mul_vertexPerm, Prod.Lex.toLex_lt_toLex]
      refine or_congr_right (and_congr_right fun e => ?_)
      obtain rfl : s = t := C.vertexPerm.injective (Fin.ext (by omega))
      simp
  refine ⟨π, fun k p hp q hq hqp hqm => ?_, fun x hx => ⟨hgap x hx, fun y hy e => ?_⟩⟩
  · have hm := S.side_mate hp hq hqp hqm
    have hval : ∀ u ∈ R.levelPts S.pts k, ∀ v ∈ R.levelPts S.pts k,
        decide ((R.relabel C.vertexPerm).key (relabelPt C.vertexPerm π u) <
            (R.relabel C.vertexPerm).key (relabelPt C.vertexPerm π v)) =
          (((decide (R.key u < R.key v) != (C.isBefore (R.key u) != C.isBefore (R.key v))) !=
            C.swapped (R.key u) (R.key v)) !=
              (C.isWrapped (R.key u) != C.isWrapped (R.key v))) := fun u hu v hv => by
      rw [decide_eq_decide.2 (hkey k u hu v hv), C.decide_order_lt (R.key_bounds u)
        (R.key_bounds v), C.decide_rot_lt (R.key_bounds u) (R.key_bounds v)]
    have hmp := S.mate_mem k p hp
    have hmq := S.mate_mem k q hq
    simp only [Rim.side] at hm ⊢
    simp only [hval p hp q hq, hval _ hmp q hq, hval p hp _ hmq, hval _ hmp _ hmq, bne_bne_shift,
      bne_bne_comm]
    rw [hm]
    congr 3
    simp only [BlockCuts.swapped]
    rcases hC k with h | h <;> rw [h p hp, h q hq] <;>
      cases C.inFirst (R.key p) <;> cases C.inFirst (R.key q) <;>
      cases C.inSecond (R.key p) <;> cases C.inSecond (R.key q) <;>
      cases C.inFirst (R.key (S.mate k p)) <;> cases C.inFirst (R.key (S.mate k q)) <;>
      cases C.inSecond (R.key (S.mate k p)) <;> cases C.inSecond (R.key (S.mate k q)) <;> rfl
  · have := hkey 0 (.inl x) ((R.inl_mem_levelPts S.pts 0).2 hx) (.inl y)
      ((R.inl_mem_levelPts S.pts 0).2 hy)
    rw [← this]
    simp [Rim.key, Prod.Lex.toLex_lt_toLex, e]

end Sheet

end LowDimensionalTopology.Matching
