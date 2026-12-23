/-
A disc given by chord systems without large square regions has many points of low valence.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Quads
import Mathlib.Tactic.Ring

/-!
# Low valences on a disc without large square regions

By the Euler count the flags that are not good are linearly many in the points of valence less than
four and the vertices.  So a disc in which no window of radius `r` is good has its weight bounded by
`31 (2 r + 1) ^ 2` times these two numbers together.  This is the count in the proof of Lackenby's
Theorem 7.1.

## Main results

* `LowDimensionalTopology.Matching.Sheet.card_saddle`: the flags away from bigons.
* `LowDimensionalTopology.Matching.Sheet.card_not_isGood_le`: those that are not good.
* `LowDimensionalTopology.Matching.Sheet.weight_le_of_forall_not_isWindow`: the bound.
-/

namespace LowDimensionalTopology.Matching

open Equiv StateCircles FlagSurface NormalSurfaces.Knottedness Finset

variable {n : ℕ} {R : Rim n}

namespace Sheet

variable (S : Sheet R) [NeZero n]

/-- The interior points of valence less than four. -/
def lowValence : Finset (Fin n × ℤ) := S.pts.filter fun q => S.valence q < 4

variable {S}

/-- The flags away from bigons are twice the valences. -/
theorem card_saddle :
    Nat.card S.Saddle = 2 * (∑ q ∈ S.pts, S.valence q + ∑ s, S.vertexValence s) := by
  classical
  have hb := S.isBorderedSurface
  have hhalf : Nat.card S.Saddle =
      2 * Nat.card {x : R.Flag S.pts // x.1.2.2 = true ∧ ¬ S.InBigon x} := by
    rw [two_mul, ← Nat.card_sum]
    refine Nat.card_congr
      { toFun := fun x => if hx : x.1.1.2.2 = true then .inl ⟨x.1, hx, x.2⟩
          else .inr ⟨R.changeSide S.pts x.1, by simp [changeSide_fst, hx],
            fun h => x.2 ((inBigon_changeSide _).1 h)⟩
        invFun := Sum.elim (fun x => ⟨x.1, x.2.2⟩)
          fun x => ⟨R.changeSide S.pts x.1, fun h => x.2.2 ((inBigon_changeSide _).1 h)⟩
        left_inv := fun x => by by_cases hx : x.1.1.2.2 = true <;> simp [hx, hb.invol₁]
        right_inv := ?_ }
    rintro (⟨x, hx, hx'⟩ | ⟨x, hx, hx'⟩) <;> simp [hx, changeSide_fst, hb.invol₁]
  have := Fintype.ofFinite (R.Flag S.pts)
  rw [hhalf, ← card_corners, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 2
  ext x
  rw [Finset.mem_filter, Finset.mem_filter]
  exact Iff.rfl

/-- **Few flags are not good**, by the Euler count. -/
theorem card_not_isGood_le
    (hdisc : eulerChar S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts) = 1) :
    Nat.card {x // ¬ S.IsGood x} ≤ 240 * (S.lowValence.card + n) := by
  classical
  have := Fintype.ofFinite (R.Flag S.pts)
  have hb := S.isBorderedSurface
  set T : Finset S.Saddle := univ.filter fun y => y.1.1.2.2 = true
  set W := T.filter fun y => ¬ S.IsSquareCorner y.1.1.1 y.1.1.2.1
  set C := T.filter fun y =>
    ¬ ∃ q : {q // q ∈ S.pts}, S.pointOf y.1 = .inl q ∧ S.valence q = 4
  -- both sides of a point are counted by one corner
  have hback : ∀ y : S.Saddle, S.saddleSide (S.saddleSide y) = y := fun y =>
    Subtype.ext (hb.invol₁ y.1)
  have hflip : ∀ y : S.Saddle, y ∈ T ∨ S.saddleSide y ∈ T := by
    intro y
    by_cases hy : y.1.1.2.2 = true
    · exact Or.inl (mem_filter.2 ⟨mem_univ _, hy⟩)
    · refine Or.inr (mem_filter.2 ⟨mem_univ _, ?_⟩)
      show (R.changeSide S.pts y.1).1.2.2 = true
      simp [changeSide_fst, hy]
  have hsq : ∀ y ∈ T, S.polyTurn^[4] y = y ↔ S.IsSquareCorner y.1.1.1 y.1.1.2.1 := by
    intro y hy
    rw [← S.pow_four_iff_isSquareCorner y.1 (mem_filter.1 hy).2, ← Subtype.coe_inj]
    rfl
  have hsq' : ∀ y : S.Saddle, S.polyTurn^[4] (S.saddleSide y) = S.saddleSide y →
      S.polyTurn^[4] y = y := by
    intro y h
    have key : ∀ z : S.Saddle, S.polyTurn (S.saddleSide (S.polyTurn z)) = S.saddleSide z := by
      intro z
      refine Subtype.ext ?_
      show S.changeEnd (R.changeSide S.pts (R.changeSide S.pts (S.changeEnd
        (R.changeSide S.pts z.1)))) = R.changeSide S.pts z.1
      rw [hb.invol₁, hb.invol₀]
    have key' : ∀ j z, S.polyTurn^[j] (S.saddleSide (S.polyTurn^[j] z)) = S.saddleSide z := by
      intro j
      induction j with
      | zero => exact fun z => rfl
      | succ j ih =>
        intro z
        rw [Function.iterate_succ_apply' S.polyTurn j z, Function.iterate_succ_apply, key]
        exact ih z
    have h' := key' 4 y
    rw [← h] at h'
    exact S.saddleSide.injective ((S.polyTurn.injective.iterate 4) h')
  set f : ℕ → S.Saddle → S.Saddle := fun i y => (S.polyTurn.symm)^[i] y
  have hsub : (univ.filter fun x => ¬ S.IsGood x) ⊆ (W ∪ W.image S.saddleSide) ∪
      (range 4).biUnion fun i => (C ∪ C.image S.saddleSide).image (f i) := by
    intro x hx
    replace hx := (mem_filter.1 hx).2
    simp only [mem_union]
    by_cases hfour : S.polyTurn^[4] x = x
    · refine Or.inr ?_
      simp only [IsGood, hfour, true_and, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      have hmod : S.polyTurn^[i] x = S.polyTurn^[i % 4] x := by
        conv_lhs => rw [← Nat.mod_add_div i 4]
        rw [Function.iterate_add_apply, Function.iterate_mul, Function.iterate_fixed hfour]
      rw [hmod] at hi
      refine mem_biUnion.2 ⟨i % 4, mem_range.2 (Nat.mod_lt _ (by norm_num)),
        mem_image.2 ⟨S.polyTurn^[i % 4] x, ?_, ?_⟩⟩
      · rcases hflip (S.polyTurn^[i % 4] x) with ht | ht
        · exact mem_union.2 (Or.inl (mem_filter.2 ⟨ht, hi⟩))
        · refine mem_union.2 (Or.inr (mem_image.2 ⟨_, mem_filter.2 ⟨ht, ?_⟩, hback _⟩))
          show ¬ ∃ q : {q // q ∈ S.pts},
            S.pointOf (R.changeSide S.pts _) = .inl q ∧ S.valence q = 4
          rw [pointOf_changeSide]
          exact hi
      · exact Function.LeftInverse.iterate S.polyTurn.left_inv _ _
    · refine Or.inl ?_
      rcases hflip x with ht | ht
      · exact Or.inl (mem_filter.2 ⟨ht, fun h => hfour ((hsq x ht).2 h)⟩)
      · exact Or.inr (mem_image.2
          ⟨_, mem_filter.2 ⟨ht, fun h => hfour (hsq' x ((hsq _ ht).2 h))⟩, hback x⟩)
  have h₁ : Nat.card {x // ¬ S.IsGood x} ≤ 2 * W.card + 8 * C.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
    · have := card_image_le (s := W) (f := S.saddleSide)
      exact (card_union_le _ _).trans (by omega)
    · refine (card_biUnion_le.trans (Finset.sum_le_card_nsmul _ _ (2 * C.card) fun i _ => ?_)).trans
        (le_of_eq ?_)
      · have := card_image_le (s := C) (f := S.saddleSide)
        exact card_image_le.trans ((card_union_le _ _).trans (by omega))
      · rw [card_range, smul_eq_mul]
        ring
  have hW : W.card ≤ S.manySidedCorners.card := by
    refine card_le_card_of_injOn (fun y => (y.1.1.1, y.1.1.2.1)) (fun y hy => ?_) ?_
    · obtain ⟨ht, hnsq⟩ := mem_filter.1 hy
      obtain ⟨⟨⟨k, p, b⟩, hp, hm⟩, hbig⟩ := y
      obtain rfl : b = true := (mem_filter.1 ht).2
      simp only [manySidedCorners, mem_coe, mem_biUnion, mem_univ, true_and]
      exact ⟨k, mem_image.2 ⟨p, mem_filter.2
        ⟨hp, hm, fun h => hbig ((inBigon_iff _ rfl).2 h), hnsq⟩, rfl⟩⟩
    · rintro ⟨⟨⟨k, p, b⟩, _⟩, _⟩ hy ⟨⟨⟨k', p', b'⟩, _⟩, _⟩ hy' h
      obtain rfl : b = true := (mem_filter.1 (mem_filter.1 hy).1).2
      obtain rfl : b' = true := (mem_filter.1 (mem_filter.1 hy').1).2
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      rfl
  have hC : C.card ≤ (∑ q ∈ S.pts, if S.valence q = 4 then 0 else S.valence q) +
      ∑ s, S.vertexValence s := by
    have hT : T.card = ∑ q ∈ S.pts, S.valence q + ∑ s, S.vertexValence s := by
      rw [← card_corners, ← card_map (Function.Embedding.subtype _)]
      congr 1
      ext u
      simp only [mem_map, T, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
      exact ⟨fun ⟨y, hy, e⟩ => e ▸ ⟨hy, y.2⟩, fun h => ⟨⟨u, h.2⟩, h.1, rfl⟩⟩
    set good := (univ : Finset {q // q ∈ S.pts}).filter fun q => S.valence q.1 = 4
    have hgood : ∑ q ∈ good, S.valence q ≤ (T.filter fun y =>
        ∃ q : {q // q ∈ S.pts}, S.pointOf y.1 = .inl q ∧ S.valence q = 4).card := by
      rw [sum_congr rfl fun (q : {q // q ∈ S.pts}) (_ : q ∈ good) => (card_corners_inl q).symm]
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [← card_biUnion]
      · refine (le_of_eq ?_).trans (card_image_le (f := Subtype.val))
        congr 1
        ext u
        simp only [good, T, mem_biUnion, mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨q, hq, hu, hbig, hb'⟩
          exact ⟨⟨u, hbig⟩, ⟨hb', q, hu, hq⟩, rfl⟩
        · rintro ⟨y, ⟨hb', q, hu, hq⟩, rfl⟩
          exact ⟨q, hq, hu, y.2, hb'⟩
      · intro q _ q' _ hne
        refine disjoint_left.2 fun u hu hu' => hne ?_
        exact Sum.inl_injective ((mem_filter.1 hu).2.1.symm.trans (mem_filter.1 hu').2.1)
    have hsum : ∑ q ∈ good, S.valence q =
        ∑ q ∈ S.pts, if S.valence q = 4 then S.valence q else 0 := by
      rw [Finset.sum_filter]
      exact sum_coe_sort S.pts fun q => if S.valence q = 4 then S.valence q else 0
    have hsplit : ∑ q ∈ S.pts, S.valence q =
        (∑ q ∈ S.pts, if S.valence q = 4 then S.valence q else 0) +
          ∑ q ∈ S.pts, if S.valence q = 4 then 0 else S.valence q := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun q _ => by split <;> simp
    have := card_filter_add_card_filter_not (s := T) fun y : S.Saddle =>
      ∃ q : {q // q ∈ S.pts}, S.pointOf y.1 = .inl q ∧ S.valence q = 4
    simp only [C]
    omega
  have he := S.euler_count
  rw [hdisc, sum_sub_distrib, sum_const, nsmul_eq_mul, ← Nat.cast_sum, ← Nat.cast_sum] at he
  -- point by point
  have hpt : (∑ q ∈ S.pts, if S.valence q = 4 then 0 else S.valence q) + 5 * (4 * S.pts.card) ≤
      5 * (∑ q ∈ S.pts, S.valence q) + 23 * S.lowValence.card := by
    rw [lowValence, card_filter, card_eq_sum_ones S.pts, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    split <;> split <;> omega
  have hlow4 : 4 * S.pts.card ≤ ∑ q ∈ S.pts, S.valence q + 4 * S.lowValence.card := by
    rw [lowValence, card_filter, card_eq_sum_ones S.pts, Finset.mul_sum, Finset.mul_sum,
      ← sum_add_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    split <;> omega
  omega

/-- **Without a good window of radius `r` the weight is bounded by the points of low valence.** -/
theorem weight_le_of_forall_not_isWindow
    (hdisc : eulerChar S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts) = 1) {r : ℕ}
    (h : ∀ x, ¬ IsWindow S.pointTurn S.polyTurn S.IsGood r x) :
    S.weight ≤ 31 * (2 * r + 1) ^ 2 * (S.lowValence.card + n) := by
  classical
  have h₁ : Nat.card {x // ¬ IsWindow S.pointTurn S.polyTurn S.IsGood r x} = Nat.card S.Saddle :=
    Nat.card_congr (Equiv.subtypeUnivEquiv h)
  have h₂ := card_not_isWindow_le (F := S.pointTurn) (ρ := S.polyTurn) (G := S.IsGood) r
  rw [h₁, card_saddle] at h₂
  have h₃ := Nat.mul_le_mul_left ((2 * r + 1) ^ 2) (card_not_isGood_le hdisc)
  have hlow4 : 4 * S.weight ≤ ∑ q ∈ S.pts, S.valence q + 4 * S.lowValence.card := by
    rw [weight, lowValence, card_filter, card_eq_sum_ones S.pts, Finset.mul_sum, Finset.mul_sum,
      ← sum_add_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    split <;> omega
  obtain ⟨A, hA⟩ : ∃ A, A = (2 * r + 1) ^ 2 := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := hA ▸ Nat.one_le_pow _ _ (by omega)
  rw [← hA] at h₂ h₃ ⊢
  have := Nat.le_mul_of_pos_left (S.lowValence.card + n) hA1
  rw [mul_assoc 31]
  rw [mul_left_comm] at h₃
  omega

end Sheet

end LowDimensionalTopology.Matching
