/-
A truncated complex as a complex with an external collar.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.CollarPush
import Canon.Lemmas.LowDimensionalTopology.Tower.Frustum

/-!
# Truncated cones as external collars

In a complex with marked vertices `A`, at most one in each face and only one over each other
vertex, the truncation at `b < 1` is the part without marked vertices with a collar of height one
outside the part under the marked vertices.  With the other vertices in their order the map is
closed: if `P` is a tail sum of the other weights and `a` the weight at `A`, the point at depth
`a / b` has the tail sum `min (P / (1 - b)) (P + a)`.  The inverse is `Q - b * min Q (a / b)`.

## Main definitions and results

* `LowDimensionalTopology.Tower.prismMap`: the map.
* `LowDimensionalTopology.Tower.exists_prismMap`: it is continuous, has few pieces, keeps the points
  without marked weight and is a bijection onto the collared set.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

variable {n : ℕ} {K : AbstractSimplicialComplex (Fin n)} {A : Finset (Fin n)} {b : ℝ}
  {x y : Fin n → ℝ}

/-- The tail sums of the point of the prism over a point of the truncation. -/
def prismTail (A : Finset (Fin n)) (b : ℝ) (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  min (tailWeight A k x / (1 - b)) (tailWeight A k x + ∑ a ∈ A, x a)

/-- The point of the prism over a point of the truncation, with its depth. -/
def prismMap (A : Finset (Fin n)) (b : ℝ) (x : Fin n → ℝ) : (Fin n → ℝ) × ℝ :=
  (fun i => prismTail A b x i - prismTail A b x (i + 1), -((∑ a ∈ A, x a) / b))

/-- A formula for the tail sum in the truncation from that in the prism. -/
theorem sub_mul_min_prismTail (hb : 0 < b) (hb1 : b < 1) {P a : ℝ} :
    min (P / (1 - b)) (P + a) - b * min (min (P / (1 - b)) (P + a)) (a / b) = P := by
  have h1 : (0 : ℝ) < 1 - b := sub_pos.2 hb1
  rcases le_total (P / (1 - b)) (P + a) with h | h
  · rw [min_eq_left h]
    have h2 : P / (1 - b) ≤ a / b := by
      rw [le_div_iff₀ hb]
      have e : P / (1 - b) * b = P / (1 - b) - P := by field_simp; ring
      linarith
    rw [min_eq_left h2]
    field_simp
  · rw [min_eq_right h]
    have h2 : a / b ≤ P + a := by
      rw [div_le_iff₀ hb]
      rw [le_div_iff₀ h1] at h
      nlinarith
    rw [min_eq_right h2, mul_div_cancel₀ _ hb.ne']
    ring

/-- The marked weight in the truncation is at most the level. -/
theorem sum_marked_le (hA : ∀ s ∈ K.faces, (s ∩ A).card ≤ 1) (hb : 0 < b)
    (hx : x ∈ truncation K A b) : ∑ a ∈ A, x a ≤ b := by
  by_cases h : ∃ a ∈ A, x a ≠ 0
  · obtain ⟨a, ha, hne⟩ := h
    rw [Finset.sum_eq_single_of_mem a ha fun a' ha' hne' => not_not.1 fun h' =>
      hne' (eq_of_weight_ne_zero hA hx.1 ha' ha h' hne)]
    exact hx.2 a ha
  · push Not at h
    rw [Finset.sum_eq_zero h]
    exact hb.le

/-- The top tail sum in the prism is one. -/
theorem prismTail_zero (hA : ∀ s ∈ K.faces, (s ∩ A).card ≤ 1) (hb : 0 < b) (hb1 : b < 1)
    (hx : x ∈ truncation K A b) : prismTail A b x 0 = 1 := by
  obtain ⟨F, -, -, hsum, -⟩ := mem_stdRealization_iff.1 hx.1
  have h := tailWeight_zero_add (A := A) x
  rw [hsum] at h
  rw [prismTail, h]
  refine min_eq_right ((one_le_div (sub_pos.2 hb1)).2 ?_)
  linarith [sum_marked_le hA hb hx]

/-- The tail sums of the prism decrease. -/
theorem prismTail_anti (hb1 : b < 1) (hnn : ∀ i, 0 ≤ x i) {j k : ℕ} (h : j ≤ k) :
    prismTail A b x k ≤ prismTail A b x j :=
  min_le_min (div_le_div_of_nonneg_right (tailWeight_anti hnn h) (sub_nonneg.2 hb1.le))
    (by linarith [tailWeight_anti (A := A) hnn h])

/-- The last tail sum of the prism is zero. -/
theorem prismTail_last (hnn : ∀ i, 0 ≤ x i) : prismTail A b x n = 0 := by
  simp [prismTail, tailWeight_of_le le_rfl, Finset.sum_nonneg fun a (_ : a ∈ A) => hnn a]

/-- The point of the prism has weight only where the point of the truncation has unmarked
weight. -/
theorem prismMap_fst_eq_zero {i : Fin n} (hi : i ∈ A ∨ x i = 0) : (prismMap A b x).1 i = 0 := by
  have h : tailWeight A i x = tailWeight A (i + 1) x := by
    rw [tailWeight_succ i x]
    rcases hi with hi | hi <;> simp [hi]
  simp [prismMap, prismTail, h]

/-- Points without marked weight stay. -/
theorem prismMap_of_marked_eq_zero (hb : 0 < b) (hb1 : b < 1) (hnn : ∀ i, 0 ≤ x i)
    (h0 : ∀ a ∈ A, x a = 0) : prismMap A b x = (x, 0) := by
  have hs : ∑ a ∈ A, x a = 0 := Finset.sum_eq_zero h0
  have h : ∀ k, prismTail A b x k = tailWeight A k x := fun k => by
    rw [prismTail, hs, add_zero]
    refine min_eq_right ((le_div_iff₀ (sub_pos.2 hb1)).2 ?_)
    nlinarith [tailWeight_nonneg (A := A) hnn k]
  refine Prod.ext (funext fun i => ?_) (by simp [prismMap, hs])
  simp only [prismMap, h, tailWeight_succ i x]
  by_cases hi : i ∈ A <;> simp [hi, h0]

/-- **The truncation as a collared complex.** -/
theorem exists_prismMap (hA : ∀ s ∈ K.faces, (s ∩ A).card ≤ 1)
    (hone : ∀ F ∈ K.faces, ∀ F' ∈ K.faces, ∀ a ∈ A, ∀ a' ∈ A, a ∈ F → a' ∈ F' →
      ∀ v ∉ A, v ∈ F → v ∈ F' → a = a')
    (hb : 0 < b) (hb1 : b < 1) :
    ContinuousOn (prismMap A b) (truncation K A b) ∧
      HasPiecesOn (n + 1) (prismMap A b) (truncation K A b) ∧
      BijOn (prismMap A b) (truncation K A b)
        (collared {y | y ∈ K.stdRealization ∧ ∀ a ∈ A, y a = 0}
          {y | y ∈ K.stdRealization ∧ (∀ a ∈ A, y a = 0) ∧
            ∃ F ∈ K.faces, (∃ a ∈ A, a ∈ F) ∧ ∀ i ∉ F, y i = 0} fun _ => 1) ∧
      ∀ x ∈ truncation K A b, (∀ a ∈ A, x a = 0) → prismMap A b x = (x, 0) := by
  classical
  have h1 : (0 : ℝ) < 1 - b := sub_pos.2 hb1
  have hcont : Continuous (prismMap A b) := by
    unfold prismMap prismTail
    simp only [tailWeight_apply]
    fun_prop
  refine ⟨hcont.continuousOn, ?_, ⟨fun x hx => ?_, fun x hx x' hx' he => ?_, fun q hq => ?_⟩,
    fun x hx h0 =>
    prismMap_of_marked_eq_zero hb hb1 (mem_stdRealization_iff.1 hx.1).choose_spec.2.1 h0⟩
  · -- one affine map for each number of stretched tails
    let tailMap : Fin (n + 1) → ℕ → (Fin n → ℝ) →ₗ[ℝ] ℝ := fun j k =>
      if j.val ≤ k then (1 - b)⁻¹ • tailWeight A k
      else tailWeight A k + ∑ a ∈ A, LinearMap.proj a
    refine ⟨fun j => ((LinearMap.pi fun i : Fin n => tailMap j i - tailMap j (i + 1)).prod
      (-(b⁻¹ • ∑ a ∈ A, LinearMap.proj a))).toAffineMap, fun x hx => ?_⟩
    obtain ⟨F, -, hnn, -, -⟩ := mem_stdRealization_iff.1 hx.1
    have hex : ∃ k, tailWeight A k x / (1 - b) ≤ tailWeight A k x + ∑ a ∈ A, x a :=
      ⟨n, by simp [tailWeight_of_le le_rfl, Finset.sum_nonneg fun a (_ : a ∈ A) => hnn a]⟩
    have hn : Nat.find hex < n + 1 := Nat.lt_succ_of_le (Nat.find_min' hex
      (by simp [tailWeight_of_le le_rfl, Finset.sum_nonneg fun a (_ : a ∈ A) => hnn a]))
    refine ⟨⟨Nat.find hex, hn⟩, ?_⟩
    have htail : ∀ k, tailMap ⟨Nat.find hex, hn⟩ k x = prismTail A b x k := fun k => by
      simp only [tailMap, prismTail]
      split_ifs with hk
      · rw [min_eq_left, LinearMap.smul_apply, smul_eq_mul, div_eq_inv_mul]
        have h := Nat.find_spec hex
        have hanti := tailWeight_anti (A := A) hnn hk
        rw [div_le_iff₀ h1] at h ⊢
        nlinarith
      · rw [min_eq_right (le_of_not_ge (Nat.find_min hex (not_le.1 hk)))]
        simp [LinearMap.sum_apply]
    refine Prod.ext (funext fun i => ?_) ?_
    · simp only [prismMap, LinearMap.coe_toAffineMap, LinearMap.prod_apply, Function.prod,
        LinearMap.pi_apply, LinearMap.sub_apply, htail]
    · simp [prismMap, div_eq_inv_mul]
  · obtain ⟨F, hF, hnn, hsum, hz⟩ := mem_stdRealization_iff.1 hx.1
    have hmem : (prismMap A b x).1 ∈ K.stdRealization := mem_stdRealization_iff.2
      ⟨F, hF, fun i => sub_nonneg.2 (prismTail_anti hb1 hnn (Nat.le_succ _)),
        by simp only [prismMap]
           rw [sum_sub_succ (prismTail A b x), prismTail_zero hA hb hb1 hx, prismTail_last hnn,
             sub_zero],
        fun i hi => prismMap_fst_eq_zero (.inr (hz i hi))⟩
    have hA0 : ∀ a ∈ A, (prismMap A b x).1 a = 0 := fun a ha => prismMap_fst_eq_zero (.inl ha)
    by_cases h0 : ∑ a ∈ A, x a = 0
    · exact Or.inl ⟨⟨hmem, hA0⟩, by simp [prismMap, h0]⟩
    obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    have hs0 : 0 ≤ ∑ a ∈ A, x a := Finset.sum_nonneg fun a _ => hnn a
    refine Or.inr ⟨⟨hmem, hA0, F, hF, ⟨a, ha, not_not.1 fun h => hne (hz a h)⟩,
      fun i hi => prismMap_fst_eq_zero (.inr (hz i hi))⟩, ?_, ?_⟩
    · simp only [prismMap, neg_le_neg_iff]
      exact (div_le_one hb).2 (sum_marked_le hA hb hx)
    · simp only [prismMap, neg_nonpos]
      exact div_nonneg hs0 hb.le
  · obtain ⟨F, hF, hnn, hsum, hz⟩ := mem_stdRealization_iff.1 hx.1
    obtain ⟨F', hF', hnn', hsum', hz'⟩ := mem_stdRealization_iff.1 hx'.1
    simp only [prismMap, Prod.mk.injEq, neg_inj, div_left_inj' hb.ne'] at he
    obtain ⟨hw, hs⟩ := he
    -- equal differences of tails and equal last tails give equal tails
    have htail : ∀ k, k ≤ n → prismTail A b x k = prismTail A b x' k := by
      intro k hk
      induction hk using Nat.decreasingInduction with
      | self => rw [prismTail_last hnn, prismTail_last hnn']
      | of_succ k hk ih => linarith [congrFun hw ⟨k, hk⟩]
    have hP : ∀ k, k ≤ n → tailWeight A k x = tailWeight A k x' := fun k hk => by
      have h := htail k hk
      simp only [prismTail, hs] at h
      rw [← sub_mul_min_prismTail hb hb1 (P := tailWeight A k x) (a := ∑ a ∈ A, x' a), h,
        sub_mul_min_prismTail hb hb1]
    have hbase : ∀ i, i ∉ A → x i = x' i := fun i hi => by
      have h2 := hP i i.isLt.le
      rw [tailWeight_succ i x, tailWeight_succ i x', hP (i + 1) i.isLt, if_neg hi, if_neg hi] at h2
      linarith
    funext i
    by_cases hi : i ∈ A
    swap
    · exact hbase i hi
    -- a marked vertex with weight is the one over an unmarked vertex with weight
    obtain ⟨v, hvA, hv⟩ : ∃ v, v ∉ A ∧ x v ≠ 0 := by
      by_contra hcon
      simp only [not_exists, not_and, not_not] at hcon
      have h0 : tailWeight A 0 x = 0 := by
        rw [tailWeight_apply]
        exact Finset.sum_eq_zero fun j hj => hcon j (Finset.mem_filter.1 hj).2.1
      have h2 := tailWeight_zero_add (A := A) x
      rw [h0, hsum] at h2
      linarith [sum_marked_le hA hb hx]
    have huniq : ∀ a ∈ A, ∀ a' ∈ A, x a ≠ 0 → x' a' ≠ 0 → a = a' := fun a ha a' ha' hxa hxa' =>
      hone F hF F' hF' a ha a' ha' (not_not.1 fun h => hxa (hz a h))
        (not_not.1 fun h => hxa' (hz' a' h)) v hvA (not_not.1 fun h => hv (hz v h))
        (not_not.1 fun h => hv ((hbase v hvA).trans (hz' v h)))
    have single : ∀ {z : Fin n → ℝ}, z ∈ truncation K A b → z i ≠ 0 → ∑ a ∈ A, z a = z i :=
      fun hzt hne => Finset.sum_eq_single_of_mem i hi fun a' ha' hne' => not_not.1 fun h' =>
        hne' (eq_of_weight_ne_zero hA hzt.1 ha' hi h' hne)
    by_cases h : x i = 0 <;> by_cases h' : x' i = 0
    · rw [h, h']
    · exfalso
      have h2 : ∑ a ∈ A, x a ≠ 0 := by rw [hs, single hx' h']; exact h'
      obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
      exact hne (huniq a ha i hi hne h' ▸ h)
    · exfalso
      have h2 : ∑ a ∈ A, x' a ≠ 0 := by rw [← hs, single hx h]; exact h
      obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
      exact hne (huniq i hi a ha h hne ▸ h')
    · rw [← single hx h, hs, single hx' h']
  · -- the inverse takes `b * min Q s` off the tail sums
    obtain ⟨y, u⟩ := q
    rcases hq with ⟨⟨hy, hy0⟩, rfl⟩ | ⟨⟨hy, hy0, F, hF, ⟨a, ha, haF⟩, hzF⟩, hu, hu'⟩
    · obtain ⟨F, -, hnn, -, -⟩ := mem_stdRealization_iff.1 hy
      exact ⟨y, ⟨hy, fun a ha => (hy0 a ha).trans_le hb.le⟩,
        prismMap_of_marked_eq_zero hb hb1 hnn hy0⟩
    obtain ⟨-, -, hnn, hsum, -⟩ := mem_stdRealization_iff.1 hy
    dsimp only at hy hy0 hzF hnn hsum hu hu'
    set s : ℝ := -u with hs
    set g : ℕ → ℝ := fun k => tailWeight A k y - b * min (tailWeight A k y) s with hg
    set x : Fin n → ℝ := fun i => if i ∈ A then (if i = a then b * s else 0) else g i - g (i + 1)
      with hx
    have hxa : ∑ i ∈ A, x i = b * s := by
      rw [Finset.sum_eq_single_of_mem a ha fun i hi hne => by simp [hx, hi, hne]]
      simp [hx, ha]
    have htail : ∀ k, k ≤ n → tailWeight A k x = g k := by
      intro k hk
      induction hk using Nat.decreasingInduction with
      | self =>
        simp [hg, tailWeight_of_le le_rfl, min_eq_left (show (0 : ℝ) ≤ s by linarith)]
      | of_succ k hk ih =>
        obtain ⟨i, rfl⟩ : ∃ i : Fin n, i.val = k := ⟨⟨k, hk⟩, rfl⟩
        rw [tailWeight_succ i x, ih]
        by_cases hi : i ∈ A
        · simp [hg, hi, tailWeight_succ i y]
        · simp [hx, hi]
    have h0 : tailWeight A 0 y = 1 := by
      have h := tailWeight_zero_add (A := A) y
      rwa [hsum, Finset.sum_eq_zero hy0, add_zero] at h
    have hmono : ∀ {P Q : ℝ}, P ≤ Q → P - b * min P s ≤ Q - b * min Q s := fun {P Q} h => by
      have h2 : min Q s ≤ min P s + (Q - P) := by
        rcases le_total P s with h' | h'
        · rw [min_eq_left h']
          linarith [min_le_left Q s]
        · rw [min_eq_right h']
          linarith [min_le_right Q s]
      nlinarith [mul_le_mul_of_nonneg_left h2 hb.le,
        mul_le_mul_of_nonneg_right hb1.le (sub_nonneg.2 h)]
    have hx0 : ∀ i, 0 ≤ x i := fun i => by
      simp only [hx]
      split_ifs
      · exact mul_nonneg hb.le (by linarith)
      · rfl
      · exact sub_nonneg.2 (hmono (tailWeight_anti hnn (Nat.le_succ _)))
    have hxF : ∀ i ∉ F, x i = 0 := fun i hi => by
      simp only [hx]
      split_ifs with h1 h2
      · exact absurd (h2 ▸ haF) hi
      · rfl
      · simp [hg, tailWeight_succ i y, hzF i hi]
    have hxsum : ∑ i, x i = 1 := by
      rw [← tailWeight_zero_add (A := A) x, htail 0 n.zero_le, hxa, hg]
      simp only [h0, min_eq_right (show s ≤ 1 by linarith)]
      ring
    refine ⟨x, ⟨mem_stdRealization_iff.2 ⟨F, hF, hx0, hxsum, hxF⟩, fun i hi => ?_⟩, ?_⟩
    · simp only [hx, if_pos hi]
      split_ifs
      · exact mul_le_of_le_one_right hb.le (by linarith)
      · exact hb.le
    have hprism : ∀ k, k ≤ n → prismTail A b x k = tailWeight A k y := fun k hk => by
      rw [prismTail, htail k hk, hxa, hg]
      simp only
      rcases le_total (tailWeight A k y) s with h | h
      · rw [min_eq_left h, min_eq_left]
        · field_simp
        · rw [div_le_iff₀ h1]
          nlinarith [mul_nonneg (mul_nonneg hb.le h1.le) (sub_nonneg.2 h)]
      · rw [min_eq_right h, min_eq_right]
        · ring
        · rw [le_div_iff₀ h1]
          nlinarith [mul_nonneg (mul_nonneg hb.le h1.le) (sub_nonneg.2 h)]
    refine Prod.ext (funext fun i => ?_) ?_
    · simp only [prismMap]
      rw [hprism i i.isLt.le, hprism (i + 1) i.isLt, tailWeight_succ i y]
      by_cases hi : i ∈ A <;> simp [hi, hy0]
    · simp only [prismMap, hxa]
      rw [mul_div_cancel_left₀ s hb.ne', hs, neg_neg]

end LowDimensionalTopology.Tower
