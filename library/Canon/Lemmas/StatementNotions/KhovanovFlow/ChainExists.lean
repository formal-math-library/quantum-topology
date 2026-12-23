/-
Every point of a permutohedron belongs to a chain with parameters.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.ChainUnique
import Canon.Lemmas.StatementNotions.KhovanovFlow.Dropped
import Mathlib.Topology.Order.IntermediateValue

/-!
# The chain of a point of a permutohedron exists

Every point of the permutohedron on the coordinates that drop from a vertex `u` of the cube to a
vertex `v` is the point of a sequence of non-identity morphisms from `u` to `v` with parameters less
than `1`. The last morphism drops the coordinates with the smallest value, the parameter before it
is a root of a quadratic equation, and the rest follows by induction.

## Main results

* `StatementNotions.KhovanovFlow.exists_chainPoint_eq`: the existence.
-/

open CategoryTheory Finset Burnside

namespace StatementNotions.KhovanovFlow

variable {n : ℕ} {u v w : Cube n}

/-- **The chain of a point of a permutohedron exists**, for the points from which a multiple of the
weights is subtracted. -/
theorem exists_chainPoint_sub_eq (N : ℕ) : ∀ (u v : Cube n) (_ : u ⟶ v) (x : Fin n → ℝ) (m r : ℝ),
    #(dropped u v) = N → 0 ≤ m → 0 ≤ r → (dropped u v = ∅ → r = 0) →
    (∀ i ∉ dropped u v, x i = 0) →
    ∑ i ∈ dropped u v, x i = #(dropped u v) * (#(dropped u v) + 1) / 2 - m * r / 2 →
    (∀ T ⊆ dropped u v, (T.card * (T.card + 1) / 2 - m * r / 2 : ℝ) ≤ ∑ i ∈ T, x i) →
    (∀ i ∈ dropped u v, (1 + r - m) / 2 ≤ x i) →
    ∃ (p : Quiver.Path u v) (t : ℕ → unitInterval), NoIdentity p ∧
      (∀ j, j + 1 < p.length → t j ≠ 1) ∧
      ((∀ i ∈ dropped u v, (1 + r - m) / 2 < x i) → ∀ j, j < p.length → t j ≠ 1) ∧
      ∑ i, chainWeight p t i = r ∧
      ∀ i, chainPoint p t i - m / 2 * chainWeight p t i = x i := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro u v f x m r hN hm hr hr0 hx0 hxs hxT hxm
    by_cases hS : dropped u v = ∅
    · have huv : u = v := by
        by_contra h
        exact (dropped_nonempty f fun h' _ => h h').ne_empty hS
      subst huv
      refine ⟨Quiver.Path.nil, fun _ => 0, noIdentity_nil u, fun j hj => ?_, fun _ j hj => ?_, ?_,
        fun i => ?_⟩
      · exact absurd hj (Nat.not_lt_zero _)
      · exact absurd hj (Nat.not_lt_zero _)
      · rw [hr0 hS]
        exact sum_const_zero
      · rw [hx0 i (hS ▸ notMem_empty i)]
        change (0 : ℝ) - m / 2 * 0 = 0
        ring
    · obtain ⟨i₀, hi₀, hmin⟩ := exists_min_image (dropped u v) x (nonempty_iff_ne_empty.mpr hS)
      obtain ⟨w, g, h, hB⟩ := exists_dropped_eq f (filter_subset (fun i => x i = x i₀) _)
      have hmemB : ∀ i, i ∈ dropped w v ↔ i ∈ dropped u v ∧ x i = x i₀ := fun i => by
        rw [hB, mem_filter]
      have hb : (0 : ℝ) < #(dropped w v) :=
        Nat.cast_pos.mpr (card_pos.mpr ⟨i₀, (hmemB i₀).mpr ⟨hi₀, rfl⟩⟩)
      have hcard : (#(dropped u v) : ℝ) = #(dropped u w) + #(dropped w v) := by
        rw [← dropped_union_dropped g h, card_union_of_disjoint (disjoint_dropped u w v),
          Nat.cast_add]
      -- the parameter before the last morphism
      obtain ⟨s, hs, hsr⟩ : ∃ s ∈ Set.Icc (0 : ℝ) 1, s * (2 * x i₀ - 1 + m * s) = r := by
        refine intermediate_value_Icc zero_le_one
          (f := fun s : ℝ => s * (2 * x i₀ - 1 + m * s)) (by fun_prop) ⟨?_, ?_⟩
        · simpa using hr
        · have := hxm i₀ hi₀
          change r ≤ 1 * (2 * x i₀ - 1 + m * 1)
          linarith
      have hms : 0 ≤ m * s := mul_nonneg hm hs.1
      -- the sum of the weights before the last morphism
      have hsumB : ∑ i ∈ dropped w v, x i = #(dropped w v) * x i₀ := by
        rw [sum_congr rfl fun i hi => ((hmemB i).mp hi).2, sum_const, nsmul_eq_mul]
      obtain ⟨r', hr'⟩ : ∃ r', r' = 2 * x i₀ - 1 - #(dropped w v) + m * s := ⟨_, rfl⟩
      have hmr : m * r = m * s * (r' + #(dropped w v)) := by
        rw [hr', ← hsr]
        ring
      have hr'0 : 0 ≤ r' := by
        have h₁ := hxT (dropped w v) fun i hi => ((hmemB i).mp hi).1
        rw [hsumB] at h₁
        have h₂ : 0 ≤ r' * (#(dropped w v) + m * s) := by
          rw [hmr] at h₁
          rw [hr'] at h₁ ⊢
          nlinarith
        exact nonneg_of_mul_nonneg_left h₂ (by linarith)
      have hsum : ∑ i ∈ dropped u w, x i = ∑ i ∈ dropped u v, x i - #(dropped w v) * x i₀ := by
        rw [← dropped_union_dropped g h, sum_union (disjoint_dropped u w v), hsumB]
        ring
      have hlt : #(dropped u w) < N := by
        rw [← hN, ← dropped_union_dropped g h, card_union_of_disjoint (disjoint_dropped u w v)]
        have := Nat.cast_pos.mp hb
        omega
      obtain ⟨p, t, hp, -, ht, hpr, hpx⟩ := ih _ hlt u w g
        (fun i => if i ∈ dropped u w then x i - #(dropped w v) else 0) (#(dropped w v) + m * s) r'
        rfl (by linarith) hr'0 (fun h₀ => by
          rw [h₀, sum_empty, hxs, hcard, h₀, card_empty, Nat.cast_zero, hmr] at hsum
          have h₂ : r' * (#(dropped w v) + m * s) = 0 := by
            rw [hr'] at hsum ⊢
            linear_combination 2 * hsum
          exact (mul_eq_zero.mp h₂).resolve_right (by linarith))
        (fun i hi => if_neg hi) (by
          rw [sum_congr rfl fun i hi => if_pos hi, sum_sub_distrib, hsum, hxs, hmr, hcard,
            sum_const, nsmul_eq_mul, hr']
          ring)
        (fun T hT => by
          have hd : Disjoint T (dropped w v) := (disjoint_dropped u w v).mono_left hT
          have h₁ := hxT (T ∪ dropped w v) (by
            rw [← dropped_union_dropped g h]
            exact union_subset_union_left hT)
          rw [sum_union hd, hsumB, card_union_of_disjoint hd, hmr, hr'] at h₁
          push_cast at h₁
          rw [sum_congr rfl fun i hi => if_pos (hT hi), sum_sub_distrib, sum_const, nsmul_eq_mul,
            hr']
          linarith)
        (fun i hi => by
          rw [if_pos hi, hr']
          have := hmin i (by
            rw [← dropped_union_dropped g h]
            exact mem_union_left _ hi)
          linarith)
      have hstrict := ht fun i hi => by
        have hi' : i ∈ dropped u v := by
          rw [← dropped_union_dropped g h]
          exact mem_union_left _ hi
        have := lt_of_le_of_ne (hmin i hi') fun h₀ =>
          notMem_dropped_of_mem hi ((hmemB i).mpr ⟨hi', h₀.symm⟩)
        rw [if_pos hi, hr']
        linarith
      have hc : ∀ j, j < p.length → Function.update t p.length ⟨s, hs⟩ j = t j := fun j hj =>
        Function.update_of_ne (Nat.ne_of_lt hj) _ _
      have hne : ∀ e, h ≠ eqToHom e := by
        rintro rfl
        rw [dropped_self, card_empty, Nat.cast_zero] at hb
        exact absurd hb (lt_irrefl 0)
      refine ⟨p.cons h, Function.update t p.length ⟨s, hs⟩, (noIdentity_cons p h).mpr ⟨hp, hne⟩,
        fun j hj => ?_, fun h₀ j hj => ?_, ?_, fun i => ?_⟩
      · rw [hc j (Nat.lt_of_succ_lt_succ hj)]
        exact hstrict j (Nat.lt_of_succ_lt_succ hj)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · rw [hc j hj]
          exact hstrict j hj
        · rw [Function.update_self]
          rintro h₁
          have h₁ : s = 1 := congrArg Subtype.val h₁
          have := h₀ i₀ hi₀
          rw [h₁] at hsr
          linarith
      · rw [sum_chainWeight_cons, chainWeight_congr p hc, hpr, Function.update_self, hr', ← hsr]
        ring
      · by_cases h₁ : i ∈ dropped u w
        · rw [chainPoint_cons_sub_of_mem p h _ m h₁, Function.update_self, chainWeight_congr p hc,
            chainPoint_congr p fun j hj => hc j (by omega), hpx i, if_pos h₁]
          ring
        · by_cases h₂ : i ∈ dropped w v
          · rw [chainPoint_cons_sub_of_mem' p h _ m h₂, Function.update_self,
              chainWeight_congr p hc, hpr, hr', ((hmemB i).mp h₂).2]
            ring
          · have h₃ : i ∉ dropped u v := by
              rw [← dropped_union_dropped g h, mem_union, not_or]
              exact ⟨h₁, h₂⟩
            rw [(chainPoint_mem_permutohedron _ _).1 i h₃, chainWeight_of_notMem _ _ h₃, hx0 i h₃]
            ring

/-- **The chain of a point of a permutohedron exists.** Every point of the permutohedron on the
coordinates that drop from `u` to `v` is the point of a sequence of non-identity morphisms with
parameters less than `1` between them. -/
theorem exists_chainPoint_eq (f : u ⟶ v) {x : Fin n → ℝ} (hx : x ∈ permutohedron (dropped u v)) :
    ∃ (p : Quiver.Path u v) (t : ℕ → unitInterval), NoIdentity p ∧
      (∀ j, j + 1 < p.length → t j ≠ 1) ∧ chainPoint p t = x := by
  obtain ⟨p, t, hp, ht, -, -, h⟩ := exists_chainPoint_sub_eq _ u v f x 0 0 rfl le_rfl le_rfl
    (fun _ => rfl) hx.1 (by rw [hx.2.1]; ring) (fun T hT => by
      have := hx.2.2 T hT
      linarith) fun i hi => by
      have := hx.2.2 {i} (singleton_subset_iff.mpr hi)
      rw [card_singleton, sum_singleton] at this
      norm_num at this ⊢
      linarith
  refine ⟨p, t, hp, ht, funext fun i => ?_⟩
  have := h i
  rwa [zero_div, zero_mul, sub_zero] at this

end StatementNotions.KhovanovFlow
