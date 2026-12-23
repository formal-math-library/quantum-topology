/-
The point of a permutohedron that belongs to a chain of vertices of the cube with parameters.
-/
import Canon.Lemmas.Burnside.CoherentBoxes
import Canon.Lemmas.StatementNotions.FlowCategory.Permutohedron
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The point of a chain with parameters

Let `p` be a sequence of composable morphisms of the cube category from `u` to `v`, with a
parameter in `[0, 1]` between every two of them. This file attaches to it a point of the
permutohedron on the coordinates that drop from `u` to `v`. Each coordinate `i` that drops has a
value `1 + Σ c(i, j)`, the sum over the other coordinates `j` that drop. If `i` and `j` drop at two
places between which the parameters have the product `θ`, then `c(i, j)` is `1 - θ / 2` when `i`
drops first and `θ / 2` when `j` drops first, and it is `1 / 2` when they drop together.

So the point of a sequence is made up of the points of its two parts where the parameter between
them is `0`, and two morphisms may be composed where the parameter between them is `1`.

## Main definitions

* `StatementNotions.KhovanovFlow.chainWeight p t i`: the product of the parameters from the place at
  which the coordinate `i` drops.
* `StatementNotions.KhovanovFlow.chainPoint p t`: the point of the sequence `p` at the parameters `t`.

## Main results

* `StatementNotions.KhovanovFlow.chainPoint_mem_permutohedron`: it is a point of a permutohedron.
* `StatementNotions.KhovanovFlow.chainPoint_comp_of_zero`: the rule for a parameter `0`.
* `StatementNotions.KhovanovFlow.chainPoint_contract`: the rule for a parameter `1`.
-/

open CategoryTheory Finset Burnside

namespace StatementNotions.KhovanovFlow

variable {n : ℕ} {u v w x y : Cube n}

/-- The product of the parameters of a sequence of morphisms from the place on at which the
coordinate `i` drops: the parameter `t j` belongs to the morphism number `j`. It is zero if `i` does
not drop. -/
noncomputable def chainWeight {u : Cube n} :
    ∀ {v : Cube n}, Quiver.Path u v → (ℕ → unitInterval) → Fin n → ℝ
  | _, .nil, _ => 0
  | _, @Quiver.Path.cons _ _ _ v w p _, t => fun i =>
    t p.length * (chainWeight p t i + if i ∈ dropped v w then 1 else 0)

/-- The point of the permutohedron on the coordinates that drop along a sequence of morphisms. The
parameter `t j` belongs to the place between the morphisms number `j` and `j + 1`. -/
noncomputable def chainPoint {u : Cube n} :
    ∀ {v : Cube n}, Quiver.Path u v → (ℕ → unitInterval) → Fin n → ℝ
  | _, .nil, _ => 0
  | _, @Quiver.Path.cons _ _ _ v w p _, t =>
    glue (dropped u v) (dropped v w)
      (fun i => chainPoint p t i - #(dropped v w) / 2 * chainWeight p t i)
      (fun i => if i ∈ dropped v w then (1 + #(dropped v w) + ∑ j, chainWeight p t j) / 2 else 0)

theorem chainWeight_cons (p : Quiver.Path u v) (f : v ⟶ w) (t : ℕ → unitInterval) (i : Fin n) :
    chainWeight (p.cons f) t i =
      t p.length * (chainWeight p t i + if i ∈ dropped v w then 1 else 0) :=
  rfl

theorem chainPoint_cons (p : Quiver.Path u v) (f : v ⟶ w) (t : ℕ → unitInterval) :
    chainPoint (p.cons f) t = glue (dropped u v) (dropped v w)
      (fun i => chainPoint p t i - #(dropped v w) / 2 * chainWeight p t i)
      (fun i => if i ∈ dropped v w then (1 + #(dropped v w) + ∑ j, chainWeight p t j) / 2 else 0) :=
  rfl

/-- The weight of a coordinate that does not drop is zero. -/
theorem chainWeight_of_notMem (p : Quiver.Path u v) (t : ℕ → unitInterval) {i : Fin n}
    (hi : i ∉ dropped u v) : chainWeight p t i = 0 := by
  induction p with
  | nil => rfl
  | @cons v w p f ih =>
    rw [← dropped_union_dropped (composePath p) f, mem_union, not_or] at hi
    rw [chainWeight_cons, ih hi.1, if_neg hi.2, add_zero, mul_zero]

/-- A coordinate that drops from `u` to `v` does not drop from `v` to `w`. -/
theorem notMem_dropped_of_mem {i : Fin n} (hi : i ∈ dropped u v) : i ∉ dropped v w :=
  Finset.disjoint_left.mp (disjoint_dropped u v w) hi

/-- A coordinate that drops from `v` to `w` does not drop from `u` to `v`. -/
theorem notMem_dropped_of_mem' {i : Fin n} (hi : i ∈ dropped v w) : i ∉ dropped u v :=
  Finset.disjoint_right.mp (disjoint_dropped u v w) hi

/-- Weights are nonnegative. -/
theorem chainWeight_nonneg (p : Quiver.Path u v) (t : ℕ → unitInterval) (i : Fin n) :
    0 ≤ chainWeight p t i := by
  induction p with
  | nil => exact le_rfl
  | cons p f ih =>
    rw [chainWeight_cons]
    exact mul_nonneg (t _).2.1 (add_nonneg ih (by split_ifs <;> norm_num))

/-- Weights are at most `1`. -/
theorem chainWeight_le_one (p : Quiver.Path u v) (t : ℕ → unitInterval) (i : Fin n) :
    chainWeight p t i ≤ 1 := by
  induction p with
  | nil => exact zero_le_one
  | @cons v w p f ih =>
    rw [chainWeight_cons]
    refine mul_le_one₀ (t _).2.2 (add_nonneg (chainWeight_nonneg p t i)
      (by split_ifs <;> norm_num)) ?_
    split_ifs with h
    · rw [chainWeight_of_notMem p t (notMem_dropped_of_mem' h), zero_add]
    · rwa [add_zero]

/-- The sum of the weights of a sequence with one more morphism. -/
theorem sum_chainWeight_cons (p : Quiver.Path u v) (f : v ⟶ w) (t : ℕ → unitInterval) :
    ∑ i, chainWeight (p.cons f) t i =
      t p.length * (∑ i, chainWeight p t i + #(dropped v w)) := by
  simp only [chainWeight_cons]
  rw [← mul_sum, sum_add_distrib, sum_boole, filter_mem_eq_inter, univ_inter]

/-- **The point of a sequence lies in the permutohedron** on the coordinates that drop. -/
theorem chainPoint_mem_permutohedron (p : Quiver.Path u v) (t : ℕ → unitInterval) :
    chainPoint p t ∈ permutohedron (dropped u v) := by
  induction p with
  | nil =>
    rw [dropped_self]
    exact zero_mem_permutohedron_empty
  | @cons v w p f ih =>
    rw [chainPoint_cons, ← dropped_union_dropped (composePath p) f]
    have hd := disjoint_dropped u v w
    have hT : ∀ i ∈ dropped v w, i ∉ dropped u v := fun i hi => notMem_dropped_of_mem' hi
    have hρ : ∑ i ∈ dropped u v, chainWeight p t i = ∑ i, chainWeight p t i :=
      sum_subset (subset_univ _) fun i _ hi => chainWeight_of_notMem p t hi
    refine ⟨fun i hi => ?_, ?_, fun T hTS => ?_⟩
    · rw [mem_union, not_or] at hi
      rw [glue, if_neg hi.1, if_neg hi.2]
    · rw [sum_union hd, card_union_of_disjoint hd]
      unfold glue
      rw [sum_congr rfl fun i hi => if_pos hi,
        sum_congr rfl fun i hi => (if_neg (hT i hi)).trans (if_pos hi), sum_add_distrib,
        sum_sub_distrib, ← mul_sum, ih.2.1, hρ, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      push_cast
      ring
    · have hT' : T = T ∩ dropped u v ∪ T ∩ dropped v w := by
        rw [← inter_union_distrib_left, inter_eq_left.mpr hTS]
      have hd' : Disjoint (T ∩ dropped u v) (T ∩ dropped v w) :=
        hd.mono inter_subset_right inter_subset_right
      have h₁ := ih.2.2 (T ∩ dropped u v) inter_subset_right
      have h₂ : (#(T ∩ dropped v w) : ℝ) ≤ #(dropped v w) :=
        Nat.cast_le.mpr (card_le_card inter_subset_right)
      have h₃ : ∑ i ∈ T ∩ dropped u v, chainWeight p t i ≤ ∑ i, chainWeight p t i :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => chainWeight_nonneg p t i
      have h₄ : ∑ i ∈ T ∩ dropped u v, chainWeight p t i ≤ #(T ∩ dropped u v) := by
        have := sum_le_card_nsmul (T ∩ dropped u v) (chainWeight p t) 1
          fun i _ => chainWeight_le_one p t i
        rwa [nsmul_eq_mul, mul_one] at this
      have h₅ : (0 : ℝ) ≤ #(T ∩ dropped v w) := Nat.cast_nonneg _
      have h₆ : 0 ≤ ∑ i ∈ T ∩ dropped u v, chainWeight p t i :=
        sum_nonneg fun i _ => chainWeight_nonneg p t i
      unfold glue
      rw [hT', sum_union hd', card_union_of_disjoint hd',
        sum_congr rfl fun i hi => if_pos (mem_inter.mp hi).2,
        sum_congr rfl fun i hi => (if_neg (hT i (mem_inter.mp hi).2)).trans
          (if_pos (mem_inter.mp hi).2), sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
        sum_const, nsmul_eq_mul, nsmul_eq_mul]
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₄),
        mul_nonneg (sub_nonneg.mpr h₂) h₅, mul_nonneg (sub_nonneg.mpr h₂) h₆,
        mul_nonneg h₅ (sub_nonneg.mpr h₃)]

/-- The weights depend only on the parameters of the morphisms. -/
theorem chainWeight_congr (p : Quiver.Path u v) {t t' : ℕ → unitInterval}
    (h : ∀ j, j < p.length → t j = t' j) : chainWeight p t = chainWeight p t' := by
  induction p with
  | nil => rfl
  | cons p f ih =>
    funext i
    rw [chainWeight_cons, chainWeight_cons, ih fun j hj => h j (Nat.lt_succ_of_lt hj),
      h p.length (Nat.lt_succ_self _)]

/-- The point depends only on the parameters between the morphisms. -/
theorem chainPoint_congr (p : Quiver.Path u v) {t t' : ℕ → unitInterval}
    (h : ∀ j, j + 1 < p.length → t j = t' j) : chainPoint p t = chainPoint p t' := by
  induction p with
  | nil => rfl
  | cons p f ih =>
    rw [chainPoint_cons, chainPoint_cons, ih fun j hj => h j (Nat.lt_succ_of_lt hj),
      chainWeight_congr p fun j hj => h j (Nat.succ_lt_succ hj)]

/-- The weights depend continuously on the parameters. -/
theorem continuous_chainWeight (p : Quiver.Path u v) (i : Fin n) :
    Continuous fun t => chainWeight p t i := by
  induction p with
  | nil => exact continuous_const
  | cons p f ih =>
    exact (continuous_subtype_val.comp (continuous_apply _)).mul (ih.add continuous_const)

/-- The point depends continuously on the parameters. -/
theorem continuous_chainPoint (p : Quiver.Path u v) : Continuous (chainPoint p) := by
  induction p with
  | nil => exact continuous_const
  | @cons v w p f ih =>
    refine continuous_pi fun i => ?_
    simp only [chainPoint_cons, glue]
    split_ifs
    · exact (((continuous_apply i).comp ih).sub
        (continuous_const.mul (continuous_chainWeight p i))).add continuous_const
    · exact (continuous_const.add
        (continuous_finsetSum _ fun j _ => continuous_chainWeight p j)).div_const _
    · exact continuous_const

/-- Where the parameter after the last morphism of `p` is `0`, the weights of `p` followed by `q`
are those of `q`. -/
theorem chainWeight_comp_of_zero (p : Quiver.Path u v) (q : Quiver.Path v w)
    (t : ℕ → unitInterval) (hp : 0 < p.length) (ht : t (p.length - 1) = 0) :
    chainWeight (p.comp q) t = chainWeight q (shift p.length t) := by
  induction q with
  | nil =>
    cases p with
    | nil => exact absurd hp (lt_irrefl 0)
    | cons p f =>
      funext i
      change chainWeight (p.cons f) t i = 0
      rw [chainWeight_cons, show t p.length = 0 from ht]
      exact zero_mul _
  | cons q f ih =>
    funext i
    rw [Quiver.Path.comp_cons, chainWeight_cons, chainWeight_cons, ih, Quiver.Path.length_comp]
    rfl

/-- **The rule for a parameter `0`.** Where the parameter between `p` and `q` is `0`, the point of
`p` followed by `q` is made up of the points of `p` and of `q`. -/
theorem chainPoint_comp_of_zero (p : Quiver.Path u v) (q : Quiver.Path v w)
    (t : ℕ → unitInterval) (hp : 0 < p.length) (ht : t (p.length - 1) = 0) :
    chainPoint (p.comp q) t =
      glue (dropped u v) (dropped v w) (chainPoint p t) (chainPoint q (shift p.length t)) := by
  induction q with
  | nil =>
    rw [dropped_self]
    exact (glue_empty_right (chainPoint_mem_permutohedron p t)).symm
  | @cons w x q f ih =>
    rw [Quiver.Path.comp_cons, chainPoint_cons, chainPoint_cons, ih,
      chainWeight_comp_of_zero p q t hp ht]
    funext i
    have hc : (#(dropped v x) : ℝ) = #(dropped v w) + #(dropped w x) := by
      rw [← dropped_union_dropped (composePath q) f,
        card_union_of_disjoint (disjoint_dropped v w x), Nat.cast_add]
    by_cases h₁ : i ∈ dropped u v
    · have h₂ : i ∈ dropped u w := by
        rw [← dropped_union_dropped (composePath p) (composePath q)]
        exact mem_union_left _ h₁
      simp only [glue]
      rw [if_pos h₂, if_pos h₁, if_pos h₁, chainWeight_of_notMem q _ (notMem_dropped_of_mem h₁),
        hc]
      ring
    · by_cases h₂ : i ∈ dropped v w
      · have h₃ : i ∈ dropped u w := by
          rw [← dropped_union_dropped (composePath p) (composePath q)]
          exact mem_union_right _ h₂
        simp only [glue]
        rw [if_pos h₃, if_neg h₁, if_neg h₁, if_pos h₂]
      · have h₃ : i ∉ dropped u w := by
          rw [← dropped_union_dropped (composePath p) (composePath q), mem_union, not_or]
          exact ⟨h₁, h₂⟩
        simp only [glue]
        rw [if_neg h₃, if_neg h₁, if_neg h₂]

/-- Where the parameter between `f` and `g` is `1`, the two morphisms may be composed without a
change of the weights. -/
theorem chainWeight_contract (p : Quiver.Path u v) (f : v ⟶ w) (g : w ⟶ x) (q : Quiver.Path x y)
    (t : ℕ → unitInterval) (ht : t p.length = 1) :
    chainWeight ((p.cons f).comp (g.toPath.comp q)) t =
      chainWeight ((p.cons (f ≫ g)).comp q) (HomotopyCoherentDiagram.skip p.length t) := by
  induction q with
  | nil =>
    funext i
    change chainWeight ((p.cons f).cons g) t i = chainWeight (p.cons (f ≫ g)) _ i
    rw [chainWeight_cons, chainWeight_cons, chainWeight_cons, ht, skip_of_le t le_rfl,
      chainWeight_congr p fun j hj => skip_of_lt t hj, ← dropped_union_dropped f g]
    have hd := disjoint_dropped v w x
    by_cases h₁ : i ∈ dropped v w
    · rw [if_pos h₁, if_neg (notMem_dropped_of_mem h₁), if_pos (mem_union_left _ h₁)]
      simp [Quiver.Path.length_cons]
    · by_cases h₂ : i ∈ dropped w x
      · rw [if_neg h₁, if_pos h₂, if_pos (mem_union_right _ h₂)]
        simp [Quiver.Path.length_cons]
      · rw [if_neg h₁, if_neg h₂, if_neg (by rw [mem_union, not_or]; exact ⟨h₁, h₂⟩)]
        simp [Quiver.Path.length_cons]
  | @cons x y q e ih =>
    funext i
    change chainWeight (((p.cons f).comp (g.toPath.comp q)).cons e) t i =
      chainWeight (((p.cons (f ≫ g)).comp q).cons e) _ i
    rw [chainWeight_cons, chainWeight_cons, ih, skip_of_le t (by
      rw [Quiver.Path.length_comp, Quiver.Path.length_cons]; omega)]
    refine congrArg (fun s : unitInterval => (s : ℝ) * _) (congrArg t ?_)
    simp only [Quiver.Path.length_comp, Quiver.Path.length_cons, Quiver.Path.length_toPath]
    omega

/-- **The rule for a parameter `1`.** Where the parameter between `f` and `g` is `1`, the two
morphisms may be composed without a change of the point. -/
theorem chainPoint_contract (p : Quiver.Path u v) (f : v ⟶ w) (g : w ⟶ x) (q : Quiver.Path x y)
    (t : ℕ → unitInterval) (ht : t p.length = 1) :
    chainPoint ((p.cons f).comp (g.toPath.comp q)) t =
      chainPoint ((p.cons (f ≫ g)).comp q) (HomotopyCoherentDiagram.skip p.length t) := by
  induction q with
  | nil =>
    change chainPoint ((p.cons f).cons g) t = chainPoint (p.cons (f ≫ g)) _
    have hc : (#(dropped v x) : ℝ) = #(dropped v w) + #(dropped w x) := by
      rw [← dropped_union_dropped f g, card_union_of_disjoint (disjoint_dropped v w x),
        Nat.cast_add]
    rw [chainPoint_cons, chainPoint_cons, chainPoint_cons, sum_chainWeight_cons, ht,
      chainWeight_congr p fun j hj => skip_of_lt t hj,
      chainPoint_congr p fun j hj => skip_of_lt t (by omega)]
    funext i
    simp only [glue, chainWeight_cons, ht]
    by_cases h₁ : i ∈ dropped u v
    · rw [if_pos h₁, if_pos (by
        rw [← dropped_union_dropped (composePath p) f]
        exact mem_union_left _ h₁), if_pos h₁, if_neg (notMem_dropped_of_mem h₁), hc]
      simp
      ring
    · by_cases h₂ : i ∈ dropped v w
      · have h₃ : i ∈ dropped v x := by
          rw [← dropped_union_dropped f g]
          exact mem_union_left _ h₂
        rw [if_pos (by
          rw [← dropped_union_dropped (composePath p) f]
          exact mem_union_right _ h₂)]
        simp only [if_neg h₁, if_pos h₂, if_pos h₃, chainWeight_of_notMem p _ h₁, hc]
        simp
        ring
      · rw [if_neg (by
          rw [← dropped_union_dropped (composePath p) f, mem_union, not_or]
          exact ⟨h₁, h₂⟩), if_neg h₁]
        by_cases h₃ : i ∈ dropped w x
        · rw [if_pos h₃, if_pos (by
            rw [← dropped_union_dropped f g]
            exact mem_union_right _ h₃), hc]
          simp
          ring
        · rw [if_neg h₃, if_neg (by
            rw [← dropped_union_dropped f g, mem_union, not_or]
            exact ⟨h₂, h₃⟩)]
  | @cons x y q e ih =>
    change chainPoint (((p.cons f).comp (g.toPath.comp q)).cons e) t =
      chainPoint (((p.cons (f ≫ g)).comp q).cons e) _
    rw [chainPoint_cons, chainPoint_cons, ih, chainWeight_contract p f g q t ht]

end StatementNotions.KhovanovFlow
