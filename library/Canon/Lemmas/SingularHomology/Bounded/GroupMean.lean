/-
Invariant means of the bounded functions on a group.
-/
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.Index
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Invariant means on groups

A group has an invariant mean if some functional on real functions is, on the bounded ones,
additive, at most the bound, the identity on constants and invariant under left translation.
Commutative groups have one, and means pass to subgroups and from subgroups of finite index.

## Main definitions

* `SingularSubdivision.HasInvariantMean`: existence of the mean.

## Main results

* `SingularSubdivision.HasInvariantMean.exists_mean_sum`: the mean commutes with finite sums.
* `SingularSubdivision.hasInvariantMean_of_commGroup`: commutative groups.
* `SingularSubdivision.HasInvariantMean.subgroup`: subgroups.
* `SingularSubdivision.HasInvariantMean.of_finiteIndex`: finite extensions upwards.
-/

noncomputable section

open Filter Finset Topology

namespace SingularSubdivision

/-- A real function is bounded. -/
def IsBoundedFun {α : Type*} (x : α → ℝ) : Prop := ∃ C, ∀ a, |x a| ≤ C

theorem IsBoundedFun.comp {α β : Type*} {x : α → ℝ} (h : IsBoundedFun x) (f : β → α) :
    IsBoundedFun fun b => x (f b) :=
  ⟨h.choose, fun b => h.choose_spec (f b)⟩

theorem IsBoundedFun.add {α : Type*} {x y : α → ℝ} (hx : IsBoundedFun x) (hy : IsBoundedFun y) :
    IsBoundedFun fun a => x a + y a :=
  ⟨hx.choose + hy.choose, fun a =>
    (abs_add_le _ _).trans (add_le_add (hx.choose_spec a) (hy.choose_spec a))⟩

theorem IsBoundedFun.neg {α : Type*} {x : α → ℝ} (hx : IsBoundedFun x) :
    IsBoundedFun fun a => -x a :=
  ⟨hx.choose, fun a => by rw [abs_neg]; exact hx.choose_spec a⟩

theorem IsBoundedFun.sum {α κ : Type*} (s : Finset κ) {x : κ → α → ℝ}
    (h : ∀ j ∈ s, IsBoundedFun (x j)) : IsBoundedFun fun a => ∑ j ∈ s, x j a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun a => by simp⟩
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (mem_insert_self j s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

/-- The bounded functions on a group have a mean that is invariant under left translation. -/
def HasInvariantMean (G : Type*) [Mul G] : Prop :=
  ∃ L : (G → ℝ) → ℝ, (∀ (x : G → ℝ) (C : ℝ), (∀ a, |x a| ≤ C) → |L x| ≤ C) ∧
    (∀ c : ℝ, L (fun _ => c) = c) ∧
    (∀ x y : G → ℝ, IsBoundedFun x → IsBoundedFun y → L (fun a => x a + y a) = L x + L y) ∧
    ∀ (g : G) (x : G → ℝ), IsBoundedFun x → L (fun a => x (g * a)) = L x

variable {G : Type*}

/-- A mean commutes with finite sums and with signs. -/
theorem HasInvariantMean.exists_mean_sum [Mul G] (h : HasInvariantMean G) :
    ∃ L : (G → ℝ) → ℝ, (∀ (x : G → ℝ) (C : ℝ), (∀ a, |x a| ≤ C) → |L x| ≤ C) ∧
      (∀ c : ℝ, L (fun _ => c) = c) ∧
      (∀ {k : ℕ} (x : Fin k → G → ℝ), (∀ j, IsBoundedFun (x j)) →
        L (fun a => ∑ j : Fin k, (-1 : ℤ) ^ (j : ℕ) • x j a) =
          ∑ j : Fin k, (-1 : ℤ) ^ (j : ℕ) • L (x j)) ∧
      ∀ (g : G) (x : G → ℝ), IsBoundedFun x → L (fun a => x (g * a)) = L x := by
  classical
  obtain ⟨L, hb, hc, hadd, hinv⟩ := h
  refine ⟨L, hb, hc, ?_, hinv⟩
  intro k x hx
  have hneg : ∀ y : G → ℝ, IsBoundedFun y → L (fun a => -y a) = -L y := fun y hy => by
    have h0 := hadd y (fun a => -y a) hy hy.neg
    simp only [add_neg_cancel, hc] at h0
    linarith
  have hsgn : ∀ (m : ℕ) (y : G → ℝ), IsBoundedFun y →
      IsBoundedFun (fun a => (-1 : ℤ) ^ m • y a) ∧
        L (fun a => (-1 : ℤ) ^ m • y a) = (-1 : ℤ) ^ m • L y := fun m y hy => by
    rcases neg_one_pow_eq_or ℤ m with hm | hm <;> simp only [hm, one_smul, neg_smul]
    · exact ⟨hy, trivial⟩
    · exact ⟨hy.neg, hneg y hy⟩
  suffices h : ∀ s : Finset (Fin k), L (fun a => ∑ j ∈ s, (-1 : ℤ) ^ (j : ℕ) • x j a) =
      ∑ j ∈ s, (-1 : ℤ) ^ (j : ℕ) • L (x j) from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hc 0
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [hadd _ _ (hsgn _ _ (hx j)).1 (IsBoundedFun.sum s fun i _ => (hsgn _ _ (hx i)).1),
      (hsgn _ _ (hx j)).2, ih]

section Boxes

attribute [local instance] Classical.propDecidable

/-- Translating a box by one of its directions changes a bounded sum over it by little. -/
theorem abs_sum_box_sub_le [CommGroup G] {S : Finset G} {g : G} (hg : g ∈ S) (N : ℕ) {x : G → ℝ}
    {C : ℝ} (hC : ∀ a, |x a| ≤ C) :
    |∑ k : ↥S → Fin (N + 1), (x (g * ∏ a : ↥S, (a : G) ^ (k a : ℕ)) -
      x (∏ a : ↥S, (a : G) ^ (k a : ℕ)))| * ((N : ℝ) + 1) ≤
      Fintype.card (↥S → Fin (N + 1)) * (2 * C) := by
  classical
  let e : (↥S → Fin (N + 1)) ≃ Fin (N + 1) × ({a : ↥S // a ≠ ⟨g, hg⟩} → Fin (N + 1)) :=
    Equiv.funSplitAt (⟨g, hg⟩ : ↥S) _
  -- the other directions of the box
  let R : ({a : ↥S // a ≠ ⟨g, hg⟩} → Fin (N + 1)) → G := fun r =>
    ∏ a : {a : ↥S // a ≠ ⟨g, hg⟩}, ((a : ↥S) : G) ^ (r a : ℕ)
  have hsplit : ∀ k : ↥S → Fin (N + 1),
      (∏ a : ↥S, (a : G) ^ (k a : ℕ)) = g ^ ((e k).1 : ℕ) * R (e k).2 := fun k =>
    Fintype.prod_eq_mul_prod_subtype_ne (fun a : ↥S => (a : G) ^ (k a : ℕ)) (⟨g, hg⟩ : ↥S)
  have hline : ∀ r : G,
      |∑ j : Fin (N + 1), (x (g * (g ^ (j : ℕ) * r)) - x (g ^ (j : ℕ) * r))| ≤ 2 * C := by
    intro r
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => x (g * (g ^ j * r)) - x (g ^ j * r)) (N + 1)]
    simp only [← mul_assoc, ← pow_succ']
    rw [Finset.sum_range_sub (fun j : ℕ => x (g ^ j * r))]
    exact (abs_sub _ _).trans (by linarith [hC (g ^ (N + 1) * r), hC (g ^ 0 * r)])
  simp only [hsplit]
  rw [e.sum_comp (fun q => x (g * (g ^ (q.1 : ℕ) * R q.2)) - x (g ^ (q.1 : ℕ) * R q.2)),
    Fintype.sum_prod_type_right, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun r _ => hline (R r))) (by positivity)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  push_cast
  ring

/-- The average of a function over the box of side `N + 1` in the directions of a finite set. -/
def boxAverage [CommGroup G] (x : G → ℝ) (i : Finset G × ℕ) : ℝ :=
  (∑ k : ↥i.1 → Fin (i.2 + 1), x (∏ a : ↥i.1, (a : G) ^ (k a : ℕ))) /
    Fintype.card (↥i.1 → Fin (i.2 + 1))

theorem abs_boxAverage_le [CommGroup G] {x : G → ℝ} {C : ℝ} (hC : ∀ a, |x a| ≤ C)
    (i : Finset G × ℕ) : |boxAverage x i| ≤ C := by
  have hpos : (0 : ℝ) < Fintype.card (↥i.1 → Fin (i.2 + 1)) := Nat.cast_pos.2 Fintype.card_pos
  rw [boxAverage, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  refine (abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hC _).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

theorem tendsto_boxAverage_mul_sub [CommGroup G] (g : G) {x : G → ℝ} {C : ℝ}
    (hC : ∀ a, |x a| ≤ C) :
    Tendsto (fun i => boxAverage (fun a => x (g * a)) i - boxAverage x i) atTop (𝓝 0) := by
  classical
  refine squeeze_zero_norm' (a := fun i : Finset G × ℕ => 2 * C / ((i.2 : ℝ) + 1)) ?_ ?_
  swap
  · refine Tendsto.comp (g := fun N : ℕ => 2 * C / ((N : ℝ) + 1)) (y := atTop) ?_ ?_
    · exact ((tendsto_const_div_atTop_nhds_zero_nat (2 * C)).comp (tendsto_add_atTop_nat 1)).congr
        fun N => by simp
    · rw [← prod_atTop_atTop_eq]
      exact tendsto_snd

  filter_upwards [eventually_ge_atTop (({g}, 0) : Finset G × ℕ)] with i hi
  have hg : g ∈ i.1 := hi.1 (mem_singleton_self g)
  have hpos : (0 : ℝ) < Fintype.card (↥i.1 → Fin (i.2 + 1)) := Nat.cast_pos.2 Fintype.card_pos
  rw [boxAverage, boxAverage, Real.norm_eq_abs, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
    abs_of_pos hpos, div_le_div_iff₀ hpos (by positivity)]
  exact (abs_sum_box_sub_le hg i.2 hC).trans_eq (mul_comm _ _)

/-- **Commutative groups have invariant means**: limits of the averages over boxes along an
ultrafilter. -/
theorem hasInvariantMean_of_commGroup [CommGroup G] : HasInvariantMean G := by
  classical
  obtain ⟨U, hU⟩ : ∃ U : Ultrafilter (Finset G × ℕ), (U : Filter (Finset G × ℕ)) ≤ atTop :=
    ⟨Ultrafilter.of atTop, Ultrafilter.of_le atTop⟩
  let L : (G → ℝ) → ℝ := fun x => limUnder (U : Filter _) (boxAverage x)
  have hlim : ∀ x : G → ℝ, IsBoundedFun x →
      Tendsto (boxAverage x) (U : Filter _) (𝓝 (L x)) := by
    rintro x ⟨C, hC⟩
    have ht : Tendsto (boxAverage x) (U : Filter _) (𝓟 (Set.Icc (-C) C)) :=
      tendsto_principal.2 (Eventually.of_forall fun i => abs_le.1 (abs_boxAverage_le hC i))
    obtain ⟨l, -, hl⟩ := IsCompact.ultrafilter_le_nhds (isCompact_Icc (a := -C) (b := C))
      (Ultrafilter.map (boxAverage x) U) ht
    exact tendsto_nhds_limUnder ⟨l, hl⟩
  refine ⟨L, fun x C hC => le_of_tendsto (hlim x ⟨C, hC⟩).abs
      (Eventually.of_forall (abs_boxAverage_le hC)),
    fun c => tendsto_nhds_unique (hlim _ ⟨|c|, fun _ => le_rfl⟩)
      (tendsto_const_nhds.congr fun i => ?_),
    fun x y hx hy => tendsto_nhds_unique (hlim _ (hx.add hy))
      (((hlim x hx).add (hlim y hy)).congr fun i => ?_),
    fun g x hx => tendsto_nhds_unique (hlim _ (hx.comp fun a => g * a)) ?_⟩
  · rw [boxAverage, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (Nat.cast_pos.2 Fintype.card_pos).ne']
  · simp only [boxAverage, Finset.sum_add_distrib, add_div]
  · obtain ⟨C, hC⟩ := hx
    simpa using ((tendsto_boxAverage_mul_sub g hC).mono_left hU).add (hlim x ⟨C, hC⟩)

end Boxes

variable [Group G]

/-- An invariant mean restricts to every subgroup. -/
theorem HasInvariantMean.subgroup (h : HasInvariantMean G) (H : Subgroup G) :
    HasInvariantMean ↥H := by
  obtain ⟨L, hb, hc, hadd, hinv⟩ := h
  obtain ⟨T, hT, -⟩ := H.exists_isComplement_right 1
  let π : G → ↥H := fun a => (hT.equiv a).1
  exact ⟨fun x => L fun a => x (π a), fun x C hC => hb _ C fun a => hC _, hc,
    fun x y hx hy => hadd _ _ (hx.comp π) (hy.comp π), fun k x hx => by
      refine Eq.trans (congrArg L (funext fun a => ?_)) (hinv (k : G) _ (hx.comp π))
      simp only [π, Subgroup.IsComplement.equiv_mul_left]⟩

/-- An invariant mean of a subgroup of finite index gives one of the group. -/
theorem HasInvariantMean.of_finiteIndex {H : Subgroup G} [H.FiniteIndex]
    (h : HasInvariantMean ↥H) : HasInvariantMean G := by
  classical
  obtain ⟨L, hb, hc, hadd, hinv⟩ := h
  have : Fintype (G ⧸ H) := Fintype.ofFinite _
  have hpos : (0 : ℝ) < Fintype.card (G ⧸ H) := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨fun x => (∑ q : G ⧸ H, L fun a => x (q.out * a)) / Fintype.card (G ⧸ H),
    fun x C hC => ?_, fun c => ?_, fun x y hx hy => ?_, fun g x hx => ?_⟩
  · rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    refine (abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun q _ => hb _ C fun a => hC _)
      |>.trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  · simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ hpos.ne']
  · simp only [hadd _ _ (hx.comp _) (hy.comp _), Finset.sum_add_distrib, add_div]
  · refine congrArg (fun t : ℝ => t / (Fintype.card (G ⧸ H) : ℝ)) ?_
    refine Fintype.sum_equiv (ι := G ⧸ H) (κ := G ⧸ H)
      (MulAction.toPerm g : Equiv.Perm (G ⧸ H)) (fun q => L fun a => x (g * (q.out * a)))
      (fun q => L fun a => x (q.out * a)) fun q => ?_
    change L _ = L fun a => x ((g • q).out * a)
    have hq : (g • q).out⁻¹ * (g * q.out) ∈ H := by
      rw [← QuotientGroup.eq, QuotientGroup.out_eq']
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rfl
    rw [← hinv ⟨_, hq⟩ (fun a => x ((g • q).out * a)) (hx.comp _)]
    refine congrArg L (funext fun a => congrArg x ?_)
    simp only [Subgroup.coe_mul, mul_assoc, mul_inv_cancel_left]

end SingularSubdivision
