import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The cone over a cycle is a plane

The weights on `n ≥ 3` points in cyclic order that live on two neighbouring points form the cone
over a cycle. It is a plane, and a homogeneous function that is positive off the origin becomes
the norm.

## Main definitions

* `Canon.cycleCone`: the weights on two neighbouring points.

## Main results

* `Canon.exists_homeomorph_cycleCone`: coordinates in which a homogeneous function is the norm.
-/

noncomputable section

open Set Complex
open scoped Real Topology

namespace Canon

variable {n : ℕ} [NeZero n]

/-- The non-negative weights on points in cyclic order that vanish off two neighbours. -/
def cycleCone (n : ℕ) [NeZero n] : Set (Fin n → ℝ) :=
  {c | (∀ i, 0 ≤ c i) ∧ ∃ i, ∀ j, j ≠ i → j ≠ i + 1 → c j = 0}

/-- The cone is closed under scaling by non-negative numbers. -/
theorem smul_mem_cycleCone {t : ℝ} (ht : 0 ≤ t) {c : Fin n → ℝ} (hc : c ∈ cycleCone n) :
    t • c ∈ cycleCone n := by
  obtain ⟨h0, i, hi⟩ := hc
  exact ⟨fun j ↦ mul_nonneg ht (h0 j), i, fun j h h' ↦ by simp [hi j h h']⟩

namespace CycleCone

/-- The corner of the regular polygon at a point of the cycle. -/
private def corner (k : Fin n) : ℂ := exp (2 * π * I / n) ^ (k : ℕ)

/-- The weighted mean of the corners, not normalised. -/
private def planeMap (c : Fin n → ℝ) : ℂ := ∑ k, (c k : ℂ) * corner k

private theorem pow_root : exp (2 * π * I / n) ^ n = 1 :=
  (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).pow_eq_one

private theorem corner_add (a b : Fin n) : corner (a + b) = corner a * corner b := by
  rw [corner, corner, corner, ← pow_add, Fin.val_add]
  exact (pow_eq_pow_mod _ pow_root).symm

omit [NeZero n] in
private theorem norm_corner (k : Fin n) : ‖corner k‖ = 1 := by
  rw [corner, norm_pow, norm_exp]
  simp [div_re]

omit [NeZero n] in
private theorem re_corner_mul (m : Fin n) :
    (corner m * exp (-(π * I / n))).re = Real.cos ((2 * (m : ℕ) - 1) * π / n) := by
  rw [corner, ← exp_nat_mul, ← exp_add, show ((m : ℕ) : ℂ) * (2 * π * I / n) + -(π * I / n) =
    (((2 * (m : ℕ) - 1) * π / n : ℝ) : ℂ) * I by push_cast; ring, exp_ofReal_mul_I_re]

private theorem cos_corner_le (hn : 3 ≤ n) (m : Fin n) :
    Real.cos ((2 * (m : ℕ) - 1) * π / n) ≤ Real.cos (π / n) ∧
      (m ≠ 0 → m ≠ 1 → Real.cos ((2 * (m : ℕ) - 1) * π / n) < Real.cos (π / n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hn
  have hpos : 0 < π / n := div_pos Real.pi_pos hn0
  have hle : π / n ≤ π := div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ n))
  rcases lt_or_ge (m : ℕ) 2 with h | h
  · refine ⟨le_of_eq ?_, fun h0 h1 ↦ ?_⟩
    · interval_cases hm : (m : ℕ)
      · rw [← Real.cos_neg]
        congr 1
        push_cast
        ring
      · congr 1
        push_cast
        ring
    · have h0' : (m : ℕ) ≠ 0 := fun h ↦ h0 (Fin.ext (by simpa using h))
      have h1' : (m : ℕ) ≠ 1 := fun h ↦ h1 (Fin.ext (by
        rw [h, Fin.val_one', Nat.mod_eq_of_lt (by omega)]))
      omega
  · have hm2 : (2 : ℝ) ≤ (m : ℕ) := by exact_mod_cast h
    have hmn : ((m : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast m.2
    have key : Real.cos ((2 * (m : ℕ) - 1) * π / n) < Real.cos (π / n) := by
      set a : ℝ := (2 * (m : ℕ) - 1) * π / n with ha
      have ha1 : π / n < a := by
        rw [ha]
        exact div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) hn0
      have ha2 : π / n < 2 * π - a := by
        rw [ha, lt_sub_iff_add_lt, ← add_div, div_lt_iff₀ hn0]
        nlinarith [Real.pi_pos]
      rcases le_total a π with hp | hp
      · exact Real.cos_lt_cos_of_nonneg_of_le_pi hpos.le hp ha1
      · rw [← Real.cos_two_pi_sub a]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi hpos.le (by linarith) ha2
    exact ⟨key.le, fun _ _ ↦ key⟩

/-- The direction of the middle of a side. -/
private def middle (j : Fin n) : ℂ := corner (-j) * exp (-(π * I / n))

private theorem re_planeMap_middle (c : Fin n → ℝ) (j : Fin n) :
    (planeMap c * middle j).re =
      ∑ k, c k * Real.cos ((2 * ((k - j : Fin n) : ℕ) - 1) * π / n) := by
  rw [planeMap, Finset.sum_mul, re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [middle, mul_assoc, ← mul_assoc (corner k), ← corner_add, ← sub_eq_add_neg, re_ofReal_mul,
    re_corner_mul]

omit [NeZero n] in
private theorem eq_zero_of_combination (hn : 3 ≤ n) {a b : ℝ}
    (h : (a : ℂ) + b * exp (2 * π * I / n) = 0) : a = 0 ∧ b = 0 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hn
  have him := congrArg Complex.im h
  rw [show (2 * π * I / n : ℂ) = ((2 * π / n : ℝ) : ℂ) * I by push_cast; ring] at h him
  simp only [add_im, ofReal_im, mul_im, ofReal_re, exp_ofReal_mul_I_im, zero_mul, zero_add,
    zero_im, add_zero] at him
  have hs : 0 < Real.sin (2 * π / n) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ hn0]
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  obtain rfl : b = 0 := (mul_eq_zero.1 him).resolve_right hs.ne'
  simpa using h

private theorem planeMap_injOn (hn : 3 ≤ n) : InjOn (planeMap (n := n)) (cycleCone n) := by
  have hne : ∀ i : Fin n, i ≠ i + 1 := fun i h ↦ by
    have h1 : (1 : Fin n) = 0 := left_eq_add.1 h
    have := congrArg Fin.val h1
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)] at this
    simp at this
  rintro c ⟨hc, i, hi⟩ d ⟨hd, j, hj⟩ h
  set C := Real.cos (π / n)
  have hC : 0 < C := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hn
    refine Real.cos_pos_of_mem_Ioo ⟨by have := div_pos Real.pi_pos hn0; linarith [Real.pi_pos], ?_⟩
    rw [div_lt_div_iff₀ hn0 two_pos]
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  have hterm : ∀ (x : Fin n → ℝ), (∀ k, 0 ≤ x k) → ∀ l k : Fin n,
      x k * Real.cos ((2 * ((k - l : Fin n) : ℕ) - 1) * π / n) ≤ x k * C := fun x hx l k ↦
    mul_le_mul_of_nonneg_left (cos_corner_le hn _).1 (hx k)
  -- against the middle of its own side a point has the sum of its weights
  have hown : ∀ (x : Fin n → ℝ) (l : Fin n), (∀ k, k ≠ l → k ≠ l + 1 → x k = 0) →
      (planeMap x * middle l).re = (∑ k, x k) * C := by
    intro x l hl
    rw [re_planeMap_middle, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h0 : k = l
    · subst h0
      rw [sub_self, Fin.val_zero, Nat.cast_zero, mul_zero, zero_sub, neg_one_mul, neg_div,
        Real.cos_neg]
    by_cases h1 : k = l + 1
    · rw [h1, add_sub_cancel_left, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      norm_num [C]
    simp [hl k h0 h1]
  have hother : ∀ (x : Fin n → ℝ), (∀ k, 0 ≤ x k) → ∀ l,
      (planeMap x * middle l).re ≤ (∑ k, x k) * C := fun x hx l ↦ by
    rw [re_planeMap_middle, Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ ↦ hterm x hx l k
  have hsum : ∑ k, c k = ∑ k, d k := by
    refine le_antisymm ?_ ?_ <;> refine le_of_mul_le_mul_right ?_ hC
    · rw [← hown c i hi, h]
      exact hother d hd i
    · rw [← hown d j hj, ← h]
      exact hother c hc j
  -- so both live on one side
  have hcj : ∀ k, k ≠ j → k ≠ j + 1 → c k = 0 := by
    intro k h0 h1
    have heq : ∑ k, c k * Real.cos ((2 * ((k - j : Fin n) : ℕ) - 1) * π / n) = ∑ k, c k * C := by
      rw [← re_planeMap_middle, h, hown d j hj, ← hsum, Finset.sum_mul]
    have := (Finset.sum_eq_sum_iff_of_le fun k _ ↦ hterm c hc j k).1 heq k (Finset.mem_univ k)
    by_contra hk
    exact ((cos_corner_le hn _).2 (sub_ne_zero.2 h0)
      fun h' ↦ h1 (by rw [← h', add_sub_cancel])).ne (mul_left_cancel₀ hk this)
  have hpair : ∀ (x : Fin n → ℝ), (∀ k, k ≠ j → k ≠ j + 1 → x k = 0) →
      planeMap x = corner j * ((x j : ℂ) + x (j + 1) * exp (2 * π * I / n)) := by
    intro x hx
    rw [planeMap, Finset.sum_eq_add j (j + 1) (hne j) (fun k _ hk ↦ by simp [hx k hk.1 hk.2])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h), corner_add,
      show corner (1 : Fin n) = exp (2 * π * I / n) by
        rw [corner, Fin.val_one', Nat.mod_eq_of_lt (by omega), pow_one]]
    ring
  rw [hpair c hcj, hpair d hj] at h
  have hcorner : corner j ≠ 0 := pow_ne_zero _ (exp_ne_zero _)
  obtain ⟨ha, hb⟩ := eq_zero_of_combination hn (a := c j - d j) (b := c (j + 1) - d (j + 1)) (by
    push_cast
    linear_combination mul_left_cancel₀ hcorner h)
  funext k
  by_cases h0 : k = j
  · rw [h0]
    exact sub_eq_zero.1 ha
  by_cases h1 : k = j + 1
  · rw [h1]
    exact sub_eq_zero.1 hb
  rw [hcj k h0 h1, hj k h0 h1]

private theorem planeMap_surjOn (hn : 3 ≤ n) : SurjOn (planeMap (n := n)) (cycleCone n) univ := by
  intro z _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hn
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  set δ : ℝ := 2 * π / n with hδ
  have hδ0 : 0 < δ := by positivity
  have hδπ : δ < π := by
    rw [hδ, div_lt_iff₀ hn0]
    nlinarith [Real.pi_pos]
  have hnδ : (n : ℝ) * δ = 2 * π := by rw [hδ]; field_simp
  obtain ⟨θ, hθ0, hθ1, hz⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ θ < 2 * π ∧ z = ‖z‖ * exp (θ * I) := by
    rcases le_or_gt 0 (arg z) with h | h
    · exact ⟨_, h, by linarith [arg_le_pi z, Real.pi_pos], (norm_mul_exp_arg_mul_I z).symm⟩
    · refine ⟨arg z + 2 * π, by linarith [neg_pi_lt_arg z, Real.pi_pos], by linarith, ?_⟩
      conv_lhs => rw [← norm_mul_exp_arg_mul_I z]
      rw [show ((arg z + 2 * π : ℝ) : ℂ) * I = arg z * I + 2 * π * I by push_cast; ring, exp_add,
        exp_two_pi_mul_I, mul_one]
  set m := ⌊θ / δ⌋₊
  have hm1 : m * δ ≤ θ := (le_div_iff₀ hδ0).1 (Nat.floor_le (by positivity))
  have hm2 : θ < (m + 1) * δ := (div_lt_iff₀ hδ0).1 (Nat.lt_floor_add_one _)
  have hmn : m < n := by
    have : (m : ℝ) * δ < n * δ := by linarith
    exact_mod_cast lt_of_mul_lt_mul_right this hδ0.le
  set α := θ - m * δ with hα
  have hs : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 hδπ
  set i : Fin n := ⟨m, hmn⟩
  have hne : i + 1 ≠ i := fun h ↦ by
    have := congrArg Fin.val (add_eq_left.1 h)
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)] at this
    simp at this
  let a : ℝ := ‖z‖ * Real.sin (δ - α) / Real.sin δ
  let b : ℝ := ‖z‖ * Real.sin α / Real.sin δ
  refine ⟨fun k ↦ if k = i then a else if k = i + 1 then b else 0,
    ⟨fun k ↦ ?_, i, fun k h h' ↦ by simp [h, h']⟩, ?_⟩
  · dsimp only
    split_ifs
    · exact div_nonneg (mul_nonneg (norm_nonneg _)
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))) hs.le
    · exact div_nonneg (mul_nonneg (norm_nonneg _)
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))) hs.le
    · rfl
  · rw [planeMap, Finset.sum_eq_add i (i + 1) hne.symm (fun k _ hk ↦ by simp [hk.1, hk.2])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h), if_pos rfl,
      if_neg hne, if_pos rfl, corner_add,
      show corner (1 : Fin n) = exp (2 * π * I / n) by
        rw [corner, Fin.val_one', Nat.mod_eq_of_lt (by omega), pow_one],
      show corner i = exp (((m * δ : ℝ) : ℂ) * I) by
        rw [corner, ← exp_nat_mul]
        congr 1
        simp only [hδ]
        push_cast
        ring,
      show exp (2 * π * I / n) = exp ((δ : ℂ) * I) by rw [hδ]; push_cast; ring_nf]
    have key : (a : ℂ) + b * exp ((δ : ℂ) * I) = ‖z‖ * exp ((α : ℂ) * I) := by
      apply Complex.ext
      · simp [exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
        simp only [a, b, Real.sin_sub]
        field_simp
        ring
      · simp [exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
        simp only [b]
        field_simp
    conv_rhs => rw [hz, show ((θ : ℂ) * I) = ((m * δ : ℝ) : ℂ) * I + (α : ℂ) * I by
      rw [hα]; push_cast; ring, exp_add]
    linear_combination exp (((m * δ : ℝ) : ℂ) * I) * key

private theorem norm_le_norm_planeMap (hn : 3 ≤ n) :
    ∃ M : ℝ, ∀ c ∈ cycleCone n, ‖c‖ ≤ M * ‖planeMap c‖ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hn
  have hC : 0 < Real.cos (π / n) := by
    refine Real.cos_pos_of_mem_Ioo ⟨by have := div_pos Real.pi_pos hn0; linarith [Real.pi_pos], ?_⟩
    rw [div_lt_div_iff₀ hn0 two_pos]
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  refine ⟨(Real.cos (π / n))⁻¹, fun c ⟨hc, i, hi⟩ ↦ ?_⟩
  have key : (∑ k, c k) * Real.cos (π / n) ≤ ‖planeMap c‖ := by
    have h1 : (planeMap c * middle i).re = (∑ k, c k) * Real.cos (π / n) := by
      rw [re_planeMap_middle, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases h0 : k = i
      · subst h0
        rw [sub_self, Fin.val_zero, Nat.cast_zero, mul_zero, zero_sub, neg_one_mul, neg_div,
          Real.cos_neg]
      by_cases h1 : k = i + 1
      · rw [h1, add_sub_cancel_left, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
        norm_num
      simp [hi k h0 h1]
    rw [← h1]
    refine (re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, middle, norm_mul, norm_corner, norm_exp]
    simp [div_re]
  have hle : ‖c‖ ≤ ∑ k, c k := by
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun k _ ↦ hc k)).2 fun k ↦ ?_
    rw [Real.norm_of_nonneg (hc k)]
    exact Finset.single_le_sum (fun k _ ↦ hc k) (Finset.mem_univ k)
  rw [inv_mul_eq_div, le_div_iff₀ hC]
  exact (mul_le_mul_of_nonneg_right hle hC.le).trans key

end CycleCone

open CycleCone in
/-- The cone over a cycle has coordinates in the plane in which a function that is homogeneous
and positive off the origin becomes the norm. -/
theorem exists_homeomorph_cycleCone (hn : 3 ≤ n) {ρ : (Fin n → ℝ) → ℝ}
    (hρ : ContinuousOn ρ (cycleCone n))
    (hhom : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ cycleCone n, ρ (t • c) = t * ρ c)
    (hpos : ∀ c ∈ cycleCone n, c ≠ 0 → 0 < ρ c) :
    ∃ h : cycleCone n ≃ₜ EuclideanSpace ℝ (Fin 2), ∀ c, ‖h c‖ = ρ c := by
  obtain ⟨M, hM⟩ := norm_le_norm_planeMap hn
  have hcont : Continuous (planeMap (n := n)) := by unfold planeMap; fun_prop
  have hclosed : IsClosed (cycleCone n) := by
    have : cycleCone n = ⋃ i : Fin n, ⋂ j : Fin n, {c | 0 ≤ c j} ∩
        {c | j ≠ i → j ≠ i + 1 → c j = 0} := by
      ext c
      simp only [cycleCone, mem_ofPred_eq, mem_iUnion, mem_iInter, mem_inter_iff]
      exact ⟨fun ⟨h, i, hi⟩ ↦ ⟨i, fun j ↦ ⟨h j, hi j⟩⟩,
        fun ⟨i, hi⟩ ↦ ⟨fun j ↦ (hi j).1, i, fun j ↦ (hi j).2⟩⟩
    rw [this]
    refine isClosed_iUnion_of_finite fun i ↦ isClosed_iInter fun j ↦
      (isClosed_le continuous_const (continuous_apply j)).inter ?_
    by_cases h : j ≠ i ∧ j ≠ i + 1
    · simpa [h.1, h.2] using isClosed_eq (continuous_apply j) continuous_const
    · convert isClosed_univ
      exact eq_univ_of_forall fun c h1 h2 ↦ absurd ⟨h1, h2⟩ h
  let L : cycleCone n → ℂ := fun c ↦ planeMap c.1
  have hL : Continuous L := hcont.comp continuous_subtype_val
  have hLbij : Function.Bijective L :=
    ⟨fun a b h ↦ Subtype.ext (planeMap_injOn hn a.2 b.2 h), fun z ↦
      let ⟨c, hc, hcz⟩ := planeMap_surjOn hn (mem_univ z); ⟨⟨c, hc⟩, hcz⟩⟩
  let e := Equiv.ofBijective L hLbij
  have hLnorm : ∀ z, ‖(e.symm z).1‖ ≤ M * ‖z‖ := fun z ↦ by
    have := hM _ (e.symm z).2
    rwa [show planeMap (e.symm z).1 = z from e.apply_symm_apply z] at this
  have hinv : Continuous e.symm := by
    refine continuous_induced_rng.2 (continuous_iff_continuousAt.2 fun z ↦ ?_)
    have hbdd : ∀ᶠ w in 𝓝 z, ‖w‖ ≤ ‖z‖ + 1 :=
      (continuous_norm.tendsto z).eventually_le_const (by linarith)
    refine (isCompact_closedBall (0 : Fin n → ℝ) (max M 0 * (‖z‖ + 1))).inter_left hclosed
      |>.tendsto_nhds_of_unique_mapClusterPt ?_ fun c hc hcl ↦ ?_
    · filter_upwards [hbdd] with w hw
      refine ⟨(e.symm w).2, mem_closedBall_zero_iff.2 ((hLnorm w).trans ?_)⟩
      exact mul_le_mul (le_max_left _ _) hw (norm_nonneg _) (le_max_right _ _)
    · have h1 := hcl.continuousAt_comp hcont.continuousAt
      rw [show planeMap ∘ Subtype.val ∘ e.symm = id from funext e.apply_symm_apply] at h1
      have h2 : planeMap c = z := eq_of_nhds_neBot (h1.mono Filter.tendsto_id)
      exact congrArg Subtype.val (e.injective (a₁ := ⟨c, hc.1⟩) (a₂ := e.symm z)
        (by rw [e.apply_symm_apply]; exact h2))
  have hzero : (0 : Fin n → ℝ) ∈ cycleCone n := ⟨fun _ ↦ le_rfl, 0, fun _ _ _ ↦ rfl⟩
  have hρ0 : ρ 0 = 0 := by simpa using hhom 0 le_rfl 0 hzero
  have hsmul : ∀ (t : ℝ), 0 ≤ t → ∀ z, (e.symm (t • z)).1 = t • (e.symm z).1 := fun t ht z ↦ by
    refine congrArg Subtype.val ((Equiv.symm_apply_eq e).2
      (?_ : _ = e ⟨_, smul_mem_cycleCone ht (e.symm z).2⟩))
    change t • z = planeMap (t • (e.symm z).1)
    conv_lhs => rw [← e.apply_symm_apply z]
    change t • planeMap (e.symm z).1 = _
    simp [planeMap, Finset.smul_sum, mul_assoc]
  -- the function on the plane, and its least value on the circle
  let σ : ℂ → ℝ := fun z ↦ ρ (e.symm z).1
  have hσ : Continuous σ :=
    hρ.comp_continuous (continuous_subtype_val.comp hinv) fun z ↦ (e.symm z).2
  have he0 : ∀ z, z ≠ 0 → (e.symm z).1 ≠ 0 := fun z hz h ↦ hz <| by
    rw [← e.apply_symm_apply z]
    change planeMap (e.symm z).1 = 0
    simp [planeMap, h]
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn
    ⟨1, by simp⟩ hσ.continuousOn
  have hupos : 0 < σ u := hpos _ (e.symm u).2 (he0 u (by rintro rfl; simp at hu))
  have hσhom : ∀ t : ℝ, 0 ≤ t → ∀ z, σ (t • z) = t * σ z := fun t ht z ↦ by
    change ρ _ = _
    rw [hsmul t ht z, hhom t ht _ (e.symm z).2]
  have hlow : ∀ z, σ u * ‖z‖ ≤ σ z := fun z ↦ by
    rcases eq_or_ne z 0 with rfl | hz
    · simp [σ, show (e.symm 0).1 = 0 by simpa using hsmul 0 le_rfl 0, hρ0]
    · have h1 : σ u ≤ σ (‖z‖⁻¹ • z) := hmin (by simp [hz])
      rw [hσhom _ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (norm_pos_iff.2 hz)] at h1
      linarith
  have hσpos : ∀ z, z ≠ 0 → 0 < σ z := fun z hz ↦
    lt_of_lt_of_le (mul_pos hupos (norm_pos_iff.2 hz)) (hlow z)
  have hσ0 : σ 0 = 0 := by simpa using hσhom 0 le_rfl 0
  -- rescale each ray
  let F : ℂ → ℂ := fun z ↦ (σ z / ‖z‖) • z
  let G : ℂ → ℂ := fun z ↦ (‖z‖ / σ z) • z
  have hFnorm : ∀ z, ‖F z‖ = σ z := fun z ↦ by
    rcases eq_or_ne z 0 with rfl | hz
    · simp [F, hσ0]
    · rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hσpos z hz).le (norm_nonneg _)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 hz)]
  have hFG : ∀ z, F (G z) = z ∧ G (F z) = z := fun z ↦ by
    rcases eq_or_ne z 0 with rfl | hz
    · simp [F, G]
    have hz' := norm_pos_iff.2 hz
    have hs := hσpos z hz
    constructor
    · simp only [F, G]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hσhom _ (by positivity), smul_smul]
      conv_rhs => rw [← one_smul ℝ z]
      congr 1
      field_simp
    · simp only [F, G]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hσhom _ (by positivity), smul_smul]
      conv_rhs => rw [← one_smul ℝ z]
      congr 1
      field_simp
  have hFc : Continuous F := by
    refine continuous_iff_continuousAt.2 fun z ↦ ?_
    rcases eq_or_ne z 0 with rfl | hz
    · rw [ContinuousAt, show F 0 = 0 by simp [F], tendsto_zero_iff_norm_tendsto_zero]
      simpa only [hFnorm, hσ0] using hσ.tendsto 0
    · exact ((hσ.continuousAt.div continuous_norm.continuousAt (norm_ne_zero_iff.2 hz))).smul
        continuousAt_id
  have hGc : Continuous G := by
    refine continuous_iff_continuousAt.2 fun z ↦ ?_
    rcases eq_or_ne z 0 with rfl | hz
    · rw [ContinuousAt, show G 0 = 0 by simp [G], tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun w ↦ ?_)
        (by simpa using (continuous_norm.tendsto (0 : ℂ)).const_mul (σ u)⁻¹)
      rcases eq_or_ne w 0 with rfl | hw
      · simp [G]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (hσpos w hw).le),
        div_mul_eq_mul_div, div_le_iff₀ (hσpos w hw)]
      calc ‖w‖ * ‖w‖ = (σ u)⁻¹ * ‖w‖ * (σ u * ‖w‖) := by field_simp
        _ ≤ (σ u)⁻¹ * ‖w‖ * σ w := by
          refine mul_le_mul_of_nonneg_left (hlow w) ?_
          positivity
    · exact ((continuous_norm.continuousAt.div hσ.continuousAt (hσpos z hz).ne')).smul
        continuousAt_id
  let eC : cycleCone n ≃ₜ ℂ := ⟨e, hL, hinv⟩
  let FG : ℂ ≃ₜ ℂ := ⟨⟨F, G, fun z ↦ (hFG z).2, fun z ↦ (hFG z).1⟩, hFc, hGc⟩
  refine ⟨(eC.trans FG).trans Complex.orthonormalBasisOneI.repr.toHomeomorph, fun c ↦ ?_⟩
  change ‖Complex.orthonormalBasisOneI.repr (F (e c))‖ = _
  rw [LinearIsometryEquiv.norm_map, hFnorm]
  change ρ (e.symm (e c)).1 = _
  rw [e.symm_apply_apply]

end Canon
