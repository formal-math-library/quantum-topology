/-
Twists of a solid torus along its circle factor.
-/
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Twisting a solid torus along its circle

An increasing map of the real line commuting with the translation by one, prescribed at finitely
many points, and the homeomorphism of `AddCircle 1 × D` which applies it where a cut-off function
is `1` and is the identity where that function is `0`.

Route: piecewise linear maps; convex interpolation with the identity.
-/

noncomputable section

open Set

namespace TopologicalFour.Skyscraper

/-- The length of the part of `[a, b]` on the left of `t`. -/
private def leftLength (a b t : ℝ) : ℝ := max 0 (min (t - a) (b - a))

private lemma monotone_leftLength (a b : ℝ) : Monotone (leftLength a b) := fun _ _ h =>
  max_le_max le_rfl (min_le_min (sub_le_sub_right h a) le_rfl)

private lemma leftLength_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (t : ℝ) :
    leftLength a b t + leftLength b c t = leftLength a c t := by
  simp only [leftLength, max_def, min_def]
  split_ifs <;> linarith

private lemma leftLength_of_mem {a b t : ℝ} (ht : t ∈ Icc a b) : leftLength a b t = t - a := by
  simp [leftLength, ht.1, ht.2]

/-- A strictly increasing map of the line commuting with the translation by one, with prescribed
values at finitely many points of one period. -/
theorem exists_degreeOne_map (u v : ℕ → ℝ) (N : ℕ) (hu : ∀ j < N, u j < u (j + 1))
    (hv : ∀ j < N, v j < v (j + 1)) (hu1 : u N = u 0 + 1) (hv1 : v N = v 0 + 1) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ StrictMono φ ∧ (∀ t, φ (t + 1) = φ t + 1) ∧
      ∀ j ≤ N, φ (u j) = v j := by
  have hN : 0 < N := Nat.pos_of_ne_zero fun h => by rw [h] at hu1; linarith
  have hum : ∀ i j, i ≤ j → j ≤ N → u i ≤ u j := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j _ ih => exact (ih (by omega)).trans (hu j (by omega)).le
  let s : ℕ → ℝ := fun k => (v (k + 1) - v k) / (u (k + 1) - u k)
  let g : ℝ → ℝ := fun t => v 0 + ∑ k ∈ Finset.range N, s k * leftLength (u k) (u (k + 1)) t
  have hs : ∀ k < N, 0 < s k := fun k hk => div_pos (sub_pos.2 (hv k hk)) (sub_pos.2 (hu k hk))
  have hsum : ∀ m ≤ N, ∀ t, ∑ k ∈ Finset.range m, leftLength (u k) (u (k + 1)) t =
      leftLength (u 0) (u m) t := by
    intro m hm t
    induction m with
    | zero => simp [leftLength]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (by omega),
        leftLength_add (hum 0 m (by omega) (by omega)) (hu m (by omega)).le]
  have hgu : ∀ j ≤ N, g (u j) = v j := by
    intro j hj
    have key : ∀ k ∈ Finset.range N, s k * leftLength (u k) (u (k + 1)) (u j) =
        if k < j then v (k + 1) - v k else 0 := by
      intro k hk
      rw [Finset.mem_range] at hk
      split_ifs with hkj
      · have h1 : leftLength (u k) (u (k + 1)) (u j) = u (k + 1) - u k := by
          have := hum (k + 1) j hkj hj
          rw [leftLength, min_eq_right (by linarith), max_eq_right (sub_nonneg.2 (hu k hk).le)]
        rw [h1, div_mul_cancel₀ _ (sub_pos.2 (hu k hk)).ne']
      · have := hum j k (by omega) (by omega)
        rw [leftLength, min_eq_left (by linarith [hu k hk]), max_eq_left (by linarith), mul_zero]
    have hfil : (Finset.range N).filter (fun k => k < j) = Finset.range j := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    show v 0 + _ = v j
    rw [Finset.sum_congr rfl key, ← Finset.sum_filter, hfil, Finset.sum_range_sub v j]
    ring
  obtain ⟨r, hr, hrs⟩ : ∃ r > 0, ∀ k < N, r ≤ s k := by
    obtain ⟨k, hk, hmin⟩ := (Finset.range N).exists_min_image s ⟨0, Finset.mem_range.2 hN⟩
    exact ⟨s k, hs k (Finset.mem_range.1 hk), fun j hj => hmin j (Finset.mem_range.2 hj)⟩
  have hgmono : StrictMonoOn g (Icc (u 0) (u 0 + 1)) := by
    intro x hx y hy hxy
    have h : ∑ k ∈ Finset.range N, (s k - r) * leftLength (u k) (u (k + 1)) x ≤
        ∑ k ∈ Finset.range N, (s k - r) * leftLength (u k) (u (k + 1)) y :=
      Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
        (monotone_leftLength _ _ hxy.le) (sub_nonneg.2 (hrs k (Finset.mem_range.1 hk)))
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum N le_rfl, hu1,
      leftLength_of_mem hx, leftLength_of_mem hy] at h
    show v 0 + _ < v 0 + _
    nlinarith
  have hgc : Continuous g := by
    simp only [g, leftLength]
    fun_prop
  let ψ : AddCircle (1 : ℝ) → ℝ := AddCircle.liftIco 1 (u 0) fun t => g t - t
  have hψ : Continuous ψ := by
    refine AddCircle.liftIco_continuous ?_ (hgc.sub continuous_id).continuousOn
    rw [hgu 0 (Nat.zero_le _), ← hu1, hgu N le_rfl, hv1, hu1]
    ring
  let φ : ℝ → ℝ := fun t => t + ψ t
  have hper : ∀ t, φ (t + 1) = φ t + 1 := fun t => by
    simp only [φ, AddCircle.coe_add_period]; ring
  have hint : ∀ (t : ℝ) (k : ℤ), φ (t + k) = φ t + k := by
    intro t k
    induction k with
    | zero => simp
    | succ i ih => rw [Int.cast_add, Int.cast_one, ← add_assoc, hper, ih, add_assoc]
    | pred i ih =>
      have h := hper (t + ((-i - 1 : ℤ) : ℝ))
      have he : t + ((-i - 1 : ℤ) : ℝ) + 1 = t + ((-i : ℤ) : ℝ) := by push_cast; ring
      rw [he, ih] at h
      push_cast at h ⊢
      linarith
  have hφg : ∀ t ∈ Icc (u 0) (u 0 + 1), φ t = g t := by
    intro t ht
    rcases ht.2.lt_or_eq with h | h
    · simp only [φ, ψ, AddCircle.liftIco_coe_apply ⟨ht.1, h⟩]; ring
    · have h0 : φ (u 0) = g (u 0) := by
        simp only [φ, ψ, AddCircle.liftIco_coe_apply
          (⟨le_rfl, by linarith⟩ : u 0 ∈ Ico (u 0) (u 0 + 1))]
        ring
      rw [h, hper, h0, hgu 0 (Nat.zero_le _), ← hu1, hgu N le_rfl, hv1]
  refine ⟨φ, continuous_id.add (hψ.comp (AddCircle.continuous_mk' _)), ?_, hper, fun j hj => ?_⟩
  · intro x y hxy
    let i : ℤ := ⌊x - u 0⌋
    let j : ℤ := ⌊y - u 0⌋
    have hxi : x - i ∈ Ico (u 0) (u 0 + 1) := by
      constructor <;> linarith [Int.floor_le (x - u 0), Int.lt_floor_add_one (x - u 0)]
    have hyj : y - j ∈ Ico (u 0) (u 0 + 1) := by
      constructor <;> linarith [Int.floor_le (y - u 0), Int.lt_floor_add_one (y - u 0)]
    have hx : φ x = g (x - i) + i := by
      rw [← hφg _ (Ico_subset_Icc_self hxi), ← hint]; simp
    have hy : φ y = g (y - j) + j := by
      rw [← hφg _ (Ico_subset_Icc_self hyj), ← hint]; simp
    have hij : i ≤ j := Int.floor_mono (by linarith)
    rw [hx, hy]
    rcases hij.lt_or_eq with h | h
    · have h1 := hgmono (Ico_subset_Icc_self hxi) ⟨by linarith, le_rfl⟩ hxi.2
      have h2 := hgmono.monotoneOn ⟨le_rfl, by linarith⟩ (Ico_subset_Icc_self hyj) hyj.1
      rw [hgu 0 (Nat.zero_le _)] at h2
      rw [← hu1, hgu N le_rfl, hv1] at h1
      have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith
    · rw [← h] at hyj ⊢
      have := hgmono (Ico_subset_Icc_self hxi) (Ico_subset_Icc_self hyj) (by linarith)
      linarith
  · rw [hφg _ ⟨hum 0 j (Nat.zero_le _) hj, hu1 ▸ hum j N hj le_rfl⟩, hgu j hj]

variable {D : Type*} [TopologicalSpace D] [CompactSpace D] [T2Space D]

/-- Twisting by a degree one map, cut off by `μ`. -/
theorem exists_twist {φ : ℝ → ℝ} (hφ : Continuous φ) (hmono : StrictMono φ)
    (hper : ∀ t, φ (t + 1) = φ t + 1) {μ : D → ℝ} (hμ : Continuous μ)
    (hμI : ∀ x, μ x ∈ Icc (0 : ℝ) 1) :
    ∃ h : AddCircle (1 : ℝ) × D ≃ₜ AddCircle (1 : ℝ) × D,
      (∀ θ x, μ x = 0 → h (θ, x) = (θ, x)) ∧
      ∀ (t : ℝ) x, μ x = 1 → h ((t : AddCircle (1 : ℝ)), x) = ((φ t : AddCircle (1 : ℝ)), x) := by
  have hperiodic : Function.Periodic (fun t => φ t - t) (1 : ℝ) := fun t => by
    simp only [hper]; ring
  let ψ : AddCircle (1 : ℝ) → ℝ := hperiodic.lift
  have hψc : Continuous ψ :=
    QuotientAddGroup.isQuotientMap_mk _ |>.continuous_iff.2 (hφ.sub continuous_id)
  have hψ : ∀ t : ℝ, ψ t = φ t - t := hperiodic.lift_coe
  let f : ℝ → ℝ → ℝ := fun s t => t + s * (φ t - t)
  have hfm : ∀ s ∈ Icc (0 : ℝ) 1, StrictMono (f s) := by
    intro s hs x y hxy
    show x + s * (φ x - x) < y + s * (φ y - y)
    rcases hs.1.eq_or_lt with h | h
    · subst h; linarith
    · nlinarith [hmono hxy, hs.2, sub_pos.2 hxy, mul_pos h (sub_pos.2 (hmono hxy))]
  have hfint : ∀ (s t : ℝ) (k : ℤ), f s (t + k) = f s t + k := by
    intro s t k
    have := hperiodic.int_mul k t
    simp only [mul_one] at this
    simp only [f, this]
    ring
  let H : AddCircle (1 : ℝ) × D → AddCircle (1 : ℝ) × D :=
    fun p => (p.1 + ((μ p.2 * ψ p.1 : ℝ) : AddCircle (1 : ℝ)), p.2)
  have hH : ∀ (t : ℝ) x, H ((t : AddCircle (1 : ℝ)), x) =
      ((f (μ x) t : AddCircle (1 : ℝ)), x) := by
    intro t x
    simp [H, f, hψ]
  have hinj : Function.Injective H := by
    rintro ⟨θ, x⟩ ⟨η, y⟩ h
    induction θ using QuotientAddGroup.induction_on with | H s => ?_
    induction η using QuotientAddGroup.induction_on with | H t => ?_
    rw [hH, hH, Prod.mk.injEq] at h
    obtain ⟨h, rfl⟩ := h
    obtain ⟨k, hk⟩ := (QuotientAddGroup.eq_iff_sub_mem.1 h)
    simp only [zsmul_one] at hk
    have : f (μ x) s = f (μ x) (t + k) := by rw [hfint, hk]; ring
    rw [(hfm _ (hμI x)).injective this]
    simp
  have hsurj : Function.Surjective H := by
    rintro ⟨θ, x⟩
    induction θ using QuotientAddGroup.induction_on with | H z => ?_
    have hc : Continuous (f (μ x)) := by simp only [f]; fun_prop
    let k : ℤ := ⌊z - f (μ x) 0⌋
    have hz : z - k ∈ Icc (f (μ x) 0) (f (μ x) 1) := by
      have := hfint (μ x) 0 1
      simp only [Int.cast_one, zero_add] at this
      rw [this]
      constructor <;>
        linarith [Int.floor_le (z - f (μ x) 0), Int.lt_floor_add_one (z - f (μ x) 0)]
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one hc.continuousOn hz
    refine ⟨((t : AddCircle (1 : ℝ)), x), ?_⟩
    rw [hH, ht]
    simp
  have hHc : Continuous H :=
    (continuous_fst.add ((AddCircle.continuous_mk' 1).comp
      ((hμ.comp continuous_snd).mul (hψc.comp continuous_fst)))).prodMk continuous_snd
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective H ⟨hinj, hsurj⟩) hHc,
    fun θ x hx => ?_, fun t x hx => ?_⟩
  · show H (θ, x) = (θ, x)
    simp [H, hx]
  · show H _ = _
    rw [hH]
    simp [f, hx]

end TopologicalFour.Skyscraper

end
