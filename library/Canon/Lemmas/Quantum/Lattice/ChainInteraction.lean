/-
Paths of interactions on the chain, grouped by the intervals that their terms span.
-/
import Canon.Lemmas.LatticeDynamics.StretchedExp
import Canon.Lemmas.LatticeDynamics.VolumeLimit
import Canon.Lemmas.Quantum.Lattice.PathTerms
import Canon.Lemmas.Quantum.Lattice.QuasiLocalNet
import Canon.Quantum.Lattice.SymmetricEquivalence
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Paths of interactions on the chain

The bound of a symmetric path of interactions holds for each value of the parameter on the sum of
the terms through two sites, so the terms with the same least and greatest site sum to one term of
that interval with a bound that does not depend on the parameter.  These interval terms form a
dominated path, and those of the intervals across the cut between `-1` and `0` are norm-summable.

* `Quantum.Lattice.spanInterval`: the interval spanned by a finite set.
* `Quantum.Lattice.intervalTerm`: the sum of the terms spanning an interval.
* `Quantum.Lattice.sum_intervalTerm`: on intervals they give the Hamiltonian of the path.
* `Quantum.Lattice.exists_isDominatedPath`: they form a dominated path, summable across the cut.
-/

open Set Finset LatticeDynamics
open scoped CStarAlgebra

namespace Quantum.Lattice

/-- The least interval containing a finite set of integers. -/
noncomputable def spanInterval (X : Finset ℤ) : Finset ℤ :=
  if h : X.Nonempty then Finset.Icc (X.min' h) (X.max' h) else ∅

/-- A set lies in the interval that it spans. -/
theorem subset_spanInterval (X : Finset ℤ) : X ⊆ spanInterval X := fun x hx => by
  have h : X.Nonempty := ⟨x, hx⟩
  rw [spanInterval, dif_pos h, Finset.mem_Icc]
  exact ⟨X.min'_le x hx, X.le_max' x hx⟩

/-- The spanned interval is inside every interval containing the set. -/
theorem spanInterval_subset_Icc {X : Finset ℤ} {a b : ℤ} (h : X ⊆ Finset.Icc a b) :
    spanInterval X ⊆ Finset.Icc a b := by
  unfold spanInterval
  split_ifs with hX
  · exact Finset.Icc_subset_Icc (Finset.mem_Icc.1 (h (X.min'_mem hX))).1
      (Finset.mem_Icc.1 (h (X.max'_mem hX))).2
  · exact Finset.empty_subset _

/-- A nonempty spanned interval determines its ends, which are in the set. -/
theorem spanInterval_eq_Icc {X : Finset ℤ} {a b : ℤ} (hab : a ≤ b)
    (h : spanInterval X = Finset.Icc a b) : a ∈ X ∧ b ∈ X := by
  by_cases hX : X.Nonempty
  · rw [spanInterval, dif_pos hX] at h
    have hle : X.min' hX ≤ X.max' hX := X.min'_le _ (X.max'_mem hX)
    have h1 := Finset.mem_Icc.1 (h ▸ Finset.left_mem_Icc.2 hab : a ∈ Finset.Icc _ _)
    have h2 := Finset.mem_Icc.1 (h ▸ Finset.right_mem_Icc.2 hab : b ∈ Finset.Icc _ _)
    have h3 := Finset.mem_Icc.1 (h ▸ Finset.left_mem_Icc.2 hle : X.min' hX ∈ Finset.Icc a b)
    have h4 := Finset.mem_Icc.1 (h ▸ Finset.right_mem_Icc.2 hle : X.max' hX ∈ Finset.Icc a b)
    exact ⟨le_antisymm h1.1 h3.1 ▸ X.min'_mem hX, le_antisymm h4.2 h2.2 ▸ X.max'_mem hX⟩
  · rw [spanInterval, dif_neg hX] at h
    exact absurd (h ▸ Finset.left_mem_Icc.2 hab) (Finset.notMem_empty a)

/-- A spanned interval spans itself. -/
theorem spanInterval_spanInterval (X : Finset ℤ) : spanInterval (spanInterval X) = spanInterval X := by
  refine (?_ : spanInterval (spanInterval X) ⊆ _).antisymm (subset_spanInterval _)
  by_cases hX : X.Nonempty
  · refine spanInterval_subset_Icc (a := X.min' hX) (b := X.max' hX) ?_ |>.trans ?_
    · rw [spanInterval, dif_pos hX]
    · rw [spanInterval, dif_pos hX]
  · have h1 : spanInterval X = ∅ := by rw [spanInterval, dif_neg hX]
    rw [h1]
    rw [spanInterval, dif_neg Finset.not_nonempty_empty]

/-- The weight `(1 + |x - y|)⁻⁶`. -/
noncomputable def chainWeight (x y : ℤ) : ℝ := ((1 + (x - y).natAbs : ℝ) ^ 6)⁻¹

/-- A finite sum of `(1 + k)⁻²` over natural numbers is at most `3`. -/
theorem sum_inv_one_add_sq_le (s : Finset ℕ) : ∑ k ∈ s, ((1 + k : ℝ) ^ 2)⁻¹ ≤ 3 := by
  obtain ⟨N, hN⟩ : ∃ N, s ⊆ Finset.range N := ⟨s.sup id + 1, fun k hk =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hN fun _ _ _ => by positivity).trans ?_
  suffices h : ∀ M : ℕ, ∑ k ∈ Finset.range (M + 1), ((1 + k : ℝ) ^ 2)⁻¹ ≤ 2 - 1 / (1 + (M : ℝ)) by
    rcases N with _ | N
    · simp
    · have : (0 : ℝ) ≤ 1 / (1 + (N : ℝ)) := by positivity
      linarith [h N]
  intro M
  induction M with
  | zero => norm_num
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have hM : (0 : ℝ) ≤ M := M.cast_nonneg
    have key : ((1 + ((M + 1 : ℕ) : ℝ)) ^ 2)⁻¹ ≤
        1 / (1 + (M : ℝ)) - 1 / (1 + ((M + 1 : ℕ) : ℝ)) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- Intervals around two sites, weighted by `(1 + length)⁻¹⁰`, sum to at most `9` times the
weight of the two sites. -/
theorem sum_interval_le {u v : ℤ} (huv : u ≤ v) (S : Finset (ℤ × ℤ))
    (hS : ∀ p ∈ S, p.1 ≤ u ∧ v ≤ p.2) :
    ∑ p ∈ S, ((1 + (p.2 - p.1).natAbs : ℝ) ^ 10)⁻¹ ≤ 9 * chainWeight u v := by
  have hle : ∀ p ∈ S, ((1 + (p.2 - p.1).natAbs : ℝ) ^ 10)⁻¹ ≤ chainWeight u v *
      (((1 + (u - p.1).toNat : ℝ) ^ 2)⁻¹ * ((1 + (p.2 - v).toNat : ℝ) ^ 2)⁻¹) := fun p hp => by
    obtain ⟨h1, h2⟩ := hS p hp
    rw [chainWeight, ← mul_inv, ← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    have e1 : ((u - v).natAbs : ℝ) ≤ (p.2 - p.1).natAbs := by exact_mod_cast (by omega)
    have e2 : ((u - p.1).toNat : ℝ) ≤ (p.2 - p.1).natAbs := by exact_mod_cast (by omega)
    have e3 : ((p.2 - v).toNat : ℝ) ≤ (p.2 - p.1).natAbs := by exact_mod_cast (by omega)
    calc (1 + (u - v).natAbs : ℝ) ^ 6 *
          ((1 + (u - p.1).toNat : ℝ) ^ 2 * (1 + (p.2 - v).toNat : ℝ) ^ 2)
        ≤ (1 + (p.2 - p.1).natAbs : ℝ) ^ 6 *
          ((1 + (p.2 - p.1).natAbs : ℝ) ^ 2 * (1 + (p.2 - p.1).natAbs : ℝ) ^ 2) := by gcongr
      _ = _ := by ring
  refine (sum_le_sum hle).trans ?_
  rw [← mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by rw [chainWeight]; positivity)
  set g : ℤ × ℤ → ℕ × ℕ := fun p => ((u - p.1).toNat, (p.2 - v).toNat)
  have hinj : Set.InjOn g S := fun p hp q hq h => by
    obtain ⟨h1, h2⟩ := hS p hp
    obtain ⟨h3, h4⟩ := hS q hq
    simp only [g, Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  rw [← Finset.sum_image (f := fun k : ℕ × ℕ => ((1 + k.1 : ℝ) ^ 2)⁻¹ * ((1 + k.2 : ℝ) ^ 2)⁻¹) hinj]
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (t := ((S.image g).image Prod.fst) ×ˢ ((S.image g).image Prod.snd)) (fun k hk => ?_)
    fun _ _ _ => by positivity).trans ?_
  · exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hk, Finset.mem_image_of_mem _ hk⟩
  · rw [Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum]
    refine (mul_le_mul (sum_inv_one_add_sq_le _) (sum_inv_one_add_sq_le _)
      (sum_nonneg fun _ _ => by positivity) (by norm_num)).trans (le_of_eq (by norm_num))

/-- The chain weight is summable and closed under convolution. -/
theorem isSummableWeight_chainWeight : IsSummableWeight chainWeight := by
  have hball : ∀ (x : ℤ) (n : ℕ) (s : Finset ℤ), (∀ z ∈ s, (x - z).natAbs ≤ n) →
      (s.card : ℝ) ≤ 2 * (1 + n : ℝ) ^ 1 := fun x n s hs => by
    have hsub : s ⊆ Finset.Icc (x - n) (x + n) := fun z hz => by
      have := hs z hz
      rw [Finset.mem_Icc]
      omega
    have := Finset.card_le_card hsub
    rw [Int.card_Icc] at this
    have h2 : s.card ≤ 2 * (1 + n) := by omega
    rw [pow_one]
    exact_mod_cast h2
  refine ⟨fun x y => by rw [chainWeight]; positivity, ?_, fun x => ?_⟩
  · obtain ⟨C, hC, h⟩ := exists_sum_weight_mul_weight_le (d := fun x y : ℤ => (x - y).natAbs)
      (K := 2) (ν := 1) (p := 6) (c := 0) zero_le_two hball (by norm_num) le_rfl
      (fun x y => by omega) (fun x y z => by omega)
    refine ⟨C, hC, fun x y W => ?_⟩
    simpa [chainWeight, one_div] using h x y W
  · obtain ⟨C, -, h⟩ := exists_sum_inv_one_add_pow_le (d := fun x y : ℤ => (x - y).natAbs)
      (K := 2) (ν := 1) (p := 6) zero_le_two hball (by norm_num)
    exact summable_of_sum_le (fun y => by rw [chainWeight]; positivity) fun s => h x s

/-- A stretched exponential is below every power. -/
theorem exists_exp_neg_rpow_le {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) :
    ∃ D, 0 < D ∧ ∀ k : ℕ, Real.exp (-(a * (k : ℝ) ^ θ)) ≤ D * ((1 + k : ℝ) ^ 10)⁻¹ := by
  obtain ⟨m, hm⟩ := exists_nat_ge (10 / θ)
  rw [div_le_iff₀ hθ] at hm
  refine ⟨2 ^ 10 * m.factorial / a ^ m + 1, by positivity, fun k => ?_⟩
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  rcases k.eq_zero_or_pos with rfl | hk
  · have h1 : Real.exp (-(a * ((0 : ℕ) : ℝ) ^ θ)) ≤ 1 := by
      refine Real.exp_le_one_iff.2 ?_
      have := mul_nonneg ha.le (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) 0) θ)
      linarith
    have h2 : (0 : ℝ) ≤ 2 ^ 10 * m.factorial / a ^ m := by positivity
    simpa using le_add_of_nonneg_of_le h2 h1
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hu := Real.pow_div_factorial_le_exp (a * (k : ℝ) ^ θ) (by positivity) m
  rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ θ) m, ← Real.rpow_mul (by positivity)] at hu
  have hp : (k : ℝ) ^ (10 : ℕ) ≤ (k : ℝ) ^ (θ * m) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hk1 (by push_cast; linarith)
  have h10 : (1 + k : ℝ) ^ 10 ≤ 2 ^ 10 * (k : ℝ) ^ 10 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  have h5 : (1 + k : ℝ) ^ 10 ≤ Real.exp (a * (k : ℝ) ^ θ) * (2 ^ 10 * m.factorial / a ^ m) := by
    refine h10.trans ((mul_le_mul_of_nonneg_left hp (by positivity)).trans ?_)
    rw [div_le_iff₀ (by positivity)] at hu
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 2 ^ 10)]
  nlinarith [Real.exp_pos (a * (k : ℝ) ^ θ)]

variable {n : ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset ℤ, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
  {Φ : ℝ → ∀ X : Finset ℤ, VolumeOp (fun _ => n) X}

/-- The sum of the terms that span the set `Y`, at the parameter clamped to `[0, 1]`. -/
noncomputable def intervalTerm (ι : ∀ X : Finset ℤ, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A)
    (Φ : ℝ → ∀ X : Finset ℤ, VolumeOp (fun _ => n) X) (Y : Finset ℤ) (t : ℝ) : A :=
  ∑ Z ∈ Y.powerset with spanInterval Z = Y, ι Z (Φ (clamp t) Z)

/-- The image of a volume Hamiltonian. -/
theorem map_volumeHamiltonian (hι : IsQuasiLocalAlgebra (fun _ => n) ι)
    (Ψ : ∀ X : Finset ℤ, VolumeOp (fun _ => n) X) (Λ : Finset ℤ) :
    ι Λ (volumeHamiltonian Ψ Λ) = ∑ X ∈ Λ.powerset, ι X (Ψ X) := by
  rw [volumeHamiltonian, map_sum, ← Finset.sum_coe_sort Λ.powerset fun X => ι X (Ψ X)]
  exact sum_congr rfl fun X _ => hι.apply_includeOp _ _

/-- **Inside an interval the interval terms give the Hamiltonian.** -/
theorem sum_intervalTerm (hι : IsQuasiLocalAlgebra (fun _ => n) ι) (a b : ℤ) (t : ℝ) :
    ∑ Y ∈ (Finset.Icc a b).powerset, intervalTerm ι Φ Y t =
      ι (Finset.Icc a b) (volumeHamiltonian (Φ (clamp t)) (Finset.Icc a b)) := by
  rw [map_volumeHamiltonian hι]
  refine Eq.trans (sum_congr rfl fun Y hY => sum_congr ?_ fun _ _ => rfl)
    (Finset.sum_fiberwise_of_maps_to (g := spanInterval) (t := (Finset.Icc a b).powerset)
      (fun Z hZ => Finset.mem_powerset.2 (spanInterval_subset_Icc (Finset.mem_powerset.1 hZ))) _)
  ext Z
  simp only [Finset.mem_filter, Finset.mem_powerset] at hY ⊢
  exact ⟨fun h => ⟨h.1.trans hY, h.2⟩, fun h => ⟨h.2 ▸ subset_spanInterval Z, h.2⟩⟩

/-- The decay bound of the interval terms of a chain path. -/
noncomputable def intervalBound (D B₀ : ℝ) (Y : Finset ℤ) : ℝ :=
  if h : Y.Nonempty then
    if spanInterval Y = Y then D * ((1 + (Y.max' h - Y.min' h).natAbs : ℝ) ^ 10)⁻¹ else 0
  else B₀

/-- The interval bounds of the sets around two sites are dominated by the chain weight. -/
theorem sum_intervalBound_le {D B₀ : ℝ} (hD : 0 ≤ D) {u v : ℤ} (huv : u ≤ v)
    (S : Finset (Finset ℤ)) (hS : ∀ Y ∈ S, ∃ x ∈ Y, x ≤ u) (hS' : ∀ Y ∈ S, ∃ y ∈ Y, v ≤ y) :
    ∑ Y ∈ S, intervalBound D B₀ Y ≤ D * (9 * chainWeight u v) := by
  classical
  set T := S.filter fun Y => spanInterval Y = Y
  set g : Finset ℤ → ℤ × ℤ := fun Y =>
    if h : Y.Nonempty then (Y.min' h, Y.max' h) else (0, 0)
  have hne : ∀ Y ∈ S, Y.Nonempty := fun Y hY => by
    obtain ⟨x, hx, -⟩ := hS Y hY
    exact ⟨x, hx⟩
  have hinj : Set.InjOn g T := fun Y hY Z hZ h => by
    obtain ⟨hY, hYs⟩ := Finset.mem_filter.1 hY
    obtain ⟨hZ, hZs⟩ := Finset.mem_filter.1 hZ
    simp only [g, dif_pos (hne Y hY), dif_pos (hne Z hZ), Prod.mk.injEq] at h
    rw [← hYs, ← hZs, spanInterval, spanInterval, dif_pos (hne Y hY), dif_pos (hne Z hZ), h.1, h.2]
  calc ∑ Y ∈ S, intervalBound D B₀ Y
      = ∑ Y ∈ T, D * ((1 + ((g Y).2 - (g Y).1).natAbs : ℝ) ^ 10)⁻¹ := by
        rw [Finset.sum_filter]
        refine sum_congr rfl fun Y hY => ?_
        simp only [intervalBound, g, dif_pos (hne Y hY)]
    _ = D * ∑ p ∈ T.image g, ((1 + (p.2 - p.1).natAbs : ℝ) ^ 10)⁻¹ := by
        rw [Finset.sum_image hinj, mul_sum]
    _ ≤ D * (9 * chainWeight u v) := by
        refine mul_le_mul_of_nonneg_left (sum_interval_le huv _ fun p hp => ?_) hD
        obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hp
        obtain ⟨hY, -⟩ := Finset.mem_filter.1 hY
        obtain ⟨x, hx, hxu⟩ := hS Y hY
        obtain ⟨y, hy, hvy⟩ := hS' Y hY
        simp only [g, dif_pos (hne Y hY)]
        exact ⟨(Y.min'_le x hx).trans hxu, hvy.trans (Y.le_max' y hy)⟩

variable {G : Type*} {β : G → A ≃⋆ₐ[ℂ] A}

/-- **The interval terms of a symmetric chain path form a dominated path**, those across the cut
between `-1` and `0` being norm-summable. -/
theorem exists_isDominatedPath (hι : IsQuasiLocalAlgebra (fun _ => n) ι)
    (hΦ : IsSymmetricChainPath hι β Φ) :
    ∃ b, IsDominatedPath (localRange ι) chainWeight b (intervalTerm ι Φ) ∧
      Summable fun Y : Finset ℤ =>
        if (∀ x ∈ Y, x < 0) ∨ (∀ x ∈ Y, 0 ≤ x) then 0 else b Y := by
  classical
  obtain ⟨a, ha, θ, hθ, C, hC⟩ := hΦ.decay
  obtain ⟨D, hD, hdecay⟩ := exists_exp_neg_rpow_le ha hθ.1
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hΦ.continuousOn ∅)
  set D' := max C 0 * D
  have hD' : 0 ≤ D' := mul_nonneg (le_max_right _ _) hD.le
  set b := intervalBound D' (max B₀ 0)
  have hb0 : ∀ Y, 0 ≤ b Y := fun Y => by
    simp only [b, intervalBound]
    split_ifs <;> positivity
  have hcont : ∀ Z, Continuous fun t => ι Z (Φ (clamp t) Z) := fun Z =>
    (map_continuous (ι Z)).comp
      ((hΦ.continuousOn Z).comp_continuous continuous_clamp clamp_mem)
  refine ⟨b, ⟨fun Y t => ?_, fun Y t => ?_, fun Y => ?_, fun Y t => ?_, ?_⟩, ?_⟩
  · exact sum_mem fun Z hZ => hι.monotone_localRange
      (Finset.mem_powerset.1 (Finset.mem_filter.1 hZ).1) (apply_mem_localRange Z _)
  · refine isSelfAdjoint_sum _ fun Z _ => ?_
    exact (hΦ.isSelfAdjoint _ (clamp_mem t) Z).map (ι Z)
  · exact continuous_finsetSum _ fun Z _ => hcont Z
  · simp only [b, intervalBound]
    split_ifs with hne hspan
    · set S := {Z ∈ Y.powerset | spanInterval Z = Y}
      have hY : Y = Finset.Icc (Y.min' hne) (Y.max' hne) := by
        have h' := hspan
        rw [spanInterval, dif_pos hne] at h'
        exact h'.symm
      have hends : ∀ Z ∈ S, Y.min' hne ∈ Z ∧ Y.max' hne ∈ Z := fun Z hZ =>
        spanInterval_eq_Icc (Y.min'_le _ (Y.max'_mem hne)) ((Finset.mem_filter.1 hZ).2.trans hY)
      have h := hC _ (clamp_mem t) _ _ S hends
      set k := (Y.max' hne - Y.min' hne).natAbs with hk
      have habs : |((Y.min' hne - Y.max' hne : ℤ) : ℝ)| = (k : ℝ) := by
        rw [hk, Nat.cast_natAbs, ← abs_neg, ← Int.cast_neg, neg_sub, Int.cast_abs]
      rw [habs] at h
      calc ‖intervalTerm ι Φ Y t‖ ≤ ∑ Z ∈ S, ‖Φ (clamp t) Z‖ :=
            norm_sum_le_of_le _ fun Z _ => (hι.norm_apply Z _).le
        _ ≤ C * Real.exp (-(a * (k : ℝ) ^ θ)) := by
            rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
            exact h
        _ ≤ max C 0 * (D * ((1 + k : ℝ) ^ 10)⁻¹) := mul_le_mul (le_max_left _ _) (hdecay k)
            (Real.exp_pos _).le (le_max_right _ _)
        _ = _ := (mul_assoc _ _ _).symm
    · have hS : ({Z ∈ Y.powerset | spanInterval Z = Y}) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun Z _ hZ => hspan (hZ ▸ spanInterval_spanInterval Z)
      rw [intervalTerm, hS, sum_empty, norm_zero]
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.1 hne
      refine le_trans (le_of_eq ?_) ((hB₀ _ (clamp_mem t)).trans (le_max_left _ _))
      rw [intervalTerm, Finset.powerset_empty, Finset.filter_singleton, if_pos (by
        rw [spanInterval, dif_neg Finset.not_nonempty_empty]), sum_singleton, hι.norm_apply]
  · refine ⟨D' * 9, by positivity, fun x y S hS => ?_⟩
    rcases le_total x y with hxy | hxy
    · rw [mul_assoc]
      exact sum_intervalBound_le hD' hxy S (fun Y hY => ⟨x, (hS Y hY).1, le_rfl⟩)
        fun Y hY => ⟨y, (hS Y hY).2, le_rfl⟩
    · have hsymm : chainWeight x y = chainWeight y x := by
        rw [chainWeight, chainWeight, show (x - y).natAbs = (y - x).natAbs by omega]
      rw [mul_assoc, hsymm]
      exact sum_intervalBound_le hD' hxy S (fun Y hY => ⟨y, (hS Y hY).2, le_rfl⟩)
        fun Y hY => ⟨x, (hS Y hY).1, le_rfl⟩
  · refine summable_of_sum_le (fun Y => by split_ifs <;> [exact le_rfl; exact hb0 Y])
      (c := D' * (9 * chainWeight (-1) 0)) fun S => ?_
    rw [Finset.sum_ite, sum_const_zero, zero_add]
    refine sum_intervalBound_le hD' (by norm_num) _ (fun Y hY => ?_) fun Y hY => ?_
    · obtain ⟨-, hY⟩ := Finset.mem_filter.1 hY
      push Not at hY
      obtain ⟨x, hx, hx0⟩ := hY.2
      exact ⟨x, hx, by omega⟩
    · obtain ⟨-, hY⟩ := Finset.mem_filter.1 hY
      push Not at hY
      exact hY.1

end Quantum.Lattice
