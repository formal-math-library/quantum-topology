/-
Interior bounds of the covariant derivatives.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.MaximumPoint

/-!
# Interior bounds

For an interior system with an invariant pairing and `Φ = O(1/y)` every iterated covariant
derivative `D^k Φ` is `O(y^(-k-1))`.  The bound of the order `m + 1` follows from those of lower
order at a maximum of `ζ² u_{m+1} + N u_m` on the balls of radius `r` at `z₀`; for `m = 0` the
maximum is either small or large, large is impossible at `r = 0`, and so, by connectedness, at
every `r` up to a multiple of the height of `z₀`.

## Main results

* `KapustinWitten.StatementNotions.IsInteriorSystem.exists_hasJetBound`: the bounds.
* `KapustinWitten.StatementNotions.IsInteriorSystem.exists_covIter_bound`: as powers of `y`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KapustinWitten.StatementNotions

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {Ω : Set Coord}
  {E₀ : Coord → Matrix (Fin 4) (Fin 4) ℝ} {A Φ : Coord → Fin 4 → 𝔸} {B : 𝔸 →L[ℝ] 𝔸 →L[ℝ] ℝ}

/-- The closed Euclidean unit ball of the coordinate space. -/
def unitBall : Set Coord :=
  {s | ∑ μ, s μ ^ 2 ≤ 1}

theorem abs_le_one_of_mem_unitBall {s : Coord} (hs : s ∈ unitBall) (μ : Fin 4) : |s μ| ≤ 1 :=
  (sq_le_one_iff_abs_le_one (s μ)).1
    ((Finset.single_le_sum (fun ν _ => sq_nonneg (s ν)) (Finset.mem_univ μ)).trans hs)

theorem isCompact_unitBall : IsCompact unitBall :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const)
    ((Metric.isBounded_closedBall (x := (0 : Coord)) (r := 1)).subset fun s hs => by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      exact fun μ => (Real.norm_eq_abs _).trans_le (abs_le_one_of_mem_unitBall hs μ))

theorem cutoff_add_smul (z₀ s : Coord) {r : ℝ} (hr : r ≠ 0) :
    cutoff z₀ r (z₀ + r • s) = r * (1 - ∑ μ, s μ ^ 2) := by
  simp only [cutoff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, mul_pow,
    ← Finset.mul_sum]
  field_simp

theorem contDiffOn_jetSq (hs : IsInteriorSystem Ω E₀ A Φ) (hB : IsInvariantPairing Ω A B) (k : ℕ) :
    ContDiffOn ℝ ∞ (jetSq E₀ A Φ k) (Ω ∩ upperPart) := by
  rw [show jetSq E₀ A Φ k = fun w => ∑ p, B (jetComp E₀ A Φ k p w) (jetComp E₀ A Φ k p w) from
    funext fun w => Finset.sum_congr rfl fun p _ => (hB.self _).symm]
  exact ContDiffOn.sum fun p _ =>
    ((B.contDiff.comp_contDiffOn (hs.contDiffOn_jetComp k p)).clm_apply
      (hs.contDiffOn_jetComp k p))

/-- A function on `[0, R] × K` that at each height is everywhere low or somewhere high, and is low
at height zero, is low at height `R`. -/
theorem forall_le_of_dichotomy {X : Type*} [TopologicalSpace X] [T2Space X] {K : Set X} {R : ℝ}
    (hR : 0 ≤ R) (hK : IsCompact K) (hK0 : K.Nonempty) {f : ℝ × X → ℝ}
    (hf : ContinuousOn f (Icc 0 R ×ˢ K)) {low high : ℝ} (hlh : low < high)
    (hd : ∀ r ∈ Icc 0 R, (∀ s ∈ K, f (r, s) ≤ low) ∨ ∃ s ∈ K, high ≤ f (r, s))
    (h0 : ∀ s ∈ K, f (0, s) ≤ low) : ∀ s ∈ K, f (R, s) ≤ low := by
  by_contra hbad
  obtain hbad' | ⟨s₂, hs₂, hbad'⟩ := hd R (right_mem_Icc.2 hR)
  · exact hbad hbad'
  obtain ⟨s₀, hs₀⟩ := hK0
  set S := ⋂ s ∈ K, Icc 0 R ∩ (fun r => f (r, s)) ⁻¹' Iic low
  set T := Prod.fst '' ((Icc 0 R ×ˢ K) ∩ f ⁻¹' Ici high)
  have hS : IsClosed S := isClosed_biInter fun s hs =>
    (hf.comp (f := fun r => (r, s)) (by fun_prop) fun r hr => ⟨hr, hs⟩
      ).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hT : IsClosed T :=
    (((isCompact_Icc.prod hK).of_isClosed_subset
      (hf.preimage_isClosed_of_isClosed (isClosed_Icc.prod hK.isClosed)
        isClosed_Ici) inter_subset_left).image continuous_fst).isClosed
  have hcover : Icc 0 R ⊆ S ∪ T := fun r hr => by
    rcases hd r hr with h | ⟨s, hs, h⟩
    · exact Or.inl (mem_iInter₂.2 fun s hs => ⟨hr, h s hs⟩)
    · exact Or.inr ⟨(r, s), ⟨⟨hr, hs⟩, h⟩, rfl⟩
  obtain ⟨r, -, hrS, ⟨p, ⟨⟨-, hp⟩, hpT⟩, rfl⟩⟩ :=
    isPreconnected_closed_iff.1 isPreconnected_Icc S T hS hT hcover
      ⟨0, left_mem_Icc.2 hR, mem_iInter₂.2 fun s hs => ⟨left_mem_Icc.2 hR, h0 s hs⟩⟩
      ⟨R, right_mem_Icc.2 hR, (R, s₂), ⟨⟨right_mem_Icc.2 hR, hs₂⟩, hbad'⟩, rfl⟩
  exact absurd (((mem_iInter₂.1 hrS p.2 hp).2 : f (p.1, p.2) ≤ low).trans_lt hlh) (not_lt.2 hpT)

/-- The induction step. -/
theorem IsInteriorSystem.exists_hasJetBound_succ (hs : IsInteriorSystem Ω E₀ A Φ)
    (hB : IsInvariantPairing Ω A B) (m : ℕ)
    (ih : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ M, ∀ z ∈ K ∩ upperPart, ∀ j ≤ m, HasJetBound E₀ A Φ j M z)
    {K : Set Coord} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ M, ∀ z ∈ K ∩ upperPart, ∀ j ≤ m + 1, HasJetBound E₀ A Φ j M z := by
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open hs.isOpen hKΩ
  set K' := Metric.cthickening δ K with hK'
  have hK'c : IsCompact K' := hK.cthickening
  obtain ⟨Y, hY⟩ := hK.exists_bound_of_continuousOn (f := fun z : Coord => z 3)
    (continuous_apply 3).continuousOn
  obtain ⟨M, hM⟩ := ih K' hK'c hδΩ
  obtain ⟨M₀, hM₀⟩ := ih K hK hKΩ
  obtain ⟨C, hC, hmaxb⟩ := hs.exists_maximum_bound hB hK'c hδΩ hM δ
  set θ : ℝ := min (1 / 4) (δ / (|Y| + 1)) with hθ
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  set n : ℝ := (Fintype.card ((Fin m → Fin 4) × Fin 4) : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set P : ℝ := (2 ^ (m + 1)) ^ 2 with hP
  have hP0 : 0 < P := by positivity
  set N : ℝ := 1 + 8 * C ^ 2 + 16 * C ^ 2 * P * (6 * C ^ 2 + n * M ^ 2) with hN
  have hN1 : 1 ≤ N := by
    have : 0 ≤ 8 * C ^ 2 + 16 * C ^ 2 * P * (6 * C ^ 2 + n * M ^ 2) := by positivity
    linarith
  have hNC : 8 * C ^ 2 ≤ N := by
    have : 0 ≤ 16 * C ^ 2 * P * (6 * C ^ 2 + n * M ^ 2) := by positivity
    linarith
  set low : ℝ := P * (6 * C ^ 2 + N * (n * M ^ 2)) with hlow
  set high : ℝ := N ^ 2 / (16 * C ^ 2) with hhigh
  have hC0 : 0 < C ^ 2 := by nlinarith
  have hlh : low < high := by
    rw [hhigh, lt_div_iff₀ (by positivity), hlow]
    have h1 : P * (6 * C ^ 2 + N * (n * M ^ 2)) ≤ N * (P * (6 * C ^ 2 + n * M ^ 2)) := by
      linarith [mul_le_mul_of_nonneg_left hN1 (by positivity : 0 ≤ P * (6 * C ^ 2))]
    have h2 : 16 * C ^ 2 * (P * (6 * C ^ 2 + n * M ^ 2)) < N := by linarith
    linarith [mul_lt_mul_of_pos_left h2 (lt_of_lt_of_le one_pos hN1),
      mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 16 * C ^ 2)]
  refine ⟨max M₀ (√low / θ), fun z₀ hz₀ j hj => ?_⟩
  rcases Nat.lt_or_ge j (m + 1) with hj' | hj'
  · exact fun l hl b => (hM₀ z₀ hz₀ j (by omega) l hl b).trans (le_max_left _ _)
  obtain rfl : j = m + 1 := by omega
  have hy₀ : 0 < z₀ 3 := hz₀.2
  set r₀ := θ * z₀ 3 with hr₀
  have hr₀0 : 0 < r₀ := mul_pos hθ0 hy₀
  have hr₀δ : r₀ ≤ δ := by
    calc r₀ ≤ δ / (|Y| + 1) * (|Y| + 1) :=
          mul_le_mul (min_le_right _ _) (((le_abs_self _).trans (hY z₀ hz₀.1)).trans
            ((le_abs_self Y).trans (by linarith))) hy₀.le (by positivity)
      _ = δ := div_mul_cancel₀ _ (by positivity)
  have hr₀y : r₀ ≤ z₀ 3 / 4 :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hy₀.le).trans_eq (by ring)
  have hmem : ∀ r ∈ Icc 0 r₀, ∀ s ∈ unitBall, z₀ + r • s ∈ K' ∩ upperPart ∧
      z₀ 3 / 2 ≤ (z₀ + r • s) 3 ∧ (z₀ + r • s) 3 ≤ 2 * z₀ 3 ∧ r ≤ (z₀ + r • s) 3 := by
    intro r hr s hs
    have hle : ∀ μ, |r * s μ| ≤ r := fun μ => by
      rw [abs_mul, abs_of_nonneg hr.1]
      exact mul_le_of_le_one_right hr.1 (abs_le_one_of_mem_unitBall hs μ)
    have h3 := abs_le.1 (hle 3)
    have hr3 := hr.2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨⟨Metric.mem_cthickening_of_dist_le _ z₀ δ K hz₀.1 ?_, ?_⟩, by linarith, by linarith,
      by linarith⟩
    · rw [dist_eq_norm, add_sub_cancel_left, pi_norm_le_iff_of_nonneg hδ.le]
      exact fun μ => (Real.norm_eq_abs _).trans_le ((hle μ).trans (hr.2.trans hr₀δ))
    · show 0 < (z₀ + r • s) 3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
  set f : ℝ × Coord → ℝ := fun p => (z₀ 3 ^ (m + 1)) ^ 2 *
    ((p.1 * (1 - ∑ μ, p.2 μ ^ 2)) ^ 2 * jetSq E₀ A Φ (m + 1) (z₀ + p.1 • p.2) +
      N * jetSq E₀ A Φ m (z₀ + p.1 • p.2)) with hf
  have hfc : ContinuousOn f (Icc 0 r₀ ×ˢ unitBall) := by
    have hg : ∀ k, ContinuousOn (fun p : ℝ × Coord => jetSq E₀ A Φ k (z₀ + p.1 • p.2))
        (Icc 0 r₀ ×ˢ unitBall) := fun k =>
      (contDiffOn_jetSq hs hB k).continuousOn.comp (by fun_prop)
        fun p hp => ⟨hδΩ (hmem p.1 hp.1 p.2 hp.2).1.1, (hmem p.1 hp.1 p.2 hp.2).1.2⟩
    exact continuousOn_const.mul
      (((by fun_prop : Continuous fun p : ℝ × Coord =>
        (p.1 * (1 - ∑ μ, p.2 μ ^ 2)) ^ 2).continuousOn.mul (hg (m + 1))).add
        (continuousOn_const.mul (hg m)))
  have hu0 : ∀ r ∈ Icc 0 r₀, ∀ s ∈ unitBall,
      (z₀ 3 ^ (m + 1)) ^ 2 * jetSq E₀ A Φ m (z₀ + r • s) ≤ P * (n * M ^ 2) := by
    intro r hr s hs
    obtain ⟨hK₁, h1, h2, -⟩ := hmem r hr s hs
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_left₀ hy₀.le (by linarith : z₀ 3 ≤ 2 * (z₀ + r • s) 3) (m + 1)) 2)
      (jetSq_nonneg _ _)).trans ?_
    rw [mul_pow, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (jetSq_le_of_hasJetBound (le_of_lt hK₁.2) (hM _ hK₁ m le_rfl)) hP0.le
  have hdich : ∀ r ∈ Icc 0 r₀,
      (∀ s ∈ unitBall, f (r, s) ≤ low) ∨ ∃ s ∈ unitBall, high ≤ f (r, s) := by
    intro r hr
    obtain ⟨s₁, hs₁, hs₁max⟩ := isCompact_unitBall.exists_isMaxOn
      ⟨0, by simp [unitBall]⟩ (hfc.comp (f := fun s => (r, s)) (by fun_prop)
        fun s hs => ⟨hr, hs⟩)
    have hall : f (r, s₁) ≤ low → ∀ s ∈ unitBall, f (r, s) ≤ low := fun h s hs =>
      le_trans (hs₁max hs) h
    have hbase : (r * (1 - ∑ μ, s₁ μ ^ 2)) ^ 2 = 0 → f (r, s₁) ≤ low := fun h => by
      simp only [hf, h, zero_mul, zero_add]
      have := mul_le_mul_of_nonneg_left (hu0 r hr s₁ hs₁) (zero_le_one.trans hN1)
      have : 0 ≤ P * (6 * C ^ 2) := by positivity
      linarith
    rcases hr.1.lt_or_eq with hr0 | hr0
    swap
    · exact Or.inl (hall (hbase (by simp [← hr0])))
    have hs₁' : ∑ μ, s₁ μ ^ 2 ≤ 1 := hs₁
    rcases hs₁'.lt_or_eq with hlt | hlt
    swap
    · exact Or.inl (hall (hbase (by simp [hlt])))
    obtain ⟨hzK, hz1, hz2, hzr⟩ := hmem r hr s₁ hs₁
    set z := z₀ + r • s₁ with hzdef
    have hζ : cutoff z₀ r z = r * (1 - ∑ μ, s₁ μ ^ 2) := cutoff_add_smul z₀ s₁ hr0.ne'
    have hsnn : 0 ≤ ∑ μ, s₁ μ ^ 2 := Finset.sum_nonneg fun μ _ => sq_nonneg _
    have hloc : IsLocalMax
        (fun w => cutoff z₀ r w ^ 2 * jetSq E₀ A Φ (m + 1) w + N * jetSq E₀ A Φ m w) z := by
      have hev : ∀ᶠ w in 𝓝 z, r⁻¹ • (w - z₀) ∈ unitBall := by
        have h : Continuous fun w : Coord => ∑ μ, (r⁻¹ • (w - z₀)) μ ^ 2 := by fun_prop
        refine ((h.tendsto z).eventually_lt_const (u := (1 : ℝ)) ?_).mono fun w hw => hw.le
        rw [show r⁻¹ • (z - z₀) = s₁ by
          rw [hzdef, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]]
        exact hlt
      refine hev.mono fun w hw => ?_
      have h1 := hs₁max hw
      have hw' : z₀ + r • r⁻¹ • (w - z₀) = w := by
        rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul, add_sub_cancel]
      simp only [Function.comp, hf, hw', mem_ofPred_eq] at h1
      rw [← cutoff_add_smul z₀ _ hr0.ne', ← cutoff_add_smul z₀ _ hr0.ne', hw', ← hzdef] at h1
      exact le_of_mul_le_mul_left h1 (by positivity)
    have hd : ∀ μ, |z μ - z₀ μ| ≤ r := fun μ => by
      simp only [hzdef, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
      rw [abs_mul, abs_of_pos hr0]
      exact mul_le_of_le_one_right hr0.le (abs_le_one_of_mem_unitBall hs₁ μ)
    have hζ0 : 0 ≤ cutoff z₀ r z := hζ ▸ mul_nonneg hr0.le (sub_nonneg.2 hs₁')
    have hζr : cutoff z₀ r z ≤ r := hζ ▸ mul_le_of_le_one_right hr0.le (by linarith)
    have hy : 0 < z 3 := hzK.2
    have hfz : f (r, s₁) = (z₀ 3 ^ (m + 1)) ^ 2 * (cutoff z₀ r z ^ 2 * jetSq E₀ A Φ (m + 1) z) +
        N * ((z₀ 3 ^ (m + 1)) ^ 2 * jetSq E₀ A Φ m z) := by
      rw [hζ]; simp only [hf, ← hzdef]; ring
    rcases hmaxb N hNC z₀ r z hr0 (hr.2.trans hr₀δ) hzK hd hzr hζ0 hζr hloc with h | ⟨hm, h⟩
    · refine Or.inl (hall ?_)
      have h1 : cutoff z₀ r z ^ 2 ≤ z 3 ^ 2 :=
        pow_le_pow_left₀ hζ0 (hζr.trans hzr) 2
      have h2 : (z₀ 3 ^ (m + 1)) ^ 2 ≤ P * (z 3 ^ (m + 1)) ^ 2 := by
        rw [hP, ← mul_pow, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hy₀.le (by linarith) _) 2
      have h3 := mul_le_mul h2 (mul_le_mul_of_nonneg_right h1 (jetSq_nonneg (m + 1) z))
        (mul_nonneg (sq_nonneg _) (jetSq_nonneg (E₀ := E₀) (A := A) (Φ := Φ) (m + 1) z))
        (by positivity)
      have h4 : P * (z 3 ^ (m + 1)) ^ 2 * (z 3 ^ 2 * jetSq E₀ A Φ (m + 1) z) =
          P * ((z 3 ^ (m + 2)) ^ 2 * jetSq E₀ A Φ (m + 1) z) := by ring
      rw [h4] at h3
      rw [hfz, hlow]
      linarith [mul_le_mul_of_nonneg_left h hP0.le,
        mul_le_mul_of_nonneg_left (hu0 r hr s₁ hs₁) (zero_le_one.trans hN1)]
    · refine Or.inr ⟨s₁, hs₁, ?_⟩
      subst hm
      rw [hhigh, div_le_iff₀ (by positivity), hfz]
      have h2 : (z 3 ^ (0 + 1)) ^ 2 ≤ 4 * (z₀ 3 ^ (0 + 1)) ^ 2 := by
        simp only [zero_add, pow_one]; nlinarith
      have h5 := mul_le_mul_of_nonneg_left h2
        (mul_nonneg (sq_nonneg (cutoff z₀ r z)) (jetSq_nonneg (E₀ := E₀) (A := A) (Φ := Φ) 1 z))
      have h6 : 0 ≤ N * ((z₀ 3 ^ (0 + 1)) ^ 2 * jetSq E₀ A Φ 0 z) * (16 * C ^ 2) := by
        have := jetSq_nonneg (E₀ := E₀) (A := A) (Φ := Φ) 0 z
        have := zero_le_one.trans hN1
        positivity
      simp only [zero_add, pow_one] at h h5 h6 ⊢
      linarith [mul_le_mul_of_nonneg_left h5 hC0.le]
  have hgood : ∀ s ∈ unitBall, f (r₀, s) ≤ low :=
    forall_le_of_dichotomy hr₀0.le isCompact_unitBall ⟨0, by simp [unitBall]⟩ hfc hlh hdich
      fun s hs => by
        simp only [hf, zero_mul, zero_pow two_ne_zero, zero_add]
        have := mul_le_mul_of_nonneg_left (hu0 0 (left_mem_Icc.2 hr₀0.le) s hs)
          (zero_le_one.trans hN1)
        have : 0 ≤ P * (6 * C ^ 2) := by positivity
        linarith
  have h0 := hgood 0 (by simp [unitBall])
  have hzero : 0 ≤ N * ((z₀ 3 ^ (m + 1)) ^ 2 * jetSq E₀ A Φ m z₀) := by
    have := jetSq_nonneg (E₀ := E₀) (A := A) (Φ := Φ) m z₀
    have := zero_le_one.trans hN1
    positivity
  have hkey : (θ * (z₀ 3 ^ (m + 1 + 1) * √(jetSq E₀ A Φ (m + 1) z₀))) ^ 2 ≤ low := by
    refine le_trans ?_ h0
    simp only [hf, hr₀, mul_pow, Real.sq_sqrt (jetSq_nonneg _ _), Pi.zero_apply, smul_zero,
      add_zero, Finset.sum_const_zero, sub_zero, zero_pow two_ne_zero, mul_one, one_pow]
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, pow_succ (z₀ 3) (m + 1)]
    linarith
  intro l hl b
  refine (hasJetBound_sqrt_jetSq (m + 1) hy₀.le l hl b).trans (le_trans ?_ (le_max_right _ _))
  rw [le_div_iff₀ hθ0, mul_comm]
  exact (le_abs_self _).trans (Real.abs_le_sqrt hkey)

/-- **Interior bounds.**  The derivatives of every order have the bounds of the scaling on the
compact subsets of `Ω`. -/
theorem IsInteriorSystem.exists_hasJetBound (hs : IsInteriorSystem Ω E₀ A Φ)
    (hB : IsInvariantPairing Ω A B)
    (h₀ : ∀ K, IsCompact K → K ⊆ Ω → ∃ C, ∀ z ∈ K ∩ upperPart, ∀ b, z 3 * ‖Φ z b‖ ≤ C) :
    ∀ (m : ℕ) {K : Set Coord}, IsCompact K → K ⊆ Ω →
      ∃ M, ∀ z ∈ K ∩ upperPart, ∀ j ≤ m, HasJetBound E₀ A Φ j M z
  | 0, K, hK, hKΩ => by
    obtain ⟨C, hC⟩ := h₀ K hK hKΩ
    refine ⟨C, fun z hz j hj l hl b => ?_⟩
    obtain rfl : j = 0 := by omega
    obtain rfl : l = [] := List.length_eq_zero_iff.1 hl
    simpa [covIter] using hC z hz b
  | m + 1, _, hK, hKΩ => hs.exists_hasJetBound_succ hB m
      (fun _ hK' hKΩ' => exists_hasJetBound hs hB h₀ m hK' hKΩ') hK hKΩ

/-- The bounds as powers of `y`. -/
theorem IsInteriorSystem.exists_covIter_bound (hs : IsInteriorSystem Ω E₀ A Φ)
    (hB : IsInvariantPairing Ω A B)
    (h₀ : ∀ K, IsCompact K → K ⊆ Ω → ∃ C, ∀ z ∈ K ∩ upperPart, ∀ b, z 3 * ‖Φ z b‖ ≤ C)
    (l : List (Fin 4)) (b : Fin 4) {K : Set Coord} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, ∀ z ∈ K ∩ upperPart,
      ‖covIter E₀ A l (fun w => Φ w b) z‖ ≤ C * z 3 ^ (-(l.length : ℝ) - 1) := by
  obtain ⟨M, hM⟩ := hs.exists_hasJetBound hB h₀ l.length hK hKΩ
  refine ⟨M, fun z hz => ?_⟩
  have hy : 0 < z 3 := hz.2
  rw [show (-(l.length : ℝ) - 1) = -((l.length + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg hy.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀' (by positivity)]
  exact hM z hz l.length le_rfl l rfl b

end KapustinWitten.StatementNotions

end
