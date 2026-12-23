/-
Planes along a current with multiple cylinders and ends with many sheets.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.EndPlanes
import Canon.Lemmas.SeibergWitten.VortexEnd.NormalTube
import Canon.Lemmas.SeibergWitten.VortexEnd.StartCutoffs
import Canon.Lemmas.SeibergWitten.VortexSurface.LatePlanes

/-!
# Planes along a current

A current may have multiple cylinders (the cores) and ends with many sheets. The sections whose
zeros are the current near these have planes: the plane of the sheets at the ends, the plane of the
fibres of the tube at the cores, and planes that fit to the section where the current is simple.
They are near each other where two of these parts meet, and are glued.

## Main results

* `SeibergWitten.VortexEnd.exists_planes_of_hasEndPlanes`: the planes are glued. They are
  continuous, of length at most one, constant in time from `ρ ^ τ` on, and near those of each part.
* `SeibergWitten.VortexEnd.exists_startPlanes`: **planes along a current**.
-/

open Filter SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

/-- The end of the line where a time lies. -/
private theorem eq_of_sign_mul_pos {j j' : Fin 3} {t : ℝ} (h : 0 < ![0, -1, 1] j * t)
    (h' : 0 < ![0, -1, 1] j' * t) : j' = j := by
  fin_cases j <;> fin_cases j' <;> simp at h h' ⊢ <;> linarith

section Combination

variable {J : Type*} [Fintype J] {w : J → ℝ} {c : J → Fin 3 → ℝ} (hw : ∑ j, w j ^ 2 = 1)

include hw

/-- Convex combinations of vectors near a vector. -/
private theorem norm_sum_smul_sub_le {q : Fin 3 → ℝ} {X : ℝ} (h : ∀ j, w j ≠ 0 → ‖c j - q‖ ≤ X) :
    ‖∑ j, w j ^ 2 • c j - q‖ ≤ X := by
  have h1 : ∑ j, w j ^ 2 • c j - q = ∑ j, w j ^ 2 • (c j - q) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul]
  have h2 (j : J) : ‖w j ^ 2 • (c j - q)‖ ≤ w j ^ 2 * X := by
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hj : w j = 0
    · simp [hj]
    · exact mul_le_mul_of_nonneg_left (h j hj) (sq_nonneg _)
  rw [h1]
  refine (norm_sum_le_of_le _ fun j _ => h2 j).trans_eq ?_
  rw [← Finset.sum_mul, hw, one_mul]

/-- Convex combinations of vectors of length at most one. -/
private theorem dotProduct_sum_smul_le (h : ∀ j, c j ⬝ᵥ c j ≤ 1) :
    (∑ j, w j ^ 2 • c j) ⬝ᵥ (∑ j, w j ^ 2 • c j) ≤ 1 := by
  have h1 (x : Fin 3 → ℝ) : x ⬝ᵥ x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, dotProduct]
    simp [sq]
  have h2 (j : J) : ‖(WithLp.toLp 2 (w j ^ 2 • c j) : EuclideanSpace ℝ (Fin 3))‖ ≤ w j ^ 2 := by
    rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    have h3 := h j
    rw [h1] at h3
    exact mul_le_of_le_one_right (sq_nonneg _) ((sq_le_one_iff₀ (norm_nonneg _)).1 h3)
  rw [h1, WithLp.toLp_sum]
  refine pow_le_one₀ (norm_nonneg _) ((norm_sum_le_of_le _ fun j _ => h2 j).trans_eq hw)

end Combination

/-- An exponential is small. -/
private theorem eventually_exp_neg_rpow_le {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ) :
    ∀ᶠ ρ : ℝ in atTop, Real.exp (-(μ * ρ ^ τ)) ≤ ρ⁻¹ := by
  filter_upwards [(isLittleO_log_rpow_atTop hτ).bound hμ, eventually_gt_atTop 0] with ρ h hρ
  have h1 := (le_abs_self _).trans h
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hρ.le τ)] at h1
  exact (Real.exp_le_exp.2 (neg_le_neg h1)).trans_eq (by rw [Real.exp_neg, Real.exp_log hρ])

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {ι : Type*} {T : ι → LinearTube e} {k m m' : ι → ℕ}
  (hTd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))

include hTd in
/-- Points of a tube where the current is simple. -/
theorem mem_simpleRegion_of_norm_lt {i : ι} {s S r α : ℝ} {p : ℝ × ℂ} (hs : |s| ≤ S)
    (hr : ∀ i, r ≤ (T i).radius) (hp : 1 < k i → r ≤ ‖p.2‖) (hp' : ‖p.2‖ < (T i).radius) :
    (s, T i p) ∈ simpleRegion T k m m' S r α := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  refine fun i' => ⟨fun hi' ⟨p', hp1, h3⟩ => ?_, fun _ h => absurd h1 (not_le.2 h),
    fun _ h => absurd h2 (not_le.2 h)⟩
  obtain rfl : i' = i := by
    by_contra hne
    exact Set.disjoint_left.1 (hTd hne) ⟨p', lt_of_lt_of_le hp1 (hr i'), h3⟩ ⟨p, hp', rfl⟩
  exact not_lt.2 (hp hi') (((T i').apply_mem_image hp' (hr i')).1 ⟨p', hp1, h3⟩)

variable [IsManifold (𝓡 3) ∞ Y] [T2Space Y] (hk : ∀ i, 1 < k i → 1 < m i ∧ 1 < m' i)

section Glue

variable (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) [Fintype ι]
  {S r K ρ R : ℝ} {σ : ℝ → Y → ℍ[ℝ]} {m₁ : ℝ → Y → Fin 3 → ℝ}
  {N : ι → Fin 3 → ℝ → Y → Fin 3 → ℝ}

include he hTd hk

/-- Planes along the simple part (`m₁`), the left and right ends (`N i 1`, `N i 2`) and the cores
(`N i 0`) are glued. -/
private theorem exists_glued_planes (hS : 0 < S) (hr : 0 < r) (hrT : ∀ i, 4 * r < (T i).radius)
    (hK : 1 ≤ K) (hρ : 0 < ρ) (hR : S + 4 < R)
    (hm : Continuous fun p : ℝ × Y => m₁ p.1 p.2) (hm1 : ∀ t y, m₁ t y ⬝ᵥ m₁ t y ≤ 1)
    (hN0 : ∀ i t y, N i 0 t y = ![-1, 0, 0]) (hN1 : ∀ i j t y, N i j t y ⬝ᵥ N i j t y ≤ 1)
    (hN : ∀ i j, ![False, 1 < m i, 1 < m' i] j → ∀ s p, S < ![0, -1, 1] j * s →
      ‖p.2‖ < (T i).radius → ContinuousAt (fun q : ℝ × Y => N i j q.1 q.2) (s, T i p) ∧
        (R ≤ ![0, -1, 1] j * s → ‖N i j s (T i p) - ![-1, 0, 0]‖ ≤ K * ρ⁻¹) ∧
        (1 < k i → ‖N i j s (T i p) - ![-1, 0, 0]‖ ≤ K * (‖p.2‖ + ρ⁻¹)) ∧
        (S + 1 / 5 ≤ ![0, -1, 1] j * s → ![0, -1, 1] j * s ≤ S + 7 / 2 → (1 < k i → r ≤ ‖p.2‖) →
          4 * ‖p.2‖ ≤ 3 * (T i).radius →
            ‖N i j s (T i p) - m₁ s (T i p)‖ ≤ K * (‖σ s (T i p)‖ + ρ⁻¹)))
    (hσk : ∀ i, 1 < k i → ∀ s p, |s| ≤ S + 1 → r ≤ ‖p.2‖ → ‖p.2‖ ≤ 2 * r → 1 ≤ K * ‖σ s (T i p)‖)
    (hσm : ∀ i j, ![False, 1 < m i, 1 < m' i] j → ∀ s p, S < ![0, -1, 1] j * s →
      (T i).radius ≤ 2 * ‖p.2‖ → 4 * ‖p.2‖ ≤ 3 * (T i).radius → 1 ≤ K * ‖σ s (T i p)‖)
    (hl : ∀ s ∈ ({-1, 1} : Set ℝ), ∀ t y, R ≤ t →
      (s * R, y) ∈ simpleRegion T k m m' (S + 7 / 2) r (1 / 2) →
      (s * t, y) ∈ simpleRegion T k m m' (S + 7 / 2) r (1 / 2) →
        ‖m₁ (s * R) y - m₁ (s * t) y‖ ≤ K * (‖σ (s * t) y‖ + ρ⁻¹)) :
    ∃ n : ℝ → Y → Fin 3 → ℝ, Continuous (fun p : ℝ × Y => n p.1 p.2) ∧ (∀ t y, n t y ⬝ᵥ n t y ≤ 1) ∧
      (∀ s ∈ ({-1, 1} : Set ℝ), ∀ t, R ≤ t → ∀ y, n (s * t) y = n (s * R) y) ∧
      (∀ t y, (t, y) ∈ simpleRegion T k m m' (S + 7 / 2) r (1 / 2) →
        ‖n t y - m₁ t y‖ ≤ 2 * K * (‖σ t y‖ + ρ⁻¹)) ∧
      (∀ i, 1 < k i → ∀ s p, |s| < S + 2 → ‖p.2‖ < 9 / 5 * r →
        ‖n s (T i p) - ![-1, 0, 0]‖ ≤ K * (‖p.2‖ + ρ⁻¹)) ∧
      ∀ i j, ![False, 1 < m i, 1 < m' i] j → ∀ s p, S + 1 < ![0, -1, 1] j * s →
        ‖p.2‖ < 3 / 5 * (T i).radius → ‖n s (T i p) - N i j s (T i p)‖ ≤ 2 * K * ρ⁻¹ := by
  obtain ⟨χ, hχ, hχs, hχ0, hχi⟩ := exists_startCutoffs he (T := T) hk (a := S + 1 / 5)
    (b := S + 4 / 5) (c := S + 1) (r := 9 / 5 * r) (r' := 19 / 10 * r) (α := 3 / 5) (α' := 2 / 3)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num)
    (by norm_num) fun i => by linarith [hrT i]
  set M : Option (ι × Fin 3) → ℝ → Y → Fin 3 → ℝ := fun j => j.elim m₁ fun x => N x.1 x.2 with hM
  set c : ℝ → ℝ := fun t => max (-R) (min t R) with hc
  have hc1 {t : ℝ} (ht : |t| ≤ R) : c t = t := by
    obtain ⟨h1, h2⟩ := abs_le.1 ht
    simp only [c, min_eq_left h2, max_eq_right h1]
  have hc2 {s t : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ)) (ht : R ≤ t) : c (s * t) = s * R := by
    rcases hs with rfl | rfl
    · simp only [c, neg_one_mul, min_eq_left (by linarith : -t ≤ R), max_eq_left (neg_le_neg ht)]
    · simp only [c, one_mul, min_eq_right ht, max_eq_right (by linarith : -R ≤ R)]
  -- the supports of the functions
  have h1 {i : ι} {j : Fin 3} {t : ℝ} {y : Y}
      (h : (t, y) ∈ tsupport fun q : ℝ × Y => χ (some (i, j)) q.1 q.2) :
      (j = 0 ∧ 1 < k i ∧ |t| < S + 1 ∧ y ∈ (T i).image (19 / 10 * r)) ∨
        (![False, 1 < m i, 1 < m' i] j ∧ S + 1 / 5 < ![0, -1, 1] j * t ∧
          y ∈ (T i).image (2 / 3 * (T i).radius)) := by
    fin_cases j
    · exact .inl ⟨rfl, (hχi i).1 h⟩
    · obtain ⟨h2, h3, h4⟩ := (hχi i).2.1 h
      exact .inr ⟨h2, by simpa using lt_neg.1 h3, h4⟩
    · obtain ⟨h2, h3, h4⟩ := (hχi i).2.2 h
      exact .inr ⟨h2, by simpa using h3, h4⟩
  have hij {i i' : ι} {d d' : ℝ} {y : Y} (hd : d ≤ (T i).radius) (hd' : d' ≤ (T i').radius)
      (h : y ∈ (T i).image d) (h' : y ∈ (T i').image d') : i = i' := by
    by_contra hne
    obtain ⟨p, hp, rfl⟩ := h
    obtain ⟨p', hp', h'⟩ := h'
    exact Set.disjoint_left.1 (hTd hne) ⟨p, lt_of_lt_of_le hp hd, rfl⟩
      ⟨p', lt_of_lt_of_le hp' hd', h'⟩
  have hsgn {i : ι} {j : Fin 3} (h : ![False, 1 < m i, 1 < m' i] j) :
      (![0, -1, 1] j : ℝ) ∈ ({-1, 1} : Set ℝ) := by
    fin_cases j
    exacts [h.elim, .inl rfl, .inr rfl]
  have h2 : Continuous fun q : ℝ × Y => ∑ j, χ j q.1 q.2 ^ 2 • M j q.1 q.2 := by
    refine continuous_finsetSum _ fun j _ => continuous_iff_continuousAt.2 fun ⟨t, y⟩ => ?_
    by_cases h : (t, y) ∈ tsupport fun q : ℝ × Y => χ j q.1 q.2
    · refine ((hχs j).1.continuous.continuousAt.pow 2).smul ?_
      rcases j with _ | ⟨i, j⟩
      · exact hm.continuousAt
      rcases h1 h with ⟨rfl, -⟩ | ⟨h2, h3, p, hp, rfl⟩
      · simp only [hM, Option.elim, hN0]
        exact continuousAt_const
      · exact (hN i j h2 t p (by linarith) (by
          have := (T i).radius_pos
          have hp : ‖p.2‖ < 2 / 3 * (T i).radius := hp
          linarith)).1
    · refine (continuousAt_const (y := (0 : Fin 3 → ℝ))).congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h] with q hq
      simp [show χ j q.1 q.2 = 0 from hq]
  refine ⟨fun t y => ∑ j, χ j (c t) y ^ 2 • M j (c t) y, ?_, fun t y => ?_, fun s hs t ht y => ?_,
    fun t y h => ?_, fun i hi s p hs hp => ?_, fun i j hij' s p hs hp => ?_⟩
  · exact h2.comp (f := fun q : ℝ × Y => (c q.1, q.2)) (by fun_prop)
  · refine dotProduct_sum_smul_le (hχ _ _) fun j => ?_
    rcases j with _ | ⟨i, j⟩
    exacts [hm1 _ _, hN1 i j _ _]
  · simp only [hc2 hs ht, hc2 hs le_rfl]
  · refine norm_sum_smul_sub_le (hχ _ _) fun j hj => ?_
    have h3 {a b : Fin 3 → ℝ} (ha : a ⬝ᵥ a ≤ 1) (hb : b ⬝ᵥ b ≤ 1) (h : 1 ≤ K * ‖σ t y‖) :
        ‖a - b‖ ≤ 2 * K * (‖σ t y‖ + ρ⁻¹) := by
      refine (norm_sub_le_of_le (norm_le_one_of_dotProduct_self_le ha)
        (norm_le_one_of_dotProduct_self_le hb)).trans ?_
      have h4 : 0 ≤ K * ρ⁻¹ := by positivity
      linarith
    have h4 {i : ι} {j : Fin 3} (h1 : ![False, 1 < m i, 1 < m' i] j)
        (h2 : S + 7 / 2 < ![0, -1, 1] j * t) : y ∉ (T i).image (1 / 2 * (T i).radius) := by
      fin_cases j
      · exact h1.elim
      · exact (h i).2.1 h1 (lt_neg.1 (by simpa using h2))
      · exact (h i).2.2 h1 (by simpa using h2)
    have h5 : K * (‖σ t y‖ + ρ⁻¹) ≤ 2 * K * (‖σ t y‖ + ρ⁻¹) := by
      have h5 : 0 ≤ K * (‖σ t y‖ + ρ⁻¹) := by positivity
      linarith
    rcases le_total |t| R with ht | ht
    · rw [hc1 ht] at hj ⊢
      rcases j with _ | ⟨i, j⟩
      · simp only [hM, Option.elim, sub_self, norm_zero]
        positivity
      rcases h1 (subset_tsupport _ hj) with ⟨rfl, hi, ht', p, hp, rfl⟩ | ⟨hi, ht', p, hp, rfl⟩
      · have hp : ‖p.2‖ < 19 / 10 * r := hp
        exact h3 (hN1 i 0 _ _) (hm1 _ _) (hσk i hi t p ht'.le
          (not_lt.1 fun h6 => (h i).1 hi ⟨p, h6, rfl⟩) (by linarith))
      · have hp : ‖p.2‖ < 2 / 3 * (T i).radius := hp
        have hr0 := (T i).radius_pos
        rcases le_or_gt (![0, -1, 1] j * t) (S + 7 / 2) with h6 | h6
        · exact ((hN i j hi t p (by linarith) (by linarith)).2.2.2 ht'.le h6
            (fun hi' => not_lt.1 fun h7 => (h i).1 hi' ⟨p, h7, rfl⟩) (by linarith)).trans h5
        · have h7 : 1 / 2 * (T i).radius ≤ ‖p.2‖ := not_lt.1 fun h7 => h4 hi h6 ⟨p, h7, rfl⟩
          exact h3 (hN1 i j _ _) (hm1 _ _) (hσm i j hi t p (by linarith) (by linarith)
            (by linarith))
    · obtain ⟨s, hs, x, hx, rfl⟩ : ∃ s ∈ ({-1, 1} : Set ℝ), ∃ x, R ≤ x ∧ t = s * x := by
        rcases le_total 0 t with h6 | h6
        · exact ⟨1, by simp, t, by rwa [abs_of_nonneg h6] at ht, by simp⟩
        · exact ⟨-1, by simp, -t, by rwa [abs_of_nonpos h6] at ht, by simp⟩
      rw [hc2 hs hx] at hj ⊢
      have h6 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
      rcases j with _ | ⟨i, j⟩
      · refine (hl s hs x y hx (fun i => ⟨(h i).1, fun hi h7 => (h i).2.1 hi ?_,
          fun hi h7 => (h i).2.2 hi ?_⟩) h).trans h5 <;> rcases hs with rfl | rfl <;> linarith
      rcases h1 (subset_tsupport _ hj) with ⟨rfl, hi, ht', p, hp, rfl⟩ | ⟨hi, ht', p, hp, rfl⟩
      · rcases hs with rfl | rfl <;> linarith [(abs_lt.1 ht').1, (abs_lt.1 ht').2]
      · have hp : ‖p.2‖ < 2 / 3 * (T i).radius := hp
        have hr0 := (T i).radius_pos
        have h7 : ![0, -1, 1] j = s := by
          rcases hsgn hi with h7 | h7 <;> rcases hs with rfl | rfl <;> rw [h7] at ht' ⊢ <;> linarith
        have h8 : S + 7 / 2 < ![0, -1, 1] j * (s * x) := by
          rw [h7, ← mul_assoc, h6, one_mul]
          linarith
        have h9 : 1 / 2 * (T i).radius ≤ ‖p.2‖ := not_lt.1 fun h9 => h4 hi h8 ⟨p, h9, rfl⟩
        exact h3 (hN1 i j _ _) (hm1 _ _) (hσm i j hi _ p (by linarith) (by linarith) (by linarith))
  · refine norm_sum_smul_sub_le (hχ _ _) fun j hj => ?_
    rw [hc1 (by linarith : |s| ≤ R)] at hj ⊢
    rcases j with _ | ⟨i', j⟩
    · exact absurd ⟨p, hp, rfl⟩ ((@hχ0 (s, T i p) (subset_tsupport _ hj) i).1 hi)
    rcases h1 (subset_tsupport _ hj) with ⟨rfl, -⟩ | ⟨hi', hs', hp'⟩
    · simp only [hM, Option.elim, hN0, sub_self, norm_zero]
      positivity
    · obtain rfl : i' = i := hij (by linarith [(T i').radius_pos]) (by linarith [hrT i]) hp'
        ⟨p, hp, rfl⟩
      exact (hN i' j hi' s p (by linarith) (by linarith [hrT i'])).2.2.1 hi
  · have hr0 := (T i).radius_pos
    have h3 : c s = s ∨ R ≤ ![0, -1, 1] j * s ∧ R ≤ ![0, -1, 1] j * c s := by
      refine (le_total |s| R).imp hc1 fun h3 => ?_
      have h4 : (![0, -1, 1] j : ℝ) * ![0, -1, 1] j = 1 := by
        rcases hsgn hij' with h4 | h4 <;> rw [h4] <;> norm_num
      have h5 : |s| = ![0, -1, 1] j * s := by
        rw [← abs_of_pos (by linarith : 0 < ![0, -1, 1] j * s), abs_mul]
        rcases hsgn hij' with h5 | h5 <;> rw [h5] <;> simp
      rw [h5] at h3
      have h6 := hc2 (hsgn hij') h3
      rw [← mul_assoc, h4, one_mul] at h6
      exact ⟨h3, by rw [h6, ← mul_assoc, h4, one_mul]⟩
    have h4 : S + 1 < ![0, -1, 1] j * c s := by
      rcases h3 with h3 | h3
      · rwa [h3]
      · linarith
    refine norm_sum_smul_sub_le (hχ _ _) fun j' hj => ?_
    rcases j' with _ | ⟨i', j'⟩
    · have h5 := @hχ0 (c s, T i p) (subset_tsupport _ hj) i
      fin_cases j
      · exact hij'.elim
      · exact absurd ⟨p, hp, rfl⟩ (h5.2.1 hij' (lt_neg.1 (by
          simp at h4
          linarith)))
      · exact absurd ⟨p, hp, rfl⟩ (h5.2.2 hij' (by
          simp at h4
          linarith))
    rcases h1 (subset_tsupport _ hj) with ⟨rfl, hi', hs', -⟩ | ⟨hi', hs', hp'⟩
    · rcases hsgn hij' with h5 | h5 <;> rw [h5] at h4 <;>
        linarith [(abs_lt.1 hs').1, (abs_lt.1 hs').2]
    obtain rfl : i' = i := hij (by linarith [(T i').radius_pos]) (by linarith) hp' ⟨p, hp, rfl⟩
    obtain rfl : j' = j := eq_of_sign_mul_pos (t := c s) (by linarith) (by linarith)
    simp only [hM, Option.elim]
    rcases h3 with h3 | ⟨h3, h5⟩
    · rw [h3, sub_self, norm_zero]
      positivity
    · have h6 := (hN i' j' hi' s p (by linarith) (by linarith)).2.1 h3
      have h7 := (hN i' j' hi' (c s) p (by linarith) (by linarith)).2.1 h5
      rw [← sub_sub_sub_cancel_right _ _ ![-1, 0, 0]]
      exact (norm_sub_le_of_le h7 h6).trans_eq (by ring)

end Glue

section Ends

variable [Finite ι] {ν : ι → ℝ} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
  {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {S r c K : ℝ} {σ : ℝ → Y → ℍ[ℝ]} {m₁ : ℝ → Y → Fin 3 → ℝ}

include hTd hk

/-- **Planes along a current**, from those at its ends. The section `σ` is large where these meet
the planes `m₁`, and `m₁` comes to rest. -/
theorem exists_planes_of_hasEndPlanes
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) (hS : 0 < S) (hr : 0 < r)
    (hrT : ∀ i, 4 * r < (T i).radius) (hm : Continuous fun p : ℝ × Y => m₁ p.1 p.2)
    (hm1 : ∀ t y, m₁ t y ⬝ᵥ m₁ t y ≤ 1)
    (hL : ∀ i, 1 < m i → HasEndPlanes (T i) (a i) (ν i) (-1) S r (1 < k i) σ m₁)
    (hR : ∀ i, 1 < m' i → HasEndPlanes (T i) (a' i) (ν i) 1 S r (1 < k i) σ m₁) (hc : 0 < c)
    (hσ : ∀ i s p, (1 < k i ∧ |s| ≤ S + 1 ∧ r ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 2 * r) ∨
      ((1 < m i ∧ s ≤ -S ∨ 1 < m' i ∧ S ≤ s) ∧ (T i).radius ≤ 2 * ‖p.2‖ ∧
        4 * ‖p.2‖ ≤ 3 * (T i).radius) → c ≤ ‖σ s (T i p)‖)
    (hl : ∀ τ : ℝ, 0 < τ → ∀ᶠ ρ : ℝ in atTop, ∀ s ∈ ({-1, 1} : Set ℝ), ∀ t y, ρ ^ τ ≤ t →
      (s * ρ ^ τ, y) ∈ simpleRegion T k m m' (S + 7 / 2) r (1 / 2) →
      (s * t, y) ∈ simpleRegion T k m m' (S + 7 / 2) r (1 / 2) →
        ‖m₁ (s * ρ ^ τ) y - m₁ (s * t) y‖ ≤ K * (‖σ (s * t) y‖ + ρ⁻¹)) :
    ∃ K : ℝ, ∀ τ : ℝ, 0 < τ → ∃ ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∃ n : ℝ → Y → Fin 3 → ℝ,
      Continuous (fun p : ℝ × Y => n p.1 p.2) ∧ (∀ t y, n t y ⬝ᵥ n t y ≤ 1) ∧
      (∀ s ∈ ({-1, 1} : Set ℝ), ∀ t, ρ ^ τ ≤ t → ∀ y, n (s * t) y = n (s * ρ ^ τ) y) ∧
      (∀ t y, (t, y) ∈ simpleRegion T k m m' (S + 7 / 2) r (1 / 2) →
        ‖n t y - m₁ t y‖ ≤ K * (‖σ t y‖ + ρ⁻¹)) ∧
      ∀ i s p, (1 < k i → |s| < S + 2 → ‖p.2‖ < 9 / 5 * r →
          ‖n s (T i p) - ![-1, 0, 0]‖ ≤ K * (‖p.2‖ + ρ⁻¹)) ∧
        (1 < m i → S + 1 < -s → ‖p.2‖ < 3 / 5 * (T i).radius →
          ‖n s (T i p) - tubePlane ρ (fun j b => a i j ((-1 : ℝ) * b)) (ν i) s p‖ ≤ K * ρ⁻¹) ∧
        (1 < m' i → S + 1 < s → ‖p.2‖ < 3 / 5 * (T i).radius →
          ‖n s (T i p) - tubePlane ρ (fun j b => a' i j ((1 : ℝ) * b)) (ν i) s p‖ ≤ K * ρ⁻¹) := by
  classical
  have := Fintype.ofFinite ι
  -- both ends
  have h1 (x : {x : ι × Fin 3 // ![False, 1 < m x.1, 1 < m' x.1] x.2}) : ∃ K μ : ℝ, 0 < μ ∧ ∀ ρ,
      1 ≤ ρ → ∃ N : ℝ → Y → Fin 3 → ℝ, (∀ t y, N t y ⬝ᵥ N t y ≤ 1) ∧
        ∀ s p, S < ![0, -1, 1] x.1.2 * s → ‖p.2‖ < (T x.1.1).radius →
          N s (T x.1.1 p) = (![0, tubePlane ρ (fun j b => a x.1.1 j ((-1 : ℝ) * b)) (ν x.1.1),
            tubePlane ρ (fun j b => a' x.1.1 j ((1 : ℝ) * b)) (ν x.1.1)] :
              Fin 3 → ℝ → ℝ × ℂ → Fin 3 → ℝ) x.1.2 s p ∧
          ContinuousAt (fun q : ℝ × Y => N q.1 q.2) (s, T x.1.1 p) ∧
          ‖N s (T x.1.1 p) - ![-1, 0, 0]‖ ≤ K * Real.exp (-(μ * (![0, -1, 1] x.1.2 * s))) ∧
          (1 < k x.1.1 → ‖N s (T x.1.1 p) - ![-1, 0, 0]‖ ≤ K * (‖p.2‖ + ρ⁻¹)) ∧
          (S + 1 / 5 ≤ ![0, -1, 1] x.1.2 * s → ![0, -1, 1] x.1.2 * s ≤ S + 7 / 2 →
            (1 < k x.1.1 → r ≤ ‖p.2‖) → 4 * ‖p.2‖ ≤ 3 * (T x.1.1).radius →
              ‖N s (T x.1.1 p) - m₁ s (T x.1.1 p)‖ ≤ K * (‖σ s (T x.1.1 p)‖ + ρ⁻¹)) := by
    obtain ⟨⟨i, j⟩, hij⟩ := x
    fin_cases j
    exacts [hij.elim, hL i hij, hR i hij]
  choose K₁ μ hμ h1 using h1
  obtain ⟨K₂, hK₂⟩ := Finite.exists_le K₁
  obtain ⟨K', hK'⟩ := Finset.exists_le ({1, c⁻¹, K₂, K} : Finset ℝ)
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hK'
  obtain ⟨hK0, hKc, hK2, hK⟩ := hK'
  have hcK {x : ℝ} (hx : c ≤ x) : 1 ≤ K' * x := by
    rw [← inv_mul_cancel₀ hc.ne']
    exact mul_le_mul hKc hx hc.le (zero_le_one.trans hK0)
  refine ⟨2 * K', fun τ hτ => eventually_atTop.1 ?_⟩
  filter_upwards [eventually_all.2 fun x => eventually_exp_neg_rpow_le (hμ x) hτ,
    (tendsto_rpow_atTop hτ).eventually_gt_atTop (S + 4), hl τ hτ, eventually_ge_atTop 1]
    with ρ h2 h3 h4 hρ1
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ1
  choose N hN1 hN using fun x => h1 x ρ hρ1
  set N' : ι → Fin 3 → ℝ → Y → Fin 3 → ℝ := fun i j =>
    if h : ![False, 1 < m i, 1 < m' i] j then N ⟨(i, j), h⟩ else fun _ _ => ![-1, 0, 0]
  have hN' {i : ι} {j : Fin 3} (h : ![False, 1 < m i, 1 < m' i] j) : N' i j = N ⟨(i, j), h⟩ :=
    dif_pos h
  refine (exists_glued_planes (N := N') (σ := σ) hTd hk he hS hr hrT hK0 hρ0 h3 hm hm1
    (fun i t y => by simp [N']) (fun i j t y => ?_) (fun i j hij s p hs hp => ?_)
    (fun i hi s p hs hp hp' => hcK (hσ i s p (.inl ⟨hi, hs, hp, hp'⟩)))
    (fun i j hij s p hs hp hp' => ?_) fun s hs t y ht hy hy' => (h4 s hs t y ht hy hy').trans
      (mul_le_mul_of_nonneg_right hK (by positivity))).imp fun n ⟨hn, hn1, hn2, hn3, hn4, hn5⟩ =>
        ⟨hn, hn1, hn2, hn3, fun i s p => ⟨fun hi hs hp => (hn4 i hi s p hs hp).trans
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)), fun hi hs hp => ?_,
            fun hi hs hp => ?_⟩⟩
  · by_cases h : ![False, 1 < m i, 1 < m' i] j
    · rw [hN' h]
      exact hN1 _ t y
    · simp [N', dif_neg h]
  · obtain ⟨-, g1, g2, g3, g4⟩ := hN ⟨(i, j), hij⟩ s p hs hp
    have g5 : K₁ ⟨(i, j), hij⟩ ≤ K' := (hK₂ _).trans hK2
    rw [hN' hij]
    refine ⟨g1, fun h => g2.trans (mul_le_mul g5 (le_trans ?_ (h2 ⟨(i, j), hij⟩))
      (Real.exp_pos _).le (zero_le_one.trans hK0)),
      fun h => (g3 h).trans (mul_le_mul_of_nonneg_right g5 (by positivity)),
      fun q1 q2 q3 q4 => (g4 q1 q2 q3 q4).trans (mul_le_mul_of_nonneg_right g5 (by positivity))⟩
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h (hμ _).le))
  · refine hcK (hσ i s p (.inr ⟨?_, hp, hp'⟩))
    fin_cases j
    · exact hij.elim
    · exact .inl ⟨hij, by linarith [show S < -1 * s from hs]⟩
    · exact .inr ⟨hij, by linarith [show S < 1 * s from hs]⟩
  · have h5 := hn5 i 1 hi s p (by simpa using hs) hp
    rwa [hN' (j := 1) hi, (hN ⟨(i, 1), hi⟩ s p (by simpa using by linarith)
      (by linarith [(T i).radius_pos])).1] at h5
  · have h5 := hn5 i 2 hi s p (by simpa using hs) hp
    rwa [hN' (j := 2) hi, (hN ⟨(i, 2), hi⟩ s p (by simpa using by linarith)
      (by linarith [(T i).radius_pos])).1] at h5

end Ends

variable [CompactSpace Y] [Finite ι]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {ν : ι → ℝ} {S₀ : ℝ}
  {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hT : ∀ i, (T i).IsAdapted he u v b₀)
  (hν : ∀ i, 1 < m i ∨ 1 < m' i → ∀ t, (T i).rotation t = ν i ∧ (T i).shear t = 0)
  (ha : ∀ i, 1 < m i → IsSheets (T i).period (-ν i * (T i).period) S₀ (a i))
  (ha' : ∀ i, 1 < m' i → IsSheets (T i).period (ν i * (T i).period) S₀ (a' i))

include hTd hk hu hu0 hv hv1 hT hν ha ha'

/-- **Planes along a current**: they are near the planes `m₁` where the zeros are simple, near the
plane of the fibres along the cores, and near the planes of the sheets at the ends. -/
theorem exists_startPlanes : ∃ S₁, ∀ {S l r d d' : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]}
    {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {x x' : Y → ℍ[ℝ]}
    {m₁ : ℝ → Y → Fin 3 → ℝ}, S₁ ≤ S → 2 ≤ l →
      IsNormalTube he u v T k m m' ν a a' S l r d σ P B foot R →
      HasEnd e x (fun s => σ (-s)) → HasEnd e x' σ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => m₁ p.1 p.2) →
      (∀ t y, m₁ t y ⬝ᵥ m₁ t y ≤ 1) → 0 < d' → (∃ C, ∀ t y,
        (t, y) ∈ simpleRegion T k m m' (S + 2 * l) r (1 / 2) → ‖σ t y‖ < d' → ∀ w : ℍ[ℝ],
          imQ (v y) * w = w * imQ (direction he u y) →
            ‖normalVector e σ t y w * imQ (m₁ t y) - imQ (v y) * normalVector e σ t y w‖ ≤
              C * ‖σ t y‖ * ‖w‖) →
      ∃ K : ℝ, ∀ τ : ℝ, 0 < τ → ∃ ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∃ n : ℝ → Y → Fin 3 → ℝ,
        Continuous (fun p : ℝ × Y => n p.1 p.2) ∧ (∀ t y, n t y ⬝ᵥ n t y ≤ 1) ∧
        (∀ s ∈ ({-1, 1} : Set ℝ), ∀ t, ρ ^ τ ≤ t → ∀ y, n (s * t) y = n (s * ρ ^ τ) y) ∧
        (∀ t y, (t, y) ∈ simpleRegion T k m m' (S + 7 / 2) r (1 / 2) →
          ‖n t y - m₁ t y‖ ≤ K * (‖σ t y‖ + ρ⁻¹)) ∧
        ∀ i s p, (1 < k i → |s| < S + 2 → ‖p.2‖ < 9 / 5 * r →
            ‖n s (T i p) - ![-1, 0, 0]‖ ≤ K * (‖p.2‖ + ρ⁻¹)) ∧
          (1 < m i → S + 1 < -s → ‖p.2‖ < 3 / 5 * (T i).radius →
            ‖n s (T i p) - tubePlane ρ (fun j b => a i j ((-1 : ℝ) * b)) (ν i) s p‖ ≤ K * ρ⁻¹) ∧
          (1 < m' i → S + 1 < s → ‖p.2‖ < 3 / 5 * (T i).radius →
            ‖n s (T i p) - tubePlane ρ (fun j b => a' i j ((1 : ℝ) * b)) (ν i) s p‖ ≤ K * ρ⁻¹) := by
  have hL (i : ι) (hi : 1 < m i) := IsSheets.exists_endPlane (ς := -1) (.inr rfl)
    (by simpa using ha i hi) hu hu0 hv hv1 (hT i) (hν i (.inl hi)) (1 < k i)
  have hR (i : ι) (hi : 1 < m' i) := IsSheets.exists_endPlane (ς := 1) (.inl rfl)
    (by simpa using ha' i hi) hu hu0 hv hv1 (hT i) (hν i (.inr hi)) (1 < k i)
  choose SL hSL hL using hL
  choose SR hSR hR using hR
  obtain ⟨A, hA⟩ := Finite.exists_le fun i : {i // 1 < m i} => SL i.1 i.2
  obtain ⟨A', hA'⟩ := Finite.exists_le fun i : {i // 1 < m' i} => SR i.1 i.2
  refine ⟨max 1 (max A A'), fun {S l r d d' σ P B foot R x x' m₁} hS hl hN hx hx' hm hm1 hd hm2 =>
    ?_⟩
  obtain ⟨hS1, hS2⟩ := max_le_iff.1 hS
  obtain ⟨hS2, hS3⟩ := max_le_iff.1 hS2
  obtain ⟨c, hc, hcσ⟩ := hN.exists_large
  have hrT := hN.lt_radius
  have hΩ {i : ι} {s : ℝ} {p : ℝ × ℂ} (hs : |s| < S + 4) (hp : 1 < k i → r < ‖p.2‖)
      (hp' : 2 * ‖p.2‖ < (T i).radius) : (s, T i p) ∈ simpleRegion T k m m' (S + 2 * l) r (1 / 2) :=
    mem_simpleRegion_of_norm_lt hTd (by linarith) (fun i => by linarith [hrT i, hN.pos])
      (fun h => (hp h).le) (by linarith [norm_nonneg p.2])
  have hσ0 {i : ι} {s : ℝ} {p : ℝ × ℂ} (hs : |s| < S + 4)
      (hs' : 1 < m i ∧ s ≤ -S ∨ 1 < m' i ∧ S ≤ s)
      (h : 1 < k i ∧ ‖p.2‖ = r ∨ (T i).radius ≤ 2 * ‖p.2‖ ∧ 4 * ‖p.2‖ ≤ 3 * (T i).radius) :
      σ s (T i p) ≠ 0 := fun h0 => by
    have h1 := hcσ i s p (h.imp (fun h => ⟨h.1, by linarith, h.2.ge, by linarith [hN.pos]⟩)
      fun h => ⟨hs', h⟩)
    rw [h0, norm_zero] at h1
    exact not_le.2 hc h1
  obtain ⟨K₃, δ₃, hδ₃, h3⟩ := hN.isNormalSection.exists_norm_plane_sub_le hu0 hv1 hm1 hd hm2
    (ς := -1) (.inr rfl) (x := x) (by simpa using hx)
  obtain ⟨K₄, δ₄, hδ₄, h4⟩ := hN.isNormalSection.exists_norm_plane_sub_le hu0 hv1 hm1 hd hm2
    (ς := 1) (.inl rfl) (x := x') (by simpa using hx')
  refine exists_planes_of_hasEndPlanes (K := max |K₃| |K₄|) hTd hk he (by linarith : 0 < S) hN.pos
    hrT hm.continuous hm1
    (fun i hi => hL i hi ((hA ⟨i, hi⟩).trans hS2) hN.isNormalSection hm hm1 hd hm2
      (fun h => (hN.exists_eq_zero i h).1)
      (fun s p hs hs' hp hp' => hΩ (abs_lt.2 ⟨by linarith, by linarith⟩) hp hp')
      (fun s p hs hp h => by simpa using hN.eq_zero_iff_left i s p hi (by linarith) hp h)
      fun s p hs hs' h => hσ0 (abs_lt.2 ⟨by linarith, by linarith⟩) (.inl ⟨hi, by linarith⟩) h)
    (fun i hi => hR i hi ((hA' ⟨i, hi⟩).trans hS3) hN.isNormalSection hm hm1 hd hm2
      (fun h => (hN.exists_eq_zero i h).2)
      (fun s p hs hs' hp hp' => hΩ (abs_lt.2 ⟨by linarith, by linarith⟩) hp hp')
      (fun s p hs hp h => by simpa using hN.eq_zero_iff_right i s p hi (by linarith) hp h)
      fun s p hs hs' h => hσ0 (abs_lt.2 ⟨by linarith, by linarith⟩) (.inr ⟨hi, by linarith⟩) h)
    hc (fun i s p h => hcσ i s p (h.imp_left fun h => ⟨h.1, by linarith, h.2.2⟩)) fun τ hτ => ?_
  filter_upwards [eventually_exp_neg_rpow_le hδ₃ hτ, eventually_exp_neg_rpow_le hδ₄ hτ,
    eventually_gt_atTop 0] with ρ h5 h6 hρ s hs t y ht hy hy'
  have hsub : simpleRegion T k m m' (S + 7 / 2) r (1 / 2) ⊆
      simpleRegion T k m m' (S + 2 * l) r (1 / 2) := fun q hq i =>
    ⟨(hq i).1, fun hi h => (hq i).2.1 hi (by linarith), fun hi h => (hq i).2.2 hi (by linarith)⟩
  have hρτ := Real.rpow_nonneg hρ.le τ
  rw [norm_sub_rev]
  rcases hs with rfl | rfl
  · exact (h3 _ t y hρτ ht (hsub hy) (hsub hy')).trans (mul_le_mul ((le_abs_self _).trans
      (le_max_left _ _)) (add_le_add le_rfl h5) (by positivity) (by positivity))
  · exact (h4 _ t y hρτ ht (hsub hy) (hsub hy')).trans (mul_le_mul ((le_abs_self _).trans
      (le_max_right _ _)) (add_le_add le_rfl h6) (by positivity) (by positivity))

end SeibergWitten.VortexEnd
