/-
Partitions of unity for holomorphic curves with cylindrical ends.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.SeibergWitten.VortexLine.TubePull
import Canon.Lemmas.SeibergWitten.VortexSurface.TransverseSection

/-!
# A partition of unity for a current

A current in the product of the line with a three-manifold is simple outside tubes about closed
orbits, in which several sheets come together. We cut the product into these parts.

## Main definition

* `SeibergWitten.VortexEnd.tubeParts`: the parts of a tube.

## Main results

* `SeibergWitten.VortexEnd.exists_tubeCutoff`: cut-off functions of a tube.
* `SeibergWitten.VortexEnd.exists_startPartition`: the partition of unity.
-/

open Filter Manifold SeibergWitten.VortexLine SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexEnd

/-- A function of the time that grows slowly from zero to one. -/
theorem exists_slowStep (S : ℝ) {l : ℝ} (hl : 4 ≤ l) : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧
    (∀ t, θ t ∈ Icc 0 1) ∧ (∀ t ≤ S + 1, θ t = 0) ∧ (∀ t, S + l - 1 ≤ t → θ t = 1) ∧
      ∀ t, |deriv θ t| ≤ 4 / l := by
  have hl2 : 0 < l - 2 := by linarith
  refine ⟨fun t => Real.smoothTransition ((t - S - 1) / (l - 2)),
    Real.smoothTransition.contDiff.comp (by fun_prop),
    fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun t ht => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hl2.le),
    fun t ht => Real.smoothTransition.one_of_one_le ((one_le_div hl2).2 (by linarith)),
    fun t => ?_⟩
  have h1 : HasDerivAt (fun t => Real.smoothTransition ((t - S - 1) / (l - 2)))
      (deriv Real.smoothTransition ((t - S - 1) / (l - 2)) * (1 / (l - 2))) t :=
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasDerivAt.comp t
      ((((hasDerivAt_id t).sub_const S).sub_const 1).div_const (l - 2))
  rw [h1.deriv, abs_mul, abs_of_nonneg Real.smoothTransition.monotone.deriv_nonneg,
    abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_right (Real.deriv_smoothTransition_le_two _)
    (by positivity)).trans ?_
  rw [mul_one_div, div_le_div_iff₀ hl2 (by linarith)]
  linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The parts of a tube where the sheets of a current come together: the end at negative times, the
core, and the end at positive times. -/
def tubeParts (T : LinearTube e) (S l r : ℝ) : Fin 3 → Set (ℝ × Y) :=
  ![{p | p.1 < -S ∧ p.2 ∈ T.image (2 / 3 * T.radius)}, {p | |p.1| < S + l ∧ p.2 ∈ T.image (2 * r)},
    {p | S < p.1 ∧ p.2 ∈ T.image (2 / 3 * T.radius)}]

/-- The parts of a tube grow with the length of the core. -/
theorem tubeParts_subset (T : LinearTube e) (S r : ℝ) {l l' : ℝ} (h : l ≤ l') (j : Fin 3) :
    tubeParts T S l r j ⊆ tubeParts T S l' r j := by
  fin_cases j
  · exact Subset.rfl
  · exact fun p hp => ⟨hp.1.trans_le (by linarith), hp.2⟩
  · exact Subset.rfl

/-- A current is simple in the outer parts of the tubes. -/
theorem mem_simpleRegion_of_tube {ι : Type*} {T : ι → LinearTube e} {k m m' : ι → ℕ}
    (hTd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    {S l r t : ℝ} (hrT : ∀ i, 4 * r < (T i).radius) {i : ι} {p : ℝ × ℂ}
    (h : (|t| ≤ S + l ∧ r ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 2 * r) ∨
      ((T i).radius ≤ 2 * ‖p.2‖ ∧ 4 * ‖p.2‖ ≤ 3 * (T i).radius)) :
    (t, T i p) ∈ simpleRegion T k m m' (S + l) r (1 / 2) := by
  have hR := (T i).radius_pos
  have h0 : ‖p.2‖ < (T i).radius := by
    rcases h with h | h <;> linarith [hrT i]
  have h1 (j : ι) (d : ℝ) (hd : d ≤ (T j).radius) (h' : i = j → d ≤ ‖p.2‖) :
      T i p ∉ (T j).image d := by
    rintro ⟨q, hq, hqp⟩
    have hq : ‖q.2‖ < d := hq
    rcases eq_or_ne i j with rfl | hij
    · rw [((T i).eq_iff q p (hq.trans_le hd) h0).1 hqp |>.1] at hq
      exact hq.not_ge (h' rfl)
    · exact disjoint_left.1 (hTd hij) ⟨p, h0, rfl⟩ ⟨q, hq.trans_le hd, hqp⟩
  have h2 (j : ι) := (T j).radius_pos
  have h3 (ht : S + l < |t|) : 1 / 2 * (T i).radius ≤ ‖p.2‖ := by
    rcases h with h | h <;> linarith
  refine fun j => ⟨fun _ => h1 j r (by linarith [hrT j, h2 j]) ?_, fun _ (ht : t < -(S + l)) =>
    h1 j _ (by linarith [h2 j]) ?_, fun _ (ht : S + l < t) => h1 j _ (by linarith [h2 j]) ?_⟩ <;>
    rintro rfl
  · rcases h with h | h <;> linarith [hrT i]
  · exact h3 ((lt_neg.1 ht).trans_le (neg_le_abs t))
  · exact h3 (ht.trans_le (le_abs_self t))

variable [IsManifold (𝓡 3) ∞ Y] (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he

/-- The part where a current is simple is closed. -/
theorem isClosed_simpleRegion {ι : Type*} {T : ι → LinearTube e} (k m m' : ι → ℕ) (S : ℝ)
    {r a : ℝ} (hr : ∀ i, r ≤ (T i).radius) (ha : a ≤ 1) :
    IsClosed (simpleRegion T k m m' S r a) := by
  have h1 (i : ι) {d : ℝ} (hd : d ≤ (T i).radius) : IsClosed {p : ℝ × Y | p.2 ∉ (T i).image d} :=
    ((T i).isOpen_image he hd).isClosed_compl.preimage continuous_snd
  have h2 (i : ι) := h1 i (mul_le_of_le_one_left (T i).radius_pos.le ha)
  simp only [simpleRegion, ofPred_forall, ofPred_and]
  exact isClosed_iInter fun i => (isClosed_iInter fun _ => h1 i (hr i)).inter
    ((isClosed_iInter fun _ => isClosed_imp (isOpen_lt continuous_fst continuous_const)
      (h2 i)).inter (isClosed_iInter fun _ =>
        isClosed_imp (isOpen_lt continuous_const continuous_fst) (h2 i)))

variable [T2Space Y] [CompactSpace Y]

/-- A function that is one near the inner part of a tube and zero near the outer part. -/
theorem exists_tubeCutoff (T : LinearTube e) {r r' : ℝ} (hr : r < r') (hr' : r' ≤ T.radius) :
    ∃ χ : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ y, χ y ∈ Icc 0 1) ∧
      (∀ p : ℝ × ℂ, ‖p.2‖ ≤ r → χ =ᶠ[𝓝 (T p)] fun _ => 1) ∧
      ∀ y ∉ T.image r', χ =ᶠ[𝓝 y] fun _ => 0 := by
  obtain ⟨χ, h0, h1, h2⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := (⊤ : ℕ∞))
    (T.isOpen_image he hr').isClosed_compl (T.isClosed_image_le (hr.trans_le hr'))
    (disjoint_left.2 fun y hy hy' => hy (image_mono (fun p hp => lt_of_le_of_lt hp hr) hy'))
  exact ⟨χ, χ.contMDiff, h2, fun p hp => h1.filter_mono (nhds_le_nhdsSet (mem_image_of_mem T hp)),
    fun y hy => h0.filter_mono (nhds_le_nhdsSet hy)⟩

/-- **A partition of unity** for a current: one function lives where the current is simple, and the
others in the parts of the tubes. In the time they change slowly. -/
theorem exists_startPartition {ι : Type*} [Fintype ι] {T : ι → LinearTube e} {k m m' : ι → ℕ}
    (hTd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hk : ∀ i, 1 < k i → 1 < m i ∧ 1 < m' i) {S l r : ℝ} (hS : 0 ≤ S) (hl : 4 ≤ l) (hr : 0 < r)
    (hrT : ∀ i, 4 * r < (T i).radius) : ∃ (τ : ι × Fin 3 → ℝ → ℝ) (χ : ι × Fin 3 → Y → ℝ),
      (∀ j, (ContDiff ℝ ∞ (τ j) ∧ HasCompactSupport (deriv (τ j))) ∧
        ∀ t, τ j t ∈ Icc 0 1 ∧ |deriv (τ j) t| ≤ 8 / l) ∧
      (∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (χ j) ∧ ∀ y, χ j y ∈ Icc 0 1) ∧
      (∀ t y, ∑ j, τ j t * χ j y ≤ 1) ∧
      (∀ p ∈ simpleRegion T k m m' S (2 * r) (2 / 3), ∑ j, τ j p.1 * χ j p.2 = 0) ∧
      (∀ p ∉ simpleRegion T k m m' (S + l - 1) r (1 / 2), ∑ j, τ j p.1 * χ j p.2 = 1) ∧
      (∀ j, 1 < ![m j.1, k j.1, m' j.1] j.2 ∨ χ j = 0) ∧
      (∀ j, tsupport (fun p : ℝ × Y => τ j p.1 * χ j p.2) ⊆ tubeParts (T j.1) S l r j.2) ∧
      ∀ j t y a, τ j t ≠ 0 → frameDeriv e a (χ j) y ≠ 0 → ∃ p, T j.1 p = y ∧
        ((1 < k j.1 ∧ |t| ≤ S + l ∧ r ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 2 * r) ∨
          ((1 < m j.1 ∧ t ≤ -S ∨ 1 < m' j.1 ∧ S ≤ t) ∧ (T j.1).radius ≤ 2 * ‖p.2‖ ∧
            4 * ‖p.2‖ ≤ 3 * (T j.1).radius)) := by
  classical
  obtain ⟨θ, hθ, h01, hθ0, hθ1, hθd⟩ := exists_slowStep S hl
  choose ψ hψ hψ01 hψ1 hψ0 using fun i => exists_tubeCutoff he (T i)
    (r := (T i).radius / 2) (r' := 2 / 3 * (T i).radius) (by linarith [(T i).radius_pos])
    (by linarith [(T i).radius_pos])
  choose ξ hx hx01 hx1 hx0 using fun i => exists_tubeCutoff he (T i)
    (r := r) (r' := 2 * r) (by linarith) (by linarith [hrT i])
  set τ : Fin 3 → ℝ → ℝ := ![fun t => θ (-t), fun t => 1 - θ t - θ (-t), θ]
  set χ : ι → Fin 3 → Y → ℝ := fun i => ![if 1 < m i then ψ i else 0, if 1 < k i then ξ i else 0,
    if 1 < m' i then ψ i else 0]
  have hθs (t : ℝ) (h : θ t ≠ 0) : S + 1 < t := not_le.1 fun h' => h (hθ0 t h')
  have hθθ (t : ℝ) : θ t = 0 ∨ θ (-t) = 0 := by
    by_contra! h
    linarith [hθs t h.1, hθs (-t) h.2]
  have hτ0 (j : Fin 3) (t : ℝ) : 0 ≤ τ j t := by
    fin_cases j
    · exact (h01 _).1
    · rcases hθθ t with h | h
      · show 0 ≤ 1 - θ t - θ (-t)
        linarith [(h01 (-t)).2]
      · show 0 ≤ 1 - θ t - θ (-t)
        linarith [(h01 t).2]
    · exact (h01 _).1
  have hχ01 (i : ι) (j : Fin 3) (y : Y) : χ i j y ∈ Icc 0 1 := by
    have h0 (p : Prop) [Decidable p] (f : Y → ℝ) (hf : f y ∈ Icc 0 1) :
        (if p then f else 0) y ∈ Icc (0 : ℝ) 1 := by
      split_ifs
      · exact hf
      · exact ⟨le_rfl, zero_le_one⟩
    fin_cases j
    · exact h0 _ _ (hψ01 i y)
    · exact h0 _ _ (hx01 i y)
    · exact h0 _ _ (hψ01 i y)
  have hτ1 (t : ℝ) : ∑ j, τ j t = 1 := by
    rw [Fin.sum_univ_three]
    show θ (-t) + (1 - θ t - θ (-t)) + θ t = 1
    ring
  -- the supports in the tubes
  have him (i : ι) {d d' : ℝ} (h : d ≤ d') : (T i).image d ⊆ (T i).image d' :=
    image_mono fun p (hp : ‖p.2‖ < d) => hp.trans_le h
  have hm (i : ι) (y : Y) (h : y ∉ (T i).image (T i).radius) (j : Fin 3) : χ i j y = 0 := by
    have h1 : ψ i y = 0 := (hψ0 i y fun h' => h (him i (by linarith [(T i).radius_pos])
      h')).self_of_nhds
    have h2 : ξ i y = 0 := (hx0 i y fun h' => h (him i (by linarith [hrT i]) h')).self_of_nhds
    have h0 (p : Prop) [Decidable p] (f : Y → ℝ) (hf : f y = 0) : (if p then f else 0) y = 0 := by
      split_ifs
      · exact hf
      · rfl
    fin_cases j
    · exact h0 _ _ h1
    · exact h0 _ _ h2
    · exact h0 _ _ h1
  have hsum (i : ι) (y : Y) (h : y ∈ (T i).image (T i).radius) (t : ℝ) :
      ∑ j : ι × Fin 3, τ j.2 t * χ j.1 j.2 y = ∑ j, τ j t * χ i j y :=
    (Fintype.sum_prod_type _).trans (Finset.sum_eq_single i (fun i' _ hi =>
      Finset.sum_eq_zero fun j _ => mul_eq_zero.2 (.inr (hm i' y (disjoint_right.1 (hTd hi) h) j)))
        fun h' => (h' (Finset.mem_univ i)).elim)
  refine ⟨fun j => τ j.2, fun j => χ j.1 j.2, fun ⟨_, j⟩ => ⟨?_, fun t => ⟨⟨hτ0 j t,
      (Finset.single_le_sum (f := fun j => τ j t) (fun j _ => hτ0 j t)
        (Finset.mem_univ j)).trans_eq (hτ1 t)⟩, ?_⟩⟩,
    fun ⟨i, j⟩ => ⟨?_, hχ01 i j⟩, fun t y => ?_, fun p hp => ?_, fun p hp => ?_, fun ⟨i, j⟩ => ?_,
    fun ⟨i, j⟩ => ?_, fun ⟨i, j⟩ t y a ht hy => ?_⟩
  · have h0 (j : Fin 3) (t : ℝ) (ht : t ∉ Icc (-(S + l)) (S + l)) : deriv (τ j) t = 0 := by
      have h1 : ∀ᶠ x in 𝓝 t, θ x = θ t ∧ θ (-x) = θ (-t) := by
        rcases lt_or_ge (S + l) t with h | h
        · filter_upwards [lt_mem_nhds h] with x hx
          simp only [hθ1 x (by linarith), hθ1 t (by linarith), hθ0 (-x) (by linarith),
            hθ0 (-t) (by linarith), and_self]
        · filter_upwards [gt_mem_nhds (not_le.1 fun h' => ht ⟨h', h⟩)] with x hx
          have h2 := not_le.1 fun h' => ht ⟨h', h⟩
          simp only [hθ0 x (by linarith), hθ0 t (by linarith), hθ1 (-x) (by linarith),
            hθ1 (-t) (by linarith), and_self]
      have h2 : τ j =ᶠ[𝓝 t] fun _ => τ j t := h1.mono fun x ⟨h2, h3⟩ => by
        fin_cases j <;> simp [τ, h2, h3]
      rw [h2.deriv_eq, deriv_const]
    refine ⟨?_, .intro isCompact_Icc (h0 j)⟩
    fin_cases j
    · exact hθ.comp contDiff_neg
    · exact (contDiff_const.sub hθ).sub (hθ.comp contDiff_neg)
    · exact hθ
  · have h1 := hθd t
    have h2 := hθd (-t)
    have h3 : (4 : ℝ) / l + 4 / l = 8 / l := by ring
    have h4 : (0 : ℝ) ≤ 4 / l := by positivity
    have h5 (t : ℝ) := hθ.differentiable (by simp) t
    fin_cases j
    · show |deriv (fun t => θ (-t)) t| ≤ _
      rw [deriv_comp_neg, abs_neg]
      linarith
    · show |deriv (fun t => 1 - θ t - θ (-t)) t| ≤ _
      have h6 : HasDerivAt (fun t => 1 - θ t - θ (-t)) (-deriv θ t - deriv θ (-t) * -1) t :=
        ((h5 t).hasDerivAt.const_sub 1).sub ((h5 (-t)).hasDerivAt.comp t (hasDerivAt_neg t))
      rw [h6.deriv]
      exact (abs_sub _ _).trans (by rw [abs_neg, mul_neg_one, abs_neg]; linarith)
    · show |deriv θ t| ≤ _
      linarith
  · have h0 (p : Prop) [Decidable p] (f : Y → ℝ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
        ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (if p then f else 0) := by
      split_ifs
      · exact hf
      · exact contMDiff_const
    fin_cases j
    · exact h0 _ _ (hψ i)
    · exact h0 _ _ (hx i)
    · exact h0 _ _ (hψ i)
  · by_cases h : ∃ i, y ∈ (T i).image (T i).radius
    · obtain ⟨i, hi⟩ := h
      rw [hsum i y hi, ← hτ1 t]
      exact Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hτ0 j t) (hχ01 i j y).2
    · refine (Finset.sum_eq_zero fun j _ => mul_eq_zero.2 (.inr ?_)).trans_le zero_le_one
      exact hm j.1 y (fun h' => h ⟨_, h'⟩) j.2
  · refine Finset.sum_eq_zero fun ⟨i, j⟩ _ => mul_eq_zero.2 ?_
    obtain ⟨h1, h2, h3⟩ := hp i
    have h0 (p : Prop) [Decidable p] (f : Y → ℝ) (y : Y) (hf : p → f y = 0) :
        (if p then f else 0) y = 0 := by
      split_ifs with h
      · exact hf h
      · rfl
    fin_cases j
    · refine or_iff_not_imp_left.2 fun ht => h0 _ _ _ fun hi => (hψ0 i _ (h2 hi ?_)).self_of_nhds
      linarith [hθs _ ht]
    · exact .inr (h0 _ _ _ fun hi => (hx0 i _ (h1 hi)).self_of_nhds)
    · refine or_iff_not_imp_left.2 fun ht => h0 _ _ _ fun hi => (hψ0 i _ (h3 hi ?_)).self_of_nhds
      linarith [hθs _ ht]
  · by_contra hne
    refine hp fun i => ⟨fun h1 h2 => hne ?_, fun h1 h2 h3 => hne ?_, fun h1 h2 h3 => hne ?_⟩
    · rw [hsum i _ (him i (by linarith [hrT i]) h2), ← hτ1 p.1]
      obtain ⟨q, hq, h3⟩ := h2
      have hq : ‖q.2‖ < r := hq
      have h4 := (hψ1 i q (by linarith [hrT i])).self_of_nhds
      have h5 := (hx1 i q hq.le).self_of_nhds
      rw [h3] at h4 h5
      refine Finset.sum_congr rfl fun j _ => ?_
      suffices h : χ i j p.2 = 1 by rw [h, mul_one]
      fin_cases j
      · show (if 1 < m i then ψ i else 0) p.2 = 1
        rw [if_pos (hk i h1).1, h4]
      · show (if 1 < k i then ξ i else 0) p.2 = 1
        rw [if_pos h1, h5]
      · show (if 1 < m' i then ψ i else 0) p.2 = 1
        rw [if_pos (hk i h1).2, h4]
    · rw [hsum i _ (him i (by linarith [(T i).radius_pos]) h3), Fin.sum_univ_three]
      obtain ⟨q, hq, h4⟩ := h3
      have hq : ‖q.2‖ < 1 / 2 * (T i).radius := hq
      have h5 := (hψ1 i q (by linarith)).self_of_nhds
      rw [h4] at h5
      show θ (-p.1) * (if 1 < m i then ψ i else 0) p.2 + (1 - θ p.1 - θ (-p.1)) * _ + θ p.1 * _ = 1
      rw [hθ1 (-p.1) (by linarith), hθ0 p.1 (by linarith), if_pos h1, h5]
      ring
    · rw [hsum i _ (him i (by linarith [(T i).radius_pos]) h3), Fin.sum_univ_three]
      obtain ⟨q, hq, h4⟩ := h3
      have hq : ‖q.2‖ < 1 / 2 * (T i).radius := hq
      have h5 := (hψ1 i q (by linarith)).self_of_nhds
      rw [h4] at h5
      show θ (-p.1) * _ + (1 - θ p.1 - θ (-p.1)) * _ + θ p.1 * (if 1 < m' i then ψ i else 0) p.2 = 1
      rw [hθ1 p.1 (by linarith), hθ0 (-p.1) (by linarith), if_pos h1, h5]
      ring
  · have h0 (p : Prop) [Decidable p] (f : Y → ℝ) : p ∨ (if p then f else 0) = 0 := by
      split_ifs with h
      · exact .inl h
      · exact .inr rfl
    fin_cases j
    · exact h0 _ _
    · exact h0 _ _
    · exact h0 _ _
  · have h1 : tsupport (fun p : ℝ × Y => τ j p.1 * χ i j p.2) ⊆
        {p | p.1 ∈ tsupport (τ j) ∧ p.2 ∈ tsupport (χ i j)} := fun p hp =>
      ⟨tsupport_comp_subset_preimage (τ j) continuous_fst (tsupport_mul_subset_left hp),
        tsupport_comp_subset_preimage (χ i j) continuous_snd (tsupport_mul_subset_right hp)⟩
    have h0 (p : Prop) [Decidable p] (f : Y → ℝ) (r : ℝ)
        (hf : ∀ y ∉ (T i).image r, f =ᶠ[𝓝 y] fun _ => 0) :
        tsupport (if p then f else 0) ⊆ (T i).image r := by
      intro y hy
      by_contra h
      refine notMem_tsupport_iff_eventuallyEq.2 ?_ hy
      split_ifs
      · exact hf y h
      · exact .rfl
    refine h1.trans fun p hp => ?_
    fin_cases j
    · have h2 : tsupport (fun t => θ (-t)) ⊆ Iic (-(S + 1)) :=
        closure_minimal (fun t ht => by
          show t ≤ _
          linarith [hθs (-t) ht]) isClosed_Iic
      exact ⟨(h2 hp.1).trans_lt (by linarith), h0 _ _ _ (hψ0 i) hp.2⟩
    · have h2 : tsupport (fun t => 1 - θ t - θ (-t)) ⊆ Icc (-(S + l - 1)) (S + l - 1) := by
        refine closure_minimal (fun t ht => ?_) isClosed_Icc
        by_contra h
        refine ht ?_
        rcases not_and_or.1 h with h | h
        · show 1 - θ t - θ (-t) = 0
          rw [hθ0 t (by linarith), hθ1 (-t) (by linarith)]
          ring
        · show 1 - θ t - θ (-t) = 0
          rw [hθ1 t (by linarith), hθ0 (-t) (by linarith)]
          ring
      exact ⟨(abs_le.2 (h2 hp.1)).trans_lt (by linarith), h0 _ _ _ (hx0 i) hp.2⟩
    · have h2 : tsupport θ ⊆ Ici (S + 1) :=
        closure_minimal (fun t ht => (hθs t ht).le) isClosed_Ici
      exact ⟨lt_of_lt_of_le (by linarith) (h2 hp.1), h0 _ _ _ (hψ0 i) hp.2⟩
  · have hc (f : Y → ℝ) (c : ℝ) (h : f =ᶠ[𝓝 y] fun _ => c) : frameDeriv e a f y = 0 := by
      rw [frameDeriv, h.mfderiv_eq, mfderiv_const]
      rfl
    have h0 (p : Prop) [Decidable p] (f : Y → ℝ) (h : frameDeriv e a (if p then f else 0) y ≠ 0) :
        p ∧ frameDeriv e a f y ≠ 0 := by
      split_ifs at h with hp
      · exact ⟨hp, h⟩
      · exact (h (hc 0 0 .rfl)).elim
    have h1 (h : frameDeriv e a (ψ i) y ≠ 0) :
        ∃ p, T i p = y ∧ (T i).radius ≤ 2 * ‖p.2‖ ∧ 4 * ‖p.2‖ ≤ 3 * (T i).radius := by
      obtain ⟨p, hp, rfl⟩ := not_not.1 fun h' => h (hc _ _ (hψ0 i y h'))
      have hp : ‖p.2‖ < 2 / 3 * (T i).radius := hp
      have h2 := not_le.1 fun h' => h (hc _ _ (hψ1 i p h'))
      exact ⟨p, rfl, by linarith, by linarith [(T i).radius_pos]⟩
    fin_cases j
    · obtain ⟨h2, h3⟩ := h0 _ _ hy
      obtain ⟨p, hp, h4⟩ := h1 h3
      exact ⟨p, hp, .inr ⟨.inl ⟨h2, by linarith [hθs (-t) ht]⟩, h4⟩⟩
    · obtain ⟨h2, h3⟩ := h0 _ _ hy
      obtain ⟨p, hp, rfl⟩ := not_not.1 fun h' => h3 (hc _ _ (hx0 i y h'))
      have h4 := not_le.1 fun h' => h3 (hc _ _ (hx1 i p h'))
      refine ⟨p, rfl, .inl ⟨h2, abs_le.2 ⟨?_, ?_⟩, h4.le, le_of_lt hp⟩⟩
      · by_contra h
        refine ht ?_
        show 1 - θ t - θ (-t) = 0
        rw [hθ0 t (by linarith), hθ1 (-t) (by linarith)]
        ring
      · by_contra h
        refine ht ?_
        show 1 - θ t - θ (-t) = 0
        rw [hθ1 t (by linarith), hθ0 (-t) (by linarith)]
        ring
    · obtain ⟨h2, h3⟩ := h0 _ _ hy
      obtain ⟨p, hp, h4⟩ := h1 h3
      exact ⟨p, hp, .inr ⟨.inr ⟨h2, by linarith [hθs t ht]⟩, h4⟩⟩

end SeibergWitten.VortexEnd
