/-
Masses near the orbits of a flow.
-/
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Separation.Basic

/-!
# Masses near the orbits of a flow

Let `Z` be a set which a flow maps to itself for positive times, and suppose that the masses near
every short arc in `Z` are in the limit at least `c` times its length. Then this also holds for long
arcs without double points. If the masses are bounded, then `Z` lies on finitely many arcs.

## Main results

* `SeibergWitten.LargeField.eventually_le_of_injOn`: long arcs.
* `SeibergWitten.LargeField.exists_finset_arcs`: finitely many arcs.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal Function

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure Y} {Θ : ℝ → Y → Y} {ι : Type*} {F : Filter ι} {m : ι → Y → ℝ≥0∞} {Z : Set Y}
  {c T : ℝ} (hΘc : Continuous fun p : ℝ × Y => Θ p.1 p.2)
  (hΘa : ∀ s t x, Θ (s + t) x = Θ s (Θ t x))
  (hm : ∀ τ ∈ Ioc 0 T, ∀ q ∈ Z, ∀ U : Set Y, IsOpen U → (∀ s ∈ Icc 0 τ, Θ s q ∈ U) →
    ∀ᶠ i in F, ENNReal.ofReal (c * τ) ≤ ∫⁻ y in U, m i y ∂μ)

include hΘc hm

/-- The masses near disjoint short arcs. -/
theorem eventually_card_mul_le {J : Type*} [Fintype J] {q : J → Y} (hq : ∀ j, q j ∈ Z) {τ : ℝ}
    (hτ : τ ∈ Ioc 0 T) (hd : Pairwise (Disjoint on fun j => (fun s => Θ s (q j)) '' Icc 0 τ))
    {U : Set Y} (hU : IsOpen U) (hqU : ∀ j, ∀ s ∈ Icc 0 τ, Θ s (q j) ∈ U) :
    ∀ᶠ i in F, Fintype.card J * ENNReal.ofReal (c * τ) ≤ ∫⁻ y in U, m i y ∂μ := by
  have hA (j) : IsCompact ((fun s => Θ s (q j)) '' Icc 0 τ) :=
    isCompact_Icc.image (hΘc.comp (Continuous.prodMk_left _))
  obtain ⟨O, hO, hOd⟩ := Pairwise.exists_mem_filter_of_disjoint
    (l := fun j => 𝓝ˢ ((fun s => Θ s (q j)) '' Icc 0 τ)) fun i j hij =>
      separatedNhds_iff_disjoint.1 (.of_isCompact_isCompact (hA i) (hA j) (hd hij))
  have h1 (j : J) : ∀ᶠ i in F, ENNReal.ofReal (c * τ) ≤
      ∫⁻ y in interior (O j) ∩ U, m i y ∂μ :=
    hm τ hτ _ (hq j) _ (isOpen_interior.inter hU) fun s hs =>
      ⟨subset_interior_iff_mem_nhdsSet.2 (hO j) (mem_image_of_mem _ hs), hqU j s hs⟩
  filter_upwards [eventually_all.2 h1] with i hi
  calc _ = ∑ _j : J, ENNReal.ofReal (c * τ) := by simp
    _ ≤ ∑ j, ∫⁻ y in interior (O j) ∩ U, m i y ∂μ := Finset.sum_le_sum fun j _ => hi j
    _ = ∫⁻ y in ⋃ j, interior (O j) ∩ U, m i y ∂μ := by
      rw [lintegral_iUnion (fun j => (isOpen_interior.inter hU).measurableSet) fun i j hij =>
        (hOd hij).mono (inter_subset_left.trans interior_subset)
          (inter_subset_left.trans interior_subset), tsum_fintype]
    _ ≤ _ := lintegral_mono_set (iUnion_subset fun j => inter_subset_right)

include hΘa in
/-- **The mass near a long arc** without double points. -/
theorem eventually_le_of_injOn (hZ : ∀ q ∈ Z, ∀ t, 0 ≤ t → Θ t q ∈ Z) (hT : 0 < T) (hc : 0 < c)
    {q : Y} (hq : q ∈ Z) {T₀ : ℝ} (hT₀ : 0 < T₀) (hinj : InjOn (fun s => Θ s q) (Icc 0 T₀))
    {U : Set Y} (hU : IsOpen U) (hqU : ∀ s ∈ Icc 0 T₀, Θ s q ∈ U) {c' : ℝ} (hc' : c' < c) :
    ∀ᶠ i in F, ENNReal.ofReal (c' * T₀) ≤ ∫⁻ y in U, m i y ∂μ := by
  obtain ⟨a, ha0, ha1, hca⟩ : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ c' ≤ c * a := by
    refine ⟨max (1 / 2) (c' / c), by positivity, max_lt (by norm_num) ((div_lt_one hc).2 hc'), ?_⟩
    calc c' = c * (c' / c) := by field_simp
      _ ≤ _ := by gcongr; exact le_max_right _ _
  obtain ⟨N, hN⟩ := exists_nat_gt (T₀ / T)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  set σ := T₀ / N
  have hσ : 0 < σ := by positivity
  have hσN : N * σ = T₀ := mul_div_cancel₀ _ hN0.ne'
  have hσT : σ < T := by
    rw [div_lt_iff₀ hT] at hN
    rwa [div_lt_iff₀' hN0]
  have haσ : a * σ < σ := by nlinarith
  have hj (j : Fin N) : (j : ℝ) * σ + σ ≤ T₀ := by
    have h1 : (j : ℝ) + 1 ≤ N := by exact_mod_cast j.2
    nlinarith
  have hd {i j : Fin N} (hij : i < j) : Disjoint ((fun s => Θ s (Θ (i * σ) q)) '' Icc 0 (a * σ))
      ((fun s => Θ s (Θ (j * σ) q)) '' Icc 0 (a * σ)) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', h2⟩
    simp only [← hΘa] at h2
    have h3 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have h4 : 0 ≤ (i : ℝ) * σ := by positivity
    have h5 : 0 ≤ (j : ℝ) * σ := by positivity
    have h6 := hinj ⟨add_nonneg hs'.1 h5, by linarith [hs'.2, hj j]⟩
      ⟨add_nonneg hs.1 h4, by linarith [hs.2, hj i]⟩ h2
    nlinarith [hs.2, hs'.1]
  refine (eventually_card_mul_le hΘc hm (J := Fin N) (q := fun j => Θ (j * σ) q)
    (fun j => hZ q hq _ (by positivity)) (τ := a * σ) ⟨by positivity, (haσ.trans hσT).le⟩
    (fun i j hij => ?_) hU fun j s hs => ?_).mono fun i hi => le_trans ?_ hi
  · rcases hij.lt_or_gt with h | h
    · exact hd h
    · exact (hd h).symm
  · rw [← hΘa]
    have h4 : 0 ≤ (j : ℝ) * σ := by positivity
    exact hqU _ ⟨add_nonneg hs.1 h4, by linarith [hs.2, hj j]⟩
  · rw [Fintype.card_fin, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ c * a * T₀ := by gcongr
      _ = _ := by rw [← hσN]; ring

include hΘa in
/-- **Sets of bounded mass lie on finitely many arcs.** -/
theorem exists_finset_arcs [F.NeBot] (hΘ0 : ∀ x, Θ 0 x = x) (hT : 0 < T) (hc : 0 < c) {M : ℝ≥0∞}
    (hM : M ≠ ⊤) (h : ∀ᶠ i in F, ∫⁻ y, m i y ∂μ ≤ M) :
    ∃ P : Finset Y, Z ⊆ ⋃ p ∈ P, (fun s => Θ s p) '' Icc (-T) T := by
  by_contra! hP
  have key (n : ℕ) : ∃ P : Finset Y, P.card = n ∧ ↑P ⊆ Z ∧ (P : Set Y).PairwiseDisjoint
      fun p => (fun s => Θ s p) '' Icc 0 T := by
    induction n with
    | zero => exact ⟨∅, by simp⟩
    | succ n ih =>
      obtain ⟨P, h1, h2, h3⟩ := ih
      obtain ⟨q, hq, hqP⟩ := not_subset.1 (hP P)
      have h4 (p : Y) (hp : p ∈ P) : Disjoint ((fun s => Θ s q) '' Icc 0 T)
          ((fun s => Θ s p) '' Icc 0 T) := by
        refine disjoint_left.2 ?_
        rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', h5⟩
        refine hqP (mem_iUnion₂.2 ⟨p, hp, s' - s,
            ⟨neg_le_iff_add_nonneg.2 (sub_le_iff_le_add.1 (sub_le_sub hs'.1 hs.2)),
          sub_le_iff_le_add.2 (le_add_of_le_of_nonneg hs'.2 hs.1)⟩, ?_⟩)
        have h6 := congrArg (Θ (-s)) h5
        simp only [← hΘa] at h6
        rwa [neg_add_cancel, hΘ0, neg_add_eq_sub] at h6
      classical
      have h5 : q ∉ P := fun h => hqP (mem_iUnion₂.2 ⟨q, h, 0, ⟨neg_nonpos.2 hT.le, hT.le⟩, hΘ0 q⟩)
      refine ⟨insert q P, by rw [Finset.card_insert_of_notMem h5, h1], ?_, ?_⟩
      · rw [Finset.coe_insert]
        exact insert_subset hq h2
      · rw [Finset.coe_insert]
        exact h3.insert fun p hp _ => h4 p hp
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt (a := ENNReal.ofReal (c * T)) (b := M)
    (by simpa using mul_pos hc hT) hM
  obtain ⟨P, h1, h2, h3⟩ := key n
  obtain ⟨i, h4, h5⟩ := ((eventually_card_mul_le hΘc hm (J := P) (q := fun p => p)
    (fun p => h2 p.2) ⟨hT, le_rfl⟩ (fun p p' hpp' => h3 p.2 p'.2 (Subtype.coe_injective.ne hpp'))
    isOpen_univ fun _ _ _ => mem_univ _).and h).exists
  rw [Fintype.card_coe, h1, setLIntegral_univ] at h4
  exact hn.not_ge (h4.trans h5)

end SeibergWitten.LargeField
