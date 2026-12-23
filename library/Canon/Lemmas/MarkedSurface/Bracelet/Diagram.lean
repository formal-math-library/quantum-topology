/-
The curve that runs `k` times around an annulus with a given profile: it is a curve diagram
with `k - 1` crossings.
-/
import Canon.Lemmas.MarkedSurface.Bracelet.Cover
import Canon.Lemmas.MarkedSurface.SimpleLoops

/-!
# The curve with a given profile in an annulus

Let `c` be a map of `Circle × ℝ` to a space `S` that embeds the closed annulus `Circle × [-1, 1]`
and maps the open annulus onto an open set without marked points, and let `h` be a profile: a
function of period `k` with values in `(-1, 1)` whose derivative is positive on `(0, k - 1/2)`
and negative on `(k - 1/2, k)`.  The curve `t ↦ c (exp (2 π i t), h t)` runs `k` times around the
annulus.  This file shows that its image is a curve diagram, that its crossings are the points
at which two branches of the profile meet, and that there are `k - 1` of them.

* `MarkedSurface.isCurveDiagram_range_annulus`: the image is a curve diagram.
* `MarkedSurface.isCrossing_range_annulus_iff`: its crossings.
* `MarkedSurface.exists_finset_isCrossing_range_annulus`,
  `MarkedSurface.ncard_isCrossing_range_annulus`: there are exactly `k - 1` crossings.
* `MarkedSurface.isCurveDiagram_core_annulus`, `MarkedSurface.not_isCrossing_core_annulus`: the
  core `c (Circle × {0})` of the annulus is a curve diagram without crossings.
-/

open Set Topology
open scoped Real

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S} {c : Circle × ℝ → S} {h : ℝ → ℝ} {k : ℕ}

/-- The point of the circle at the angle `2 π x` depends on `x` modulo the integers. -/
theorem exp_two_pi_add_int (x : ℝ) (n : ℤ) :
    Circle.exp (2 * π * (x + n)) = Circle.exp (2 * π * x) := by
  rw [mul_add, Circle.exp_add, Circle.exp_two_pi_mul_int, mul_one]

/-- Two real numbers give the same point `exp (2 π i x)` of the circle exactly if they differ by
an integer. -/
theorem exp_two_pi_eq_iff {x y : ℝ} :
    Circle.exp (2 * π * x) = Circle.exp (2 * π * y) ↔ ∃ n : ℤ, x = y + n := by
  rw [Circle.exp_eq_exp]
  exact exists_congr fun n => ⟨fun hn => mul_left_cancel₀ Real.two_pi_pos.ne' (by rw [hn]; ring),
    fun hn => by rw [hn]; ring⟩

/-- An embedding of the closed annulus is injective on it. -/
theorem injOn_annulus (hc : IsEmbedding ((univ ×ˢ Icc (-1 : ℝ) 1).domRestrict c)) :
    InjOn c (univ ×ˢ Icc (-1 : ℝ) 1) := fun a ha b hb hab =>
  congrArg Subtype.val (hc.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab)

/-- An embedding of the closed annulus is continuous on it. -/
theorem continuousOn_annulus (hc : IsEmbedding ((univ ×ˢ Icc (-1 : ℝ) 1).domRestrict c)) :
    ContinuousOn c (univ ×ˢ Icc (-1 : ℝ) 1) :=
  continuousOn_iff_continuous_domRestrict.2 hc.continuous

/-- The curve with the profile `h` in the annulus is continuous. -/
theorem continuous_curve_annulus (hc : IsEmbedding ((univ ×ˢ Icc (-1 : ℝ) 1).domRestrict c))
    (hcont : Continuous h) (hI : ∀ t, h t ∈ Ioo (-1 : ℝ) 1) :
    Continuous fun t : ℝ => c (Circle.exp (2 * π * t), h t) :=
  (continuousOn_annulus hc).comp_continuous (by fun_prop)
    fun t => ⟨mem_univ _, Ioo_subset_Icc_self (hI t)⟩

omit [TopologicalSpace S] in
/-- The curve with a profile of period `k` in the annulus has period `k`. -/
theorem periodic_curve_annulus (c : Circle × ℝ → S) (hper : Function.Periodic h k) :
    Function.Periodic (fun t : ℝ => c (Circle.exp (2 * π * t), h t)) k := fun t => by
  change c (Circle.exp (2 * π * (t + k)), h (t + k)) = _
  have h1 := exp_two_pi_add_int t (k : ℤ)
  rw [Int.cast_natCast] at h1
  rw [hper t, h1]

/-- The image of the curve with a profile of period `k` in the annulus is compact. -/
theorem isCompact_range_annulus (hc : IsEmbedding ((univ ×ˢ Icc (-1 : ℝ) 1).domRestrict c))
    (hk : 0 < k) (hcont : Continuous h) (hper : Function.Periodic h k)
    (hI : ∀ t, h t ∈ Ioo (-1 : ℝ) 1) :
    IsCompact (range fun t : ℝ => c (Circle.exp (2 * π * t), h t)) := by
  rw [← (periodic_curve_annulus c hper).image_Icc (by exact_mod_cast hk) 0]
  exact isCompact_Icc.image (continuous_curve_annulus hc hcont hI)

/-- In the strip, the preimage of the curve with the profile `h` under the covering of the
annulus is the set of the branches of `h`. -/
theorem annulusCover_mem_range_iff (hc : IsEmbedding ((univ ×ˢ Icc (-1 : ℝ) 1).domRestrict c))
    (hI : ∀ t, h t ∈ Ioo (-1 : ℝ) 1) {w : ℂ} (hw : w.im ∈ Ioo (-1 : ℝ) 1) :
    annulusCover c w ∈ range (fun t : ℝ => c (Circle.exp (2 * π * t), h t)) ↔
      w ∈ profileBranches h := by
  constructor
  · rintro ⟨t, ht⟩
    have h1 := injOn_annulus hc ⟨mem_univ _, Ioo_subset_Icc_self (hI t)⟩
      (show (Circle.exp (2 * π * w.re), w.im) ∈ univ ×ˢ Icc (-1 : ℝ) 1 from
        ⟨mem_univ _, Ioo_subset_Icc_self hw⟩) ht
    obtain ⟨n, hn⟩ := exp_two_pi_eq_iff.1 (congrArg Prod.fst h1)
    exact ⟨n, by rw [← hn]; exact (congrArg Prod.snd h1).symm⟩
  · rintro ⟨n, hn⟩
    refine ⟨w.re + n, ?_⟩
    change c (Circle.exp (2 * π * (w.re + n)), h (w.re + n)) = _
    rw [exp_two_pi_add_int, ← hn]
    rfl

omit [TopologicalSpace S] in
/-- The image of the curve with a given profile in an annulus without marked points contains no
marked point. -/
theorem notMem_of_mem_range_annulus (hM : Disjoint (c '' univ ×ˢ Icc (-1 : ℝ) 1) M)
    (hI : ∀ t, h t ∈ Ioo (-1 : ℝ) 1) {p : S}
    (hp : p ∈ range fun t : ℝ => c (Circle.exp (2 * π * t), h t)) : p ∉ M := by
  obtain ⟨t, rfl⟩ := hp
  exact fun hpM => disjoint_left.1 hM
    ⟨_, ⟨mem_univ _, Ioo_subset_Icc_self (hI t)⟩, rfl⟩ hpM

/-- The image of the curve with a given profile in an annulus is a curve diagram. -/
theorem isCurveDiagram_range_annulus (hc : IsEmbedding ((univ ×ˢ Icc (-1 : ℝ) 1).domRestrict c))
    (ho : IsOpen (c '' univ ×ˢ Ioo (-1 : ℝ) 1)) (hM : Disjoint (c '' univ ×ˢ Icc (-1 : ℝ) 1) M)
    (hk : 0 < k) (hs : ContDiff ℝ 1 h) (hper : Function.Periodic h k)
    (hI : ∀ t, h t ∈ Ioo (-1 : ℝ) 1) (hpos : ∀ t ∈ Ioo (0 : ℝ) (k - 1 / 2), 0 < deriv h t)
    (hneg : ∀ t ∈ Ioo (k - 1 / 2 : ℝ) k, deriv h t < 0) :
    IsCurveDiagram M (range fun t : ℝ => c (Circle.exp (2 * π * t), h t)) := by
  refine ⟨isCompact_range_annulus hc hk hs.continuous hper hI, ?_,
    fun p hp hpM => absurd hpM (notMem_of_mem_range_annulus hM hI hp), ?_⟩
  · rintro _ ⟨t, rfl⟩ -
    have hcov : ∀ w : ℂ, w.im ∈ Ioo (-1 : ℝ) 1 →
        (annulusCover c w ∈ range (fun t : ℝ => c (Circle.exp (2 * π * t), h t)) ↔
          w ∈ profileBranches h) := fun w hw => annulusCover_mem_range_iff hc hI hw
    by_cases hsimple : ∀ n₁ n₂ : ℤ, h t = h (t + n₁) → h t = h (t + n₂) → (k : ℤ) ∣ n₁ - n₂
    · exact Or.inl (planarAt_annulusCover hc ho hcov (w₀ := ⟨t, h t⟩) (hI t)
        (planarAt_profileBranches_of_simple hk hs hper ⟨0, by simp⟩ hsimple))
    · simp only [not_forall] at hsimple
      obtain ⟨n₁, n₂, h1, h2, hne⟩ := hsimple
      exact Or.inr (planarAt_annulusCover hc ho hcov (w₀ := ⟨t, h t⟩) (hI t)
        (planarAt_profileBranches_of_double hk hs hper hpos hneg hne h1 h2))
  · refine finite_empty.subset ?_
    rintro p ⟨hp, hpM⟩
    exact notMem_of_mem_range_annulus hM hI hp hpM

/-- The crossings of the curve with a given profile in an annulus are the points at which two
branches of the profile meet. -/
theorem isCrossing_range_annulus_iff
    (hc : IsEmbedding ((univ ×ˢ Icc (-1 : ℝ) 1).domRestrict c))
    (ho : IsOpen (c '' univ ×ˢ Ioo (-1 : ℝ) 1)) (hM : Disjoint (c '' univ ×ˢ Icc (-1 : ℝ) 1) M)
    (hk : 0 < k) (hs : ContDiff ℝ 1 h) (hper : Function.Periodic h k)
    (hI : ∀ t, h t ∈ Ioo (-1 : ℝ) 1) (hpos : ∀ t ∈ Ioo (0 : ℝ) (k - 1 / 2), 0 < deriv h t)
    (hneg : ∀ t ∈ Ioo (k - 1 / 2 : ℝ) k, deriv h t < 0) (p : S) :
    IsCrossing M (range fun t : ℝ => c (Circle.exp (2 * π * t), h t)) p ↔
      ∃ (x : ℝ) (n₁ n₂ : ℤ), ¬ (k : ℤ) ∣ n₁ - n₂ ∧ h (x + n₁) = h (x + n₂) ∧
        p = c (Circle.exp (2 * π * x), h (x + n₁)) := by
  have hcov : ∀ w : ℂ, w.im ∈ Ioo (-1 : ℝ) 1 →
      (annulusCover c w ∈ range (fun t : ℝ => c (Circle.exp (2 * π * t), h t)) ↔
        w ∈ profileBranches h) := fun w hw => annulusCover_mem_range_iff hc hI hw
  constructor
  · rintro ⟨⟨t, rfl⟩, hpM, hcross⟩
    by_contra hcon
    have hsimple : ∀ n₁ n₂ : ℤ, h t = h (t + n₁) → h t = h (t + n₂) → (k : ℤ) ∣ n₁ - n₂ := by
      intro n₁ n₂ h1 h2
      by_contra hne
      exact hcon ⟨t, n₁, n₂, hne, h1.symm.trans h2, by rw [← h1]⟩
    exact not_isCrossing_of_planarAt_line (planarAt_annulusCover hc ho hcov (w₀ := ⟨t, h t⟩)
      (hI t) (planarAt_profileBranches_of_simple hk hs hper ⟨0, by simp⟩ hsimple))
      ⟨⟨t, rfl⟩, hpM, hcross⟩
  · rintro ⟨x, n₁, n₂, hne, heq, rfl⟩
    have hmem : c (Circle.exp (2 * π * x), h (x + n₁)) ∈
        range fun t : ℝ => c (Circle.exp (2 * π * t), h t) :=
      ⟨x + n₁, congrArg (fun u => c (u, h (x + n₁))) (exp_two_pi_add_int x n₁)⟩
    exact ⟨hmem, notMem_of_mem_range_annulus hM hI hmem,
      planarAt_annulusCover hc ho hcov (w₀ := ⟨x, h (x + n₁)⟩) (hI _)
        (planarAt_profileBranches_of_double hk hs hper hpos hneg hne rfl heq)⟩

/-- The curve with a given profile in an annulus, which runs `k` times around it, has exactly
`k - 1` crossings: they form a finite set with `k - 1` elements. -/
theorem exists_finset_isCrossing_range_annulus
    (hc : IsEmbedding ((univ ×ˢ Icc (-1 : ℝ) 1).domRestrict c))
    (ho : IsOpen (c '' univ ×ˢ Ioo (-1 : ℝ) 1)) (hM : Disjoint (c '' univ ×ˢ Icc (-1 : ℝ) 1) M)
    (hk : 0 < k) (hs : ContDiff ℝ 1 h) (hper : Function.Periodic h k)
    (hI : ∀ t, h t ∈ Ioo (-1 : ℝ) 1) (hpos : ∀ t ∈ Ioo (0 : ℝ) (k - 1 / 2), 0 < deriv h t)
    (hneg : ∀ t ∈ Ioo (k - 1 / 2 : ℝ) k, deriv h t < 0) :
    ∃ T : Finset S, T.card = k - 1 ∧
      ∀ p, IsCrossing M (range fun t : ℝ => c (Circle.exp (2 * π * t), h t)) p ↔ p ∈ T := by
  classical
  have hcont := hs.continuous
  have hex : ∀ i : ℕ, ∃ τ : ℝ, i + 1 < k →
      τ ∈ Ioo (1 / 2 : ℝ) 1 ∧ h (τ + i) = h (τ + (k - 1)) := fun i => by
    by_cases hi : i + 1 < k
    · obtain ⟨τ, hτ, -⟩ := exists_unique_profile_meet hcont hper hpos hneg hi
      exact ⟨τ, fun _ => hτ⟩
    · exact ⟨0, fun h0 => absurd h0 hi⟩
  choose τ hτ using hex
  refine ⟨(Finset.range (k - 1)).image fun i : ℕ => c (Circle.exp (2 * π * τ i), h (τ i + i)),
    ?_, fun p => ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    rw [Finset.coe_range, mem_Iio] at hi hj
    have hi' : i + 1 < k := by omega
    have hj' : j + 1 < k := by omega
    have h1 := injOn_annulus hc
      (show (Circle.exp (2 * π * τ i), h (τ i + i)) ∈ univ ×ˢ Icc (-1 : ℝ) 1 from
        ⟨mem_univ _, Ioo_subset_Icc_self (hI _)⟩)
      (show (Circle.exp (2 * π * τ j), h (τ j + j)) ∈ univ ×ˢ Icc (-1 : ℝ) 1 from
        ⟨mem_univ _, Ioo_subset_Icc_self (hI _)⟩) hij
    obtain ⟨n, hn⟩ := exp_two_pi_eq_iff.1 (congrArg Prod.fst h1)
    have hn0 : n = 0 := by
      have h2 := (hτ i hi').1
      have h3 := (hτ j hj').1
      have h4 : (n : ℝ) < 1 := by linarith [h2.2, h3.1]
      have h5 : (-1 : ℝ) < n := by linarith [h2.1, h3.2]
      have h6 : n < 1 := by exact_mod_cast h4
      have h7 : -1 < n := by exact_mod_cast h5
      omega
    rw [hn0, Int.cast_zero, add_zero] at hn
    have h8 : h (τ i + i) = h (τ i + j) := by
      have := congrArg Prod.snd h1
      simpa [hn] using this
    exact profile_meet_injective hcont hpos hi' hj' (hτ i hi').1 h8
  · rw [isCrossing_range_annulus_iff hc ho hM hk hs hper hI hpos hneg, Finset.mem_image]
    simp only [Finset.mem_range]
    constructor
    · rintro ⟨x, n₁, n₂, hne, heq, rfl⟩
      obtain ⟨i, τ', m, hi, hτ', hx, hmeet, hval, -⟩ :=
        profile_meet_normal_form hk hcont hper hpos hneg hne heq
      have hττ : τ' = τ i :=
        (exists_unique_profile_meet hcont hper hpos hneg hi).unique ⟨hτ', hmeet⟩ (hτ i hi)
      refine ⟨i, by omega, ?_⟩
      rw [hval, hx, exp_two_pi_add_int, hττ]
    · rintro ⟨i, hi, rfl⟩
      have hi' : i + 1 < k := by omega
      refine ⟨τ i, i, (k : ℤ) - 1, ?_, ?_, by push_cast; rfl⟩
      · rintro ⟨q, hq⟩
        have h1 : (i : ℤ) - (k - 1) < 0 := by omega
        have h2 : -(k : ℤ) < (i : ℤ) - (k - 1) := by omega
        rw [hq] at h1 h2
        have h3 : q < 0 := by
          by_contra h4
          have : (0 : ℤ) ≤ k * q := mul_nonneg (by omega) (not_lt.1 h4)
          omega
        have h5 : (k : ℤ) * q ≤ k * (-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      · have := (hτ i hi').2
        push_cast
        exact this

/-- The curve with a given profile in an annulus, which runs `k` times around it, has `k - 1`
crossings. -/
theorem ncard_isCrossing_range_annulus
    (hc : IsEmbedding ((univ ×ˢ Icc (-1 : ℝ) 1).domRestrict c))
    (ho : IsOpen (c '' univ ×ˢ Ioo (-1 : ℝ) 1)) (hM : Disjoint (c '' univ ×ˢ Icc (-1 : ℝ) 1) M)
    (hk : 0 < k) (hs : ContDiff ℝ 1 h) (hper : Function.Periodic h k)
    (hI : ∀ t, h t ∈ Ioo (-1 : ℝ) 1) (hpos : ∀ t ∈ Ioo (0 : ℝ) (k - 1 / 2), 0 < deriv h t)
    (hneg : ∀ t ∈ Ioo (k - 1 / 2 : ℝ) k, deriv h t < 0) :
    {p : S | IsCrossing M (range fun t : ℝ => c (Circle.exp (2 * π * t), h t)) p}.ncard =
      k - 1 := by
  obtain ⟨T, hT, hiff⟩ :=
    exists_finset_isCrossing_range_annulus hc ho hM hk hs hper hI hpos hneg
  have hset : {p : S | IsCrossing M (range fun t : ℝ => c (Circle.exp (2 * π * t), h t)) p} =
      ↑T := by
    ext p
    exact hiff p
  rw [hset, ncard_coe_finset, hT]

/-! ### The core of an annulus -/

/-- At each of its points the core `c (Circle × {0})` of an annulus is a line in a planar
chart. -/
theorem planarAt_core_annulus (hc : IsEmbedding ((univ ×ˢ Icc (-1 : ℝ) 1).domRestrict c))
    (ho : IsOpen (c '' univ ×ˢ Ioo (-1 : ℝ) 1)) {p : S} (hp : p ∈ c '' univ ×ˢ {0}) :
    PlanarAt (c '' univ ×ˢ {0}) p {z : ℂ | z.im = 0} := by
  obtain ⟨⟨u, y⟩, ⟨-, hy⟩, rfl⟩ := hp
  obtain rfl : y = 0 := hy
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, Circle.exp (2 * π * x) = u := by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    exact ⟨θ / (2 * π), by rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']⟩
  have hcov : ∀ w : ℂ, w.im ∈ Ioo (-1 : ℝ) 1 →
      (annulusCover c w ∈ c '' univ ×ˢ {0} ↔ w ∈ profileBranches fun _ => 0) := by
    intro w hw
    constructor
    · rintro ⟨⟨u, y⟩, ⟨-, hy⟩, hq⟩
      obtain rfl : y = 0 := hy
      have h1 := injOn_annulus hc (show (u, (0 : ℝ)) ∈ univ ×ˢ Icc (-1 : ℝ) 1 from
        ⟨mem_univ _, by simp⟩)
        (show (Circle.exp (2 * π * w.re), w.im) ∈ univ ×ˢ Icc (-1 : ℝ) 1 from
          ⟨mem_univ _, Ioo_subset_Icc_self hw⟩) hq
      exact ⟨0, (congrArg Prod.snd h1).symm⟩
    · rintro ⟨n, hn⟩
      exact ⟨(Circle.exp (2 * π * w.re), 0), ⟨mem_univ _, rfl⟩, by
        change c (_, 0) = c (_, w.im)
        rw [hn]⟩
  have h0 : ((⟨x, 0⟩ : ℂ)).im ∈ Ioo (-1 : ℝ) 1 := by simp
  exact planarAt_annulusCover hc ho hcov (w₀ := ⟨x, 0⟩) h0
    (planarAt_line_profileBranches (k := 1) (h := fun _ => 0) one_pos contDiff_const
      (fun _ => rfl) (n₀ := 0) rfl fun n _ => ⟨n - 0, by push_cast; ring⟩)

/-- The core `c (Circle × {0})` of an annulus without marked points is a curve diagram. -/
theorem isCurveDiagram_core_annulus (hc : IsEmbedding ((univ ×ˢ Icc (-1 : ℝ) 1).domRestrict c))
    (ho : IsOpen (c '' univ ×ˢ Ioo (-1 : ℝ) 1))
    (hM : Disjoint (c '' univ ×ˢ Icc (-1 : ℝ) 1) M) :
    IsCurveDiagram M (c '' univ ×ˢ {0}) := by
  have hsub : (univ : Set Circle) ×ˢ ({0} : Set ℝ) ⊆ univ ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono le_rfl (by simp)
  have hnot : ∀ p ∈ c '' univ ×ˢ {0}, p ∉ M := fun p hp hpM =>
    disjoint_left.1 hM (image_mono hsub hp) hpM
  refine ⟨(isCompact_univ.prod isCompact_singleton).image_of_continuousOn
    ((continuousOn_annulus hc).mono hsub), fun p hp _ => Or.inl (planarAt_core_annulus hc ho hp),
    fun p hp hpM => absurd hpM (hnot p hp), finite_empty.subset ?_⟩
  rintro p ⟨hp, hpM⟩
  exact hnot p hp hpM

/-- The core of an annulus has no crossing. -/
theorem not_isCrossing_core_annulus (hc : IsEmbedding ((univ ×ˢ Icc (-1 : ℝ) 1).domRestrict c))
    (ho : IsOpen (c '' univ ×ˢ Ioo (-1 : ℝ) 1)) (p : S) :
    ¬ IsCrossing M (c '' univ ×ˢ {0}) p := fun hp =>
  not_isCrossing_of_planarAt_line (planarAt_core_annulus hc ho hp.1) hp

end MarkedSurface
