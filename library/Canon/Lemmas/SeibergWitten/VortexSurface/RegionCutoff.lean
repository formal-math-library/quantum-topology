/-
Cut-off functions of the parts of the product where the zeros of a current are simple.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.TubePull
import Canon.Lemmas.SeibergWitten.VortexSurface.BoundedFields
import Canon.Lemmas.SeibergWitten.VortexSurface.TransverseSection

/-!
# Cut-off functions in tubes

Functions on the product of the line with a three-manifold with values between zero and one and
bounded derivatives of all orders, which are one in tubes about closed orbits and zero outside
larger ones, at late times, in a bounded interval of time, or on the part of the product where the
zeros of a section are simple.

## Main results

* `SeibergWitten.VortexSurface.hasBoundedDerivs_time`: functions of the time.
* `SeibergWitten.VortexSurface.exists_timeStep`: steps of the time.
* `SeibergWitten.VortexSurface.exists_endCutoff`: **the ends**.
* `SeibergWitten.VortexSurface.exists_coreCutoff`: **the cores**.
* `SeibergWitten.VortexSurface.exists_simpleRegion_cutoff`: **the simple zeros**.
-/

open Filter Manifold SeibergWitten.VortexLine Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- **Functions of the time** which are constant far out have bounded derivatives. -/
theorem hasBoundedDerivs_time {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {C : ℝ} (hC : ∀ t, ‖θ t‖ ≤ C)
    (h : HasCompactSupport (deriv θ)) : HasBoundedDerivs e fun t _ => θ t := by
  have key (l : List (Fin 4)) : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∃ C, ∀ t, ‖g t‖ ≤ C) ∧
      HasCompactSupport (deriv g) ∧ pathDerivs e (fun t _ => θ t) l = fun t _ => g t := by
    induction l with
    | nil => exact ⟨θ, hθ, ⟨C, hC⟩, h, rfl⟩
    | cons k l ih =>
      obtain ⟨g, hg, -, hg', h1⟩ := ih
      rw [pathDerivs, h1]
      refine Fin.cases ?_ (fun j => ?_) k
      · have h2 : ContDiff ℝ ∞ (deriv g) := hg.deriv'
        exact ⟨deriv g, h2, h2.continuous.bounded_above_of_compact_support hg', hg'.deriv,
          funext fun t => funext fun y => pathDeriv_unit_zero _ t y⟩
      · exact ⟨0, contDiff_const, ⟨0, by simp⟩, by simpa using HasCompactSupport.zero,
          funext fun t => funext fun y =>
            (pathDeriv_unit_succ _ t y j).trans (FrameHodge.frameDeriv_constant _ _ _)⟩
  refine ⟨hθ.contMDiff.comp contMDiff_fst, fun l => ?_⟩
  obtain ⟨g, -, ⟨C, hC⟩, -, h1⟩ := key l
  exact ⟨C, fun t y => by rw [h1]; exact hC t⟩

/-- **Steps of the time** from zero to one, forwards or backwards. -/
theorem exists_timeStep {ς : ℝ} (hς : ς ≠ 0) {a b : ℝ} (hab : a < b) : ∃ θ : ℝ → ℝ,
    ContDiff ℝ ∞ θ ∧ (∀ t, θ t ∈ Icc 0 1) ∧ HasCompactSupport (deriv θ) ∧
      (∀ t, ς * t ≤ a → θ t = 0) ∧ ∀ t, b ≤ ς * t → θ t = 1 := by
  have h0 := sub_pos.2 hab
  have hc : Continuous (ς * ·) := continuous_const_mul ς
  set θ : ℝ → ℝ := fun t => Real.smoothTransition ((ς * t - a) / (b - a))
  have h1 (t : ℝ) (ht : ς * t ≤ a) : θ t = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) h0.le)
  have h2 (t : ℝ) (ht : b ≤ ς * t) : θ t = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div h0).2 (sub_le_sub_right ht a))
  refine ⟨θ, Real.smoothTransition.contDiff.comp (by fun_prop),
    fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    .of_support_subset_isCompact ((Homeomorph.mulLeft₀ ς hς).isClosedEmbedding.isCompact_preimage
      (isCompact_Icc (a := a) (b := b))) fun t ht => ?_, h1, h2⟩
  by_contra h
  refine ht ?_
  rcases lt_or_ge (ς * t) a with h3 | h3
  · exact (EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ))
      (((hc.tendsto t).eventually_lt_const h3).mono fun s hs => h1 s hs.le)).trans (deriv_const _ _)
  · have h4 : b < ς * t := lt_of_not_ge fun h4 => h ⟨h3, h4⟩
    exact (EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ))
      (((hc.tendsto t).eventually_const_lt h4).mono fun s hs => h2 s hs.le)).trans (deriv_const _ _)

variable [IsManifold (𝓡 3) ∞ Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he

/-- Cut-off functions on the manifold. -/
private theorem exists_tubeCutoff [T2Space Y] [CompactSpace Y] {T : LinearTube e} {r r' : ℝ}
    (hr : r < r') (hr' : r' < T.radius) : ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
      (∀ y, f y ∈ Icc 0 1) ∧ (∀ y ∈ T.image r, ∀ᶠ x in 𝓝 y, f x = 1) ∧
      ∀ y ∉ T.image r', ∀ᶠ x in 𝓝 y, f x = 0 := by
  obtain ⟨s, hs, hs'⟩ := exists_between hr
  have h1 : T '' {p | ‖p.2‖ ≤ r} ⊆ interior (T.image s) := by
    rw [(T.isOpen_image he (hs'.trans hr').le).interior_eq]
    exact image_mono fun p (hp : ‖p.2‖ ≤ r) => hp.trans_lt hs
  obtain ⟨f, hf, hf0, hf1⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3) (n := ⊤)
    (T.isClosed_image_le (hr.trans hr')) h1
  refine ⟨f, f.contMDiff, hf1, ?_, fun y hy => T.eventuallyEq_zero (hs'.trans hr') hf0 ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (eventually_nhdsSet_iff_forall.1 hf) _ ⟨p, (le_of_lt hp : ‖p.2‖ ≤ r), rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact hy ⟨p, hp.trans_lt hs', rfl⟩

/-- **Cut-off functions in a tube**: they are one near the inner tube in the times of `[b, ∞)`, up
to sign, and zero near the points outside the outer tube and before the time `a`. -/
theorem exists_endCutoff [T2Space Y] [CompactSpace Y] {T : LinearTube e} {r r' : ℝ} (hr : r < r')
    (hr' : r' < T.radius) {a b : ℝ} (hab : a < b) {ς : ℝ} (hς : ς = 1 ∨ ς = -1) :
    ∃ χ : ℝ → Y → ℝ, HasBoundedDerivs e χ ∧ (∀ t y, χ t y ∈ Icc 0 1) ∧
      (∀ t t' y, b ≤ ς * t → b ≤ ς * t' → χ t y = χ t' y) ∧
      (∀ p : ℝ × Y, b ≤ ς * p.1 → p.2 ∈ T.image r → ∀ᶠ q : ℝ × Y in 𝓝 p, χ q.1 q.2 = 1) ∧
      ∀ p : ℝ × Y, ς * p.1 ≤ a ∨ p.2 ∉ T.image r' → ∀ᶠ q : ℝ × Y in 𝓝 p, χ q.1 q.2 = 0 := by
  obtain ⟨a', ha', hab'⟩ := exists_between hab
  obtain ⟨b', hb', hb⟩ := exists_between hab'
  obtain ⟨θ, hθ, hθ1, hθ2, hθa, hθb⟩ :=
    exists_timeStep (ς := ς) (by rcases hς with rfl | rfl <;> norm_num) hb'
  obtain ⟨f, hf, hf1, hfr, hf0⟩ := exists_tubeCutoff he hr hr'
  have h1 : HasBoundedDerivs e fun t _ => θ t := hasBoundedDerivs_time hθ (C := 1) (fun t =>
    (Real.norm_of_nonneg (hθ1 _).1).trans_le (hθ1 _).2) hθ2
  refine ⟨fun t y => θ t * f y, (h1.prodMk he (hasBoundedDerivs_const he hf)).comp he
    contDiff_mul, fun t y => ⟨mul_nonneg (hθ1 _).1 (hf1 y).1,
      mul_le_one₀ (hθ1 _).2 (hf1 y).1 (hf1 y).2⟩, fun t t' y h h' => ?_, fun p hp hp' => ?_,
    fun p hp => ?_⟩
  · simp only [hθb _ (hb.le.trans h), hθb _ (hb.le.trans h')]
  · filter_upwards [(isOpen_lt continuous_const (by fun_prop :
      Continuous fun q : ℝ × Y => ς * q.1)).mem_nhds (hb.trans_le hp),
      (continuous_snd.tendsto p).eventually (hfr _ hp')] with q hq hq'
    rw [hθb _ (le_of_lt hq), hq', one_mul]
  · rcases hp with hp | hp
    · filter_upwards [(isOpen_lt (by fun_prop : Continuous fun q : ℝ × Y => ς * q.1)
        continuous_const).mem_nhds (hp.trans_lt ha')] with q hq
      rw [hθa _ (le_of_lt hq), zero_mul]
    · filter_upwards [(continuous_snd.tendsto p).eventually (hf0 _ hp)] with q hq
      rw [hq, mul_zero]

/-- **Cut-off functions near a core**, in a bounded interval of time. -/
theorem exists_coreCutoff [T2Space Y] [CompactSpace Y] {T : LinearTube e} {r r' : ℝ} (hr : r < r')
    (hr' : r' < T.radius) {a b : ℝ} (hab : a < b) :
    ∃ χ : ℝ → Y → ℝ, HasBoundedDerivs e χ ∧ (∀ t y, χ t y ∈ Icc 0 1) ∧
      (∀ p : ℝ × Y, |p.1| ≤ a → p.2 ∈ T.image r → ∀ᶠ q : ℝ × Y in 𝓝 p, χ q.1 q.2 = 1) ∧
      ∀ p : ℝ × Y, b ≤ |p.1| ∨ p.2 ∉ T.image r' → ∀ᶠ q : ℝ × Y in 𝓝 p, χ q.1 q.2 = 0 := by
  obtain ⟨χ, h1, h2, -, h3, h4⟩ := exists_endCutoff he hr hr' (neg_lt_neg hab) (.inl rfl)
  obtain ⟨ξ, h5, h6, -, h7, h8⟩ := exists_endCutoff he hr hr' (neg_lt_neg hab) (.inr rfl)
  refine ⟨fun t y => χ t y * ξ t y, (h1.prodMk he h5).comp he contDiff_mul, fun t y =>
    ⟨mul_nonneg (h2 t y).1 (h6 t y).1, mul_le_one₀ (h2 t y).2 (h6 t y).1 (h6 t y).2⟩,
    fun p hp hp' => ?_, fun p hp => ?_⟩
  · have h9 := abs_le.1 hp
    filter_upwards [h3 p (by linarith) hp', h7 p (by linarith) hp'] with q hq hq'
    rw [hq, hq', one_mul]
  · rcases hp with hp | hp
    · rcases le_abs.1 hp with h9 | h9
      · filter_upwards [h8 p (.inl (by linarith))] with q hq
        rw [hq, mul_zero]
      · filter_upwards [h4 p (.inl (by linarith))] with q hq
        rw [hq, zero_mul]
    · filter_upwards [h4 p (.inr hp)] with q hq
      rw [hq, zero_mul]

/-- **Cut-off functions of the parts where a current is simple.** -/
theorem exists_simpleRegion_cutoff [T2Space Y] [CompactSpace Y] {ι : Type*} [Finite ι]
    {T : ι → LinearTube e} (k m m' : ι → ℕ) {S S' r r' a a' : ℝ} (hS : S < S') (hr : r' < r)
    (hrT : ∀ i, r < (T i).radius) (ha : a' < a) (ha1 : a < 1) :
    ∃ χ : ℝ → Y → ℝ, HasBoundedDerivs e χ ∧ (∀ t y, χ t y ∈ Icc 0 1) ∧
      (∀ p ∈ simpleRegion T k m m' S r a, χ p.1 p.2 = 1) ∧
      ∀ p : ℝ × Y, 0 < χ p.1 p.2 → p ∈ simpleRegion T k m m' S' r' a' := by
  have := Fintype.ofFinite ι
  have hR (i : ι) := (T i).radius_pos
  choose f hf hf1 hfr hf0 using fun i => exists_tubeCutoff he hr (hrT i)
  choose χ hχ hχ1 _ hχr hχ0 using fun i => exists_endCutoff he (T := T i)
    (mul_lt_mul_of_pos_right ha (hR i)) (mul_lt_of_lt_one_left (hR i) ha1) hS (.inl rfl)
  choose ξ hξ hξ1 _ hξr hξ0 using fun i => exists_endCutoff he (T := T i)
    (mul_lt_mul_of_pos_right ha (hR i)) (mul_lt_of_lt_one_left (hR i) ha1) hS (.inr rfl)
  -- the removed parts
  let c (n : ℕ) : ℝ := if 1 < n then 1 else 0
  have hc (n : ℕ) : 0 ≤ c n := by dsimp only [c]; split_ifs <;> norm_num
  let g (i : ι) (t : ℝ) (y : Y) : ℝ := c (k i) * f i y + c (m i) * ξ i t y + c (m' i) * χ i t y
  have hg (i : ι) : HasBoundedDerivs e (g i) := by
    let Φ (p : ℝ × ℝ × ℝ) : ℝ := c (k i) * p.1 + c (m i) * p.2.1 + c (m' i) * p.2.2
    exact ((hasBoundedDerivs_const he (hf i)).prodMk he ((hξ i).prodMk he (hχ i))).comp he (Φ := Φ)
      (by fun_prop)
  have h1 (i : ι) (y : Y) := mul_nonneg (hc (k i)) (hf1 i y).1
  have h2 (i : ι) (t : ℝ) (y : Y) := mul_nonneg (hc (m i)) (hξ1 i t y).1
  have h3 (i : ι) (t : ℝ) (y : Y) := mul_nonneg (hc (m' i)) (hχ1 i t y).1
  have h4 {n : ℕ} {x : ℝ} (hx : 1 < n → x = 0) : c n * x = 0 := by
    by_cases h : 1 < n
    · rw [hx h, mul_zero]
    · simp [c, h]
  let Φ (x : ι → ℝ) : ℝ := Real.smoothTransition (1 - ∑ i, x i)
  refine ⟨fun t y => Φ fun i => g i t y, (HasBoundedDerivs.pi he hg).comp he
    (Real.smoothTransition.contDiff.comp (by fun_prop)), fun t y =>
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun p hp => ?_,
    fun p hp i => ?_⟩
  · have h5 (i : ι) : g i p.1 p.2 = 0 := by
      obtain ⟨h5, h6, h7⟩ := hp i
      dsimp only [g]
      rw [h4 fun h => (hf0 i _ (h5 h)).self_of_nhds, h4 fun h => (hξ0 i p ?_).self_of_nhds,
        h4 fun h => (hχ0 i p ?_).self_of_nhds, add_zero, add_zero]
      · exact (lt_or_ge S p.1).elim (fun h' => .inr (h7 h h')) fun h' => .inl (by linarith)
      · exact (lt_or_ge p.1 (-S)).elim (fun h' => .inr (h6 h h')) fun h' => .inl (by linarith)
    simp [Φ, h5]
  · have h5 : g i p.1 p.2 < 1 := by
      by_contra h
      refine hp.ne' (Real.smoothTransition.zero_of_nonpos ?_)
      exact sub_nonpos.2 ((not_lt.1 h).trans (Finset.single_le_sum (f := fun i => g i p.1 p.2)
        (fun i _ => add_nonneg (add_nonneg (h1 i _) (h2 i _ _)) (h3 i _ _)) (Finset.mem_univ i)))
    specialize h1 i p.2
    specialize h2 i p.1 p.2
    specialize h3 i p.1 p.2
    dsimp only [g] at h5
    refine ⟨fun h hy => ?_, fun h ht hy => ?_, fun h ht hy => ?_⟩
    · rw [(hfr i _ hy).self_of_nhds, show c (k i) = 1 from if_pos h] at h5
      linarith
    · rw [(hξr i p (by linarith) hy).self_of_nhds, show c (m i) = 1 from if_pos h] at h5
      linarith
    · rw [(hχr i p (by linarith) hy).self_of_nhds, show c (m' i) = 1 from if_pos h] at h5
      linarith

end SeibergWitten.VortexSurface
