/-
Solutions have no other zeros outside the plug and near the short orbit.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.DiscMultiplicity
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OneLevel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OuterRoots
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PagePolynomials
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageTuple
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TubePages

/-!
# No other zeros

Let the zeros of solutions for one field of the plug tend over the pages to the points of a
holomorphic map to the symmetric product. If this map meets the basepoint as often as the numbers of
zeros at the short orbit at early and at late times say, then there are no other zeros outside the
plug and near the short orbit.

## Main results

* `SeibergWitten.HeegaardPlug.mem_image_of_eval_eq_zero`: the roots of a polynomial.
* `SeibergWitten.HeegaardPlug.HasFieldLimit.eventually_notMem_smallSet`: no other zeros.
-/

open Complex Filter FloerAnalysis HeegaardFloer Metric Set SymmetricProductSpace Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Multisets with the same number of elements are equal if they contain all elements but one
equally often. -/
theorem eq_of_forall_count_eq {α : Type*} [DecidableEq α] {s t : Multiset α}
    (h : Multiset.card s = Multiset.card t) {z : α} (hz : ∀ p ≠ z, s.count p = t.count p) :
    s = t := by
  wlog h1 : s.count z ≤ t.count z generalizing s t
  · exact (this h.symm (fun p hp => (hz p hp).symm) (le_of_not_ge h1)).symm
  refine Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.2 fun p => ?_) h.ge
  obtain rfl | hp := eq_or_ne p z
  exacts [h1, (hz p hp).le]

/-- **The roots of a polynomial** whose degree is at most the order at zero and the sum of the
orders at other numbers. -/
theorem mem_image_of_eval_eq_zero {p : Polynomial ℂ} (hp : p ≠ 0) {l : ℕ}
    (hl : Polynomial.X ^ l ∣ p) {ι : Type*} {Ω : Set ι} {e : ι → ℂ} (he : InjOn e Ω)
    (he0 : ∀ i, e i ≠ 0) {m : ι → ℕ} (hm : ∀ i ∈ Ω, m i ≤ p.rootMultiplicity (e i))
    (hd : p.natDegree ≤ l + ∑ᶠ i ∈ Ω, m i) :
    p.rootMultiplicity 0 = l ∧ ∀ Y, p.eval Y = 0 → Y ≠ 0 → Y ∈ e '' Ω := by
  classical
  have hmf : {i ∈ Ω | m i ≠ 0}.Finite := by
    refine Finite.of_finite_image (f := e) (p.roots.toFinset.finite_toSet.subset ?_)
      (he.mono fun i hi => hi.1)
    rintro _ ⟨i, ⟨hi, hi0⟩, rfl⟩
    have h1 : p.rootMultiplicity (e i) ≠ 0 := fun h1 => hi0 (Nat.le_zero.1 (h1 ▸ hm i hi))
    rw [← Polynomial.count_roots] at h1
    simpa using Multiset.count_ne_zero.1 h1
  have h1 : ∑ᶠ i ∈ Ω, m i ≤ ∑ Y ∈ hmf.toFinset.image e, p.rootMultiplicity Y := by
    rw [finsum_mem_eq_sum _ hmf, Finset.sum_image fun i hi j hj =>
      he (hmf.mem_toFinset.1 hi).1 (hmf.mem_toFinset.1 hj).1]
    exact Finset.sum_le_sum fun i hi => hm i (hmf.mem_toFinset.1 hi).1
  have h0 (Y) (hY : Y ∈ hmf.toFinset.image e) : Y ≠ 0 := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hY
    exact he0 i
  refine ⟨le_antisymm ?_ ?_, fun Y hY hY0 => by_contra fun h2 => ?_⟩
  · have h2 := sum_rootMultiplicity_le (e := id) hp (by
      simpa using p.pow_rootMultiplicity_dvd 0) (injOn_id _) h0
    dsimp only [id] at h2
    omega
  · rwa [Polynomial.le_rootMultiplicity_iff hp, Polynomial.C_0, sub_zero]
  · have h3 : Y ∉ hmf.toFinset.image e := fun h3 => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h3
      exact h2 ⟨i, (hmf.mem_toFinset.1 hi).1, rfl⟩
    have h4 := sum_rootMultiplicity_le (e := id) (s := insert Y (hmf.toFinset.image e)) hp hl
      (injOn_id _) fun Z hZ => by
        obtain rfl | hZ := Finset.mem_insert.1 hZ
        exacts [hY0, h0 Z hZ]
    rw [Finset.sum_insert h3] at h4
    have h5 := (Polynomial.rootMultiplicity_pos hp).2 hY
    dsimp only [id] at h4
    omega

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M}
  {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)}
  {T L : ℝ} [MeasurableSpace M] [BorelSpace M] [ConnectedSpace S]

open Classical in
/-- **No other zeros** outside the plug and near the short orbit: if the pages of the limit meet the
basepoint as often as the labels say, the limit consists of these pages and the short orbit. -/
theorem HasFieldLimit.eventually_notMem_smallSet (hD : IsPlugDiagram a b c T)
    {F : PlugField o ι a b c thin T L} {A : Set M} {ε D : ℝ} {P : PathSequence o} {N : ℂ → S → ℕ∞}
    {B E : ℂ → ℂ → ℕ∞} (hL : HasFieldLimit P F ε N B E) (h : IsFieldSequence F A ε D P)
    {U : ℂ → SymmetricProductSpace S g}
    (hU : ∀ ζ : ℂ, ζ.re ∈ Ioo ε (1 - ε) → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω U ζ ∧
      ∀ p ≠ c.symm 0, N ζ p = (points (U ζ)).count p) {s₀ : ℝ} (hε : ε ∈ Ioo 0 s₀)
    (hs₀ : s₀ < 1 / 8) (hUs : ∀ ζ : ℂ, ζ.re ∈ Ioo ε s₀ ∪ Ioo (1 - s₀) (1 - ε) →
      ∀ p ∈ points (U ζ), p ∉ c.symm '' closedBall 0 1) {x : Fin 2 → SymmetricProductSpace S g}
    (hx : ∀ i, x i ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {k : Fin 2 → ℕ}
    (hk : k 1 < T) {ε₁ R : ℝ} (hF : F.IsFine ε₁)
    (hn : ∀ s, ∀ᶠ n in atTop, (∀ t ∈ Ioo s (-R), IsNearLabel P F ε₁ (x 0) (k 0) n t) ∧
      ∀ t ∈ Ioo R s, IsNearLabel P F ε₁ (x 1) (k 1) n t) {m : ℂ → ℕ}
    (hm : ∀ ζ : ℂ, ζ.re ∈ Ioo ε (1 - ε) →
      MeetsPlaneAt (fun ζ p => ((points (U ζ)).count p : ℕ∞)) (ζ, c.symm 0) (m ζ))
    (hmk : k 1 ≤ k 0 + ∑ᶠ ζ ∈ {ζ : ℂ | ζ.re ∈ Ioo ε (1 - ε)}, m ζ) {p : ℝ × M}
    (hp : p.2 ∈ F.short.image (F.short.radius / 2) ∪
      F.back '' {q | q.2 ∈ Ioo (5 / 2) (T + 1 / 2)})
    (hpU : ∀ ζ : ℂ, ζ.re ∈ Ioo ε (1 - ε) → ∀ q ∈ points (U ζ), q ≠ c.symm 0 → F.pageMap (ζ, q) ≠ p)
    (hp0 : k 0 ≠ 0 → ∀ t, F.short (t, 0) ≠ p.2) :
    ∀ᶠ q in atTop ×ˢ 𝓝 p, q.2 ∉ P.smallSet q.1 := by
  have hT := hD.lt
  have hr := F.short.radius_pos
  have hε2 := hε.2.trans hs₀
  obtain ⟨δ, η, k₀, f, N', v, hf, hN', hm', -, hvN⟩ := hL.exists_polynomials hD h ⟨hε.1, hε2⟩ hF
    (hx 1) hk fun s => (hn s).mono fun n hn => hn.2
  have hR := hL.shift R
  have hBR (q : ℂ × ℂ) (hq : (q.2, 2 - q.1.re) ∈ F.back.source) :=
    And.intro ((h.isSteadyAt (h.backMap_notMem hq)).shift R)
      (And.intro (h.isBoxAt_backMap hq) (hR.back q hq))
  have hER (q : ℂ × ℂ) (hq : ‖q.2‖ < F.short.radius) :=
    And.intro ((h.isSteadyAt (h.tubeMap_notMem hq)).shift R)
      (And.intro (h.isBoxAt_tubeMap hq) (hR.short q hq))
  have hnR (s₁ : ℝ) : ∀ᶠ n in atTop, ∀ s ∈ Ioo 0 s₁,
      IsNearLabel (P.shift fun _ => R) F ε₁ (x 1) (k 1) n s :=
    (hn (s₁ + R)).mono fun n hn s hs =>
      isNearLabel_shift_iff.2 (hn.2 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hx1 (p) (hp : p ∈ points (x 1)) := mem_circleSet_of_mem_points (hx 1) hp
  obtain ⟨S₁, hlX, hE⟩ := hf.exists_early hT hF hx1 hBR hER hnR (R := -R - R) fun s hs =>
    (hn (s + R - 1)).mono fun n hn =>
      isNearLabel_shift_iff.2 (hn.1 _ ⟨by linarith, by linarith⟩)
  have hRI (ζ : ℂ) : ζ - R * I + R * I = ζ := sub_add_cancel _ _
  -- the orders of the roots are the multiplicities of the pages over the basepoint
  have hcount (ζ : ℂ) (hζ : ζ.re ∈ Ioo ε (1 - ε)) (p : S) :
      ((points (U (ζ + R * I))).count p : ℕ∞) = N' ζ p := by
    have h1 (p : S) (hp : p ≠ c.symm 0) : N' ζ p = (points (U (ζ + R * I))).count p :=
      (hN' ζ p hp).trans ((hU _ (by simpa using hζ)).2 p hp)
    have h2 : c.symm 1 ≠ c.symm 0 := fun h2 => one_ne_zero
      (c.symm.injOn (hD.closedBall_subset (by simp)) (hD.closedBall_subset (by simp)) h2)
    have h3 := hvN ζ hζ ⟨c.symm 1, (h1 _ h2).trans_ne (ENat.natCast_ne_top _)⟩
    have h4 : points (v ζ) = points (U (ζ + R * I)) := eq_of_forall_count_eq
      (by rw [card_points, card_points]) fun p hp => by exact_mod_cast (h3 p).trans (h1 p hp)
    rw [← h3, h4]
  have hle (ζ : ℂ) (hζ : ζ ∈ {ζ : ℂ | ζ.re ∈ Ioo ε (1 - ε)}) :
      m ζ ≤ (f 0).rootMultiplicity (exp (2 * π * (I * (2 - (ζ - R * I))) / T)) := by
    have hζ' : (ζ - R * I).re ∈ Ioo ε (1 - ε) := by simpa using hζ
    have h1 := hm ζ hζ
    rw [← hRI ζ] at h1
    obtain ⟨j, hj, -⟩ := (hm' _ hζ').exists_eq_add (h1.comp (h := fun σ => σ + R * I) (by fun_prop)
      (by simp) (.of_forall fun _ => rfl)) (nhdsWithin_le_nhds (by
        filter_upwards [(isOpen_Ioo.preimage continuous_re).mem_nhds hζ'] with σ hσ
        exact hcount σ hσ)) (ENat.natCast_ne_top _)
    rw [hRI] at hj
    omega
  have hb : (0 : ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  have him (ζ : ℂ) : (I * (2 - (ζ - R * I))).im = 2 - ζ.re := by simp
  obtain ⟨h00, hroot⟩ := mem_image_of_eval_eq_zero (hf.monic 0 hb).1.ne_zero (hlX 0 hb)
    (e := fun ζ => exp (2 * π * (I * (2 - (ζ - R * I))) / T)) (fun ζ hζ ζ' hζ' h1 => by
      have h2 (ζ : ℂ) (hζ : ζ ∈ {ζ : ℂ | ζ.re ∈ Ioo ε (1 - ε)}) :
          I * (2 - (ζ - R * I)) ∈ im ⁻¹' Ico 0 T := by
        rw [mem_preimage, him]
        constructor <;> linarith [hζ.1, hζ.2, hε.1]
      have h3 : I * (2 - (ζ - R * I)) = I * (2 - (ζ' - R * I)) :=
        injOn_exp_div (by linarith) (sub_zero T).le (h2 ζ hζ) (h2 ζ' hζ') h1
      simpa using h3) (fun ζ => exp_ne_zero _) hle (by rwa [(hf.monic 0 hb).2])
  have hroot' (Y : ℂ) (hY : (f 0).eval Y = 0) (hY0 : Y ≠ 0) :
      Y ∈ (fun σ : ℂ => exp (2 * π * σ / T)) '' (im ⁻¹' Ioo (1 + ε) (2 - ε)) := by
    obtain ⟨ζ, hζ, rfl⟩ := hroot Y hY hY0
    refine ⟨_, ?_, rfl⟩
    rw [mem_preimage, him]
    constructor <;> linarith [hζ.1, hζ.2]
  -- nothing outside the plug
  have hB0 (ζ : ℂ) (hζ : 2 - ζ.re ∈ Ioo (5 / 2) (T + 1 / 2)) (w : ℂ) : B (ζ + R * I) w = 0 := by
    refine (hf.eq_zero_or_eq_top hT hF hx1 hBR hER hnR hζ w).resolve_right
      (hf.ne_top hR.back hζ (fun h1 => ?_) w)
    obtain ⟨σ, hσ, h2⟩ := hroot' _ h1 (exp_ne_zero _)
    have h3 : (I * (2 - ζ)).im = 2 - ζ.re := by simp
    have h4 : σ = I * (2 - ζ) := injOn_exp_div (a := 1) (b := T + 1) (by linarith) (by linarith)
      ⟨by linarith [hσ.1, hε.1], by linarith [hσ.2, hε.1]⟩
      ⟨by rw [h3]; linarith [hζ.1], by rw [h3]; linarith [hζ.2]⟩ h2
    rw [mem_preimage, h4, h3] at hσ
    linarith [hσ.2, hζ.1, hε.1]
  have hnear (ζ : ℂ) : ∀ᶠ x in 𝓝 (ζ, (0 : ℂ)), x.2 ≠ 0 → E x.1 x.2 = 0 := by
    have h1 : Tendsto (fun x : ℂ × ℂ => (x.1 - R * I, x.2)) (𝓝 (ζ, 0)) (𝓝 (ζ - R * I, 0)) :=
      Continuous.tendsto (by fun_prop) _
    filter_upwards [h1.eventually (hf.eventually_short_eq_zero hT hBR hER
      (by linarith : 5 / 2 < T + 1 / 2) le_rfl le_rfl (fun σ hσ => hB0 _ (by simpa using hσ)) _)]
      with x hx
    simpa only [hRI] using hx
  -- points near the short orbit at late times
  have hT0 : (2 * π / T : ℂ) ≠ 0 := div_ne_zero
    (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) (ofReal_ne_zero.2 (by linarith))
  have hG : IsOpen ((fun σ : ℂ => exp (2 * π * σ / T)) '' (im ⁻¹' Ioo (1 + ε) (2 - ε))) := by
    have h1 := isOpenMap_exp.comp (Homeomorph.mulLeft₀ _ hT0).isOpenMap
    refine (funext fun σ => ?_ : _ = fun σ : ℂ => exp (2 * π * σ / T)) ▸
      h1 _ (isOpen_Ioo.preimage continuous_im)
    simp [mul_div_right_comm]
  obtain ⟨ρ, hρ, h2⟩ := eventually_nhds_iff_ball.1 (hf.eventually_forall_mem hlX h00 hG hroot')
  have h3 : Tendsto (fun s : ℝ => Real.exp (-(2 * π * s))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop Real.two_pi_pos)
  obtain ⟨S₂, hS₂⟩ := eventually_atTop.1
    ((h3.eventually_lt_const hρ).and (eventually_gt_atTop 0))
  refine hL.eventually_notMem_of_isolated h (Z := ∅) (fun q hq _ => ?_) (fun ζ hζ p hp hp0 => ?_)
    hε hUs hD (by simp) (fun ζ => ?_) (S₁ := max S₁ S₂ + |R|) (fun x hx hx0 hxr h0 => ?_)
    (k := k 0) (fun ζ => ?_) hp (notMem_empty p) hpU hp0
  · rw [← hRI q.1]
    exact hB0 _ (by simpa using hq) _
  · rw [(hU ζ hζ).2 p hp0, Multiset.count_eq_zero_of_notMem hp, Nat.cast_zero]
  · filter_upwards [hnear ζ] with x hx hx0 h0 using absurd (hx hx0) h0
  · obtain ⟨ξ, w⟩ := x
    obtain ⟨Z, rfl⟩ : ∃ Z : ℂ, ξ = I * (Z + R) :=
      ⟨-I * ξ - R, by linear_combination ξ * I_mul_I⟩
    have h4 : I * (Z + R) = I * Z + R * I := by ring
    have h5 : (I * (Z + R)).im = Z.re + R := by simp
    dsimp only at hx hx0 hxr h0 ⊢
    rw [h5] at hx
    obtain ⟨h6, h7⟩ := max_lt_iff.1 (by linarith [abs_add_le Z.re R] : max S₁ S₂ < |Z.re|)
    rw [h4] at h0
    obtain h8 | h8 := lt_or_ge Z.re 0
    · rw [abs_of_neg h8] at h6
      exact (h0 ((hE Z _ (by linarith) hxr.le).trans (if_neg hx0))).elim
    rw [abs_of_nonneg h8] at h7
    obtain ⟨h9, h10⟩ := hS₂ _ h7.le
    rw [hf.short_eq Z _ h10 hxr] at h0
    have h11 := apply_eq_zero_of_analyticOrderAt_ne_zero h0
    obtain ⟨σ, hσ, h12⟩ := h2 (exp (-(2 * π * Z))) (by
      rwa [mem_ball_zero_iff, norm_exp, neg_re, ← ofReal_ofNat, ← ofReal_mul, re_ofReal_mul]) _ h11
      (div_ne_zero (mul_ne_zero (exp_ne_zero _) hx0) hf.ne_zero)
    obtain ⟨p, hp, h13⟩ := F.exists_mem_source_pageMap_eq hT (y := F.tubeMap (I * Z, w))
      (σ := σ) ⟨by linarith [hσ.1, hε.1], by linarith [hσ.2, hε.1]⟩ (by
        have h13 := hf.winding_tubeMap Z w (hxr.trans (half_lt_self hr))
        simpa [F.tubeMap_eq] using h13.trans h12.symm)
    have h14 : (F.tubeMap (I * (Z + R), w)).2 = (F.tubeMap (I * Z, w)).2 := by
      simp [F.tubeMap_eq]
    have h15 : 2 - (2 + I * σ).re = σ.im := by simp
    rw [mem_preimage, ← h15] at hσ
    rw [← h15] at hp
    rw [h14, ← h13]
    exact .inr ⟨(p, 2 - (2 + I * σ).re), ⟨(F.mem_page_source.1 hp).1, hσ⟩, rfl⟩
  · have h1 := hE (-S₁ - 1 : ℝ) 0 (by simp) (by simpa using (half_pos hr).le)
    rw [if_pos rfl] at h1
    rw [← h1]
    refine IsLocallyConstant.apply_eq_of_preconnectedSpace (f := fun ζ => E ζ 0)
      ((IsLocallyConstant.iff_eventually_eq _).2 fun ζ => ?_) _ _
    exact (hL.short (ζ, 0) (by simpa using hr)).isSheetCurveAt.eventually_eq (hnear ζ)

end SeibergWitten.HeegaardPlug
