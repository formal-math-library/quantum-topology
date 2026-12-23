/-
The linearised equation along the surface of a disc for late and for early times.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndChart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndSheets
import Canon.Lemmas.SeibergWitten.HeegaardPlug.InvertibleParts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortLines
import Canon.Lemmas.SeibergWitten.VortexSurface.HalfStrip

/-!
# The ends of the surface of a disc

For late and for early times each sheet of a holomorphic disc is a strip between two edges. Behind
the edges there are walls with barriers. So the linearised equation and its adjoint can be solved
along the ends of the surface of the disc.

## Main results

* `SeibergWitten.HeegaardPlug.IsDiscPlan.exists_isSolvableOn_sheet`: one sheet.
* `SeibergWitten.HeegaardPlug.IsDiscPlan.exists_isSolvableOn_end`: the whole end.
-/

open Complex HeegaardFloer Manifold Metric SeibergWitten.DiscSurface SeibergWitten.VortexSurface Set
open SymmetricProductSpace Topology
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {X : Fin g ⊕ Fin g → ℂ → ℂ}

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannSurface S]
  [Nonempty S] in
/-- The coordinates in the collars are given up to multiples of `w`. -/
private theorem collar_eq_iff {A : Set M} {μ B : ℝ} (N : AlignedField F A H P ν ε δ μ B)
    (hμ : 0 < μ) (hd : 0 ≤ d) (j : Fin g ⊕ Fin g) (z z' : ℂ) (hz : |z.im| < δ) (hz' : |z'.im| < δ) :
    P j z = P j z' ↔ ∃ n : ℤ, z' = z + n * w := by
  have hδ : 0 < δ := (abs_nonneg _).trans_lt hz
  have hδ0 : (0 : ℝ) ∈ Ioo (-δ) (μ / 16) := ⟨by linarith, by positivity⟩
  have h0 : 0 < N.delay j := (by positivity : 0 < μ * (d + 2)).trans (N.lt_delay j)
  have h1 (z : ℂ) (hz : |z.im| < δ) : (z, (0 : ℝ)) ∈ lineDomain δ μ (-δ) (N.delay j) :=
    ⟨⟨by simpa using hδ, h0⟩, by simpa using hz⟩
  have h2 := (N.isLineStrip j).eq_iff (z, 0) (z', 0) (h1 z hz) (h1 z' hz')
  rw [N.line_eq_page j z 0 hz hδ0, N.line_eq_page j z' 0 hz' hδ0] at h2
  refine ⟨fun h => ?_, fun ⟨n, hn⟩ => ?_⟩
  · obtain ⟨n, hn⟩ := h2.1 (by rw [h])
    exact ⟨n, congrArg Prod.fst hn⟩
  · have h3 := F.page.injOn (N.page_mem j z 0 hz hδ0) (N.page_mem j z' 0 hz' hδ0)
      (h2.2 ⟨n, by rw [hn]⟩)
    exact congrArg Prod.fst h3

/-- **One sheet at an end**: for late and for early times the linearised equation can be solved
along each sheet of a disc, between the barriers behind its two edges. -/
theorem IsDiscPlan.exists_isSolvableOn_sheet {m : ℕ} (G : Fin m → ℂ × ℂ → ℂ × S)
    (f : Fin m → ℂ → ℂ) (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X) {i j : Fin g} {p : ℂ → S}
    {y₁ y₂ R₀ ς : ℝ} (hς : ς = 1 ∨ ς = -1)
    (hp : ∀ ζ : ℂ, ζ.re ∈ Ioo 0 1 → R₀ < ς * ζ.im →
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω p ζ ∧ p ζ ∈ points (q ζ))
    (hpX : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ → R₀ < ς * z.im →
      p ⟨1 - z.re, z.im⟩ = P (.inl i) (X (.inl i) z) ∧ p z = P (.inr j) (X (.inr j) z))
    (hpx : P (.inl i) y₁ = P (.inr j) y₂ ∧ ∀ U ∈ 𝓝 (P (.inl i) y₁), ∃ R : ℝ, ∀ ζ : ℂ,
      ζ.re ∈ Ioo 0 1 → R < ς * ζ.im → p ζ ∈ U) {δ' : ℝ} (hδ' : 0 < δ') :
    ∃ K' R₁ t : ℝ, 0 < t ∧ ∀ D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t, ∃ E : Set (ℝ × M),
      D.IsInvertibleOn G f E K' δ' ∧
      (∀ ζ : ℂ, ζ.re ∈ Ioo 0 1 → R₁ < ς * ζ.im →
        ε - D.μ + (1 - 2 * ε + 2 * D.μ) * ζ.re ∈ Ioo ε (1 - ε) →
          F.pageMap (narrowPoint ε D.μ (ζ, p ζ)) ∈ E) ∧
      ∀ s : ℝ, R₁ < ς * s → ∀ k ∈ ({.inl i, .inr j} : Set (Fin g ⊕ Fin g)),
        (∀ t' ∈ Ico 0 (D.field.delay k), (s, D.field.line k (D.curve k (s, t'), t')) ∈ E) ∧
        ∀ r ∈ Ioc b₁ (H.radius 0), (s, D.field.handle k (spacePoint (r, 0))) ∈ E := by
  by_cases hPw : ∀ j, ∀ z z' : ℂ, |z.im| < δ → |z'.im| < δ →
      (P j z = P j z' ↔ ∃ n : ℤ, z' = z + n * w)
  swap
  · exact ⟨0, 0, 1, one_pos, fun D => absurd
      (collar_eq_iff D.field D.pos (zero_le_two.trans h.two_lt.le)) hPw⟩
  have hl := h.nine_le
  have ha := h.add_le
  obtain ⟨K', α₀, p', hK', hp', h1⟩ := exists_endChart F h.circumference_pos h.two_lt h.one_le_bound
    h.exponent_pos h.edge_mem_Ioc.1 h.edge_mem_Ioc.2 h.edge_le H h.one_le (by linarith) h.lt
    (by linarith [h.add_le_tubeLength]) h.speed_eq
    (fun t ht => h.rate_eq t ⟨ht.1, by linarith [ht.2]⟩) h.collar hPw h.isSqueeze h.mem_Ioc
    (fun x hx ht => (h.isProductAt x hx ht).1) h.contDiffOn
    (fun j z hz => ⟨(h.norm_le j z hz).1, (h.norm_le j z hz).2.2⟩)
    (fun j z hz => (h.mem_points_iff j z hz _).2 ⟨j, rfl, rfl⟩) hς hp hpX hpx
    (h.linearIndependent i j y₁ y₂ hpx.1)
  obtain ⟨κ', hκ', C, L', α, r₀, hα, hr₀, h2⟩ :=
    exists_isSolvablePart_of_halfStrip (Y := M) hK' (norm_pos_iff.2 (sub_ne_zero.2 hp'.symm)) hδ'
  obtain ⟨R, μ₀, hμ₀, h1⟩ := h1 κ' hκ'
  have hα0 : 0 < α + |α₀| + 1 := by positivity
  set t := min (min μ₀ (r₀ / 4)) (min 1 (α + |α₀| + 1)⁻¹)
  have ht : 0 < t := lt_min (lt_min hμ₀ (by positivity)) (lt_min one_pos (inv_pos.2 hα0))
  refine ⟨C, max (R + L') (max R 0), t, ht, fun D => ?_⟩
  have hμ := D.pos
  have hμ1 : D.μ ≤ μ₀ := D.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hμ2 : 4 * D.μ ≤ r₀ := by linarith [D.le.trans ((min_le_left _ _).trans (min_le_right _ _))]
  have ht1 : t ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hS := D.isDiscSection.isCurveSetting
  obtain ⟨F₁, E, B₁, m', c', A₁, A₁', Q, x₀, x₁, x₂, x₃, hF, hA, hb, hpage, hline, haxis,
    hmem⟩ := h1 hμ hμ1 D.isRaised D.radius_le D.page_notMem D.isDiscSection.isGuided
      D.isDiscSection.curve_eq hS.dotProduct_self D.isDiscSection.eventually_field_eq
  have hbar : α + α₀ ≤ ∫ x in a₁..b₁, D.handle.rate x := by
    refine le_trans ?_ D.inv_le_integral
    have h3 := (le_inv_comm₀ ht hα0).1 ((min_le_right _ _).trans (min_le_right _ _))
    linarith [le_abs_self α₀]
  obtain ⟨hb, hb'⟩ := hb α hα hbar
  set c₁ : ℝ := 1 - 2 * ε with hc₁
  have hc0 : 0 < c₁ := by linarith [h.mem_Ioc.2]
  have hc1 : c₁ ≤ 1 := by linarith [h.mem_Ioc.1]
  -- the map of the chart, with the right times outside the strip, too
  set F₂ : ℂ → ℝ × M := fun z => (c₁ * z.im, (F₁ z).2)
  have hF₂ {z : ℂ} (hz : R < ς * z.im) (hz' : z.re ∈ Ioo (x₁ - 8 * D.μ) (1 - x₂ + 8 * D.μ)) :
      F₂ z = F₁ z := Prod.ext (hmem z hz hz').1.symm rfl
  have h8 : 8 * D.μ = 2 * (4 * D.μ) := by ring
  rw [h8] at hF
  obtain ⟨hE, hE'⟩ := h2 hS D.isClosed_region D.region_subset hς (by positivity) hμ2 hA le_rfl hb
    hb' (hF.congr (F' := F₂) fun z hz => ⟨hF₂ hz.1 (h8 ▸ hz.2), rfl, rfl, rfl, rfl⟩)
    (fun z _ => by
      show |z.im| ≤ 2 * |c₁ * z.im| + 1
      rw [abs_mul, abs_of_pos hc0]
      nlinarith [abs_nonneg z.im, h.mem_Ioc.2])
    (fun z hz hz' => by
      rw [← h8] at hz'
      obtain ⟨-, h3, h4, h5⟩ := hmem z hz hz'
      rw [hF₂ hz hz']
      have h6 := D.mem_region _ h3 h5 (ht1.trans_eq h4.symm)
      exact ⟨h6, (D.isDiscSection.eq_zero_iff _ (D.region_subset h6)
        (norm_ne_zero_iff.1 (h4 ▸ one_ne_zero))).2 h3⟩)
  set V : Set ℂ := {z | R + L' < ς * z.im ∧ z.re ∈ Ioo x₀ (1 - x₃)}
  -- late points of the strip
  have hV (x y : ℝ) (hy : max (R + L') (max R 0) < ς * y) {k : ℝ} (hk : 1 ≤ k)
      (hx : x ∈ Ioo x₀ (1 - x₃)) : R < ς * (k * y) ∧ F₁ ⟨x, k * y⟩ ∈ F₂ '' V := by
    have h3 : 0 < ς * y := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hy
    have h4 : ς * y ≤ ς * (k * y) := by nlinarith
    have h5 : R < ς * (k * y) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (hy.trans_le h4)
    refine ⟨h5, ⟨x, k * y⟩, ⟨(le_max_left _ _).trans_lt (hy.trans_le h4), hx⟩, hF₂ h5 ⟨?_, ?_⟩⟩
    · show x₁ - 8 * D.μ < x
      linarith [hx.1, hb.le]
    · show x < 1 - x₂ + 8 * D.μ
      linarith [hx.2, hb'.le]
  refine ⟨F₂ '' V, ⟨hE, fun _ s hs => hE' fun i => (hs i).isTestField.1.continuous⟩,
    fun ζ hζ hζR hζε => ?_, fun s hs k hk => ?_⟩
  · have h3 : 1 ≤ (c₁ + 2 * D.μ) / c₁ := (one_le_div hc0).2 (by linarith)
    have h4 : ((c₁ + 2 * D.μ) * ζ.re - D.μ) / c₁ ∈ Ioo 0 1 :=
      ⟨div_pos (by linarith [hζε.1]) hc0, (div_lt_one hc0).2 (by linarith [hζε.2])⟩
    obtain ⟨h5, h6⟩ := hV _ ζ.im hζR h3 ⟨hb.nonpos.trans_lt h4.1, by linarith [h4.2, hb'.nonpos]⟩
    rw [hpage _ (Ioo_subset_Icc_self h4) h5] at h6
    have h7 : (c₁ : ℂ) * ⟨((c₁ + 2 * D.μ) * ζ.re - D.μ) / c₁, (c₁ + 2 * D.μ) / c₁ * ζ.im⟩ =
        (c₁ + 2 * D.μ : ℝ) * ζ - D.μ := by
      apply Complex.ext
      · simp only [re_ofReal_mul, sub_re, ofReal_re]
        field_simp
      · simp only [im_ofReal_mul, sub_im, ofReal_im, sub_zero]
        field_simp
    have h8 : ((c₁ + 2 * D.μ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
    rw [h7, sub_add_cancel, mul_div_cancel_left₀ _ h8] at h6
    have h9 : narrowPoint ε D.μ (ζ, p ζ) = (ε + ((c₁ + 2 * D.μ : ℝ) * ζ - D.μ), p ζ) := by
      refine Prod.ext ?_ rfl
      show ((ε - D.μ : ℝ) : ℂ) + (1 - 2 * ε + 2 * D.μ : ℝ) * ζ = _
      push_cast [hc₁]
      ring
    rwa [h9]
  · have h3 : 1 ≤ c₁⁻¹ := (one_le_inv₀ hc0).2 hc1
    have h4 : R < ς * s := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hs
    have h5 (x : ℝ) (z : ℂ) (hx : z.re = x) (hz : z.im = s / c₁) (hx' : x ∈ Ioo x₀ (1 - x₃)) :
        F₁ z ∈ F₂ '' V := by
      have h6 : z = ⟨x, c₁⁻¹ * s⟩ := Complex.ext hx (hz.trans (div_eq_inv_mul s c₁))
      exact h6 ▸ (hV x s hs h3 hx').2
    rcases hk with rfl | rfl
    · refine ⟨fun t' ht' => ?_, fun r hr => ?_⟩
      · obtain ⟨h6, h7⟩ := (hline s h4).1 t' ht'
        rw [← h7]
        refine h5 (1 + t' / c₁) _ ?_ ?_ ⟨?_, ?_⟩
        · simp
        · simp
        · have := div_nonneg ht'.1 hc0.le
          linarith [hb.nonpos]
        · rw [neg_div] at h6
          linarith
      · obtain ⟨x, hx, h7⟩ := (haxis s h4 r hr).1
        rw [← h7]
        refine h5 (1 - x) _ ?_ ?_ ⟨by linarith [hx.2, hb.nonpos], by linarith [hx.1]⟩
        · simp
        · simp
    · refine ⟨fun t' ht' => ?_, fun r hr => ?_⟩
      · obtain ⟨h6, h7⟩ := (hline s h4).2 t' ht'
        rw [← h7]
        refine h5 (-t' / c₁) _ ?_ ?_ ⟨h6, ?_⟩
        · simp
        · simp
        · have := div_nonneg ht'.1 hc0.le
          rw [neg_div]
          linarith [hb'.nonpos]
      · obtain ⟨x, hx, h7⟩ := (haxis s h4 r hr).2
        rw [← h7]
        refine h5 x _ ?_ ?_ ⟨hx.1, by linarith [hx.2, hb'.nonpos]⟩
        · simp
        · simp

/-- **The ends**: for late and for early times the linearised equation can be solved along the
surface of a disc, up to the barriers. -/
theorem IsDiscPlan.exists_isSolvableOn_end {m : ℕ} (G : Fin m → ℂ × ℂ → ℂ × S) (f : Fin m → ℂ → ℂ)
    (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X) {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {δ' : ℝ}
    (hδ' : 0 < δ') : ∃ K' R₁ t : ℝ, 0 < t ∧
      ∀ D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t, ∃ E : Set (ℝ × M),
        D.IsInvertibleOn G f E K' δ' ∧ ∀ p ∈ D.surface, R₁ < ς * p.1 → 1 ≤ ‖F.winding p.2‖ →
          (∀ i, p.2 ∉ D.field.handle i '' closedBall 0 b₁) → p ∈ E := by
  have hT : 0 < T := F.long_period ▸ F.long.period_pos
  obtain ⟨R₀, π, p, y₁, y₂, hp, hpX, hπ, hpx⟩ := h.exists_sheets hς
  have key (i : Fin g) := h.exists_isSolvableOn_sheet G f (i := i) (j := π i) hς
    (fun ζ hζ hR => (hp ζ hζ hR).1 i) (hpX i) (hpx i) (δ' := δ' / (g + 1)) (by positivity)
  choose K' R' t' ht' key using key
  obtain ⟨Hm, hHm, -⟩ := F.exists_height_le hT
  obtain ⟨R, hR⟩ := (finite_range R').bddAbove
  obtain ⟨t₀, ht₀, hti⟩ : ∃ t₀ > 0, ∀ i, t₀ ≤ t' i := by
    rcases isEmpty_or_nonempty (Fin g) with _ | _
    · exact ⟨1, one_pos, isEmptyElim⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min t'
      exact ⟨t' i, ht' i, hi⟩
  have hℓ := h.edge_mem_Ioc.1
  have hε := h.mem_Ioc.1
  refine ⟨∑ i, |K' i|, max (max R R₀) 0 + |Hm|, min t₀ (min ε (ℓ / 4)), by positivity,
    fun D => ?_⟩
  have hμ := D.pos
  have hμε : D.μ ≤ ε := D.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμℓ : D.μ ≤ ℓ / 4 := D.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hti' (i : Fin g) : min t₀ (min ε (ℓ / 4)) ≤ t' i := (min_le_left _ _).trans (hti i)
  choose E hE hE1 hE2 using fun i => key i (D.ofLE (hti' i))
  have hline (s : ℝ) (hs : max (max R R₀) 0 < ς * s) (k : Fin g ⊕ Fin g) :
      (∀ t' ∈ Ico 0 (D.field.delay k),
        (s, D.field.line k (D.curve k (s, t'), t')) ∈ ⋃ i, E i) ∧
      ∀ r ∈ Ioc b₁ (H.radius 0), (s, D.field.handle k (spacePoint (r, 0))) ∈ ⋃ i, E i := by
    have hs' (i : Fin g) : R' i < ς * s :=
      ((hR ⟨i, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))).trans_lt hs
    rcases k with i | j
    · exact ⟨fun t' ht' => mem_iUnion.2 ⟨i, (hE2 i s (hs' i) _ (.inl rfl)).1 t' ht'⟩,
        fun r hr => mem_iUnion.2 ⟨i, (hE2 i s (hs' i) _ (.inl rfl)).2 r hr⟩⟩
    · obtain ⟨i, rfl⟩ := hπ.2 j
      exact ⟨fun t' ht' => mem_iUnion.2 ⟨i, (hE2 i s (hs' i) _ (.inr rfl)).1 t' ht'⟩,
        fun r hr => mem_iUnion.2 ⟨i, (hE2 i s (hs' i) _ (.inr rfl)).2 r hr⟩⟩
  refine ⟨⋃ i, E i, ?_, ?_⟩
  · refine .of_ofLE le_rfl (DiscSetting.IsInvertibleOn.iUnion (K' := fun i => |K' i|)
      (δ' := fun _ => δ' / (g + 1)) (fun i => ⟨abs_nonneg _, by positivity⟩) fun i =>
        (hE i).of_ofLE (hti' i) le_rfl (abs_of_pos (by positivity)).le) ?_ ?_
    · exact (abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)).le
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        abs_of_nonneg (by positivity), mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
      gcongr
      linarith
  rintro ⟨s, y⟩ hs hsR hw hb
  replace hsR : max (max R R₀) 0 + |Hm| < ς * s := hsR
  have hsR' : max (max R R₀) 0 < ς * s := by linarith [abs_nonneg Hm]
  rcases hs with (⟨ζ, hζ, p', hp', hpc, hx⟩ | ⟨k, t', ht', hx⟩) | ⟨k, r, hr, hx⟩
  · obtain ⟨hs1, hy⟩ : ζ.im - F.height p' = s ∧ F.page (p', 2 - ζ.re) = y := Prod.ext_iff.1 hx
    have hq' : (p', 2 - ζ.re) ∈ F.page.source :=
      F.mem_page_source_of_mem_Ioo hpc ⟨by linarith [hζ.2], by linarith [hζ.1]⟩
    have h1 : 0 ≤ F.height p' := by
      have h1 : 1 ≤ ‖F.winding y‖ := hw
      rw [← hy, F.winding_page _ hq', norm_exp_time, Real.one_le_exp_iff] at h1
      exact (mul_nonneg_iff_of_pos_left (by positivity)).1 h1
    have h2 : |F.height p'| ≤ |Hm| := by
      rw [abs_of_nonneg h1]
      exact (hHm _ hq').trans (le_abs_self _)
    have h3 : max (max R R₀) 0 < ς * ζ.im := by
      have h3 : |ς * F.height p'| = |F.height p'| := by rcases hς with rfl | rfl <;> simp
      have h4 : ς * ζ.im = ς * s + ς * F.height p' := by
        rw [← hs1]
        ring
      linarith [neg_abs_le (ς * F.height p')]
    set c₁ : ℝ := 1 - 2 * ε + 2 * D.μ
    have hc0 : 0 < c₁ := by linarith [h.mem_Ioc.2]
    have hc1 : c₁ ≤ 1 := by linarith
    set ζ' : ℂ := (ζ - (ε - D.μ : ℝ)) / (c₁ : ℝ) with hζ'
    have hre : ζ'.re = (ζ.re - (ε - D.μ)) / c₁ := by simp [hζ']
    have him : ζ'.im = ζ.im / c₁ := by simp [hζ']
    have h4 : ζ'.re ∈ Ioo 0 1 := by
      rw [hre]
      exact ⟨div_pos (by linarith [hζ.1]) hc0, (div_lt_one hc0).2 (by linarith [hζ.2])⟩
    have h5 : max (max R R₀) 0 < ς * ζ'.im := by
      rw [him, mul_div_assoc']
      exact h3.trans_le (le_div_self ((le_max_right _ _).trans h3.le) hc0 hc1)
    obtain ⟨i, hi⟩ := (hp ζ' h4 (((le_max_right _ _).trans (le_max_left _ _)).trans_lt h5)).2 p' hp'
    by_cases h6 : ζ.re ∈ Ioo ε (1 - ε)
    · have h7 := hE1 i ζ' h4 (((hR ⟨i, rfl⟩).trans ((le_max_left _ _).trans
        (le_max_left _ _))).trans_lt h5) (by
          show ε - D.μ + c₁ * ζ'.re ∈ Ioo ε (1 - ε)
          rwa [hre, mul_div_cancel₀ _ hc0.ne', add_sub_cancel])
      have h8 : narrowPoint ε D.μ (ζ', p i ζ') = (ζ, p') := by
        refine Prod.ext ?_ hi
        show ((ε - D.μ : ℝ) : ℂ) + (c₁ : ℝ) * ζ' = ζ
        rw [hζ', mul_div_cancel₀ _ (ofReal_ne_zero.2 hc0.ne'), add_sub_cancel]
      exact mem_iUnion.2 ⟨i, (congrArg F.pageMap h8).trans hx ▸ h7⟩
    · obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin g ⊕ Fin g, ζ.re = 1 / 2 + zeroSign k₀ * (1 / 2 - ε) := by
        rcases hζ.1.eq_or_lt with h7 | h7
        · exact ⟨.inr i, by rw [← h7]; simp [zeroSign]⟩
        · have h8 : ζ.re = 1 - ε := hζ.2.antisymm (not_lt.1 fun h8 => h6 ⟨h7, h8⟩)
          exact ⟨.inl i, by rw [h8]; simp [zeroSign]; ring⟩
      have h7 : (⟨1 / 2 + zeroSign k₀ * (1 / 2 - ε + 0), ζ.im⟩ : ℂ) = ζ :=
        Complex.ext (by rw [add_zero, hk₀]) rfl
      have h8 := D.isDiscSection.isGuided.points_eq k₀ ζ.im 0 ⟨by linarith, le_rfl⟩ p'
      rw [h7] at h8
      obtain ⟨k, hk, rfl⟩ := h8.1 hp'
      have h9 : ((D.μ - (0 : ℝ) + ζ.im * I) / (c₁ : ℝ) : ℂ).re = D.μ / c₁ := by simp
      have h10 : |(D.curve k (ζ.im, 0)).im| < δ := by
        rw [D.isDiscSection.curve_eq k ζ.im 0 ⟨by linarith, le_rfl⟩]
        refine (h.norm_le k _ ?_).1.trans_lt (half_lt_self (hℓ.trans_le h.edge_le))
        exact h9 ▸ ⟨by positivity, (div_lt_iff₀ hc0).2 (by nlinarith [h.mem_Ioc.2])⟩
      have h11 : (0 : ℝ) < D.field.delay k :=
        (mul_pos hμ (by linarith [h.two_lt])).trans (D.field.lt_delay k)
      have h12 := (hline s hsR' k).1 0 ⟨le_rfl, h11⟩
      rw [D.field.height_eq_zero k _ h10, sub_zero] at hs1
      have h13 := D.field.line_eq_page k _ 0 h10
        ⟨neg_neg_of_pos (hℓ.trans_le h.edge_le), by positivity⟩
      have h14 : 3 / 2 - zeroSign k₀ * (1 / 2 - ε + 0) = 2 - ζ.re := by linarith
      rw [hk, h14, hy, hs1] at h13
      rwa [h13] at h12
  · exact (congrArg (fun x => (s, x) ∈ ⋃ i, E i) hx).mp ((hline s hsR' k).1 t' ht')
  · refine (congrArg (fun x => (s, x) ∈ ⋃ i, E i) hx).mp ((hline s hsR' k).2 r ⟨?_, ?_⟩)
    · by_contra h1
      refine hb k ⟨spacePoint (r, 0), ?_, hx⟩
      rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) (hr.1.trans (not_lt.1 h1)),
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simpa [spacePoint] using pow_le_pow_left₀ hr.1 (not_lt.1 h1) 2
    · exact hr.2.trans_eq (congrFun D.isRaised.radius_eq 0)

end SeibergWitten.HeegaardPlug
