/-
The chart of a level about the thickened square of a handle slide.
-/
import Canon.Lemmas.Links5.Proofs.Cerf.PlanarCore
import Canon.Lemmas.Links5.Proofs.Cerf.TubeChart

/-!
# The chart about a thickened square

A thickened square in a regular level, two opposite sides of which run over parallels of the cores
of two tubes, is part of a chart of the level in which the planes of the two sides consist of
parallels.

## Main results

* `Links5.Cerf.exists_edge_coordinates`: one of the sides.
* `Links5.Cerf.exists_square_chart`: the chart.
-/

open Set Filter Function Metric Manifold HandleCalculus.Cerf
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {h : M → ℝ} {m : ℕ} {T : Fin m → ℝ × ℂ → M}

/-- **The side of a thickened square is moved to the parallels of a tube.**  Where the side runs
over parallels already, nothing moves. -/
theorem exists_edge_coordinates (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) (hT : IsTubeSystem {x | h x = 0} T)
    (i : Fin m) {B : ℝ × ℝ × ℝ → M} {O : Set (ℝ × ℝ × ℝ)} (hB : IsLevelChart h B O) {s₀ : ℝ}
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {K : Set (ℝ × ℝ)} (hO : ∀ x ∈ K, (x.1, s₀, x.2) ∈ O)
    (hedge : ∀ x ∈ K, ∃ t : ℝ, B (x.1, s₀, x.2) = T i (t, g x.1)) :
    ∃ φ : ℝ × ℝ → ℝ × ℝ × ℝ, (∀ x ∈ K, φ x = (x.1, s₀, x.2)) ∧
      ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ φ y ∧ φ y ∈ O ∧ ∃ t : ℝ, B (φ y) = T i (t, g y.1) := by
  let P : ℝ × ℝ → ℝ × ℝ × ℝ → Prop := fun x z => z ∈ O ∧ ∃ (t : ℝ) (w : ℂ),
    B z = T i (t, g x.1) ∧ B (x.1, s₀, x.2) = T i (t, w)
  have huniq : ∀ x z z', P x z → P x z' → z = z' := by
    rintro x z z' ⟨hz, t, w, e, e'⟩ ⟨hz', t', w', e1, e1'⟩
    obtain ⟨-, -, k, hk⟩ := hT.injective i i t t' w w' (e'.symm.trans e1')
    refine hB.injOn hz hz' (e.trans (Eq.trans ?_ e1.symm))
    have hper : Periodic (fun t => T i (t, g x.1)) (2 * π) := fun t => hT.periodic i t _
    rw [show t = t' + k * (2 * π) by linarith]
    exact hper.int_mul k t'
  let φ : ℝ × ℝ → ℝ × ℝ × ℝ := fun x => Classical.epsilon (P x)
  have hφ : ∀ x z, P x z → φ x = z := fun x z hz =>
    huniq x _ _ (Classical.epsilon_spec (p := P x) ⟨z, hz⟩) hz
  refine ⟨φ, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨t, ht⟩ := hedge x hx
    exact hφ x _ ⟨hO x hx, t, g x.1, ht, ht⟩
  · obtain ⟨t, ht⟩ := hedge x hx
    have hι : ContDiff ℝ ∞ fun y : ℝ × ℝ => ((y.1, s₀, y.2) : ℝ × ℝ × ℝ) :=
      contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
    have h1 : ∀ᶠ y : ℝ × ℝ in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 4) ∞
        (fun y : ℝ × ℝ => B (y.1, s₀, y.2)) y ∧ h (B (y.1, s₀, y.2)) = 0 := by
      filter_upwards [hι.continuous.continuousAt.eventually (hB.eventually (hO x hx))] with y hy
      exact ⟨hy.1.comp y hι.contMDiff.contMDiffAt, hy.2⟩
    obtain ⟨c, hc0, hc⟩ := (isLevelChart_tube hT i t).exists_coord hh hreg finrank_real_prod_complex
      (q := (t, (g x.1 : ℂ))) (by simp [Real.pi_pos]) h1 ht
    have h2 : ∀ᶠ y : ℝ × ℝ in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 4) ∞
        (fun y : ℝ × ℝ => T i ((c y).1, g y.1)) y ∧ h (T i ((c y).1, g y.1)) = 0 := by
      filter_upwards [hc] with y hy
      have h3 : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => ((c y).1, ((g y.1 : ℝ) : ℂ))) y :=
        hy.1.fst.prodMk (Complex.ofRealCLM.contDiff.comp (hg.comp contDiff_fst)).contDiffAt
      exact ⟨(contMDiff_prod_iff.1 (hT.contMDiff i)).contMDiffAt.comp y h3.contMDiffAt, hT.mem i _⟩
    obtain ⟨c', hc0', hc'⟩ := hB.exists_coord hh hreg (by simp) (hO x hx) h2 (by rw [hc0, ht])
    have h4 : ∀ᶠ y in 𝓝 x, φ y = c' y := by
      filter_upwards [hc, hc'] with y hy hy'
      exact hφ y _ ⟨hy'.2.1, (c y).1, (c y).2, hy'.2.2, hy.2.2.symm⟩
    filter_upwards [h4.eventually_nhds, hc'] with y hy hy'
    rw [hy.self_of_nhds]
    exact ⟨hy'.1.congr_of_eventuallyEq hy, hy'.2.1, _, hy'.2.2⟩

/-- What holds near the closed unit square at the depth `u₀` holds in some box about it. -/
theorem exists_squareBox {P : ℝ × ℝ × ℝ → Prop} {u₀ : ℝ}
    (hP : ∀ x ∈ Icc (0 : ℝ × ℝ) 1, ∀ᶠ q in 𝓝 (u₀, x), P q) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ∀ q ∈ squareBox u₀ δ, P q := by
  obtain ⟨δ, hδ, hs⟩ := (isCompact_singleton.prod isCompact_Icc :
    IsCompact (({u₀} : Set ℝ) ×ˢ Icc (0 : ℝ × ℝ) 1)).exists_thickening_subset_open
      (isOpen_interior (s := {q | P q})) (by
        rintro ⟨u, x⟩ ⟨rfl, hx⟩
        exact mem_interior_iff_mem_nhds.2 (hP x hx))
  refine ⟨min δ (1 / 4), lt_min hδ (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    fun q hq => interior_subset (hs (mem_thickening_iff.2 ?_))⟩
  have hd := min_le_left δ (1 / 4)
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := hq
  have key : ∀ x : ℝ, -min δ (1 / 4) < x → x < 1 + min δ (1 / 4) →
      ∃ y ∈ Icc (0 : ℝ) 1, dist x y < δ := fun x hx hx' => by
    rcases le_total x 0 with h0 | h0
    · exact ⟨0, by simp, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩
    rcases le_total x 1 with h1 | h1
    · exact ⟨x, ⟨h0, h1⟩, by simpa using hδ⟩
    · exact ⟨1, by simp, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩
  obtain ⟨y, hy, hy'⟩ := key _ h3 h4
  obtain ⟨z, hz, hz'⟩ := key _ h5 h6
  refine ⟨(u₀, y, z), ⟨rfl, ⟨hy.1, hz.1⟩, hy.2, hz.2⟩, ?_⟩
  rw [Prod.dist_eq, Prod.dist_eq]
  refine max_lt ?_ (max_lt hy' hz')
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **The chart about a thickened square.** -/
theorem exists_square_chart [T2Space M] [CompactSpace M] (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) (hT : IsTubeSystem {x | h x = 0} T)
    {i j : Fin m} {b : ℝ × ℝ × ℝ → M} (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) ∞ b)
    (hbi : InjOn b (Icc 0 1))
    (hbd : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) b p))
    (hbl : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, h (b p) = 0)
    -- two sides run over parallels
    (hl : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, p.2.1 = 0 → ∃ t : ℝ, b p = T i (t, p.1))
    (hr : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, p.2.1 = 1 → ∃ t : ℝ, b p = T j (t, (2 + p.1) / 3))
    (hl' : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∀ t : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, b p = T i (t, u) → p.2.1 = 0)
    (hr' : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∀ t : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, b p = T j (t, u) → p.2.1 = 1)
    -- the other cores do not meet the square
    (hk : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∀ k, k ≠ i → k ≠ j → ∀ t : ℝ, b p ≠ T k (t, 0)) :
    ∃ (β : ℝ × ℝ × ℝ → M) (δ : ℝ), 0 < δ ∧ δ < 1 / 2 ∧ EqOn β b (Icc 0 1) ∧
      IsLevelChart h β (squareBox (1 / 2) δ) ∧ ∀ q ∈ squareBox (1 / 2) δ,
        (q.2.1 = 0 → ∃ t : ℝ, β q = T i (t, q.1)) ∧
        (q.2.1 = 1 → ∃ t : ℝ, β q = T j (t, (2 + q.1) / 3)) ∧
        (∀ t : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, β q = T i (t, u) → q.2.1 = 0) ∧
        (∀ t : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, β q = T j (t, u) → q.2.1 = 1) ∧
        ∀ k, k ≠ i → k ≠ j → ∀ t : ℝ, β q ≠ T k (t, 0) := by
  have hcube : Icc (0 : ℝ × ℝ × ℝ) 1 = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rw [Icc_prod_Icc, Icc_prod_Icc]
    rfl
  have hconv : Convex ℝ (Icc (0 : ℝ × ℝ × ℝ) 1) := by
    rw [hcube]
    exact (convex_Icc 0 1).prod ((convex_Icc 0 1).prod (convex_Icc 0 1))
  have hint : (interior (Icc (0 : ℝ × ℝ × ℝ) 1)).Nonempty := by
    rw [hcube, interior_prod_eq, interior_prod_eq, interior_Icc]
    exact ⟨(1 / 2, 1 / 2, 1 / 2), by norm_num⟩
  obtain ⟨B, O, hKO, hB, hBb⟩ := exists_isLevelChart_of_convex hh hreg (by simp) isCompact_Icc
    hconv hint hb hbi hbd hbl
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ × ℝ) 1,
      ((x.1, s, x.2) : ℝ × ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := fun s hs x hx =>
    ⟨⟨hx.1.1, hs.1, hx.1.2⟩, hx.2.1, hs.2, hx.2.2⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨φ₀, hφ₀, hφ₀'⟩ := exists_edge_coordinates hh hreg hT i hB (s₀ := 0) (g := id) contDiff_id
    (K := Icc 0 1) (fun x hx => hKO (hmem 0 h0 x hx)) fun x hx => by
      rw [hBb (hmem 0 h0 x hx)]
      exact hl _ (hmem 0 h0 x hx) rfl
  obtain ⟨φ₁, hφ₁, hφ₁'⟩ := exists_edge_coordinates hh hreg hT j hB (s₀ := 1)
    (g := fun u => (2 + u) / 3) (by fun_prop)
    (K := Icc 0 1) (fun x hx => hKO (hmem 1 h1 x hx)) fun x hx => by
      rw [hBb (hmem 1 h1 x hx)]
      simpa using hr _ (hmem 1 h1 x hx) rfl
  set Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => q +
    (1 - q.2.1) • (φ₀ (q.1, q.2.2) - (q.1, 0, q.2.2)) + q.2.1 • (φ₁ (q.1, q.2.2) - (q.1, 1, q.2.2))
    with hΦ
  have hside : ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ((q.1, q.2.2) : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 :=
    fun q hq => ⟨⟨hq.1.1, hq.1.2.2⟩, hq.2.1, hq.2.2.2⟩
  have hΦ0 : ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Φ q = q := fun q hq => by
    simp only [hΦ]
    rw [hφ₀ _ (hside q hq), hφ₁ _ (hside q hq)]
    simp
  have hcont : ∀ q : ℝ × ℝ × ℝ, Tendsto (fun p : ℝ × ℝ × ℝ => ((p.1, p.2.2) : ℝ × ℝ)) (𝓝 q)
      (𝓝 (q.1, q.2.2)) := fun q => Continuous.tendsto' (by fun_prop) _ _ rfl
  have hΦs : ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∀ᶠ p in 𝓝 q, ContDiffAt ℝ ∞ Φ p := fun q hq => by
    filter_upwards [(hcont q).eventually (hφ₀' _ (hside q hq)),
      (hcont q).eventually (hφ₁' _ (hside q hq))] with p hp hp'
    have e : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => ((p.1, p.2.2) : ℝ × ℝ)) p := by fun_prop
    have h2 := ContDiffAt.comp (g := φ₀) p hp.1 e
    have h3 := ContDiffAt.comp (g := φ₁) p hp'.1 e
    have h4 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.2.1) p := by fun_prop
    exact (contDiffAt_id.add ((contDiffAt_const.sub h4).smul (h2.sub (by fun_prop)))).add
      (h4.smul (h3.sub (by fun_prop)))
  have hΦO : ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∀ᶠ p in 𝓝 q, Φ p ∈ O := fun q hq =>
    (hΦs q hq).self_of_nhds.continuousAt.eventually
      (hB.isOpen.eventually_mem (by rw [hΦ0 q hq]; exact hKO hq))
  have hβb : EqOn (B ∘ Φ) b (Icc 0 1) := fun q hq => by
    rw [comp_apply, hΦ0 q hq, hBb hq]
  obtain ⟨O', hKO', hO'⟩ := exists_isLevelChart_of_eqOn hh hreg (by simp) isCompact_Icc hconv hint
    hb hbi hbd hβb fun q hq => by
      filter_upwards [hΦs q hq, hΦO q hq] with p hp hp'
      have := (hB.eventually hp').self_of_nhds
      exact ⟨this.1.comp p hp.contMDiffAt, this.2⟩
  -- the two sides
  have hL : ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∀ᶠ p in 𝓝 q,
      p.2.1 = 0 → ∃ t : ℝ, (B ∘ Φ) p = T i (t, p.1) := fun q hq => by
    filter_upwards [(hcont q).eventually (hφ₀' _ (hside q hq))] with ⟨u, s, x⟩ hp (hp0 : s = 0)
    obtain ⟨t, ht⟩ := hp.2.2
    refine ⟨t, Eq.trans (congrArg B ?_) ht⟩
    simp [hΦ, hp0]
  have hR : ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∀ᶠ p in 𝓝 q,
      p.2.1 = 1 → ∃ t : ℝ, (B ∘ Φ) p = T j (t, (2 + p.1) / 3) := fun q hq => by
    filter_upwards [(hcont q).eventually (hφ₁' _ (hside q hq))] with ⟨u, s, x⟩ hp (hp0 : s = 1)
    obtain ⟨t, ht⟩ := hp.2.2
    refine ⟨t, Eq.trans (congrArg B ?_) (ht.trans (by simp))⟩
    simp [hΦ, hp0]
  have hplate : ∀ x ∈ Icc (0 : ℝ × ℝ) 1, ((1 / 2, x) : ℝ × ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
    fun x hx => ⟨⟨by norm_num, hx.1⟩, by norm_num, hx.2⟩
  obtain ⟨δ, hδ, hδ2, hall⟩ := exists_squareBox (u₀ := 1 / 2) fun x hx => by
    have hq := hplate x hx
    have hcore : ∀ᶠ p in 𝓝 ((1 / 2, x) : ℝ × ℝ × ℝ), ∀ k, k ≠ i → k ≠ j → ∀ t : ℝ,
        (B ∘ Φ) p ≠ T k (t, 0) := eventually_all.2 fun k => by
      by_cases hki : k = i
      · exact Eventually.of_forall fun _ h => absurd hki h
      by_cases hkj : k = j
      · exact Eventually.of_forall fun _ _ h => absurd hkj h
      have hcl : IsClosed (T k '' (univ ×ˢ {0})) :=
        (isCompact_image_tube hT k isCompact_singleton).isClosed
      have hn : (B ∘ Φ) (1 / 2, x) ∉ T k '' (univ ×ˢ {0}) := by
        rintro ⟨⟨t, _⟩, ⟨-, rfl⟩, e⟩
        exact hk _ hq k hki hkj t ((hβb hq).symm.trans e.symm)
      filter_upwards [(hO'.eventually (hKO' hq)).self_of_nhds.1.continuousAt.eventually
        (hcl.isOpen_compl.eventually_mem hn)] with p hp _ _ t e
      exact hp ⟨(t, 0), ⟨mem_univ _, rfl⟩, e.symm⟩
    exact (hO'.isOpen.eventually_mem (hKO' hq)).and ((hL _ hq).and ((hR _ hq).and
      ((eventually_plane_of_parallel hh hreg hT i hO' (hKO' hq) (fun t u hu e =>
        hl' _ hq t u hu ((hβb hq).symm.trans e)) ((hL _ hq).mono fun p hp h => (hp h).imp fun t e =>
          ⟨p.1, e⟩)).and ((eventually_plane_of_parallel hh hreg hT j hO' (hKO' hq) (fun t u hu e =>
        hr' _ hq t u hu ((hβb hq).symm.trans e)) ((hR _ hq).mono fun p hp h => (hp h).imp fun t e =>
          ⟨(2 + p.1) / 3, e.trans (by simp)⟩)).and hcore))))
  exact ⟨B ∘ Φ, δ, hδ, hδ2, hβb, hO'.mono (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo))
    fun q hq => (hall q hq).1, fun q hq => (hall q hq).2⟩

end Links5.Cerf
