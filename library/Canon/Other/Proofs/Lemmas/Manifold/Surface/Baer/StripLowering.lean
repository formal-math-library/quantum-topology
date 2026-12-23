import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Pieces
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Push

/-!
# Lowering a run that lies in a thin strip

When the stretch of a curve between two crossings of a circle runs in a thin strip over a segment
of the circle and the rest of the curve stays out of the strip, an isotopy lowers the stretch
below the circle. The two crossings disappear and all other meetings with the necklace persist.

## Main results

* `Canon.Necklace.Frame.exists_fewer_of_strip`: two crossings fewer.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Necklace

/-- A smooth periodic cut-off about a segment shorter than one period. -/
theorem exists_periodic_cutoff {c r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h₁₂ : r₁ < r₂) (h₂ : r₂ < 1 / 2) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ Periodic χ 1 ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, |x - c| ≤ r₁ → χ x = 1) ∧ ∀ x ∈ tsupport χ, ∃ k : ℤ, |x - c - k| ≤ r₂ := by
  have hπ := Real.pi_pos
  set p := Real.cos (2 * π * r₁)
  set q := Real.cos (2 * π * r₂)
  have hqp : q < p :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
  set χ : ℝ → ℝ := fun x => Real.smoothTransition ((Real.cos (2 * π * (x - c)) - q) / (p - q))
  refine ⟨χ, Real.smoothTransition.contDiff.comp (by fun_prop), fun x => ?_,
    fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun x hx => Real.smoothTransition.one_of_one_le ?_, fun x hx => ⟨round (x - c), ?_⟩⟩
  · simp only [χ]
    rw [show 2 * π * (x + 1 - c) = 2 * π * (x - c) + 2 * π by ring, Real.cos_add_two_pi]
  · rw [one_le_div (sub_pos.2 hqp), sub_le_sub_iff_right, ← Real.cos_abs (2 * π * (x - c)),
      abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
  · have hsub : tsupport χ ⊆ {y | q ≤ Real.cos (2 * π * (y - c))} := by
      refine closure_minimal (fun y hy => ?_) (isClosed_le continuous_const (by fun_prop))
      exact not_lt.1 fun h : Real.cos (2 * π * (y - c)) < q =>
        hy (Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h.le) (sub_pos.2 hqp).le))
    have h1 : q ≤ Real.cos (2 * π * (x - c)) := hsub hx
    set z := x - c - round (x - c)
    have hz : |z| ≤ 1 / 2 := abs_sub_round (x - c)
    rw [show 2 * π * (x - c) = 2 * π * z + round (x - c) * (2 * π) by simp only [z]; ring,
      Real.cos_add_int_mul_two_pi, ← Real.cos_abs, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * π)] at h1
    refine not_lt.1 fun h => h1.not_gt (Real.cos_lt_cos_of_nonneg_of_le_pi ?_ ?_ ?_) <;>
      nlinarith [abs_nonneg z]

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {n : ℕ} {N : Necklace F n} {i : ZMod n}

namespace Frame

variable (Φ : N.Frame i)

omit [T2Space F] in
/-- Beside a crossing next to which the curve is above the circle it is below on the other side,
near the same point of the circle. -/
theorem eventually_below {β : ℝ → F} {τ c δ : ℝ} {l : Filter ℝ} (hl : l ≤ 𝓝 τ)
    (hc : N.IsCrossing β τ i) (hτ : β τ = Φ.band (c, 0)) (hδ : 0 < δ)
    (hside : ∀ᶠ s in l, N.side (N.plane i) (β s) = !Φ.above)
    (hg : ∀ᶠ s in l, β s ∉ N.graph) :
    ∀ᶠ s in l, ∃ x y, |x - c| < δ ∧ y < 0 ∧ β s = Φ.band (x, y) := by
  obtain ⟨γ, hγ, hu, h0, -, -⟩ := Φ.isCircleBand.exists_coord_axis hc
  have hb := Φ.isCircleBand.isAnnularBand
  have hγτ : β τ = Φ.band ((γ τ).1, 0) := by rw [hu.self_of_nhds, comp_apply, ← h0]
  obtain ⟨-, k, hk⟩ := hb.injective_mod ((γ τ).1, 0) (c, 0) (hγτ.symm.trans hτ)
  simp only at hk
  have hnear : ∀ᶠ s in 𝓝 τ, |(γ s).1 + k - c| < δ := by
    have hct : Tendsto (fun s => |(γ s).1 + k - c|) (𝓝 τ) (𝓝 |(γ τ).1 + k - c|) :=
      (((hγ.continuousAt.fst).add continuousAt_const).sub continuousAt_const).abs
    rw [← hk, sub_self, abs_zero] at hct
    exact hct.eventually (gt_mem_nhds hδ)
  filter_upwards [hnear.filter_mono hl, hu.filter_mono hl, hside, hg] with s h1 h2 h3 h4
  have hs : β s = Φ.band ((γ s).1 + k, (γ s).2) := by rw [h2, comp_apply, hb.apply_add_int]
  refine ⟨_, _, h1, lt_of_le_of_ne (not_lt.1 fun hy => ?_) fun hy => ?_, hs⟩
  · rw [hs, Φ.side_band _ _ hy] at h3
    exact Bool.eq_not.1 h3 rfl
  · exact h4 (hs ▸ (Φ.isCircleBand.mem_graph_iff _ _).2 (.inl hy))

/-- **Lowering.** A stretch of the curve between two crossings of the circle which runs in a thin
strip over a segment, out of which the rest stays, can be lowered: two crossings fewer. -/
theorem exists_fewer_of_strip {J : Set (ZMod n)} {β : SimpleClosedCurve (𝓡 2) F}
    (hβ : N.IsPosition (N.cores J) β) (hP : ∀ τ, β τ ∈ N.cores J → ∃ k, β τ = N.vertex k)
    {u v a b δ ε : ℝ} (huv : u < v) (hvu : v < u + 1) (hu : N.IsCrossing β u i)
    (hv : N.IsCrossing β v i) (hab : a < b) (hδ : 0 < δ) (hε : 0 < ε)
    (hba : b + 2 * δ < a - 2 * δ + 1)
    (hends : (β u = Φ.band (a, 0) ∧ β v = Φ.band (b, 0)) ∨
      (β u = Φ.band (b, 0) ∧ β v = Φ.band (a, 0)))
    (hmid : ∀ τ ∈ Ioo u v, ∃ x ∈ Icc (a - δ) (b + δ), ∃ y ∈ Ioc 0 ε, β τ = Φ.band (x, y))
    (hrest : ∀ x ∈ Icc (a - 2 * δ) (b + 2 * δ), ∀ y ∈ Icc (0 : ℝ) ε,
      Φ.band (x, y) ∉ β '' Ioo v (u + 1))
    (hJ : ∀ x ∈ Icc (a - 2 * δ) (b + 2 * δ), ∀ y, Φ.band (x, y) ∉ N.cores J)
    (hsin : ∀ x, |x - a| ≤ 2 * δ ∨ |x - b| ≤ 2 * δ → Real.sin (2 * π * x) ≠ 0) :
    ∃ γ : SimpleClosedCurve (𝓡 2) F, Reaches (N.cores J) β γ ∧ N.IsPosition (N.cores J) γ ∧
      N.crossingCount (N.cores J) γ + 2 ≤ N.crossingCount (N.cores J) β := by
  have hb := Φ.isCircleBand.isAnnularBand
  have hcont : Continuous β := β.contMDiff_toFun.continuous
  have hgu : β u ∈ N.graph := mem_iUnion.2 ⟨i, hu.mem_core_iff.2 rfl⟩
  have hgv : β v ∈ N.graph := mem_iUnion.2 ⟨i, hv.mem_core_iff.2 rfl⟩
  -- the sides at the two ends
  have habove : ∀ {τ}, τ ∈ Ioo u v → N.side (N.plane i) (β τ) = Φ.above := fun hτ => by
    obtain ⟨x, -, y, hy, e⟩ := hmid _ hτ
    rw [e, Φ.side_band _ _ hy.1]
  obtain ⟨hgu', -, c₁, hl₁, hr₁⟩ := hu.eventually_side
  obtain ⟨hgv', -, c₂, hl₂, hr₂⟩ := hv.eventually_side
  have hc₁ : c₁ = !Φ.above := by
    obtain ⟨s, hs, hs'⟩ := (hr₁.and (Ioo_mem_nhdsGT huv)).exists
    rw [habove hs'] at hs
    simp [hs]
  have hc₂ : c₂ = Φ.above := by
    obtain ⟨s, hs, hs'⟩ := (hl₂.and (Ioo_mem_nhdsLT huv)).exists
    rwa [habove hs', eq_comm] at hs
  subst hc₁ hc₂
  obtain ⟨cu, cv, hcu, hcv, hcab⟩ : ∃ cu cv, β u = Φ.band (cu, 0) ∧ β v = Φ.band (cv, 0) ∧
      ((cu = a ∨ cu = b) ∧ (cv = a ∨ cv = b)) := by
    rcases hends with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    exacts [⟨a, b, e₁, e₂, .inl rfl, .inr rfl⟩, ⟨b, a, e₁, e₂, .inr rfl, .inl rfl⟩]
  have hout : ∀ {c}, c = a ∨ c = b → ∀ {x : ℝ}, |x - c| < δ →
      x ∈ Icc (a - δ) (b + δ) ∧ Real.sin (2 * π * x) ≠ 0 := fun {c} hc {x} hx => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hx
    rcases hc with rfl | rfl
    · exact ⟨⟨by linarith, by linarith⟩, hsin x (.inl (by linarith))⟩
    · exact ⟨⟨by linarith, by linarith⟩, hsin x (.inr (by linarith))⟩
  have hbelow₁ := Φ.eventually_below (l := 𝓝[<] u) nhdsWithin_le_nhds hu hcu hδ hl₁
    (hgu'.filter_mono (nhdsWithin_mono _ fun s hs => ne_of_lt hs))
  have hbelow₂ := Φ.eventually_below (l := 𝓝[>] v) nhdsWithin_le_nhds hv hcv hδ hr₂
    (hgv'.filter_mono (nhdsWithin_mono _ fun s hs => ne_of_gt hs))
  obtain ⟨u₀, hu₀, hu₀'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hbelow₁
  obtain ⟨v₀, hv₀, hv₀'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hbelow₂
  obtain ⟨t₀, ht₀, ht₀u⟩ := exists_between (max_lt hu₀ (by linarith : u - (u + 1 - v) / 3 < u))
  obtain ⟨t₁, hvt₁, ht₁'⟩ := exists_between (lt_min hv₀ (by linarith : v < v + (u + 1 - v) / 3))
  simp only [max_lt_iff, lt_min_iff] at ht₀ ht₁'
  -- in the window every point is over the segment and not above the strip
  have hwin : ∀ τ ∈ Icc t₀ t₁, ∃ x ∈ Icc (a - δ) (b + δ), ∃ y ≤ ε, β τ = Φ.band (x, y) ∧
      (τ ∈ Ioo u v → 0 < y) ∧ (τ = u ∨ τ = v → y = 0) ∧
      (τ ∉ Ioo u v → Real.sin (2 * π * x) ≠ 0) := by
    intro τ hτ
    rcases lt_trichotomy τ u with h | h | h
    · obtain ⟨x, y, hx, hy, e⟩ := hu₀' ⟨ht₀.1.trans_le hτ.1, h⟩
      obtain ⟨hx', hs⟩ := hout hcab.1 hx
      exact ⟨x, hx', y, by linarith, e, fun h' => absurd h'.1 h.not_gt,
        fun h' => by rcases h' with rfl | rfl <;> linarith, fun _ => hs⟩
    · obtain ⟨hx', hs⟩ := hout hcab.1 (x := cu) (by simpa using hδ)
      exact ⟨cu, hx', 0, hε.le, h ▸ hcu, fun h' => absurd (h ▸ h'.1) (lt_irrefl _), fun _ => rfl,
        fun _ => hs⟩
    rcases lt_trichotomy τ v with h' | h' | h'
    · obtain ⟨x, hx, y, hy, e⟩ := hmid τ ⟨h, h'⟩
      exact ⟨x, hx, y, hy.2, e, fun _ => hy.1,
        fun h'' => by rcases h'' with rfl | rfl <;> linarith, fun hn => absurd ⟨h, h'⟩ hn⟩
    · obtain ⟨hx', hs⟩ := hout hcab.2 (x := cv) (by simpa using hδ)
      exact ⟨cv, hx', 0, hε.le, h' ▸ hcv, fun h'' => absurd (h' ▸ h''.2) (lt_irrefl _),
        fun _ => rfl, fun _ => hs⟩
    · obtain ⟨x, y, hx, hy, e⟩ := hv₀' ⟨h', hτ.2.trans_lt ht₁'.1⟩
      obtain ⟨hx', hs⟩ := hout hcab.2 hx
      exact ⟨x, hx', y, by linarith, e, fun h'' => absurd h''.2 h'.not_gt,
        fun h'' => by rcases h'' with rfl | rfl <;> linarith, fun _ => hs⟩
  -- the push
  set c := (a + b) / 2 with hcdef
  set r := (b - a) / 2 with hrdef
  obtain ⟨χ, hχ, hχp, hχ01, hχ1, hχs⟩ := exists_periodic_cutoff (c := c) (r₁ := r + δ)
    (r₂ := r + 2 * δ) (by linarith) (by linarith) (by linarith)
  have hχ1' : ∀ x ∈ Icc (a - δ) (b + δ), χ x = 1 := fun x hx =>
    hχ1 x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hseg : ∀ x ∈ tsupport χ, ∃ k : ℤ, x - k ∈ Icc (a - 2 * δ) (b + 2 * δ) := fun x hx => by
    obtain ⟨k, hk⟩ := hχs x hx
    obtain ⟨h1, h2⟩ := abs_le.1 hk
    exact ⟨k, by linarith, by linarith⟩
  have hshift : ∀ (x y : ℝ) (k : ℤ), Φ.band (x, y) = Φ.band (x - k, y) := fun x y k => by
    rw [← hb.apply_add_int (x - k) y k, sub_add_cancel]
  obtain ⟨g, hg, hgdown, hgrest⟩ := Φ.isCircleBand.exists_push (h := fun _ => ε)
    contDiff_const (fun _ => rfl) hχ hχp hχ01 (C := 2 * ε) (by linarith) (P := N.cores J)
    (fun x y hxy => image_eq_zero_of_notMem_tsupport fun hx => by
      obtain ⟨k, hk⟩ := hseg x hx
      exact hJ _ hk y (hshift x y k ▸ hxy)) hcont (t₀ := t₀) (t₁ := t₁)
    (fun x hx y hy hmem => by
      obtain ⟨k, hk⟩ := hseg x hx
      obtain ⟨s, hs, e⟩ := hmem
      exact hrest _ hk y hy
        ⟨s, ⟨hvt₁.trans_le hs.1, lt_of_le_of_lt hs.2 (by linarith)⟩, e.trans (hshift x y k)⟩)
  have hlow : ∀ τ ∈ Icc t₀ t₁, ∃ x y', y' < 0 ∧ g (β τ) = Φ.band (x, y') ∧
      (τ ∈ Ioo u v → ∃ y, 0 < y ∧ y' = y - 2 * ε ∧ β τ = Φ.band (x, y)) ∧
      (τ ∉ Ioo u v → Real.sin (2 * π * x) ≠ 0) := by
    intro τ hτ
    obtain ⟨x, hx, y, hy, e, hpos, hzero, hs⟩ := hwin τ hτ
    obtain ⟨y', hy', hgy, hy''⟩ := hgdown x y hy
    rw [hχ1' x hx, mul_one] at hy''
    refine ⟨x, y', ?_, e ▸ hgy, fun h => ⟨y, hpos h, hy'' (hpos h).le, e⟩, hs⟩
    rcases lt_or_ge y 0 with h | h
    · linarith
    · linarith [hy'' h]
  obtain ⟨γ, hγ, hγe⟩ := exists_reaches β hg
  -- reduction of the times
  have hper : ∀ τ (k : ℤ), β (τ + k) = β τ := fun τ k => by simpa using β.periodic.int_mul k τ
  have hred : ∀ τ : ℝ, ∃ k : ℤ, τ + k ∈ Icc t₀ t₁ ∨ τ + k ∈ Icc t₁ (t₀ + 1) := fun τ => by
    refine ⟨-⌊τ - t₀⌋, ?_⟩
    have h1 := Int.floor_le (τ - t₀)
    have h2 := Int.lt_floor_add_one (τ - t₀)
    push_cast
    rcases le_total (τ + -(⌊τ - t₀⌋ : ℝ)) t₁ with h | h
    · exact .inl ⟨by linarith, h⟩
    · exact .inr ⟨h, by linarith⟩
  have hiff : ∀ τ, γ τ ∈ N.graph ↔
      β τ ∈ N.graph ∧ ¬ ∃ k : ℤ, τ = u + k ∨ τ = v + k := by
    intro τ
    rw [hγe]
    obtain ⟨k, hk | hk⟩ := hred τ
    · rw [← hper τ k]
      obtain ⟨x, y', hy', e, hmid', hs⟩ := hlow _ hk
      rw [e, Φ.isCircleBand.mem_graph_iff, or_iff_right hy'.ne]
      by_cases hτ : τ + k ∈ Ioo u v
      · obtain ⟨y, hy, -, e'⟩ := hmid' hτ
        rw [e', Φ.isCircleBand.mem_graph_iff, or_iff_right hy.ne']
        refine ⟨fun h => ⟨h, ?_⟩, And.left⟩
        rintro ⟨q, rfl | rfl⟩
        · have h1 : ((q + k : ℤ) : ℝ) < 1 := by push_cast; linarith [hτ.2]
          have h2 : (0 : ℝ) < ((q + k : ℤ) : ℝ) := by push_cast; linarith [hτ.1]
          have : (0 : ℤ) < q + k := by exact_mod_cast h2
          have : q + k < 1 := by exact_mod_cast h1
          omega
        · have h1 : ((q + k : ℤ) : ℝ) < 0 := by push_cast; linarith [hτ.2]
          have h2 : (-1 : ℝ) < ((q + k : ℤ) : ℝ) := by push_cast; linarith [hτ.1]
          have : (-1 : ℤ) < q + k := by exact_mod_cast h2
          have : q + k < 0 := by exact_mod_cast h1
          omega
      · refine iff_of_false (hs hτ) fun h => h.2 ?_
        have hne : τ + k = u ∨ τ + k = v := by
          by_contra hne
          push Not at hne
          have hgr := h.1
          rcases lt_trichotomy (τ + k) u with h' | h' | h'
          · obtain ⟨x, y, hx, hy, e⟩ := hu₀' ⟨ht₀.1.trans_le hk.1, h'⟩
            rw [e, Φ.isCircleBand.mem_graph_iff, or_iff_right hy.ne] at hgr
            exact (hout hcab.1 hx).2 hgr
          · exact hne.1 h'
          · have h'' : v < τ + k := (not_lt.1 fun h'' => hτ ⟨h', h''⟩).lt_of_ne' hne.2
            obtain ⟨x, y, hx, hy, e⟩ := hv₀' ⟨h'', hk.2.trans_lt ht₁'.1⟩
            rw [e, Φ.isCircleBand.mem_graph_iff, or_iff_right hy.ne] at hgr
            exact (hout hcab.2 hx).2 hgr
        rcases hne with e | e
        · exact ⟨-k, .inl (by push_cast; linarith)⟩
        · exact ⟨-k, .inr (by push_cast; linarith)⟩
    · rw [← hper τ k, (hgrest _ hk).1]
      refine ⟨fun h => ⟨h, ?_⟩, And.left⟩
      rintro ⟨q, rfl | rfl⟩
      · have h1 : ((q + k : ℤ) : ℝ) < 1 := by push_cast; linarith [hk.2]
        have h2 : (0 : ℝ) < ((q + k : ℤ) : ℝ) := by push_cast; linarith [hk.1]
        have : (0 : ℤ) < q + k := by exact_mod_cast h2
        have : q + k < 1 := by exact_mod_cast h1
        omega
      · have h1 : ((q + k : ℤ) : ℝ) < 1 := by push_cast; linarith [hk.2]
        have h2 : (0 : ℝ) < ((q + k : ℤ) : ℝ) := by push_cast; linarith [hk.1]
        have : (0 : ℤ) < q + k := by exact_mod_cast h2
        have : q + k < 1 := by exact_mod_cast h1
        omega
  obtain ⟨hfix, hfix'⟩ : (∀ z ∈ N.cores J, g z = z) ∧ ∀ z, g z ∈ N.cores J → z ∈ N.cores J := by
    obtain ⟨H, G, -, -, hGH, -, hH, -, h1⟩ := hg
    refine ⟨fun z hz => (h1 z).symm.trans (hH 1 z hz), fun z hz => ?_⟩
    have e : g (g z) = g z := (h1 _).symm.trans (hH 1 _ hz)
    have := congrArg (fun w => G (1, w)) e
    simp only [← h1, hGH] at this
    rw [h1] at this
    rwa [this] at hz
  have hPiff : ∀ τ, γ τ ∈ N.cores J ↔ β τ ∈ N.cores J := fun τ => by
    rw [hγe]
    exact ⟨hfix' _, fun h => by rwa [hfix _ h]⟩
  have hpos : N.IsPosition (N.cores J) γ := by
    refine ⟨fun τ hτ hτP => ?_, fun τ hτP => ?_⟩
    · obtain ⟨hgr, hnot⟩ := (hiff τ).1 hτ
      obtain ⟨k, hk⟩ := hred τ
      obtain ⟨j, hj⟩ := hβ.crossing τ hgr fun h => hτP ((hPiff τ).2 h)
      suffices h : N.IsCrossing (fun s => g (β s)) (τ + k) j by
        refine ⟨j, ?_⟩
        have h' := h.add_int (fun s => by simp [β.periodic s]) (-k)
        rw [show τ + k + ((-k : ℤ) : ℝ) = τ by push_cast; ring] at h'
        rwa [show (γ : ℝ → F) = fun s => g (β s) from funext hγe]
      have hj' : N.IsCrossing β (τ + k) j := hj.add_int β.periodic k
      rcases hk with hk | hk
      swap
      · exact (hgrest _ hk).2.2 j hj'
      obtain ⟨x, y', hy', e, hmid', hs⟩ := hlow _ hk
      have hτ'' : τ + k ∈ Ioo u v := by
        by_contra hn
        refine hs hn ?_
        have h2 : g (β (τ + k)) ∈ N.graph := by rw [hper, ← hγe]; exact hτ
        rwa [e, Φ.isCircleBand.mem_graph_iff, or_iff_right hy'.ne] at h2
      obtain ⟨y, hy, hyy, e'⟩ := hmid' hτ''
      have hgr' : β (τ + k) ∈ N.graph := mem_iUnion.2 ⟨j, hj'.mem_core_iff.2 rfl⟩
      rw [e', Φ.isCircleBand.mem_graph_iff, or_iff_right hy.ne'] at hgr'
      obtain ⟨m, hm⟩ : ∃ m : ℤ, x = m / 2 := by
        obtain ⟨m, rfl | rfl⟩ := sin_two_pi_mul_eq_zero_iff.1 hgr'
        · exact ⟨2 * m, by push_cast; ring⟩
        · exact ⟨2 * m + 1, by push_cast; ring⟩
      set e₀ : ℝ × ℝ → F := fun q => Φ.band (q.1 + m / 2, q.2)
      have he₀ : N.IsCircleBand e₀ i := by
        obtain ⟨ε', η, l, hε', hη, hee⟩ := Φ.isCircleBand
        rcases hε' with rfl | rfl
        · exact ⟨1, η, m + l, .inl rfl, hη, fun q => by
            simp only [e₀, hee]; push_cast; ring_nf⟩
        · exact ⟨-1, η, l - m, .inr rfl, hη, fun q => by
            simp only [e₀, hee]; push_cast; ring_nf⟩
      obtain ⟨ρ, hρ, hρu, hρ0, hρd⟩ := he₀.exists_coord_fibre hj' (y := y) (by simp [e₀, e', hm])
      refine he₀.isCrossing_fibre (γ := fun s => ((ρ s).1, (ρ s).2 - 2 * ε)) ?_ ?_
        (by simp [hρ0]) hρd (by simp only [hρ0]; linarith) ?_
      · exact hρ.fst.prodMk (hρ.snd.sub contDiffAt_const)
      · filter_upwards [hρu, isOpen_Ioo.mem_nhds hτ''] with s hs hs'
        obtain ⟨x₁, hx₁, y₁, hy₁, e₁⟩ := hmid s hs'
        obtain ⟨y₁', -, hg₁, hy₁'⟩ := hgdown x₁ y₁ hy₁.2
        rw [hχ1' x₁ hx₁, mul_one] at hy₁'
        rw [hs, comp_apply] at e₁
        simp only [e₀] at e₁
        obtain ⟨e₂, q, hq⟩ := hb.injective_mod ((ρ s).1 + m / 2, (ρ s).2) (x₁, y₁) e₁
        simp only at hq e₂
        show g (β s) = _
        rw [comp_apply]
        simp only [e₀]
        rw [hs, comp_apply]
        simp only [e₀]
        rw [e₁, hg₁, hy₁' hy₁.1.le, hq, hb.apply_add_int, ← e₂]
      · obtain ⟨j₁, -, -, hcore, huniq⟩ := he₀.exists_fibre
        have hje : e₀ (0, y) = β (τ + k) := by simp [e₀, e', hm]
        obtain rfl := huniq y hy.ne' j (hje ▸ hj'.mem_core_iff.2 rfl)
        show g (β (τ + k)) ∈ N.core j
        have h0 := hcore y'
        rw [e]
        simpa [e₀, hm] using h0
    · filter_upwards [hβ.pin τ ((hPiff τ).1 hτP)] with s hs h
      exact hs ((hiff s).1 h).1
  refine ⟨γ, hγ, hpos, ?_⟩
  -- two crossings are gone
  have hfrac : ∀ t, β t ∈ N.graph → β t ∉ N.cores J →
      Int.fract t ∈ N.crossings (N.cores J) β := by
    intro t h1 h2
    have e : β (Int.fract t) = β t := by
      rw [← hper (Int.fract t) ⌊t⌋, Int.fract_add_floor]
    exact ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, by rwa [e], by rwa [e]⟩
  have hne : Int.fract u ≠ Int.fract v := fun e => by
    obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 e
    have h1 : ((z : ℤ) : ℝ) < 0 := by linarith
    have h2 : (-1 : ℝ) < (z : ℤ) := by linarith
    have : z < 0 := by exact_mod_cast h1
    have : -1 < z := by exact_mod_cast h2
    omega
  have hsub : N.crossings (N.cores J) γ ⊆
      N.crossings (N.cores J) β \ {Int.fract u, Int.fract v} := by
    rintro t ⟨ht, h1, h2⟩
    obtain ⟨h3, h4⟩ := (hiff t).1 h1
    refine ⟨⟨ht, h3, fun h => h2 ((hPiff t).2 h)⟩, ?_⟩
    rintro (h | h)
    · exact h4 ⟨-⌊u⌋, .inl (by rw [h, Int.fract]; push_cast; ring)⟩
    · exact h4 ⟨-⌊v⌋, .inr (by rw [mem_singleton_iff.1 h, Int.fract]; push_cast; ring)⟩
  have hfin := hβ.finite_crossings
  have hle : ({Int.fract u, Int.fract v} : Set ℝ) ⊆ N.crossings (N.cores J) β :=
    insert_subset_iff.2 ⟨hfrac u hgu (hu.notMem_cores hP),
      singleton_subset_iff.2 (hfrac v hgv (hv.notMem_cores hP))⟩
  have h5 := ncard_le_ncard hsub hfin.sdiff
  rw [ncard_sdiff hle (Set.toFinite _), ncard_pair hne] at h5
  have h6 : 2 ≤ (N.crossings (N.cores J) β).ncard :=
    (ncard_pair hne).symm.trans_le (ncard_le_ncard hle hfin)
  unfold crossingCount
  omega

end Frame

end Canon.Necklace

end
