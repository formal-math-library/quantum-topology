/-
General position of two systems of ruled tails with the same bands: the cores of the second
system are translated off the cores of the first through systems of tails that are clear for
all narrower bands.
-/
import Canon.Lemmas.Analysis.GenericPath
import Canon.Lemmas.RibbonGraph.TailIndep.GenericRuled
import Canon.Lemmas.RibbonGraph.TailIndep.MixFan
import Canon.Lemmas.RibbonGraph.TailIndep.ValCongr
import Canon.Lemmas.RibbonGraph.TailIndep.ValIsotopy

/-!
# Two systems of ruled tails in general position

Let `τ` and `τ'` be two systems of tails of a ribbon diagram with the same columns, widths and
depths, both ruled, with the cores `K c`, `K' c` and the rows `w c`, `w' c`, whose charts agree
from the height `z₁ c` of the band of the coupon `c` on, and let `τ'` be clear for all narrower
bands. The core of the tail of `c` in `τ` is replaced by the core `K' c + b c • u c` and its
rows by the rows `w' c`, for functions `b c` of the height that vanish from the heights `z₁ c`
on and near the foot, and vectors `u c` of the plane: the charts of the new tails are the
charts of `τ'` translated horizontally by `b c • u c`.

For small vectors `u c` the new system is clear for all narrower bands and its cut is isotopic
to the cut along `τ'`, and there are small vectors `v c` for which the translated cores
`K' c' + b c' • v c'` do not meet the cores `K c` of `τ` at the heights where `b c'` does not
vanish.

## Main results

* `RibbonGraphB.TailIndep.exists_contDiff_ne_zero_iff`: a smooth function of the height that
  does not vanish exactly between two heights.
* `RibbonGraphB.TailIndep.exists_forall_norm_lt_forall_ne_add_smul_of_ne_zero`: generic
  translations of curves, each with its own factor.
* `RibbonGraphB.Diagram.TailSystem.IsFanClear.exists_forall_isFanClear_of_dist_lt`: systems
  of ruled tails close to a system that is clear for all narrower bands, with the same charts
  above the ruled parts, are clear for all narrower bands.
* `RibbonGraphB.Diagram.TailSystem.IsFanClear.exists_forall_isFanClear_rule`: the systems with
  the cores and rows of `τ'`, the cores translated by small vectors, are clear for all narrower
  bands.
* `RibbonGraphB.Diagram.TailSystem.IsFanClear.exists_mix_generic`: small generic vectors.
* `RibbonGraphB.Diagram.TailSystem.IsFanClear.exists_forall_cutsIsotopic_rule`: for small
  vectors the cut along the new system is isotopic to the cut along `τ'`.
* `RibbonGraphB.Diagram.Cutting.exists_forall_val_eq_of_tails_eq_rule`: a cutting along the new
  system has the value of a cutting along `τ'`.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

namespace TailIndep

/-- There is a smooth function of the height that is not negative and does not vanish exactly
between the heights `m` and `z₁`. -/
theorem exists_contDiff_ne_zero_iff (m z₁ : ℝ) :
    ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ (∀ z, 0 ≤ b z) ∧ ∀ z, b z ≠ 0 ↔ m < z ∧ z < z₁ := by
  refine ⟨fun z => Real.smoothTransition (z - m) * Real.smoothTransition (z₁ - z), ?_,
    fun z => mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    fun z => ?_⟩
  · exact (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  · rw [mul_ne_zero_iff]
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · by_contra h
        exact h1 (Real.smoothTransition.zero_of_nonpos (by linarith))
      · by_contra h
        exact h2 (Real.smoothTransition.zero_of_nonpos (by linarith))
    · rintro ⟨h1, h2⟩
      exact ⟨(Real.smoothTransition.pos_of_pos (by linarith)).ne',
        (Real.smoothTransition.pos_of_pos (by linarith)).ne'⟩

/-- **Generic translations, each curve with its own factor.** In a real vector space of finite
dimension at least two, let `C i` be countably many differentiable curves, and let the
differentiable curves `C' k` be translated by `ρ k • v k`, for differentiable functions `ρ k`
and vectors `v k`. Then there are vectors `v k`, as small as wanted, such that no translated
curve `C' k + ρ k • v k` meets a curve `C i` at a height where `ρ k` does not vanish. -/
theorem exists_forall_norm_lt_forall_ne_add_smul_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hE : 2 ≤ Module.finrank ℝ E) {ι κ : Type*}
    [Countable ι] {C : ι → ℝ → E} {C' : κ → ℝ → E} {ρ : κ → ℝ → ℝ}
    (hC : ∀ i, Differentiable ℝ (C i)) (hC' : ∀ k, Differentiable ℝ (C' k))
    (hρ : ∀ k, Differentiable ℝ (ρ k)) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : κ → E, (∀ k, ‖v k‖ < ε) ∧ ∀ i k z, ρ k z ≠ 0 → C i z ≠ C' k z + ρ k z • v k := by
  have key : ∀ k, ∃ w : E, ‖w‖ < ε ∧ ∀ i z, ρ k z ≠ 0 → C i z ≠ C' k z + ρ k z • w := by
    intro k
    have hγ : ∀ i, DifferentiableOn ℝ (fun z => (ρ k z)⁻¹ • (C i z - C' k z))
        {z | ρ k z ≠ 0} := fun i =>
      ((hρ k).differentiableOn.inv fun z hz => hz).smul ((hC i).sub (hC' k)).differentiableOn
    obtain ⟨w, hw, hne⟩ := GenericPath.exists_dist_lt_forall_ne hE hγ 0 hε
    refine ⟨w, by simpa using hw, fun i z hz heq => hne i z hz ?_⟩
    show (ρ k z)⁻¹ • (C i z - C' k z) = w
    rw [heq, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hz, one_smul]
  choose v hv hne using key
  exact ⟨v, hv, fun i k => hne k i⟩

end TailIndep

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace Tail

variable {c : Fin D.graph.coupons} {T T' : D.Tail c} {t₁ : ℝ} {K w K' w' : ℝ → ℝ × ℝ}

/-- The chart of a ruled tail whose core and rows are replaced by those of a second ruled tail,
with the core translated: it is the chart of the second tail translated horizontally, when the
two tails have the same column and depth and the same chart, core and rows from a height
below the top of the ruled parts. -/
theorem ruleChart_add_smul (h : T.IsRuled t₁ K w) (h' : T'.IsRuled t₁ K' w')
    (hcol : T'.column = T.column) (hd : T'.depth = T.depth) {z₀ : ℝ}
    (hz₀ : z₀ ≤ t₁ + T.depth) (htop : ∀ z, z₀ ≤ z → K' z = K z ∧ w' z = w z)
    (hchart : ∀ q : ℝ × ℝ, z₀ ≤ q.2 + T.depth → T'.chart q = T.chart q) (ρ : ℝ → ℝ)
    (v : ℝ × ℝ) (q : ℝ × ℝ) :
    T.ruleChart K w (fun z => K' z + ρ z • v) w' q =
      T'.chart q + atHeight (ρ (q.2 + T.depth) • v) 0 := by
  rcases le_or_gt q.2 t₁ with hq | hq
  · rw [ruleChart_of_le h hq, h'.chart_eq q hq, hcol, hd]
    unfold ruledChart
    rw [atHeight_add, add_zero]
    congr 1
    exact add_right_comm _ _ _
  · have hz : z₀ ≤ q.2 + T.depth := by linarith
    obtain ⟨e1, e2⟩ := htop _ hz
    unfold ruleChart
    rw [hchart q hz]
    simp only [e1, e2, sub_self, smul_zero, add_zero, add_sub_cancel_left]

end Tail

namespace TailSystem

section Close

variable {τ : D.TailSystem}

/-- **Small changes of the ruled parts keep a system of tails clear for all narrower bands.**
Let `τ` be clear for all narrower bands and let `z₁ c` be heights below the heights
`t₁ c + depth` of the bands. There is an `ε > 0` such that every system `σ` with the same
columns, widths and depths is clear for all narrower bands as soon as its tails are ruled below
the heights `t₁ c`, its charts are those of `τ` from the heights `z₁ c` of the bands on, and
its charts are everywhere `ε`-close to those of `τ`. -/
theorem IsFanClear.exists_forall_isFanClear_of_dist_lt (hτ : τ.IsFanClear)
    {t₁ z₁ : Fin D.graph.coupons → ℝ} (hz₁ : ∀ c, z₁ c < t₁ c + (τ c).depth) :
    ∃ ε > 0, ∀ σ : D.TailSystem,
      (∀ c, (σ c).column = (τ c).column ∧ (σ c).halfWidth = (τ c).halfWidth ∧
        (σ c).depth = (τ c).depth) →
      (∀ c, ∃ K' w' : ℝ → ℝ × ℝ, (σ c).IsRuled (t₁ c) K' w') →
      (∀ c (q : ℝ × ℝ), z₁ c ≤ q.2 + (τ c).depth → (σ c).chart q = (τ c).chart q) →
      (∀ c q, dist ((σ c).chart q) ((τ c).chart q) < ε) → σ.IsFanClear := by
  -- the fan and the band of a coupon, its part below `z₁ c` and its part above the ruled part
  set R : ∀ c : Fin D.graph.coupons, Set (ℝ × ℝ) := fun c => τ.fan c ∪ (τ c).band with hR
  have hbc : ∀ c, IsCompact (τ c).band := fun c => isCompact_Icc.prod isCompact_Icc
  have hRc : ∀ c, IsCompact (R c) := fun c => (τ.isCompact_fan c).union (hbc c)
  have hcont : ∀ c, Continuous (τ c).chart := fun c => (τ c).chart_contDiff.continuous
  -- the three families of distances
  have h1 : ∀ c, ∃ d > 0, ∀ x ∈ (τ c).chart '' (R c ∩ {q | q.2 + (τ c).depth ≤ z₁ c}),
      ∀ y ∈ (τ c).chart '' (R c ∩ {q | t₁ c ≤ q.2}), d ≤ dist x y :=
    fun c => TailIndep.exists_pos_forall_le_dist
      (((hRc c).inter_right
        (isClosed_le (continuous_snd.add continuous_const) continuous_const)).image (hcont c))
      (((hRc c).inter_right (isClosed_le continuous_const continuous_snd)).image
        (hcont c)).isClosed (by
        rw [Set.disjoint_left]
        rintro x ⟨q, hq, rfl⟩ ⟨q', hq', hx⟩
        have e := hτ.injOn c hq'.1 hq.1 hx
        subst e
        have h2 : t₁ c ≤ q'.2 := hq'.2
        have h3 : q'.2 + (τ c).depth ≤ z₁ c := hq.2
        linarith [hz₁ c])
  have h2 : ∀ p : {p : Fin D.graph.coupons × Fin D.graph.coupons // p.1 ≠ p.2}, ∃ d > 0,
      ∀ x ∈ (τ p.1.1).chart '' (τ p.1.1).band, ∀ y ∈ (τ p.1.2).chart '' τ.fan p.1.2,
        d ≤ dist x y :=
    fun p => TailIndep.exists_pos_forall_le_dist ((hbc _).image (hcont _))
      ((τ.isCompact_fan _).image (hcont _)).isClosed (hτ.disjoint _ _ p.2)
  have h3 : ∀ p : Fin D.graph.coupons × Fin D.graph.ribbons, ∃ d > 0,
      ∀ x ∈ (τ p.1).chart '' (τ p.1).band, ∀ y ∈ D.strand p.2 '' Icc (0 : ℝ) 1, d ≤ dist x y :=
    fun p => TailIndep.exists_pos_forall_le_dist ((hbc _).image (hcont _))
      (isCompact_Icc.image (D.strand_contDiff p.2).continuous).isClosed (by
        rw [Set.disjoint_left]
        rintro x hx ⟨s, hs, rfl⟩
        exact hτ.strand_notMem p.1 p.2 s hs hx)
  choose d₁ hd₁ hd₁' using h1
  choose d₂ hd₂ hd₂' using h2
  choose d₃ hd₃ hd₃' using h3
  obtain ⟨ε₁, hε₁, hε₁'⟩ := TailIndep.exists_pos_forall_le_of_finite hd₁
  obtain ⟨ε₂, hε₂, hε₂'⟩ := TailIndep.exists_pos_forall_le_of_finite hd₂
  obtain ⟨ε₃, hε₃, hε₃'⟩ := TailIndep.exists_pos_forall_le_of_finite hd₃
  refine ⟨min ε₁ (min (ε₂ / 2) ε₃), lt_min hε₁ (lt_min (half_pos hε₂) hε₃),
    fun σ hdata hruled hstat hclose => ?_⟩
  have hfan : ∀ c, σ.fan c = τ.fan c := fun c =>
    fan_eq_of_column_eq c (hdata c).1 (hdata c).2.1 (hdata c).2.2
  have hband : ∀ c, (σ c).band = (τ c).band := fun c => by
    unfold Tail.band
    rw [(hdata c).1, (hdata c).2.1, (hdata c).2.2]
  have hc1 : ∀ c q, dist ((σ c).chart q) ((τ c).chart q) < ε₁ := fun c q =>
    lt_of_lt_of_le (hclose c q) (min_le_left _ _)
  have hc2 : ∀ c q, dist ((σ c).chart q) ((τ c).chart q) < ε₂ / 2 := fun c q =>
    lt_of_lt_of_le (hclose c q) ((min_le_right _ _).trans (min_le_left _ _))
  have hc3 : ∀ c q, dist ((σ c).chart q) ((τ c).chart q) < ε₃ := fun c q =>
    lt_of_lt_of_le (hclose c q) ((min_le_right _ _).trans (min_le_right _ _))
  -- a point from the height `z₁ c` on and a point below it have different images
  have hmix : ∀ c, ∀ q ∈ R c, ∀ q' ∈ R c, z₁ c ≤ q.2 + (τ c).depth →
      q'.2 + (τ c).depth < z₁ c → (σ c).chart q ≠ (σ c).chart q' := by
    intro c q hq q' hq' hs hs' heq
    obtain ⟨K', w', hr⟩ := hruled c
    have hd : (σ c).depth = (τ c).depth := (hdata c).2.2
    have hq't : q'.2 ≤ t₁ c := by linarith [hz₁ c]
    rcases le_or_gt q.2 (t₁ c) with hqt | hqt
    · -- both points lie in the ruled part, at different heights
      rw [hr.chart_eq q hqt, hr.chart_eq q' hq't] at heq
      have hh := (atHeight_injective heq).2
      rw [hd] at hh
      linarith
    · -- the upper point lies above the ruled part
      have hx : (τ c).chart q' ∈ (τ c).chart '' (R c ∩ {q | q.2 + (τ c).depth ≤ z₁ c}) :=
        ⟨q', ⟨hq', hs'.le⟩, rfl⟩
      have hy : (τ c).chart q ∈ (τ c).chart '' (R c ∩ {q | t₁ c ≤ q.2}) :=
        ⟨q, ⟨hq, hqt.le⟩, rfl⟩
      have hdist := (hε₁' c).trans (hd₁' c _ hx _ hy)
      have h4 := hc1 c q'
      rw [← heq, hstat c q hs, dist_comm] at h4
      linarith
  refine ⟨fun c r s hs hmem => ?_, fun c c' hne => ?_, fun c => ?_⟩
  · -- the ribbons do not meet the bands
    rw [hband c] at hmem
    obtain ⟨q, hq, hx⟩ := hmem
    have hdist := (hε₃' (c, r)).trans (hd₃' (c, r) _ ⟨q, hq, rfl⟩ _ ⟨s, hs, rfl⟩)
    have h4 := hc3 c q
    rw [hx, dist_comm] at h4
    linarith
  · -- the bands do not meet the fans of the other coupons
    rw [Set.disjoint_left, hband c, hfan c']
    rintro x ⟨q, hq, rfl⟩ ⟨q', hq', hx⟩
    have hdist := (hε₂' ⟨(c, c'), hne⟩).trans
      (hd₂' ⟨(c, c'), hne⟩ _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩)
    have h4 := hc2 c q
    have h5 := hc2 c' q'
    rw [hx] at h5
    have h6 := dist_triangle_left ((τ c).chart q) ((τ c').chart q') ((σ c).chart q)
    linarith
  · -- the charts are injective on the fans and the bands
    rw [hfan c, hband c]
    intro q hq q' hq' heq
    rcases le_or_gt (z₁ c) (q.2 + (τ c).depth) with hs | hs
    · rcases le_or_gt (z₁ c) (q'.2 + (τ c).depth) with hs' | hs'
      · rw [hstat c q hs, hstat c q' hs'] at heq
        exact hτ.injOn c hq hq' heq
      · exact absurd heq (hmix c q hq q' hq' hs hs')
    · rcases le_or_gt (z₁ c) (q'.2 + (τ c).depth) with hs' | hs'
      · exact absurd heq.symm (hmix c q' hq' q hq hs' hs)
      · -- both points lie in the ruled part
        obtain ⟨K', w', hr⟩ := hruled c
        have hd : (σ c).depth = (τ c).depth := (hdata c).2.2
        rw [hr.chart_eq q (by linarith [hz₁ c]), hr.chart_eq q' (by linarith [hz₁ c])] at heq
        obtain ⟨hh1, hh2⟩ := atHeight_injective heq
        have h2 : q.2 = q'.2 := by linarith
        have h0 : 0 ≤ q.2 + (σ c).depth := by
          rw [hd]
          have hreg : q ∈ (τ c).region := by
            rcases hq with hq | hq
            · exact τ.fan_subset_region c hq
            · exact Or.inr hq
          rcases hreg with h | h
          · have : (0 : ℝ) ≤ q.2 := h.2.1
            linarith [(τ c).margin_pos, (τ c).margin_lt]
          · have : -(τ c).depth ≤ q.2 := h.2.1
            linarith
        have hw := hr.row_ne_zero h0 (by rw [hd]; linarith [hz₁ c])
        rw [← h2] at hh1
        have h5 : (q.1 - q'.1) • w' (q.2 + (σ c).depth) = 0 := by
          have := sub_eq_zero.2 hh1
          rw [add_sub_add_left_eq_sub, ← sub_smul] at this
          rw [← this]
          congr 1
          ring
        rcases smul_eq_zero.1 h5 with h6 | h6
        · exact Prod.ext (sub_eq_zero.1 h6) h2
        · exact absurd h6 hw

end Close

/-! ### The cores and rows of a second system, the cores translated -/

section Mix

variable {τ τ' : D.TailSystem} {t₁ z₁ : Fin D.graph.coupons → ℝ}
  {K w K' w' : Fin D.graph.coupons → ℝ → ℝ × ℝ} {b : Fin D.graph.coupons → ℝ → ℝ} {m : ℝ}

/-- **The cores and rows of a second system, the cores translated by small vectors.** Let `τ`
and `τ'` be systems of ruled tails with the same columns, widths and depths whose charts agree
from the heights `z₁ c` of the bands on, `τ'` clear for all narrower bands, and let the
functions `b c` of the height vanish below a positive height `m` and from `z₁ c` on. For all
small vectors `u c` of the plane, the bands with the cores `K' c + b c • u c` and the rows
`w' c` lie over the open square, and the system of the tails of `τ` with the cores and rows
replaced by these is clear for all narrower bands. -/
theorem IsFanClear.exists_forall_isFanClear_rule (hτ' : τ'.IsFanClear)
    (h : ∀ c, (τ c).IsRuled (t₁ c) (K c) (w c)) (h' : ∀ c, (τ' c).IsRuled (t₁ c) (K' c) (w' c))
    (hdata : ∀ c, (τ' c).column = (τ c).column ∧ (τ' c).halfWidth = (τ c).halfWidth ∧
      (τ' c).depth = (τ c).depth)
    (hz₁ : ∀ c, z₁ c < t₁ c + (τ c).depth)
    (hchart : ∀ c (q : ℝ × ℝ), z₁ c ≤ q.2 + (τ c).depth → (τ' c).chart q = (τ c).chart q)
    (hm : 0 < m) (hb : ∀ c, Continuous (b c))
    (hb0 : ∀ c z, z < m ∨ z₁ c ≤ z → b c z = 0) :
    ∃ ε > 0, ∀ u : Fin D.graph.coupons → ℝ × ℝ, (∀ c, ‖u c‖ < ε) →
      (∀ c, ∀ z ∈ Ioc 0 (z₁ c), ∀ ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth,
        K' c z + b c z • u c + ξ • w' c z ∈ openSquare) ∧
      ∀ (hK : ∀ c, ContDiff ℝ ∞ fun z => K' c z + b c z • u c)
        (hw : ∀ c, ContDiff ℝ ∞ (w' c))
        (htop : ∀ c z, z₁ c ≤ z → K' c z + b c z • u c = K c z ∧ w' c z = w c z)
        (hfoot : ∀ c z, z < m → K' c z + b c z • u c = K c z ∧ w' c z = w c z)
        (hrow : ∀ c, ∀ z ∈ Icc 0 (z₁ c), w' c z ≠ 0)
        (hsq : ∀ c, ∀ z ∈ Ioc 0 (z₁ c), ∀ ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth,
          K' c z + b c z • u c + ξ • w' c z ∈ openSquare),
        TailSystem.IsFanClear fun c => (τ c).rule (h c) (fun z => K' c z + b c z • u c) (w' c)
          (hK c) (hw c) (hz₁ c) (htop c) hm (hfoot c) (hrow c) (hsq c) := by
  have hz₁' : ∀ c, z₁ c < t₁ c + (τ' c).depth := fun c => by
    rw [(hdata c).2.2]
    exact hz₁ c
  obtain ⟨ε₀, hε₀, hclose⟩ := hτ'.exists_forall_isFanClear_of_dist_lt hz₁'
  -- the bands stay over the open square
  have hQ : ∀ c, ∃ ε' > 0, ∀ u : ℝ × ℝ, ‖u‖ < ε' → ∀ z ∈ Ioc 0 (z₁ c),
      ∀ ξ ∈ Icc (-(τ' c).halfWidth) (τ' c).halfWidth,
        K' c z + b c z • u + ξ • w' c z ∈ openSquare :=
    fun c => (h' c).exists_forall_add_smul_mem_openSquare (hb c) (hz₁' c).le hm
      fun z hz => hb0 c z (Or.inl hz)
  choose εq hεq hεq' using hQ
  -- the functions `b c` are bounded
  have hR : ∀ c, ∃ R : ℝ, ∀ z, ‖b c z‖ ≤ R := by
    intro c
    obtain ⟨R, hR⟩ := (isCompact_Icc (a := m) (b := z₁ c)).exists_bound_of_continuousOn
      (hb c).continuousOn
    refine ⟨|R|, fun z => ?_⟩
    by_cases hz : z ∈ Icc m (z₁ c)
    · exact (hR z hz).trans (le_abs_self R)
    · have h0 : b c z = 0 := by
        rcases lt_or_ge z m with h1 | h1
        · exact hb0 c z (Or.inl h1)
        · exact hb0 c z (Or.inr (not_le.1 fun h2 => hz ⟨h1, h2⟩).le)
      rw [h0, norm_zero]
      exact abs_nonneg R
  choose R hR using hR
  have hR0 : ∀ c, 0 ≤ R c := fun c => (norm_nonneg _).trans (hR c 0)
  obtain ⟨ε, hε, hε'⟩ := TailIndep.exists_pos_forall_le_of_finite
    (f := fun c => min (εq c) (ε₀ / (R c + 1)))
    fun c => lt_min (hεq c) (div_pos hε₀ (by linarith [hR0 c]))
  refine ⟨ε, hε, fun u hu => ?_⟩
  have hsq : ∀ c, ∀ z ∈ Ioc 0 (z₁ c), ∀ ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth,
      K' c z + b c z • u c + ξ • w' c z ∈ openSquare := fun c z hz ξ hξ =>
    hεq' c (u c) (lt_of_lt_of_le (hu c) ((hε' c).trans (min_le_left _ _))) z hz ξ
      (by rw [(hdata c).2.1]; exact hξ)
  refine ⟨hsq, fun hK hw htop hfoot hrow hsq' => ?_⟩
  -- the charts of the new system are the translated charts of `τ'`
  have hch : ∀ c (q : ℝ × ℝ), (τ c).ruleChart (K c) (w c) (fun z => K' c z + b c z • u c) (w' c)
      q = (τ' c).chart q + atHeight (b c (q.2 + (τ c).depth) • u c) 0 := fun c q =>
    Tail.ruleChart_add_smul (h c) (h' c) (hdata c).1 (hdata c).2.2 (hz₁ c).le
      (fun z hz => by
        have h1 := htop c z hz
        rwa [hb0 c z (Or.inr hz), zero_smul, add_zero] at h1) (hchart c) (b c) (u c) q
  refine hclose _ (fun c => ⟨(hdata c).1.symm, (hdata c).2.1.symm, (hdata c).2.2.symm⟩)
    (fun c => ⟨_, _, Tail.isRuled_rule (h c) (hK c) (hw c) (hz₁ c) (htop c) hm (hfoot c)
      (hrow c) (hsq' c)⟩) (fun c q hq => ?_) (fun c q => ?_)
  · rw [(hdata c).2.2] at hq
    rw [Tail.rule_chart, hch c q, hb0 c _ (Or.inr hq), zero_smul]
    show (τ' c).chart q + 0 = (τ' c).chart q
    rw [add_zero]
  · rw [Tail.rule_chart, hch c q, dist_eq_norm, add_sub_cancel_left, norm_atHeight_zero,
      norm_smul]
    have h1 : ‖u c‖ < ε₀ / (R c + 1) :=
      lt_of_lt_of_le (hu c) ((hε' c).trans (min_le_right _ _))
    have hpos : 0 < R c + 1 := by linarith [hR0 c]
    calc ‖b c (q.2 + (τ c).depth)‖ * ‖u c‖ ≤ (R c + 1) * ‖u c‖ :=
          mul_le_mul_of_nonneg_right ((hR c _).trans (by linarith)) (norm_nonneg _)
      _ < (R c + 1) * (ε₀ / (R c + 1)) := mul_lt_mul_of_pos_left h1 hpos
      _ = ε₀ := by field_simp

/-- **General position of two systems of ruled tails.** Let `τ` and `τ'` be systems of ruled
tails with the same columns, widths and depths whose charts agree from the heights `z₁ c` of
the bands on, `τ'` clear for all narrower bands, and let the smooth functions `b c` of the
height vanish below a positive height `m` and from `z₁ c` on. Then there are vectors `v c` of
the plane, as small as wanted, such that the translated core `K' c' + b c' • v c'` of a tail of
`τ'` meets no core `K c` of a tail of `τ` at a height where `b c'` does not vanish, and such
that for all vectors `u c` that are not longer than the `v c` the bands with the cores
`K' c + b c • u c` and the rows `w' c` lie over the open square and the system of the tails of
`τ` with the cores and rows replaced by these is clear for all narrower bands. -/
theorem IsFanClear.exists_mix_generic (hτ' : τ'.IsFanClear)
    (h : ∀ c, (τ c).IsRuled (t₁ c) (K c) (w c)) (h' : ∀ c, (τ' c).IsRuled (t₁ c) (K' c) (w' c))
    (hdata : ∀ c, (τ' c).column = (τ c).column ∧ (τ' c).halfWidth = (τ c).halfWidth ∧
      (τ' c).depth = (τ c).depth)
    (hz₁ : ∀ c, z₁ c < t₁ c + (τ c).depth)
    (hchart : ∀ c (q : ℝ × ℝ), z₁ c ≤ q.2 + (τ c).depth → (τ' c).chart q = (τ c).chart q)
    (hm : 0 < m) (hb : ∀ c, ContDiff ℝ ∞ (b c))
    (hb0 : ∀ c z, z < m ∨ z₁ c ≤ z → b c z = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Fin D.graph.coupons → ℝ × ℝ, (∀ c, ‖v c‖ < ε) ∧
      (∀ c c' z, b c' z ≠ 0 → K c z ≠ K' c' z + b c' z • v c') ∧
      ∀ u : Fin D.graph.coupons → ℝ × ℝ, (∀ c, ‖u c‖ ≤ ‖v c‖) →
        (∀ c, ∀ z ∈ Ioc 0 (z₁ c), ∀ ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth,
          K' c z + b c z • u c + ξ • w' c z ∈ openSquare) ∧
        ∀ (hK : ∀ c, ContDiff ℝ ∞ fun z => K' c z + b c z • u c)
          (hw : ∀ c, ContDiff ℝ ∞ (w' c))
          (htop : ∀ c z, z₁ c ≤ z → K' c z + b c z • u c = K c z ∧ w' c z = w c z)
          (hfoot : ∀ c z, z < m → K' c z + b c z • u c = K c z ∧ w' c z = w c z)
          (hrow : ∀ c, ∀ z ∈ Icc 0 (z₁ c), w' c z ≠ 0)
          (hsq : ∀ c, ∀ z ∈ Ioc 0 (z₁ c), ∀ ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth,
            K' c z + b c z • u c + ξ • w' c z ∈ openSquare),
          TailSystem.IsFanClear fun c => (τ c).rule (h c) (fun z => K' c z + b c z • u c)
            (w' c) (hK c) (hw c) (hz₁ c) (htop c) hm (hfoot c) (hrow c) (hsq c) := by
  obtain ⟨ε₀, hε₀, hclear⟩ := hτ'.exists_forall_isFanClear_rule h h' hdata hz₁ hchart hm
    (fun c => (hb c).continuous) hb0
  have hE : 2 ≤ Module.finrank ℝ (ℝ × ℝ) := by simp
  obtain ⟨v, hv, hgen⟩ := TailIndep.exists_forall_norm_lt_forall_ne_add_smul_of_ne_zero hE
    (fun c => (h c).contDiff_core.differentiable (by simp))
    (fun c => (h' c).contDiff_core.differentiable (by simp))
    (fun c => (hb c).differentiable (by simp)) (lt_min hε hε₀)
  exact ⟨v, fun c => lt_of_lt_of_le (hv c) (min_le_left _ _), hgen, fun u hu =>
    hclear u fun c => lt_of_le_of_lt (hu c) (lt_of_lt_of_le (hv c) (min_le_right _ _))⟩

/-- **The cut along the second system is isotopic to the cut along the first system with the
cores and rows of the second, the cores translated by small vectors.** Let `τ` and `τ'` be
systems of ruled tails of a diagram between centred boundaries with the same columns, widths
and depths whose charts agree from the heights `z₁ c` of the bands on, `τ'` clear for all
narrower bands, and let the smooth functions `b c` of the height vanish below a positive height
`m` and from `z₁ c` on. For all small vectors `u c` of the plane, the framed tangles of the
diagram cut along `τ'` and of the diagram cut along the system of the tails of `τ` with the
cores replaced by `K' c + b c • u c` and the rows by `w' c` are isotopic with free ends, for
all small splicing widths. -/
theorem IsFanClear.exists_forall_cutsIsotopic_rule (hτ' : τ'.IsFanClear)
    (h : ∀ c, (τ c).IsRuled (t₁ c) (K c) (w c)) (h' : ∀ c, (τ' c).IsRuled (t₁ c) (K' c) (w' c))
    (hdata : ∀ c, (τ' c).column = (τ c).column ∧ (τ' c).halfWidth = (τ c).halfWidth ∧
      (τ' c).depth = (τ c).depth)
    (hz₁ : ∀ c, z₁ c < t₁ c + (τ c).depth)
    (hchart : ∀ c (q : ℝ × ℝ), z₁ c ≤ q.2 + (τ c).depth → (τ' c).chart q = (τ c).chart q)
    (hm : 0 < m) (hb : ∀ c, ContDiff ℝ ∞ (b c))
    (hb0 : ∀ c z, z < m ∨ z₁ c ≤ z → b c z = 0) (hA : A.IsCentred) (hB : B.IsCentred) :
    ∃ ε > 0, ∀ u : Fin D.graph.coupons → ℝ × ℝ, (∀ c, ‖u c‖ < ε) →
      ∀ (hK : ∀ c, ContDiff ℝ ∞ fun z => K' c z + b c z • u c)
        (hw : ∀ c, ContDiff ℝ ∞ (w' c))
        (htop : ∀ c z, z₁ c ≤ z → K' c z + b c z • u c = K c z ∧ w' c z = w c z)
        (hfoot : ∀ c z, z < m → K' c z + b c z • u c = K c z ∧ w' c z = w c z)
        (hrow : ∀ c, ∀ z ∈ Icc 0 (z₁ c), w' c z ≠ 0)
        (hsq : ∀ c, ∀ z ∈ Ioc 0 (z₁ c), ∀ ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth,
          K' c z + b c z • u c + ξ • w' c z ∈ openSquare)
        (hsep : TailSystem.IsSeparated fun c => (τ c).rule (h c) (fun z => K' c z + b c z • u c)
          (w' c) (hK c) (hw c) (hz₁ c) (htop c) hm (hfoot c) (hrow c) (hsq c)),
        CutsIsotopic τ' (fun c => (τ c).rule (h c) (fun z => K' c z + b c z • u c) (w' c)
          (hK c) (hw c) (hz₁ c) (htop c) hm (hfoot c) (hrow c) (hsq c))
          (τ'.bottom hτ'.isClear.isSeparated) (TailSystem.bottom _ hsep) := by
  obtain ⟨ε, hε, hclear⟩ := hτ'.exists_forall_isFanClear_rule h h' hdata hz₁ hchart hm
    (fun c => (hb c).continuous) hb0
  refine ⟨ε, hε, fun u hu hK hw htop hfoot hrow hsq hsep => ?_⟩
  -- near the ends the cores and rows of `τ'` are those of `τ`
  have htop0 : ∀ c z, z₁ c ≤ z → K' c z = K c z ∧ w' c z = w c z := fun c z hz => by
    have h1 := htop c z hz
    rw [hb0 c z (Or.inr hz), zero_smul, add_zero] at h1
    exact h1
  have hfoot0 : ∀ c z, z < m → K' c z = K c z ∧ w' c z = w c z := fun c z hz => by
    have h1 := hfoot c z hz
    rw [hb0 c z (Or.inl hz), zero_smul, add_zero] at h1
    exact h1
  -- the translation growing from zero to `u`
  have hus : ∀ s c, ‖Real.smoothTransition s • u c‖ < ε := fun s c => by
    rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg s)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
      (Real.smoothTransition.le_one s)) (hu c)
  have hKs : ∀ s c, ContDiff ℝ ∞ fun z => K' c z + b c z • Real.smoothTransition s • u c :=
    fun s c => (h' c).contDiff_core.add ((hb c).smul contDiff_const)
  have htops : ∀ s c z, z₁ c ≤ z →
      K' c z + b c z • Real.smoothTransition s • u c = K c z ∧ w' c z = w c z :=
    fun s c z hz => by
      rw [hb0 c z (Or.inr hz), zero_smul, add_zero]
      exact htop0 c z hz
  have hfoots : ∀ s c z, z < m →
      K' c z + b c z • Real.smoothTransition s • u c = K c z ∧ w' c z = w c z :=
    fun s c z hz => by
      rw [hb0 c z (Or.inl hz), zero_smul, add_zero]
      exact hfoot0 c z hz
  have hsqs : ∀ s c, ∀ z ∈ Ioc 0 (z₁ c), ∀ ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth,
      K' c z + b c z • Real.smoothTransition s • u c + ξ • w' c z ∈ openSquare := fun s =>
    (hclear (fun c => Real.smoothTransition s • u c) (hus s)).1
  let F : ℝ → D.TailSystem := fun s c => (τ c).rule (h c)
    (fun z => K' c z + b c z • Real.smoothTransition s • u c) (w' c) (hKs s c) (hw c) (hz₁ c)
    (htops s c) hm (hfoots s c) (hrow c) (hsqs s c)
  have hFch : ∀ s c (q : ℝ × ℝ), (F s c).chart q =
      (τ' c).chart q + atHeight (b c (q.2 + (τ c).depth) • Real.smoothTransition s • u c) 0 :=
    fun s c q => Tail.ruleChart_add_smul (h c) (h' c) (hdata c).1 (hdata c).2.2 (hz₁ c).le
      (htop0 c) (hchart c) (b c) (Real.smoothTransition s • u c) q
  have hFsep : ∀ s ∈ Ioo (-1 : ℝ) 2, (F s).IsSeparated := fun s _ =>
    ((hclear (fun c => Real.smoothTransition s • u c) (hus s)).2 _ _ _ _ _ _).isClear.isSeparated
  have hsm : IsSmoothOn F (Ioo (-1 : ℝ) 2) :=
    { chart := fun c => by
        have h1 : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => (τ' c).chart p.2 +
            atHeight (b c (p.2.2 + (τ c).depth) • Real.smoothTransition p.1 • u c) 0 := by
          have h2 : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => p.2.2 + (τ c).depth :=
            (contDiff_snd.comp contDiff_snd).add contDiff_const
          exact ((τ' c).chart_contDiff.comp contDiff_snd).add (contDiff_atHeight
            (((hb c).comp h2).smul
              ((Real.smoothTransition.contDiff.comp contDiff_fst).smul contDiff_const))
            contDiff_const)
        exact h1.contDiffOn.congr fun p _ => hFch p.1 c p.2
      column := fun _ => contDiffOn_const
      halfWidth := fun _ => contDiffOn_const
      depth := fun _ => contDiffOn_const }
  have key := hsm.cutsIsotopic_of_isSeparated hFsep hA hB (s := 0) (s' := 1)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  -- the two ends of the family
  have e0 : ∀ c, (F 0 c).chart = (τ' c).chart ∧ (F 0 c).column = (τ' c).column ∧
      (F 0 c).halfWidth = (τ' c).halfWidth ∧ (F 0 c).depth = (τ' c).depth := fun c => by
    refine ⟨funext fun q => ?_, (hdata c).1.symm, (hdata c).2.1.symm, (hdata c).2.2.symm⟩
    rw [hFch, Real.smoothTransition.zero, zero_smul, smul_zero]
    show (τ' c).chart q + 0 = (τ' c).chart q
    rw [add_zero]
  have e1 : ∀ c, (F 1 c).chart = ((τ c).rule (h c) (fun z => K' c z + b c z • u c) (w' c)
        (hK c) (hw c) (hz₁ c) (htop c) hm (hfoot c) (hrow c) (hsq c)).chart ∧
      (F 1 c).column = (τ c).column ∧ (F 1 c).halfWidth = (τ c).halfWidth ∧
      (F 1 c).depth = (τ c).depth := fun c => by
    refine ⟨funext fun q => ?_, rfl, rfl, rfl⟩
    rw [hFch, Real.smoothTransition.one, one_smul]
    exact (Tail.ruleChart_add_smul (h c) (h' c) (hdata c).1 (hdata c).2.2 (hz₁ c).le
      (htop0 c) (hchart c) (b c) (u c) q).symm
  refine key.congr (fun δ => cutStrand_congr e0 δ) (fun δ => cutStrand_congr e1 δ)
    (Boundary.eq_of_pts_eq ?_) (Boundary.eq_of_pts_eq ?_)
  · rw [bottom_pts, bottom_pts, feet_eq_of_chart_eq e0]
  · rw [bottom_pts, bottom_pts, feet_eq_of_chart_eq e1]

end Mix

end TailSystem

namespace Cutting

open TailSystem Autonomous TangleB.RibbonCat

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]
  {A B : Boundary V} {D : Diagram A B} {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

/-- **A cutting along the tails of a first system with the cores and rows of a second cutting,
the cores translated by small vectors, has the value of the second cutting.** Let `Z'` be a
cutting of a diagram between centred boundaries and `τ` a system of tails, both with ruled
tails, with the same columns, widths and depths, whose charts agree from the heights `z₁ c` of
the bands on, and let the smooth functions `b c` of the height vanish below a positive height
`m` and from `z₁ c` on. For all small vectors `u c` of the plane, every cutting with the
coupons in the order of `Z'` whose tails are the tails of `τ` with the cores replaced by
`K' c + b c • u c` and the rows by `w' c` has the value of `Z'`. -/
theorem exists_forall_val_eq_of_tails_eq_rule (Z' : D.Cutting) {τ : D.TailSystem}
    {t₁ z₁ : Fin D.graph.coupons → ℝ} {K w K' w' : Fin D.graph.coupons → ℝ → ℝ × ℝ}
    {b : Fin D.graph.coupons → ℝ → ℝ} {m : ℝ}
    (h : ∀ c, (τ c).IsRuled (t₁ c) (K c) (w c))
    (h' : ∀ c, (Z'.tails c).IsRuled (t₁ c) (K' c) (w' c))
    (hdata : ∀ c, (Z'.tails c).column = (τ c).column ∧
      (Z'.tails c).halfWidth = (τ c).halfWidth ∧ (Z'.tails c).depth = (τ c).depth)
    (hz₁ : ∀ c, z₁ c < t₁ c + (τ c).depth)
    (hchart : ∀ c (q : ℝ × ℝ), z₁ c ≤ q.2 + (τ c).depth → (Z'.tails c).chart q = (τ c).chart q)
    (hm : 0 < m) (hb : ∀ c, ContDiff ℝ ∞ (b c))
    (hb0 : ∀ c z, z < m ∨ z₁ c ≤ z → b c z = 0) (hA : A.IsCentred) (hB : B.IsCentred) :
    ∃ ε > 0, ∀ u : Fin D.graph.coupons → ℝ × ℝ, (∀ c, ‖u c‖ < ε) →
      ∀ (hK : ∀ c, ContDiff ℝ ∞ fun z => K' c z + b c z • u c)
        (hw : ∀ c, ContDiff ℝ ∞ (w' c))
        (htop : ∀ c z, z₁ c ≤ z → K' c z + b c z • u c = K c z ∧ w' c z = w c z)
        (hfoot : ∀ c z, z < m → K' c z + b c z • u c = K c z ∧ w' c z = w c z)
        (hrow : ∀ c, ∀ z ∈ Icc 0 (z₁ c), w' c z ≠ 0)
        (hsq : ∀ c, ∀ z ∈ Ioc 0 (z₁ c), ∀ ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth,
          K' c z + b c z • u c + ξ • w' c z ∈ openSquare)
        (X : D.Cutting),
        (X.tails = fun c => (τ c).rule (h c) (fun z => K' c z + b c z • u c) (w' c) (hK c)
          (hw c) (hz₁ c) (htop c) hm (hfoot c) (hrow c) (hsq c)) →
        X.order = Z'.order → ∀ p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c),
          X.val hθ p hA hB = Z'.val hθ p hA hB := by
  obtain ⟨ε, hε, H⟩ := Z'.isFanClear.exists_forall_cutsIsotopic_rule h h' hdata hz₁ hchart hm
    hb hb0 hA hB
  refine ⟨ε, hε, fun u hu hK hw htop hfoot hrow hsq X hX hσ p => ?_⟩
  have hsepS : TailSystem.IsSeparated fun c => (τ c).rule (h c)
      (fun z => K' c z + b c z • u c) (w' c) (hK c) (hw c) (hz₁ c) (htop c) hm (hfoot c)
      (hrow c) (hsq c) := by
    rw [← hX]
    exact X.isClear.isSeparated
  have iso := H u hu hK hw htop hfoot hrow hsq hsepS
  have hb1 : Z'.tails.bottom Z'.isFanClear.isClear.isSeparated = Z'.bottom :=
    Boundary.eq_of_pts_eq (by rw [bottom_pts, Z'.isCut.pts_eq])
  have hb2 : TailSystem.bottom _ hsepS = X.bottom :=
    Boundary.eq_of_pts_eq (by rw [bottom_pts, X.isCut.pts_eq, hX])
  have iso' : CutsIsotopic Z'.tails X.tails Z'.bottom X.bottom := by
    rw [hX]
    exact iso.congr (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) hb1 hb2
  exact (val_eq_of_cutsIsotopic hθ iso' hσ.symm p hA hB).symm

end Cutting

end Diagram

end RibbonGraphB

end
