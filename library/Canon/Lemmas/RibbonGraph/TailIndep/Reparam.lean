/-
Changes of parameter along the columns of the chart of a tail.
-/
import Canon.Lemmas.Analysis.LevelReparam
import Canon.Lemmas.RibbonGraph.TailIndep.ClearFamily
import Canon.Lemmas.RibbonGraph.TailIndep.FanClose

/-!
# Changes of parameter along the columns of a tail

The band of a tail of a coupon is the image of a rectangle of the chart; the continuations of
the legs run down its columns. The columns may be run at other speeds: if `φ` is a smooth
function of the plane that increases along every column, is `(x, t) ↦ t` near the bottom base
of the coupon and a translation near the lower edge of a rectangle of another depth, then the
chart `(x, t) ↦ chart (x, φ (x, t))` is the chart of a tail with the same band in space, the
same columns and the same feet, and with the other depth. A system of tails that is clear for
all narrower bands stays so, and the tangles of the diagrams cut along the two systems are
isotopic with free ends.

## Main definitions and results

* `RibbonGraphB.Diagram.Tail.IsReparam`: a change of parameter along the columns of the chart
  of a tail, to another depth.
* `RibbonGraphB.Diagram.Tail.reparam`: the tail with its columns reparametrised.
* `RibbonGraphB.Diagram.TailSystem.reparam`, `IsFanClear.reparam`: a system of tails with the
  columns of all tails reparametrised, which is clear for all narrower bands if the system is.
* `RibbonGraphB.Diagram.TailSystem.cutsIsotopic_reparam`: the cuts along a system of tails and
  along the system with reparametrised columns are isotopic.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace Tail

variable {c : Fin D.graph.coupons} (T : D.Tail c)

/-- The function `φ` of the plane is a change of parameter along the columns of the chart of
the tail, to the depth `d'` with the margin `m'`: it is smooth and increases along every column,
it is `(x, t) ↦ t` above the row `-m'`, and below the row `m' - d'` it is the translation that
carries the row `-d'` to the lower edge of the band. -/
structure IsReparam (φ : ℝ × ℝ → ℝ) (d' m' : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ φ
  pos : ∀ q : ℝ × ℝ, 0 < fderiv ℝ φ q (0, 1)
  margin_pos : 0 < m'
  margin_lt : m' < d'
  margin_le : m' ≤ T.margin
  top : ∀ q : ℝ × ℝ, -m' < q.2 → φ q = q.2
  bot : ∀ q : ℝ × ℝ, q.2 < m' - d' → φ q = q.2 + d' - T.depth

namespace IsReparam

variable {T} {φ : ℝ × ℝ → ℝ} {d' m' : ℝ} (h : T.IsReparam φ d' m')

include h

/-- A change of parameter increases along every column. -/
theorem strictMono (x : ℝ) : StrictMono fun t => φ (x, t) :=
  strictMono_of_deriv_pos fun t => by
    rw [(LevelReparam.hasDerivAt_column h.contDiff x t).deriv]
    exact h.pos _

/-- A change of parameter carries the row `-d'` to the lower edge of the band: `φ (x, -d') =
-T.depth`. -/
theorem apply_neg_depth (x : ℝ) : φ (x, -d') = -T.depth := by
  rw [h.bot (x, -d') (by simp only; linarith [h.margin_pos])]
  ring

/-- A change of parameter is `(x, t) ↦ t` on the closed upper half plane. -/
theorem apply_of_nonneg {q : ℝ × ℝ} (hq : 0 ≤ q.2) : φ q = q.2 :=
  h.top q (by linarith [h.margin_pos])

/-- A change of parameter carries the columns of the new rectangle to the columns of the
band. -/
theorem mem_Icc {x t : ℝ} (ht : t ∈ Icc (-d') 0) : φ (x, t) ∈ Icc (-T.depth) 0 := by
  have h1 : φ (x, -d') ≤ φ (x, t) := (h.strictMono x).monotone ht.1
  have h2 : φ (x, t) ≤ φ (x, 0) := (h.strictMono x).monotone ht.2
  rw [h.apply_neg_depth] at h1
  rw [h.apply_of_nonneg (q := (x, 0)) le_rfl] at h2
  exact ⟨h1, h2⟩

/-- Above the row `-d'` a change of parameter takes values above the lower edge of the band. -/
theorem neg_depth_lt {x t : ℝ} (ht : -d' < t) : -T.depth < φ (x, t) := by
  have h1 : φ (x, -d') < φ (x, t) := h.strictMono x ht
  rwa [h.apply_neg_depth] at h1

/-- The map of the plane that reparametrises the columns is injective. -/
theorem injective_map : Function.Injective fun q : ℝ × ℝ => (q.1, φ q) := by
  rintro ⟨x, t⟩ ⟨x', t'⟩ hqq
  have hqq' : (x, φ (x, t)) = (x', φ (x', t')) := hqq
  obtain rfl : x = x' := congrArg Prod.fst hqq'
  have h2 : φ (x, t) = φ (x, t') := congrArg Prod.snd hqq'
  rw [(h.strictMono x).injective h2]

/-- The map `(x, t) ↦ (x, φ (x, t))` of the plane has at each point the derivative that pairs the
first projection with the derivative of `φ`. -/
theorem hasFDerivAt_map (q : ℝ × ℝ) : HasFDerivAt (fun q : ℝ × ℝ => (q.1, φ q))
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ φ q)) q :=
  hasFDerivAt_fst.prodMk (h.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt

/-- The derivative of the map `(x, t) ↦ (x, φ (x, t))` of the plane is injective at every point. -/
theorem injective_fderiv_map (q : ℝ × ℝ) :
    Function.Injective ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ φ q)) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h1 : v.1 = 0 := congrArg Prod.fst hv
  have h2 : fderiv ℝ φ q v = 0 := congrArg Prod.snd hv
  have e : v = v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext
    · simp [h1]
    · simp
  rw [e, map_smul, smul_eq_mul] at h2
  rcases mul_eq_zero.1 h2 with h0 | h0
  · rw [e, h0, zero_smul]
  · exact absurd h0 (h.pos q).ne'

end IsReparam

variable {T} {φ : ℝ × ℝ → ℝ} {d' m' : ℝ}

/-- The tail with the columns of its chart reparametrised: the band, its columns and the foot
are the same, the depth is the depth of the change of parameter. -/
def reparam (h : T.IsReparam φ d' m') : D.Tail c where
  chart q := T.chart (q.1, φ q)
  column := T.column
  halfWidth := T.halfWidth
  depth := d'
  shift := T.shift
  margin := m'
  chart_contDiff := T.chart_contDiff.comp (contDiff_fst.prodMk h.contDiff)
  margin_pos := h.margin_pos
  margin_lt := h.margin_lt
  halfWidth_pos := T.halfWidth_pos
  column_pos := T.column_pos
  lt_column := T.lt_column
  column_lt := T.column_lt
  chart_eq q hq := by
    rw [h.top q hq]
    exact T.chart_eq q (by linarith [h.margin_le])
  chart_foot q hq := by
    rw [h.bot q hq, T.chart_foot (q.1, q.2 + d' - T.depth) (by simp only; linarith [h.margin_le])]
    simp
  foot_pos := T.foot_pos
  foot_lt := T.foot_lt
  chart_immersion q hq := by
    rcases hq with hq | hq
    · have he : (fun q : ℝ × ℝ => T.chart (q.1, φ q)) =ᶠ[𝓝 q] T.chart := by
        filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
          (show -m' < q.2 by linarith [hq.2.1, h.margin_pos])] with p hp
        rw [h.top p hp]
      rw [he.fderiv_eq]
      exact T.chart_immersion q (Or.inl hq)
    · have hc : HasFDerivAt (fun q : ℝ × ℝ => T.chart (q.1, φ q))
          ((fderiv ℝ T.chart (q.1, φ q)).comp
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ φ q))) q :=
        (T.chart_contDiff.differentiable (by simp) (q.1, φ q)).hasFDerivAt.comp q
          (h.hasFDerivAt_map q)
      rw [hc.fderiv, ContinuousLinearMap.coe_comp]
      have hφ : φ (q.1, q.2) ∈ Icc (-T.depth) 0 := h.mem_Icc hq.2
      exact (T.chart_immersion (q.1, φ q) (Or.inr ⟨hq.1, hφ⟩)).comp (h.injective_fderiv_map q)
  chart_mem_openCube q hq hq' := by
    have hφ : φ (q.1, q.2) ∈ Icc (-T.depth) 0 := h.mem_Icc hq.2
    have hφ' : -T.depth < φ (q.1, q.2) := h.neg_depth_lt hq'
    exact T.chart_mem_openCube (q.1, φ q) ⟨hq.1, hφ⟩ hφ'

section Reparam

variable (h : T.IsReparam φ d' m')

/-- The chart of the reparametrised tail is `(x, t) ↦ T.chart (x, φ (x, t))`. -/
@[simp] theorem reparam_chart (q : ℝ × ℝ) : (T.reparam h).chart q = T.chart (q.1, φ q) := rfl

/-- The reparametrised tail has the middle column of the tail. -/
@[simp] theorem reparam_column : (T.reparam h).column = T.column := rfl

/-- The reparametrised tail has the half width of the tail. -/
@[simp] theorem reparam_halfWidth : (T.reparam h).halfWidth = T.halfWidth := rfl

/-- The reparametrised tail has the depth `d'`. -/
@[simp] theorem reparam_depth : (T.reparam h).depth = d' := rfl

/-- The reparametrised tail has the shift of the tail. -/
@[simp] theorem reparam_shift : (T.reparam h).shift = T.shift := rfl

/-- The reparametrised tail has the margin `m'`. -/
@[simp] theorem reparam_margin : (T.reparam h).margin = m' := rfl

/-- The change of parameter carries the rectangle of the reparametrised tail into the rectangle
of the tail. -/
theorem mem_band_of_mem_band_reparam {q : ℝ × ℝ} (hq : q ∈ (T.reparam h).band) :
    (q.1, φ q) ∈ T.band := by
  have hφ : φ (q.1, q.2) ∈ Icc (-T.depth) 0 := h.mem_Icc hq.2
  exact ⟨hq.1, hφ⟩

/-- The tail with reparametrised columns descends if the tail does. -/
theorem isMonotone_reparam (hT : T.IsMonotone) : (T.reparam h).IsMonotone := by
  intro q hq
  have hc : HasFDerivAt (fun q : ℝ × ℝ => T.chart (q.1, φ q))
      ((fderiv ℝ T.chart (q.1, φ q)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ φ q))) q :=
    (T.chart_contDiff.differentiable (by simp) (q.1, φ q)).hasFDerivAt.comp q
      (h.hasFDerivAt_map q)
  have e : fderiv ℝ (T.reparam h).chart q (0, 1) =
      fderiv ℝ φ q (0, 1) • fderiv ℝ T.chart (q.1, φ q) (0, 1) := by
    have e1 : (T.reparam h).chart = fun q : ℝ × ℝ => T.chart (q.1, φ q) := rfl
    rw [e1, hc.fderiv, ← map_smul]
    simp
  rw [e]
  exact mul_pos (h.pos q) (hT _ (mem_band_of_mem_band_reparam h hq))

end Reparam

end Tail

namespace TailSystem

variable {τ : D.TailSystem} {φ : Fin D.graph.coupons → ℝ × ℝ → ℝ}
  {d' m' : Fin D.graph.coupons → ℝ}

/-- The system of tails with the columns of the charts of all tails reparametrised. -/
def reparam (h : ∀ c, (τ c).IsReparam (φ c) (d' c) (m' c)) : D.TailSystem := fun c =>
  (τ c).reparam (h c)

/-- The tail of a coupon in the reparametrised system is the reparametrised tail of that coupon. -/
@[simp] theorem reparam_apply (h : ∀ c, (τ c).IsReparam (φ c) (d' c) (m' c))
    (c : Fin D.graph.coupons) : reparam h c = (τ c).reparam (h c) := rfl

/-- The changes of parameter carry the fan of a coupon for the reparametrised system into its
fan for the system. -/
theorem mem_fan_of_mem_fan_reparam (h : ∀ c, (τ c).IsReparam (φ c) (d' c) (m' c))
    {c : Fin D.graph.coupons} {q : ℝ × ℝ} (hq : q ∈ (reparam h).fan c) :
    (q.1, φ c q) ∈ τ.fan c := by
  obtain ⟨ℓ, hq⟩ := mem_iUnion.1 hq
  obtain ⟨rfl, ⟨θ, s⟩, ⟨hθ, hs⟩, rfl⟩ := mem_iUnion.1 hq
  have hcol : (reparam h).fanColumn ℓ θ = τ.fanColumn ℓ θ := rfl
  simp only [hcol] at hθ hs ⊢
  rcases le_or_gt s (D.legTimeAt ℓ) with hle | hgt
  · have hsq := τ.legCurveAt_fanColumn_mem_unitSquare ℓ hθ ⟨hs.1, hle⟩
    rw [(h ℓ.coupon).apply_of_nonneg hsq.2.1]
    refine mem_iUnion.2 ⟨ℓ, mem_iUnion.2 ⟨rfl, (θ, s), ⟨hθ, hs.1, ?_⟩, rfl⟩⟩
    rw [τ.legTime_eq_legTimeAt]
    linarith [(τ ℓ.coupon).depth_pos]
  · rw [legTime_eq_legTimeAt] at hs
    have hd : (reparam h ℓ.coupon).depth = d' ℓ.coupon := rfl
    rw [hd] at hs
    rw [D.legCurveAt_of_ge ℓ _ hgt.le]
    have hφ := (h ℓ.coupon).mem_Icc (x := τ.fanColumn ℓ θ) (t := D.legTimeAt ℓ - s)
      ⟨by linarith [hs.2], by linarith⟩
    have h0 := D.legTimeAt_nonneg ℓ
    refine mem_iUnion.2 ⟨ℓ, mem_iUnion.2 ⟨rfl,
      (θ, D.legTimeAt ℓ - φ ℓ.coupon (τ.fanColumn ℓ θ, D.legTimeAt ℓ - s)),
      ⟨hθ, by simp only; linarith [hφ.2], ?_⟩, ?_⟩⟩
    · rw [τ.legTime_eq_legTimeAt]
      simp only
      linarith [hφ.1]
    · simp only
      rw [D.legCurveAt_of_ge ℓ _ (by linarith [hφ.2])]
      congr 1
      ring

/-- **Reparametrising the columns keeps a system of tails clear for all narrower bands.** -/
theorem IsFanClear.reparam (hτ : τ.IsFanClear)
    (h : ∀ c, (τ c).IsReparam (φ c) (d' c) (m' c)) : (reparam h).IsFanClear where
  strand_notMem c r s hs := by
    rintro ⟨q, hq, e⟩
    exact hτ.strand_notMem c r s hs ⟨_, Tail.mem_band_of_mem_band_reparam (h c) hq, e⟩
  disjoint c c' hne := by
    rw [Set.disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', e⟩
    exact Set.disjoint_left.1 (hτ.disjoint c c' hne)
      ⟨_, Tail.mem_band_of_mem_band_reparam (h c) hq, rfl⟩
      ⟨_, mem_fan_of_mem_fan_reparam h hq', e⟩
  injOn c := by
    intro q hq q' hq' e
    have key : ∀ p ∈ (TailSystem.reparam h).fan c ∪ (TailSystem.reparam h c).band,
        (p.1, φ c p) ∈ τ.fan c ∪ (τ c).band := fun p hp =>
      hp.imp (mem_fan_of_mem_fan_reparam h) (Tail.mem_band_of_mem_band_reparam (h c))
    exact (h c).injective_map (hτ.injOn c (key q hq) (key q' hq') e)

/-- The tails of the reparametrised system descend if the tails of the system do. -/
theorem isMonotone_reparam (h : ∀ c, (τ c).IsReparam (φ c) (d' c) (m' c))
    (hmono : ∀ c, (τ c).IsMonotone) (c : Fin D.graph.coupons) : (reparam h c).IsMonotone :=
  Tail.isMonotone_reparam (h c) (hmono c)

/-- **Reparametrising the columns of the tails does not change the isotopy class of the cut.**
For all small splicing widths, the framed tangles of the diagram cut along a system of tails
that is clear for all narrower bands and along the system with the columns of its charts
reparametrised, to other depths, are isotopic with free ends. -/
theorem cutsIsotopic_reparam (hτ : τ.IsFanClear)
    (h : ∀ c, (τ c).IsReparam (φ c) (d' c) (m' c)) (hA : A.IsCentred) (hB : B.IsCentred) :
    CutsIsotopic τ (reparam h) (τ.bottom hτ.isClear.isSeparated)
      ((reparam h).bottom (hτ.reparam h).isClear.isSeparated) := by
  -- the families of changes of parameter
  have hfam : ∀ c, ∃ Ξ : ℝ × (ℝ × ℝ) → ℝ, ContDiff ℝ ∞ Ξ ∧
      (∀ s : ℝ, (τ c).IsReparam (fun q => Ξ (s, q))
        ((τ c).depth + Real.smoothTransition s * (d' c - (τ c).depth)) (m' c / 2)) ∧
      (∀ q : ℝ × ℝ, Ξ (0, q) = q.2) ∧ ∀ q : ℝ × ℝ, Ξ (1, q) = φ c q := by
    intro c
    obtain ⟨Ξ, hΞs, hΞpos, hΞtop, hΞbot, hΞ0, hΞ1⟩ :=
      LevelReparam.exists_reparam_family (h c).contDiff (h c).pos (b₂ := -(m' c / 2))
        (t₀ := m' c - d' c) (δ := d' c - (τ c).depth)
        (fun q hq => (h c).top q (by linarith [(h c).margin_pos]))
        (fun q hq => by rw [(h c).bot q hq]; ring)
    have hm := (h c).margin_pos
    refine ⟨Ξ, hΞs, fun s => ⟨hΞs.comp (contDiff_const.prodMk contDiff_id), hΞpos s,
      by linarith, ?_, by linarith [(h c).margin_le], fun q hq => hΞtop s q hq.le,
      fun q hq => ?_⟩, hΞ0 0 le_rfl, hΞ1 1 le_rfl⟩
    · have h0 := Real.smoothTransition.nonneg s
      have h1 := Real.smoothTransition.le_one s
      have hd1 : m' c / 2 < (τ c).depth := by
        linarith [(h c).margin_le, (τ c).margin_lt]
      have hd2 : m' c / 2 < d' c := by linarith [(h c).margin_lt]
      have e : (τ c).depth + Real.smoothTransition s * (d' c - (τ c).depth) - m' c / 2 =
          (1 - Real.smoothTransition s) * ((τ c).depth - m' c / 2) +
            Real.smoothTransition s * (d' c - m' c / 2) := by ring
      have h2 : 0 ≤ (1 - Real.smoothTransition s) * ((τ c).depth - m' c / 2) :=
        mul_nonneg (by linarith) (by linarith)
      have h3 : 0 ≤ Real.smoothTransition s * (d' c - m' c / 2) :=
        mul_nonneg h0 (by linarith)
      rcases eq_or_lt_of_le h0 with h4 | h4
      · rw [← h4, zero_mul, add_zero]
        exact hd1
      · have h5 : 0 < Real.smoothTransition s * (d' c - m' c / 2) :=
          mul_pos h4 (by linarith)
        linarith
    · rw [hΞbot s q (by linarith)]
      ring
  choose Ξ hΞs hΞ hΞ0 hΞ1 using hfam
  -- the family of systems of tails
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ → D.TailSystem, σ = fun s => reparam fun c => hΞ c s := ⟨_, rfl⟩
  have hsmooth : IsSmoothOn σ (Ioo (-1 : ℝ) 2) := by
    rw [hσ]
    refine ⟨fun c => ?_, fun _ => contDiffOn_const, fun _ => contDiffOn_const, fun c => ?_⟩
    · have h1 : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => (τ c).chart (p.2.1, Ξ c (p.1, p.2)) :=
        (τ c).chart_contDiff.comp ((contDiff_fst.comp contDiff_snd).prodMk
          ((hΞs c).comp (contDiff_fst.prodMk contDiff_snd)))
      exact h1.contDiffOn
    · have h1 : ContDiff ℝ ∞ fun s : ℝ =>
          (τ c).depth + Real.smoothTransition s * (d' c - (τ c).depth) :=
        contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
      exact h1.contDiffOn
  have hclear : ∀ s, (σ s).IsFanClear := fun s => by
    rw [hσ]
    exact hτ.reparam fun c => hΞ c s
  have key := hsmooth.cutsIsotopic_of_isSeparated (fun s _ => (hclear s).isClear.isSeparated)
    hA hB (s := 0) (s' := 1) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hσc : ∀ s c, σ s c = (τ c).reparam (hΞ c s) := fun s c => by rw [hσ]; rfl
  have e0 : ∀ δ, (σ 0).cutStrand δ = τ.cutStrand δ ∧ (σ 0).cutFraming δ = τ.cutFraming δ := by
    intro δ
    refine cutStrand_congr (τ := σ 0) (τ' := τ) (fun c => ⟨?_, ?_, ?_, ?_⟩) δ
    · funext q
      rw [hσc, Tail.reparam_chart, hΞ0 c q]
    · rw [hσc, Tail.reparam_column]
    · rw [hσc, Tail.reparam_halfWidth]
    · rw [hσc, Tail.reparam_depth, Real.smoothTransition.zero, zero_mul, add_zero]
  have e1 : ∀ δ, (σ 1).cutStrand δ = (reparam h).cutStrand δ ∧
      (σ 1).cutFraming δ = (reparam h).cutFraming δ := by
    intro δ
    refine cutStrand_congr (τ := σ 1) (τ' := reparam h) (fun c => ⟨?_, ?_, ?_, ?_⟩) δ
    · funext q
      rw [hσc, Tail.reparam_chart, hΞ1 c q]
      rfl
    · rw [hσc, Tail.reparam_column]
      rfl
    · rw [hσc, Tail.reparam_halfWidth]
      rfl
    · rw [hσc, Tail.reparam_depth, Real.smoothTransition.one, one_mul]
      show (τ c).depth + (d' c - (τ c).depth) = d' c
      ring
  have hfeet : ∀ s, (σ s).feet = τ.feet := fun s => by rw [hσ]; rfl
  have hfeet' : (reparam h).feet = τ.feet := rfl
  refine key.congr e0 e1 (Boundary.eq_of_pts_eq ?_) (Boundary.eq_of_pts_eq ?_)
  · rw [bottom_pts, bottom_pts, hfeet]
  · rw [bottom_pts, bottom_pts, hfeet, hfeet']

end TailSystem

end Diagram

end RibbonGraphB

end
