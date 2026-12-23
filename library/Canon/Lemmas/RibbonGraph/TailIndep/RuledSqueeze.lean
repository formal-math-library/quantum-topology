/-
Squeezing the rows of a ruled tail: the band of a clear system, thin tubes around a core, and
the isotopies of the cuts along systems with shortened rows.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.GenericRuled

/-!
# Squeezing the rows of a ruled tail

The rows of a replaced ruled tail of a system of tails are shortened by a factor `μ` with
values in `(0, 1]` that depends smoothly on the height: the continuations of the legs of the
coupon are drawn towards the core of the tail. They stay in the band of the replaced tail, so
that the cuts along the two systems have isotopic tangles as soon as this band avoids the rest
of the cut; for a clear system it does.

Where the rows are short, the continuations run in a thin tube around the core. A compact
piece of the core that misses the rest of the cut has such a tube that misses it as well.
Inside it the rows can be turned: two replacements with the same core, whose rows have
continuous angles with the same values at the two ends and differ only over this piece, have
isotopic cuts once both rows are shortened enough there.

## Main results

* `RibbonGraphB.Diagram.TailSystem.IsClear.band_notMem_staticSet`: the lower part of the band
  of a ruled tail of a clear system misses the ribbons of the diagram, the continuations of
  the other coupons and the upper parts of the continuations of the coupon.
* `RibbonGraphB.Diagram.TailSystem.IsClear.update_rule_of_tube`: the criterion of separation
  for a replacement that shortens the rows of a clear system outside a set of heights and
  whose continuations run in a tube that avoids the rest of the cut at the other heights.
* `RibbonGraphB.Diagram.TailSystem.exists_pos_forall_atHeight_add_notMem_staticSet`: a compact
  piece of a core that misses the rest of the cut has a tube that misses it.
* `RibbonGraphB.Diagram.TailSystem.cutsIsotopic_update_rule_smul`: the cuts along a replacement
  of a ruled tail and along the replacement with the rows shortened are isotopic, if the band
  of the replacement avoids the rest of the cut.
* `RibbonGraphB.Diagram.TailSystem.exists_pos_forall_cutsIsotopic_update_rule_rows`: the
  cuts along two replacements with the same core and with rows of the same angles at both
  ends are isotopic, once the rows are shortened enough where they differ.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- The sup norm of a plane vector is at most its Euclidean length. -/
theorem norm_le_sqrt_sq_add_sq (v : ℝ × ℝ) : ‖v‖ ≤ √(v.1 ^ 2 + v.2 ^ 2) := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (Real.abs_le_sqrt (by nlinarith [sq_nonneg v.2]))
    (Real.abs_le_sqrt (by nlinarith [sq_nonneg v.1]))

/-- A compact piece of a curve in the open square has a neighbourhood of constant radius in
the open square. -/
theorem exists_pos_forall_add_mem_openSquare {K : ℝ → ℝ × ℝ} (hK : Continuous K) {Z : Set ℝ}
    (hZ : IsCompact Z) (hsq : ∀ z ∈ Z, K z ∈ openSquare) :
    ∃ d > 0, ∀ z ∈ Z, ∀ v : ℝ × ℝ, √(v.1 ^ 2 + v.2 ^ 2) ≤ d → K z + v ∈ openSquare := by
  have hopen : IsOpen openSquare := isOpen_Ioo.prod isOpen_Ioo
  obtain ⟨δ, hδ, hthick⟩ := (hZ.image hK).exists_thickening_subset_open hopen
    (image_subset_iff.2 hsq)
  refine ⟨δ / 2, half_pos hδ, fun z hz v hv => hthick (Metric.mem_thickening_iff.2
    ⟨K z, mem_image_of_mem K hz, ?_⟩)⟩
  rw [dist_eq_norm, add_sub_cancel_left]
  linarith [norm_le_sqrt_sq_add_sq v]

/-- Continuous angles of two rows of plane vectors that have the same vectors, none of them
zero, over an interval agree at one end of the interval if and only if they agree at the other
end. -/
theorem angle_eq_iff_of_eqOn {w₀ w₁ : ℝ → ℝ × ℝ} {θ₀ θ₁ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hθ₀ : ContinuousOn θ₀ (Icc a b)) (hθ₁ : ContinuousOn θ₁ (Icc a b))
    (ha₀ : ∀ z ∈ Icc a b,
      w₀ z = (rowLength w₀ z * Real.cos (θ₀ z), rowLength w₀ z * Real.sin (θ₀ z)))
    (ha₁ : ∀ z ∈ Icc a b,
      w₁ z = (rowLength w₁ z * Real.cos (θ₁ z), rowLength w₁ z * Real.sin (θ₁ z)))
    (hne : ∀ z ∈ Icc a b, w₀ z ≠ 0) (hw : ∀ z ∈ Icc a b, w₀ z = w₁ z) :
    θ₀ a = θ₁ a ↔ θ₀ b = θ₁ b := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hint : ∀ t ∈ Icc a b, ∃ k : ℤ, (θ₀ t - θ₁ t) / (2 * Real.pi) = k := by
    intro t ht
    have hr : rowLength w₀ t ≠ 0 := (Real.sqrt_pos.2 (sq_add_sq_pos_of_ne_zero (hne t ht))).ne'
    have e : rowLength w₁ t = rowLength w₀ t := by
      unfold rowLength
      rw [hw t ht]
    have h1 := ha₀ t ht
    rw [hw t ht, ha₁ t ht, e] at h1
    obtain ⟨k, hk⟩ := exists_int_of_polar_eq hr h1
    refine ⟨-k, ?_⟩
    have h2 : θ₀ t - θ₁ t = -(θ₁ t - θ₀ t) := by ring
    rw [h2, hk]
    push_cast
    field_simp
  have key := eq_of_continuousOn_of_forall_exists_int hab
    ((hθ₀.sub hθ₁).div_const (2 * Real.pi)) hint
  have key' : θ₀ a - θ₁ a = θ₀ b - θ₁ b := by
    have := congrArg (fun x => x * (2 * Real.pi)) key
    simpa [div_mul_cancel₀ _ hpi] using this
  constructor
  · intro h
    linarith
  · intro h
    linarith

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

variable {τ : D.TailSystem} {c : Fin D.graph.coupons} {t₁ : ℝ} {K w : ℝ → ℝ × ℝ}

/-- Isotopy of the cuts along two separated systems of tails is carried along equalities of
the systems. -/
theorem CutsIsotopic.of_eq {σ σ' ρ ρ' : D.TailSystem} (e : σ = ρ) (e' : σ' = ρ')
    {hσ : σ.IsSeparated} {hσ' : σ'.IsSeparated}
    (H : CutsIsotopic σ σ' (σ.bottom hσ) (σ'.bottom hσ')) (hρ : ρ.IsSeparated)
    (hρ' : ρ'.IsSeparated) : CutsIsotopic ρ ρ' (ρ.bottom hρ) (ρ'.bottom hρ') := by
  subst e e'
  exact H

/-! ### The band of a clear system -/

/-- In a clear system of tails, a point of the band of the coupon `c` below the height `z₁` of
the band is not in the set that the lower parts of the continuations of `c` have to avoid: the
band misses the ribbons of the diagram, the continuations of the other coupons and the upper
parts of the continuations of `c`. -/
theorem IsClear.chart_notMem_staticSet (hτ : τ.IsClear) {z₁ : ℝ} {q : ℝ × ℝ}
    (hq : q ∈ (τ c).band) (h1 : q.2 + (τ c).depth < z₁) :
    (τ c).chart q ∉ τ.staticSet c z₁ := by
  rintro ((hr | hc) | hu)
  · simp only [mem_iUnion] at hr
    obtain ⟨r, s, hs, e⟩ := hr
    exact hτ.strand_notMem c r s hs ⟨q, hq, e.symm⟩
  · simp only [mem_iUnion] at hc
    obtain ⟨c', hne, q', hq', e⟩ := hc
    exact disjoint_left.1 (hτ.disjoint c c' hne.symm) ⟨q, hq, rfl⟩ ⟨q', hq', e⟩
  · obtain ⟨q', ⟨hq', h1'⟩, e⟩ := hu
    obtain rfl := hτ.injOn c (Or.inl hq') (Or.inr hq) e
    linarith

/-- The lower part of the band of a ruled tail of a clear system of tails, the points
`(K z + ξ • w z, z)` over the heights `z` below `z₁` with offsets `ξ` of at most half the
width of the band, misses the ribbons of the diagram, the continuations of the other coupons
and the upper parts of the continuations of the coupon. -/
theorem IsClear.band_notMem_staticSet (hτ : τ.IsClear) (h : (τ c).IsRuled t₁ K w) {z₁ : ℝ}
    (hz₁ : z₁ ≤ t₁ + (τ c).depth) {z : ℝ} (hz : z ∈ Ico 0 z₁) {ξ : ℝ}
    (hξ : ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth) :
    atHeight (K z + ξ • w z) z ∉ τ.staticSet c z₁ := by
  have hd := h.lt_zero
  have hq : ((τ c).column + ξ, z - (τ c).depth) ∈ (τ c).band :=
    ⟨⟨by simp only; linarith [hξ.1], by simp only; linarith [hξ.2]⟩,
      ⟨by simp only; linarith [hz.1], by simp only; linarith [hz.2]⟩⟩
  have e : (τ c).chart ((τ c).column + ξ, z - (τ c).depth) = atHeight (K z + ξ • w z) z := by
    rw [h.chart_eq _ (by simp only; linarith [hz.2]), ruledChart]
    simp only [sub_add_cancel, add_sub_cancel_left]
  rw [← e]
  exact hτ.chart_notMem_staticSet hq (by simp only; linarith [hz.2])

section Rule

variable (h : (τ c).IsRuled t₁ K w) {K' w' : ℝ → ℝ × ℝ} (hK' : ContDiff ℝ ∞ K')
  (hw' : ContDiff ℝ ∞ w') {z₁ m : ℝ} (hz₁ : z₁ < t₁ + (τ c).depth)
  (htop : ∀ z, z₁ ≤ z → K' z = K z ∧ w' z = w z) (hm : 0 < m)
  (hfoot : ∀ z, z < m → K' z = K z ∧ w' z = w z) (hrow : ∀ z ∈ Icc 0 z₁, w' z ≠ 0)
  (hsq : ∀ z ∈ Ioc 0 z₁, ∀ ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth,
    K' z + ξ • w' z ∈ openSquare)

/-- **The criterion of separation in a tube.** Let the core and the rows of a ruled tail of a
clear system of tails be replaced between the heights `m` and `z₁`. The new system is
separated if, at these heights, outside an interval `[m', z₀]` the core is not changed and the
new row is the old one shortened, and at the heights of the interval the disc around the point
of the new core whose radius is half the width of the band times a bound `ρ` of the length of
the new row avoids the ribbons of the diagram, the continuations of the other coupons and the
upper parts of the continuations of the coupon. -/
theorem IsClear.update_rule_of_tube (hτ : τ.IsClear) {m' z₀ : ℝ}
    (hout : ∀ z ∈ Ico m z₁, z ∉ Icc m' z₀ → K' z = K z ∧ ∃ a : ℝ, |a| ≤ 1 ∧ w' z = a • w z)
    {ρ : ℝ → ℝ} (hle : ∀ z ∈ Ico m z₁, z ∈ Icc m' z₀ → √((w' z).1 ^ 2 + (w' z).2 ^ 2) ≤ ρ z)
    (hmiss : ∀ z ∈ Ico m z₁, z ∈ Icc m' z₀ → ∀ v : ℝ × ℝ,
      √(v.1 ^ 2 + v.2 ^ 2) ≤ (τ c).halfWidth * ρ z → atHeight (K' z + v) z ∉ τ.staticSet c z₁) :
    TailSystem.IsSeparated
      (Function.update τ c ((τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq)) := by
  refine hτ.isSeparated.update_rule h hK' hw' hz₁ htop hm hfoot hrow hsq fun ℓ hℓ z hz => ?_
  have hcol := τ.legColumn_mem ℓ
  rw [hℓ] at hcol
  have hξ : |τ.legColumn ℓ - (τ c).column| ≤ (τ c).halfWidth :=
    abs_le.2 ⟨by linarith [hcol.1], by linarith [hcol.2]⟩
  by_cases hin : z ∈ Icc m' z₀
  · refine hmiss z hz hin _ ?_
    rw [sqrt_smul_sq_add_sq]
    exact mul_le_mul hξ (hle z hz hin) (Real.sqrt_nonneg _) (τ c).halfWidth_pos.le
  · obtain ⟨eK, a, ha, ew⟩ := hout z hz hin
    rw [eK, ew, smul_smul]
    refine hτ.band_notMem_staticSet h hz₁.le ⟨hm.le.trans hz.1, hz.2⟩ (abs_le.1 ?_)
    rw [abs_mul]
    calc |τ.legColumn ℓ - (τ c).column| * |a| ≤ (τ c).halfWidth * 1 :=
          mul_le_mul hξ ha (abs_nonneg _) (τ c).halfWidth_pos.le
      _ = (τ c).halfWidth := mul_one _

end Rule

/-! ### Tubes around a core -/

/-- **A core that misses the rest of the cut has a tube that misses it.** If the points
`(K z, z)` of a continuous curve over a compact set of heights are not in the set that the
lower parts of the continuations of the coupon `c` have to avoid, then for some `d > 0` the
points `(K z + v, z)` with `v` of length at most `d` are not in it either. -/
theorem exists_pos_forall_atHeight_add_notMem_staticSet (τ : D.TailSystem)
    (c : Fin D.graph.coupons) {K : ℝ → ℝ × ℝ} (hK : Continuous K) {Z : Set ℝ}
    (hZ : IsCompact Z) {z₁ : ℝ} (hmid : ∀ z ∈ Z, atHeight (K z) z ∉ τ.staticSet c z₁) :
    ∃ d > 0, ∀ z ∈ Z, ∀ v : ℝ × ℝ, √(v.1 ^ 2 + v.2 ^ 2) ≤ d →
      atHeight (K z + v) z ∉ τ.staticSet c z₁ := by
  have hcont : Continuous fun z : ℝ => atHeight (K z) z :=
    hK.fst.prodMk (hK.snd.prodMk continuous_id)
  have hdisj : Disjoint ((fun z : ℝ => atHeight (K z) z) '' Z) (τ.staticSet c z₁) := by
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hx
    exact hmid z hz hx
  obtain ⟨r, hr, hdist⟩ := TailIndep.exists_pos_forall_le_dist (hZ.image hcont)
    (τ.isCompact_staticSet c z₁).isClosed hdisj
  refine ⟨r / 2, half_pos hr, fun z hz v hv hmem => ?_⟩
  have h1 := hdist _ (mem_image_of_mem _ hz) _ hmem
  have e : atHeight (K z) z - atHeight (K z + v) z = atHeight (-v) 0 := by
    ext <;> simp [atHeight]
  rw [dist_eq_norm, e, norm_atHeight_zero, norm_neg] at h1
  linarith [norm_le_sqrt_sq_add_sq v]

/-! ### Shortening the rows -/

/-- **Shortening the rows of a replaced ruled tail.** Let the core and the rows of a ruled tail
of a separated system of tails be replaced by a core `K'` and rows `w'`, and also by `K'` and
the rows `μ • w'`, for a smooth function `μ` of the height with values in `(0, 1]`. If the
lower part of the band of the first replacement avoids the ribbons of the diagram, the
continuations of the other coupons and the upper parts of the continuations of the coupon,
then both systems are separated and the diagrams cut along them have isotopic tangles: the
shortened continuations stay in the band. -/
theorem cutsIsotopic_update_rule_smul (hτ : τ.IsSeparated) (h : (τ c).IsRuled t₁ K w)
    {K' w' : ℝ → ℝ × ℝ} (hK' : ContDiff ℝ ∞ K') (hw' : ContDiff ℝ ∞ w') {z₁ m : ℝ}
    (hz₁ : z₁ < t₁ + (τ c).depth) (htop : ∀ z, z₁ ≤ z → K' z = K z ∧ w' z = w z) (hm : 0 < m)
    (hfoot : ∀ z, z < m → K' z = K z ∧ w' z = w z) (hrow : ∀ z ∈ Icc 0 z₁, w' z ≠ 0)
    (hsq : ∀ z ∈ Ioc 0 z₁, ∀ ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth,
      K' z + ξ • w' z ∈ openSquare)
    (hband : ∀ z ∈ Ico m z₁, ∀ ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth,
      atHeight (K' z + ξ • w' z) z ∉ τ.staticSet c z₁)
    {μ : ℝ → ℝ} (hμ : ContDiff ℝ ∞ μ) (hμ0 : ∀ z, 0 < μ z) (hμ1 : ∀ z, μ z ≤ 1)
    (htop' : ∀ z, z₁ ≤ z → K' z = K z ∧ μ z • w' z = w z)
    (hfoot' : ∀ z, z < m → K' z = K z ∧ μ z • w' z = w z)
    (hrow' : ∀ z ∈ Icc 0 z₁, μ z • w' z ≠ 0)
    (hsq' : ∀ z ∈ Ioc 0 z₁, ∀ ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth,
      K' z + ξ • μ z • w' z ∈ openSquare)
    (hA : A.IsCentred) (hB : B.IsCentred) :
    ∃ (hs : TailSystem.IsSeparated
        (Function.update τ c ((τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq)))
      (hs' : TailSystem.IsSeparated (Function.update τ c ((τ c).rule h K' (fun z => μ z • w' z)
        hK' (hμ.smul hw') hz₁ htop' hm hfoot' hrow' hsq'))),
      CutsIsotopic
        (Function.update τ c ((τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq))
        (Function.update τ c ((τ c).rule h K' (fun z => μ z • w' z)
          hK' (hμ.smul hw') hz₁ htop' hm hfoot' hrow' hsq'))
        (TailSystem.bottom _ hs) (TailSystem.bottom _ hs') := by
  -- the factor grows from `1` to `μ`
  have ha0 : ∀ p : ℝ × ℝ, 0 < 1 + Real.smoothTransition p.1 * (μ p.2 - 1) := fun p => by
    nlinarith [Real.smoothTransition.nonneg p.1, Real.smoothTransition.le_one p.1, hμ0 p.2,
      hμ1 p.2]
  have ha1 : ∀ p : ℝ × ℝ, 1 + Real.smoothTransition p.1 * (μ p.2 - 1) ≤ 1 := fun p => by
    nlinarith [Real.smoothTransition.nonneg p.1, Real.smoothTransition.le_one p.1, hμ0 p.2,
      hμ1 p.2]
  -- the offsets of the shortened continuations are offsets of the band
  have hoff : ∀ (p : ℝ × ℝ) (ξ : ℝ), ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth →
      ξ * (1 + Real.smoothTransition p.1 * (μ p.2 - 1)) ∈
        Icc (-(τ c).halfWidth) (τ c).halfWidth := by
    intro p ξ hξ
    refine abs_le.1 ?_
    rw [abs_mul, abs_of_pos (ha0 p)]
    calc |ξ| * (1 + Real.smoothTransition p.1 * (μ p.2 - 1)) ≤ (τ c).halfWidth * 1 :=
          mul_le_mul (abs_le.2 hξ) (ha1 p) (ha0 p).le (τ c).halfWidth_pos.le
      _ = (τ c).halfWidth := mul_one _
  have hKc : ContDiff ℝ ∞ fun p : ℝ × ℝ => K' p.2 := hK'.comp contDiff_snd
  have hW : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (1 + Real.smoothTransition p.1 * (μ p.2 - 1)) • w' p.2 :=
    (contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((hμ.comp contDiff_snd).sub contDiff_const))).smul (hw'.comp contDiff_snd)
  have hkey : ∀ p : ℝ × ℝ, μ p.2 • w' p.2 = w' p.2 →
      (1 + Real.smoothTransition p.1 * (μ p.2 - 1)) • w' p.2 = w' p.2 := by
    intro p e
    have e' : (1 + Real.smoothTransition p.1 * (μ p.2 - 1)) • w' p.2 =
        w' p.2 + Real.smoothTransition p.1 • (μ p.2 • w' p.2 - w' p.2) := by
      module
    rw [e', e, sub_self, smul_zero, add_zero]
  have htopF : ∀ p : ℝ × ℝ, z₁ ≤ p.2 → K' p.2 = K p.2 ∧
      (1 + Real.smoothTransition p.1 * (μ p.2 - 1)) • w' p.2 = w p.2 := fun p hp =>
    ⟨(htop p.2 hp).1,
      (hkey p ((htop' p.2 hp).2.trans (htop p.2 hp).2.symm)).trans (htop p.2 hp).2⟩
  have hfootF : ∀ p : ℝ × ℝ, p.2 < m → K' p.2 = K p.2 ∧
      (1 + Real.smoothTransition p.1 * (μ p.2 - 1)) • w' p.2 = w p.2 := fun p hp =>
    ⟨(hfoot p.2 hp).1,
      (hkey p ((hfoot' p.2 hp).2.trans (hfoot p.2 hp).2.symm)).trans (hfoot p.2 hp).2⟩
  have hrowF : ∀ p : ℝ × ℝ, p.2 ∈ Icc 0 z₁ →
      (1 + Real.smoothTransition p.1 * (μ p.2 - 1)) • w' p.2 ≠ 0 := fun p hp =>
    smul_ne_zero (ha0 p).ne' (hrow p.2 hp)
  have hsqF : ∀ p : ℝ × ℝ, p.2 ∈ Ioc 0 z₁ → ∀ ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth,
      K' p.2 + ξ • (1 + Real.smoothTransition p.1 * (μ p.2 - 1)) • w' p.2 ∈ openSquare := by
    intro p hp ξ hξ
    rw [smul_smul]
    exact hsq p.2 hp _ (hoff p ξ hξ)
  have hsep : ∀ s ∈ Ioo (-1 : ℝ) 2,
      (ruleFamily h hKc hW hz₁ htopF hm hfootF hrowF hsqF s).IsSeparated := fun s _ =>
    hτ.update_rule h _ _ hz₁ _ hm _ _ _ fun ℓ hℓ z hz => by
      have hcol := τ.legColumn_mem ℓ
      rw [hℓ] at hcol
      rw [smul_smul]
      exact hband z hz _ (hoff (s, z) _ ⟨by linarith [hcol.1], by linarith [hcol.2]⟩)
  have key := cutsIsotopic_ruleFamily h hKc hW hz₁ htopF hm hfootF hrowF hsqF hsep hA hB
    (s := 0) (s' := 1) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  -- the two ends of the family
  have e0 : ruleFamily h hKc hW hz₁ htopF hm hfootF hrowF hsqF 0 =
      Function.update τ c ((τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq) :=
    congrArg (Function.update τ c) (Tail.rule_congr h rfl
      (funext fun z => by simp [Real.smoothTransition.zero]) _ _ hz₁ _ hm _ _ _ _ _ _ _ _ _)
  have e1 : ruleFamily h hKc hW hz₁ htopF hm hfootF hrowF hsqF 1 = Function.update τ c
      ((τ c).rule h K' (fun z => μ z • w' z) hK' (hμ.smul hw') hz₁ htop' hm hfoot' hrow' hsq') :=
    congrArg (Function.update τ c) (Tail.rule_congr h rfl
      (funext fun z => by simp [Real.smoothTransition.one]) _ _ hz₁ _ hm _ _ _ _ _ _ _ _ _)
  have hs0 := hsep 0 ⟨by norm_num, by norm_num⟩
  have hs1 := hsep 1 ⟨by norm_num, by norm_num⟩
  rw [e0] at hs0
  rw [e1] at hs1
  exact ⟨hs0, hs1, CutsIsotopic.of_eq e0 e1 key hs0 hs1⟩

/-! ### Turning short rows -/

/-- **Turning the rows of a ruled tail where they are short.** Let `τ` be a separated system of
tails with a ruled tail, let `K₁` be a new core and let `w₀` and `w₁` be two rows that differ
only over the heights between `m'` and `z₀`, and that have continuous angles on the replaced
interval of heights `[0, z₁]` with the same values at `0` and at `z₁`. Suppose that over the
heights of `[m', z₀]` the core `K₁` lies over the open square and avoids the ribbons of the
diagram, the continuations of the other coupons and the upper parts of the continuations of
the coupon. Then there is an `ε > 0` such that, for every positive function `μ` of the height
with values at most `ε` on `[m', z₀]`: if the system with the core `K₁` and the rows `μ • w₀`
is separated, so is the system with the core `K₁` and the rows `μ • w₁`, and the diagrams cut
along the two systems have isotopic tangles. -/
theorem exists_pos_forall_cutsIsotopic_update_rule_rows (hτ : τ.IsSeparated)
    (h : (τ c).IsRuled t₁ K w) {K₁ w₀ w₁ : ℝ → ℝ × ℝ} (hK₁ : ContDiff ℝ ∞ K₁)
    (hw₀ : ContDiff ℝ ∞ w₀) (hw₁ : ContDiff ℝ ∞ w₁) {z₁ m m' z₀ : ℝ}
    (hz₁ : z₁ < t₁ + (τ c).depth) (hm : 0 < m) (hw : ∀ z, z ∉ Ioo m' z₀ → w₁ z = w₀ z)
    (hmid : ∀ z ∈ Icc m' z₀, atHeight (K₁ z) z ∉ τ.staticSet c z₁)
    (hsqK : ∀ z ∈ Icc m' z₀, K₁ z ∈ openSquare)
    {θ₀ θ₁ : ℝ → ℝ} (hθ₀ : ContinuousOn θ₀ (Icc 0 z₁)) (hθ₁ : ContinuousOn θ₁ (Icc 0 z₁))
    (ha₀ : ∀ z ∈ Icc 0 z₁,
      w₀ z = (rowLength w₀ z * Real.cos (θ₀ z), rowLength w₀ z * Real.sin (θ₀ z)))
    (ha₁ : ∀ z ∈ Icc 0 z₁,
      w₁ z = (rowLength w₁ z * Real.cos (θ₁ z), rowLength w₁ z * Real.sin (θ₁ z)))
    (he0 : θ₀ 0 = θ₁ 0) (he1 : θ₀ z₁ = θ₁ z₁) (hA : A.IsCentred) (hB : B.IsCentred) :
    ∃ ε > 0, ∀ {μ : ℝ → ℝ} (hμ : ContDiff ℝ ∞ μ), (∀ z, 0 < μ z) →
      (∀ z ∈ Icc m' z₀, μ z ≤ ε) →
      ∀ (htop₀ : ∀ z, z₁ ≤ z → K₁ z = K z ∧ μ z • w₀ z = w z)
        (hfoot₀ : ∀ z, z < m → K₁ z = K z ∧ μ z • w₀ z = w z)
        (hrow₀ : ∀ z ∈ Icc 0 z₁, μ z • w₀ z ≠ 0)
        (hsq₀ : ∀ z ∈ Ioc 0 z₁, ∀ ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth,
          K₁ z + ξ • μ z • w₀ z ∈ openSquare)
        (htop₁ : ∀ z, z₁ ≤ z → K₁ z = K z ∧ μ z • w₁ z = w z)
        (hfoot₁ : ∀ z, z < m → K₁ z = K z ∧ μ z • w₁ z = w z)
        (hrow₁ : ∀ z ∈ Icc 0 z₁, μ z • w₁ z ≠ 0)
        (hsq₁ : ∀ z ∈ Ioc 0 z₁, ∀ ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth,
          K₁ z + ξ • μ z • w₁ z ∈ openSquare)
        (hs₀ : TailSystem.IsSeparated (Function.update τ c ((τ c).rule h K₁
          (fun z => μ z • w₀ z) hK₁ (hμ.smul hw₀) hz₁ htop₀ hm hfoot₀ hrow₀ hsq₀))),
        ∃ hs₁ : TailSystem.IsSeparated (Function.update τ c ((τ c).rule h K₁
            (fun z => μ z • w₁ z) hK₁ (hμ.smul hw₁) hz₁ htop₁ hm hfoot₁ hrow₁ hsq₁)),
          CutsIsotopic
            (Function.update τ c ((τ c).rule h K₁ (fun z => μ z • w₀ z) hK₁ (hμ.smul hw₀) hz₁
              htop₀ hm hfoot₀ hrow₀ hsq₀))
            (Function.update τ c ((τ c).rule h K₁ (fun z => μ z • w₁ z) hK₁ (hμ.smul hw₁) hz₁
              htop₁ hm hfoot₁ hrow₁ hsq₁))
            (TailSystem.bottom _ hs₀) (TailSystem.bottom _ hs₁) := by
  have hout : ∀ z, z ≤ m' ∨ z₀ ≤ z → w₀ z = w₁ z := fun z hz =>
    (hw z fun hz' => hz.elim (fun h1 => absurd hz'.1 (not_lt.2 h1))
      fun h1 => absurd hz'.2 (not_lt.2 h1)).symm
  -- the tube around the core over `[m', z₀]`
  obtain ⟨d₁, hd₁, hmiss₁⟩ := exists_pos_forall_atHeight_add_notMem_staticSet τ c
    hK₁.continuous (isCompact_Icc (a := m') (b := z₀)) hmid
  obtain ⟨d₂, hd₂, hsq₂⟩ := exists_pos_forall_add_mem_openSquare hK₁.continuous
    (isCompact_Icc (a := m') (b := z₀)) hsqK
  -- a bound of the lengths of the rows over `[m', z₀]`
  have hlc : ∀ {w' : ℝ → ℝ × ℝ}, Continuous w' → Continuous (rowLength w') := fun hw' =>
    (((continuous_fst.comp hw').pow 2).add ((continuous_snd.comp hw').pow 2)).sqrt
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := m') (b := z₀)).exists_bound_of_continuousOn
    ((hlc hw₀.continuous).max (hlc hw₁.continuous)).continuousOn
  have hhw := (τ c).halfWidth_pos
  have hM0 : 0 < |M| + 1 := by positivity
  refine ⟨min d₁ d₂ / ((τ c).halfWidth * (|M| + 1)), by positivity,
    fun {μ} hμ hμ0 hμε htop₀ hfoot₀ hrow₀ hsq₀ htop₁ hfoot₁ hrow₁ hsq₁ hs₀ => ?_⟩
  -- the lengths and the angles of the shortened rows
  have hlen : ∀ (w' : ℝ → ℝ × ℝ) (z : ℝ),
      rowLength (fun z => μ z • w' z) z = μ z * rowLength w' z := by
    intro w' z
    unfold rowLength
    rw [sqrt_smul_sq_add_sq, abs_of_pos (hμ0 z)]
  have hang : ∀ (w' : ℝ → ℝ × ℝ) (θ : ℝ → ℝ) (z : ℝ),
      w' z = (rowLength w' z * Real.cos (θ z), rowLength w' z * Real.sin (θ z)) →
      μ z • w' z = (rowLength (fun z => μ z • w' z) z * Real.cos (θ z),
        rowLength (fun z => μ z • w' z) z * Real.sin (θ z)) := by
    intro w' θ z e
    rw [hlen]
    conv_lhs => rw [e]
    ext <;> simp [mul_assoc]
  -- where the rows agree, so do their angles
  have hne₀ : ∀ z ∈ Icc 0 z₁, w₀ z ≠ 0 := fun z hz h0 => hrow₀ z hz (by rw [h0, smul_zero])
  have hagree : ∀ z ∈ Icc 0 z₁, z ≤ m' ∨ z₀ ≤ z →
      μ z • w₀ z = μ z • w₁ z ∧ θ₀ z = θ₁ z := by
    intro z hz hz'
    refine ⟨by rw [hout z hz'], ?_⟩
    rcases hz' with h1 | h1
    · have hsub : Icc 0 z ⊆ Icc 0 z₁ := Icc_subset_Icc le_rfl hz.2
      exact (angle_eq_iff_of_eqOn hz.1 (hθ₀.mono hsub) (hθ₁.mono hsub)
        (fun t ht => ha₀ t (hsub ht)) (fun t ht => ha₁ t (hsub ht))
        (fun t ht => hne₀ t (hsub ht)) fun t ht => hout t (Or.inl (ht.2.trans h1))).1 he0
    · have hsub : Icc z z₁ ⊆ Icc 0 z₁ := Icc_subset_Icc hz.1 le_rfl
      exact (angle_eq_iff_of_eqOn hz.2 (hθ₀.mono hsub) (hθ₁.mono hsub)
        (fun t ht => ha₀ t (hsub ht)) (fun t ht => ha₁ t (hsub ht))
        (fun t ht => hne₀ t (hsub ht)) fun t ht => hout t (Or.inr (h1.trans ht.1))).2 he1
  -- where they differ, the rows are short
  have hdisc : ∀ z ∈ Icc m' z₀, (τ c).halfWidth *
      max (rowLength (fun z => μ z • w₀ z) z) (rowLength (fun z => μ z • w₁ z) z) ≤
        min d₁ d₂ := by
    intro z hz
    rw [hlen, hlen, ← mul_max_of_nonneg _ _ (hμ0 z).le]
    have h1 : max (rowLength w₀ z) (rowLength w₁ z) ≤ |M| + 1 := by
      have := hM z hz
      rw [Real.norm_eq_abs] at this
      linarith [le_abs_self (max (rowLength w₀ z) (rowLength w₁ z)), le_abs_self M]
    have h2 : 0 ≤ max (rowLength w₀ z) (rowLength w₁ z) :=
      le_max_of_le_left (Real.sqrt_nonneg _)
    calc (τ c).halfWidth * (μ z * max (rowLength w₀ z) (rowLength w₁ z))
        ≤ (τ c).halfWidth * (min d₁ d₂ / ((τ c).halfWidth * (|M| + 1)) * (|M| + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hμε z hz) h1 h2 (by positivity)) hhw.le
      _ = min d₁ d₂ := by field_simp
  exact cutsIsotopic_update_rule_of_angle_of_tube hτ h hK₁ (hμ.smul hw₀) (hμ.smul hw₁) hz₁ htop₀
    htop₁ hm hfoot₀ hfoot₁ hrow₀ hrow₁ hsq₀ hsq₁ hs₀ hθ₀ hθ₁
    (fun z hz => hang w₀ θ₀ z (ha₀ z hz)) (fun z hz => hang w₁ θ₁ z (ha₁ z hz)) he0 he1
    (fun z hz => by
      by_cases hz' : z ≤ m' ∨ z₀ ≤ z
      · exact Or.inl (hagree z ⟨hz.1.le, hz.2⟩ hz')
      · push Not at hz'
        exact Or.inr fun v hv => hsq₂ z ⟨hz'.1.le, hz'.2.le⟩ v
          (hv.trans ((hdisc z ⟨hz'.1.le, hz'.2.le⟩).trans (min_le_right _ _))))
    (fun z hz => by
      by_cases hz' : z ≤ m' ∨ z₀ ≤ z
      · exact Or.inl (hagree z ⟨hm.le.trans hz.1, hz.2.le⟩ hz')
      · push Not at hz'
        exact Or.inr fun v hv => hmiss₁ z ⟨hz'.1.le, hz'.2.le⟩ v
          (hv.trans ((hdisc z ⟨hz'.1.le, hz'.2.le⟩).trans (min_le_left _ _))))
    hA hB

end TailSystem

end Diagram

end RibbonGraphB

end
