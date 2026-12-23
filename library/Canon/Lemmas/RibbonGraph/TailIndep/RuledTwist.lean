/-
Turning the thin rows of a ruled tail into other thin rows.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.RuleOf
import Canon.Lemmas.RibbonGraph.TailIndep.TurnVec
import Canon.Lemmas.RibbonGraph.TailIndep.Squeeze
import Canon.Lemmas.RibbonGraph.TailIndep.FootDisc
import Canon.Lemmas.RibbonGraph.TailIndep.RowAnglePair

/-!
# From the twisted thin rows to the new thin rows

The tail of a coupon `c` of a separated system of tails `τ` is ruled by a core `K` and rows
`w`, and `K₁`, `w₁` are a new core and new rows that agree with the old ones outside an
interval `(m', z₀)` of heights. Along the new core the two kinds of rows are shortened by the
squeeze profile, which is `1` near the foot and from a height `z₁`, and a small number `μ₀` on
`[mb, z₀]`, where `mb ≤ m'` is below the margin of the tail.

Over `[0, z₁]` the new rows make a whole number `k` of full turns around the old ones. If the
shortened old rows are turned by `k` full turns between two heights below the squeeze, they
have an angle that agrees at `0` and at `z₁` with the angle of the shortened new rows, and the
rows can be turned into each other inside the discs around the core that contain them. Near
the foot these discs have the radius of half the width of the band about the vertical line
over the middle foot; on `[mb, z₀]` they are as thin as `μ₀` is small; above `z₀` the two rows
agree. So if the rest of the cut stays away from the discs near the foot and misses the new
core on `[mb, z₀]`, the cuts along the two systems are isotopic for all small `μ₀`.

* `RibbonGraphB.Diagram.TailSystem.exists_int_forall_cutsIsotopic_rows`: the number of turns
  and the bound for `μ₀`, for all twist profiles and all systems with the two kinds of rows.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

open TangleB.RibbonCat

namespace Diagram

namespace TailSystem

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B} {τ : D.TailSystem} {c : Fin D.graph.coupons} {t₁ : ℝ}
  {K w K₁ w₁ : ℝ → ℝ × ℝ}

/-- **From the twisted thin rows to the new thin rows.** Let `τ` be a separated system of
tails whose tail of the coupon `c` is ruled by the core `K` and the rows `w`, and let the core
`K₁` and the rows `w₁` agree with them outside the interval `(m', z₀)` of heights. The rows
are shortened by the profile `μ = squeezeProfile ma mb z₀ z₁ μ₀`, which is `1` below `ma` and
from `z₁` and is `μ₀` on `[mb, z₀]`, where `mb ≤ m'` is below the margin of the tail. Suppose
that up to the height `mb` the ribbons of the diagram, the continuations of the other coupons
and the upper parts of the continuations of the coupon stay farther than half the width of
the band from the foot of the middle column, measured along the centre line, and that they
miss the core `K₁` on `[mb, z₀]`.

Then there are a number `k` of full turns and `ε > 0` such that for every `μ₀ ≤ ε` and every
twist profile `φ` that is `0` up to a height `a > 0` and is `k` full turns from a height
`b < ma`: if a system with the core `K₁` and the rows `μ • w` turned by `φ` is separated, then
every system with the core `K₁` and the rows `μ • w₁` is separated, and the diagrams cut along
the two systems have isotopic tangles. -/
theorem exists_int_forall_cutsIsotopic_rows (hτ : τ.IsSeparated) (h : (τ c).IsRuled t₁ K w)
    (hK₁ : ContDiff ℝ ∞ K₁) (hw₁ : ContDiff ℝ ∞ w₁) {m' z₀ z₁ : ℝ} (hm' : 0 < m')
    (hmz : m' < z₀) (hz₀ : z₀ < z₁) (hz₁ : z₁ < t₁ + (τ c).depth)
    (hmid : ∀ z, z ∉ Ioo m' z₀ → K₁ z = K z ∧ w₁ z = w z) (hrow : ∀ z ∈ Icc 0 z₁, w₁ z ≠ 0)
    (hsq : ∀ z ∈ Ioc 0 z₁, ∀ ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth,
      K₁ z + ξ • w₁ z ∈ openSquare)
    {ma mb : ℝ} (hma : 0 < ma) (hmab : ma < mb) (hmb : mb ≤ m') (hmbm : mb < (τ c).margin)
    (hlow : ∀ P ∈ τ.staticSet c z₁, P.2.2 ≤ mb →
      (τ c).halfWidth < |P.2.1 - ((τ c).shift + (τ c).column)|)
    (hmiss₁ : ∀ z ∈ Icc mb z₀, atHeight (K₁ z) z ∉ τ.staticSet c z₁)
    (hA : A.IsCentred) (hB : B.IsCentred) :
    ∃ k : ℤ, ∃ ε > 0, ∀ μ₀ ∈ Ioc 0 ε, μ₀ ≤ 1 → ∀ (φ : ℝ → ℝ) (a b : ℝ), ContDiff ℝ ∞ φ →
      0 < a → a < b → b < ma → (∀ z ≤ a, φ z = 0) → (∀ z, b ≤ z → φ z = k * (2 * Real.pi)) →
      ∀ σ₂ σ₄ : D.TailSystem,
        IsRuleOf τ c K w K₁
          (fun z => turnVec (φ z) (squeezeProfile ma mb z₀ z₁ μ₀ z • w z)) σ₂ →
        IsRuleOf τ c K w K₁ (fun z => squeezeProfile ma mb z₀ z₁ μ₀ z • w₁ z) σ₄ →
        ∀ hs₂ : σ₂.IsSeparated, ∃ hs₄ : σ₄.IsSeparated,
          CutsIsotopic σ₂ σ₄ (σ₂.bottom hs₂) (σ₄.bottom hs₄) := by
  have hwne : ∀ z ∈ Icc 0 z₁, w z ≠ 0 := fun z hz => h.row_ne_zero hz.1 (hz.2.trans_lt hz₁)
  obtain ⟨θ, θ₁, k, hθ, hθ₁, haθ, haθ₁, hθ0, hθ1⟩ := exists_rowAngle_pair h.contDiff_row hw₁
    hm'.le hmz.le hz₀.le hwne hrow fun z hz => (hmid z hz).2
  have hhw := (τ c).halfWidth_pos
  -- the constants
  obtain ⟨W, hW⟩ : ∃ W, ∀ z ∈ Icc mb z₀, max (rowLength w z) (rowLength w₁ z) ≤ W := by
    have hc : Continuous fun z => max (rowLength w z) (rowLength w₁ z) := by
      have h1 := h.contDiff_row.continuous
      have h2 := hw₁.continuous
      unfold rowLength
      fun_prop
    obtain ⟨W, hW⟩ := (isCompact_Icc (a := mb) (b := z₀)).exists_bound_of_continuousOn
      hc.continuousOn
    exact ⟨W, fun z hz => (le_abs_self _).trans (hW z hz)⟩
  have hWpos : 0 < W + 1 := by
    have h1 := hW mb ⟨le_rfl, hmb.trans hmz.le⟩
    have h0 : 0 ≤ rowLength w mb := Real.sqrt_nonneg _
    linarith [le_max_left (rowLength w mb) (rowLength w₁ mb)]
  have hK₁sq : ∀ z ∈ Icc mb z₀, K₁ z ∈ openSquare := fun z hz => by
    have h1 := hsq z ⟨by linarith [hz.1], by linarith [hz.2]⟩ 0 ⟨by linarith, hhw.le⟩
    simpa using h1
  obtain ⟨d₁, hd₁, hdisc₁⟩ := exists_pos_forall_add_mem_openSquare hK₁.continuous
    (isCompact_Icc (a := mb) (b := z₀)) hK₁sq
  obtain ⟨d₂, hd₂, hdisc₂⟩ := exists_pos_forall_atHeight_add_notMem_staticSet τ c
    hK₁.continuous (isCompact_Icc (a := mb) (b := z₀)) hmiss₁
  refine ⟨k, min d₁ d₂ / ((τ c).halfWidth * (W + 1)),
    div_pos (lt_min hd₁ hd₂) (mul_pos hhw hWpos), ?_⟩
  intro μ₀ hμ₀ hμ1 φ a b hφ ha hab hbma hφ0 hφ1 σ₂ σ₄ hσ₂ hσ₄ hs₂
  -- the profile
  set μ : ℝ → ℝ := squeezeProfile ma mb z₀ z₁ μ₀ with hμdef
  have hμc : ContDiff ℝ ∞ μ := contDiff_squeezeProfile _ _ _ _ _
  have hμpos : ∀ z, 0 < μ z := squeezeProfile_pos hμ₀.1 hμ1
  have hμle : ∀ z, μ z ≤ 1 := squeezeProfile_le_one hμ1
  have hμlow : ∀ z, z ≤ ma → μ z = 1 := fun z hz => squeezeProfile_of_le hmab hz
  have hμtop : ∀ z, z₁ ≤ z → μ z = 1 := fun z hz => squeezeProfile_of_ge hz₀ hz
  have hμmid : ∀ z ∈ Icc mb z₀, μ z = μ₀ := fun z hz => squeezeProfile_of_mem hmab hz₀ hz
  -- the two rows
  have hW₀ : ContDiff ℝ ∞ fun z => turnVec (φ z) (μ z • w z) :=
    contDiff_turnVec hφ (hμc.smul h.contDiff_row)
  have hW₁ : ContDiff ℝ ∞ fun z => μ z • w₁ z := hμc.smul hw₁
  have hr₂ := hσ₂.isRuled h hK₁ hW₀
  have hr₄ := hσ₄.isRuled h hK₁ hW₁
  have htop₀ : ∀ z, z₁ ≤ z → K₁ z = K z ∧ turnVec (φ z) (μ z • w z) = w z := fun z hz => by
    have hz' : z ∉ Ioo m' z₀ := fun hh => by linarith [hh.2]
    refine ⟨(hmid z hz').1, ?_⟩
    rw [hφ1 z (by linarith), turnVec_int_mul_two_pi, hμtop z hz, one_smul]
  have htop₁ : ∀ z, z₁ ≤ z → K₁ z = K z ∧ μ z • w₁ z = w z := fun z hz => by
    have hz' : z ∉ Ioo m' z₀ := fun hh => by linarith [hh.2]
    refine ⟨(hmid z hz').1, ?_⟩
    rw [hμtop z hz, one_smul, (hmid z hz').2]
  have hfoot₀ : ∀ z, z < a → K₁ z = K z ∧ turnVec (φ z) (μ z • w z) = w z := fun z hz => by
    have hz' : z ∉ Ioo m' z₀ := fun hh => by linarith [hh.1]
    refine ⟨(hmid z hz').1, ?_⟩
    rw [hφ0 z hz.le, turnVec_zero, hμlow z (by linarith), one_smul]
  have hfoot₁ : ∀ z, z < a → K₁ z = K z ∧ μ z • w₁ z = w z := fun z hz => by
    have hz' : z ∉ Ioo m' z₀ := fun hh => by linarith [hh.1]
    refine ⟨(hmid z hz').1, ?_⟩
    rw [hμlow z (by linarith), one_smul, (hmid z hz').2]
  have hrow₀ : ∀ z ∈ Icc 0 z₁, turnVec (φ z) (μ z • w z) ≠ 0 := fun z hz =>
    turnVec_ne_zero (smul_ne_zero (hμpos z).ne' (hwne z hz)) _
  have hrow₁ : ∀ z ∈ Icc 0 z₁, μ z • w₁ z ≠ 0 := fun z hz =>
    smul_ne_zero (hμpos z).ne' (hrow z hz)
  have hsq₀ : ∀ z ∈ Ioc 0 z₁, ∀ ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth,
      K₁ z + ξ • turnVec (φ z) (μ z • w z) ∈ openSquare := fun z hz ξ hξ => by
    have hξ' : ξ ∈ Icc (-(σ₂ c).halfWidth) (σ₂ c).halfWidth := by rw [hσ₂.2.2.2.1]; exact hξ
    exact hr₂.add_smul_mem_openSquare hz.1 (by rw [hσ₂.2.2.2.2]; linarith [hz.2]) hξ'
  have hsq₁ : ∀ z ∈ Ioc 0 z₁, ∀ ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth,
      K₁ z + ξ • (μ z • w₁ z) ∈ openSquare := fun z hz ξ hξ => by
    have hξ' : ξ ∈ Icc (-(σ₄ c).halfWidth) (σ₄ c).halfWidth := by rw [hσ₄.2.2.2.1]; exact hξ
    exact hr₄.add_smul_mem_openSquare hz.1 (by rw [hσ₄.2.2.2.2]; linarith [hz.2]) hξ'
  have hlit₀ := isRuleOf_update_rule h hK₁ hW₀ hz₁ htop₀ ha hfoot₀ hrow₀ hsq₀
  have hlit₁ := isRuleOf_update_rule h hK₁ hW₁ hz₁ htop₁ ha hfoot₁ hrow₁ hsq₁
  have hs₀ := (hσ₂.sameBands hlit₀).isSeparated hs₂
  -- the angles
  have hΘ₀ : ContinuousOn (fun z => θ z + φ z) (Icc 0 z₁) :=
    (hθ.continuous.add hφ.continuous).continuousOn
  have hΘ₁ : ContinuousOn θ₁ (Icc 0 z₁) := hθ₁.continuous.continuousOn
  have hlen₀ : ∀ z, rowLength (fun z => turnVec (φ z) (μ z • w z)) z = μ z * rowLength w z :=
    fun z => by
      rw [rowLength_turnVec φ (fun z => μ z • w z) z]
      unfold rowLength
      rw [sqrt_smul_sq_add_sq, abs_of_pos (hμpos z)]
  have hlen₁ : ∀ z, rowLength (fun z => μ z • w₁ z) z = μ z * rowLength w₁ z := fun z => by
    unfold rowLength
    rw [sqrt_smul_sq_add_sq, abs_of_pos (hμpos z)]
  have ha₀ : ∀ z ∈ Icc 0 z₁, turnVec (φ z) (μ z • w z) =
      (rowLength (fun z => turnVec (φ z) (μ z • w z)) z * Real.cos (θ z + φ z),
        rowLength (fun z => turnVec (φ z) (μ z • w z)) z * Real.sin (θ z + φ z)) :=
    fun z hz => by
      rw [hlen₀ z]
      have e : μ z • w z = (μ z * rowLength w z * Real.cos (θ z),
          μ z * rowLength w z * Real.sin (θ z)) := by
        conv_lhs => rw [haθ z hz]
        ext <;> simp [mul_assoc]
      rw [e, turnVec_polar]
  have ha₁ : ∀ z ∈ Icc 0 z₁, μ z • w₁ z =
      (rowLength (fun z => μ z • w₁ z) z * Real.cos (θ₁ z),
        rowLength (fun z => μ z • w₁ z) z * Real.sin (θ₁ z)) := fun z hz => by
    rw [hlen₁ z]
    conv_lhs => rw [haθ₁ z hz]
    ext <;> simp [mul_assoc]
  have he0 : θ 0 + φ 0 = θ₁ 0 := by
    rw [hφ0 0 ha.le, add_zero, hθ0 0 ⟨le_rfl, hm'.le⟩]
  have he1 : θ z₁ + φ z₁ = θ₁ z₁ := by
    rw [hφ1 z₁ (by linarith), hθ1 z₁ ⟨hz₀.le, le_rfl⟩]
  -- the heights
  have hcase : ∀ z, 0 < z → z ≤ z₁ →
      (turnVec (φ z) (μ z • w z) = μ z • w₁ z ∧ θ z + φ z = θ₁ z) ∨
      ∀ v : ℝ × ℝ, √(v.1 ^ 2 + v.2 ^ 2) ≤ (τ c).halfWidth *
          max (rowLength (fun z => turnVec (φ z) (μ z • w z)) z)
            (rowLength (fun z => μ z • w₁ z) z) →
        K₁ z + v ∈ openSquare ∧ atHeight (K₁ z + v) z ∉ τ.staticSet c z₁ := by
    intro z hz0 hz1
    rcases le_or_gt z a with hza | hza
    · left
      have hz' : z ∉ Ioo m' z₀ := fun hh => by linarith [hh.1]
      exact ⟨by rw [hφ0 z hza, turnVec_zero, (hmid z hz').2],
        by rw [hφ0 z hza, add_zero, hθ0 z ⟨hz0.le, by linarith⟩]⟩
    rcases le_or_gt z mb with hzb | hzb
    · right
      intro v hv
      have hz' : z ∉ Ioo m' z₀ := fun hh => by linarith [hh.1]
      rw [(hmid z hz').1]
      refine foot_disc h hz0 hzb hmbm (by linarith) hlow (hv.trans ?_)
      have hf := (h.foot (lt_of_le_of_lt hzb hmbm) (by linarith)).2
      have hr : rowLength w z = 1 := by
        unfold rowLength
        rw [hf]
        simp
      have hr₁ : rowLength w₁ z = 1 := by
        unfold rowLength
        rw [(hmid z hz').2, hf]
        simp
      rw [hlen₀, hlen₁, hr, hr₁, mul_one, max_self]
      exact mul_le_of_le_one_right hhw.le (hμle z)
    rcases le_or_gt z z₀ with hzz | hzz
    · right
      intro v hv
      have hzm : z ∈ Icc mb z₀ := ⟨hzb.le, hzz⟩
      have hv' : √(v.1 ^ 2 + v.2 ^ 2) ≤ min d₁ d₂ := by
        refine hv.trans ?_
        rw [hlen₀, hlen₁, hμmid z hzm, ← mul_max_of_nonneg _ _ hμ₀.1.le]
        calc (τ c).halfWidth * (μ₀ * max (rowLength w z) (rowLength w₁ z))
            ≤ (τ c).halfWidth * (μ₀ * (W + 1)) := by
              have := hW z hzm
              have := hμ₀.1
              gcongr
              linarith
          _ = μ₀ * ((τ c).halfWidth * (W + 1)) := by ring
          _ ≤ min d₁ d₂ / ((τ c).halfWidth * (W + 1)) * ((τ c).halfWidth * (W + 1)) :=
              mul_le_mul_of_nonneg_right hμ₀.2 (mul_pos hhw hWpos).le
          _ = min d₁ d₂ := div_mul_cancel₀ _ (mul_pos hhw hWpos).ne'
      exact ⟨hdisc₁ z hzm v (hv'.trans (min_le_left _ _)),
        hdisc₂ z hzm v (hv'.trans (min_le_right _ _))⟩
    · left
      have hz' : z ∉ Ioo m' z₀ := fun hh => by linarith [hh.2]
      exact ⟨by rw [hφ1 z (by linarith), turnVec_int_mul_two_pi, (hmid z hz').2],
        by rw [hφ1 z (by linarith), hθ1 z ⟨hzz.le, hz1⟩]⟩
  obtain ⟨hs₁, H⟩ := cutsIsotopic_update_rule_of_angle_of_tube hτ h hK₁ hW₀ hW₁ hz₁ htop₀ htop₁
    ha hfoot₀ hfoot₁ hrow₀ hrow₁ hsq₀ hsq₁ hs₀ hΘ₀ hΘ₁ ha₀ ha₁ he0 he1
    (fun z hz => (hcase z hz.1 hz.2).imp id fun hh v hv => (hh v hv).1)
    (fun z hz => (hcase z (ha.trans_le hz.1) hz.2.le).imp id fun hh v hv => (hh v hv).2) hA hB
  have hs₄ : σ₄.IsSeparated := (hlit₁.sameBands hσ₄).isSeparated hs₁
  refine ⟨hs₄, ?_⟩
  have H' := SameBands.cutsIsotopic (hlit₀.sameBands hσ₂) (hlit₁.sameBands hσ₄) H
  rw [SameBands.bottom_eq (hlit₀.sameBands hσ₂) hs₀ hs₂,
    SameBands.bottom_eq (hlit₁.sameBands hσ₄) hs₁ hs₄] at H'
  exact H'

end TailSystem

end Diagram

end RibbonGraphB

end
