/-
Replacing the core and the rows of one thin ruled tail of a clear system of tails does not
change the value of the cut.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.LowStatic
import Canon.Lemmas.RibbonGraph.TailIndep.MoveFrame
import Canon.Lemmas.RibbonGraph.TailIndep.RuledTwist
import Canon.Lemmas.RibbonGraph.TailIndep.SweepMove
import Canon.Lemmas.RibbonGraph.TailIndep.TurnCut

/-!
# Moving one thin ruled tail

Let `τ` and `τ'` be clear systems of tails of a ribbon diagram such that `τ'` is `τ` with the
core `K` and the rows `w` of the ruled tail of one coupon `c` replaced, between two heights, by
a core `K₁` and rows `w₁`. If the tails of `τ` descend and the block of the feet of `c` has
room on both sides of sixteen times its half width, the diagrams cut along `τ` and `τ'` have
the same value (`RibbonGraphB.Diagram.TailSystem.cutsSameVal_of_isRuleOf`).

The proof is a chain of five steps between systems with the tail of `c` replaced:

1. the rows are shortened by a factor that is small between the two heights (the band only gets
   thinner: an isotopy);
2. the core of the thin band is swept from `K` to `K₁`; the band crosses the ribbons and the
   other tails, and the value is kept at every crossing;
3. the thin band is turned by full turns near the foot, where it is vertical, so that its rows
   get the winding of the rows `w₁`;
4. the rows of the thin band are turned into the shortened rows `w₁` (an isotopy inside a thin
   tube around the core);
5. the rows are lengthened back (the first step for `τ'`, backwards).
-/

open CategoryTheory MonoidalCategory Set Autonomous
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

open TangleB.RibbonCat

namespace Diagram

namespace TailSystem

section Steps

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B} {τ : D.TailSystem} {c : Fin D.graph.coupons} {t₁ : ℝ}
  {K w : ℝ → ℝ × ℝ}

/-- The system with the lower end of a ruled tail turned is the system with the rows of the tail
replaced by the turned rows. -/
theorem isRuleOf_update_turn (h : (τ c).IsRuled t₁ K w) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {ε ζ₀ : ℝ} {k : ℤ} (hε : 0 < ε) (hζm : ζ₀ < (τ c).margin) (hζt : ζ₀ < t₁ + (τ c).depth)
    (hφ0 : ∀ z ≤ ε, φ z = 0) (hφ1 : ∀ z, ζ₀ ≤ z → φ z = k * (2 * Real.pi)) :
    IsRuleOf τ c K w K (fun z => turnVec (φ z) (w z))
      (Function.update τ c ((τ c).turn h hφ hε hζm hζt hφ0 hφ1)) := by
  refine ⟨fun c' hc' => ?_, ?_, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne hc']
    exact ⟨rfl, rfl, rfl, rfl⟩
  all_goals rw [Function.update_self]; rfl

/-- **Shortening the rows of a ruled tail of a clear system.** A system that is a clear system
of tails with the rows of a ruled tail shortened by a smooth factor `μ` with values in
`(0, 1]`, equal to `1` near the foot and from a height `z₁` of the ruled part, is separated,
and the diagrams cut along the two systems have isotopic tangles. -/
theorem IsClear.cutsIsotopic_of_isRuleOf_smul (hτ : τ.IsClear) (h : (τ c).IsRuled t₁ K w)
    {μ : ℝ → ℝ} (hμ : ContDiff ℝ ∞ μ) (hμ0 : ∀ z, 0 < μ z) (hμ1 : ∀ z, μ z ≤ 1) {z₁ m : ℝ}
    (hz₁ : z₁ < t₁ + (τ c).depth) (hm : 0 < m) (hμtop : ∀ z, z₁ ≤ z → μ z = 1)
    (hμfoot : ∀ z, z < m → μ z = 1) {σ : D.TailSystem}
    (hσ : IsRuleOf τ c K w K (fun z => μ z • w z) σ) (hA : A.IsCentred) (hB : B.IsCentred) :
    ∃ hs : σ.IsSeparated, CutsIsotopic τ σ (τ.bottom hτ.isSeparated) (σ.bottom hs) := by
  have hK := h.contDiff_core
  have hw := h.contDiff_row
  have hhw := (τ c).halfWidth_pos
  have htop : ∀ z, z₁ ≤ z → K z = K z ∧ w z = w z := fun _ _ => ⟨rfl, rfl⟩
  have htopμ : ∀ z, z₁ ≤ z → K z = K z ∧ μ z • w z = w z := fun z hz =>
    ⟨rfl, by rw [hμtop z hz, one_smul]⟩
  have hfoot : ∀ z, z < m → K z = K z ∧ w z = w z := fun _ _ => ⟨rfl, rfl⟩
  have hfootμ : ∀ z, z < m → K z = K z ∧ μ z • w z = w z := fun z hz =>
    ⟨rfl, by rw [hμfoot z hz, one_smul]⟩
  have hrow : ∀ z ∈ Icc 0 z₁, w z ≠ 0 := fun z hz => h.row_ne_zero hz.1 (hz.2.trans_lt hz₁)
  have hrowμ : ∀ z ∈ Icc 0 z₁, μ z • w z ≠ 0 := fun z hz =>
    smul_ne_zero (hμ0 z).ne' (hrow z hz)
  have hsq : ∀ z ∈ Ioc 0 z₁, ∀ ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth,
      K z + ξ • w z ∈ openSquare := fun z hz ξ hξ =>
    h.add_smul_mem_openSquare hz.1 (hz.2.trans hz₁.le) hξ
  have hsqμ : ∀ z ∈ Ioc 0 z₁, ∀ ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth,
      K z + ξ • μ z • w z ∈ openSquare := by
    intro z hz ξ hξ
    rw [smul_smul]
    refine h.add_smul_mem_openSquare hz.1 (hz.2.trans hz₁.le) ⟨?_, ?_⟩
    · nlinarith [hξ.1, hξ.2, hμ0 z, hμ1 z]
    · nlinarith [hξ.1, hξ.2, hμ0 z, hμ1 z]
  obtain ⟨hs, hs', H⟩ := cutsIsotopic_update_rule_smul hτ.isSeparated h hK hw hz₁ htop hm hfoot
    hrow hsq (fun z hz ξ hξ => hτ.band_notMem_staticSet h hz₁.le ⟨hm.le.trans hz.1, hz.2⟩ hξ)
    hμ hμ0 hμ1 htopμ hfootμ hrowμ hsqμ hA hB
  have e0 := (isRuleOf_update_rule h hK hw hz₁ htop hm hfoot hrow hsq).sameBands
    (isRuleOf_self τ c K w)
  have e1 := (isRuleOf_update_rule (w' := fun z => μ z • w z) h hK (hμ.smul hw) hz₁ htopμ hm
    hfootμ hrowμ hsqμ).sameBands hσ
  have hsσ := e1.isSeparated hs'
  have H' := e0.cutsIsotopic e1 H
  rw [e0.bottom_eq hs hτ.isSeparated, e1.bottom_eq hs' hsσ] at H'
  exact ⟨hsσ, H'⟩

end Steps

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]
  {A B : Boundary V} {D : Diagram A B} {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

/-- **Replacing the core and the rows of one thin ruled tail of a clear system of tails does
not change the value of the cut.** Let `τ` and `τ'` be clear systems of tails of a diagram
without annular ribbons such that `τ'` is `τ` with the core `K` and the rows `w` of the ruled
tail of the coupon `c` replaced by a core `K₁` and rows `w₁` that agree with them outside the
heights between `m'` and `z₀`. Let the tails of `τ` descend, with their feet to the right of the
points of the bottom of the diagram and the blocks of the feet in the order `σ₁ ++ c :: σ₂`,
and let the points of the bottom and the blocks before `c` lie to the left, and the blocks after
`c` to the right, of the interval of half width `r` around the middle foot of `c`, where `r` is
at least sixteen times the half width of the band of `c`. Then the diagrams cut along `τ` and
along `τ'` have the same value with plugs. -/
theorem cutsSameVal_of_isRuleOf (hann : ∀ r, D.graph.annular r = false) {τ τ' : D.TailSystem}
    (hτ : τ.IsClear) (hτ' : τ'.IsClear) (hmono : ∀ d, (τ d).IsMonotone)
    (hrf : τ.IsRightFooted) {c : Fin D.graph.coupons} {σ₁ σ₂ : List (Fin D.graph.coupons)}
    (hord : τ.IsFootOrder (σ₁ ++ c :: σ₂)) {r : ℝ} (hr16 : 16 * (τ c).halfWidth ≤ r)
    (hAl : ∀ a ∈ A.pts, a.1.2 < (τ c).shift + (τ c).column - r)
    (hl : ∀ c' ∈ σ₁, τ.footRight c' < (τ c).shift + (τ c).column - r)
    (hr : ∀ c' ∈ σ₂, (τ c).shift + (τ c).column + r < τ.footLeft c')
    (hr0 : 0 < (τ c).shift + (τ c).column - r) (hr1 : (τ c).shift + (τ c).column + r < 1)
    {t₁ : ℝ} {K w K₁ w₁ : ℝ → ℝ × ℝ} (h : (τ c).IsRuled t₁ K w) (hK₁ : ContDiff ℝ ∞ K₁)
    (hw₁ : ContDiff ℝ ∞ w₁) {m' z₀ z₁ : ℝ} (hm' : 0 < m') (hmz : m' < z₀) (hz₀ : z₀ < z₁)
    (hz₁ : z₁ < t₁ + (τ c).depth) (hmid : ∀ z, z ∉ Ioo m' z₀ → K₁ z = K z ∧ w₁ z = w z)
    (hrow : ∀ z ∈ Icc 0 z₁, w₁ z ≠ 0)
    (hsq : ∀ z ∈ Ioc 0 z₁, ∀ ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth,
      K₁ z + ξ • w₁ z ∈ openSquare)
    (hτ'r : IsRuleOf τ c K w K₁ w₁ τ') (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c))
    (hA : A.IsCentred) (hB : B.IsCentred) :
    CutsSameVal hθ p (σ₁ ++ c :: σ₂) τ τ' (τ.bottom hτ.isSeparated)
      (τ'.bottom hτ'.isSeparated) := by
  have hτs := hτ.isSeparated
  have hτ's := hτ'.isSeparated
  have hKc := h.contDiff_core
  have hw := h.contDiff_row
  have hhw := (τ c).halfWidth_pos
  have hz₁0 : 0 < z₁ := hm'.trans (hmz.trans hz₀)
  have htop₁ : ∀ z, z₁ ≤ z → K₁ z = K z ∧ w₁ z = w z := fun z hz =>
    hmid z fun hz' => absurd hz'.2 (not_lt.2 (hz₀.le.trans hz))
  have hfoot₁ : ∀ z, z < m' → K₁ z = K z ∧ w₁ z = w z := fun z hz =>
    hmid z fun hz' => absurd hz'.1 (not_lt.2 hz.le)
  have h' : (τ' c).IsRuled t₁ K₁ w₁ := hτ'r.isRuled h hK₁ hw₁
  -- near the bottom face the static set is far from the feet of `c`
  obtain ⟨m₀, hm₀, hlow₀⟩ := τ.exists_forall_staticSet_low hmono hord hA hAl hl hr hz₁0
  -- the heights between which the rows are shortened
  obtain ⟨mb, hmb0, hmbm', hmbm₀, hmbmarg⟩ : ∃ mb > 0, mb ≤ m' ∧ mb ≤ m₀ ∧
      mb < (τ c).margin :=
    ⟨min (min m' m₀) ((τ c).margin / 2), lt_min (lt_min hm' hm₀) (half_pos (τ c).margin_pos),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans_lt (half_lt_self (τ c).margin_pos)⟩
  have hmbz : mb < z₀ := hmbm'.trans_lt hmz
  obtain ⟨ma, hma0, hmab⟩ : ∃ ma > 0, ma < mb := ⟨mb / 2, half_pos hmb0, half_lt_self hmb0⟩
  -- the new core between these heights
  have hout : ∀ z, z ∉ Ioo mb z₀ → K₁ z = K z := fun z hz =>
    (hmid z fun hz' => hz ⟨hmbm'.trans_lt hz'.1, hz'.2⟩).1
  have hsqK : ∀ z ∈ Icc mb z₀, K₁ z ∈ openSquare := by
    intro z hz
    have := hsq z ⟨hmb0.trans_le hz.1, hz.2.trans hz₀.le⟩ 0 ⟨by linarith, hhw.le⟩
    simpa using this
  have hmiss₁ : ∀ z ∈ Icc mb z₀, atHeight (K₁ z) z ∉ τ.staticSet c z₁ := by
    intro z hz
    have key := hτ'.band_notMem_staticSet h' (z₁ := z₁)
      (by rw [hτ'r.depth_eq]; exact hz₁.le) (z := z) ⟨hmb0.le.trans hz.1, hz.2.trans_lt hz₀⟩
      (ξ := 0) ⟨by rw [hτ'r.halfWidth_eq]; linarith, by rw [hτ'r.halfWidth_eq]; exact hhw.le⟩
    rw [hτ'r.staticSet_eq htop₁] at key
    simpa using key
  -- the number of turns and the bounds of the squeeze factor
  obtain ⟨k, εR, hεR, hrows⟩ := exists_int_forall_cutsIsotopic_rows hτs h hK₁ hw₁ hm' hmz hz₀
    hz₁ hmid hrow hsq hma0 hmab hmbm' hmbmarg
    (fun P hP hle => lt_of_le_of_lt (by linarith) (hlow₀ P hP (hle.trans hmbm₀)).2) hmiss₁ hA hB
  obtain ⟨εM, hεM, hsweep⟩ := hτ.exists_pos_forall_cutsSameVal_core hθ hann hord hrf hr16 hAl
    (fun c' hc' => (hl c' hc').le) (fun c' hc' => (hr c' hc').le) hr0 hr1 h hK₁ hma0 hmab hmbz
    hz₀ hz₁ hout hsqK hmiss₁ hmbmarg.le (fun P hP hle => hlow₀ P hP (hle.trans hmbm₀)) hA hB
  obtain ⟨μ₀, hμ₀0, hμ₀1, hμ₀R, hμ₀M⟩ : ∃ μ₀ > 0, μ₀ ≤ 1 ∧ μ₀ ≤ εR ∧ μ₀ ≤ εM :=
    ⟨min 1 (min εR εM), lt_min one_pos (lt_min hεR hεM), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  -- the squeeze factor
  obtain ⟨μ, hμ_def⟩ : ∃ μ : ℝ → ℝ, μ = squeezeProfile ma mb z₀ z₁ μ₀ := ⟨_, rfl⟩
  have hμc : ContDiff ℝ ∞ μ := by
    rw [hμ_def]
    exact contDiff_squeezeProfile _ _ _ _ _
  have hμ0 : ∀ z, 0 < μ z := fun z => by
    rw [hμ_def]
    exact squeezeProfile_pos hμ₀0 hμ₀1 z
  have hμ1 : ∀ z, μ z ≤ 1 := fun z => by
    rw [hμ_def]
    exact squeezeProfile_le_one hμ₀1 z
  have hμtop : ∀ z, z₁ ≤ z → μ z = 1 := fun z hz => by
    rw [hμ_def]
    exact squeezeProfile_of_ge hz₀ hz
  have hμfoot : ∀ z, z < ma → μ z = 1 := fun z hz => by
    rw [hμ_def]
    exact squeezeProfile_of_le hmab hz.le
  obtain ⟨σ₀, σ₁', hs₀, hs₁, hσ₀, hσ₁, hsweep⟩ := hsweep μ₀ ⟨hμ₀0, hμ₀M⟩
  rw [← hμ_def] at hσ₀ hσ₁
  -- all the systems of the chain are cut from the bottom of `τ`
  obtain ⟨A₁, hA₁_def⟩ : ∃ A₁ : Boundary V, A₁ = τ.bottom hτs := ⟨_, rfl⟩
  have hA₁ : A₁.IsCentred := by
    rw [hA₁_def]
    exact isCentred_bottom hτs hA
  have hwA₁ : A₁.colWord = A.colWord ++ D.footWords (σ₁ ++ c :: σ₂) := by
    rw [hA₁_def]
    exact τ.colWord_eq hord hrf rfl
  have hfμ : ∀ z, z < ma → K z = K z ∧ μ z • w z = w z := fun z hz =>
    ⟨rfl, by rw [hμfoot z hz, one_smul]⟩
  have hfμ₁ : ∀ z, z < ma → K₁ z = K z ∧ μ z • w z = w z := fun z hz =>
    ⟨(hfoot₁ z (by linarith)).1, by rw [hμfoot z hz, one_smul]⟩
  have hb₀ : ∀ hs, σ₀.bottom hs = A₁ := fun hs => by
    rw [hA₁_def]
    exact hσ₀.bottom_eq hma0 hfμ hs hτs
  have hb₁ : ∀ hs, σ₁'.bottom hs = A₁ := fun hs => by
    rw [hA₁_def]
    exact hσ₁.bottom_eq hma0 hfμ₁ hs hτs
  -- step 1: the rows are shortened
  obtain ⟨hs₀', H0⟩ := hτ.cutsIsotopic_of_isRuleOf_smul h hμc hμ0 hμ1 hz₁ hma0 hμtop hμfoot hσ₀
    hA hB
  have R0 : CutsSameVal hθ p (σ₁ ++ c :: σ₂) τ σ₀ A₁ A₁ := by
    have := H0.cutsSameVal (hθ := hθ) (p := p) (σ := σ₁ ++ c :: σ₂)
    rwa [hb₀, ← hA₁_def] at this
  -- step 2: the core of the thin band is swept
  have R1 : CutsSameVal hθ p (σ₁ ++ c :: σ₂) σ₀ σ₁' A₁ A₁ := by
    have := hsweep p
    rwa [hb₀, hb₁] at this
  -- step 3: the thin band is turned near the foot
  have h₁ : (σ₁' c).IsRuled t₁ K₁ fun z => μ z • w z := hσ₁.isRuled h hK₁ (hμc.smul hw)
  obtain ⟨φ, a, b, hφ, ha, hbm, hbt, hφ0, hφ1, hs₂, hab, hbma, hturn⟩ :=
    exists_cutsSameVal_turn hθ hann hs₁ (hσ₁.isMonotone hKc hw hK₁ (hμc.smul hw) hmono)
      (hσ₁.isRightFooted hma0 hfμ₁ hrf) (hσ₁.isFootOrder hma0 hfμ₁ hord) hA h₁ k hma0
  have hσ₂ : IsRuleOf τ c K w K₁ (fun z => turnVec (φ z) (μ z • w z))
      (Function.update σ₁' c ((σ₁' c).turn h₁ hφ ha hbm hbt hφ0 hφ1)) :=
    hσ₁.trans (isRuleOf_update_turn h₁ hφ ha hbm hbt hφ0 hφ1)
  generalize Function.update σ₁' c ((σ₁' c).turn h₁ hφ ha hbm hbt hφ0 hφ1) = σ₂' at hs₂ hturn hσ₂
  have hfφ : ∀ z, z < a → K₁ z = K z ∧ turnVec (φ z) (μ z • w z) = w z := fun z hz =>
    ⟨(hfoot₁ z (by linarith)).1,
      by rw [hφ0 z hz.le, turnVec_zero, hμfoot z (by linarith), one_smul]⟩
  have hb₂ : TailSystem.bottom σ₂' hs₂ = A₁ := by
    rw [hA₁_def]
    exact hσ₂.bottom_eq ha hfφ hs₂ hτs
  have R2 : CutsSameVal hθ p (σ₁ ++ c :: σ₂) σ₁' σ₂' A₁ A₁ := by
    have := hturn p
    rwa [hb₁, hb₂] at this
  -- step 4: the rows of the thin band are turned into the new rows
  have hfμw₁ : ∀ z, z < ma → K₁ z = K z ∧ μ z • w₁ z = w z := fun z hz =>
    ⟨(hfoot₁ z (by linarith)).1, by rw [hμfoot z hz, one_smul, (hfoot₁ z (by linarith)).2]⟩
  have hsqμ₁ : ∀ z ∈ Ioc 0 z₁, ∀ ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth,
      K₁ z + ξ • μ z • w₁ z ∈ openSquare := by
    intro z hz ξ hξ
    rw [smul_smul]
    refine hsq z hz _ ⟨?_, ?_⟩
    · nlinarith [hξ.1, hξ.2, hμ0 z, hμ1 z]
    · nlinarith [hξ.1, hξ.2, hμ0 z, hμ1 z]
  obtain ⟨σ₄, hσ₄⟩ : ∃ σ₄ : D.TailSystem, IsRuleOf τ c K w K₁ (fun z => μ z • w₁ z) σ₄ :=
    ⟨_, isRuleOf_update_rule (w' := fun z => μ z • w₁ z) h hK₁ (hμc.smul hw₁) hz₁
      (fun z hz => ⟨(htop₁ z hz).1, by rw [hμtop z hz, one_smul, (htop₁ z hz).2]⟩) hma0 hfμw₁
      (fun z hz => smul_ne_zero (hμ0 z).ne' (hrow z hz)) hsqμ₁⟩
  obtain ⟨hs₄, H3⟩ := hrows μ₀ ⟨hμ₀0, hμ₀R⟩ hμ₀1 φ a b hφ ha hab hbma hφ0 hφ1 σ₂' σ₄
    (by rw [← hμ_def]; exact hσ₂) (by rw [← hμ_def]; exact hσ₄) hs₂
  have hb₄ : ∀ hs, σ₄.bottom hs = A₁ := fun hs => by
    rw [hA₁_def]
    exact hσ₄.bottom_eq hma0 hfμw₁ hs hτs
  have R3 : CutsSameVal hθ p (σ₁ ++ c :: σ₂) σ₂' σ₄ A₁ A₁ := by
    have := H3.cutsSameVal (hθ := hθ) (p := p) (σ := σ₁ ++ c :: σ₂)
    rwa [hb₂, hb₄] at this
  -- step 5: the rows are lengthened
  obtain ⟨hs₄', H4⟩ := hτ'.cutsIsotopic_of_isRuleOf_smul h' hμc hμ0 hμ1
    (by rw [hτ'r.depth_eq]; exact hz₁) hma0 hμtop hμfoot (hτ'r.of_isRuleOf hσ₄) hA hB
  have hb' : τ'.bottom hτ's = A₁ := by
    rw [hA₁_def]
    exact hτ'r.bottom_eq hm' hfoot₁ hτ's hτs
  have R4 : CutsSameVal hθ p (σ₁ ++ c :: σ₂) σ₄ τ' A₁ A₁ := by
    have := (H4.cutsSameVal (hθ := hθ) (p := p) (σ := σ₁ ++ c :: σ₂)).symm
    rwa [hb₄, hb'] at this
  rw [hb', ← hA₁_def]
  exact (((R0.trans_of_isSeparated R1 hs₀ (hb₀ hs₀) hA₁ hwA₁).trans_of_isSeparated R2 hs₁
    (hb₁ hs₁) hA₁ hwA₁).trans_of_isSeparated R3 hs₂ hb₂ hA₁ hwA₁).trans_of_isSeparated R4 hs₄
    (hb₄ hs₄) hA₁ hwA₁

end TailSystem

namespace Cutting

open TailSystem

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]
  {A B : Boundary V} {D : Diagram A B} {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

/-- **Replacing the core and the rows of one ruled tail of a cutting does not change the
value**: `X` and `Y` are cuttings of a diagram without annular ribbons with the coupons in the
same order, the tail of the coupon `c` in `X` is ruled, and the tails of `Y` are those of `X`
with the core and the rows of the tail of `c` replaced strictly between the heights `m'` and
`z₀`, where `m < m'` and `z₀ < z₁`. -/
theorem val_eq_of_update_rule (hann : ∀ r, D.graph.annular r = false) (X Y : D.Cutting)
    (hσ : X.order = Y.order) (c : Fin D.graph.coupons) {t₁ : ℝ} {K w K₁ w₁ : ℝ → ℝ × ℝ}
    (h : (X.tails c).IsRuled t₁ K w) (hK₁ : ContDiff ℝ ∞ K₁) (hw₁ : ContDiff ℝ ∞ w₁) {z₁ m : ℝ}
    (hz₁ : z₁ < t₁ + (X.tails c).depth) (htop : ∀ z, z₁ ≤ z → K₁ z = K z ∧ w₁ z = w z)
    (hm : 0 < m) (hfoot : ∀ z, z < m → K₁ z = K z ∧ w₁ z = w z)
    (hrow : ∀ z ∈ Icc 0 z₁, w₁ z ≠ 0)
    (hsq : ∀ z ∈ Ioc 0 z₁, ∀ ξ ∈ Icc (-(X.tails c).halfWidth) (X.tails c).halfWidth,
      K₁ z + ξ • w₁ z ∈ openSquare)
    (hY : Y.tails = Function.update X.tails c
      ((X.tails c).rule h K₁ w₁ hK₁ hw₁ hz₁ htop hm hfoot hrow hsq))
    {m' z₀ : ℝ} (hm' : m < m') (hz₀ : z₀ < z₁)
    (hmid : ∀ z, z ∉ Ioo m' z₀ → K₁ z = K z ∧ w₁ z = w z)
    (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c)) (hA : A.IsCentred) (hB : B.IsCentred) :
    X.val hθ p hA hB = Y.val hθ p hA hB :=
  val_eq_of_update_rule_of_narrow hθ (cutsSameVal_of_isRuleOf hθ hann) X Y hσ c h hK₁ hw₁ hz₁
    htop hm hfoot hrow hsq hY hm' hz₀ hmid p hA hB

end Cutting

end Diagram

end RibbonGraphB

end
