/-
Families of replacements of the core and the rows of a ruled tail, and turning the rows.
-/
import Canon.Lemmas.RibbonGraph.Tail.LowCut
import Canon.Lemmas.RibbonGraph.TailIndep.Ruled
import Canon.Lemmas.RibbonGraph.TailIndep.RowInterp

/-!
# Turning the rows of a ruled tail

The core and the rows of a ruled tail of a system of tails are replaced along a smooth family
of cores and rows. If all the systems of the family are separated, the diagrams cut along any
two of them have isotopic tangles.

This is applied to two replacements with the same core whose rows have continuous angles with
the same values at the two ends of the replaced part: the rows are joined by the polar
interpolation, whose vectors are not longer than those of the two rows, and which is constant
at the heights where the two rows have the same vector and the same angle. At the other
heights it is enough that a disc around the point of the core that contains the rows of the
family avoids the rest of the cut.

* `RibbonGraphB.Diagram.TailSystem.notMem_staticSet_of_isSeparated_update_rule`: the lower
  parts of the continuations of a separated replacement avoid the rest of the cut.
* `RibbonGraphB.Diagram.TailSystem.ruleFamily`: the family of systems of tails.
* `RibbonGraphB.Diagram.TailSystem.cutsIsotopic_ruleFamily`: its cuts are isotopic.
* `RibbonGraphB.Diagram.TailSystem.cutsIsotopic_update_rule_of_angle`: the cuts along two
  replacements of the rows with the same angles at both ends are isotopic, if the replacements
  by the rows between them are separated.
* `RibbonGraphB.Diagram.TailSystem.cutsIsotopic_update_rule_of_angle_of_tube`: the same, for a
  separated system and a separated first replacement, when at the heights where the rows
  differ a disc around the core that contains the rows lies over the open square and avoids
  the rest of the cut.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- The Euclidean length of a multiple of a plane vector. -/
theorem sqrt_smul_sq_add_sq (ξ : ℝ) (v : ℝ × ℝ) :
    √((ξ • v).1 ^ 2 + (ξ • v).2 ^ 2) = |ξ| * √(v.1 ^ 2 + v.2 ^ 2) := by
  have e : (ξ • v).1 ^ 2 + (ξ • v).2 ^ 2 = ξ ^ 2 * (v.1 ^ 2 + v.2 ^ 2) := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [e, Real.sqrt_mul (sq_nonneg ξ), Real.sqrt_sq_eq_abs]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace Tail

variable {c : Fin D.graph.coupons} {T : D.Tail c} {t₁ : ℝ} {K w : ℝ → ℝ × ℝ}

/-- The tail with its core and rows replaced depends only on the new core and the new rows. -/
theorem rule_congr (h : T.IsRuled t₁ K w) {K' w' K'' w'' : ℝ → ℝ × ℝ} (eK : K' = K'')
    (ew : w' = w'') (hK' : ContDiff ℝ ∞ K') (hw' : ContDiff ℝ ∞ w') {z₁ m : ℝ}
    (hz₁ : z₁ < t₁ + T.depth) (htop : ∀ z, z₁ ≤ z → K' z = K z ∧ w' z = w z) (hm : 0 < m)
    (hfoot : ∀ z, z < m → K' z = K z ∧ w' z = w z) (hrow : ∀ z ∈ Icc 0 z₁, w' z ≠ 0)
    (hsq : ∀ z ∈ Ioc 0 z₁, ∀ ξ ∈ Icc (-T.halfWidth) T.halfWidth, K' z + ξ • w' z ∈ openSquare)
    (hK'' : ContDiff ℝ ∞ K'') (hw'' : ContDiff ℝ ∞ w'')
    (htop' : ∀ z, z₁ ≤ z → K'' z = K z ∧ w'' z = w z)
    (hfoot' : ∀ z, z < m → K'' z = K z ∧ w'' z = w z) (hrow' : ∀ z ∈ Icc 0 z₁, w'' z ≠ 0)
    (hsq' : ∀ z ∈ Ioc 0 z₁, ∀ ξ ∈ Icc (-T.halfWidth) T.halfWidth,
      K'' z + ξ • w'' z ∈ openSquare) :
    T.rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq =
      T.rule h K'' w'' hK'' hw'' hz₁ htop' hm hfoot' hrow' hsq' := by
  subst eK ew
  rfl

end Tail

namespace TailSystem

variable {τ : D.TailSystem} {c : Fin D.graph.coupons} {t₁ : ℝ} {K w : ℝ → ℝ × ℝ}

/-- The point of the column of a leg at a height of the band lies on the plane curve of the
continuation of the leg. -/
theorem legColumn_mem_core (τ : D.TailSystem) (ℓ : D.graph.Leg) {z : ℝ} (h0 : 0 ≤ z)
    (hz : z ≤ (τ ℓ.coupon).depth) :
    (τ.legColumn ℓ, z - (τ ℓ.coupon).depth) ∈ τ.core ℓ.coupon := by
  have hpos := τ.legTime_sub_depth_pos ℓ
  simp only [core, mem_iUnion]
  refine ⟨ℓ, rfl, τ.legTime ℓ - z, ⟨by linarith, by linarith⟩, ?_⟩
  rw [τ.legCurve_of_ge ℓ (by linarith)]
  congr 1
  ring

/-- **The criterion of separation for a replaced ruled tail is necessary.** If the system of
tails with the core and the rows of a ruled tail replaced is separated, the new lower parts of
the continuations of the coupon avoid the ribbons of the diagram, the continuations of the
other coupons and the upper parts of the continuations of the coupon. -/
theorem notMem_staticSet_of_isSeparated_update_rule (h : (τ c).IsRuled t₁ K w)
    {K' w' : ℝ → ℝ × ℝ} (hK' : ContDiff ℝ ∞ K') (hw' : ContDiff ℝ ∞ w') {z₁ m : ℝ}
    (hz₁ : z₁ < t₁ + (τ c).depth) (htop : ∀ z, z₁ ≤ z → K' z = K z ∧ w' z = w z) (hm : 0 < m)
    (hfoot : ∀ z, z < m → K' z = K z ∧ w' z = w z) (hrow : ∀ z ∈ Icc 0 z₁, w' z ≠ 0)
    (hsq : ∀ z ∈ Ioc 0 z₁, ∀ ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth,
      K' z + ξ • w' z ∈ openSquare)
    (hs : TailSystem.IsSeparated
      (Function.update τ c ((τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq)))
    {ℓ : D.graph.Leg} (hℓ : ℓ.coupon = c) {z : ℝ} (hz : z ∈ Ico 0 z₁) :
    atHeight (K' z + (τ.legColumn ℓ - (τ c).column) • w' z) z ∉ τ.staticSet c z₁ := by
  subst hℓ
  have hd : z₁ < (τ ℓ.coupon).depth := by linarith [h.lt_zero]
  have hq : (τ.legColumn ℓ, z - (τ ℓ.coupon).depth) ∈ τ.core ℓ.coupon :=
    τ.legColumn_mem_core ℓ hz.1 (by linarith [hz.2])
  have hcore : ∀ c', TailSystem.core (Function.update τ ℓ.coupon
      ((τ ℓ.coupon).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq)) c' = τ.core c' :=
    core_update τ rfl rfl rfl
  -- the point is the value of the new chart at a point of the column of the leg
  have e : ((τ ℓ.coupon).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq).chart
      (τ.legColumn ℓ, z - (τ ℓ.coupon).depth) =
        atHeight (K' z + (τ.legColumn ℓ - (τ ℓ.coupon).column) • w' z) z := by
    rw [Tail.rule_chart, Tail.ruleChart_of_le h (by simp only; linarith [hz.2]), ruledChart]
    simp only [sub_add_cancel]
  rw [← e]
  rintro ((hx | hx) | ⟨q', ⟨hq', hq'z⟩, hx⟩)
  · simp only [mem_iUnion] at hx
    obtain ⟨r, s, hs', hrs⟩ := hx
    have hsq' := hs.strand ℓ.coupon r s hs' (τ.legColumn ℓ, z - (τ ℓ.coupon).depth)
      (by rw [hcore]; exact hq) (by rw [Function.update_self]; exact hrs)
    have h0 : (0 : ℝ) ≤ z - (τ ℓ.coupon).depth := hsq'.2.1
    linarith [hz.2]
  · simp only [mem_iUnion] at hx
    obtain ⟨c', hc', q', hq', hx⟩ := hx
    refine Set.disjoint_left.1 (hs.disjoint ℓ.coupon c' (Ne.symm hc'))
      ⟨_, by rw [hcore]; exact hq, rfl⟩ ⟨q', by rw [hcore]; exact hq', ?_⟩
    rw [Function.update_self, Function.update_of_ne hc']
    exact hx
  · have hinj := hs.injOn ℓ.coupon (x₁ := q')
      (x₂ := (τ.legColumn ℓ, z - (τ ℓ.coupon).depth)) (by rw [hcore]; exact hq')
      (by rw [hcore]; exact hq) (by
        rw [Function.update_self,
          Tail.rule_chart_of_ge h hK' hw' hz₁ htop hm hfoot hrow hsq hq'z]
        exact hx)
    have h2 : q'.2 = z - (τ ℓ.coupon).depth := congrArg Prod.snd hinj
    have h3 : z₁ ≤ q'.2 + (τ ℓ.coupon).depth := hq'z
    linarith [hz.2]

section Family

variable (h : (τ c).IsRuled t₁ K w) {K' w' : ℝ × ℝ → ℝ × ℝ} (hK' : ContDiff ℝ ∞ K')
  (hw' : ContDiff ℝ ∞ w') {z₁ m : ℝ} (hz₁ : z₁ < t₁ + (τ c).depth)
  (htop : ∀ p : ℝ × ℝ, z₁ ≤ p.2 → K' p = K p.2 ∧ w' p = w p.2) (hm : 0 < m)
  (hfoot : ∀ p : ℝ × ℝ, p.2 < m → K' p = K p.2 ∧ w' p = w p.2)
  (hrow : ∀ p : ℝ × ℝ, p.2 ∈ Icc 0 z₁ → w' p ≠ 0)
  (hsq : ∀ p : ℝ × ℝ, p.2 ∈ Ioc 0 z₁ → ∀ ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth,
    K' p + ξ • w' p ∈ openSquare)

/-- The member `s` of a family of replacements of the core and the rows of a ruled tail of a
system of tails: the new core and rows at the height `z` are `K' (s, z)` and `w' (s, z)`. -/
def ruleFamily (s : ℝ) : D.TailSystem :=
  Function.update τ c ((τ c).rule h (fun z => K' (s, z)) (fun z => w' (s, z))
    (hK'.comp (contDiff_prodMk_right s)) (hw'.comp (contDiff_prodMk_right s)) hz₁
    (fun z hz => htop (s, z) hz) hm (fun z hz => hfoot (s, z) hz) (fun z hz => hrow (s, z) hz)
    fun z hz => hsq (s, z) hz)

/-- A family of replacements of the core and the rows of a ruled tail by jointly smooth cores
and rows is a smooth family of systems of tails. -/
theorem isSmoothOn_ruleFamily :
    IsSmoothOn (ruleFamily h hK' hw' hz₁ htop hm hfoot hrow hsq) univ where
  chart c' := by
    by_cases hc : c' = c
    · subst hc
      have e : ∀ p : ℝ × (ℝ × ℝ),
          (ruleFamily h hK' hw' hz₁ htop hm hfoot hrow hsq p.1 c').chart p.2 =
            (τ c').chart p.2 + atHeight (K' (p.1, p.2.2 + (τ c').depth) - K (p.2.2 + (τ c').depth) +
              (p.2.1 - (τ c').column) •
                (w' (p.1, p.2.2 + (τ c').depth) - w (p.2.2 + (τ c').depth))) 0 := by
        intro p
        simp only [ruleFamily, Function.update_self]
        rfl
      simp only [e]
      have h2 : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => p.2.2 + (τ c').depth :=
        (contDiff_snd.comp contDiff_snd).add contDiff_const
      have h3 : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => (p.1, p.2.2 + (τ c').depth) :=
        contDiff_fst.prodMk h2
      exact (((τ c').chart_contDiff.comp contDiff_snd).add (contDiff_atHeight
        (((hK'.comp h3).sub (h.contDiff_core.comp h2)).add
          (((contDiff_fst.comp contDiff_snd).sub contDiff_const).smul
            ((hw'.comp h3).sub (h.contDiff_row.comp h2)))) contDiff_const)).contDiffOn
    · have e : ∀ s, ruleFamily h hK' hw' hz₁ htop hm hfoot hrow hsq s c' = τ c' := fun s =>
        Function.update_of_ne hc _ _
      simp only [e]
      exact ((τ c').chart_contDiff.comp contDiff_snd).contDiffOn
  column c' := by
    have e : ∀ s, (ruleFamily h hK' hw' hz₁ htop hm hfoot hrow hsq s c').column =
        (τ c').column := fun s => by
      by_cases hc : c' = c
      · subst hc
        simp only [ruleFamily, Function.update_self]
        rfl
      · simp only [ruleFamily, Function.update_of_ne hc]
    simp only [e]
    exact contDiffOn_const
  halfWidth c' := by
    have e : ∀ s, (ruleFamily h hK' hw' hz₁ htop hm hfoot hrow hsq s c').halfWidth =
        (τ c').halfWidth := fun s => by
      by_cases hc : c' = c
      · subst hc
        simp only [ruleFamily, Function.update_self]
        rfl
      · simp only [ruleFamily, Function.update_of_ne hc]
    simp only [e]
    exact contDiffOn_const
  depth c' := by
    have e : ∀ s, (ruleFamily h hK' hw' hz₁ htop hm hfoot hrow hsq s c').depth =
        (τ c').depth := fun s => by
      by_cases hc : c' = c
      · subst hc
        simp only [ruleFamily, Function.update_self]
        rfl
      · simp only [ruleFamily, Function.update_of_ne hc]
    simp only [e]
    exact contDiffOn_const

/-- **A smooth family of separated replacements of a ruled tail has isotopic cuts.** If the
core and the rows of a ruled tail of a system of tails are replaced along a jointly smooth
family of cores and rows, and the systems with the parameters of an open interval are
separated, then the diagrams cut along any two of these have isotopic tangles. -/
theorem cutsIsotopic_ruleFamily {a b : ℝ}
    (hsep : ∀ s ∈ Ioo a b, (ruleFamily h hK' hw' hz₁ htop hm hfoot hrow hsq s).IsSeparated)
    (hA : A.IsCentred) (hB : B.IsCentred) {s s' : ℝ} (hs : s ∈ Ioo a b) (hs' : s' ∈ Ioo a b) :
    CutsIsotopic (ruleFamily h hK' hw' hz₁ htop hm hfoot hrow hsq s)
      (ruleFamily h hK' hw' hz₁ htop hm hfoot hrow hsq s')
      ((ruleFamily h hK' hw' hz₁ htop hm hfoot hrow hsq s).bottom (hsep s hs))
      ((ruleFamily h hK' hw' hz₁ htop hm hfoot hrow hsq s').bottom (hsep s' hs')) :=
  ((isSmoothOn_ruleFamily h hK' hw' hz₁ htop hm hfoot hrow hsq).mono
    (subset_univ _)).cutsIsotopic_of_isSeparated hsep hA hB hs hs'

end Family

/-- **Turning the rows of a ruled tail.** Let the core and the rows of a ruled tail of a system
of tails be replaced by a core `K₁` and by rows `w₀`, and also by `K₁` and rows `w₁`, where
`w₀` and `w₁` have angles on the replaced interval of heights `[0, z₁]` that are continuous and
agree at `0` and at `z₁`. Suppose that at every replaced height at which the two rows differ
in their vector or in their angle the disc around the point of the core whose radius is half
the width of the band times the length of the longer of the two row vectors lies over the open
square, and that the system is separated whenever the rows are replaced by rows that are
nowhere longer than the longer of `w₀` and `w₁` and are those of `w₀` wherever the vectors and
the angles of the two rows agree. Then the diagrams cut along the two systems have isotopic
tangles. -/
theorem cutsIsotopic_update_rule_of_angle (h : (τ c).IsRuled t₁ K w) {K₁ w₀ w₁ : ℝ → ℝ × ℝ}
    (hK₁ : ContDiff ℝ ∞ K₁) (hw₀ : ContDiff ℝ ∞ w₀) (hw₁ : ContDiff ℝ ∞ w₁) {z₁ m : ℝ}
    (hz₁ : z₁ < t₁ + (τ c).depth) (htop₀ : ∀ z, z₁ ≤ z → K₁ z = K z ∧ w₀ z = w z)
    (htop₁ : ∀ z, z₁ ≤ z → K₁ z = K z ∧ w₁ z = w z) (hm : 0 < m)
    (hfoot₀ : ∀ z, z < m → K₁ z = K z ∧ w₀ z = w z)
    (hfoot₁ : ∀ z, z < m → K₁ z = K z ∧ w₁ z = w z) (hrow₀ : ∀ z ∈ Icc 0 z₁, w₀ z ≠ 0)
    (hrow₁ : ∀ z ∈ Icc 0 z₁, w₁ z ≠ 0)
    (hsq₀ : ∀ z ∈ Ioc 0 z₁, ∀ ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth,
      K₁ z + ξ • w₀ z ∈ openSquare)
    (hsq₁ : ∀ z ∈ Ioc 0 z₁, ∀ ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth,
      K₁ z + ξ • w₁ z ∈ openSquare)
    {θ₀ θ₁ : ℝ → ℝ} (hθ₀ : ContinuousOn θ₀ (Icc 0 z₁)) (hθ₁ : ContinuousOn θ₁ (Icc 0 z₁))
    (ha₀ : ∀ z ∈ Icc 0 z₁,
      w₀ z = (rowLength w₀ z * Real.cos (θ₀ z), rowLength w₀ z * Real.sin (θ₀ z)))
    (ha₁ : ∀ z ∈ Icc 0 z₁,
      w₁ z = (rowLength w₁ z * Real.cos (θ₁ z), rowLength w₁ z * Real.sin (θ₁ z)))
    (he0 : θ₀ 0 = θ₁ 0) (he1 : θ₀ z₁ = θ₁ z₁)
    (htube : ∀ z ∈ Ioc 0 z₁, w₀ z = w₁ z ∧ θ₀ z = θ₁ z ∨ ∀ v : ℝ × ℝ, √(v.1 ^ 2 + v.2 ^ 2) ≤
      (τ c).halfWidth * max (rowLength w₀ z) (rowLength w₁ z) → K₁ z + v ∈ openSquare)
    (hsep : ∀ (w' : ℝ → ℝ × ℝ) (hw' : ContDiff ℝ ∞ w')
      (htop' : ∀ z, z₁ ≤ z → K₁ z = K z ∧ w' z = w z)
      (hfoot' : ∀ z, z < m → K₁ z = K z ∧ w' z = w z) (hrow' : ∀ z ∈ Icc 0 z₁, w' z ≠ 0)
      (hsq' : ∀ z ∈ Ioc 0 z₁, ∀ ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth,
        K₁ z + ξ • w' z ∈ openSquare),
      (∀ z, √((w' z).1 ^ 2 + (w' z).2 ^ 2) ≤ max (rowLength w₀ z) (rowLength w₁ z)) →
      (∀ z ∈ Icc 0 z₁, w₀ z = w₁ z → θ₀ z = θ₁ z → w' z = w₀ z) →
      TailSystem.IsSeparated (Function.update τ c
        ((τ c).rule h K₁ w' hK₁ hw' hz₁ htop' hm hfoot' hrow' hsq')))
    (hA : A.IsCentred) (hB : B.IsCentred) :
    CutsIsotopic
      (Function.update τ c ((τ c).rule h K₁ w₀ hK₁ hw₀ hz₁ htop₀ hm hfoot₀ hrow₀ hsq₀))
      (Function.update τ c ((τ c).rule h K₁ w₁ hK₁ hw₁ hz₁ htop₁ hm hfoot₁ hrow₁ hsq₁))
      (TailSystem.bottom _ (hsep w₀ hw₀ htop₀ hfoot₀ hrow₀ hsq₀ (fun _ => le_max_left _ _)
        fun _ _ _ _ => rfl))
      (TailSystem.bottom _ (hsep w₁ hw₁ htop₁ hfoot₁ hrow₁ hsq₁ (fun _ => le_max_right _ _)
        fun _ _ hw _ => hw.symm)) := by
  -- the rows have no zeros up to a height above `z₁`
  have hb : z₁ < (z₁ + (t₁ + (τ c).depth)) / 2 := by linarith
  have hb' : (z₁ + (t₁ + (τ c).depth)) / 2 < t₁ + (τ c).depth := by linarith
  have hd := h.neg_depth_lt
  have hne : ∀ w' : ℝ → ℝ × ℝ, (∀ z, z₁ ≤ z → w' z = w z) → (∀ z, z < m → w' z = w z) →
      (∀ z ∈ Icc 0 z₁, w' z ≠ 0) → ∀ z, z ≤ (z₁ + (t₁ + (τ c).depth)) / 2 → w' z ≠ 0 := by
    intro w' ht hf hr z hz
    rcases lt_or_ge z 0 with hz0 | hz0
    · rw [hf z (by linarith), (h.foot (z := z) (by linarith [(τ c).margin_pos]) (by linarith)).2]
      simp
    · rcases le_or_gt z z₁ with hz1 | hz1
      · exact hr z ⟨hz0, hz1⟩
      · rw [ht z hz1.le]
        exact h.row_ne_zero hz0 (by linarith)
  obtain ⟨W, hW, hW0, hW1, hWtop, hWfoot, hWne, hWle, hWeq⟩ := exists_rowHomotopy hw₀ hw₁ hm hb
    (hne w₀ (fun z hz => (htop₀ z hz).2) (fun z hz => (hfoot₀ z hz).2) hrow₀)
    (hne w₁ (fun z hz => (htop₁ z hz).2) (fun z hz => (hfoot₁ z hz).2) hrow₁)
    (fun z hz => (htop₀ z hz).2.trans (htop₁ z hz).2.symm)
    (fun z hz => (hfoot₀ z hz).2.trans (hfoot₁ z hz).2.symm) hθ₀ hθ₁ ha₀ ha₁ he0 he1
  -- the family of systems of tails
  have hKc : ContDiff ℝ ∞ fun p : ℝ × ℝ => K₁ p.2 := hK₁.comp contDiff_snd
  have htop : ∀ p : ℝ × ℝ, z₁ ≤ p.2 → K₁ p.2 = K p.2 ∧ W p = w p.2 := fun p hp =>
    ⟨(htop₀ p.2 hp).1, (hWtop p hp).trans (htop₀ p.2 hp).2⟩
  have hfoot : ∀ p : ℝ × ℝ, p.2 < m → K₁ p.2 = K p.2 ∧ W p = w p.2 := fun p hp =>
    ⟨(hfoot₀ p.2 hp).1, (hWfoot p hp).trans (hfoot₀ p.2 hp).2⟩
  have hrow : ∀ p : ℝ × ℝ, p.2 ∈ Icc 0 z₁ → W p ≠ 0 := fun p hp => hWne p hp.2
  have hsq : ∀ p : ℝ × ℝ, p.2 ∈ Ioc 0 z₁ → ∀ ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth,
      K₁ p.2 + ξ • W p ∈ openSquare := by
    intro p hp ξ hξ
    rcases htube p.2 hp with ⟨e1, e2⟩ | hdisc
    · rw [hWeq p ⟨hp.1.le, hp.2⟩ e1 e2]
      exact hsq₀ p.2 hp ξ hξ
    · refine hdisc _ ?_
      rw [sqrt_smul_sq_add_sq]
      exact mul_le_mul (abs_le.2 hξ) (hWle p) (Real.sqrt_nonneg _) (τ c).halfWidth_pos.le
  have hsep' : ∀ s ∈ Ioo (-1 : ℝ) 2,
      (ruleFamily h hKc hW hz₁ htop hm hfoot hrow hsq s).IsSeparated := fun s _ =>
    hsep (fun z => W (s, z)) (hW.comp (contDiff_prodMk_right s)) (fun z hz => htop (s, z) hz)
      (fun z hz => hfoot (s, z) hz) (fun z hz => hrow (s, z) hz) (fun z hz => hsq (s, z) hz)
      (fun z => hWle (s, z)) fun z hz e1 e2 => hWeq (s, z) hz e1 e2
  have key := cutsIsotopic_ruleFamily h hKc hW hz₁ htop hm hfoot hrow hsq hsep' hA hB
    (s := 0) (s' := 1) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  -- the two ends of the family
  have e0 : ruleFamily h hKc hW hz₁ htop hm hfoot hrow hsq 0 =
      Function.update τ c ((τ c).rule h K₁ w₀ hK₁ hw₀ hz₁ htop₀ hm hfoot₀ hrow₀ hsq₀) :=
    congrArg (Function.update τ c)
      (Tail.rule_congr h rfl (funext fun z => hW0 (0, z) le_rfl) _ _ hz₁ _ hm _ _ _ _ _ _ _ _ _)
  have e1 : ruleFamily h hKc hW hz₁ htop hm hfoot hrow hsq 1 =
      Function.update τ c ((τ c).rule h K₁ w₁ hK₁ hw₁ hz₁ htop₁ hm hfoot₁ hrow₁ hsq₁) :=
    congrArg (Function.update τ c)
      (Tail.rule_congr h rfl (funext fun z => hW1 (1, z) le_rfl) _ _ hz₁ _ hm _ _ _ _ _ _ _ _ _)
  have aux : ∀ (σ σ' ρ ρ' : D.TailSystem) (_ : σ = ρ) (_ : σ' = ρ') (hσ : σ.IsSeparated)
      (hσ' : σ'.IsSeparated) (hρ : ρ.IsSeparated) (hρ' : ρ'.IsSeparated),
      CutsIsotopic σ σ' (σ.bottom hσ) (σ'.bottom hσ') →
        CutsIsotopic ρ ρ' (ρ.bottom hρ) (ρ'.bottom hρ') := by
    intro σ σ' ρ ρ' e e' hσ hσ' hρ hρ' H
    subst e e'
    exact H
  exact aux _ _ _ _ e0 e1 _ _ _ _ key

/-- **Turning the rows of a ruled tail inside a tube.** Let `τ` be a separated system of tails
with a ruled tail whose core and rows are replaced by a core `K₁` and rows `w₀`, so that the
new system is separated, and also by `K₁` and rows `w₁`, where `w₀` and `w₁` have angles on the
replaced interval of heights `[0, z₁]` that are continuous and agree at `0` and at `z₁`.
Suppose that at every replaced height at which the two rows differ in their vector or in their
angle, the disc around the point of the core whose radius is half the width of the band times
the length of the longer of the two row vectors lies over the open square and avoids the
ribbons of the diagram, the continuations of the other coupons and the upper parts of the
continuations of the coupon. Then the second system is separated as well, and the diagrams cut
along the two systems have isotopic tangles. -/
theorem cutsIsotopic_update_rule_of_angle_of_tube (hτ : τ.IsSeparated)
    (h : (τ c).IsRuled t₁ K w) {K₁ w₀ w₁ : ℝ → ℝ × ℝ} (hK₁ : ContDiff ℝ ∞ K₁)
    (hw₀ : ContDiff ℝ ∞ w₀) (hw₁ : ContDiff ℝ ∞ w₁) {z₁ m : ℝ} (hz₁ : z₁ < t₁ + (τ c).depth)
    (htop₀ : ∀ z, z₁ ≤ z → K₁ z = K z ∧ w₀ z = w z)
    (htop₁ : ∀ z, z₁ ≤ z → K₁ z = K z ∧ w₁ z = w z) (hm : 0 < m)
    (hfoot₀ : ∀ z, z < m → K₁ z = K z ∧ w₀ z = w z)
    (hfoot₁ : ∀ z, z < m → K₁ z = K z ∧ w₁ z = w z) (hrow₀ : ∀ z ∈ Icc 0 z₁, w₀ z ≠ 0)
    (hrow₁ : ∀ z ∈ Icc 0 z₁, w₁ z ≠ 0)
    (hsq₀ : ∀ z ∈ Ioc 0 z₁, ∀ ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth,
      K₁ z + ξ • w₀ z ∈ openSquare)
    (hsq₁ : ∀ z ∈ Ioc 0 z₁, ∀ ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth,
      K₁ z + ξ • w₁ z ∈ openSquare)
    (hs₀ : TailSystem.IsSeparated
      (Function.update τ c ((τ c).rule h K₁ w₀ hK₁ hw₀ hz₁ htop₀ hm hfoot₀ hrow₀ hsq₀)))
    {θ₀ θ₁ : ℝ → ℝ} (hθ₀ : ContinuousOn θ₀ (Icc 0 z₁)) (hθ₁ : ContinuousOn θ₁ (Icc 0 z₁))
    (ha₀ : ∀ z ∈ Icc 0 z₁,
      w₀ z = (rowLength w₀ z * Real.cos (θ₀ z), rowLength w₀ z * Real.sin (θ₀ z)))
    (ha₁ : ∀ z ∈ Icc 0 z₁,
      w₁ z = (rowLength w₁ z * Real.cos (θ₁ z), rowLength w₁ z * Real.sin (θ₁ z)))
    (he0 : θ₀ 0 = θ₁ 0) (he1 : θ₀ z₁ = θ₁ z₁)
    (htube : ∀ z ∈ Ioc 0 z₁, w₀ z = w₁ z ∧ θ₀ z = θ₁ z ∨ ∀ v : ℝ × ℝ, √(v.1 ^ 2 + v.2 ^ 2) ≤
      (τ c).halfWidth * max (rowLength w₀ z) (rowLength w₁ z) → K₁ z + v ∈ openSquare)
    (hmiss : ∀ z ∈ Ico m z₁, w₀ z = w₁ z ∧ θ₀ z = θ₁ z ∨ ∀ v : ℝ × ℝ, √(v.1 ^ 2 + v.2 ^ 2) ≤
      (τ c).halfWidth * max (rowLength w₀ z) (rowLength w₁ z) →
      atHeight (K₁ z + v) z ∉ τ.staticSet c z₁)
    (hA : A.IsCentred) (hB : B.IsCentred) :
    ∃ hs₁ : TailSystem.IsSeparated
        (Function.update τ c ((τ c).rule h K₁ w₁ hK₁ hw₁ hz₁ htop₁ hm hfoot₁ hrow₁ hsq₁)),
      CutsIsotopic
        (Function.update τ c ((τ c).rule h K₁ w₀ hK₁ hw₀ hz₁ htop₀ hm hfoot₀ hrow₀ hsq₀))
        (Function.update τ c ((τ c).rule h K₁ w₁ hK₁ hw₁ hz₁ htop₁ hm hfoot₁ hrow₁ hsq₁))
        (TailSystem.bottom _ hs₀) (TailSystem.bottom _ hs₁) := by
  have hsep : ∀ (w' : ℝ → ℝ × ℝ) (hw' : ContDiff ℝ ∞ w')
      (htop' : ∀ z, z₁ ≤ z → K₁ z = K z ∧ w' z = w z)
      (hfoot' : ∀ z, z < m → K₁ z = K z ∧ w' z = w z) (hrow' : ∀ z ∈ Icc 0 z₁, w' z ≠ 0)
      (hsq' : ∀ z ∈ Ioc 0 z₁, ∀ ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth,
        K₁ z + ξ • w' z ∈ openSquare),
      (∀ z, √((w' z).1 ^ 2 + (w' z).2 ^ 2) ≤ max (rowLength w₀ z) (rowLength w₁ z)) →
      (∀ z ∈ Icc 0 z₁, w₀ z = w₁ z → θ₀ z = θ₁ z → w' z = w₀ z) →
      TailSystem.IsSeparated (Function.update τ c
        ((τ c).rule h K₁ w' hK₁ hw' hz₁ htop' hm hfoot' hrow' hsq')) := by
    intro w' hw' htop' hfoot' hrow' hsq' hle hag
    refine hτ.update_rule h hK₁ hw' hz₁ htop' hm hfoot' hrow' hsq' fun ℓ hℓ z hz => ?_
    have hz0 : z ∈ Icc 0 z₁ := ⟨hm.le.trans hz.1, hz.2.le⟩
    rcases hmiss z hz with ⟨e1, e2⟩ | hdisc
    · rw [hag z hz0 e1 e2]
      exact notMem_staticSet_of_isSeparated_update_rule h hK₁ hw₀ hz₁ htop₀ hm hfoot₀ hrow₀
        hsq₀ hs₀ hℓ ⟨hz0.1, hz.2⟩
    · refine hdisc _ ?_
      have hcol := τ.legColumn_mem ℓ
      rw [hℓ] at hcol
      rw [sqrt_smul_sq_add_sq]
      exact mul_le_mul (abs_le.2 ⟨by linarith [hcol.1], by linarith [hcol.2]⟩) (hle z)
        (Real.sqrt_nonneg _) (τ c).halfWidth_pos.le
  exact ⟨hsep w₁ hw₁ htop₁ hfoot₁ hrow₁ hsq₁ (fun _ => le_max_right _ _) fun _ _ hw _ => hw.symm,
    cutsIsotopic_update_rule_of_angle h hK₁ hw₀ hw₁ hz₁ htop₀ htop₁ hm hfoot₀ hfoot₁ hrow₀ hrow₁
      hsq₀ hsq₁ hθ₀ hθ₁ ha₀ ha₁ he0 he1 htube hsep hA hB⟩

end TailSystem

end Diagram

end RibbonGraphB

end
