/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.EndNormal.Coords
import Canon.Lemmas.Skein.EndNormal.Immersed
import Canon.Lemmas.Skein.EndNormal.Linear
import Canon.Lemmas.Skein.EndNormal.Prepared

/-!
# The end normal form of a boundary tangle of a surface

Every boundary tangle of a surface with boundary is isotopic to one whose bands leave the
boundary as straight ribbons in given oriented charts at the end points: near the end `e` of the
rectangle `j` the band is `(τ, s) ↦ (ψ (κ * τ, y), h + ρ * s)`, of constant height `h` over the
segment of the chart `ψ` orthogonal to the boundary line at the point `(0, y)`, run through at a
constant speed `κ`; the half-height `ρ` of the ribbons is the same at all ends.  The end points
and their heights do not change, and the isotopy does not depend on the labels of the ends.

Such tangles can be continued across the boundary: this is used to close up a tangle in a
surface glued on along boundary arcs.

## Main definitions

* `Skein.KRel.IsRibbonEnd ρ b e w`: up to the distance `w` from the end `e` the band `b` is the
  vertical ribbon of half-height `ρ` over its core.
* `Skein.KRel.IsStraightEnd ψ y h ρ b e`: near the end `e` the band `b` is the straight ribbon
  of the chart `ψ` over the segment orthogonal to the boundary at `(0, y)`, at the height `h`.

## Main results

* `Skein.KRel.exists_isotopicB_isStraightEnd`: one end is made straight.
* `Skein.IsTangleParam.exists_isotopicB_straightEnds`: all ends are made straight.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {S : Type*} [TopologicalSpace S]

/-- Up to the distance `w` from its end `e` the band `b` is the vertical ribbon of half-height
`ρ` over its core: the point of parameter `(t, s)` lies over the point of the core at `t`, at
the height of the core plus `ρ * s`. -/
def IsRibbonEnd (ρ : ℝ) (b : ℝ × ℝ → S × ℝ) (e : Bool) (w : ℝ) : Prop :=
  ∀ τ ∈ Icc (0 : ℝ) w, ∀ s : ℝ,
    b (fromEnd e τ, s) = ((b (fromEnd e τ, 0)).1, (b (fromEnd e τ, 0)).2 + ρ * s)

/-- Near its end `e` the band `b` is the straight ribbon of half-height `ρ` at the height `h`
over the segment of the chart `ψ` orthogonal to the boundary line at the point `(0, y)`, run
through at a constant speed: at the distance `τ ≤ w` from the end the point of parameter `s`
across is `(ψ (κ * τ, y), h + ρ * s)`, for some `κ > 0`. -/
def IsStraightEnd (ψ : EuclideanHalfSpace 2 → S) (y h ρ : ℝ) (b : ℝ × ℝ → S × ℝ) (e : Bool) :
    Prop :=
  ∃ w κ : ℝ, 0 < w ∧ w ≤ 1 / 4 ∧ 0 < κ ∧
    ∀ τ ∈ Icc (0 : ℝ) w, ∀ s ∈ Icc (-1 : ℝ) 1,
      b (fromEnd e τ, s) = (ψ (halfPlanePt (κ * τ) y), h + ρ * s)

omit [TopologicalSpace S] in
/-- A ribbon end of a band is one of every band with the same points near the end. -/
theorem IsRibbonEnd.congr {ρ : ℝ} {b b' : ℝ × ℝ → S × ℝ} {e : Bool} {w : ℝ}
    (h : IsRibbonEnd ρ b e w) (hw : w ≤ 1 / 4)
    (hb : ∀ τ ∈ Icc (0 : ℝ) (1 / 4), ∀ s, b' (fromEnd e τ, s) = b (fromEnd e τ, s)) :
    IsRibbonEnd ρ b' e w := fun τ hτ s => by
  have hτ' : τ ∈ Icc (0 : ℝ) (1 / 4) := ⟨hτ.1, hτ.2.trans hw⟩
  rw [hb τ hτ' s, hb τ hτ' 0]
  exact h τ hτ s

omit [TopologicalSpace S] in
/-- A straight end of a band is one of every band with the same points near the end. -/
theorem IsStraightEnd.congr {ψ : EuclideanHalfSpace 2 → S} {y h ρ : ℝ} {b b' : ℝ × ℝ → S × ℝ}
    {e : Bool} (hs : IsStraightEnd ψ y h ρ b e)
    (hb : ∀ τ ∈ Icc (0 : ℝ) (1 / 4), ∀ s, b' (fromEnd e τ, s) = b (fromEnd e τ, s)) :
    IsStraightEnd ψ y h ρ b' e := by
  obtain ⟨w, κ, hw, hw4, hκ, hwin⟩ := hs
  exact ⟨w, κ, hw, hw4, hκ, fun τ hτ s hs' => by
    rw [hb τ ⟨hτ.1, hτ.2.trans hw4⟩ s]
    exact hwin τ hτ s hs'⟩

/-- The parameters near an end of a rectangle are far from the other end. -/
theorem half_lt_fromEnd_fromEnd {e e' : Bool} (he : e' ≠ e) {τ : ℝ} (hτ : τ ≤ 1 / 4) :
    1 / 2 < fromEnd e (fromEnd e' τ) := by
  have he' : e' = !e := by
    cases e <;> cases e' <;> simp_all
  rw [he', fromEnd_not, fromEnd_fromEnd]
  linarith

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {ψ : EuclideanHalfSpace 2 → S}
  {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- **One end is made straight.**  Let the rectangle `j` of a boundary tangle be, up to the
distance `w` from its end `e`, the vertical ribbon of half-height `ρ` over its core, and let
`ψ` be an oriented chart at the boundary with the end point at `ψ (0, y₀)`, `|y₀| < 3`.  Then
the tangle is isotopic, for every labelling of its ends, to one whose rectangle `j` has a
straight end `e` in the chart `ψ`, at the same point and height; the new parametrisation is the
old one on the other rectangles and on the half of the rectangle `j` away from the end `e`, and
what it changes lies over the standard half-disc of `ψ`. -/
theorem exists_isotopicB_isStraightEnd [T2Space S] (hψ : IsOrientedHalfDisc o ψ)
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a) {j : Fin m} {e : Bool} {w ρ y₀ : ℝ}
    (hw : 0 < w) (hw4 : w ≤ 1 / 4) (hρ : 0 < ρ) (hrib : IsRibbonEnd ρ (a j) e w)
    (hy₀ : |y₀| < 3) (hend : (a j (fromEnd e 0, 0)).1 = ψ (halfPlanePt 0 y₀)) :
    ∃ (a₁ : Fin m → ℝ × ℝ → S × ℝ) (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a₁),
      (∀ {L : Type} (σ : Fin m → Bool → L),
        (StatedTangle.ofParam hp σ).IsotopicB (StatedTangle.ofParam h₁ σ)) ∧
      IsStraightEnd ψ y₀ (a j (fromEnd e 0, 0)).2 ρ (a₁ j) e ∧
      (∀ j' p, (j' = j → 1 / 2 < fromEnd e p.1) → a₁ j' p = a j' p) ∧
      ∀ j', ∀ p ∈ bandRect, a₁ j' p = a j' p ∨ (a₁ j' p).1 ∈ ψ '' standardHalfDisc := by
  -- the core near the end
  have hline : ContDiff ℝ ∞ fun τ : ℝ => ((fromEnd e τ, 0) : ℝ × ℝ) :=
    (contDiff_fromEnd e).prodMk contDiff_const
  have hmaps : ∀ τ ∈ Icc (0 : ℝ) w, ((fromEnd e τ, 0) : ℝ × ℝ) ∈ bandRect := fun τ hτ =>
    ⟨fromEnd_mem_Icc e ⟨hτ.1, by linarith [hτ.2]⟩, by norm_num, by norm_num⟩
  have hcore : ContMDiffOn 𝓘(ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (fun τ => a j (fromEnd e τ, 0))
      (Icc (0 : ℝ) w) :=
    (hp.1.2.1 j).comp hline.contMDiff.contMDiffOn hmaps
  have hγ : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (fun τ => (a j (fromEnd e τ, 0)).1) (Icc (0 : ℝ) w) :=
    contMDiff_fst.comp_contMDiffOn hcore
  have hη : ContDiffOn ℝ ∞ (fun τ => (a j (fromEnd e τ, 0)).2) (Icc (0 : ℝ) w) :=
    (contMDiff_snd.comp_contMDiffOn hcore).contDiffOn
  obtain ⟨w₁, X, Y, hw₁, hw₁w, hX, hY, hX0, hY0, hXY⟩ := hψ.exists_coords hw hγ hend
  set h₀ : ℝ := (a j (fromEnd e 0, 0)).2 with hh₀
  obtain ⟨Z, hZ, hZe⟩ := exists_contDiff_extension_Icc hw
    (f := fun τ => ((a j (fromEnd e τ, 0)).2 - h₀) / (4 * ρ))
    ((hη.sub contDiffOn_const).div_const _)
  have hZ0 : Z 0 = 0 := by
    rw [hZe 0 ⟨le_rfl, hw.le⟩]
    show ((a j (fromEnd e 0, 0)).2 - h₀) / (4 * ρ) = 0
    rw [← hh₀, sub_self, zero_div]
  -- the change of heights
  set f : ℝ → ℝ := fun z => h₀ + 4 * ρ * z with hfdef
  have hf : IsHeightChange f := by
    refine ⟨by fun_prop, fun h => ?_⟩
    have hd : HasDerivAt f (4 * ρ * 1) h := ((hasDerivAt_id h).const_mul (4 * ρ)).const_add h₀
    rw [hd.deriv]
    positivity
  -- a window inside the box of the chart
  have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), X τ ≤ 3 ∧ |Y τ| ≤ 3 ∧ |Z τ| ≤ 2 := by
    have h1 : ∀ᶠ τ in 𝓝 (0 : ℝ), X τ < 3 :=
      hX.continuous.continuousAt.eventually (gt_mem_nhds (by rw [hX0]; norm_num))
    have h2 : ∀ᶠ τ in 𝓝 (0 : ℝ), |Y τ| < 3 :=
      hY.continuous.abs.continuousAt.eventually (gt_mem_nhds (by
        show |Y 0| < 3
        rw [hY0]
        exact hy₀))
    have h3 : ∀ᶠ τ in 𝓝 (0 : ℝ), |Z τ| < 2 :=
      hZ.continuous.abs.continuousAt.eventually (gt_mem_nhds (by
        show |Z 0| < 2
        rw [hZ0]
        norm_num))
    filter_upwards [h1, h2, h3] with τ a1 a2 a3 using ⟨a1.le, a2.le, a3.le⟩
  obtain ⟨r, hr, hrbox⟩ := exists_pos_forall_Icc_of_eventually hev
  set w₂ : ℝ := min w₁ r with hw₂def
  have hw₂ : 0 < w₂ := lt_min hw₁ hr
  have hw₂w₁ : w₂ ≤ w₁ := min_le_left _ _
  have hw₂w : w₂ ≤ w := hw₂w₁.trans hw₁w
  have hsub₁ : ∀ τ ∈ Icc (0 : ℝ) w₂, τ ∈ Icc (0 : ℝ) w₁ := fun τ hτ => ⟨hτ.1, hτ.2.trans hw₂w₁⟩
  have hsub : ∀ τ ∈ Icc (0 : ℝ) w₂, τ ∈ Icc (0 : ℝ) w := fun τ hτ => ⟨hτ.1, hτ.2.trans hw₂w⟩
  have hsubr : ∀ τ ∈ Icc (0 : ℝ) w₂, τ ∈ Icc (0 : ℝ) r := fun τ hτ =>
    ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩
  -- the window is the ribbon of the chart
  have hwin : ∀ τ ∈ Icc (0 : ℝ) w₂, ∀ s ∈ Icc (-1 : ℝ) 1,
      a j (fromEnd e τ, s) = halfChart ψ f (curveRibbon X Y Z (τ, s)) := by
    intro τ hτ s _
    rw [hrib τ (hsub τ hτ) s]
    refine Prod.ext (hXY τ (hsub₁ τ hτ)).2 ?_
    show (a j (fromEnd e τ, 0)).2 + ρ * s = h₀ + 4 * ρ * (Z τ + s / 4)
    rw [hZe τ (hsub τ hτ)]
    field_simp
    ring
  have hXpos : ∀ τ ∈ Ioc (0 : ℝ) w₂, 0 < X τ := by
    intro τ hτ
    have hτ' : τ ∈ Icc (0 : ℝ) w₂ := ⟨hτ.1.le, hτ.2⟩
    obtain ⟨hnn, hpt⟩ := hXY τ (hsub₁ τ hτ')
    refine lt_of_le_of_ne hnn fun h0 => ?_
    have hb : (a j (fromEnd e τ, 0)).1 ∈ (𝓡∂ 2).boundary S := by
      have hpt' : (a j (fromEnd e τ, 0)).1 = ψ (halfPlanePt (X τ) (Y τ)) := hpt
      rw [hpt']
      refine (hψ.2.2.2 _).2 ?_
      show (halfPlanePt (X τ) (Y τ)).val 0 = 0
      rw [halfPlanePt_val_zero, ← h0, max_self]
    have hb' := (hp.1.2.2.2.2.1 j _ (hmaps τ (hsub τ hτ'))).1
      (TangleStack.mem_boundary_prod_real_iff.2 hb)
    have hτ4 : τ ≤ 1 / 4 := hτ.2.trans (hw₂w.trans hw4)
    cases e
    · simp only [fromEnd_false] at hb'
      rcases hb' with h | h <;> linarith [hτ.1]
    · simp only [fromEnd_true] at hb'
      rcases hb' with h | h <;> linarith [hτ.1]
  have hbox : ∀ τ ∈ Icc (0 : ℝ) w₂, ∀ s ∈ Icc (-1 : ℝ) 1,
      curveRibbon X Y Z (τ, s) ∈ halfBox := by
    intro τ hτ s hs
    obtain ⟨b1, b2, b3⟩ := hrbox τ (hsubr τ hτ)
    have b3' := abs_le.1 b3
    exact ⟨(hXY τ (hsub₁ τ hτ)).1, b1, b2, by
      show -3 ≤ Z τ + s / 4
      linarith [b3'.1, hs.1], by
      show Z τ + s / 4 ≤ 3
      linarith [b3'.2, hs.2]⟩
  have himm : deriv X 0 ≠ 0 ∨ deriv Y 0 ≠ 0 :=
    deriv_ne_zero_of_endWindow hψ hf hp hw₂ (hw₂w.trans (hw4.trans (by norm_num))) hwin hX hY hZ
      fun τ hτ => (hXY τ (hsub₁ τ hτ)).1
  obtain ⟨a₁, h₁, w₃, X₁, hiso, hw₃, hw₃w₂, hX₁, hX₁0, hder, hwin₁, hoff, hloc⟩ :=
    exists_isotopicB_straightEnd hψ hf hp hw₂
      (lt_of_le_of_lt (hw₂w.trans hw4) (by norm_num)) hwin hX hY hZ hX0 hXpos hbox himm
      (v₀ := 1 / 2) (by norm_num)
  have hw₃4 : w₃ ≤ 1 / 4 := hw₃w₂.trans (hw₂w.trans hw4)
  -- the straight end is run through at constant speed
  obtain ⟨a₂, h₂, w₄, κ, hiso₂, hw₄, hw₄w₃, hκ, hwin₂, hoff₂, hloc₂⟩ :=
    exists_isotopicB_endWindow_linear hψ hf h₁ hw₃ (lt_of_le_of_lt hw₃4 (by norm_num)) hwin₁
      hX₁ hX₁0 hder (by rw [hY0]; exact hy₀.le) (by rw [hZ0]; norm_num) (v₀ := 1 / 2)
      (by norm_num)
  refine ⟨a₂, h₂, fun σ => (hiso σ).trans (hiso₂ σ), ⟨w₄, κ, hw₄, hw₄w₃.trans hw₃4, hκ,
    fun τ hτ s hs => ?_⟩, fun j' p h => (hoff₂ j' p h).trans (hoff j' p h),
    fun j' p hp => (hloc₂ j' p hp).elim (fun e' => e' ▸ hloc j' p hp) Or.inr⟩
  rw [hwin₂ τ hτ s hs, hY0, hZ0]
  refine Prod.ext rfl ?_
  show h₀ + 4 * ρ * (0 + s / 4) = h₀ + ρ * s
  ring

/-- **The end normal form, at the ends of a given set.**  Let `P` be a set of ends of a boundary
tangle of a surface and `ψ j e` oriented charts at the boundary with the end point of every end
`(j, e)` of `P` at the point `ψ j e (0, y₀ j e)`, `|y₀ j e| < 3`.  Then the tangle is isotopic,
for every labelling of its ends, to a tangle whose ends in `P` are straight in these charts, at
the same heights, with ribbons of one half-height `ρ`; every end of the new tangle is the
vertical segment of half-height `ρ` about the middle point of the old end. -/
theorem _root_.Skein.IsTangleParam.exists_isotopicB_straightEnds_of_mem [T2Space S]
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a) (P : Set (Fin m × Bool))
    {ψ : Fin m → Bool → EuclideanHalfSpace 2 → S}
    (hψ : ∀ q ∈ P, IsOrientedHalfDisc o (ψ q.1 q.2))
    {y₀ : Fin m → Bool → ℝ} (hy₀ : ∀ q ∈ P, |y₀ q.1 q.2| < 3)
    (hend : ∀ q ∈ P, (a q.1 (fromEnd q.2 0, 0)).1 = ψ q.1 q.2 (halfPlanePt 0 (y₀ q.1 q.2))) :
    ∃ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ)
      (h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c' a') (ρ : ℝ), 0 < ρ ∧
      (∀ {L : Type} (σ : Fin m → Bool → L),
        (StatedTangle.ofParam hp σ).IsotopicB (StatedTangle.ofParam h' σ)) ∧
      (∀ j e, ∀ s ∈ Icc (-1 : ℝ) 1, a' j (fromEnd e 0, s) =
        ((a j (fromEnd e 0, 0)).1, (a j (fromEnd e 0, 0)).2 + ρ * s)) ∧
      ∀ q ∈ P, IsStraightEnd (ψ q.1 q.2) (y₀ q.1 q.2) (a q.1 (fromEnd q.2 0, 0)).2 ρ
        (a' q.1) q.2 := by
  classical
  obtain ⟨c', a₀, h₀, ρ, w, hρ, hw, hw4, hiso₀, hcore₀, hrib₀⟩ :=
    hp.exists_isotopicB_verticalEnds
  -- all ends of the prepared tangle are vertical ribbons
  have hribbon : ∀ j e, IsRibbonEnd ρ (a₀ j) e w := by
    intro j e τ hτ s
    have ht : fromEnd e τ ∈ Icc (0 : ℝ) 1 := fromEnd_mem_Icc e ⟨hτ.1, by linarith [hτ.2]⟩
    have hn : fromEnd e τ ≤ w ∨ 1 - w ≤ fromEnd e τ := by
      cases e
      · exact Or.inl hτ.2
      · exact Or.inr (by simp only [fromEnd_true]; linarith [hτ.2])
    rw [hrib₀ j _ ht hn s, hcore₀]
  -- the ends are made straight one after the other
  have key : ∀ F : Finset (Fin m × Bool), (∀ q ∈ F, q ∈ P) →
      ∃ (a₁ : Fin m → ℝ × ℝ → S × ℝ)
      (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c' a₁),
      (∀ {L : Type} (σ : Fin m → Bool → L),
        (StatedTangle.ofParam h₀ σ).IsotopicB (StatedTangle.ofParam h₁ σ)) ∧
      (∀ q ∈ F, IsStraightEnd (ψ q.1 q.2) (y₀ q.1 q.2) (a q.1 (fromEnd q.2 0, 0)).2 ρ
        (a₁ q.1) q.2) ∧
      ∀ q ∉ F, IsRibbonEnd ρ (a₁ q.1) q.2 w ∧
        a₁ q.1 (fromEnd q.2 0, 0) = a q.1 (fromEnd q.2 0, 0) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      exact fun _ => ⟨a₀, h₀, fun σ => StatedTangle.IsotopicB.refl _, fun q hq => by simp at hq,
        fun q _ => ⟨hribbon q.1 q.2, hcore₀ q.1 _⟩⟩
    | insert q F hq ih =>
      intro hFP
      obtain ⟨a₁, h₁, hiso₁, hstr₁, hrest₁⟩ :=
        ih fun q' hq' => hFP q' (Finset.mem_insert_of_mem hq')
      have hqP : q ∈ P := hFP q (Finset.mem_insert_self _ _)
      obtain ⟨j, e⟩ := q
      obtain ⟨hrib, hpt⟩ := hrest₁ (j, e) hq
      obtain ⟨a₂, h₂, hiso₂, hstr₂, hoff, -⟩ := exists_isotopicB_isStraightEnd (hψ (j, e) hqP) h₁
        hw hw4 hρ hrib (hy₀ (j, e) hqP) (by
          show (a₁ j (fromEnd e 0, 0)).1 = _
          rw [hpt]
          exact hend (j, e) hqP)
      have hsame : ∀ q' : Fin m × Bool, q' ≠ (j, e) → ∀ τ ∈ Icc (0 : ℝ) (1 / 4), ∀ s,
          a₂ q'.1 (fromEnd q'.2 τ, s) = a₁ q'.1 (fromEnd q'.2 τ, s) := by
        rintro ⟨j', e'⟩ hne τ hτ s
        refine hoff j' _ fun hj => ?_
        have he : e' ≠ e := fun he => hne (by rw [hj, he])
        exact half_lt_fromEnd_fromEnd he hτ.2
      have h014 : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 4) := ⟨le_rfl, by norm_num⟩
      refine ⟨a₂, h₂, fun σ => (hiso₁ σ).trans (hiso₂ σ), fun q' hq' => ?_, fun q' hq' => ?_⟩
      · rcases Finset.mem_insert.1 hq' with rfl | hq'F
        · have hpt2 : (a₁ j (fromEnd e 0, 0)).2 = (a j (fromEnd e 0, 0)).2 := by rw [hpt]
          rw [← hpt2]
          exact hstr₂
        · exact (hstr₁ q' hq'F).congr (hsame q' fun h => hq (h ▸ hq'F))
      · have hne : q' ≠ (j, e) := fun h => hq' (h ▸ Finset.mem_insert_self _ _)
        have hq'F : q' ∉ F := fun h => hq' (Finset.mem_insert_of_mem h)
        obtain ⟨hr, hp'⟩ := hrest₁ q' hq'F
        exact ⟨hr.congr hw4 (hsame q' hne), (hsame q' hne 0 h014 0).trans hp'⟩
  obtain ⟨a₁, h₁, hiso₁, hstr₁, hrest₁⟩ :=
    key (Finset.univ.filter (· ∈ P)) fun q hq => (Finset.mem_filter.1 hq).2
  have hmemF : ∀ q : Fin m × Bool, q ∈ Finset.univ.filter (· ∈ P) ↔ q ∈ P := fun q => by simp
  refine ⟨c', a₁, h₁, ρ, hρ, fun σ => (hiso₀ σ).trans (hiso₁ σ), fun j e s hs => ?_,
    fun q hq => hstr₁ q ((hmemF q).2 hq)⟩
  by_cases hq : (j, e) ∈ P
  · -- a straight end starts at the given point
    obtain ⟨w', κ, hw', -, -, hwin⟩ := hstr₁ (j, e) ((hmemF _).2 hq)
    rw [hwin 0 ⟨le_rfl, hw'.le⟩ s hs, mul_zero]
    exact Prod.ext (hend (j, e) hq).symm rfl
  · obtain ⟨hrib, hmid⟩ := hrest₁ (j, e) fun h => hq ((hmemF _).1 h)
    rw [hrib 0 ⟨le_rfl, hw.le⟩ s, hmid]

/-- **The end normal form.**  Let `ψ j e` be oriented charts at the boundary of a surface with
the end points of a boundary tangle at the points `ψ j e (0, y₀ j e)`, `|y₀ j e| < 3`.  Then the
tangle is isotopic, for every labelling of its ends, to a tangle all of whose ends are straight
in these charts, at the same points and heights, with ribbons of one half-height `ρ`. -/
theorem _root_.Skein.IsTangleParam.exists_isotopicB_straightEnds [T2Space S]
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a)
    {ψ : Fin m → Bool → EuclideanHalfSpace 2 → S} (hψ : ∀ j e, IsOrientedHalfDisc o (ψ j e))
    {y₀ : Fin m → Bool → ℝ} (hy₀ : ∀ j e, |y₀ j e| < 3)
    (hend : ∀ j e, (a j (fromEnd e 0, 0)).1 = ψ j e (halfPlanePt 0 (y₀ j e))) :
    ∃ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ)
      (h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c' a') (ρ : ℝ), 0 < ρ ∧
      (∀ {L : Type} (σ : Fin m → Bool → L),
        (StatedTangle.ofParam hp σ).IsotopicB (StatedTangle.ofParam h' σ)) ∧
      ∀ j e, IsStraightEnd (ψ j e) (y₀ j e) (a j (fromEnd e 0, 0)).2 ρ (a' j) e := by
  obtain ⟨c', a', h', ρ, hρ, hiso, -, hstr⟩ := hp.exists_isotopicB_straightEnds_of_mem univ
    (fun q _ => hψ q.1 q.2) (fun q _ => hy₀ q.1 q.2) fun q _ => hend q.1 q.2
  exact ⟨c', a', h', ρ, hρ, hiso, fun j e => hstr (j, e) (mem_univ _)⟩

end Skein.KRel
