/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.EndNormal.Main

/-!
# Sliding the straight ends of a boundary tangle along the boundary

A straight end of a boundary tangle (`Skein.KRel.IsStraightEnd`) is a ribbon of constant height
over a segment of a chart at the boundary, orthogonal to the boundary line at the point
`(0, y)`.  The tangle has no other point near the end, so the end can be moved sideways in the
chart, to the point `(0, y + d)` for every small `d`, by an isotopy which moves only the part of
the band next to the end; the height of the end does not change.  Sliding the ends one after
the other, each by an amount which avoids finitely many values, brings the ends of a tangle to
pairwise different places.

## Main results

* `Skein.KRel.exists_isotopicB_isStraightEnd_add`: one straight end is slid along the boundary
  by any small amount.
* `Skein.IsTangleParam.exists_isotopicB_isStraightEnd_injective`: the straight ends of a tangle
  are slid to pairwise different places, the place of an end being read by any function which
  is injective in the displacement.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {ψ : EuclideanHalfSpace 2 → S}
  {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- **A straight end is slid along the boundary.**  Let the rectangle `j` of a boundary tangle
have a straight end `e` in the oriented chart `ψ`, over the segment orthogonal to the boundary
line at the point `(0, y)`, `|y| < 3`.  Then there is `η > 0` such that for every `d` with
`|d| ≤ η` the tangle is isotopic, for every labelling of its ends, to one whose rectangle `j`
has a straight end `e` in the chart `ψ` at the point `(0, y + d)`, at the same height and with
the same half-height; the new parametrisation is the old one on the other rectangles and on the
half of the rectangle `j` away from the end `e`. -/
theorem exists_isotopicB_isStraightEnd_add [T2Space S] (hψ : IsOrientedHalfDisc o ψ)
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a) {j : Fin m} {e : Bool} {y h ρ : ℝ}
    (hρ : 0 < ρ) (hy : |y| < 3) (hs : IsStraightEnd ψ y h ρ (a j) e) :
    ∃ η : ℝ, 0 < η ∧ ∀ d : ℝ, |d| ≤ η →
      ∃ (a₁ : Fin m → ℝ × ℝ → S × ℝ) (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a₁),
        (∀ {L : Type} (σ : Fin m → Bool → L),
          (StatedTangle.ofParam hp σ).IsotopicB (StatedTangle.ofParam h₁ σ)) ∧
        IsStraightEnd ψ (y + d) h ρ (a₁ j) e ∧
        ∀ j' p, (j' = j → 1 / 2 < fromEnd e p.1) → a₁ j' p = a j' p := by
  obtain ⟨w, κ, hw, hw4, hκ, hwin⟩ := hs
  -- the change of heights
  set f : ℝ → ℝ := fun z => h + 4 * ρ * z with hfdef
  have hf : IsHeightChange f := by
    refine ⟨by fun_prop, fun z => ?_⟩
    have hd : HasDerivAt f (4 * ρ * 1) z := ((hasDerivAt_id z).const_mul (4 * ρ)).const_add h
    rw [hd.deriv]
    positivity
  -- a window inside the box of the chart
  set w' : ℝ := min w (3 / κ) with hw'def
  have hw' : 0 < w' := lt_min hw (by positivity)
  have hw'w : w' ≤ w := min_le_left _ _
  have hw'4 : w' ≤ 1 / 4 := hw'w.trans hw4
  have hκw' : ∀ τ ∈ Icc (0 : ℝ) w', κ * τ ≤ 3 := by
    intro τ hτ
    have h1 : τ ≤ 3 / κ := hτ.2.trans (min_le_right _ _)
    rw [le_div_iff₀ hκ] at h1
    linarith
  have hwin' : ∀ τ ∈ Icc (0 : ℝ) w', ∀ s ∈ Icc (-1 : ℝ) 1,
      a j (fromEnd e τ, s) = halfChart ψ f ((κ * τ, y), 0 + s / 4) := by
    intro τ hτ s hs
    rw [hwin τ ⟨hτ.1, hτ.2.trans hw'w⟩ s hs]
    refine Prod.ext rfl ?_
    show h + ρ * s = h + 4 * ρ * (0 + s / 4)
    ring
  -- the box about the end
  obtain ⟨η₀, hη₀, hbox₀⟩ := exists_pos_forall_eq_endWindow hψ.1.continuous hf.1.continuous hp
    j e hw' (y₀ := y) (z₀ := 0) (fun s hs => by
      have h0 := hwin' 0 ⟨le_rfl, hw'.le⟩ s hs
      rwa [mul_zero] at h0)
  refine ⟨min η₀ (3 - |y|), lt_min hη₀ (by linarith), fun d hd => ?_⟩
  have hdη₀ : |d| ≤ η₀ := hd.trans (min_le_left _ _)
  have hdy : |d| ≤ 3 - |y| := hd.trans (min_le_right _ _)
  -- the moving part of the window
  set v : ℝ := min (w' / 2) (η₀ / κ) with hvdef
  have hv : 0 < v := lt_min (by positivity) (by positivity)
  have hvw' : v < w' := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hκv : ∀ τ ∈ Icc (0 : ℝ) v, κ * τ ≤ η₀ := by
    intro τ hτ
    have h1 : τ ≤ η₀ / κ := hτ.2.trans (min_le_right _ _)
    rw [le_div_iff₀ hκ] at h1
    linarith
  obtain ⟨β, hβ, hβ01, hβ1, hβ0⟩ := exists_contDiff_cutoff hv
  have hub : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ, |u * d * β τ| ≤ |d| := by
    intro u hu τ
    rw [abs_mul, abs_mul, abs_of_nonneg hu.1, abs_of_nonneg (hβ01 τ).1]
    have h1 : u * |d| ≤ 1 * |d| := mul_le_mul_of_nonneg_right hu.2 (abs_nonneg d)
    have h2 : u * |d| * β τ ≤ u * |d| * 1 :=
      mul_le_mul_of_nonneg_left (hβ01 τ).2 (mul_nonneg hu.1 (abs_nonneg d))
    linarith
  -- the hypotheses of the engine
  have hη : ∀ x y' z s : ℝ, |x| ≤ η₀ → |y' - (y + 0 * d * β 0)| ≤ η₀ → |z - 0| ≤ η₀ →
      s ∈ Icc (-1 : ℝ) 1 → halfChart ψ f ((x, y'), z + s / 4) ∈ bandSystemSet c a →
      ∃ τ ∈ Ico (0 : ℝ) w', ∃ s' ∈ Icc (-1 : ℝ) 1,
        halfChart ψ f ((x, y'), z + s / 4) = a j (fromEnd e τ, s') := by
    intro x y' z s hx hy' hz hs hmem
    have e1 : y + 0 * d * β 0 = y := by ring
    rw [e1] at hy'
    exact hbox₀ x y' z s hx hy' hz hs hmem
  have hwin₀ : ∀ τ ∈ Icc (0 : ℝ) w', ∀ s ∈ Icc (-1 : ℝ) 1, a j (fromEnd e τ, s) =
      halfChart ψ f
        (curveRibbon (fun τ => κ * τ) (fun τ => y + 0 * d * β τ) (fun _ => 0) (τ, s)) := by
    intro τ hτ s hs
    rw [hwin' τ hτ s hs]
    have e1 : y + 0 * d * β τ = y := by ring
    show halfChart ψ f ((κ * τ, y), 0 + s / 4) =
      halfChart ψ f ((κ * τ, y + 0 * d * β τ), 0 + s / 4)
    rw [e1]
  have hX : ContDiff ℝ ∞ fun q : ℝ × ℝ => κ * q.2 := contDiff_const.mul contDiff_snd
  have hY : ContDiff ℝ ∞ fun q : ℝ × ℝ => y + q.1 * d * β q.2 :=
    contDiff_const.add ((contDiff_fst.mul contDiff_const).mul (hβ.comp contDiff_snd))
  have hZ : ContDiff ℝ ∞ fun _ : ℝ × ℝ => (0 : ℝ) := contDiff_const
  have hfix : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc v w',
      κ * τ = κ * τ ∧ y + u * d * β τ = y + 0 * d * β τ ∧ (0 : ℝ) = 0 := by
    intro u _ τ hτ
    rw [hβ0 τ hτ.1]
    exact ⟨rfl, by ring, rfl⟩
  have himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) w',
      deriv (fun τ => κ * τ) τ ≠ 0 ∨ deriv (fun τ => y + u * d * β τ) τ ≠ 0 := by
    intro u _ τ _
    left
    have hd : HasDerivAt (fun τ : ℝ => κ * τ) (κ * 1) τ := (hasDerivAt_id τ).const_mul κ
    rw [hd.deriv, mul_one]
    exact hκ.ne'
  have hbox : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) w', ∀ s ∈ Icc (-1 : ℝ) 1,
      curveRibbon (fun τ => κ * τ) (fun τ => y + u * d * β τ) (fun _ => 0) (τ, s) ∈
        halfBox := by
    intro u hu τ hτ s hs
    refine ⟨mul_nonneg hκ.le hτ.1, hκw' τ hτ, ?_, ?_, ?_⟩
    · show |y + u * d * β τ| ≤ 3
      have h1 := hub u hu τ
      have h2 := abs_add_le y (u * d * β τ)
      linarith
    · show (-3 : ℝ) ≤ 0 + s / 4
      linarith [hs.1]
    · show (0 : ℝ) + s / 4 ≤ 3
      linarith [hs.2]
  have hnear : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) v,
      |κ * τ| ≤ η₀ ∧ |y + u * d * β τ - (y + 0 * d * β 0)| ≤ η₀ ∧ |(0 : ℝ) - 0| ≤ η₀ := by
    intro u hu τ hτ
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_of_nonneg (mul_nonneg hκ.le hτ.1)]
      exact hκv τ hτ
    · have e1 : y + u * d * β τ - (y + 0 * d * β 0) = u * d * β τ := by ring
      rw [e1]
      exact (hub u hu τ).trans hdη₀
    · rw [sub_zero, abs_zero]
      exact hη₀.le
  obtain ⟨a₁, h₁, hiso, hwin₁, hoff, -⟩ := exists_isotopicB_endWindow hψ hf hp (j := j) (e := e)
    (w := w') (v := v) (η := η₀) (X := fun _ τ => κ * τ) (Y := fun u τ => y + u * d * β τ)
    (Z := fun _ _ => 0) ⟨hv.le, hvw', by linarith⟩ hη hwin₀ hX hY hZ hfix
    (fun _ _ => mul_zero κ) (fun _ _ τ hτ => mul_pos hκ hτ.1) (fun _ _ => rfl) himm hbox
    (fun _ _ τ _ τ' _ h1 _ => mul_left_cancel₀ hκ.ne' h1) hnear
  refine ⟨a₁, h₁, hiso, ⟨v / 2, κ, by positivity, by linarith, hκ, fun τ hτ s hs => ?_⟩,
    fun j' p hj => hoff j' p fun hj' hmem => ?_⟩
  · have hτw : τ ∈ Icc (0 : ℝ) w' := ⟨hτ.1, by linarith [hτ.2]⟩
    rw [hwin₁ τ hτw s hs]
    have e1 : y + 1 * d * β τ = y + d := by
      rw [hβ1 τ hτ.2]
      ring
    show halfChart ψ f ((κ * τ, y + 1 * d * β τ), 0 + s / 4) =
      (ψ (halfPlanePt (κ * τ) (y + d)), h + ρ * s)
    rw [e1]
    refine Prod.ext rfl ?_
    show h + 4 * ρ * (0 + s / 4) = h + ρ * s
    ring
  · have h1 := hj hj'
    have h2 : fromEnd e p.1 ≤ v := hmem.2
    linarith

/-- **The straight ends are slid to pairwise different places.**  Let all the ends of a
boundary tangle be straight, the end `e` of the rectangle `j` in the oriented chart `ψ j e` at
the point `(0, 0)`, and let `pt q d` read the place of the end `q` slid by `d` in its chart, in
a way which is injective in `d`.  Then the tangle is isotopic, for every labelling of its ends,
to one whose ends are straight in the same charts at the points `(0, d q)`, `|d q| ≤ 1`, at the
same heights and with the same half-height, such that the places `pt q (d q)` of the ends are
pairwise different. -/
theorem _root_.Skein.IsTangleParam.exists_isotopicB_isStraightEnd_injective [T2Space S]
    {X : Type*} (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a)
    {ψ : Fin m → Bool → EuclideanHalfSpace 2 → S} (hψ : ∀ j e, IsOrientedHalfDisc o (ψ j e))
    {h : Fin m → Bool → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hstr : ∀ j e, IsStraightEnd (ψ j e) 0 (h j e) ρ (a j) e)
    (pt : Fin m × Bool → ℝ → X) (hpt : ∀ q, Injective (pt q)) :
    ∃ (d : Fin m × Bool → ℝ) (a₁ : Fin m → ℝ × ℝ → S × ℝ)
      (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a₁),
      (∀ q, |d q| ≤ 1) ∧
      (∀ {L : Type} (σ : Fin m → Bool → L),
        (StatedTangle.ofParam hp σ).IsotopicB (StatedTangle.ofParam h₁ σ)) ∧
      (∀ j e, IsStraightEnd (ψ j e) (d (j, e)) (h j e) ρ (a₁ j) e) ∧
      ∀ q q', pt q (d q) = pt q' (d q') → q = q' := by
  classical
  -- the ends are slid one after the other
  have key : ∀ F : Finset (Fin m × Bool), ∃ (d : Fin m × Bool → ℝ)
      (a₁ : Fin m → ℝ × ℝ → S × ℝ) (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a₁),
      (∀ q, |d q| ≤ 1) ∧ (∀ q ∉ F, d q = 0) ∧
      (∀ {L : Type} (σ : Fin m → Bool → L),
        (StatedTangle.ofParam hp σ).IsotopicB (StatedTangle.ofParam h₁ σ)) ∧
      (∀ j e, IsStraightEnd (ψ j e) (d (j, e)) (h j e) ρ (a₁ j) e) ∧
      ∀ q ∈ F, ∀ q' ∈ F, pt q (d q) = pt q' (d q') → q = q' := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => 0, a, hp, fun _ => by simp, fun _ _ => rfl,
        fun σ => StatedTangle.IsotopicB.refl _, hstr, fun q hq => by simp at hq⟩
    | insert q F hq ih =>
      obtain ⟨d, a₁, h₁, hd1, hd0, hiso₁, hstr₁, hinj₁⟩ := ih
      obtain ⟨j, e⟩ := q
      have hstr_q := hstr₁ j e
      rw [hd0 (j, e) hq] at hstr_q
      obtain ⟨η, hη, hslide⟩ := exists_isotopicB_isStraightEnd_add (hψ j e) h₁ hρ
        (by rw [abs_zero]; norm_num) hstr_q
      -- a displacement which avoids the places of the ends already slid
      set B : Set ℝ := ⋃ q' ∈ (F : Set (Fin m × Bool)), {δ | pt (j, e) δ = pt q' (d q')}
        with hB
      have hBfin : B.Finite := F.finite_toSet.biUnion fun q' _ =>
        Set.Subsingleton.finite fun δ hδ δ' hδ' => hpt (j, e) (hδ.trans hδ'.symm)
      have hmin : 0 < min η 1 := lt_min hη one_pos
      have hinf : (Icc (-(min η 1)) (min η 1)).Infinite := Icc_infinite (by linarith)
      obtain ⟨δ, hδI, hδB⟩ := (hinf.sdiff hBfin).nonempty
      have hδabs : |δ| ≤ min η 1 := abs_le.2 hδI
      obtain ⟨a₂, h₂, hiso₂, hstr₂, hoff⟩ := hslide δ (hδabs.trans (min_le_left _ _))
      have hsame : ∀ q' : Fin m × Bool, q' ≠ (j, e) → ∀ τ ∈ Icc (0 : ℝ) (1 / 4), ∀ s,
          a₂ q'.1 (fromEnd q'.2 τ, s) = a₁ q'.1 (fromEnd q'.2 τ, s) := by
        rintro ⟨j', e'⟩ hne τ hτ s
        refine hoff j' _ fun hj => ?_
        have he : e' ≠ e := fun he => hne (by rw [hj, he])
        exact half_lt_fromEnd_fromEnd he hτ.2
      have hnew : ∀ q' ∈ F, pt (j, e) δ ≠ pt q' (d q') := fun q' hq' heq =>
        hδB (mem_iUnion₂.2 ⟨q', Finset.mem_coe.2 hq', heq⟩)
      refine ⟨Function.update d (j, e) δ, a₂, h₂, fun q' => ?_, fun q' hq' => ?_,
        fun σ => (hiso₁ σ).trans (hiso₂ σ), fun j' e' => ?_, fun q₁ hq₁ q₂ hq₂ heq => ?_⟩
      · by_cases hq'e : q' = (j, e)
        · rw [hq'e, Function.update_self]
          exact hδabs.trans (min_le_right _ _)
        · rw [Function.update_of_ne hq'e]
          exact hd1 q'
      · have hne : q' ≠ (j, e) := fun h => hq' (h ▸ Finset.mem_insert_self _ _)
        rw [Function.update_of_ne hne]
        exact hd0 q' fun h => hq' (Finset.mem_insert_of_mem h)
      · by_cases hq'e : (j', e') = (j, e)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq'e
          rw [Function.update_self]
          rw [zero_add] at hstr₂
          exact hstr₂
        · rw [Function.update_of_ne hq'e]
          exact (hstr₁ j' e').congr (hsame (j', e') hq'e)
      · rcases Finset.mem_insert.1 hq₁ with rfl | hq₁F <;>
          rcases Finset.mem_insert.1 hq₂ with rfl | hq₂F
        · rfl
        · have hne : q₂ ≠ (j, e) := fun h => hq (h ▸ hq₂F)
          rw [Function.update_self, Function.update_of_ne hne] at heq
          exact absurd heq (hnew q₂ hq₂F)
        · have hne : q₁ ≠ (j, e) := fun h => hq (h ▸ hq₁F)
          rw [Function.update_self, Function.update_of_ne hne] at heq
          exact absurd heq.symm (hnew q₁ hq₁F)
        · have hne₁ : q₁ ≠ (j, e) := fun h => hq (h ▸ hq₁F)
          have hne₂ : q₂ ≠ (j, e) := fun h => hq (h ▸ hq₂F)
          rw [Function.update_of_ne hne₁, Function.update_of_ne hne₂] at heq
          exact hinj₁ q₁ hq₁F q₂ hq₂F heq
  obtain ⟨d, a₁, h₁, hd1, -, hiso, hstr₁, hinj⟩ := key Finset.univ
  exact ⟨d, a₁, h₁, hd1, hiso, hstr₁,
    fun q q' => hinj q (Finset.mem_univ _) q' (Finset.mem_univ _)⟩

end Skein.KRel
