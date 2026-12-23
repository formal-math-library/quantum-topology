/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Closure.ExchangeWindow
import Canon.Lemmas.Skein.StateSum
import Canon.Lemmas.Skein.StatedAlgebra
import Canon.Lemmas.Skein.Wall.CapExists
import Canon.Lemmas.Skein.Wall.EndRibbonMove
import Canon.Lemmas.Skein.Wall.HalfPlaneSqueeze
import Canon.Lemmas.Skein.Wall.IsotopicTrans

/-!
# The exchange of the states of two neighbouring ends of a parametrised tangle

Let two ends of a parametrised boundary tangle of a surface lie over the points `ψ (0, -1)` and
`ψ (0, 1)` of a chart `ψ` at the boundary, the first one higher than the second and no end over
the same boundary component at a height between them.  Then the tangle is isotopic to one which
in a smaller chart is the picture of the two standard strands, and the state exchange relation
of the stated skein module applies to it: with the state `-` on the higher and `+` on the lower
end, the class of the tangle is `r⁴` times the class of the tangle with the two states
exchanged plus `r⁻¹` times the class of a tangle with one arc less.

## Main statements

* `Skein.IsTangleParam.exists_isotopicB_endStrands`: the isotopy to the standard picture.
* `Skein.StatedTangle.exists_isStateExchange_ofParam`: a parametrised tangle with the standard
  picture of two strands is the first tangle of an exchange of states.
* `Skein.StatedSkein.exists_mk_ofParam_stateExchange`: the relation between the classes.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

open KRel (fromEnd halfChart curveRibbon halfBox strandRect upperStrandCurve lowerStrandCurve)

/-- A squeeze of the half-plane in coordinates. -/
theorem halfPlaneSqueeze_halfPlanePt (r : ℝ) {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    halfPlaneSqueeze r (halfPlanePt x y) = halfPlanePt (r ^ 2 * x) y := by
  refine PuncturedHalfPlane.ext_val ?_ ?_
  · rw [halfPlaneSqueeze_val_zero, halfPlanePt_val_zero, halfPlanePt_val_zero, max_eq_left hx,
      max_eq_left (by positivity)]
  · rw [halfPlaneSqueeze_val_one, halfPlanePt_val_one, halfPlanePt_val_one]

section Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- The ends `qa` and `qb` of the bands `(c, a)` are *a straight pair* in the chart `ψ` at the
boundary, for the change of heights `f`: up to the distance `w` they are the straight ribbons of
half-height `ρ` at the heights `ha = f 1` and `hb = f 0` over the segments `x₁ = -1` and
`x₁ = 1`; about these heights `f` is affine with the slope `4 ρ`; the other ends over the
boundary component of the chart have no point at a height of `[f (-3), f 3]`; and up to the
distance `w` from the boundary, over the points with `|x₁| ≤ 3` and at these heights, the bands
are the two ribbons. -/
structure IsStraightEndPair (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) (ρ w ha hb : ℝ)
    (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) (qa qb : Fin m × Bool) : Prop where
  ne : qa ≠ qb
  pos : 0 < ρ
  width_pos : 0 < w
  low : ∀ z, z ≤ 1 / 4 → f z = hb + 4 * ρ * z
  high : ∀ z, 3 / 4 ≤ z → f z = ha + 4 * ρ * (z - 1)
  upper : ∀ τ ∈ Icc (0 : ℝ) w, ∀ s ∈ Icc (-1 : ℝ) 1,
    a qa.1 (fromEnd qa.2 τ, s) = (ψ (halfPlanePt τ (-1)), ha + ρ * s)
  lower : ∀ τ ∈ Icc (0 : ℝ) w, ∀ s ∈ Icc (-1 : ℝ) 1,
    a qb.1 (fromEnd qb.2 τ, s) = (ψ (halfPlanePt τ 1), hb + ρ * s)
  others : ∀ q : Fin m × Bool, q ≠ qa → q ≠ qb →
    connectedComponentIn ((𝓡∂ 2).boundary S) (a q.1 (endParam q.2, 0)).1 =
      connectedComponentIn ((𝓡∂ 2).boundary S) (ψ 0) →
    ∀ s ∈ Icc (-1 : ℝ) 1, (a q.1 (endParam q.2, s)).2 ∉ Icc (f (-3)) (f 3)
  window : ∀ x ∈ Icc (0 : ℝ) w, ∀ y ∈ Icc (-3 : ℝ) 3, ∀ z ∈ Icc (f (-3)) (f 3),
    (ψ (halfPlanePt x y), z) ∈ bandSystemSet c a →
      (y = -1 ∧ |z - ha| ≤ ρ) ∨ (y = 1 ∧ |z - hb| ≤ ρ)

variable [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- **Two neighbouring ends are made a straight pair.**  Let the ends `qa` and `qb` of a
boundary tangle lie over the points `ψ (0, -1)` and `ψ (0, 1)` of a chart `ψ` at the boundary,
`qa` higher than `qb`, and let no end over the boundary component of the chart have its height
between theirs.  Then the tangle is isotopic, for every labelling of its ends, to a tangle of
which `qa` and `qb` are a straight pair in the chart `ψ`, for some change of heights. -/
theorem IsTangleParam.exists_isotopicB_isStraightEndPair [T2Space S]
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a) {ψ : EuclideanHalfSpace 2 → S}
    (hψ : IsOrientedHalfDisc o ψ) {qa qb : Fin m × Bool}
    (hqa : (a qa.1 (endParam qa.2, 0)).1 = ψ (halfPlanePt 0 (-1)))
    (hqb : (a qb.1 (endParam qb.2, 0)).1 = ψ (halfPlanePt 0 1))
    (hlt : (a qb.1 (endParam qb.2, 0)).2 < (a qa.1 (endParam qa.2, 0)).2)
    (hcons : ∀ q : Fin m × Bool,
      connectedComponentIn ((𝓡∂ 2).boundary S) (a q.1 (endParam q.2, 0)).1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) (ψ 0) →
      ¬ ((a qb.1 (endParam qb.2, 0)).2 < (a q.1 (endParam q.2, 0)).2 ∧
        (a q.1 (endParam q.2, 0)).2 < (a qa.1 (endParam qa.2, 0)).2)) :
    ∃ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ)
      (h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c' a') (f : ℝ → ℝ) (ρ w ha hb : ℝ),
      IsHeightChange f ∧
      (∀ {L : Type} (σ : Fin m → Bool → L),
        (StatedTangle.ofParam hp σ).IsotopicB (StatedTangle.ofParam h' σ)) ∧
      IsStraightEndPair ψ f ρ w ha hb c' a' qa qb := by
  classical
  set hA : ℝ := (a qa.1 (endParam qa.2, 0)).2 with hAdef
  set hB : ℝ := (a qb.1 (endParam qb.2, 0)).2 with hBdef
  have hne : qa ≠ qb := by
    rintro rfl
    exact lt_irrefl _ hlt
  have hcompa : connectedComponentIn ((𝓡∂ 2).boundary S) (a qa.1 (endParam qa.2, 0)).1 =
      connectedComponentIn ((𝓡∂ 2).boundary S) (ψ 0) := by
    rw [hqa]
    exact IsOrientedHalfDisc.connectedComponentIn_eq hψ (-1)
  have hcompb : connectedComponentIn ((𝓡∂ 2).boundary S) (a qb.1 (endParam qb.2, 0)).1 =
      connectedComponentIn ((𝓡∂ 2).boundary S) (ψ 0) := by
    rw [hqb]
    exact IsOrientedHalfDisc.connectedComponentIn_eq hψ 1
  -- two ends over the component of the chart have different heights
  have hdist : ∀ q q' : Fin m × Bool, q ≠ q' →
      connectedComponentIn ((𝓡∂ 2).boundary S) (a q.1 (endParam q.2, 0)).1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) (ψ 0) →
      connectedComponentIn ((𝓡∂ 2).boundary S) (a q'.1 (endParam q'.2, 0)).1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) (ψ 0) →
      (a q.1 (endParam q.2, 0)).2 ≠ (a q'.1 (endParam q'.2, 0)).2 := by
    intro q q' hqq' hcomp hcomp' heq
    have h1 := hp.endSegment_subset q (endMid_mem a q)
    have h2 := hp.endSegment_subset q' (endMid_mem a q')
    have h3 := hp.2.2.2 _ h1.1 _ h2.1 h1.2 h2.2 (hcomp.trans hcomp'.symm) heq
    exact hqq' (hp.eq_of_mem_endSegment (endMid_mem a q) (h3 ▸ endMid_mem a q'))
  -- the other ends over the component keep a distance from the heights between the two ends
  have hγ : ∃ γ : ℝ, 0 < γ ∧ ∀ q : Fin m × Bool, q ≠ qa → q ≠ qb →
      connectedComponentIn ((𝓡∂ 2).boundary S) (a q.1 (endParam q.2, 0)).1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) (ψ 0) →
      (a q.1 (endParam q.2, 0)).2 + γ ≤ hB ∨ hA + γ ≤ (a q.1 (endParam q.2, 0)).2 := by
    set g : Fin m × Bool → ℝ := fun q =>
      if q ≠ qa ∧ q ≠ qb ∧ connectedComponentIn ((𝓡∂ 2).boundary S) (a q.1 (endParam q.2, 0)).1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) (ψ 0)
      then max (hB - (a q.1 (endParam q.2, 0)).2) ((a q.1 (endParam q.2, 0)).2 - hA) else 1
      with hg
    have hgpos : ∀ q, 0 < g q := by
      intro q
      simp only [hg]
      split_ifs with hq
      · obtain ⟨h1, h2, h3⟩ := hq
        have hne1 := hdist q qa h1 h3 hcompa
        have hne2 := hdist q qb h2 h3 hcompb
        have hnot := hcons q h3
        rw [lt_max_iff]
        by_contra hcon
        rw [not_or] at hcon
        have hle1 : hB ≤ (a q.1 (endParam q.2, 0)).2 := by linarith [hcon.1]
        have hle2 : (a q.1 (endParam q.2, 0)).2 ≤ hA := by linarith [hcon.2]
        exact hnot ⟨lt_of_le_of_ne hle1 (Ne.symm hne2), lt_of_le_of_ne hle2 hne1⟩
      · exact one_pos
    have : Nonempty (Fin m × Bool) := ⟨qa⟩
    obtain ⟨q₀, hq₀⟩ := Finite.exists_min g
    refine ⟨g q₀, hgpos q₀, fun q h1 h2 h3 => ?_⟩
    have hgq : g q = max (hB - (a q.1 (endParam q.2, 0)).2)
        ((a q.1 (endParam q.2, 0)).2 - hA) := if_pos ⟨h1, h2, h3⟩
    have hle := hq₀ q
    rw [hgq, le_max_iff] at hle
    rcases hle with hle | hle
    · left
      linarith
    · right
      linarith
  obtain ⟨γ, hγpos, hγ⟩ := hγ
  -- the two ends are made straight in the chart, all ends thin
  obtain ⟨ρ₁, hρ₁, H⟩ := hp.exists_isotopicB_linearEnds_endSegment_of_mem (o := o) {qa, qb}
    (ψ := fun _ _ => ψ) (fun _ _ => hψ) (y₀ := fun j e => if (j, e) = qa then -1 else 1)
    (fun q _ => by split_ifs <;> norm_num)
    (by
      rintro q (rfl | rfl)
      · rw [KRel.fromEnd_zero, if_pos rfl]
        exact hqa
      · rw [KRel.fromEnd_zero, if_neg (fun h : (q.1, q.2) = qa => hne h.symm)]
        exact hqb)
  set ρ : ℝ := min ρ₁ (min (γ / 14) ((hA - hB) / 4)) with hρdef
  have hρ : 0 < ρ := lt_min hρ₁ (lt_min (by positivity) (by linarith))
  have hρρ₁ : ρ ≤ ρ₁ := min_le_left _ _
  have hργ : 14 * ρ ≤ γ := by
    have := (min_le_right ρ₁ _).trans (min_le_left (γ / 14) ((hA - hB) / 4))
    linarith
  have hρ4 : 4 * ρ ≤ hA - hB := by
    have := (min_le_right ρ₁ _).trans (min_le_right (γ / 14) ((hA - hB) / 4))
    linarith
  obtain ⟨c', a', h', δ, hδ, hiso, hseg, hlin⟩ := H ρ hρ hρρ₁ 1 one_pos
  have hwa : ∀ τ ∈ Icc (0 : ℝ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
      a' qa.1 (fromEnd qa.2 τ, s) = (ψ (halfPlanePt τ (-1)), hA + ρ * s) := by
    intro τ hτ s hs
    have h1 := hlin qa (mem_insert _ _) τ hτ s hs
    rw [one_mul, if_pos rfl, KRel.fromEnd_zero] at h1
    exact h1
  have hwb : ∀ τ ∈ Icc (0 : ℝ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
      a' qb.1 (fromEnd qb.2 τ, s) = (ψ (halfPlanePt τ 1), hB + ρ * s) := by
    intro τ hτ s hs
    have h1 := hlin qb (mem_insert_of_mem _ rfl) τ hτ s hs
    rw [one_mul, if_neg (fun h : (qb.1, qb.2) = qa => hne h.symm), KRel.fromEnd_zero] at h1
    exact h1
  have hseg' : ∀ q : Fin m × Bool, ∀ s ∈ Icc (-1 : ℝ) 1, a' q.1 (endParam q.2, s) =
      ((a q.1 (endParam q.2, 0)).1, (a q.1 (endParam q.2, 0)).2 + ρ * s) := by
    intro q s hs
    have h1 := hseg q.1 q.2 s hs
    rwa [KRel.fromEnd_zero] at h1
  -- the change of heights
  obtain ⟨f, hf, hfl, hfr⟩ := exists_isHeightChange_affine_affine (ha := hA) (hb := hB) hρ hρ4
  have h0I : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hout : ∀ q : Fin m × Bool, q ≠ qa → q ≠ qb →
      connectedComponentIn ((𝓡∂ 2).boundary S) (a' q.1 (endParam q.2, 0)).1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) (ψ 0) →
      ∀ s ∈ Icc (-1 : ℝ) 1, (a' q.1 (endParam q.2, s)).2 ∉ Icc (f (-3)) (f 3) := by
    intro q h1 h2 hcomp s hs
    rw [hseg' q 0 h0I] at hcomp
    rw [hseg' q s hs, hfl (-3) (by norm_num), hfr 3 (by norm_num)]
    rintro ⟨hlo, hhi⟩
    have hs1 : ρ * s ≤ ρ := by nlinarith [hs.2]
    have hs2 : -ρ ≤ ρ * s := by nlinarith [hs.1]
    change hB + 4 * ρ * (-3) ≤ (a q.1 (endParam q.2, 0)).2 + ρ * s at hlo
    change (a q.1 (endParam q.2, 0)).2 + ρ * s ≤ hA + 4 * ρ * (3 - 1) at hhi
    rcases hγ q h1 h2 hcomp with h | h
    · linarith
    · linarith
  obtain ⟨x₁, hx₁, hwindow⟩ := h'.exists_pos_forall_mem_window hψ hδ hρ hwa hwb hout
  refine ⟨c', a', h', f, ρ, min δ x₁, hA, hB, hf, hiso, hne, hρ, lt_min hδ hx₁, hfl, hfr,
    fun τ hτ => hwa τ ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩,
    fun τ hτ => hwb τ ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩, hout,
    fun x hx => hwindow x ⟨hx.1, hx.2.trans (min_le_right _ _)⟩⟩

/-- **The upper end of a straight pair goes down by one level.**  Let `qa` and `qb` be a
straight pair of ends of a boundary tangle in the chart `ψ`, and `ψe` the chart `ψ` with the
distance from the boundary read in the unit `ε`, `3 ε ≤ w`.  Then the tangle is isotopic, for
every labelling of its ends, to the tangle whose rectangle at the end `qa` is, up to the
distance `3 ε`, the ribbon over the segment `x₁ = -1` at the heights of the profile
`Skein.dipProfile`, the parametrisation being the old one off the distances up to `5 ε / 2`
from the end `qa`. -/
theorem IsStraightEndPair.exists_isotopicB_dip [T2Space S] {ψ ψe : EuclideanHalfSpace 2 → S}
    {f : ℝ → ℝ} {ρ w ha hb ε : ℝ} {qa qb : Fin m × Bool}
    (hs : IsStraightEndPair ψ f ρ w ha hb c a qa qb)
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a) (hψe : IsOrientedHalfDisc o ψe)
    (hf : IsHeightChange f) (hε : 0 < ε) (hε3 : 3 * ε < 1) (hεw : 3 * ε ≤ w)
    (hψe_eq : ∀ τ y : ℝ, 0 ≤ τ → ψe (halfPlanePt (τ / ε) y) = ψ (halfPlanePt τ y)) :
    ∃ (a₁ : Fin m → ℝ × ℝ → S × ℝ) (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a₁),
      (∀ {L : Type} (σ : Fin m → Bool → L),
        (StatedTangle.ofParam hp σ).IsotopicB (StatedTangle.ofParam h₁ σ)) ∧
      (∀ τ ∈ Icc (0 : ℝ) (3 * ε), ∀ s ∈ Icc (-1 : ℝ) 1, a₁ qa.1 (fromEnd qa.2 τ, s) =
        (ψ (halfPlanePt τ (-1)), f (dipProfile (τ / ε) + s / 4))) ∧
      ∀ j' p, (qa.1 = j' → fromEnd qa.2 p.1 ∉ Icc (0 : ℝ) (5 / 2 * ε)) → a₁ j' p = a j' p := by
  have hfmono : StrictMono f := strictMono_of_deriv_pos hf.2
  have hρ := hs.pos
  have hdip01 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x : ℝ,
      1 - u * (1 - dipProfile x) ∈ Icc (0 : ℝ) 1 := by
    intro u hu x
    have hd := dipProfile_mem_Icc x
    constructor
    · nlinarith [hu.1, hu.2, hd.1, hd.2]
    · nlinarith [hu.1, hu.2, hd.1, hd.2]
  have hwin₀ : ∀ _ : Unit, ∀ τ ∈ Icc (0 : ℝ) (3 * ε), ∀ s ∈ Icc (-1 : ℝ) 1,
      a qa.1 (fromEnd qa.2 τ, s) = halfChart ψe f (curveRibbon (fun τ => τ / ε) (fun _ => -1)
        (fun τ => 1 - 0 * (1 - dipProfile (τ / ε))) (τ, s)) := by
    intro _ τ hτ s hs'
    rw [hs.upper τ ⟨hτ.1, hτ.2.trans hεw⟩ s hs']
    change _ = (ψe (halfPlanePt (τ / ε) (-1)), f (1 - 0 * (1 - dipProfile (τ / ε)) + s / 4))
    rw [hψe_eq τ (-1) hτ.1, hs.high _ (by linarith [hs'.1])]
    congr 1
    ring
  have hfree : ∀ u ∈ Icc (0 : ℝ) 1, ∀ _ : Unit, ∀ τ ∈ Icc (0 : ℝ) (3 * ε),
      ∀ s ∈ Icc (-1 : ℝ) 1,
      halfChart ψe f (curveRibbon (fun τ => τ / ε) (fun _ => -1)
        (fun τ => 1 - u * (1 - dipProfile (τ / ε))) (τ, s)) ∈ bandSystemSet c a →
      ∃ (_ : Unit) (τ' s' : ℝ), τ' ∈ Icc (0 : ℝ) (3 * ε) ∧ s' ∈ Icc (-1 : ℝ) 1 ∧
        halfChart ψe f (curveRibbon (fun τ => τ / ε) (fun _ => -1)
          (fun τ => 1 - u * (1 - dipProfile (τ / ε))) (τ, s)) =
            a qa.1 (fromEnd qa.2 τ', s') := by
    intro u hu _ τ hτ s hs' hmem
    have hpt : halfChart ψe f (curveRibbon (fun τ => τ / ε) (fun _ => -1)
        (fun τ => 1 - u * (1 - dipProfile (τ / ε))) (τ, s)) =
        (ψ (halfPlanePt τ (-1)), f (1 - u * (1 - dipProfile (τ / ε)) + s / 4)) := by
      change (ψe (halfPlanePt (τ / ε) (-1)),
        f (1 - u * (1 - dipProfile (τ / ε)) + s / 4)) = _
      rw [hψe_eq τ (-1) hτ.1]
    rw [hpt] at hmem ⊢
    have hz := hdip01 u hu (τ / ε)
    set z : ℝ := 1 - u * (1 - dipProfile (τ / ε)) + s / 4 with hzdef
    have hfz : f z ∈ Icc (f (-3)) (f 3) :=
      ⟨hfmono.monotone (by linarith [hz.1, hs'.1]), hfmono.monotone (by linarith [hz.2, hs'.2])⟩
    rcases hs.window τ ⟨hτ.1, hτ.2.trans hεw⟩ (-1) ⟨by norm_num, by norm_num⟩ (f z) hfz hmem
      with ⟨-, habs⟩ | ⟨h1, -⟩
    · have habs' := abs_le.1 habs
      have hs'' : (f z - ha) / ρ ∈ Icc (-1 : ℝ) 1 := by
        constructor
        · rw [le_div_iff₀ hρ]
          linarith [habs'.1]
        · rw [div_le_iff₀ hρ]
          linarith [habs'.2]
      refine ⟨(), τ, (f z - ha) / ρ, hτ, hs'', ?_⟩
      rw [hs.upper τ ⟨hτ.1, hτ.2.trans hεw⟩ _ hs'']
      congr 1
      field_simp
      ring
    · norm_num at h1
  obtain ⟨a₁, h₁, hiso₁, hwin₁, hoff⟩ := KRel.IsTangleParam.exists_isotopicB_endWindows hψe hf hp
    (ι := Unit) (j := fun _ => qa.1) (e := fun _ => qa.2) (w := fun _ => 3 * ε)
    (v := fun _ => 5 / 2 * ε) (X := fun _ _ τ => τ / ε) (Y := fun _ _ _ => -1)
    (Z := fun _ u τ => 1 - u * (1 - dipProfile (τ / ε)))
    (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ => ⟨by positivity, by linarith, hε3⟩)
    (fun k k' hkk' => absurd (Subsingleton.elim k k') hkk') hwin₀
    (fun _ => contDiff_snd.div_const ε) (fun _ => contDiff_const)
    (fun _ => contDiff_const.sub (contDiff_fst.mul
      (contDiff_const.sub (contDiff_dipProfile.comp (contDiff_snd.div_const ε)))))
    (fun _ u _ τ hτ => by
      have hd : dipProfile (τ / ε) = 1 :=
        dipProfile_of_ge (by rw [le_div_iff₀ hε]; linarith [hτ.1])
      refine ⟨rfl, rfl, ?_⟩
      rw [hd]
      ring)
    (fun _ _ _ => zero_div ε) (fun _ _ _ τ hτ => div_pos hτ.1 hε)
    (fun _ u _ => by
      rw [zero_div, dipProfile_zero]
      ring)
    (fun _ _ _ τ _ => Or.inl (by
      simp [hε.ne']))
    (fun _ u hu τ hτ s hs' => by
      have hz := hdip01 u hu (τ / ε)
      refine ⟨div_nonneg hτ.1 hε.le, (div_le_iff₀ hε).2 hτ.2, ?_, ?_, ?_⟩
      · change |(-1 : ℝ)| ≤ 3
        norm_num
      · change (-3 : ℝ) ≤ 1 - u * (1 - dipProfile (τ / ε)) + s / 4
        linarith [hz.1, hs'.1]
      · change 1 - u * (1 - dipProfile (τ / ε)) + s / 4 ≤ 3
        linarith [hz.2, hs'.2])
    (fun _ _ _ _ τ _ τ' _ hX _ _ => ⟨Subsingleton.elim _ _, by
      have hX' : τ / ε = τ' / ε := hX
      exact (div_left_inj' hε.ne').1 hX'⟩)
    hfree
  refine ⟨a₁, h₁, hiso₁, fun τ hτ s hs' => ?_, fun j' p hjp => hoff j' p fun _ => hjp⟩
  rw [hwin₁ () τ hτ s hs']
  change (ψe (halfPlanePt (τ / ε) (-1)), f (1 - 1 * (1 - dipProfile (τ / ε)) + s / 4)) = _
  rw [hψe_eq τ (-1) hτ.1]
  congr 2
  ring

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- **The picture of the two standard strands.**  Let `qa` and `qb` be a straight pair of ends
of the boundary tangle `(c, a)` in the chart `ψ`, and `(c, a₁)` the tangle whose end `qa` goes
down by one level as in `Skein.IsStraightEndPair.exists_isotopicB_dip`.  In the chart `ψ₁` which
is `ψ` with the distance from the boundary read in the unit `ε / 4`, the tangle `(c, a₁)` is,
inside the standard half-ball, the picture of the two standard strands, and `qa` and `qb` are
the upper and the lower standard end. -/
theorem IsStraightEndPair.inter_image_standardHalfBall
    {ψ ψ₁ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ} {ρ w ha hb ε : ℝ} {qa qb : Fin m × Bool}
    {a₁ : Fin m → ℝ × ℝ → S × ℝ} (hs : IsStraightEndPair ψ f ρ w ha hb c a qa qb)
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a) (hψ : InjOn ψ standardHalfDisc)
    (hf : StrictMono f) (hε : 0 < ε) (hε49 : ε ≤ 1 / 49) (hεw : 3 * ε ≤ w)
    (hψ₁_eq : ∀ x y : ℝ, 0 ≤ x → ψ₁ (halfPlanePt x y) = ψ (halfPlanePt (ε * x / 4) y))
    (hup : ∀ τ ∈ Icc (0 : ℝ) (3 * ε), ∀ s ∈ Icc (-1 : ℝ) 1, a₁ qa.1 (fromEnd qa.2 τ, s) =
      (ψ (halfPlanePt τ (-1)), f (dipProfile (τ / ε) + s / 4)))
    (hoff : ∀ j' p, (qa.1 = j' → fromEnd qa.2 p.1 ∉ Icc (0 : ℝ) (5 / 2 * ε)) →
      a₁ j' p = a j' p) :
    bandSystemSet c a₁ ∩ Prod.map ψ₁ f '' standardHalfBall =
        Prod.map ψ₁ f '' (endStrands ∩ standardHalfBall) ∧
      endSegment a₁ qa = Prod.map ψ₁ f '' upperEnd ∧
      endSegment a₁ qb = Prod.map ψ₁ f '' lowerEnd := by
  have hρ := hs.pos
  -- the distances from the boundary of the points of the half-ball
  have hτ : ∀ x₀ : ℝ, 0 ≤ x₀ → x₀ ≤ 3 → 0 ≤ ε * x₀ / 4 ∧ ε * x₀ / 4 ≤ 3 / 4 * ε := by
    intro x₀ h0 h3
    have h1 : ε * x₀ ≤ ε * 3 := mul_le_mul_of_nonneg_left h3 hε.le
    exact ⟨by positivity, by linarith⟩
  have hdiv : ∀ x₀ : ℝ, ε * x₀ / 4 / ε = x₀ / 4 := fun x₀ => by
    field_simp
  have hoffb : ∀ τ ∈ Icc (0 : ℝ) (1 / 4), ∀ s : ℝ,
      a₁ qb.1 (fromEnd qb.2 τ, s) = a qb.1 (fromEnd qb.2 τ, s) := by
    intro τ hτ' s
    refine hoff qb.1 _ fun hj hmem => ?_
    have hne2 : qb.2 ≠ qa.2 := fun h2 => hs.ne (Prod.ext hj h2.symm)
    have h1 := KRel.half_lt_fromEnd_fromEnd (e := qa.2) (e' := qb.2) hne2 hτ'.2
    have h2 : fromEnd qa.2 (fromEnd qb.2 τ) ≤ 5 / 2 * ε := hmem.2
    linarith
  have hU : ∀ p ∈ strandRect, halfChart ψ₁ f (upperStrandCurve p) =
      a₁ qa.1 (fromEnd qa.2 (ε * p.1 / 4), p.2) := by
    rintro ⟨x₀, s⟩ ⟨⟨h0, h3⟩, hs'⟩
    have hx := hτ x₀ h0 h3
    rw [hup _ ⟨hx.1, by linarith [hx.2]⟩ s hs']
    change (ψ₁ (halfPlanePt x₀ (-1)), f (Real.smoothTransition (1 - x₀) + s / 4)) = _
    have h3' : x₀ ≤ 3 := h3
    rw [hψ₁_eq x₀ (-1) h0, hdiv, dipProfile_of_le (by linarith)]
    congr 4
    ring
  have hL : ∀ p ∈ strandRect, halfChart ψ₁ f (lowerStrandCurve p) =
      a₁ qb.1 (fromEnd qb.2 (ε * p.1 / 4), p.2) := by
    rintro ⟨x₀, s⟩ ⟨⟨h0, h3⟩, hs'⟩
    have hx := hτ x₀ h0 h3
    have hs'' : s ∈ Icc (-1 : ℝ) 1 := hs'
    rw [hoffb _ ⟨hx.1, by linarith [hx.2]⟩, hs.lower _ ⟨hx.1, by linarith [hx.2]⟩ s hs']
    change (ψ₁ (halfPlanePt x₀ 1), f (s / 4)) = _
    rw [hψ₁_eq x₀ 1 h0, hs.low (s / 4) (by linarith [hs''.2])]
    congr 1
    ring
  have hmemI : ∀ (e : Bool) (x₀ : ℝ), 0 ≤ x₀ → x₀ ≤ 3 →
      fromEnd e (ε * x₀ / 4) ∈ Icc (0 : ℝ) 1 := fun e x₀ h0 h3 =>
    KRel.fromEnd_mem_Icc e ⟨(hτ x₀ h0 h3).1, by linarith [(hτ x₀ h0 h3).2]⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [KRel.image_standardHalfBall_eq, KRel.image_prodMap_eq_image_halfChart,
      KRel.halfZoneCoord_image_endStrands, image_union, image_image, image_image]
    apply Subset.antisymm
    · rintro p ⟨hpB, ⟨⟨x₀, y⟩, h⟩, ⟨hx0, hx3, hy3, hh⟩, rfl⟩
      have hx0' : (0 : ℝ) ≤ x₀ := hx0
      have hx3' : x₀ ≤ 3 := hx3
      have hy3' : |y| ≤ 3 := hy3
      have hh' : h ∈ Icc (-3 : ℝ) 3 := hh
      have hx := hτ x₀ hx0' hx3'
      have hpt : halfChart ψ₁ f ((x₀, y), h) = (ψ (halfPlanePt (ε * x₀ / 4) y), f h) := by
        change (ψ₁ (halfPlanePt x₀ y), f h) = _
        rw [hψ₁_eq x₀ y hx0']
      have hxw : ε * x₀ / 4 ∈ Icc (0 : ℝ) w := ⟨hx.1, by linarith [hx.2]⟩
      have hfh : f h ∈ Icc (f (-3)) (f 3) := ⟨hf.monotone hh'.1, hf.monotone hh'.2⟩
      -- a point of the old tangle in the half-ball lies on one of the two old ribbons
      have hold : halfChart ψ₁ f ((x₀, y), h) ∈ bandSystemSet c a →
          (y = -1 ∧ ∃ s ∈ Icc (-1 : ℝ) 1, halfChart ψ₁ f ((x₀, y), h) =
            a qa.1 (fromEnd qa.2 (ε * x₀ / 4), s)) ∨
          (y = 1 ∧ |h| ≤ 1 / 4 ∧ ∃ s ∈ Icc (-1 : ℝ) 1, halfChart ψ₁ f ((x₀, y), h) =
            a qb.1 (fromEnd qb.2 (ε * x₀ / 4), s)) := by
        intro hmem
        rw [hpt] at hmem ⊢
        rcases hs.window _ hxw y (abs_le.1 hy3') (f h) hfh hmem with ⟨hy, habs⟩ | ⟨hy, habs⟩
        · left
          have habs' := abs_le.1 habs
          have hs' : (f h - ha) / ρ ∈ Icc (-1 : ℝ) 1 := by
            constructor
            · rw [le_div_iff₀ hρ]
              linarith [habs'.1]
            · rw [div_le_iff₀ hρ]
              linarith [habs'.2]
          refine ⟨hy, _, hs', ?_⟩
          rw [hs.upper _ hxw _ hs', hy]
          congr 1
          field_simp
          ring
        · right
          have habs' := abs_le.1 habs
          have hs' : (f h - hb) / ρ ∈ Icc (-1 : ℝ) 1 := by
            constructor
            · rw [le_div_iff₀ hρ]
              linarith [habs'.1]
            · rw [div_le_iff₀ hρ]
              linarith [habs'.2]
          refine ⟨hy, ?_, _, hs', ?_⟩
          · have h1 : f (-(1 / 4)) ≤ f h := by
              rw [hs.low _ (by norm_num)]
              linarith [habs'.1]
            have h2 : f h ≤ f (1 / 4) := by
              rw [hs.low (1 / 4) le_rfl]
              linarith [habs'.2]
            exact abs_le.2 ⟨hf.le_iff_le.1 h1, hf.le_iff_le.1 h2⟩
          · rw [hs.lower _ hxw _ hs', hy]
            congr 1
            field_simp
            ring
      -- the two old ribbons are parts of the arcs of the old tangle
      have hrect : ∀ (e : Bool) (s : ℝ), s ∈ Icc (-1 : ℝ) 1 →
          ((fromEnd e (ε * x₀ / 4), s) : ℝ × ℝ) ∈ bandRect := fun e s hs' =>
        ⟨hmemI e x₀ hx0' hx3', hs'⟩
      rcases hpB with hpB | hpB
      · -- a closed component does not meet the half-ball
        exfalso
        rcases hold (Or.inl hpB) with ⟨-, s, hs', he⟩ | ⟨-, -, s, hs', he⟩
        · exact Set.disjoint_left.1 hp.1.2.2.2.2.2 hpB
            (mem_iUnion.2 ⟨qa.1, _, hrect qa.2 s hs', he.symm⟩)
        · exact Set.disjoint_left.1 hp.1.2.2.2.2.2 hpB
            (mem_iUnion.2 ⟨qb.1, _, hrect qb.2 s hs', he.symm⟩)
      · obtain ⟨j', q, hq, he⟩ := mem_iUnion.1 hpB
        by_cases hmov : j' = qa.1 ∧ fromEnd qa.2 q.1 ∈ Icc (0 : ℝ) (5 / 2 * ε)
        · -- a point of the moved window
          obtain ⟨rfl, hτ'⟩ := hmov
          left
          have hq' : q = (fromEnd qa.2 (fromEnd qa.2 q.1), q.2) := by
            rw [KRel.fromEnd_fromEnd]
          rw [hq', hup _ ⟨hτ'.1, by linarith [hτ'.2]⟩ q.2 hq.2, hpt] at he
          have h1 := hψ (halfPlanePt_mem_standardHalfDisc (by linarith [hτ'.2]) (by norm_num))
            (halfPlanePt_mem_standardHalfDisc (by linarith [hx.2]) hy3')
            (congrArg Prod.fst he)
          have h10 := congrArg (fun v : EuclideanHalfSpace 2 => v.val 0) h1
          have h11 := congrArg (fun v : EuclideanHalfSpace 2 => v.val 1) h1
          simp only [halfPlanePt_val_zero, halfPlanePt_val_one, max_eq_left hτ'.1,
            max_eq_left hx.1] at h10 h11
          have h2 := hf.injective (congrArg Prod.snd he)
          rw [h10, hdiv, dipProfile_of_le (by linarith)] at h2
          refine ⟨(x₀, q.2), ⟨⟨hx0, hx3⟩, hq.2⟩, ?_⟩
          change halfChart ψ₁ f ((x₀, -1), Real.smoothTransition (1 - x₀) + q.2 / 4) = _
          rw [h11, ← h2]
          congr 4
          ring
        · -- a point of the old tangle
          have hoff' : a₁ j' q = a j' q :=
            hoff j' q fun hj hmem => hmov ⟨hj.symm, hmem⟩
          rw [hoff'] at he
          rcases hold (he ▸ Or.inr (mem_iUnion.2 ⟨j', q, hq, rfl⟩))
            with ⟨-, s, hs', he'⟩ | ⟨hy, hh4, -⟩
          · exfalso
            obtain ⟨hj, hqq⟩ := hp.1.2.2.2.1 j' qa.1 q hq _ (hrect qa.2 s hs') (he.trans he')
            refine hmov ⟨hj, ?_⟩
            rw [hqq, KRel.fromEnd_fromEnd]
            exact ⟨hx.1, by linarith [hx.2]⟩
          · right
            have hh4' := abs_le.1 hh4
            refine ⟨(x₀, 4 * h), ⟨⟨hx0, hx3⟩, by linarith [hh4'.1], by linarith [hh4'.2]⟩, ?_⟩
            change halfChart ψ₁ f ((x₀, 1), 4 * h / 4) = _
            rw [hy]
            congr 2
            ring
    · rintro p (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      · refine ⟨?_, upperStrandCurve q, KRel.upperStrandCurve_mem_halfBox hq, rfl⟩
        change halfChart ψ₁ f (upperStrandCurve q) ∈ _
        rw [hU q hq]
        exact Or.inr (mem_iUnion.2 ⟨qa.1, (fromEnd qa.2 (ε * q.1 / 4), q.2),
          ⟨hmemI qa.2 q.1 hq.1.1 hq.1.2, hq.2⟩, rfl⟩)
      · refine ⟨?_, lowerStrandCurve q, KRel.lowerStrandCurve_mem_halfBox hq, rfl⟩
        change halfChart ψ₁ f (lowerStrandCurve q) ∈ _
        rw [hL q hq]
        exact Or.inr (mem_iUnion.2 ⟨qb.1, (fromEnd qb.2 (ε * q.1 / 4), q.2),
          ⟨hmemI qb.2 q.1 hq.1.1 hq.1.2, hq.2⟩, rfl⟩)
  · rw [KRel.image_upperEnd_eq_upperStrand]
    refine image_congr fun s hs' => ?_
    have h1 := hU (0, s) ⟨⟨le_rfl, by norm_num⟩, hs'⟩
    rw [mul_zero, zero_div, KRel.fromEnd_zero] at h1
    exact h1.symm
  · rw [KRel.image_lowerEnd_eq_lowerStrand]
    refine image_congr fun s hs' => ?_
    have h1 := hL (0, s) ⟨⟨le_rfl, by norm_num⟩, hs'⟩
    rw [mul_zero, zero_div, KRel.fromEnd_zero] at h1
    exact h1.symm

/-- **Two neighbouring ends in the standard picture of two strands.**  Let the ends `qa` and
`qb` of a boundary tangle lie over the points `ψ (0, -1)` and `ψ (0, 1)` of a chart `ψ` at the
boundary, `qa` higher than `qb`, and let no end over the boundary component of the chart have
its height between theirs.  Then the tangle is isotopic, for every labelling of its ends, to a
tangle which inside the half-ball of a chart `ψ₁ × f` at the same boundary component is the
picture of the two standard strands, with the end `qa` the upper and the end `qb` the lower
standard end; the other ends over this boundary component have no point at a height of the
half-ball. -/
theorem IsTangleParam.exists_isotopicB_endStrands [T2Space S]
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a) {ψ : EuclideanHalfSpace 2 → S}
    (hψ : IsOrientedHalfDisc o ψ) {qa qb : Fin m × Bool}
    (hqa : (a qa.1 (endParam qa.2, 0)).1 = ψ (halfPlanePt 0 (-1)))
    (hqb : (a qb.1 (endParam qb.2, 0)).1 = ψ (halfPlanePt 0 1))
    (hlt : (a qb.1 (endParam qb.2, 0)).2 < (a qa.1 (endParam qa.2, 0)).2)
    (hcons : ∀ q : Fin m × Bool,
      connectedComponentIn ((𝓡∂ 2).boundary S) (a q.1 (endParam q.2, 0)).1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) (ψ 0) →
      ¬ ((a qb.1 (endParam qb.2, 0)).2 < (a q.1 (endParam q.2, 0)).2 ∧
        (a q.1 (endParam q.2, 0)).2 < (a qa.1 (endParam qa.2, 0)).2)) :
    ∃ (c₁ : Fin n → ℝ × ℝ → S × ℝ) (a₁ : Fin m → ℝ × ℝ → S × ℝ)
      (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c₁ a₁) (ψ₁ : EuclideanHalfSpace 2 → S)
      (f : ℝ → ℝ), IsOrientedHalfDisc o ψ₁ ∧ IsHeightChange f ∧ ψ₁ 0 = ψ 0 ∧
      (∀ {L : Type} (σ : Fin m → Bool → L),
        (StatedTangle.ofParam hp σ).IsotopicB (StatedTangle.ofParam h₁ σ)) ∧
      bandSystemSet c₁ a₁ ∩ Prod.map ψ₁ f '' standardHalfBall =
        Prod.map ψ₁ f '' (endStrands ∩ standardHalfBall) ∧
      endSegment a₁ qa = Prod.map ψ₁ f '' upperEnd ∧
      endSegment a₁ qb = Prod.map ψ₁ f '' lowerEnd ∧
      ∀ q : Fin m × Bool, q ≠ qa → q ≠ qb →
        connectedComponentIn ((𝓡∂ 2).boundary S) (a₁ q.1 (endParam q.2, 0)).1 =
          connectedComponentIn ((𝓡∂ 2).boundary S) (ψ₁ 0) →
        ∀ p ∈ endSegment a₁ q, p.2 ∉ Icc (f (-3)) (f 3) := by
  obtain ⟨c', a', h', f, ρ, w, ha, hb, hf, hiso, hs⟩ :=
    hp.exists_isotopicB_isStraightEndPair hψ hqa hqb hlt hcons
  -- the chart is squeezed towards the boundary
  set re : ℝ := min (1 / 7) (w / 6) with hredef
  have hre : 0 < re := lt_min (by norm_num) (div_pos hs.width_pos (by norm_num))
  have hre7 : re ≤ 1 / 7 := min_le_left _ _
  set ε : ℝ := re ^ 2 with hεdef
  have hε : 0 < ε := pow_pos hre 2
  have hε49 : ε ≤ 1 / 49 := by
    rw [hεdef]
    nlinarith
  have hεw : 3 * ε ≤ w := by
    have h1 : re ≤ w / 6 := min_le_right _ _
    have h2 : ε ≤ re := by
      rw [hεdef]
      nlinarith
    linarith
  set ψe : EuclideanHalfSpace 2 → S := ψ ∘ halfPlaneSqueeze re with hψedef
  have hψe : IsOrientedHalfDisc o ψe :=
    IsOrientedHalfDisc.comp_halfPlaneSqueeze hψ hre.ne' (by nlinarith)
  set ψ₁ : EuclideanHalfSpace 2 → S := ψe ∘ halfPlaneSqueeze (1 / 2) with hψ₁def
  have hψ₁ : IsOrientedHalfDisc o ψ₁ :=
    IsOrientedHalfDisc.comp_halfPlaneSqueeze hψe (by norm_num) (by norm_num)
  have hψe_eq : ∀ τ y : ℝ, 0 ≤ τ → ψe (halfPlanePt (τ / ε) y) = ψ (halfPlanePt τ y) := by
    intro τ y hτ
    rw [hψedef, Function.comp_apply, halfPlaneSqueeze_halfPlanePt re (div_nonneg hτ hε.le) y,
      ← hεdef, mul_div_cancel₀ τ hε.ne']
  have hψ₁_eq : ∀ x y : ℝ, 0 ≤ x → ψ₁ (halfPlanePt x y) = ψ (halfPlanePt (ε * x / 4) y) := by
    intro x y hx
    rw [hψ₁def, Function.comp_apply, halfPlaneSqueeze_halfPlanePt (1 / 2) hx y,
      ← hψe_eq (ε * x / 4) y (by positivity)]
    congr 2
    field_simp
    ring
  have hψ₁0 : ψ₁ 0 = ψ 0 := by
    rw [hψ₁def, hψedef, Function.comp_apply, Function.comp_apply,
      halfPlaneSqueeze_of_val_zero (1 / 2) rfl, halfPlaneSqueeze_of_val_zero re rfl]
  -- the end `qa` goes down by one level near the boundary
  obtain ⟨a₁, h₁, hiso₁, hup, hoff⟩ :=
    hs.exists_isotopicB_dip h' hψe hf hε (by linarith) hεw hψe_eq
  obtain ⟨hpic, hendU, hendL⟩ := hs.inter_image_standardHalfBall h' hψ.2.2.1
    (strictMono_of_deriv_pos hf.2) hε hε49 hεw hψ₁_eq hup hoff
  refine ⟨c', a₁, h₁, ψ₁, f, hψ₁, hf, hψ₁0,
    fun σ => StatedTangle.IsotopicB.trans (hiso σ) (hiso₁ σ), hpic, hendU, hendL, ?_⟩
  -- the other ends are those of the old tangle
  intro q h1 h2 hcomp p hp'
  have hoffq : ∀ s : ℝ, a₁ q.1 (endParam q.2, s) = a' q.1 (endParam q.2, s) := by
    intro s
    refine hoff q.1 _ fun hj hmem => ?_
    have hne2 : q.2 ≠ qa.2 := fun h2' => h1 (Prod.ext hj.symm h2')
    have h3 := KRel.half_lt_fromEnd_fromEnd (e := qa.2) (e' := q.2) hne2
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [KRel.fromEnd_zero] at h3
    have h4 : fromEnd qa.2 (endParam q.2) ≤ 5 / 2 * ε := hmem.2
    linarith
  obtain ⟨s, hs', rfl⟩ := hp'
  rw [hoffq, hψ₁0] at hcomp
  change (a₁ q.1 (endParam q.2, s)).2 ∉ _
  rw [hoffq]
  exact hs.others q h1 h2 hcomp s hs'

end Surface

section Exchange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
  {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- **A parametrised tangle with the picture of two strands is the first tangle of an exchange
of states.**  Let the parametrised boundary tangle `(c, a)` be, inside the half-ball of a chart
`ψ × f` at the boundary, the picture of the two standard strands, its ends `qa` and `qb` the
upper and the lower standard end, and let the other ends over the boundary component of the
chart have no point at a height of the half-ball.  Then for every labelling `σ` of the ends
there is a parametrised tangle with one arc less which, with a labelling of its ends, is the
third tangle of an exchange of states whose first tangle is `(c, a)` with the labelling `σ` and
whose second tangle is `(c, a)` with the labels of `qa` and `qb` exchanged. -/
theorem StatedTangle.exists_isStateExchange_ofParam [T2Space S]
    (h : IsTangleParam I (I.boundary S) c a) (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) {qa qb : Fin m × Bool}
    (hT : bandSystemSet c a ∩ Prod.map ψ f '' standardHalfBall =
      Prod.map ψ f '' (endStrands ∩ standardHalfBall))
    (hU : endSegment a qa = Prod.map ψ f '' upperEnd)
    (hV : endSegment a qb = Prod.map ψ f '' lowerEnd)
    (hno : ∀ q : Fin m × Bool, q ≠ qa → q ≠ qb →
      connectedComponentIn (I.boundary S) (a q.1 (endParam q.2, 0)).1 =
        connectedComponentIn (I.boundary S) (ψ 0) →
      ∀ p ∈ endSegment a q, p.2 ∉ Icc (f (-3)) (f 3))
    {L : Type*} (σ : Fin m → Bool → L) :
    ∃ (n₃ m₃ : ℕ) (c₃ : Fin n₃ → ℝ × ℝ → S × ℝ) (a₃ : Fin m₃ → ℝ × ℝ → S × ℝ)
      (h₃ : IsTangleParam I (I.boundary S) c₃ a₃) (σ₃ : Fin m₃ → Bool → L), m₃ + 1 = m ∧
      StatedTangle.IsStateExchange o (σ qa.1 qa.2) (σ qb.1 qb.2) (StatedTangle.ofParam h σ)
        (StatedTangle.ofParam h fun j e =>
          σ (Equiv.swap qa qb (j, e)).1 (Equiv.swap qa qb (j, e)).2)
        (StatedTangle.ofParam h₃ σ₃) := by
  classical
  have hfmono : StrictMono f := strictMono_of_deriv_pos hf.2
  have hne : qa ≠ qb := by
    rintro rfl
    have hd := disjoint_image_upperEnd_lowerEnd (f := f) hψ.2.2.1
    rw [← hU] at hd
    exact Set.disjoint_left.1 hd (endMid_mem a qa) (hV ▸ endMid_mem a qa)
  -- the states of the other ends
  set e : L → Set (S × ℝ) := fun l =>
    {p | ∃ q : Fin m × Bool, q ≠ qa ∧ q ≠ qb ∧ σ q.1 q.2 = l ∧ p ∈ endSegment a q} with he
  have hstate : ∀ σ' : Fin m → Bool → L,
      (∀ q : Fin m × Bool, q ≠ qa → q ≠ qb → σ' q.1 q.2 = σ q.1 q.2) →
      bandEnds a σ' = addEnds e (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd)
        (σ' qa.1 qa.2) (σ' qb.1 qb.2) := by
    intro σ' hσ'
    funext l
    ext p
    rw [mem_bandEnds_iff]
    change _ ↔ (p ∈ e l ∨ (p ∈ Prod.map ψ f '' upperEnd ∧ σ' qa.1 qa.2 = l)) ∨
      (p ∈ Prod.map ψ f '' lowerEnd ∧ σ' qb.1 qb.2 = l)
    constructor
    · rintro ⟨q, hl, s, hs, rfl⟩
      have hmem : a q.1 (endParam q.2, s) ∈ endSegment a q := ⟨s, hs, rfl⟩
      by_cases h1 : q = qa
      · subst h1
        exact Or.inl (Or.inr ⟨hU ▸ hmem, hl⟩)
      by_cases h2 : q = qb
      · subst h2
        exact Or.inr ⟨hV ▸ hmem, hl⟩
      · exact Or.inl (Or.inl ⟨q, h1, h2, (hσ' q h1 h2).symm.trans hl, hmem⟩)
    · rintro ((⟨q, h1, h2, hl, s, hs, rfl⟩ | ⟨hp, hl⟩) | ⟨hp, hl⟩)
      · exact ⟨q, (hσ' q h1 h2).trans hl, s, hs, rfl⟩
      · rw [← hU] at hp
        obtain ⟨s, hs, rfl⟩ := hp
        exact ⟨qa, hl, s, hs, rfl⟩
      · rw [← hV] at hp
        obtain ⟨s, hs, rfl⟩ := hp
        exact ⟨qb, hl, s, hs, rfl⟩
  -- the other ends do not meet the half-ball
  have hout : ∀ l, Disjoint (e l) (Prod.map ψ f '' standardHalfBall) := by
    intro l
    rw [Set.disjoint_left]
    rintro p ⟨q, h1, h2, -, hpq⟩ hpB
    have hb := h.endSegment_subset q hpq
    have hmem : p ∈ Prod.map ψ f '' (endStrands ∩ standardHalfBall) := hT ▸ ⟨hb.1, hpB⟩
    obtain ⟨y, ⟨hy, -⟩, rfl⟩ := hmem
    have h0 : y.1.val 0 = 0 :=
      (hψ.2.2.2 y.1).1 (TangleStack.mem_boundary_prod_real_iff.1 hb.2)
    rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
    · have hy' : y ∈ upperEnd := by
        refine ⟨h0, hy1, ?_⟩
        have hy3 : |y.2 - Real.smoothTransition (1 - y.1.val 0)| ≤ 1 / 4 := hy2
        rwa [h0, sub_zero, Real.smoothTransition.one_of_one_le le_rfl] at hy3
      exact h1 (h.eq_of_mem_endSegment hpq (hU ▸ mem_image_of_mem _ hy'))
    · have hy' : y ∈ lowerEnd := ⟨h0, hy1, hy2⟩
      exact h2 (h.eq_of_mem_endSegment hpq (hV ▸ mem_image_of_mem _ hy'))
  -- the tangle with the cap
  obtain ⟨T₃, hT₃B, hT₃e⟩ := StatedTangle.exists_endCap_of_endStrands hψ hf
    (T := StatedTangle.ofParam h σ) hT ⟨σ qa.1 qa.2, σ qb.1 qb.2, hstate σ fun _ _ _ => rfl⟩ hout
  have hT₃B' : T₃.1.1 = bandSystemSet c a \ Prod.map ψ f '' standardHalfBall ∪
      Prod.map ψ f '' (endCap ∩ standardHalfBall) := hT₃B
  obtain ⟨n₃, m₃, c₃, a₃, σ₃, h₃, hB₃, he₃⟩ := T₃.2
  have hT₃ : T₃ = StatedTangle.ofParam h₃ σ₃ := Subtype.ext (Prod.ext hB₃ he₃)
  have hcapsub : Prod.map ψ f '' (endCap ∩ standardHalfBall) ⊆
      Prod.map ψ f '' standardHalfBall := image_mono inter_subset_right
  have h3B : T₃.1.1 ∩ Prod.map ψ f '' standardHalfBall =
      Prod.map ψ f '' (endCap ∩ standardHalfBall) := by
    rw [hT₃B']
    ext y
    constructor
    · rintro ⟨hy | hy, hyB⟩
      · exact absurd hyB hy.2
      · exact hy
    · exact fun hy => ⟨Or.inr hy, hcapsub hy⟩
  have h3D : bandSystemSet c a \ Prod.map ψ f '' standardHalfBall =
      T₃.1.1 \ Prod.map ψ f '' standardHalfBall := by
    rw [hT₃B']
    ext y
    constructor
    · rintro ⟨hy, hyB⟩
      exact ⟨Or.inl ⟨hy, hyB⟩, hyB⟩
    · rintro ⟨hy | hy, hyB⟩
      · exact hy
      · exact absurd (hcapsub hy) hyB
  -- no end of the tangle with the cap between the two ends
  have hnoend : NoEndBetween I T₃.1.1 (ψ 0) (Prod.map ψ f '' lowerEnd)
      (Prod.map ψ f '' upperEnd) := by
    intro p hp hpb hcomp q hq q' hq' hmem
    rw [hT₃B'] at hp
    rcases hp with ⟨hpT, hpB⟩ | hp
    · obtain ⟨q₀, hq₀⟩ := h.exists_mem_endSegment hpT
        (TangleStack.mem_boundary_prod_real_iff.2 hpb)
      have h1 : q₀ ≠ qa := by
        rintro rfl
        exact hpB (image_mono upperEnd_subset_standardHalfBall (hU ▸ hq₀))
      have h2 : q₀ ≠ qb := by
        rintro rfl
        exact hpB (image_mono lowerEnd_subset_standardHalfBall (hV ▸ hq₀))
      have hcomp' : connectedComponentIn (I.boundary S) (a q₀.1 (endParam q₀.2, 0)).1 =
          connectedComponentIn (I.boundary S) (ψ 0) := by
        rw [← h.fst_eq_of_mem_endSegment hq₀]
        exact hcomp
      refine hno q₀ h1 h2 hcomp' p hq₀ ?_
      rw [image_lowerEnd] at hq
      rw [image_upperEnd] at hq'
      obtain ⟨t, ht, rfl⟩ := hq
      obtain ⟨t', ht', rfl⟩ := hq'
      exact ⟨(hfmono.monotone (by linarith [ht.1])).trans hmem.1,
        hmem.2.trans (hfmono.monotone (by linarith [ht'.2]))⟩
    · obtain ⟨y, ⟨hy, -⟩, rfl⟩ := hp
      exact val_zero_ne_zero_of_mem_endCap hy ((hψ.2.2.2 y.1).1 hpb)
  -- the number of arcs
  have hUd : Disjoint (Prod.map ψ f '' upperEnd) (bandSystemSet c₃ a₃) := by
    rw [← hB₃, image_upperEnd, Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩
    exact notMem_of_inter_eq_image_endCap hψ.2.2.1 h3B (by norm_num)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hVd : Disjoint (Prod.map ψ f '' lowerEnd) (bandSystemSet c₃ a₃) := by
    rw [← hB₃, image_lowerEnd, Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩
    exact notMem_of_inter_eq_image_endCap hψ.2.2.1 h3B (by norm_num)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hσ₁ : bandEnds a σ = addEnds (bandEnds a₃ σ₃) (Prod.map ψ f '' upperEnd)
      (Prod.map ψ f '' lowerEnd) (σ qa.1 qa.2) (σ qb.1 qb.2) := by
    rw [← he₃, hT₃e]
    exact hstate σ fun _ _ _ => rfl
  have hE : ⋃ e', endSegment a e' = Prod.map ψ f '' upperEnd ∪ Prod.map ψ f '' lowerEnd ∪
      ⋃ e', endSegment a₃ e' := by
    rw [h.iUnion_endSegment, ← h.setOf_exists_mem_bandEnds σ, hσ₁, setOf_exists_mem_addEnds,
      h₃.setOf_exists_mem_bandEnds σ₃, h₃.iUnion_endSegment]
  obtain ⟨g, -, -, -⟩ := h₃.exists_addEquiv h (isConnected_image_upperEnd hf.1.continuous)
    (isClosed_image_upperEnd hf.1.continuous) (isConnected_image_lowerEnd hf.1.continuous)
    (isClosed_image_lowerEnd hf.1.continuous) (disjoint_image_upperEnd_lowerEnd hψ.2.2.1)
    hUd hVd hE
  have hcard := Fintype.card_congr g
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hcard
  refine ⟨n₃, m₃, c₃, a₃, h₃, σ₃, by omega, ?_⟩
  rw [← hT₃]
  refine ⟨ψ, f, hψ, hf, hT, h3B, h3D, rfl, hnoend, ?_, ?_⟩
  · rw [hT₃e]
    exact hstate σ fun _ _ _ => rfl
  · rw [hT₃e]
    have h1 := hstate (fun j e => σ (Equiv.swap qa qb (j, e)).1 (Equiv.swap qa qb (j, e)).2)
      fun q hqa hqb => by rw [Prod.mk.eta, Equiv.swap_apply_of_ne_of_ne hqa hqb]
    rw [Prod.mk.eta, Prod.mk.eta, Equiv.swap_apply_left, Equiv.swap_apply_right] at h1
    exact h1

end Exchange

section Relation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- **The exchange of the states of two neighbouring ends of a parametrised tangle.**  Let the
ends `qa` and `qb` of a boundary tangle of a surface lie over the points `ψ (0, -1)` and
`ψ (0, 1)` of a chart `ψ` at the boundary, so that `qa` comes after `qb` in the direction of
the boundary; let `qa` be higher than `qb`, with no end over the boundary component of the
chart at a height between theirs, and let `qa` have the state `-` and `qb` the state `+`.
Then the class of the stated tangle in the stated skein module is `r⁴` times the class of the
tangle with the states of `qa` and `qb` exchanged, plus `r⁻¹` times the class of a stated
tangle with one arc less, which has the same state sums over the unions of boundary
components. -/
theorem StatedSkein.exists_mk_ofParam_stateExchange [T2Space S] (R : Type*) [CommRing R]
    (r : Rˣ) (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a) (σ : Fin m → Bool → ℤˣ)
    {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedHalfDisc o ψ) {qa qb : Fin m × Bool}
    (hqa : (a qa.1 (endParam qa.2, 0)).1 = ψ (halfPlanePt 0 (-1)))
    (hqb : (a qb.1 (endParam qb.2, 0)).1 = ψ (halfPlanePt 0 1))
    (hlt : (a qb.1 (endParam qb.2, 0)).2 < (a qa.1 (endParam qa.2, 0)).2)
    (hcons : ∀ q : Fin m × Bool,
      connectedComponentIn ((𝓡∂ 2).boundary S) (a q.1 (endParam q.2, 0)).1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) (ψ 0) →
      ¬ ((a qb.1 (endParam qb.2, 0)).2 < (a q.1 (endParam q.2, 0)).2 ∧
        (a q.1 (endParam q.2, 0)).2 < (a qa.1 (endParam qa.2, 0)).2))
    (hσa : σ qa.1 qa.2 = -1) (hσb : σ qb.1 qb.2 = 1) :
    ∃ (n₃ m₃ : ℕ) (c₃ : Fin n₃ → ℝ × ℝ → S × ℝ) (a₃ : Fin m₃ → ℝ × ℝ → S × ℝ)
      (h₃ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c₃ a₃) (σ₃ : Fin m₃ → Bool → ℤˣ),
      m₃ + 1 = m ∧
      (∀ C : Set S, (∀ x ∈ (𝓡∂ 2).boundary S, x ∈ C →
          connectedComponentIn ((𝓡∂ 2).boundary S) x ⊆ C) →
        (StatedTangle.ofParam h₃ σ₃).stateSum C = (StatedTangle.ofParam hp σ).stateSum C) ∧
      StatedSkein.mk o R r (StatedTangle.ofParam hp σ) =
        ((r ^ 4 : Rˣ) : R) • StatedSkein.mk o R r (StatedTangle.ofParam hp fun j e =>
          σ (Equiv.swap qa qb (j, e)).1 (Equiv.swap qa qb (j, e)).2) +
        ((r⁻¹ : Rˣ) : R) • StatedSkein.mk o R r (StatedTangle.ofParam h₃ σ₃) := by
  obtain ⟨c₁, a₁, h₁, ψ₁, f, hψ₁, hf, -, hiso, hpic, hU, hV, hno⟩ :=
    hp.exists_isotopicB_endStrands hψ hqa hqb hlt hcons
  obtain ⟨n₃, m₃, c₃, a₃, h₃, σ₃, hm, hex⟩ :=
    StatedTangle.exists_isStateExchange_ofParam h₁ hψ₁ hf hpic hU hV hno σ
  rw [hσa, hσb] at hex
  refine ⟨n₃, m₃, c₃, a₃, h₃, σ₃, hm, fun C hC => ?_, ?_⟩
  · rw [(hiso σ).stateSum_eq hC, (hex.stateSum_eq rfl hC).1]
  · rw [StatedSkein.mk_eq_of_isotopic (hiso σ), StatedSkein.mk_eq_of_isotopic (hiso _),
      StatedSkein.mk_stateExchange hex]

end Relation

end Skein
