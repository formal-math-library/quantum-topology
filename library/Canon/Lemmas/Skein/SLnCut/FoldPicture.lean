/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCut.FoldModel
import Canon.Lemmas.Skein.SLnCut.FoldSum
import Canon.Lemmas.Skein.SLnCut.FoldZoom
import Canon.Lemmas.Skein.SLnCut.NearTurn

/-!
# The standard curves of a fold in the two half-boxes

The box around a fold is cut by the wall into two halves, each read in the coordinates of the
half-space, the half `x ≤ 0` turned by a half turn.  The curve in front of the wall gives nothing
in the first half and the arc turning back in front of the wall in the second, the curve behind
it an arc at the wall in the first half and two strands ending on the wall in the second.

## Main definitions

* `Skein.SLnCut.sideVec`, `Skein.SLnCut.sideCoords`: the coordinates of the two halves.
* `Skein.SLnCut.sidePairs`: the oriented framed points of a curve in one half.

## Main results

* `Skein.SLnCut.sidePairs_foldCap_one`, `Skein.SLnCut.sidePairs_foldCap_neg_one`.
* `Skein.SLnCut.sidePairs_foldTurn_one`, `Skein.SLnCut.sidePairs_foldTurn_neg_one`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Real

noncomputable section

namespace Skein.SLnCut

open WallTangle WebPicture

/-- The coordinates in the half-space of a point of the half `0 ≤ ε x` of the box. -/
def sideVec (ε : ℝ) : Coords →L[ℝ] ModelVec :=
  LinearMap.toContinuousLinearMap
    { toFun := fun m => ((!₂[ε * m 0, ε * m 1] : EuclideanSpace ℝ (Fin 2)), m 2)
      map_add' := fun m m' => by
        refine Prod.ext ?_ (by simp)
        ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun r m => by
        refine Prod.ext ?_ (by simp)
        ext i; fin_cases i <;> simp [mul_left_comm] }

/-- The point of the half `0 ≤ ε x` of the box with given coordinates in the half-space. -/
def sideCoords (ε : ℝ) : ModelVec →L[ℝ] Coords :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[ε * p.1 0, ε * p.1 1, p.2]
      map_add' := fun p p' => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun r p => by ext i; fin_cases i <;> simp [mul_left_comm] }

/-- The coordinates of a half multiply the two plane coordinates by the sign. -/
theorem sideVec_apply (ε : ℝ) (m : Coords) : sideVec ε m = (!₂[ε * m 0, ε * m 1], m 2) := rfl

/-- The inverse coordinates of a half multiply the two plane coordinates by the sign. -/
theorem sideCoords_apply (ε : ℝ) (p : ModelVec) :
    sideCoords ε p = !₂[ε * p.1 0, ε * p.1 1, p.2] := rfl

variable {ε : ℝ}

/-- For a sign squaring to one, the coordinates of a half are inverted by the inverse ones. -/
theorem sideCoords_sideVec (hε : ε * ε = 1) (m : Coords) : sideCoords ε (sideVec ε m) = m := by
  ext i
  fin_cases i <;> simp [sideVec_apply, sideCoords_apply, ← mul_assoc, hε]

/-- For a sign squaring to one, the inverse coordinates of a half are inverted by the direct ones.
-/
theorem sideVec_sideCoords (hε : ε * ε = 1) (p : ModelVec) : sideVec ε (sideCoords ε p) = p := by
  refine Prod.ext ?_ (by simp [sideVec_apply, sideCoords_apply])
  ext i
  fin_cases i <;> simp [sideVec_apply, sideCoords_apply, ← mul_assoc, hε]

/-- The box in coordinates. -/
def foldCube : Set Coords :=
  {m | ∀ i, |m i| ≤ 3}

/-- A point of the half-space lies in the standard half-ball when its image lies in the fold cube.
-/
theorem sideCoords_mem_foldCube (hε : |ε| = 1) (p : EuclideanHalfSpace 2 × ℝ) :
    sideCoords ε (p.1.1, p.2) ∈ foldCube ↔ p ∈ standardHalfBall := by
  simp only [foldCube, mem_ofPred_eq, sideCoords_apply, standardHalfBall, standardHalfDisc,
    mem_prod, mem_Icc, abs_le.symm, Fin.forall_fin_succ]
  simp [abs_mul, hε, and_assoc]

/-- The oriented framed points of the part of the curve `M`, directed by `r`, in the half
`0 ≤ ε x` of the box, in the coordinates of this half. -/
def sidePairs (ε r : ℝ) (M : ℝ → Coords) :
    Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)) :=
  ⋃ u ∈ {u | M u ∈ foldCube ∧ 0 ≤ ε * M u 0},
    upPairs (sideVec ε (M u)) (r • deriv (fun u => sideVec ε (M u)) u)

/-- Increasing changes of time and their reversals. -/
theorem biUnion_upPairs_reparam {g h : ℝ → ModelVec} {k : ℝ → ℝ} {s s' : Set ℝ} {r σ : ℝ}
    (himg : k '' s = s') (hk : Differentiable ℝ k) (hh : Differentiable ℝ h)
    (heq : ∀ u ∈ s, g =ᶠ[𝓝 u] h ∘ k)
    (hsign : ∀ u ∈ s, ∃ l, 0 < l ∧ r * deriv k u = l * σ) :
    ⋃ u ∈ s, upPairs (g u) (r • deriv g u) = ⋃ t ∈ s', upPairs (h t) (σ • deriv h t) := by
  rw [← himg, biUnion_image]
  refine iUnion₂_congr fun u hu => ?_
  obtain ⟨l, hl, he⟩ := hsign u hu
  rw [(heq u hu).deriv_eq, (heq u hu).self_of_nhds,
    (((hh (k u)).hasDerivAt).scomp u (hk u).hasDerivAt).deriv, smul_smul, he, ← smul_smul,
    upPairs_smul _ _ hl]
  rfl

/-- The part over a set of points of a union of rays. -/
theorem biUnion_upPairs_inter_pairsOver {p w : ℝ → ModelVec} {s : Set ℝ}
    {B : Set (EuclideanHalfSpace 2 × ℝ)} :
    (⋃ t ∈ s, upPairs (p t) (w t)) ∩ pairsOver B =
      ⋃ t ∈ {t ∈ s | modelPoint (p t) ∈ B}, upPairs (p t) (w t) := by
  ext x
  simp only [mem_inter_iff, mem_iUnion, exists_prop, mem_ofPred_eq, pairsOver]
  constructor
  · rintro ⟨⟨t, ht, hx⟩, hxB⟩
    exact ⟨t, ⟨ht, fst_of_mem_upPairs hx ▸ hxB⟩, hx⟩
  · rintro ⟨t, ⟨ht, hB⟩, hx⟩
    exact ⟨⟨t, ht, hx⟩, (fst_of_mem_upPairs hx).symm ▸ hB⟩

/-- A point with nonnegative first coordinate is in the standard half-ball when its image is in the
fold cube. -/
theorem modelPoint_mem_standardHalfBall_iff {x : ModelVec} (hx : 0 ≤ x.1 0) (hε : |ε| = 1) :
    modelPoint x ∈ standardHalfBall ↔ sideCoords ε x ∈ foldCube := by
  rw [← sideCoords_mem_foldCube hε, coe_modelPoint hx]

variable {b : Bool}

/-- The turn profile is at most `5/2` exactly for times of absolute value at most `3/2`. -/
theorem turnProfile_le_iff {t : ℝ} : turnProfile t ≤ 5 / 2 ↔ |t| ≤ 3 / 2 := by
  have habs : turnProfile |t| = turnProfile t := by
    rcases abs_choice t with h | h <;> rw [h]
    rw [turnProfile_neg]
  have h32 : turnProfile (3 / 2) = 5 / 2 := by
    rw [turnProfile_of_ge (by norm_num)]
    norm_num
  rw [← habs, ← h32]
  exact strictMonoOn_turnProfile.le_iff_le (abs_nonneg t) (by norm_num : (0 : ℝ) ≤ 3 / 2)

/-- The curve in front of the wall does not meet the first half. -/
theorem sidePairs_foldCap_one (r : ℝ) : sidePairs 1 r foldCap = ∅ := by
  simp only [sidePairs, iUnion_eq_empty]
  rintro u ⟨-, hu⟩
  linarith [foldCap_zero_le u]

/-- The position of the arc in front of the wall. -/
def capPoint (t : ℝ) : ModelVec :=
  (!₂[1 + 2 * t * (smoothTransition ((t + 1) / 2) - 1 / 2),
    smoothTransition ((t + 1) / 2) - 1 / 2], 0)

/-- The cap stays at a distance at least one from the wall. -/
theorem capPoint_zero_pos (t : ℝ) : 1 ≤ (capPoint t).1 0 :=
  one_le_turnProfile t

/-- Turned by a half turn, the fold cap is the cap run backwards. -/
theorem sideVec_foldCap (u : ℝ) : sideVec (-1) (foldCap u) = capPoint (-u) := by
  refine Prod.ext ?_ rfl
  ext i
  fin_cases i
  · show -1 * -turnProfile u = turnProfile (-u)
    rw [turnProfile_neg]
    ring
  · show -1 * turnY (-1 / 2) (1 / 2) u = smoothTransition ((-u + 1) / 2) - 1 / 2
    rw [turnY, show (-u + 1) / 2 = 1 - (u + 1) / 2 by ring, WallTangle.smoothTransition_one_sub]
    ring

/-- The cap is differentiable. -/
theorem differentiable_capPoint : Differentiable ℝ capPoint := by
  have h : capPoint = fun t => sideVec (-1) (foldCap (-t)) := funext fun t => by
    rw [sideVec_foldCap, neg_neg]
  rw [h]
  exact (sideVec (-1)).differentiable.comp
    ((contDiff_foldCap.comp contDiff_neg).differentiable (by simp))

/-- The curve in front of the wall is the arc in front of it in the second half. -/
theorem sidePairs_foldCap_neg_one (b : Bool) :
    sidePairs (-1) (bif b then -1 else 1) foldCap =
      capNearWall b ∩ pairsOver standardHalfBall := by
  have h0 : ∀ t, 0 ≤ (capPoint t).1 0 := fun t => zero_le_one.trans (capPoint_zero_pos t)
  have hpic : capNearWall b = ⋃ t ∈ (univ : Set ℝ),
      upPairs (capPoint t) ((bif b then (1 : ℝ) else -1) • deriv capPoint t) := by
    ext x
    rw [capNearWall, mem_oriented_iff,
      show halfCurve (fun t => 1 + 2 * t * (smoothTransition ((t + 1) / 2) - 1 / 2))
          (fun t => smoothTransition ((t + 1) / 2) - 1 / 2) (fun _ => 0) =
        modelCurve capPoint fun _ => (0, 1) from rfl,
      framedPoints_modelCurve_up
        (fun t _ => (differentiable_capPoint t).hasDerivAt.hasDerivWithinAt)
        (fun t _ => h0 t) uniqueDiffOn_univ]
    simp only [mem_iUnion, ← oriented_upPairs, mem_oriented_iff]
  rw [hpic, biUnion_upPairs_inter_pairsOver]
  refine biUnion_upPairs_reparam (k := Neg.neg) ?_ differentiable_neg differentiable_capPoint
    (fun u _ => .of_eq (funext sideVec_foldCap)) fun u _ => ⟨1, one_pos, ?_⟩
  · ext t
    have hiff : modelPoint (capPoint t) ∈ standardHalfBall ↔ foldCap (-t) ∈ foldCube := by
      rw [modelPoint_mem_standardHalfBall_iff (h0 t) (show |(-1 : ℝ)| = 1 by norm_num),
        show capPoint t = sideVec (-1) (foldCap (-t)) by rw [sideVec_foldCap, neg_neg],
        sideCoords_sideVec (by norm_num)]
    simp only [mem_image, mem_ofPred_eq, mem_univ, true_and, hiff]
    constructor
    · rintro ⟨u, ⟨hu, -⟩, rfl⟩
      rwa [neg_neg]
    · exact fun ht => ⟨-t, ⟨ht, by linarith [foldCap_zero_le (-t)]⟩, neg_neg t⟩
  · cases b <;> simp

/-- In the half in front, the turn model is a turning arc between the lines `∓1/2`. -/
theorem sideVec_one_turnModel {t : ℝ} (ht : |t| ≤ 3) :
    sideVec 1 (turnModel t) = turnPoint (-1 / 2) (1 / 2) (1 / 2) (-1 / 2) t := by
  rw [turnModel_eq_of_abs_le ht, sideVec_apply, turnPoint]
  simp

/-- The curve behind the wall is the arc turning back at it in the first half. -/
theorem sidePairs_foldTurn_one {n : ℕ} (b : Bool) (i j : Fin n) :
    sidePairs 1 (bif b then -1 else 1) foldTurn =
      WallTangle.frames (StatedSLnSkein.positiveTurn (!b) j i) := by
  rw [frames_turn (by cases b <;> norm_num) (by cases b <;> norm_num)
    (by cases b <;> norm_num) (by cases b <;> norm_num), iUnion_of_empty, empty_union]
  trans ⋃ t ∈ Icc (-3 / 2 : ℝ) (3 / 2), upPairs (turnPoint (-1 / 2) (1 / 2) (1 / 2) (-1 / 2) t)
    ((bif b then (-1 : ℝ) else 1) • turnVelocity (-1 / 2) (1 / 2) (1 / 2) (-1 / 2) t)
  swap
  · rw [← iUnion_upPairs_turn]
    cases b <;> rfl
  simp only [← (hasDerivAt_turnPoint _ _ _ _ _).deriv]
  refine biUnion_upPairs_reparam (k := foldTime) ?_ (contDiff_foldTime.differentiable (by simp))
    ((contDiff_turnPoint _ _ _ _).differentiable (by simp)) (fun u hu => ?_) fun u _ =>
      ⟨deriv foldTime u, one_pos.trans_le (one_le_deriv_foldTime u), mul_comm _ _⟩
  · ext t
    simp only [mem_image, mem_ofPred_eq, one_mul, foldTurn]
    constructor
    · rintro ⟨u, ⟨-, h0⟩, rfl⟩
      rw [turnModel_zero_apply, turnX, sub_nonneg, turnProfile_le_iff, abs_le] at h0
      exact ⟨by linarith [h0.1], h0.2⟩
    · intro ht
      obtain ⟨u, -, rfl⟩ := image_foldTime_Icc.superset
        (show t ∈ Icc (-9 / 2 : ℝ) (9 / 2) from ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      obtain ⟨h1, h2⟩ := turnX_nonneg ht
      refine ⟨u, ⟨fun l => ?_, h1⟩, rfl⟩
      fin_cases l
      · exact abs_le.2 ⟨show -3 ≤ turnX _ by linarith, show turnX _ ≤ 3 by linarith⟩
      · exact (abs_turnY_le _).trans (by norm_num)
      · exact (abs_foldTurn_two_le u).trans (by norm_num)
  · have h0 := hu.2
    rw [one_mul, foldTurn, turnModel_zero_apply, turnX, sub_nonneg, turnProfile_le_iff] at h0
    filter_upwards [(contDiff_foldTime.continuous.abs.continuousAt).eventually_lt_const
      (show |foldTime u| < 3 by linarith)] with x hx
    exact sideVec_one_turnModel hx.le

/-- In the half behind, the late part of the turn model is a strand ending on the wall. -/
theorem sideVec_neg_one_turnModel_of_ge {t : ℝ} (ht : 4 / 3 ≤ t) :
    sideVec (-1) (turnModel t) = wallStrandPoint (-1 / 2) (-1 / 2) (-1 / 2) (t - 3 / 2) := by
  rw [turnModel_eq_of_ge ht, sideVec_apply, wallStrandPoint,
    show 5 / 2 - (t - 3 / 2) = 4 - t by ring]
  refine Prod.ext ?_ (by simp)
  ext l
  fin_cases l <;> simp <;> ring

/-- In the half behind, the early part of the turn model is a strand ending on the wall. -/
theorem sideVec_neg_one_turnModel_of_le {t : ℝ} (ht : t ≤ -4 / 3) :
    sideVec (-1) (turnModel t) = wallStrandPoint (1 / 2) (1 / 2) (1 / 2) (-t - 3 / 2) := by
  rw [turnModel_eq_of_le ht, sideVec_apply, wallStrandPoint,
    show 5 / 2 - (-t - 3 / 2) = 4 + t by ring]
  refine Prod.ext ?_ (by simp)
  ext l
  fin_cases l <;> simp <;> ring

/-- A strand ending on the wall is in the standard half-ball exactly up to the time three. -/
theorem modelPoint_wallStrandPoint_mem {a h τ : ℝ} (ha : |a| ≤ 3) (hh : |h| ≤ 3) (hτ : 0 ≤ τ) :
    modelPoint (wallStrandPoint a a h τ) ∈ standardHalfBall ↔ τ ≤ 3 := by
  rw [modelPoint_mem_standardHalfBall_iff (ε := 1) hτ abs_one]
  simp only [foldCube, mem_ofPred_eq, sideCoords_apply, wallStrandPoint, Fin.forall_fin_succ]
  simp [abs_of_nonneg hτ, ha, abs_mul, abs_of_nonneg (smoothTransition.nonneg _),
    (mul_le_of_le_one_right (abs_nonneg h) (smoothTransition.le_one _)).trans hh]

/-- The curve behind the wall is two strands ending on it in the second half. -/
theorem sidePairs_foldTurn_neg_one (b : Bool) :
    sidePairs (-1) (bif b then -1 else 1) foldTurn =
      twoAtWall (!b) b ∩ pairsOver standardHalfBall := by
  have hsplit : {u | foldTurn u ∈ foldCube ∧ 0 ≤ -1 * foldTurn u 0} =
      {u | foldTime u ∈ Icc (3 / 2 : ℝ) (9 / 2)} ∪
        {u | foldTime u ∈ Icc (-9 / 2 : ℝ) (-3 / 2)} := by
    ext u
    have h2 := (abs_foldTurn_two_le u).trans (show (1 / 2 : ℝ) ≤ 3 by norm_num)
    have h1 : |foldTurn u 1| ≤ 3 := (abs_turnY_le _).trans (by norm_num)
    simp only [mem_ofPred_eq, mem_union, foldCube, Fin.forall_fin_succ, neg_mul, one_mul,
      neg_nonneg]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true, h1, h2]
    rw [foldTurn, turnModel_zero_apply, turnX, sub_nonpos]
    rcases le_or_gt |foldTime u| (3 / 2) with h | h
    · have hle := turnProfile_le_iff.2 h
      constructor
      · rintro ⟨-, hge⟩
        have he : |foldTime u| = 3 / 2 := (abs_eq_of_turnProfile_eq (t := 3 / 2) (by
          rw [turnProfile_of_ge (show (1 : ℝ) ≤ 3 / 2 by norm_num)]
          linarith)).trans (abs_of_pos (by norm_num))
        rcases abs_choice (foldTime u) with e | e <;> rw [e] at he
        · exact .inl ⟨he.ge, by linarith⟩
        · exact .inr ⟨by linarith, by linarith⟩
      · rintro (⟨a, -⟩ | ⟨-, a⟩)
        · obtain ⟨-, e⟩ := abs_le.1 h
          rw [show foldTime u = 3 / 2 by linarith, turnProfile_of_ge (by norm_num)]
          constructor <;> norm_num
        · obtain ⟨e, -⟩ := abs_le.1 h
          rw [show foldTime u = -(3 / 2) by linarith, turnProfile_of_le (by norm_num)]
          constructor <;> norm_num
    · rcases lt_abs.1 h with h' | h'
      · rw [turnProfile_of_ge (show 1 ≤ foldTime u by linarith), abs_le]
        constructor
        · rintro ⟨⟨a, -⟩, -⟩
          exact .inl ⟨h'.le, by linarith⟩
        · rintro (⟨-, a⟩ | ⟨-, a⟩) <;>
            exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
      · rw [turnProfile_of_le (show foldTime u ≤ -1 by linarith), abs_le]
        constructor
        · rintro ⟨⟨a, -⟩, -⟩
          exact .inr ⟨by linarith, by linarith⟩
        · rintro (⟨a, -⟩ | ⟨a, -⟩) <;>
            exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  have hk := contDiff_foldTime.differentiable (n := ∞) (by simp)
  have himg : ∀ a c, -9 / 2 ≤ a → c ≤ 9 / 2 → ∀ t ∈ Icc a c, ∃ u, foldTime u = t :=
    fun a c ha hc t ht => (image_foldTime_Icc.superset
      (show t ∈ Icc (-9 / 2 : ℝ) (9 / 2) from ⟨by linarith [ht.1], by linarith [ht.2]⟩)).imp
        fun u hu => hu.2
  rw [sidePairs, hsplit, biUnion_union, twoAtWall, oriented_wallStrand, oriented_wallStrand,
    union_inter_distrib_right, biUnion_upPairs_inter_pairsOver, biUnion_upPairs_inter_pairsOver]
  refine congrArg₂ _ ?_ ?_
  · refine biUnion_upPairs_reparam (k := fun u => foldTime u - 3 / 2) ?_ (hk.sub_const _)
      ((contDiff_wallStrandPoint _ _ _).differentiable (by simp)) (fun u hu => ?_) fun u _ =>
        ⟨deriv foldTime u, one_pos.trans_le (one_le_deriv_foldTime u), ?_⟩
    · ext τ
      simp only [mem_image, mem_ofPred_eq, mem_Ici]
      constructor
      · rintro ⟨u, ⟨a, c⟩, rfl⟩
        exact ⟨by linarith, (modelPoint_wallStrandPoint_mem (by norm_num [abs_le])
          (by norm_num [abs_le]) (by linarith)).2 (by linarith)⟩
      · rintro ⟨h0, hB⟩
        have h3 := (modelPoint_wallStrandPoint_mem (by norm_num [abs_le]) (by norm_num [abs_le])
          h0).1 hB
        have ht : τ + 3 / 2 ∈ Icc (3 / 2 : ℝ) (9 / 2) := ⟨by linarith, by linarith⟩
        obtain ⟨u, hu⟩ := himg _ _ (by norm_num) le_rfl _ ht
        exact ⟨u, hu ▸ ht, by linarith⟩
    · filter_upwards [contDiff_foldTime.continuous.continuousAt.eventually_const_lt
        (show 4 / 3 < foldTime u by linarith [hu.1])] with x hx
      exact sideVec_neg_one_turnModel_of_ge hx.le
    · rw [deriv_sub_const, mul_comm]
      cases b <;> rfl
  · refine biUnion_upPairs_reparam (k := fun u => -foldTime u - 3 / 2) ?_ (hk.neg.sub_const _)
      ((contDiff_wallStrandPoint _ _ _).differentiable (by simp)) (fun u hu => ?_) fun u _ =>
        ⟨deriv foldTime u, one_pos.trans_le (one_le_deriv_foldTime u), ?_⟩
    · ext τ
      simp only [mem_image, mem_ofPred_eq, mem_Ici]
      constructor
      · rintro ⟨u, ⟨a, c⟩, rfl⟩
        exact ⟨by linarith, (modelPoint_wallStrandPoint_mem (by norm_num [abs_le])
          (by norm_num [abs_le]) (by linarith)).2 (by linarith)⟩
      · rintro ⟨h0, hB⟩
        have h3 := (modelPoint_wallStrandPoint_mem (by norm_num [abs_le]) (by norm_num [abs_le])
          h0).1 hB
        have ht : -(τ + 3 / 2) ∈ Icc (-9 / 2 : ℝ) (-3 / 2) := ⟨by linarith, by linarith⟩
        obtain ⟨u, hu⟩ := himg _ _ le_rfl (by norm_num) _ ht
        exact ⟨u, hu ▸ ht, by linarith⟩
    · filter_upwards [contDiff_foldTime.continuous.continuousAt.eventually_lt_const
        (show foldTime u < -4 / 3 by linarith [hu.2])] with x hx
      exact sideVec_neg_one_turnModel_of_le hx.le
    · rw [deriv_sub_const, deriv.fun_neg]
      cases b <;> simp

end Skein.SLnCut
