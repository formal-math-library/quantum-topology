import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.MeridianLattice.BandShift
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.MeridianLattice.PolarChart
import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.Curves

/-!
# The four-punctured sphere on a level of the model pretzel knot

Seen from the centre `(1, 0)` of a band, the punctures of the marked plane are `(-2, -1)`, `(0, -1)`
and `(0, 1)`. Shifts in narrow bands move the first to `(0, -3)` and the second to the origin and
fix the third and the ring where the twists of the band are not whole turns. Followed by polar
coordinates this embeds the marked plane in the level, and a full twist becomes a shear along the
inner circle.

## Main definitions

* `Canon.PretzelTwoThree.straighten`: the shifts.
* `Canon.PretzelTwoThree.straightenMap`: the shifts on the marked plane.

## Main results

* `Canon.PretzelTwoThree.isOrientationPreserving_straightenMap`
* `Canon.PretzelTwoThree.straighten_twistFun`
* `Canon.PretzelTwoThree.polarTorus_twistFun`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology

namespace Canon.PretzelTwoThree

open Skein.Torus (planeManifoldOrientation planeOrientation)
open Skein.FourPuncturedSphere (markedPlane mem_markedPlane puncture)
open Canon.PlatModel (twistFun twistCutoff)

/-- The profile of the two shifts that lift `(0, -1)` to the origin. -/
def liftProfile : ℝ → ℝ := pushProfile (1 / 2) (-11 / 10) (-1) (-1 / 2) (7 / 10)

/-- The profile of the shift that lowers `(-2, -1)` to `(-2, -3)`. -/
def dropProfile : ℝ → ℝ := pushProfile (-2) (-11 / 2) (-1) (-19 / 20) (-1 / 2)

/-- The profile of the shift that moves `(-2, -3)` to `(0, -3)`. -/
def slideProfile : ℝ → ℝ := pushProfile 2 (-3) (-2) (-39 / 20) (5 / 2)

lemma contDiff_profiles :
    ContDiff ℝ ∞ liftProfile ∧ ContDiff ℝ ∞ dropProfile ∧ ContDiff ℝ ∞ slideProfile :=
  ⟨contDiff_pushProfile _ _ _ _ _, contDiff_pushProfile _ _ _ _ _, contDiff_pushProfile _ _ _ _ _⟩

lemma slope_profiles (t : ℝ) : -1 < deriv liftProfile t ∧ -1 < deriv dropProfile t ∧
    -1 < deriv slideProfile t :=
  ⟨neg_one_lt_deriv_pushProfile (by norm_num) (by norm_num) (.inl (by norm_num)) t,
    neg_one_lt_deriv_pushProfile (by norm_num) (by norm_num) (.inr (by norm_num)) t,
    neg_one_lt_deriv_pushProfile (by norm_num) (by norm_num) (.inl (by norm_num)) t⟩

/-- The vertical shifts, by the share `s`. -/
def verticalShift (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  bandShift (-2) dropProfile s (bandShift 0 liftProfile s (bandShift 0 liftProfile s p))

/-- The horizontal shift, by the share `r`. -/
def horizontalShift (r : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (bandShift (-3) slideProfile r p.swap).swap

/-- The vertical shifts by `s` and the horizontal one by `r`. -/
def straighten (x : ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ := horizontalShift x.2 (verticalShift x.1 p)

lemma contDiff_straighten :
    ContDiff ℝ ∞ fun y : (ℝ × ℝ) × (ℝ × ℝ) => straighten y.1 y.2 := by
  obtain ⟨hl, hd, hs⟩ := contDiff_profiles
  have c₁ := contDiff_bandShift hl 0
  have h₁ := c₁.comp (contDiff_fst.fst.prodMk (contDiff_snd (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ × ℝ)))
  have h₂ := c₁.comp (contDiff_fst.fst.prodMk h₁)
  have h₃ := (contDiff_bandShift hd (-2)).comp (contDiff_fst.fst.prodMk h₂)
  have h₄ := (contDiff_bandShift hs (-3)).comp (contDiff_fst.snd.prodMk (h₃.snd.prodMk h₃.fst))
  exact h₄.snd.prodMk h₄.fst

lemma contDiff_straighten_apply (x : ℝ × ℝ) : ContDiff ℝ ∞ (straighten x) :=
  contDiff_straighten.comp (contDiff_const.prodMk contDiff_id)

lemma straighten_zero (p : ℝ × ℝ) : straighten (0, 0) p = p := by
  simp [straighten, horizontalShift, verticalShift]

section

variable {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1)
include hs hr

lemma injective_straighten : Injective (straighten (s, r)) := by
  have h₁ := injective_bandShift contDiff_profiles.1 (fun t => (slope_profiles t).1) 0 hs
  have h₂ := injective_bandShift contDiff_profiles.2.1 (fun t => (slope_profiles t).2.1) (-2) hs
  have h₃ := injective_bandShift contDiff_profiles.2.2 (fun t => (slope_profiles t).2.2) (-3) hr
  exact ((Prod.swap_injective.comp h₃).comp Prod.swap_injective).comp ((h₂.comp h₁).comp h₁)

lemma det_fderiv_straighten_pos (p : ℝ × ℝ) :
    0 < LinearMap.det (fderiv ℝ (straighten (s, r)) p).toLinearMap := by
  obtain ⟨hl, hd, hsl⟩ := contDiff_profiles
  have d : ∀ {a : ℝ} {e : ℝ → ℝ}, ContDiff ℝ ∞ e → ∀ s : ℝ,
      Differentiable ℝ (bandShift a e s) := fun {a e} he s =>
    ((contDiff_bandShift he _).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  set W := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ : ℝ × ℝ →L[ℝ] ℝ × ℝ)
  set q₁ := bandShift 0 liftProfile s p
  set q₂ := bandShift 0 liftProfile s q₁
  set q₃ := bandShift (-2) dropProfile s q₂
  have h := W.hasFDerivAt.comp p (((d (a := -3) hsl r _).hasFDerivAt.comp q₃ W.hasFDerivAt).comp p
    ((d (a := -2) hd s q₂).hasFDerivAt.comp p
      ((d (a := 0) hl s q₁).hasFDerivAt.comp p (d (a := 0) hl s p).hasFDerivAt)))
  rw [HasFDerivAt.fderiv (f := straighten (s, r)) h]
  simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  have hW : LinearMap.det W.toLinearMap = -1 := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, W]
  have l₁ := det_fderiv_bandShift_pos hl (fun t => (slope_profiles t).1) 0 hs p
  have l₂ := det_fderiv_bandShift_pos hl (fun t => (slope_profiles t).1) 0 hs q₁
  have l₃ := det_fderiv_bandShift_pos hd (fun t => (slope_profiles t).2.1) (-2) hs q₂
  have l₄ := det_fderiv_bandShift_pos hsl (fun t => (slope_profiles t).2.2) (-3) hr (W q₃)
  rw [hW]
  nlinarith [mul_pos l₄ (mul_pos l₃ (mul_pos l₂ l₁))]

end

/-- Where the first coordinate is off the two vertical bands or the profiles vanish, and the
second is off the horizontal band, nothing moves. -/
lemma straighten_of_far (x : ℝ × ℝ) {p : ℝ × ℝ}
    (h₁ : 1 / 400 ≤ p.1 ^ 2 ∨ p.2 ≤ -11 / 10 ∨ 7 / 10 ≤ p.2)
    (h₂ : 1 / 400 ≤ (p.1 + 2) ^ 2 ∨ p.2 ≤ -11 / 2 ∨ -1 / 2 ≤ p.2)
    (h₃ : 1 / 400 ≤ (p.2 + 3) ^ 2 ∨ p.1 ≤ -3 ∨ 5 / 2 ≤ p.1) : straighten x p = p := by
  have key : ∀ {A a b c d c₀ u v : ℝ}, a < b → c < d → a ≤ c → b ≤ d →
      (1 / 400 ≤ (u - c₀) ^ 2 ∨ v ≤ a ∨ d ≤ v) →
      1 / 400 ≤ (u - c₀) ^ 2 ∨ pushProfile A a b c d v = 0 := fun hab hcd hac hbd h =>
    h.imp_right fun h => h.elim (fun h => pushProfile_of_le hab hcd h hac)
      fun h => pushProfile_of_ge hab hcd h hbd
  have e₁ : bandShift 0 liftProfile x.1 p = p :=
    bandShift_of_far _ (key (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by simpa using h₁))
  have e₂ : bandShift (-2) dropProfile x.1 p = p :=
    bandShift_of_far _ (key (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa using h₂))
  have e₃ : bandShift (-3) slideProfile x.2 p.swap = p.swap :=
    bandShift_of_far _ (key (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa using h₃))
  simp [straighten, horizontalShift, verticalShift, e₁, e₂, e₃]

lemma straighten_top (x : ℝ × ℝ) : straighten x (0, 1) = (0, 1) :=
  straighten_of_far x (.inr (.inr (by norm_num))) (.inl (by norm_num)) (.inl (by norm_num))

/-- The path of the puncture that goes to the origin. -/
lemma straighten_middle {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    straighten (s, r) (0, -1) = (0, -1 + s) := by
  obtain ⟨h₀, h₁⟩ := hs
  have v : ∀ t : ℝ, -1 ≤ t → t ≤ -1 / 2 →
      bandShift 0 liftProfile s (0, t) = (0, t + s / 2) := fun t ha hb => by
    rw [bandShift, narrowBand_self, liftProfile,
      pushProfile_of_mem (by norm_num) (by norm_num) ha hb]
    exact Prod.ext rfl (by simp only; ring)
  have e₂ : bandShift (-2) dropProfile s (0, -1 + s / 2 + s / 2) = (0, -1 + s / 2 + s / 2) :=
    bandShift_of_far _ (.inl (by norm_num))
  have e₃ : bandShift (-3) slideProfile r (-1 + s / 2 + s / 2, 0) = (-1 + s / 2 + s / 2, 0) :=
    bandShift_of_far _ (.inl (by simp only; nlinarith))
  simp only [straighten, horizontalShift, verticalShift]
  rw [v _ le_rfl (by norm_num), v _ (by linarith) (by linarith), e₂]
  simp only [e₃, Prod.swap]
  rw [add_assoc, add_halves]

/-- The path of the puncture that goes to `(0, -3)`. -/
lemma straighten_left {r : ℝ} (s : ℝ) :
    straighten (s, r) (-2, -1) = (-2 + r * narrowBand (-3) (-1 - 2 * s) * 2, -1 - 2 * s) := by
  have e₁ : bandShift 0 liftProfile s (-2, -1) = (-2, -1) := bandShift_of_far _ (.inl (by norm_num))
  simp only [straighten, horizontalShift, verticalShift]
  rw [e₁, e₁]
  simp only [bandShift, narrowBand_self, dropProfile, slideProfile, Prod.swap_prod_mk]
  rw [pushProfile_of_mem (by norm_num) (by norm_num) le_rfl (by norm_num),
    pushProfile_of_mem (by norm_num) (by norm_num) le_rfl (by norm_num)]
  exact Prod.ext (by ring_nf) (by ring)

/-- The ring in which the twists of the band are not whole turns stays. -/
lemma straighten_of_ring (x : ℝ × ℝ) {p : ℝ × ℝ} (h₀ : 5 / 4 ≤ p.1 ^ 2 + p.2 ^ 2)
    (h₁ : p.1 ^ 2 + p.2 ^ 2 ≤ 2) : straighten x p = p := by
  refine straighten_of_far x ?_ (.inl ?_) (.inl ?_)
  · by_contra! h
    obtain ⟨h, ha, hb⟩ := h
    nlinarith
  · nlinarith [sq_nonneg p.2]
  · nlinarith [sq_nonneg p.1]

/-- Inside the ring the shifts stay inside. -/
lemma inner_straighten {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ}
    (h : p.1 ^ 2 + p.2 ^ 2 ≤ 5 / 4) :
    (straighten (s, r) p).1 ^ 2 + (straighten (s, r) p).2 ^ 2 ≤ 5 / 4 := by
  have step : ∀ {q : ℝ × ℝ}, q.1 ^ 2 + q.2 ^ 2 ≤ 5 / 4 →
      (bandShift 0 liftProfile s q).1 ^ 2 + (bandShift 0 liftProfile s q).2 ^ 2 ≤ 5 / 4 := by
    intro q hq
    by_cases hm : q.1 ^ 2 < 1 / 400 ∧ q.2 ∈ Icc (-11 / 10 : ℝ) (7 / 10)
    · have hb := bandShift_snd_mem contDiff_profiles.1 (fun t => (slope_profiles t).1) 0 hs
        (pushProfile_of_le (by norm_num) (by norm_num) le_rfl (by norm_num))
        (pushProfile_of_ge (by norm_num) (by norm_num) le_rfl (by norm_num)) hm.2
      show q.1 ^ 2 + _ ≤ _
      nlinarith [hb.1, hb.2, hm.1]
    · rwa [bandShift_of_far]
      by_contra! hn
      obtain ⟨hn₁, hn₂⟩ := hn
      refine hm ⟨by simpa using hn₁, ?_⟩
      refine ⟨le_of_not_gt fun hlt => hn₂ ?_, le_of_not_gt fun hlt => hn₂ ?_⟩
      · exact pushProfile_of_le (by norm_num) (by norm_num) hlt.le (by norm_num)
      · exact pushProfile_of_ge (by norm_num) (by norm_num) hlt.le (by norm_num)
  have h₂ := step (step h)
  rw [straighten, horizontalShift, verticalShift]
  set q := bandShift 0 liftProfile s (bandShift 0 liftProfile s p)
  rw [bandShift_of_far (a := -2) s (p := q) (.inl (by nlinarith [sq_nonneg q.2])),
    bandShift_of_far (a := -3) r (p := q.swap) (.inl (by
      simp only [Prod.fst_swap]; nlinarith [sq_nonneg q.1])), Prod.swap_swap]
  exact h₂

/-- Outside the ring the shifts stay outside. -/
lemma outer_straighten {s r : ℝ} {p : ℝ × ℝ} (h : 2 ≤ p.1 ^ 2 + p.2 ^ 2) :
    2 ≤ (straighten (s, r) p).1 ^ 2 + (straighten (s, r) p).2 ^ 2 := by
  have e : bandShift 0 liftProfile s p = p := by
    refine bandShift_of_far _ ?_
    by_contra! hn
    obtain ⟨hn₁, hn₂⟩ := hn
    rcases le_or_gt p.2 (-11 / 10) with hl | hl
    · exact hn₂ (pushProfile_of_le (by norm_num) (by norm_num) hl (by norm_num))
    rcases le_or_gt (7 / 10) p.2 with hu | hu
    · exact hn₂ (pushProfile_of_ge (by norm_num) (by norm_num) hu (by norm_num))
    simp only [sub_zero] at hn₁
    nlinarith
  rw [straighten, horizontalShift, verticalShift, e, e]
  set q := bandShift (-2) dropProfile s p with hq
  have hq₂ : 2 ≤ q.1 ^ 2 + q.2 ^ 2 := by
    rcases le_or_gt (1 / 400) ((p.1 + 2) ^ 2) with hf | hf
    · rwa [hq, bandShift_of_far s (.inl (by simpa using hf))]
    · show 2 ≤ p.1 ^ 2 + _
      nlinarith [sq_nonneg q.2]
  rcases le_or_gt (1 / 400) ((q.2 + 3) ^ 2) with hf | hf
  · rwa [bandShift_of_far (a := -3) r (p := q.swap) (.inl (by simpa using hf)), Prod.swap_swap]
  · show 2 ≤ _ + q.2 ^ 2
    nlinarith [sq_nonneg (bandShift (-3) slideProfile r q.swap).2]

/-- The marked plane seen from the centre of the band, straightened, as a map into the plane less
the points `0`, `(0, 1)` and `(0, -3)`. -/
def straightenMap (p : markedPlane) : polarPlane :=
  ⟨straighten (1, 1) ((p : ℝ × ℝ) - (1, 0)), by
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have inj := injective_straighten h1 h1
    obtain ⟨-, hp⟩ := mem_markedPlane.1 p.2
    refine mem_polarPlane.2 ⟨fun e => hp 1 ?_, fun e => hp 2 ?_, fun e => hp 0 ?_⟩
    · have := inj (e.trans (by rw [straighten_middle h1]; norm_num :
        ((0 : ℝ), (0 : ℝ)) = straighten (1, 1) (0, -1)))
      rw [sub_eq_iff_eq_add] at this
      rw [this]
      norm_num [puncture]
    · have := inj (e.trans (straighten_top _).symm)
      rw [sub_eq_iff_eq_add] at this
      rw [this]
      simp [puncture]
    · have := inj (e.trans (by
        rw [straighten_left, show (-1 : ℝ) - 2 * 1 = -3 by norm_num, narrowBand_self]; norm_num :
        ((0 : ℝ), (-3 : ℝ)) = straighten (1, 1) (-2, -1)))
      rw [sub_eq_iff_eq_add] at this
      rw [this]
      norm_num [puncture]⟩

lemma contMDiff_straightenMap :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ straightenMap :=
  (ContMDiff.subtypeVal_comp_iff polarPlane _).1
    (((contDiff_straighten_apply _).comp (contDiff_id.sub contDiff_const)).contMDiff.comp
      contMDiff_subtype_val)

lemma injective_straightenMap : Injective straightenMap := fun p q h => by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  exact Subtype.ext (sub_left_injective (injective_straighten h1 h1 (congrArg Subtype.val h)))

lemma isOrientationPreserving_straightenMap :
    IsOrientationPreserving Skein.FourPuncturedSphere.orientation
      (planeManifoldOrientation.restrict polarPlane) straightenMap := fun p => by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hg : ContDiff ℝ ∞ fun q : ℝ × ℝ => straighten (1, 1) (q - (1, 0)) :=
    (contDiff_straighten_apply _).comp (contDiff_id.sub contDiff_const)
  have hdet : PreservesOrientationAt planeManifoldOrientation planeManifoldOrientation
      (fun q : ℝ × ℝ => straighten (1, 1) (q - (1, 0))) p := by
    show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) _ (p : ℝ × ℝ)).toLinearMap
      planeOrientation planeOrientation
    rw [differential, mfderiv_eq_fderiv, fderiv_comp_sub]
    exact (preservesOrientation_self_iff_det_pos _ _).2 (det_fderiv_straighten_pos h1 h1 _)
  exact PreservesOrientationAt.of_comp_left (g := Subtype.val)
    (ManifoldOrientation.isOrientationPreserving_restrict _ _ _)
    (hdet.comp (ManifoldOrientation.isOrientationPreserving_restrict planeManifoldOrientation
      markedPlane p) (hg.contMDiff.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    (contMDiff_straightenMap.mdifferentiableAt (by simp))

/-- A full twist about the centre commutes with the shifts. -/
theorem straighten_twistFun {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (m : ℤ) (p : ℝ × ℝ) :
    straighten (s, r) (twistFun (0, 0) (2 * m) p) =
      twistFun (0, 0) (2 * m) (straighten (s, r) p) := by
  have hin : ∀ {q : ℝ × ℝ}, q.1 ^ 2 + q.2 ^ 2 ≤ 5 / 4 → twistFun (0, 0) (2 * m) q = q := by
    intro q hq
    have : twistCutoff (q.1 ^ 2 + q.2 ^ 2) = 1 :=
      smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)
    have e : ((2 * m : ℤ) : ℝ) * π = m * (2 * π) := by push_cast; ring
    simp only [twistFun, sub_zero, this, mul_one, e, zero_add]
    rw [cos_int_mul_two_pi, show sin ((m : ℝ) * (2 * π)) = 0 by
      rw [show (m : ℝ) * (2 * π) = ((2 * m : ℤ) : ℝ) * π by push_cast; ring, sin_int_mul_pi]]
    simp
  have hout : ∀ {q : ℝ × ℝ}, 2 ≤ q.1 ^ 2 + q.2 ^ 2 → twistFun (0, 0) (2 * m) q = q := fun hq =>
    Canon.PlatModel.planeTwist_of_two_le (c := ((0 : ℝ), (0 : ℝ))) (2 * m) (by simpa using hq)
  rcases le_or_gt (5 / 4) (p.1 ^ 2 + p.2 ^ 2) with h₀ | h₀
  · rcases le_or_gt (p.1 ^ 2 + p.2 ^ 2) 2 with h₁ | h₁
    · have e := Canon.PlatModel.twistFun_radius ((0 : ℝ), (0 : ℝ)) (2 * m) p
      simp only [sub_zero] at e
      rw [straighten_of_ring _ h₀ h₁, straighten_of_ring _ (e.symm ▸ h₀) (e.symm ▸ h₁)]
    · rw [hout h₁.le]
      exact (hout (outer_straighten h₁.le)).symm
  · rw [hin h₀.le]
    exact (hin (inner_straighten hs h₀.le)).symm

/-- The angles after a full twist about the origin. -/
theorem polarTorus_twistFun (m : ℤ) {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    polarTorus (twistFun (0, 0) (2 * m) p) =
      levelPoint ((polarAngles p).1 - m * twistCutoff (p.1 ^ 2 + p.2 ^ 2), (polarAngles p).2) := by
  set c := twistCutoff (p.1 ^ 2 + p.2 ^ 2) with hc
  set a := ((2 * m : ℤ) : ℝ) * π * c with ha
  have e : Complex.equivRealProdCLM.symm (twistFun (0, 0) (2 * m) p) =
      Complex.exp (a * Complex.I) * Complex.equivRealProdCLM.symm p := by
    apply Complex.ext <;> simp [twistFun, ← hc, ha, Complex.exp_re, Complex.exp_im]
    ring
  obtain ⟨k, hk⟩ : ∃ k : ℤ,
      Complex.arg (Complex.equivRealProdCLM.symm (twistFun (0, 0) (2 * m) p)) =
      a + Complex.arg (Complex.equivRealProdCLM.symm p) + k * (2 * π) := by
    have h := Complex.arg_mul_coe_angle (Complex.exp_ne_zero (a * Complex.I)) (symm_ne_zero hp)
    rw [← e, Complex.arg_exp, show ((a : ℂ) * Complex.I).im = a by simp, Real.Angle.coe_toIocMod,
      ← Real.Angle.coe_add] at h
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
    exact ⟨k, by linarith⟩
  refine levelPoint_eq_iff.2 ⟨-k, 0, Prod.ext ?_ ?_⟩
  · simp only [polarAngles, hk, ha, Prod.fst_add]
    push_cast
    field_simp
    ring
  · have := Canon.PlatModel.twistFun_radius ((0 : ℝ), (0 : ℝ)) (2 * m) p
    simp only [sub_zero] at this
    simp [polarAngles, this]

end Canon.PretzelTwoThree

end
