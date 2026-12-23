/-
The flat edge in a configuration as the kernel of a pair.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.ReflectedEdge
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.StratumParts

/-!
# Flat edges as kernels on pairs

The factor of a flat edge, on the space of pairs given by difference and height of the second
point, is odd under the reflections of horizontal axes.  In a configuration whose two points have
collapsed on the seam the flat edge of the image form is the pull-back of this kernel by the
motions of the normal vectors and a shear, both horizontal.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.pairFst`, `pairSnd`: the points of a pair.
* `QuantisationTheory.BVBFV.ClusterLimit.baseMotion`, `baseShear`: motions and shear of a pair.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.isReflectionOdd_flatFactor`
* `QuantisationTheory.BVBFV.ClusterLimit.IsSeamChart.isPairPart_flatEdge`
* `QuantisationTheory.BVBFV.ClusterLimit.IsSeamChart.normalMotion_horizontal`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter AngularForm
open scoped Manifold ContDiff Topology RealInnerProductSpace
open BVBFV
open QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n N : ℕ}

/-- The first point of a pair, the seam being spanned with `e`. -/
def pairFst (e : Coord (n + 2)) : PairSpace n →L[ℝ] Coord (n + 2) :=
  ContinuousLinearMap.fst ℝ (Coord (n + 2)) ℝ +
    (ContinuousLinearMap.snd ℝ (Coord (n + 2)) ℝ).smulRight e

/-- The second point of a pair. -/
def pairSnd (e : Coord (n + 2)) : PairSpace n →L[ℝ] Coord (n + 2) :=
  (ContinuousLinearMap.snd ℝ (Coord (n + 2)) ℝ).smulRight e

theorem pairFst_sub_pairSnd (e : Coord (n + 2)) (p : PairSpace n) :
    pairFst e p - pairSnd e p = p.1 := by
  simp [pairFst, pairSnd]

/-- **The factor of a flat edge is odd.**  The height `lf` of the factor vanishes on the
horizontal vectors. -/
theorem isReflectionOdd_flatFactor {g : Coord N → ℝ}
    (hrad : ∀ u v : Coord N, ‖u‖ = ‖v‖ → g u = g v) {A G' : Coord (n + 2) →L[ℝ] Coord N}
    (hA : A ∈ immersive) {ν : Coord N} {l lf : Coord (n + 2) →L[ℝ] ℝ}
    (hsplit : ∀ x, A x = G' x + lf x • ν) (hνA : ∀ x, ⟪ν, A x⟫ = lf x)
    (hker : ∀ x, l x = 0 → lf x = 0) (e : Coord (n + 2)) (c : ℝ) :
    IsReflectionOdd A l (flatFactor g A lf G' ν c (pairFst e) (pairSnd e)) := by
  intro a hal ha p
  obtain ⟨O, R, hO, hR, hOO, hRR, hleft, hnormal, hnorm, hOA, hdet⟩ :=
    exists_axis_reflection hA ha
  obtain rfl : R = axisReflection A a :=
    ContinuousLinearMap.ext fun x => by rw [hR, axisReflection_apply]
  have hν : O ν = ν := by
    rw [hO, real_inner_comm, hνA, hker a hal]
    simp
  have hRl : ∀ x, lf (axisReflection A a x) = lf x := fun x => by simp [hR, hker a hal]
  have hG : ∀ x, O (G' x) = G' (axisReflection A a x) := fun x => by
    have h1 := hOA x
    rw [hsplit, hsplit, map_add, map_smul, hν, hRl] at h1
    exact add_right_cancel h1
  refine (flatFactor_reflect (pa := pairFst e) (pb := pairSnd e)
    (T := (axisReflection A a).prodMap (ContinuousLinearMap.id ℝ ℝ)) hOO hRR hleft hnormal
    (fun u => hrad _ _ (hnorm u)) hG hν c ?_ ?_ ?_ p).trans ?_
  · intro q
    simp [pairFst_sub_pairSnd]
  · intro q
    simp [pairFst, hRl]
  · intro q
    simp [pairSnd]
  · rw [hdet, neg_smul, one_smul]

section Part

variable {G : Coord (n + 2) → Coord N} {ν : Coord N} {l : Coord (n + 2) →L[ℝ] ℝ}
  {U : Set (Coord (n + 2))} (hF : IsSeamChart G ν l U)
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The motions of the normal vectors along the seam point `pv` of a pair, at `w`. -/
def baseMotion (U : Set (Coord (n + 2)))
    (A : Coord (n + 2) → Coord (n + 2) →L[ℝ] Coord N) (w : Coord (n + 2))
    (R : Z →L[ℝ] Z) (pv : Z →L[ℝ] Coord (n + 2)) : Z →L[ℝ] NormalMotions n N :=
  (normalMotion U A w).comp (pv.comp (ContinuousLinearMap.id ℝ Z - R))

/-- The shear of a pair along the seam point `pv`, at `w`. -/
def baseShear (A : Coord (n + 2) → Coord (n + 2) →L[ℝ] Coord N) (G : Coord (n + 2) → Coord N)
    (w : Coord (n + 2)) (R : Z →L[ℝ] Z) (pv : Z →L[ℝ] Coord (n + 2)) :
    Coord (n + 2) →L[ℝ] Z →L[ℝ] Coord (n + 2) :=
  ((ContinuousLinearMap.compL ℝ Z (Coord (n + 2)) (Coord (n + 2))).flip
    (pv.comp (ContinuousLinearMap.id ℝ Z - R))).comp (seamShear A G w)

include hF in
/-- **Motions of the normal vectors are horizontal**, the normal being a constant tangent
vector. -/
theorem IsSeamChart.normalMotion_horizontal {w : Coord (n + 2)} (hw : w ∈ U)
    (d : Coord (n + 2)) (x : Coord N) : l (normalMotion U (seamDeriv G ν l) w d x) = 0 := by
  set A := seamDeriv G ν l
  have hn : U ∈ 𝓝 w := hF.isOpen.mem_nhds hw
  have hA := hF.immersive w hw
  have hfix : ∀ z ∈ U, rangeProj (A z) ν = ν := fun z hz => by
    simpa using hF.rangeProj_velocity hz 0 1
  have hsym : ∀ z ∈ U, ∀ y, ⟪ν, rangeProj (A z) y⟫ = ⟪ν, y⟫ := fun z hz y => by
    have h := inner_sub_rangeProj (hF.immersive z hz) y (leftInv (A z) ν)
    rw [← rangeProj_apply, hfix z hz, inner_sub_left, sub_eq_zero] at h
    rw [real_inner_comm, ← h, real_inner_comm]
  have hd : HasFDerivAt (fun z => rangeProj (A z))
      (fderivWithin ℝ (fun z => rangeProj (A z)) U w) w := by
    rw [fderivWithin_of_isOpen hF.isOpen hw]
    exact (((contDiffOn_rangeProj.comp hF.contDiffOn_seamDeriv hF.immersive).contDiffAt
      hn).differentiableAt (by simp)).hasFDerivAt
  set L : (Coord N →L[ℝ] Coord N) →L[ℝ] ℝ :=
    (innerSL ℝ ν).comp (ContinuousLinearMap.apply ℝ (Coord N) x)
  have h1 : HasFDerivAt (fun z => ⟪ν, rangeProj (A z) x⟫)
      (L.comp (fderivWithin ℝ (fun z => rangeProj (A z)) U w)) w :=
    L.hasFDerivAt.comp w hd
  have h2 : HasFDerivAt (fun z => ⟪ν, rangeProj (A z) x⟫) (0 : Coord (n + 2) →L[ℝ] ℝ) w :=
    (hasFDerivAt_const ⟪ν, x⟫ w).congr_of_eventuallyEq
      (eventually_of_mem hn fun z hz => hsym z hz x)
  show l (leftInv (A w) (fderivWithin ℝ (fun z => rangeProj (A z)) U w d x)) = 0
  rw [← hF.inner_seamDeriv hw, ← rangeProj_apply, hsym w hw]
  exact DFunLike.congr_fun (h1.unique h2) d

variable {g : Coord N → ℝ} {ε : ℝ} (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε)
  (c : Coord (n + 2) → ℝ)

include hF hg hε in
/-- **The flat edge of a collapsed pair is the kernel** of the difference and the height of the
second point, after motions and shear. -/
theorem IsSeamChart.isPairPart_flatEdge {e : Coord (n + 2)} (he : l e = 1) {R : Z →L[ℝ] Z}
    {x : Z} {pu pv : Z →L[ℝ] Coord (n + 2)} {w : Coord (n + 2)} (hw : w ∈ U)
    {f : Z → (Z × ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ}
    (hf : ∀ y, R y = y → ∀ u : Fin (n + 1) → Z, f (x + y) (fun i => (u i, 0)) =
      flatEdge (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G)) l ν (fieldPolar g U c (seamDeriv G ν l))
        w (pu y) (pv y) 1
        fun i => (pv (u i - R (u i)), pu (R (u i)), pv (R (u i)), 0)) :
    IsPairPart R x ((pu - pv).prod (l.comp pv)) (baseMotion U (seamDeriv G ν l) w R pv)
      (baseShear (seamDeriv G ν l) G w R pv)
      (flatFactor g (seamDeriv G ν l w) l (fderiv ℝ G w) ν (c w) (pairFst e) (pairSnd e)) f := by
  refine ⟨rfl, fun y hy u => ?_⟩
  rw [hf y hy u, hF.flatEdge_eq hg hε c hw one_pos]
  set q := ((pu - pv).prod (l.comp pv)) y with hq
  have hfst : pairFst e q - pairSnd e q = pu y - pv y := pairFst_sub_pairSnd e q
  have hheight : edgeHeight l (pairFst e q) (pairSnd e q) 1 = edgeHeight l (pu y) (pv y) 1 := by
    simp [hq, pairFst, pairSnd, edgeHeight, he]
  simp only [flatFactor, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul, hfst, hheight]
  refine congrArg (c w * ·) (congrArg _ (funext fun i => Prod.ext rfl ?_))
  have hS := fun d b => (hF.seamShear_apply hw d b).1
  simp [hq, pairFst, pairSnd, flatVelocity_apply, heightVelocity_apply, baseShear, he, hS]
  module

end Part

end QuantisationTheory.BVBFV.ClusterLimit

end
