/-
The two routes around the corner of a seam.
-/
import Canon.Lemmas.Manifold.PullbackCongr
import Canon.Lemmas.Manifold3.KKT.Universality.Extension.FormCalculus
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.CornerPoint
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.TimeIntegral

/-!
# The routes around a corner

At a width `w` the heights `(a, b)` go to `(-g₁, g₂)`, the squashed heights with offset one of
`-a` and `b`, in two routes of two stages each.  Moving `b` first avoids the corner where
`w < |a|`, moving `a` first where `w < |b|`.  The integrals of a closed form along either route
are primitives of its change, and their difference, the loop, vanishes unless both heights are on
the wrong side.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.cornerHeights`: the end of both routes.
* `QuantisationTheory.BVBFV.SeamRegularisation.routeSecondFirst`,
  `QuantisationTheory.BVBFV.SeamRegularisation.routeFirstSecond`: the integrals along the routes.
* `QuantisationTheory.BVBFV.SeamRegularisation.loopIntegral`: their difference.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.routeSecondFirst_properties`,
  `QuantisationTheory.BVBFV.SeamRegularisation.routeFirstSecond_properties`
* `QuantisationTheory.BVBFV.SeamRegularisation.loopIntegral_eq_zero`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

/-- The new first height. -/
def pushedFirst (h : ℝ × ℝ × ℝ) : ℝ :=
  -squashHeight h.2.2 (-h.1) 1

/-- The new second height. -/
def pushedSecond (h : ℝ × ℝ × ℝ) : ℝ :=
  squashHeight h.2.2 h.2.1 1

/-- Both heights pushed to their sides. -/
def cornerHeights (h : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (pushedFirst h, pushedSecond h, h.2.2)

/-- The first height pushed. -/
def setFirst (h : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (pushedFirst h, h.2)

/-- The second height pushed. -/
def setSecond (h : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (h.1, pushedSecond h, h.2.2)

/-- The stage moving the first height. -/
def moveFirst (x : (ℝ × ℝ × ℝ) × ℝ) : ℝ × ℝ × ℝ :=
  (x.1.1 + (pushedFirst x.1 - x.1.1) * Real.smoothTransition x.2, x.1.2)

/-- The stage moving the second height. -/
def moveSecond (x : (ℝ × ℝ × ℝ) × ℝ) : ℝ × ℝ × ℝ :=
  (x.1.1, x.1.2.1 + (pushedSecond x.1 - x.1.2.1) * Real.smoothTransition x.2, x.1.2.2)

variable {δ : ℝ} {h : ℝ × ℝ × ℝ}

/-- The pushed heights stay in the collar, two widths from the seam. -/
theorem pushed_mem (hh : h ∈ heightDomain δ) :
    |pushedFirst h| < δ ∧ h.2.2 < |pushedFirst h| ∧ |pushedSecond h| < δ ∧
      h.2.2 < |pushedSecond h| := by
  obtain ⟨h1, h2, h3, h4⟩ := hh
  have e1 := two_mul_le_squashHeight h3 (-h.1)
  have e2 := two_mul_le_squashHeight h3 h.2.1
  have f1 := squashHeight_one_lt h3 (by linarith) (show |-h.1| < δ by rwa [abs_neg])
  have f2 := squashHeight_one_lt h3 (by linarith) h2
  rw [pushedFirst, pushedSecond, abs_neg, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  exact ⟨f1, by linarith, f2, by linarith⟩

theorem setFirst_mem (hh : h ∈ heightDomain δ) : setFirst h ∈ heightDomain δ :=
  ⟨(pushed_mem hh).1, hh.2⟩

theorem setSecond_mem (hh : h ∈ heightDomain δ) : setSecond h ∈ heightDomain δ :=
  ⟨hh.1, (pushed_mem hh).2.2.1, hh.2.2⟩

theorem cornerHeights_mem (hh : h ∈ heightDomain δ) : cornerHeights h ∈ heightDomain δ :=
  ⟨(pushed_mem hh).1, (pushed_mem hh).2.2.1, hh.2.2⟩

/-- A height moved part of the way stays in the collar. -/
theorem abs_move_lt {a a' : ℝ} (ha : |a| < δ) (ha' : |a'| < δ) (τ : ℝ) :
    |a + (a' - a) * Real.smoothTransition τ| < δ := by
  have h1 := convex_Ioo (-δ) δ (abs_lt.1 ha) (abs_lt.1 ha')
    (sub_nonneg.2 (Real.smoothTransition.le_one τ)) (Real.smoothTransition.nonneg τ)
    (sub_add_cancel 1 _)
  simp only [smul_eq_mul] at h1
  exact abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩

theorem moveFirst_mem (hh : h ∈ heightDomain δ) (τ : ℝ) : moveFirst (h, τ) ∈ heightDomain δ :=
  ⟨abs_move_lt hh.1 (pushed_mem hh).1 τ, hh.2⟩

theorem moveSecond_mem (hh : h ∈ heightDomain δ) (τ : ℝ) : moveSecond (h, τ) ∈ heightDomain δ :=
  ⟨hh.1, abs_move_lt hh.2.1 (pushed_mem hh).2.2.1 τ, hh.2.2⟩

theorem contDiffAt_pushedFirst (hh : 0 < h.2.2) : ContDiffAt ℝ ∞ pushedFirst h :=
  ((isFlat_squashHeight.1.contDiffAt ((isOpen_lt continuous_const continuous_fst).mem_nhds
    (show (h.2.2, -h.1, (1 : ℝ)) ∈ {p : ℝ × ℝ × ℝ | 0 < p.1} from hh))).comp h
      (f := fun y : ℝ × ℝ × ℝ => (y.2.2, -y.1, (1 : ℝ)))
      (contDiffAt_snd.snd.prodMk (contDiffAt_fst.neg.prodMk contDiffAt_const))).neg

theorem contDiffAt_pushedSecond (hh : 0 < h.2.2) : ContDiffAt ℝ ∞ pushedSecond h :=
  (isFlat_squashHeight.1.contDiffAt ((isOpen_lt continuous_const continuous_fst).mem_nhds
    (show (h.2.2, h.2.1, (1 : ℝ)) ∈ {p : ℝ × ℝ × ℝ | 0 < p.1} from hh))).comp h
      (f := fun y : ℝ × ℝ × ℝ => (y.2.2, y.2.1, (1 : ℝ)))
      (contDiffAt_snd.snd.prodMk (contDiffAt_snd.fst.prodMk contDiffAt_const))

theorem contDiffAt_setFirst (hh : 0 < h.2.2) : ContDiffAt ℝ ∞ setFirst h :=
  (contDiffAt_pushedFirst hh).prodMk contDiffAt_snd

theorem contDiffAt_setSecond (hh : 0 < h.2.2) : ContDiffAt ℝ ∞ setSecond h :=
  contDiffAt_fst.prodMk ((contDiffAt_pushedSecond hh).prodMk contDiffAt_snd.snd)

theorem contDiffAt_cornerHeights (hh : 0 < h.2.2) : ContDiffAt ℝ ∞ cornerHeights h :=
  (contDiffAt_pushedFirst hh).prodMk ((contDiffAt_pushedSecond hh).prodMk contDiffAt_snd.snd)

theorem contDiffAt_moveFirst (hh : 0 < h.2.2) (τ : ℝ) : ContDiffAt ℝ ∞ moveFirst (h, τ) :=
  (contDiffAt_fst.fst.add ((((contDiffAt_pushedFirst hh).comp (h, τ) contDiffAt_fst).sub
    contDiffAt_fst.fst).mul ((Real.smoothTransition.contDiff.contDiffAt).comp (h, τ)
      contDiffAt_snd))).prodMk contDiffAt_fst.snd

theorem contDiffAt_moveSecond (hh : 0 < h.2.2) (τ : ℝ) : ContDiffAt ℝ ∞ moveSecond (h, τ) :=
  contDiffAt_fst.fst.prodMk ((contDiffAt_fst.snd.fst.add
    ((((contDiffAt_pushedSecond hh).comp (h, τ) contDiffAt_fst).sub contDiffAt_fst.snd.fst).mul
      ((Real.smoothTransition.contDiff.contDiffAt).comp (h, τ) contDiffAt_snd))).prodMk
        contDiffAt_fst.snd.snd)

/-- Where the first height is at least four widths below the seam it is not pushed. -/
theorem pushedFirst_of_le (hw : 0 < h.2.2) (ha : h.1 ≤ -(4 * h.2.2)) : pushedFirst h = h.1 := by
  rw [pushedFirst, squashHeight_of_le hw (by linarith), neg_neg]

/-- Where the second height is at least four widths above the seam it is not pushed. -/
theorem pushedSecond_of_le (hw : 0 < h.2.2) (hb : 4 * h.2.2 ≤ h.2.1) :
    pushedSecond h = h.2.1 :=
  squashHeight_of_le hw hb 1

variable {k q : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  [IsManifold (𝓡 k) ∞ S]
  {Φ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (q + 1)]→L[ℝ] ℝ}

/-- The form is smooth and closed off the corner. -/
def IsClosedOffCorner (δ : ℝ) (Φ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (q + 1)]→L[ℝ] ℝ) : Prop :=
  IsSmoothFormOn (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (offCorner S δ) Φ ∧
    ∀ z ∈ offCorner S δ, Manifold.extDeriv (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) Φ z = 0

/-- A map of heights and times, with the seam points as parameters. -/
def liftHeights (f : (ℝ × ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ) (z : ((S × S) × (ℝ × ℝ × ℝ)) × ℝ) :
    (S × S) × (ℝ × ℝ × ℝ) :=
  (z.1.1, f (z.1.2, z.2))

/-- The integral over one stage. -/
def stageIntegral (Φ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (q + 1)]→L[ℝ] ℝ)
    (f : (ℝ × ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ) : (z : (S × S) × (ℝ × ℝ × ℝ)) →
      TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin q]→L[ℝ] ℝ :=
  timeIntegral (Manifold.pullback ((((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)).prod 𝓘(ℝ))
    (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (liftHeights f) Φ) 0 1

/-- The integral along the route moving the second height first. -/
def routeSecondFirst (Φ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (q + 1)]→L[ℝ] ℝ) :
    (z : (S × S) × (ℝ × ℝ × ℝ)) →
      TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin q]→L[ℝ] ℝ :=
  stageIntegral Φ moveSecond + stageIntegral Φ fun x => moveFirst (setSecond x.1, x.2)

/-- The integral along the route moving the first height first. -/
def routeFirstSecond (Φ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (q + 1)]→L[ℝ] ℝ) :
    (z : (S × S) × (ℝ × ℝ × ℝ)) →
      TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin q]→L[ℝ] ℝ :=
  stageIntegral Φ moveFirst + stageIntegral Φ fun x => moveSecond (setFirst x.1, x.2)

/-- The integral around the loop. -/
def loopIntegral (Φ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (q + 1)]→L[ℝ] ℝ) :
    (z : (S × S) × (ℝ × ℝ × ℝ)) →
      TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin q]→L[ℝ] ℝ :=
  routeSecondFirst Φ - routeFirstSecond Φ

/-- The form pulled back to the end of both routes. -/
def cornerEnd (Φ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (q + 1)]→L[ℝ] ℝ) :
    (z : (S × S) × (ℝ × ℝ × ℝ)) →
      TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (q + 1)]→L[ℝ] ℝ :=
  Manifold.pullback _ _ (Prod.map id cornerHeights) Φ

omit [ChartedSpace (EuclideanSpace ℝ (Fin k)) S] [IsManifold (𝓡 k) ∞ S] in
theorem isOpen_aboveWidth [T2Space S] (δ : ℝ) :
    IsOpen {z : (S × S) × (ℝ × ℝ × ℝ) | z.2 ∈ heightDomain δ ∧ z.2.2.2 < |z.2.1|} ∧
      IsOpen {z : (S × S) × (ℝ × ℝ × ℝ) | z.2 ∈ heightDomain δ ∧ z.2.2.2 < |z.2.2.1|} :=
  ⟨((isOpen_heightDomain δ).preimage continuous_snd).inter
    (isOpen_lt ((continuous_snd.comp continuous_snd).comp continuous_snd)
      (continuous_fst.comp continuous_snd).abs),
  ((isOpen_heightDomain δ).preimage continuous_snd).inter
    (isOpen_lt ((continuous_snd.comp continuous_snd).comp continuous_snd)
      ((continuous_fst.comp continuous_snd).comp continuous_snd).abs)⟩

omit [IsManifold (𝓡 k) ∞ S] in
/-- A lifted map is smooth where the map is. -/
theorem contMDiffAt_liftHeights {f : (ℝ × ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ}
    {z : ((S × S) × (ℝ × ℝ × ℝ)) × ℝ} (hf : ContDiffAt ℝ ∞ f (z.1.2, z.2)) :
    ContMDiffAt ((((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)).prod 𝓘(ℝ))
      (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) ∞ (liftHeights f) z :=
  (contMDiffAt_fst.comp z contMDiffAt_fst).prodMk
    (hf.contMDiffAt.comp z ((contMDiffAt_snd.comp z contMDiffAt_fst).prodMk_space contMDiffAt_snd))

omit [IsManifold (𝓡 k) ∞ S] in
/-- A stage is constant in time near heights where the moved height is not pushed. -/
theorem stageIntegral_eq_zero {f : (ℝ × ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ} {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) {z : (S × S) × (ℝ × ℝ × ℝ)} (hz : z.2 ∈ U)
    (hg : ContDiffAt ℝ ∞ g z.2) (hfg : ∀ y ∈ U, ∀ τ, f (y, τ) = g y) :
    stageIntegral Φ f z = 0 := by
  refine timeIntegral_eq_zero_of_insertion fun τ _ => ?_
  have heq : liftHeights (S := S) f =ᶠ[𝓝 (z, τ)] fun y => Prod.map id g y.1 := by
    filter_upwards [(hU.preimage (continuous_snd.comp continuous_fst)).mem_nhds
      (show (z, τ).1.2 ∈ U from hz)] with y hy
    exact Prod.ext rfl (hfg _ hy _)
  have hgm : MDifferentiableAt (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (Prod.map id g) z :=
    (contMDiffAt_fst.prodMk (hg.contMDiffAt.comp z contMDiffAt_snd) :
      ContMDiffAt _ _ ∞ _ z).mdifferentiableAt
      (by simp)
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (timeInsertion_apply _ v).trans ?_
  show Manifold.pullback _ _ (liftHeights f) Φ (z, τ) _ = 0
  rw [Manifold.pullback_eq_of_eventuallyEq Φ heq]
  refine (Manifold.pullback_apply _ _ _ _).trans (ContinuousAlternatingMap.map_coord_zero _ 0 ?_)
  show mfderiv _ (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
    (fun y : ((S × S) × (ℝ × ℝ × ℝ)) × ℝ => Prod.map id g y.1) (z, τ)
    ((0, 1) : ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ × ℝ)) × ℝ) = 0
  refine (mfderiv_comp_apply (g := Prod.map id g) (f := Prod.fst) (z, τ) hgm
    mdifferentiableAt_fst _).trans ?_
  refine (congrArg _ ?_).trans (map_zero _)
  rw [mfderiv_fst]
  rfl

omit [IsManifold (𝓡 k) ∞ S] in
/-- A stage depends on the moving map only near the line of the heights. -/
theorem stageIntegral_congr {f f' : (ℝ × ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (hU : IsOpen U) {z : (S × S) × (ℝ × ℝ × ℝ)} (hz : z.2 ∈ U)
    (hff : ∀ y ∈ U, ∀ τ, f (y, τ) = f' (y, τ)) :
    stageIntegral Φ f z = stageIntegral Φ f' z :=
  timeIntegral_congr fun τ _ => Manifold.pullback_eq_of_eventuallyEq Φ <| by
    filter_upwards [(hU.preimage (continuous_snd.comp continuous_fst)).mem_nhds
      (show (z, τ).1.2 ∈ U from hz)] with y hy
    exact Prod.ext rfl (hff _ hy _)

variable [T2Space S]

omit [T2Space S] in
/-- **One stage** is a primitive of the change, along it, of a form closed where it passes. -/
theorem stageIntegral_properties {W : Set ((S × S) × (ℝ × ℝ × ℝ))}
    (hΦ : IsSmoothFormOn (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) W Φ ∧
      ∀ z ∈ W, Manifold.extDeriv (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) Φ z = 0)
    {f : (ℝ × ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ} {U : Set ((S × S) × (ℝ × ℝ × ℝ))} (hU : IsOpen U)
    (hf : ∀ z ∈ U, ∀ τ, ContDiffAt ℝ ∞ f (z.2, τ))
    (hmap : ∀ z ∈ U, ∀ τ, (z.1, f (z.2, τ)) ∈ W) :
    IsSmoothFormOn (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) U (stageIntegral Φ f) ∧
      ∀ z ∈ U, Manifold.extDeriv (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
          (stageIntegral Φ f) z =
        Manifold.pullback _ _ (Prod.map id fun y => f (y, 1)) Φ z -
          Manifold.pullback _ _ (Prod.map id fun y => f (y, 0)) Φ z := by
  set σ := Manifold.pullback ((((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)).prod 𝓘(ℝ)) (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (liftHeights f) Φ
  have hUi : ∀ x ∈ U, (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)).IsInteriorPoint x := fun x _ => BoundarylessManifold.isInteriorPoint
  have hopen : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
  have hlift : ∀ x ∈ U ×ˢ (univ : Set ℝ), ContMDiffAt ((((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)).prod 𝓘(ℝ)) (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) ∞ (liftHeights f) x :=
    fun x hx => contMDiffAt_liftHeights (hf _ hx.1 _)
  have hmaps : MapsTo (liftHeights f) (U ×ˢ univ) W := fun x hx => hmap _ hx.1 _
  have hσ : IsSmoothFormOn ((((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)).prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) σ :=
    hΦ.1.pullback hopen hlift hmaps
  refine ⟨isSmoothFormOn_timeIntegral hU hUi hσ 0 1, fun z hz => ?_⟩
  have h1 := extDeriv_timeIntegral_add hU hUi hσ (a := 0) (b := 1) hz
  have h2 : timeIntegral (Manifold.extDeriv ((((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)).prod 𝓘(ℝ)) σ) 0 1 z = 0 :=
    timeIntegral_eq_zero fun τ _ => by
      rw [hΦ.1.extDeriv_pullback hopen hlift hmaps ⟨hz, trivial⟩]
      exact ContinuousAlternatingMap.ext fun v => by
        rw [Manifold.pullback_apply, hΦ.2 (liftHeights f (z, τ)) (hmap _ hz τ)]
        rfl
  rw [h2, add_zero] at h1
  have hslice : ∀ τ : ℝ, Manifold.pullback (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) ((((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)).prod 𝓘(ℝ)) (fun y => (y, τ)) σ z =
      Manifold.pullback (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (Prod.map id fun y => f (y, τ)) Φ z := fun τ =>
    pullback_pullback_at (g := fun y : (S × S) × (ℝ × ℝ × ℝ) => (y, τ))
      ((hlift (z, τ) ⟨hz, trivial⟩).mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const) Φ
  rw [← hslice, ← hslice]
  exact h1

omit [T2Space S] in
/-- The form at the end of both routes is smooth and closed at all heights. -/
theorem cornerEnd_properties (hΦ : IsClosedOffCorner δ Φ) :
    IsSmoothFormOn (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
        {z : (S × S) × (ℝ × ℝ × ℝ) | z.2 ∈ heightDomain δ} (cornerEnd Φ) ∧
      ∀ z : (S × S) × (ℝ × ℝ × ℝ), z.2 ∈ heightDomain δ →
        Manifold.extDeriv (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (cornerEnd Φ) z = 0 := by
  have hopen : IsOpen {z : (S × S) × (ℝ × ℝ × ℝ) | z.2 ∈ heightDomain δ} :=
    (isOpen_heightDomain δ).preimage continuous_snd
  have hmaps : MapsTo (Prod.map id cornerHeights) {z : (S × S) × (ℝ × ℝ × ℝ) | z.2 ∈ heightDomain δ}
      (offCorner S δ) := fun z hz => ⟨cornerHeights_mem hz, Or.inr (Or.inl (pushed_mem hz).2.1)⟩
  have hsm : ∀ z ∈ {z : (S × S) × (ℝ × ℝ × ℝ) | z.2 ∈ heightDomain δ},
      ContMDiffAt (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) ∞ (Prod.map id cornerHeights) z := fun z hz =>
    contMDiffAt_fst.prodMk ((contDiffAt_cornerHeights hz.2.2.1).contMDiffAt.comp z contMDiffAt_snd)
  refine ⟨hΦ.1.pullback hopen hsm hmaps, fun z hz => ?_⟩
  rw [cornerEnd, hΦ.1.extDeriv_pullback hopen hsm hmaps hz]
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Manifold.pullback_apply, hΦ.2 _ (hmaps hz)]
  rfl

omit [T2Space S] in
/-- At time zero a stage is at its start, at time one at its end. -/
theorem stage_ends (h : ℝ × ℝ × ℝ) :
    moveFirst (h, 0) = h ∧ moveSecond (h, 0) = h ∧ moveFirst (h, 1) = setFirst h ∧
      moveSecond (h, 1) = setSecond h := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [moveFirst, moveSecond, setFirst, setSecond]

/-- **Moving the second height first** gives a primitive where the first exceeds the width. -/
theorem routeSecondFirst_properties (hΦ : IsClosedOffCorner δ Φ) :
    IsSmoothFormOn (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
        {z : (S × S) × (ℝ × ℝ × ℝ) | z.2 ∈ heightDomain δ ∧ z.2.2.2 < |z.2.1|}
        (routeSecondFirst Φ) ∧
      ∀ z : (S × S) × (ℝ × ℝ × ℝ), z.2 ∈ heightDomain δ → z.2.2.2 < |z.2.1| →
        Manifold.extDeriv (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (routeSecondFirst Φ) z =
          cornerEnd Φ z - Φ z := by
  have hU := (isOpen_aboveWidth (S := S) δ).1
  obtain ⟨hs₁, hd₁⟩ := stageIntegral_properties hΦ hU (f := moveSecond)
    (fun z hz τ => contDiffAt_moveSecond hz.1.2.2.1 τ)
    fun z hz τ => ⟨moveSecond_mem hz.1 τ, Or.inr (Or.inl hz.2)⟩
  obtain ⟨hs₂, hd₂⟩ := stageIntegral_properties hΦ hU
    (f := fun x => moveFirst (setSecond x.1, x.2))
    (fun z hz τ => (contDiffAt_moveFirst (h := setSecond z.2) hz.1.2.2.1 τ).comp (z.2, τ)
      (f := fun x : (ℝ × ℝ × ℝ) × ℝ => (setSecond x.1, x.2))
      (((contDiffAt_setSecond hz.1.2.2.1).comp (z.2, τ) contDiffAt_fst).prodMk contDiffAt_snd))
    fun z hz τ => ⟨moveFirst_mem (setSecond_mem hz.1) τ, Or.inr (Or.inr (pushed_mem hz.1).2.2.2)⟩
  refine ⟨hs₁.add hs₂, fun z hz hlt => ?_⟩
  rw [routeSecondFirst, hs₁.extDeriv_add hs₂ ⟨hz, hlt⟩, hd₁ z ⟨hz, hlt⟩, hd₂ z ⟨hz, hlt⟩]
  have e0 : (fun y : ℝ × ℝ × ℝ => moveSecond (y, 0)) = id := funext fun y => (stage_ends y).2.1
  have e1 : (fun y : ℝ × ℝ × ℝ => moveSecond (y, 1)) = setSecond :=
    funext fun y => (stage_ends y).2.2.2
  have e2 : (fun y : ℝ × ℝ × ℝ => moveFirst (setSecond y, 0)) = setSecond :=
    funext fun y => (stage_ends _).1
  have e3 : (fun y : ℝ × ℝ × ℝ => moveFirst (setSecond y, 1)) = cornerHeights :=
    funext fun y => (stage_ends _).2.2.1
  simp only [e0, e1, e2, e3, cornerEnd]
  rw [show Manifold.pullback _ _ (Prod.map id id) Φ z = Φ z from pullback_id_at Φ z]
  abel

/-- **Moving the first height first** gives a primitive where the second exceeds the width. -/
theorem routeFirstSecond_properties (hΦ : IsClosedOffCorner δ Φ) :
    IsSmoothFormOn (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
        {z : (S × S) × (ℝ × ℝ × ℝ) | z.2 ∈ heightDomain δ ∧ z.2.2.2 < |z.2.2.1|}
        (routeFirstSecond Φ) ∧
      ∀ z : (S × S) × (ℝ × ℝ × ℝ), z.2 ∈ heightDomain δ → z.2.2.2 < |z.2.2.1| →
        Manifold.extDeriv (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (routeFirstSecond Φ) z =
          cornerEnd Φ z - Φ z := by
  have hU := (isOpen_aboveWidth (S := S) δ).2
  obtain ⟨hs₁, hd₁⟩ := stageIntegral_properties hΦ hU (f := moveFirst)
    (fun z hz τ => contDiffAt_moveFirst hz.1.2.2.1 τ)
    fun z hz τ => ⟨moveFirst_mem hz.1 τ, Or.inr (Or.inr hz.2)⟩
  obtain ⟨hs₂, hd₂⟩ := stageIntegral_properties hΦ hU
    (f := fun x => moveSecond (setFirst x.1, x.2))
    (fun z hz τ => (contDiffAt_moveSecond (h := setFirst z.2) hz.1.2.2.1 τ).comp (z.2, τ)
      (f := fun x : (ℝ × ℝ × ℝ) × ℝ => (setFirst x.1, x.2))
      (((contDiffAt_setFirst hz.1.2.2.1).comp (z.2, τ) contDiffAt_fst).prodMk contDiffAt_snd))
    fun z hz τ => ⟨moveSecond_mem (setFirst_mem hz.1) τ, Or.inr (Or.inl (pushed_mem hz.1).2.1)⟩
  refine ⟨hs₁.add hs₂, fun z hz hlt => ?_⟩
  rw [routeFirstSecond, hs₁.extDeriv_add hs₂ ⟨hz, hlt⟩, hd₁ z ⟨hz, hlt⟩, hd₂ z ⟨hz, hlt⟩]
  have e0 : (fun y : ℝ × ℝ × ℝ => moveFirst (y, 0)) = id := funext fun y => (stage_ends y).1
  have e1 : (fun y : ℝ × ℝ × ℝ => moveFirst (y, 1)) = setFirst :=
    funext fun y => (stage_ends y).2.2.1
  have e2 : (fun y : ℝ × ℝ × ℝ => moveSecond (setFirst y, 0)) = setFirst :=
    funext fun y => (stage_ends _).2.1
  have e3 : (fun y : ℝ × ℝ × ℝ => moveSecond (setFirst y, 1)) = cornerHeights :=
    funext fun y => (stage_ends _).2.2.2
  simp only [e0, e1, e2, e3, cornerEnd]
  rw [show Manifold.pullback _ _ (Prod.map id id) Φ z = Φ z from pullback_id_at Φ z]
  abel

omit [IsManifold (𝓡 k) ∞ S] [T2Space S] in
/-- **The loop vanishes** unless both heights are less than four widths on their own sides. -/
theorem loopIntegral_eq_zero {z : (S × S) × (ℝ × ℝ × ℝ)} (hw : 0 < z.2.2.2)
    (hz : z.2.1 < -(4 * z.2.2.2) ∨ 4 * z.2.2.2 < z.2.2.1) : loopIntegral Φ z = 0 := by
  show routeSecondFirst Φ z - routeFirstSecond Φ z = 0
  rw [sub_eq_zero]
  show stageIntegral Φ moveSecond z + stageIntegral Φ (fun x => moveFirst (setSecond x.1, x.2)) z =
    stageIntegral Φ moveFirst z + stageIntegral Φ (fun x => moveSecond (setFirst x.1, x.2)) z
  have hw' : IsOpen {y : ℝ × ℝ × ℝ | 0 < y.2.2} :=
    isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
  obtain hz | hz := hz
  · set U := {y : ℝ × ℝ × ℝ | 0 < y.2.2} ∩ {y | y.1 < -(4 * y.2.2)}
    have hU : IsOpen U := hw'.inter (isOpen_lt continuous_fst
      (continuous_const.mul (continuous_snd.comp continuous_snd)).neg)
    have hid : ∀ y ∈ U, setFirst y = y := fun y hy =>
      Prod.ext (pushedFirst_of_le hy.1 (le_of_lt hy.2)) rfl
    rw [stageIntegral_eq_zero hU ⟨hw, hz⟩ (contDiffAt_setSecond hw) (f := fun x =>
        moveFirst (setSecond x.1, x.2)) fun y hy τ => ?_,
      stageIntegral_eq_zero hU ⟨hw, hz⟩ contDiffAt_id (f := moveFirst) fun y hy τ => ?_,
      stageIntegral_congr hU ⟨hw, hz⟩ (f := fun x => moveSecond (setFirst x.1, x.2))
        (f' := moveSecond) fun y hy τ => by simp only [hid y hy]]
    · abel
    · simp [moveFirst, pushedFirst_of_le hy.1 (le_of_lt hy.2)]
    · simp [moveFirst, setSecond,
        pushedFirst_of_le (h := (y.1, pushedSecond y, y.2.2)) hy.1 (le_of_lt hy.2)]
  · set U := {y : ℝ × ℝ × ℝ | 0 < y.2.2} ∩ {y | 4 * y.2.2 < y.2.1}
    have hU : IsOpen U := hw'.inter (isOpen_lt
      (continuous_const.mul (continuous_snd.comp continuous_snd))
      (continuous_fst.comp continuous_snd))
    have hid : ∀ y ∈ U, setSecond y = y := fun y hy =>
      Prod.ext rfl (Prod.ext (pushedSecond_of_le hy.1 (le_of_lt hy.2)) rfl)
    rw [stageIntegral_eq_zero hU ⟨hw, hz⟩ (contDiffAt_setFirst hw) (f := fun x =>
        moveSecond (setFirst x.1, x.2)) fun y hy τ => ?_,
      stageIntegral_eq_zero hU ⟨hw, hz⟩ contDiffAt_id (f := moveSecond) fun y hy τ => ?_,
      stageIntegral_congr hU ⟨hw, hz⟩ (f := fun x => moveFirst (setSecond x.1, x.2))
        (f' := moveFirst) fun y hy τ => by simp only [hid y hy]]
    · abel
    · simp [moveSecond, pushedSecond_of_le hy.1 (le_of_lt hy.2)]
    · simp [moveSecond, setFirst,
        pushedSecond_of_le (h := (pushedFirst y, y.2)) hy.1 (le_of_lt hy.2)]

end QuantisationTheory.BVBFV.SeamRegularisation
