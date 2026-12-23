/-
The orientation of the surface with opened corners.
-/
import Canon.Lemmas.OpenClosedTFT.Smoothing.Surface
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.LinearAlgebra.Orientation.Congr
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Analysis.Convex.PathConnected

/-!
# Orientations of opened surfaces

An orientation of the surface with corners is carried to exactly one orientation of the surface
with opened corners; each half plane chart around an opened interval preserves it for one of the
two orientations of the half plane, since the half plane minus the two opened corners is
connected.

## Main results

* `OpenClosedTFT.CornerOpenings.exists_orientation`: the orientation of the opened surface.
* `OpenClosedTFT.planeOrientation`: the standard orientation of the half plane, inward coordinate
  first.
-/

open Set Filter Function Topology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace OpenClosedTFT


/-- The standard orientation of the half plane, inward coordinate first. -/
def planeOrientation : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2) :=
  Manifold.Orientation.ofModel (𝓡∂ 2) ((Manifold.Orientation.euclidean 2).toFun 0)

/-- The half plane without the points `-1` and `1` of its edge is connected. -/
theorem isPreconnected_planeCompl :
    IsPreconnected {y : EuclideanHalfSpace 2 | planeCoord y ≠ -1 ∧ planeCoord y ≠ 1} := by
  set S : Set ℂ := {w | 0 ≤ w.im ∧ w ≠ -1 ∧ w ≠ 1} with hS
  have hI : Complex.I ∈ S := ⟨by simp, fun h => by simpa using congrArg Complex.im h,
    fun h => by simpa using congrArg Complex.im h⟩
  have hstar : StarConvex ℝ Complex.I S := by
    intro w hw a b ha hb hab
    rcases ha.eq_or_lt with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      simpa using hw
    · have him : (a • Complex.I + b • w).im = a + b * w.im := by simp
      have hpos : 0 < a + b * w.im := by nlinarith [hw.1, mul_nonneg hb hw.1]
      refine ⟨him ▸ hpos.le, fun e => ?_, fun e => ?_⟩ <;>
        exact hpos.ne' (him.symm.trans (by rw [e]; simp))
  have himg : planePoint '' S = {y | planeCoord y ≠ -1 ∧ planeCoord y ≠ 1} := by
    ext y
    constructor
    · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩
      rw [mem_ofPred_eq, planeCoord_planePoint h1]
      exact ⟨h2, h3⟩
    · exact fun h => ⟨planeCoord y, ⟨planeCoord_mem y, h⟩, planePoint_planeCoord y⟩
  rw [← himg]
  exact (hstar.isPathConnected hI).isConnected.isPreconnected.image _
    continuous_planePoint.continuousOn

namespace CornerOpenings

universe u

variable {W : Type u} [TopologicalSpace W] [ChartedSpace QuarterSpace W]
  {ι : Type*} (C : CornerOpenings W ι)

/-- The points of the domain of a half plane chart over regular points. -/
theorem opened_mem_regular_iff (i : ι) (y : EuclideanHalfSpace 2) :
    C.ofOpened (C.opened i y) ∈ C.regular ↔ planeCoord y ≠ -1 ∧ planeCoord y ≠ 1 := by
  set p := stripHomeomorph.symm y with hp
  have hw : openCorners (stripCoord p) = planeCoord y := by
    have h : planeCoord (stripHomeomorph p) = openCorners (stripCoord p) :=
      planeCoord_planePoint (mapsTo_openCorners (stripCoord_mem p))
    rw [← h, hp, Homeomorph.apply_symm_apply]
  have key : p ∈ stripCorners ↔ planeCoord y = -1 ∨ planeCoord y = 1 := by
    rw [← hw, openCorners_mem_pair_iff (stripCoord_mem p)]
    rfl
  rw [← not_or, ← key]
  refine ⟨fun h => C.notMem_stripCorners h, fun h hmem => ?_⟩
  obtain ⟨j, q, hq, hqy⟩ := mem_iUnion.1 hmem
  by_cases hji : j = i
  · subst hji
    have e : q = p := C.injective_collar j hqy
    exact h (e ▸ hq)
  · exact Set.disjoint_left.1 (C.disjoint_range hji) ⟨q, hqy⟩ ⟨p, rfl⟩

variable [Finite ι] [T1Space W] [IsManifold Manifold.quarterPlane ∞ W]

omit [Finite ι] [T1Space W] [IsManifold Manifold.quarterPlane ∞ W] in
/-- A half plane chart, read in the surface with corners, is a local diffeomorphism over regular
points. -/
theorem isLocalDiffeomorphAt_opened_regular {i : ι} {y : EuclideanHalfSpace 2}
    (hy : C.ofOpened (C.opened i y) ∈ C.regular) :
    IsLocalDiffeomorphAt (𝓡∂ 2) Manifold.quarterPlane ∞ (C.ofOpened ∘ C.opened i) y := by
  have hp : stripHomeomorph.symm y ∉ stripCorners := C.notMem_stripCorners hy
  have h := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
    (ψ := (stripHomeomorph.symm : EuclideanHalfSpace 2 → _))
    (isLocalDiffeomorphAt_stripHomeomorph hp)
    (⟨{ PartialEquiv.refl (EuclideanHalfSpace 1 × Icc (0 : ℝ) 1) with
        open_source := isOpen_univ
        open_target := isOpen_univ
        contMDiffOn_toFun := contMDiff_id.contMDiffOn
        contMDiffOn_invFun := contMDiff_id.contMDiffOn }, trivial, fun _ _ => rfl⟩ :
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) ∞ id
        (stripHomeomorph.symm y))
    (Eventually.of_forall fun q => stripHomeomorph.symm_apply_apply q)
  rw [Homeomorph.apply_symm_apply] at h
  exact h.comp (K := Manifold.quarterPlane) (P := W) (C.isLocalDiffeomorph_collar i _)

/-- **The orientation of the opened surface.**  An orientation of the surface with corners has
an extension to the opened surface: away from the corners nothing changes, and each half plane
chart preserves or reverses it, everywhere. -/
theorem exists_orientation (o : Manifold.Orientation Manifold.quarterPlane W) :
    ∃ (o' : Manifold.Orientation (𝓡∂ 2) C.Opened)
      (s : ι → Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2)),
      (∀ i, s i = planeOrientation ∨ s i = -planeOrientation) ∧
      (∀ z : W, z ∈ C.regular → o.PreservesAt o' C.toOpened z) ∧
      (∀ i, (s i).Preserves o' (C.opened i)) ∧
      ∀ i, ∀ y, C.ofOpened (C.opened i y) ∈ C.regular →
        (s i).PreservesAt o (C.ofOpened ∘ C.opened i) y := by
  classical
  let g : ι → EuclideanHalfSpace 2 → W := fun i => C.ofOpened ∘ C.opened i
  -- the sign of each chart
  have hsign : ∀ i, ∃ σ : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2),
      (σ = planeOrientation ∨ σ = -planeOrientation) ∧
      ∀ y, C.ofOpened (C.opened i y) ∈ C.regular → σ.PreservesAt o (g i) y := by
    intro i
    set U := {y : EuclideanHalfSpace 2 | planeCoord y ≠ -1 ∧ planeCoord y ≠ 1}
    have hUo : IsOpen U := (isOpen_ne_fun continuous_planeCoord continuous_const).inter
      (isOpen_ne_fun continuous_planeCoord continuous_const)
    have hld : ∀ y ∈ U, IsLocalDiffeomorphAt (𝓡∂ 2) Manifold.quarterPlane ∞ (g i) y := fun y hy =>
      C.isLocalDiffeomorphAt_opened_regular ((C.opened_mem_regular_iff i y).2 hy)
    have hbij : ∀ y ∈ U, Function.Bijective (mfderiv (𝓡∂ 2) Manifold.quarterPlane (g i) y) :=
        fun y hy =>
      (hld y hy).bijective_mfderiv (by simp)
    have hsm : ContMDiffOn (𝓡∂ 2) Manifold.quarterPlane 1 (g i) U := fun y hy =>
      ((hld y hy).contMDiffAt.of_le (by simp)).contMDiffWithinAt
    have h0 : planePoint Complex.I ∈ U := by
      show planeCoord (planePoint Complex.I) ≠ -1 ∧ _
      rw [planeCoord_planePoint (by simp [upperPlane])]
      exact ⟨fun h => by simpa using congrArg Complex.im h,
        fun h => by simpa using congrArg Complex.im h⟩
    obtain ⟨σ, hσ, hσ0⟩ : ∃ σ : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2),
        (σ = planeOrientation ∨ σ = -planeOrientation) ∧
        σ.PreservesAt o (g i) (planePoint Complex.I) := by
      rcases Manifold.Orientation.preservesAt_or_neg planeOrientation o (hbij _ h0) with h | h
      · exact ⟨_, Or.inl rfl, h⟩
      · exact ⟨_, Or.inr rfl, Manifold.Orientation.PreservesAt.of_neg_right h⟩
    exact ⟨σ, hσ, fun y hy => Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected
      hUo isPreconnected_planeCompl hsm hbij h0 hσ0 ((C.opened_mem_regular_iff i y).1 hy)⟩
  choose s hs hsg using hsign
  -- the two kinds of differentials
  have hA : ∀ z, z ∈ C.regular → Function.Bijective (mfderiv Manifold.quarterPlane (𝓡∂ 2)
      C.toOpened z) :=
    fun z hz => (C.isLocalDiffeomorphAt_toOpened hz).bijective_mfderiv (by simp)
  have hB : ∀ i y, Function.Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (C.opened i) y) :=
    fun i y => (C.isLocalDiffeomorph_opened i y).bijective_mfderiv (by simp)
  -- the values at regular points agree with the values of the charts
  have key : ∀ i y (hy : (g i y) ∈ C.regular),
      _root_.Orientation.congr (LinearEquiv.ofBijective
          (mfderiv (𝓡∂ 2) (𝓡∂ 2) (C.opened i) y).toLinearMap (hB i y)) ((s i).toFun y) =
        _root_.Orientation.congr (LinearEquiv.ofBijective
          (mfderiv Manifold.quarterPlane (𝓡∂ 2) C.toOpened (g i y)).toLinearMap (hA _ hy))
            (o.toFun (g i y)) := by
    intro i y hy
    obtain ⟨A, hAv, hAo⟩ := hsg i y hy
    have hgd : MDifferentiableAt (𝓡∂ 2) Manifold.quarterPlane (g i) y :=
      (C.isLocalDiffeomorphAt_opened_regular hy).contMDiffAt.mdifferentiableAt (by simp)
    have hid : MDifferentiableAt Manifold.quarterPlane (𝓡∂ 2) C.toOpened (g i y) :=
      (C.isLocalDiffeomorphAt_toOpened hy).contMDiffAt.mdifferentiableAt (by simp)
    set A' := LinearEquiv.ofBijective (mfderiv Manifold.quarterPlane (𝓡∂ 2) C.toOpened (g i
        y)).toLinearMap
      (hA _ hy) with hA'
    set B := LinearEquiv.ofBijective
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (C.opened i) y).toLinearMap (hB i y) with hB'
    have hcomp : B = A.trans A' := by
      refine LinearEquiv.ext fun v => ?_
      change mfderiv (𝓡∂ 2) (𝓡∂ 2) (C.toOpened ∘ g i) y v =
        mfderiv Manifold.quarterPlane (𝓡∂ 2) C.toOpened (g i y) (A v)
      rw [mfderiv_comp y hid hgd, hAv]
      rfl
    rw [hcomp]
    refine (_root_.Orientation.congr_trans_apply A A' _).trans ?_
    exact congrArg (_root_.Orientation.congr A') hAo
  have hcorner : ∀ z : C.Opened, C.ofOpened z ∉ C.regular →
      ∃ iy : ι × EuclideanHalfSpace 2, C.opened iy.1 iy.2 = z := by
    intro z hz
    obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 (not_not.1 hz)
    exact ⟨⟨i, stripHomeomorph p⟩, (C.opened_stripHomeomorph i p).trans hp⟩
  choose pick hpick using hcorner
  let τ : ∀ z : C.Opened, _root_.Orientation ℝ (TangentSpace (𝓡∂ 2) z)
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := fun z =>
    if hz : C.ofOpened z ∈ C.regular then
      _root_.Orientation.congr (LinearEquiv.ofBijective
        (mfderiv Manifold.quarterPlane (𝓡∂ 2) C.toOpened (C.ofOpened z)).toLinearMap (hA _ hz))
            (o.toFun (C.ofOpened z))
    else _root_.Orientation.congr (LinearEquiv.ofBijective
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (C.opened (pick z hz).1) (pick z hz).2).toLinearMap (hB _ _))
        ((s (pick z hz).1).toFun (pick z hz).2)
  have hτg : ∀ i y, τ (C.opened i y) = _root_.Orientation.congr (LinearEquiv.ofBijective
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (C.opened i) y).toLinearMap (hB i y)) ((s i).toFun y) := by
    intro i y
    by_cases hy : C.ofOpened (C.opened i y) ∈ C.regular
    · exact (dif_pos hy).trans (key i y hy).symm
    · refine (dif_neg hy).trans ?_
      have hp := hpick (C.opened i y) hy
      generalize pick (C.opened i y) hy = q at hp
      obtain ⟨j, y'⟩ := q
      have hji : j = i := by
        by_contra hne
        exact Set.disjoint_left.1 (C.disjoint_range_opened hne) ⟨y', hp⟩ ⟨y, rfl⟩
      subst hji
      obtain rfl : y' = y := C.injective_opened j hp
      rfl
  refine ⟨⟨τ, fun z => ?_⟩, s, hs, fun z hz => ?_, fun i y => ?_, fun i y hy => hsg i y hy⟩
  · by_cases hz : C.ofOpened z ∈ C.regular
    · refine Manifold.Orientation.eventually_map_tangentCoordChange_of_congr o
        (f := C.toOpened) (x₀ := C.ofOpened z)
        ((C.isLocalDiffeomorphAt_toOpened hz).contMDiffAt.of_le (by simp))
        (fun U hU => by
          have e : C.toOpened '' U = U := Set.image_id U
          rw [e]
          exact hU) τ ?_
      filter_upwards [C.isOpen_regular.mem_nhds hz] with w hw
      have e : τ (C.toOpened w) = _root_.Orientation.congr (LinearEquiv.ofBijective
          (mfderiv Manifold.quarterPlane (𝓡∂ 2) C.toOpened w).toLinearMap (hA _ hw)) (o.toFun w) :=
        dif_pos hw
      exact ⟨_, fun v => rfl, e.symm⟩
    · obtain ⟨⟨i, y⟩, rfl⟩ : ∃ iy : ι × EuclideanHalfSpace 2, C.opened iy.1 iy.2 = z :=
        ⟨_, hpick z hz⟩
      exact Manifold.Orientation.eventually_map_tangentCoordChange_of_congr (s i)
        ((C.isLocalDiffeomorph_opened i y).contMDiffAt.of_le (by simp))
        (fun U hU => (C.isOpenEmbedding_opened i).isOpenMap.image_mem_nhds hU) τ
        (Eventually.of_forall fun w => ⟨_, fun v => rfl, (hτg i w).symm⟩)
  · have e : τ (C.toOpened z) = _root_.Orientation.congr (LinearEquiv.ofBijective
        (mfderiv Manifold.quarterPlane (𝓡∂ 2) C.toOpened z).toLinearMap (hA _ hz)) (o.toFun z)
            := dif_pos hz
    exact ⟨_, fun v => rfl, e.symm⟩
  · exact ⟨_, fun v => rfl, (hτg i y).symm⟩

end CornerOpenings

end OpenClosedTFT
