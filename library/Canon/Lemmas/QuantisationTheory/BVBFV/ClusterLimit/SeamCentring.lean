/-
Straightened centred coordinates of configurations at a seam.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.Centring
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.Patches
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Coordinates of configurations at a seam

In centred coordinates the points which at the given configuration lie on the seam are
straightened, so that the height is the first coordinate, and all others are shifted, so that it
does not vanish at them.  Boundary points stay in a linear hyperplane.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.IsSeamHeight`: the hypotheses on a seam and its height.
* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring`: the coordinates.
* `QuantisationTheory.BVBFV.ClusterLimit.IsStraightening`: the straightenings they are made of.
* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.coords`, `patchPosition`: their map, and the
  positions of points in them.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.exists_seamCentring`,
  `exists_seamCentring_of_straightening`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function BVBFV
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n k m : ℕ}

/-- The hypotheses on a closed seam in the open set `W` of interior points and on its height:
zero exactly on the seam there, and increasing at unit speed along some curve through each of its
points. -/
structure IsSeamHeight (P : PolarisedManifold (n + 1)) (seam W : Set P.M) (t : P.M → ℝ) :
    Prop where
  isOpen : IsOpen W
  isClosed : IsClosed seam
  subset : seam ⊆ W
  isInteriorPoint : ∀ x ∈ W, (𝓡∂ (n + 2)).IsInteriorPoint x
  contMDiff : ContMDiff (𝓡∂ (n + 2)) 𝓘(ℝ) ∞ t
  eq_zero_iff : ∀ x ∈ W, t x = 0 ↔ x ∈ seam
  transverse : ∀ x ∈ seam, ∃ γ : ℝ → P.M, γ 0 = x ∧
    MDifferentiableAt 𝓘(ℝ) (𝓡∂ (n + 2)) γ 0 ∧ t ∘ γ =ᶠ[𝓝 0] id

variable {P : PolarisedManifold (n + 1)} {seam W : Set P.M} {t : P.M → ℝ}

/-- In every chart the height has a differential different from zero at the seam. -/
theorem IsSeamHeight.fderiv_ne_zero (h : IsSeamHeight P seam W t) {z x : P.M} (hx : x ∈ seam)
    (hz : x ∈ (extChartAt (𝓡∂ (n + 2)) z).source) :
    fderiv ℝ (t ∘ (extChartAt (𝓡∂ (n + 2)) z).symm) (extChartAt (𝓡∂ (n + 2)) z x) ≠ 0 := by
  obtain ⟨γ, hγ0, hγ, htγ⟩ := h.transverse x hx
  set θ := extChartAt (𝓡∂ (n + 2)) z
  have hzc : γ 0 ∈ (chartAt (EuclideanHalfSpace (n + 2)) z).source := by
    rw [hγ0]; simpa [θ] using hz
  have hθ : MDifferentiableAt (𝓡∂ (n + 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 2))) θ (γ 0) :=
    (contMDiffAt_extChartAt' (n := ∞) hzc).mdifferentiableAt (by simp)
  have hd : DifferentiableAt ℝ (θ ∘ γ) 0 := mdifferentiableAt_iff_differentiableAt.1 (hθ.comp 0 hγ)
  set f := t ∘ θ.symm
  intro hf
  have hint : interior θ.target ∈ 𝓝 (θ x) := by
    refine isOpen_interior.mem_nhds ?_
    have hi := ((𝓡∂ (n + 2)).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas (EuclideanHalfSpace (n + 2)) z) (x := x) (by rwa [← hγ0])).1
      (h.isInteriorPoint x (h.subset hx))
    exact hi
  have hfd : HasFDerivAt f (0 : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] ℝ) (θ x) := by
    rw [← hf]
    exact (((h.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm z)).contDiffOn.mono
      interior_subset).contDiffAt (interior_mem_nhds.2 (mem_interior_iff_mem_nhds.1
        (mem_of_mem_nhds hint))) |>.differentiableAt (by simp)).hasFDerivAt
  rw [← hγ0] at hfd
  have h1 := hfd.comp (0 : ℝ) hd.hasFDerivAt
  have h2 : f ∘ θ ∘ γ =ᶠ[𝓝 0] id := by
    filter_upwards [htγ, hγ.continuousAt.eventually_mem ((isOpen_extChartAt_source z).mem_nhds
      (by rw [hγ0]; exact hz))] with s hs hsrc
    show t (θ.symm (θ (γ s))) = s
    rw [θ.left_inv hsrc]
    exact hs
  have h3 := h1.unique ((hasFDerivAt_id (0 : ℝ)).congr_of_eventuallyEq h2)
  simpa using DFunLike.congr_fun h3 (1 : ℝ)

/-- The part of a chart at which straightenings at a seam point live: open, containing it. -/
theorem IsSeamHeight.mem_straighteningDomain (h : IsSeamHeight P seam W t) {z x : P.M}
    (hx : x ∈ seam) (hz : x ∈ (extChartAt (𝓡∂ (n + 2)) z).source) :
    extChartAt (𝓡∂ (n + 2)) z x ∈ interior (extChartAt (𝓡∂ (n + 2)) z).target ∩
        (extChartAt (𝓡∂ (n + 2)) z).symm ⁻¹' W ∧
      IsOpen (interior (extChartAt (𝓡∂ (n + 2)) z).target ∩
        (extChartAt (𝓡∂ (n + 2)) z).symm ⁻¹' W) := by
  set θ := extChartAt (𝓡∂ (n + 2)) z
  refine ⟨⟨?_, by rw [mem_preimage, θ.left_inv hz]; exact h.subset hx⟩,
    ((continuousOn_extChartAt_symm z).mono interior_subset).isOpen_inter_preimage isOpen_interior
      h.isOpen⟩
  exact ((𝓡∂ (n + 2)).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas (EuclideanHalfSpace (n + 2)) z) (x := x) (by simpa [θ] using hz)).1
    (h.isInteriorPoint x (h.subset hx))

/-- The position of a point in the coordinates at a seam: a boundary point lies in the
hyperplane with second coordinate zero. -/
def patchPosition : Fin k ⊕ Fin m →
    ConfigurationVector (n + 1) k m →L[ℝ] EuclideanSpace ℝ (Fin (n + 2))
  | Sum.inl v => configurationPosition (Sum.inl v)
  | Sum.inr b => ((axisSwap n).toContinuousLinearEquiv :
      EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] _).comp (configurationPosition (Sum.inr b))

variable (P) (seam) (t) (W) (c : Fin k → P.M) (e : Fin m → P.N)
  (s : Set (ConfigurationVector (n + 1) k m))

/-- **Coordinates at a seam** on the set `s`: a centring, the place of each point, and for each
place a change of the coordinates in the chart. -/
structure SeamCentring extends Centring P c e s where
  /-- The places at which points may collapse. -/
  base : Fin k ⊕ Fin m → P.M
  /-- The changes of coordinates. -/
  patch : Fin k ⊕ Fin m →
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 2))) (EuclideanSpace ℝ (Fin (n + 2)))
  /-- The shifts away from the seam. -/
  shift : Fin k ⊕ Fin m → ℝ
  isPatch : ∀ p, IsPatch (patch p)
  patch_congr : ∀ p q, base p = base q → centre p = centre q ∧ patch p = patch q
  separated_base : ∀ u ∈ s, ∀ p q, base p ≠ base q → chartPoint P c e u p ≠ chartPoint P c e u q
  boundary_notMem : ∀ b, base (Sum.inr b) ∉ seam
  mem_patch : ∀ u ∈ s, ∀ p,
    extChartAt (𝓡∂ (n + 2)) (centre p) (chartPoint P c e u p) ∈ (patch p).source
  seam_patch : ∀ p, base p ∈ seam → ∀ y ∈ (patch p).source,
    y ∈ interior (extChartAt (𝓡∂ (n + 2)) (centre p)).target ∧
      (extChartAt (𝓡∂ (n + 2)) (centre p)).symm y ∈ W ∧
        patch p y 0 = t ((extChartAt (𝓡∂ (n + 2)) (centre p)).symm y)
  shift_patch : ∀ p, base p ∉ seam → patch p = shiftPatch (shift p) ∧
    ∀ u ∈ s, chartPoint P c e u p ∉ seam ∧
      patch p (extChartAt (𝓡∂ (n + 2)) (centre p) (chartPoint P c e u p)) 0 ≠ 0

variable {P seam t W c e s} (K : SeamCentring P seam W t c e s)

/-- The coordinates of a configuration. -/
def SeamCentring.coords (u : ConfigurationVector (n + 1) k m) : ConfigurationVector (n + 1) k m :=
  (fun v => K.patch (Sum.inl v) ((centredMap P c e K.centre u).1 v),
    fun b => (centredMap P c e K.centre u).2 b + K.shift (Sum.inr b) • EuclideanSpace.single 0 1)

/-- Their differential. -/
def SeamCentring.coordsDeriv (u : ConfigurationVector (n + 1) k m) :
    ConfigurationVector (n + 1) k m →L[ℝ] ConfigurationVector (n + 1) k m :=
  ((ContinuousLinearMap.pi fun v =>
      (fderiv ℝ (K.patch (Sum.inl v)) ((centredMap P c e K.centre u).1 v)).comp
        ((ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ _ _))).prod
    (ContinuousLinearMap.snd ℝ (Fin k → EuclideanSpace ℝ (Fin (n + 2)))
      (Fin m → EuclideanSpace ℝ (Fin (n + 1))))).comp (K.deriv u)

/-- Exchanging the axes sends the shift of the boundary to that of the space. -/
theorem axisSwap_horizontalLift_single :
    axisSwap n (horizontalLift (n + 1) (EuclideanSpace.single 0 1)) =
      EuclideanSpace.single 0 1 := by
  ext i
  rw [axisSwap_apply]
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Equiv.swap_apply_left, ← Fin.succ_zero_eq_one, horizontalLift_apply_succ]
    simp
  · rcases eq_or_ne j 0 with rfl | hj
    · rw [Fin.succ_zero_eq_one, Equiv.swap_apply_right, horizontalLift_apply_zero]
      simp
    · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j)
        (fun h => hj (Fin.succ_inj.1 (h.trans Fin.succ_zero_eq_one.symm))),
        horizontalLift_apply_succ]
      simp [hj, Fin.succ_ne_zero]

variable {K} {u : ConfigurationVector (n + 1) k m}

/-- A patch at a boundary point is a shift. -/
theorem SeamCentring.patch_inr (b : Fin m) :
    K.patch (Sum.inr b) = shiftPatch (K.shift (Sum.inr b)) :=
  (K.shift_patch _ (K.boundary_notMem b)).1

/-- **The positions in the coordinates** are the patches of those in the charts. -/
theorem SeamCentring.patchPosition_coords (hu : u ∈ s) (p : Fin k ⊕ Fin m) :
    patchPosition p (K.coords u) =
      K.patch p (extChartAt (𝓡∂ (n + 2)) (K.centre p) (chartPoint P c e u p)) := by
  rw [← K.position u hu p]
  rcases p with v | b
  · rfl
  · rw [K.patch_inr, shiftPatch_apply]
    simp [patchPosition, coords, configurationPosition_inr, axisSwap_horizontalLift_single]

/-- The velocities in the coordinates are the images of those in the charts. -/
theorem SeamCentring.patchPosition_coordsDeriv (hu : u ∈ s) (p : Fin k ⊕ Fin m)
    (x : ConfigurationVector (n + 1) k m) :
    patchPosition p (K.coordsDeriv u x) = fderiv ℝ (K.patch p)
      (extChartAt (𝓡∂ (n + 2)) (K.centre p) (chartPoint P c e u p))
        (configurationPosition p (K.deriv u x)) := by
  rw [← K.position u hu p]
  rcases p with v | b
  · rfl
  · have h : ∀ y, HasFDerivAt (shiftPatch (n := n) (K.shift (Sum.inr b)))
        ((axisSwap n).toContinuousLinearEquiv : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] _) y :=
      fun y => ((axisSwap n).toContinuousLinearEquiv.hasFDerivAt.add_const _)
    rw [K.patch_inr, (h _).fderiv]
    rfl

/-- The coordinates are differentiable. -/
theorem SeamCentring.hasFDerivWithinAt_coords (hu : u ∈ s) :
    HasFDerivWithinAt K.coords (K.coordsDeriv u) s u := by
  have hc := K.hasFDerivWithinAt u hu
  set w := centredMap P c e K.centre u
  have h : HasFDerivAt (fun w : ConfigurationVector (n + 1) k m =>
      ((fun v => K.patch (Sum.inl v) (w.1 v)),
        fun b => w.2 b + K.shift (Sum.inr b) • EuclideanSpace.single 0 (1 : ℝ)))
      ((ContinuousLinearMap.pi fun v => (fderiv ℝ (K.patch (Sum.inl v)) (w.1 v)).comp
          ((ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ _ _))).prod
        (ContinuousLinearMap.snd ℝ (Fin k → EuclideanSpace ℝ (Fin (n + 2)))
          (Fin m → EuclideanSpace ℝ (Fin (n + 1))))) w := by
    refine HasFDerivAt.prodMk (hasFDerivAt_pi.2 fun v => ?_)
      (hasFDerivAt_snd.add_const fun b => K.shift (Sum.inr b) • EuclideanSpace.single 0 (1 : ℝ))
    have hv : w.1 v ∈ (K.patch (Sum.inl v)).source := K.mem_patch u hu (Sum.inl v)
    set pr := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k =>
      EuclideanSpace ℝ (Fin (n + 2))) v).comp
        (ContinuousLinearMap.fst ℝ _ (Fin m → EuclideanSpace ℝ (Fin (n + 1))))
    have hd : HasFDerivAt (K.patch (Sum.inl v)) (fderiv ℝ (K.patch (Sum.inl v)) (w.1 v)) (pr w) :=
      (((K.isPatch _).contDiffOn.contDiffAt ((K.patch _).open_source.mem_nhds hv)
        ).differentiableAt (by simp)).hasFDerivAt
    exact hd.comp w pr.hasFDerivAt
  exact h.comp_hasFDerivWithinAt u hc

/-- The coordinates are injective. -/
theorem SeamCentring.injOn_coords : InjOn K.coords s := fun u hu u' hu' h => K.injOn hu hu' <| by
  refine Prod.ext (funext fun v => ?_) (funext fun b => add_right_cancel
    (congrFun (congrArg Prod.snd h) b))
  exact (K.patch (Sum.inl v)).injOn (K.mem_patch u hu (Sum.inl v)) (K.mem_patch u' hu' (Sum.inl v))
    (congrFun (congrArg Prod.fst h) v)

/-- A bulk point has height zero in the coordinates exactly when it is on the seam. -/
theorem SeamCentring.coords_zero_iff (hW : IsSeamHeight P seam W t) (hu : u ∈ s) (v : Fin k) :
    (K.coords u).1 v 0 = 0 ↔ bulkPoints P c u v ∈ seam := by
  change patchPosition (Sum.inl v) (K.coords u) 0 = 0 ↔ chartPoint P c e u (Sum.inl v) ∈ seam
  rw [K.patchPosition_coords hu]
  by_cases h : K.base (Sum.inl v) ∈ seam
  · obtain ⟨-, h1, h2⟩ := K.seam_patch _ h _ (K.mem_patch u hu (Sum.inl v))
    rw [(extChartAt (𝓡∂ (n + 2)) _).left_inv (K.source_mem u hu _)] at h1 h2
    rw [h2, hW.eq_zero_iff _ h1]
  · obtain ⟨h1, h2⟩ := (K.shift_patch _ h).2 u hu
    exact iff_of_false h2 h1

/-- A straightening of the height in the chart at `z` near the point `x`. -/
def IsStraightening (P : PolarisedManifold (n + 1)) (W : Set P.M) (t : P.M → ℝ) (z x : P.M)
    (τ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 2)))
      (EuclideanSpace ℝ (Fin (n + 2)))) : Prop :=
  IsPatch τ ∧ extChartAt (𝓡∂ (n + 2)) z x ∈ τ.source ∧
    ∀ y ∈ τ.source, y ∈ interior (extChartAt (𝓡∂ (n + 2)) z).target ∧
      (extChartAt (𝓡∂ (n + 2)) z).symm y ∈ W ∧
        τ y 0 = t ((extChartAt (𝓡∂ (n + 2)) z).symm y)

/-- **Coordinates at a seam exist** near every configuration, with given straightenings at the
places on the seam. -/
theorem exists_seamCentring_of_straightening (hW : IsSeamHeight P seam W t)
    (τ : P.M → P.M → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 2)))
      (EuclideanSpace ℝ (Fin (n + 2))))
    (hτ : ∀ z x, x ∈ seam → x ∈ (extChartAt (𝓡∂ (n + 2)) z).source →
      IsStraightening P W t z x (τ z x))
    {u₀ : ConfigurationVector (n + 1) k m}
    (hb : ∀ v, u₀.1 v ∈ (extChartAt (𝓡∂ (n + 2)) (c v)).target)
    (he : ∀ b, u₀.2 b ∈ (extChartAt (𝓡 (n + 1)) (e b)).target) :
    ∃ s : Set (ConfigurationVector (n + 1) k m), IsCompact s ∧ u₀ ∈ s ∧
      s ∈ 𝓝[{u | ∀ v, u.1 v ∈ range (𝓡∂ (n + 2))}] u₀ ∧
      ∃ K : SeamCentring P seam W t c e s, (∀ p, K.base p = chartPoint P c e u₀ p) ∧
        ∀ p, K.base p ∈ seam → K.base p ∈ (extChartAt (𝓡∂ (n + 2)) (K.centre p)).source ∧
          K.patch p = τ (K.centre p) (K.base p) := by
  classical
  obtain ⟨s₁, hs₁, hs₁n, ⟨K⟩⟩ := exists_centring P c e hb he
  have hA : ∀ v, u₀.1 v ∈ range (𝓡∂ (n + 2)) := fun v =>
    extChartAt_target_subset_range (c v) (hb v)
  have hu₀ : u₀ ∈ s₁ := mem_of_mem_nhdsWithin (mem_ofPred.2 hA) hs₁n
  set y₀ := fun p => extChartAt (𝓡∂ (n + 2)) (K.centre p) (chartPoint P c e u₀ p)
  have hbase : ∀ p q, chartPoint P c e u₀ p = chartPoint P c e u₀ q → K.centre p = K.centre q :=
    fun p q h => by_contra fun hne => K.separated u₀ hu₀ p q hne h
  have hbd : ∀ b, chartPoint P c e u₀ (Sum.inr b) ∉ seam := fun b hm => by
    have h1 : P.incl (boundaryPoints P e u₀ b) ∈ range P.incl := ⟨_, rfl⟩
    rw [P.isBoundary.2.2.1] at h1
    exact (((𝓡∂ (n + 2)).isBoundaryPoint_iff_not_isInteriorPoint _).1 h1)
      (hW.isInteriorPoint _ (hW.subset hm))
  let shift : Fin k ⊕ Fin m → ℝ := fun p => 1 - y₀ p 1
  let patch := fun p => if chartPoint P c e u₀ p ∈ seam then
    τ (K.centre p) (chartPoint P c e u₀ p) else shiftPatch (shift p)
  have hpatch : ∀ p, IsPatch (patch p) ∧ y₀ p ∈ (patch p).source := fun p => by
    simp only [patch]
    split_ifs with h
    · obtain ⟨h1, h2, -⟩ := hτ _ _ h (K.source_mem u₀ hu₀ p)
      exact ⟨h1, h2⟩
    · exact ⟨isPatch_shiftPatch _, trivial⟩
  -- the conditions which hold near the configuration
  have hXc : ∀ p, ContinuousWithinAt (fun u =>
      extChartAt (𝓡∂ (n + 2)) (K.centre p) (chartPoint P c e u p)) s₁ u₀ := fun p =>
    (((configurationPosition p).continuous.comp_continuousOn K.continuousOn) u₀ hu₀).congr
      (fun u hu => (K.position u hu p).symm) (K.position u₀ hu₀ p).symm
  have hPc : ∀ p, ContinuousWithinAt (fun u => chartPoint P c e u p) s₁ u₀ := by
    rintro (v | b)
    · exact ((continuousOn_extChartAt_symm (c v)).comp
        ((continuous_apply v).comp continuous_fst).continuousOn
          fun u hu => K.bulk_mem u hu v) u₀ hu₀
    · exact (P.smooth_incl.continuous.comp_continuousOn ((continuousOn_extChartAt_symm (e b)).comp
        ((continuous_apply b).comp continuous_snd).continuousOn
          fun u hu => K.boundary_mem u hu b)) u₀ hu₀
  have hev : ∀ᶠ u in 𝓝[s₁] u₀, ∀ p,
      extChartAt (𝓡∂ (n + 2)) (K.centre p) (chartPoint P c e u p) ∈ (patch p).source ∧
        (∀ q, chartPoint P c e u₀ p ≠ chartPoint P c e u₀ q →
          chartPoint P c e u p ≠ chartPoint P c e u q) ∧
        (chartPoint P c e u₀ p ∉ seam → chartPoint P c e u p ∉ seam ∧
          patch p (extChartAt (𝓡∂ (n + 2)) (K.centre p) (chartPoint P c e u p)) 0 ≠ 0) := by
    refine eventually_all.2 fun p => ((hXc p).eventually_mem
      ((patch p).open_source.mem_nhds (hpatch p).2)).and ((eventually_all.2 fun q => ?_).and ?_)
    · rcases eq_or_ne (chartPoint P c e u₀ p) (chartPoint P c e u₀ q) with h | h
      · exact Eventually.of_forall fun u hne => absurd h hne
      · exact (((hPc p).prodMk (hPc q)).eventually_mem
          ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds h)).mono fun u hu _ => hu
    · by_cases h : chartPoint P c e u₀ p ∈ seam
      · exact Eventually.of_forall fun u hne => absurd h hne
      · have hc : ContinuousAt (fun y => patch p y 0) (y₀ p) :=
          (PiLp.continuous_apply 2 _ 0).continuousAt.comp
            ((patch p).continuousAt (hpatch p).2)
        have h0 : patch p (y₀ p) 0 ≠ 0 := by
          simp [patch, h, shiftPatch_apply, axisSwap_apply, shift]
        exact (((hPc p).eventually_mem (hW.isClosed.isOpen_compl.mem_nhds h)).and
          ((ContinuousAt.comp_continuousWithinAt (g := fun y => patch p y 0) (f := fun u =>
            extChartAt (𝓡∂ (n + 2)) (K.centre p) (chartPoint P c e u p)) hc
            (hXc p)).eventually_ne h0)).mono fun u hu _ => hu
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set s := Metric.closedBall u₀ (δ / 2) ∩ s₁
  have hs : ∀ u ∈ s, _ := fun u hu =>
    hsub ⟨lt_of_le_of_lt (Metric.mem_closedBall.1 hu.1) (by linarith : δ / 2 < δ), hu.2⟩
  refine ⟨s, (isCompact_closedBall _ _).inter_right hs₁.isClosed,
    ⟨Metric.mem_closedBall_self (half_pos hδ).le, hu₀⟩,
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds _ (half_pos hδ))) hs₁n,
    ⟨{  centre := K.centre
        deriv := K.deriv
        invDeriv := K.invDeriv
        bulk_mem := fun u hu => K.bulk_mem u hu.2
        boundary_mem := fun u hu => K.boundary_mem u hu.2
        source_mem := fun u hu => K.source_mem u hu.2
        separated := fun u hu => K.separated u hu.2
        hasFDerivWithinAt := fun u hu => (K.hasFDerivWithinAt u hu.2).mono inter_subset_right
        injOn := K.injOn.mono inter_subset_right
        continuousOn := K.continuousOn.mono inter_subset_right
        continuousOn_deriv := K.continuousOn_deriv.mono inter_subset_right
        continuousOn_invDeriv := fun b => (K.continuousOn_invDeriv b).mono inter_subset_right
        position := fun u hu => K.position u hu.2
        position_deriv := fun u hu => K.position_deriv u hu.2
        invDeriv_deriv := fun u hu => K.invDeriv_deriv u hu.2
        base := chartPoint P c e u₀
        patch := patch
        shift := shift
        isPatch := fun p => (hpatch p).1
        patch_congr := fun p q h => ⟨hbase p q h, by simp [patch, h, hbase p q h, shift, y₀]⟩
        separated_base := fun u hu p q h => (hs u hu p).2.1 q h
        boundary_notMem := hbd
        mem_patch := fun u hu p => (hs u hu p).1
        seam_patch := fun p hp y hy => by
          simp only [patch, hp, if_true] at hy ⊢
          exact (hτ _ _ hp (K.source_mem u₀ hu₀ p)).2.2 y hy
        shift_patch := fun p hp => ⟨by simp [patch, hp], fun u hu => (hs u hu p).2.2 hp⟩ },
      fun p => rfl, fun p hp => ⟨K.source_mem u₀ hu₀ p, if_pos hp⟩⟩⟩

/-- **Coordinates at a seam exist** near every configuration. -/
theorem exists_seamCentring (hW : IsSeamHeight P seam W t)
    {u₀ : ConfigurationVector (n + 1) k m}
    (hb : ∀ v, u₀.1 v ∈ (extChartAt (𝓡∂ (n + 2)) (c v)).target)
    (he : ∀ b, u₀.2 b ∈ (extChartAt (𝓡 (n + 1)) (e b)).target) :
    ∃ s : Set (ConfigurationVector (n + 1) k m), IsCompact s ∧ u₀ ∈ s ∧
      s ∈ 𝓝[{u | ∀ v, u.1 v ∈ range (𝓡∂ (n + 2))}] u₀ ∧
      ∃ K : SeamCentring P seam W t c e s, ∀ p, K.base p = chartPoint P c e u₀ p := by
  have hex : ∀ z x : P.M, ∃ τ, x ∈ seam → x ∈ (extChartAt (𝓡∂ (n + 2)) z).source →
      IsStraightening P W t z x τ := fun z x => by
    by_cases h : x ∈ seam ∧ x ∈ (extChartAt (𝓡∂ (n + 2)) z).source
    swap
    · exact ⟨OpenPartialHomeomorph.refl _, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    obtain ⟨hxT, hT⟩ := hW.mem_straighteningDomain h.1 h.2
    obtain ⟨τ, hτ, hxτ, hτT, hheight⟩ := exists_straightPatch
      (l := EuclideanSpace.proj (0 : Fin (n + 2))) (e := EuclideanSpace.single 0 1) (by simp) hT
      ((hW.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm z)).contDiffOn.mono
        (inter_subset_left.trans interior_subset)) hxT (hW.fderiv_ne_zero h.1 h.2)
    exact ⟨τ, fun _ _ => ⟨hτ, hxτ, fun y hy => ⟨(hτT hy).1, (hτT hy).2, hheight y hy⟩⟩⟩
  choose τ hτ using hex
  obtain ⟨s, hs, hu, hsn, K, hK, -⟩ := exists_seamCentring_of_straightening hW τ hτ hb he
  exact ⟨s, hs, hu, hsn, K, hK⟩

end QuantisationTheory.BVBFV.ClusterLimit

end
