/-
The last bulk point of configurations in a patch.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.BulkPoint.ChangeOfVariables
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Global.Forms
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Global.PointFibre
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.HalfSpaceRelabel
import Canon.Lemmas.RibbonGraph.Cutoff

/-!
# The last bulk point in a patch

A form with logarithmic corners, read in a patch with the last bulk point as the new point of
configurations in the half space, has the integrand of its integral over the half space equal to
the density in the last bulk point, read in the chart of the patch there.  Patches agreeing near
given points reach all points of the manifold, and weights on the half space extend to the space.

## Main definitions

* `QuantisationTheory.BVBFV.bulkSplit`: the last bulk point as the new point.
* `QuantisationTheory.BVBFV.Patch.splitForm`: a form read in a patch with this numbering.

## Main results

* `QuantisationTheory.BVBFV.Patch.fibreIntegrand_splitForm`
* `QuantisationTheory.BVBFV.Patch.exists_piece`
* `QuantisationTheory.BVBFV.exists_halfSpace_weight`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open BVBFV (ConfigurationVector PolarisedManifold horizontalLift horizontalPart horizontalProj
  horizontalProj_eq_horizontalPart horizontalPart_horizontalLift horizontalLift_horizontalPart
  frameContraction)
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n K m q : ℕ} {Q : PolarisedManifold n}

/-- The last bulk point as the new point. -/
def bulkSplit (K m : ℕ) : Fin (K + 1) ⊕ Fin m ≃ Option (Fin K ⊕ Fin m) where
  toFun := Sum.elim (Fin.lastCases none fun v => some (Sum.inl v)) fun b => some (Sum.inr b)
  invFun o := o.elim (Sum.inl (Fin.last K)) (Sum.map Fin.castSucc id)
  left_inv := by
    rintro (v | b)
    · refine Fin.lastCases ?_ (fun v => ?_) v <;> simp
    · rfl
  right_inv := by
    rintro (_ | v | b) <;> simp

theorem bulkSplit_mem_wall (i : Fin (K + 1) ⊕ Fin m) :
    bulkSplit K m i ∈ (boundaryWall K m).map Embedding.some ↔ i ∈ boundaryWall (K + 1) m := by
  rcases i with v | b
  · refine Fin.lastCases ?_ (fun v => ?_) v <;> simp [bulkSplit]
  · simp [bulkSplit]

/-- Velocities projected to the hyperplane have the same horizontal parts. -/
theorem horizontalProj_hyperplaneProjection (v : EuclideanSpace ℝ (Fin (n + 1))) :
    horizontalProj n (hyperplaneProjection n v) = horizontalProj n v := by
  ext i
  simp [horizontalPart, hyperplaneProjection, Fin.succ_ne_zero]

namespace Patch

variable (C : Patch Q)
  (γ : (Fin (K + 1) → Q.M) → (Fin m → Q.N) →
    ConfigurationVector n (K + 1) m [⋀^Fin (q + (n + 1))]→L[ℝ] ℝ)

/-- A form read in a patch, the last bulk point as the new one. -/
def splitForm (X : Option (Fin K ⊕ Fin m) → EuclideanSpace ℝ (Fin (n + 1))) :
    (Option (Fin K ⊕ Fin m) → EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin (q + (n + 1))]→L[ℝ] ℝ :=
  (C.modelForm γ (X ∘ bulkSplit K m)).compContinuousLinearMap
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (bulkSplit K m i))

variable {γ}

/-- It has logarithmic corners with the form. -/
theorem isHalfSpaceLogForm_splitForm (hγ : IsBulkLogForm γ) :
    IsHalfSpaceLogForm ((boundaryWall K m).map Embedding.some) C.domain (C.splitForm γ) :=
  (hγ C).relabel (bulkSplit K m) bulkSplit_mem_wall

variable (γ)

/-- It sees horizontal velocities only of the points on the hyperplane. -/
theorem splitForm_wallTangent (X : Option (Fin K ⊕ Fin m) → EuclideanSpace ℝ (Fin (n + 1))) :
    (C.splitForm γ X).compContinuousLinearMap
        (wallTangent ((boundaryWall K m).map Embedding.some) n) = C.splitForm γ X := by
  refine ContinuousAlternatingMap.ext fun w => ?_
  refine congrArg (γ _ _) (funext fun i => Prod.ext (funext fun v => ?_) (funext fun b => ?_))
  · refine congrArg (C.tangentMap _) ?_
    show wallTangent ((boundaryWall K m).map Embedding.some) n (w i)
      (bulkSplit K m (Sum.inl v)) = w i (bulkSplit K m (Sum.inl v))
    simp only [wallTangent, ContinuousLinearMap.pi_apply]
    rw [if_neg fun h => absurd ((bulkSplit_mem_wall (Sum.inl v)).1 h) (by simp)]
    rfl
  · refine congrArg (C.tangentMapN _) ?_
    show horizontalProj n (wallTangent ((boundaryWall K m).map Embedding.some) n (w i)
      (bulkSplit K m (Sum.inr b))) = _
    simp only [wallTangent, ContinuousLinearMap.pi_apply]
    rw [if_pos ((bulkSplit_mem_wall (Sum.inr b)).2 (by simp))]
    exact horizontalProj_hyperplaneProjection _

/-- Off the hyperplane the differential of the map is the change of coordinates of its chart. -/
theorem tangentMap_eq {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} {x₀ : Q.M}
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hU : IsOpen U)
    (hC : ∀ u' ∈ U, 0 ≤ u' 0 → u' - v ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target ∧
      C.toM u' = (extChartAt (𝓡∂ (n + 1)) x₀).symm (u' - v))
    {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : u ∈ U) (h0 : 0 < u 0) :
    C.tangentMap u = tangentCoordChange (𝓡∂ (n + 1)) x₀ (C.toM u) (C.toM u) := by
  have hH : {u' : EuclideanSpace ℝ (Fin (n + 1)) | 0 < u' 0} ∈ 𝓝 u :=
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).mem_nhds h0
  have hev : ∀ᶠ u' in 𝓝 u, u' ∈ U ∧ 0 ≤ u' 0 := by
    filter_upwards [hU.mem_nhds hu, hH] with u' h h' using ⟨h, le_of_lt h'⟩
  have h := (_root_.BVBFV.mfderiv_eq_of_eventuallyEq (f := C.toM) (g := fun u' => u' - v) (z := u)
    (x₀ := x₀) (differentiable_id.sub_const v u) (hev.mono fun u' h => (hC u' h.1 h.2).1)
    (hev.mono fun u' h => (hC u' h.1 h.2).2)).2
  rw [fderiv_sub_const, fderiv_fun_id, ContinuousLinearMap.comp_id] at h
  exact (mfderivWithin_of_mem_nhds (mem_of_superset hH fun u' (h' : 0 < u' 0) => h'.le)).trans h

/-- **The integrand over the new point is the density in the chart of the patch.** -/
theorem fibreIntegrand_splitForm {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} {x₀ : Q.M}
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hU : IsOpen U)
    (hC : ∀ u' ∈ U, 0 ≤ u' 0 → u' - v ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target ∧
      C.toM u' = (extChartAt (𝓡∂ (n + 1)) x₀).symm (u' - v))
    {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : u ∈ U) (h0 : 0 < u 0)
    (ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (X : Fin K ⊕ Fin m → EuclideanSpace ℝ (Fin (n + 1))) :
    fibreIntegrand ρ (C.splitForm γ) X u =
      (ρ u • pointContraction γ (C.bulkPoints X) (C.boundaryPoints X)
        ((extChartAt (𝓡∂ (n + 1)) x₀).symm (u - v))
        (fun l => tangentCoordChange (𝓡∂ (n + 1)) x₀
          ((extChartAt (𝓡∂ (n + 1)) x₀).symm (u - v))
          ((extChartAt (𝓡∂ (n + 1)) x₀).symm (u - v))
          (EuclideanSpace.single l 1))).compContinuousLinearMap (C.configurationDeriv X) := by
  rw [← (hC u hu h0.le).2, ← C.tangentMap_eq hU hC hu h0]
  refine ContinuousAlternatingMap.ext fun w => congrArg (ρ u * ·) ?_
  show C.splitForm γ (insertPoint u X) (Fin.append (oldPointsInclusion _ n ∘ w)
      (newPointFrame _ n)) =
    γ (Fin.snoc (C.bulkPoints X) (C.toM u)) (C.boundaryPoints X)
      (Fin.append (oldPointsVelocity n K m ∘ C.configurationDeriv X ∘ w)
        (newPointVelocity n K m ∘ fun l => C.tangentMap u (EuclideanSpace.single l 1)))
  have hb : C.bulkPoints (K := K + 1) (insertPoint u X ∘ bulkSplit K m) =
      Fin.snoc (C.bulkPoints X) (C.toM u) := funext fun j => by
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [bulkPoints, bulkSplit, insertPoint]
  simp only [splitForm, modelForm, ContinuousAlternatingMap.compContinuousLinearMap_apply, hb]
  refine congrArg (γ _ _) (funext fun a => ?_)
  refine Fin.addCases (fun i => ?_) (fun l => ?_) a
  · simp only [comp_apply, Fin.append_left]
    refine Prod.ext (funext fun j => ?_) rfl
    refine Fin.lastCases ?_ (fun j => ?_) j <;>
      simp [configurationDeriv, oldPointsVelocity, oldPointsInclusion, bulkSplit, insertPoint]
  · simp only [comp_apply, Fin.append_right]
    refine Prod.ext (funext fun j => ?_) (funext fun b => ?_)
    · refine Fin.lastCases ?_ (fun j => ?_) j <;>
        simp [configurationDeriv, newPointVelocity, newPointFrame, bulkSplit, insertPoint]
    · simp [configurationDeriv, newPointVelocity, newPointFrame, bulkSplit,
        -horizontalProj_eq_horizontalPart]

/-- The velocities in a patch reach all tangent vectors of configurations. -/
theorem surjective_configurationDeriv {X : Fin K ⊕ Fin m → EuclideanSpace ℝ (Fin (n + 1))}
    (hX : ∀ i, X i ∈ C.domain) (hbulk : ∀ v, 0 < X (Sum.inl v) 0)
    (hwall : ∀ b, X (Sum.inr b) 0 = 0) : Surjective (C.configurationDeriv X) := by
  have htcc : ∀ (x₀ p : Q.M), p ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source →
      Injective (tangentCoordChange (𝓡∂ (n + 1)) x₀ p p) := fun x₀ p hp =>
    fun a b h => by
      have h' := congrArg (tangentCoordChange (𝓡∂ (n + 1)) p x₀ p) h
      rwa [tangentCoordChange_comp (I := 𝓡∂ (n + 1)) ⟨⟨hp, mem_extChartAt_source p⟩, hp⟩,
        tangentCoordChange_comp (I := 𝓡∂ (n + 1)) ⟨⟨hp, mem_extChartAt_source p⟩, hp⟩,
        tangentCoordChange_self (I := 𝓡∂ (n + 1)) hp,
        tangentCoordChange_self (I := 𝓡∂ (n + 1)) hp] at h' 
  have hbs : ∀ v, Surjective (C.tangentMap (X (Sum.inl v))) := fun v => by
    obtain ⟨x₀, w, O, hO, huO, -, hC⟩ := C.exists_chart _ (hX _) (hbulk v).le
    refine LinearMap.injective_iff_surjective.1 ?_
    rw [C.tangentMap_eq hO hC huO (hbulk v)]
    refine htcc _ _ ?_
    rw [(hC _ huO (hbulk v).le).2]
    exact (extChartAt _ _).map_target (hC _ huO (hbulk v).le).1
  have hns : ∀ b, Surjective (C.tangentMapN (horizontalPart (X (Sum.inr b)))) := fun b => by
    obtain ⟨x₀, w, O, hO, huO, -, hC⟩ := C.exists_chart _ (hX _) (hwall b).ge
    refine LinearMap.injective_iff_surjective.1 ?_
    set h := horizontalPart (X (Sum.inr b))
    have hl : horizontalLift n h = X (Sum.inr b) := horizontalLift_horizontalPart (hwall b)
    have hd : horizontalLift n h ∈ C.domain := hl.symm ▸ hX _
    have hev : ∀ᶠ h' in 𝓝 h, horizontalLift n h' ∈ O ∧ horizontalLift n h' ∈ C.domain :=
      ((horizontalLift n).continuous.tendsto h).eventually
        ((hO.inter C.isOpen_domain).mem_nhds ⟨hl.symm ▸ huO, hd⟩)
    have hz : ∀ h', horizontalLift n h' ∈ O → 0 ≤ horizontalLift n h' 0 := fun h' _ => by simp
    have h1 := (_root_.BVBFV.mfderiv_eq_of_eventuallyEq (f := Q.incl ∘ C.toN)
      (g := fun h' => horizontalLift n h' - w) (z := h) (x₀ := x₀)
      ((horizontalLift n).differentiableAt.sub_const w)
      (hev.mono fun h' hh => (hC _ hh.1 (hz h' hh.1)).1)
      (hev.mono fun h' hh => (C.incl_toN h' hh.2).trans (hC _ hh.1 (hz h' hh.1)).2)).2
    rw [fderiv_sub_const, (horizontalLift n).fderiv] at h1
    have h2 := mfderiv_comp h (Q.smooth_incl.mdifferentiableAt (by simp))
      ((C.contMDiffAt_toN h hd).mdifferentiableAt (by simp))
    intro a a' ha
    have h3 := (DFunLike.congr_fun h1 a).symm.trans ((DFunLike.congr_fun h2 a).trans
      ((congrArg (mfderiv (𝓡 n) (𝓡∂ (n + 1)) Q.incl (C.toN h)) ha).trans
        ((DFunLike.congr_fun h2 a').symm.trans (DFunLike.congr_fun h1 a'))))
    refine HasLeftInverse.injective ⟨horizontalPart, horizontalPart_horizontalLift⟩
      (htcc x₀ _ ?_ h3)
    show Q.incl (C.toN h) ∈ _
    rw [C.incl_toN h hd, hl, (hC _ huO (hwall b).ge).2]
    exact (extChartAt _ _).map_target (hC _ huO (hwall b).ge).1
  intro z
  choose a ha using fun v => hbs v (z.1 v)
  choose a' ha' using fun b => hns b (z.2 b)
  refine ⟨Sum.elim a fun b => horizontalLift n (a' b), Prod.ext (funext ha) (funext fun b => ?_)⟩
  refine Eq.trans ?_ (ha' b)
  simp [configurationDeriv]

/-- Patches which agree near the points of a configuration read it in the same way. -/
theorem configuration_congr {C' : Patch Q} {O : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hO : IsOpen O) (hM : ∀ u ∈ O, C'.toM u = C.toM u)
    (hN : ∀ h, horizontalLift n h ∈ O → C'.toN h = C.toN h)
    {X : Fin K ⊕ Fin m → EuclideanSpace ℝ (Fin (n + 1))} (hX : ∀ i, X i ∈ O)
    (hwall : ∀ b, X (Sum.inr b) 0 = 0) :
    C'.bulkPoints X = C.bulkPoints X ∧ C'.boundaryPoints X = C.boundaryPoints X ∧
      C'.configurationDeriv X = C.configurationDeriv X := by
  have hl : ∀ b, horizontalLift n (horizontalPart (X (Sum.inr b))) ∈ O := fun b => by
    rw [horizontalLift_horizontalPart (hwall b)]
    exact hX _
  refine ⟨funext fun v => hM _ (hX _), funext fun b => hN _ (hl b),
    ContinuousLinearMap.ext fun w => Prod.ext (funext fun v => ?_) (funext fun b => ?_)⟩
  · have h : C'.tangentMap (X (Sum.inl v)) = C.tangentMap (X (Sum.inl v)) :=
      (Filter.EventuallyEq.mfderivWithin_eq (mem_of_superset
        (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds (hX _))) fun u hu => hM u hu) (hM _ (hX _)))
    exact DFunLike.congr_fun h _
  · have h : C'.tangentMapN (horizontalPart (X (Sum.inr b))) =
        C.tangentMapN (horizontalPart (X (Sum.inr b))) :=
      Filter.EventuallyEq.mfderiv_eq (mem_of_superset
        (((horizontalLift n).continuous.tendsto _) (hO.mem_nhds (hl b))) fun h hh => hN h hh)
    exact DFunLike.congr_fun h _

/-- **A patch which agrees near given points and has a given one in a chart.** -/
theorem exists_piece (hn : 1 ≤ n) (hN : Nonempty Q.N) {A : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hA : A.Finite) (hAC : ∀ a ∈ A, a ∈ C.domain ∧ 0 ≤ a 0) (p : Q.M) :
    ∃ (C' : Patch Q) (O U : Set (EuclideanSpace ℝ (Fin (n + 1)))) (x₀ : Q.M)
      (v : EuclideanSpace ℝ (Fin (n + 1))),
      IsOpen O ∧ A ⊆ O ∧ O ⊆ C'.domain ∧ (∀ u ∈ O, C'.toM u = C.toM u) ∧
      (∀ h, horizontalLift n h ∈ O → C'.toN h = C.toN h) ∧
      IsOpen U ∧ U ⊆ C'.domain ∧ v 0 = 0 ∧
      (∀ u' ∈ U, 0 ≤ u' 0 → u' - v ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target ∧
        C'.toM u' = (extChartAt (𝓡∂ (n + 1)) x₀).symm (u' - v)) ∧
      p ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source ∧
      extChartAt (𝓡∂ (n + 1)) x₀ p + v ∈ U := by
  obtain ⟨C', O, hO, hAO, -, hOC', hM, hN', u, hu, hu0, hup⟩ := C.exists_patch_insert hn hN hA hAC p
  obtain ⟨x₀, v, U, hU, huU, hv, hC⟩ := C'.exists_chart u hu hu0
  obtain ⟨ht, he⟩ := hC u huU hu0
  have hp : p = (extChartAt (𝓡∂ (n + 1)) x₀).symm (u - v) := hup.symm.trans he
  refine ⟨C', O, U ∩ C'.domain, x₀, v, hO, hAO, hOC', hM, hN', hU.inter C'.isOpen_domain,
    inter_subset_right, hv, fun u' hu' => hC u' hu'.1, hp ▸ (extChartAt _ _).map_target ht, ?_⟩
  rw [hp, (extChartAt _ _).right_inv ht, sub_add_cancel]
  exact ⟨huU, hu⟩

end Patch

/-- A weight on the half space with support in a compact part of an open set extends to a smooth
weight with compact support there. -/
theorem exists_halfSpace_weight {U L : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U)
    (hL : IsCompact L) (hLU : L ⊆ U) {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U ∩ {u | 0 ≤ u 0}))
    (hz : ∀ u ∈ U, 0 ≤ u 0 → u ∉ L → f u = 0) :
    ∃ ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
      tsupport ρ ⊆ U ∧ ∀ u, 0 ≤ u 0 → ρ u = U.indicator f u := by
  classical
  set H := {u : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ u 0}
  have hf₁ : ContDiffOn ℝ ∞ (U.indicator f) H := fun u hu => by
    by_cases huU : u ∈ U
    · exact ((hf u ⟨huU, hu⟩).mono_of_mem_nhdsWithin (inter_mem (mem_nhdsWithin_of_mem_nhds
        (hU.mem_nhds huU)) self_mem_nhdsWithin)).congr_of_eventuallyEq
          (mem_of_superset (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds huU)) fun w hw =>
            indicator_of_mem hw f) (indicator_of_mem huU f)
    · refine (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        (indicator_of_notMem huU f)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (hL.isClosed.isOpen_compl.mem_nhds fun h => huU (hLU h))] with w hwH hw
      by_cases hwU : w ∈ U
      · rw [indicator_of_mem hwU, hz w hwU hwH hw]
      · exact indicator_of_notMem hwU f
  -- extend across the hyperplane
  let a : (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) := fun x =>
    horizontalLift n x.2 + x.1 0 • EuclideanSpace.single 0 1
  let b : EuclideanSpace ℝ (Fin (n + 1)) → (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin n) := fun u =>
    (fun _ => u 0, horizontalProj n u)
  have ha : ContDiff ℝ ∞ a := by fun_prop
  have hb : ContDiff ℝ ∞ b := by fun_prop
  obtain ⟨g, hg, hge⟩ := exists_contDiff_eqOn_orthant 1 (EuclideanSpace ℝ (Fin n)) ℝ
    (U.indicator f ∘ a) (hf₁.comp ha.contDiffOn fun x hx => by
      simpa [H, a] using hx 0)
  obtain ⟨L', hL', hLL', hL'U⟩ := exists_compact_between hL hU hLU
  obtain ⟨χ, hχ, -, h1, h0⟩ := exists_contDiff_one_nhds_of_subset_interior hL.isClosed hLL'
  have hsupp : tsupport χ ⊆ L' :=
    closure_minimal (fun w hw => by_contra fun h => hw (h0 w h)) hL'.isClosed
  refine ⟨fun u => χ u * g (b u), hχ.mul (hg.comp hb),
    HasCompactSupport.mul_right (IsCompact.of_isClosed_subset hL' (isClosed_tsupport _) hsupp),
    (tsupport_mul_subset_left.trans hsupp).trans hL'U, fun u hu => ?_⟩
  have hab : a (b u) = u := _root_.BVBFV.horizontalLift_add_vertical u
  show χ u * g (b u) = _
  rw [hge (x := b u) (fun _ => hu), comp_apply, hab]
  by_cases huL : u ∈ L
  · rw [h1.self_of_nhdsSet u huL, one_mul]
  · by_cases huU : u ∈ U
    · rw [indicator_of_mem huU, hz u huU hu huL, mul_zero]
    · rw [indicator_of_notMem huU, mul_zero]

end QuantisationTheory.BVBFV

end
