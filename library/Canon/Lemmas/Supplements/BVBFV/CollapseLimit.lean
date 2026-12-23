/-
The limit of a form on pairs at points that come together.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.InteriorLimit

/-!
# The limit at points that come together

The points of a cluster that collapses at an interior point `x` have relative positions.  When these
are linear functions of a parameter, the pull-back of a form on pairs to the parameters tends at
scale zero to the limit form of an edge at the difference of the two relative positions.  So the
limit form does not change under positive scalings, and its products over the edges of a graph are
integrable over the relative positions, whatever constant forms of the base they are multiplied by.

## Main results

* `Supplements.tendsto_pullback_collapse`: **the limit.**
* `Supplements.edgeLimit_smul`: **the scalings.**
* `Supplements.integrableOn_markedValue`: **the integrability.**

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements

open _root_.BVBFV _root_.QuantisationTheory.BVBFV

variable {n m : ℕ} {P : PolarisedManifold n} {η : P.PairForm m} {x : P.M}
  {α : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin m]→L[ℝ] ℝ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A point at the scale `t` near `x`, moved by `z.1`, with the relative position `r z.2`. -/
abbrev linearPoint (x : P.M) (r : F →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin (n + 1)) × F) : P.M :=
  (extChartAt (𝓡∂ (n + 1)) x).symm (extChartAt (𝓡∂ (n + 1)) x x + z.1 + t • r z.2)

/-- **The limit of a form on pairs at two points that come together**, whose relative positions are
linear in a parameter. -/
theorem tendsto_pullback_collapse (hx : (𝓡∂ (n + 1)).IsInteriorPoint x)
    (hα : IsClusterEdgeLimit η x α) (r s : F →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) {u : F}
    (hu : r u ≠ s u) :
    Tendsto (fun t => (show (EuclideanSpace ℝ (Fin (n + 1)) × F) [⋀^Fin m]→L[ℝ] ℝ from
        Manifold.pullback 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) × F)
          ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (fun z => (linearPoint x r t z, linearPoint x s t z)) η
          (0, u)))
      (𝓝[>] 0)
      (𝓝 ((α (s u - r u)).compContinuousLinearMap ((ContinuousLinearMap.fst ℝ _ F).prod
        ((s - r).comp (ContinuousLinearMap.snd ℝ _ F))))) := by
  -- the two points as the free points of a cluster of four
  let L : EuclideanSpace ℝ (Fin (n + 1)) × F →L[ℝ] InteriorSpace n 2 :=
    (ContinuousLinearMap.fst ℝ _ F).prod ((ContinuousLinearMap.pi fun i : Fin 2 =>
      (if i = 0 then r else s).comp (ContinuousLinearMap.snd ℝ _ F)).prod 0)
  let a : Fin (2 + 2) := Fin.succ (Fin.succ 0)
  let b : Fin (2 + 2) := Fin.succ (Fin.succ 1)
  have hnhds : (extChartAt (𝓡∂ (n + 1)) x).target ∈ 𝓝 (extChartAt (𝓡∂ (n + 1)) x x) :=
    mem_interior_iff_mem_nhds.1 ((ModelWithCorners.isInteriorPoint_iff).1 hx)
  have hd : ∀ v, ∀ᶠ t in 𝓝[>] (0 : ℝ), MDifferentiableAt 𝓘(ℝ, InteriorSpace n 2) (𝓡∂ (n + 1))
      (fun z => interiorPoints x 0 t z v) (L (0, u)) := by
    intro v
    let g : ℝ → InteriorSpace n 2 → EuclideanSpace ℝ (Fin (n + 1)) := fun t z =>
      extChartAt (𝓡∂ (n + 1)) x x + z.1 + t • interiorRelative 0 z.2 v
    have hg : ∀ t z, DifferentiableAt ℝ (g t) z := fun t z =>
      (((differentiableAt_fst).const_add _).add
        (((hasFDerivAt_interiorRelative 0 z.2 v).comp z hasFDerivAt_snd).differentiableAt.const_smul
          t))
    have ht : Tendsto (fun t => g t (L (0, u))) (𝓝[>] 0) (𝓝 (extChartAt (𝓡∂ (n + 1)) x x)) :=
      ((by fun_prop : Continuous fun t => g t (L (0, u))).tendsto' 0 _ (by simp [g, L])).mono_left
        nhdsWithin_le_nhds
    filter_upwards [ht.eventually (interior_mem_nhds.2 hnhds)] with t h
    exact (mfderiv_eq_of_eventuallyEq (hg t _) ((hg t _).continuousAt.preimage_mem_nhds
      (mem_interior_iff_mem_nhds.1 h)) EventuallyEq.rfl).1
  refine Tendsto.congr' ?_ ((tendsto_compContinuousLinearMap (hα 2 0 (L (0, u)).2 a b hu)
    (tendsto_const_nhds (x := L))).trans (le_of_eq (congrArg 𝓝 ?_)))
  · filter_upwards [hd a, hd b] with t ha hb
    have hL : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) × F) 𝓘(ℝ, InteriorSpace n 2)
      L (0, u) := L.differentiableAt.mdifferentiableAt
    have h := mfderiv_prodMk (ha.comp (0, u) hL) (hb.comp (0, u) hL)
    rw [mfderiv_comp _ ha hL, mfderiv_comp _ hb hL, mfderiv_eq_fderiv, L.fderiv] at h
    exact congrArg (fun A : EuclideanSpace ℝ (Fin (n + 1)) × F →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) =>
      (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin m]→L[ℝ] ℝ from
        η (linearPoint x r t (0, u), linearPoint x s t (0, u))).compContinuousLinearMap A) h.symm
  · rfl

/-- **The limit form of an edge is invariant under positive scalings.** -/
theorem edgeLimit_smul (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) (hα : IsClusterEdgeLimit η x α)
    {w : EuclideanSpace ℝ (Fin (n + 1))} (hw : w ≠ 0) {c : ℝ} (hc : 0 < c) :
    (α (c • w)).compContinuousLinearMap
      ((ContinuousLinearMap.fst ℝ _ _).prod (c • ContinuousLinearMap.snd ℝ _ _)) = α w := by
  let I := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1)))
  have h1 := tendsto_pullback_collapse hx hα 0 (c • I) (u := w)
    (by simpa [I] using (smul_ne_zero hc.ne' hw).symm)
  have h2 := (tendsto_pullback_collapse hx hα 0 I (u := w) (by simpa [I] using hw.symm)).comp
    (f := fun t : ℝ => t * c) (x := 𝓝[>] 0) (tendsto_nhdsWithin_iff.2
      ⟨((continuous_mul_const c).tendsto' 0 0 (zero_mul c)).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun t ht => mul_pos ht hc⟩)
  have hp : ∀ t, (fun z => (linearPoint x 0 t z, linearPoint x (c • I) t z)) =
      fun z => (linearPoint x 0 (t * c) z, linearPoint x I (t * c) z) := fun t =>
    funext fun z => by simp [linearPoint, I, smul_smul]
  simp only [hp] at h1
  have h := tendsto_nhds_unique h1 h2
  simp only [sub_zero, zero_apply, I] at h
  exact h

/-- The gauge data with the propagator `η` and no residual fields. -/
private def edgeData (η : P.PairForm n) : GaugeData n P.M P.N where
  incl := P.incl
  aPart := ∅
  Res := Empty
  deg := Empty.elim
  chi := fun r => r.elim
  chiDual := fun r => r.elim
  eta := η

/-- The factor of an edge which may carry the form `lam`. -/
private def edgeFactor {j q : ℕ} (lam : P.PairForm q) :
    Bool × (Fin (j + 2) × Fin (j + 2)) → PointFactor n (j + 2) 0 P.M P.N
  | (true, e) => PointFactor.pair (Sum.inl e.1) (Sum.inl e.2) q lam
  | (false, e) => PointFactor.edge (Sum.inl e.1) (Sum.inl e.2)

variable {j q d : ℕ} {lam : P.PairForm q} {κ : P.PairForm n}
  {μ : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ}
  {β : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}
  {L : List (Bool × (Fin (j + 2) × Fin (j + 2)))}

/-- The limit product of the edges alone is integrable, on vectors of the standard basis. -/
private theorem integrableOn_edges (hx : (𝓡∂ (n + 1)).IsInteriorPoint x)
    (hκ : IsSmoothOnTwoPoints P κ) (hlam : IsSmoothOnTwoPoints P lam)
    (hμ : IsClusterEdgeLimit lam x μ) (hβ : IsClusterEdgeLimit κ x β)
    (hL : ∀ e ∈ L, e.2.1 ≠ e.2.2) (ε : ℝ) (i : Fin d → Fin (n + 1)) :
    IntegrableOn (markedValue μ β [] L
      (fun a => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i a)) ε) (interiorDomain ε) := by
  have hS : ∀ f ∈ L.map (edgeFactor lam), f.IsRegular := by
    intro f hf
    obtain ⟨⟨b | b, e⟩, ha, rfl⟩ := List.mem_map.1 hf
    · exact fun h => hL _ ha (Sum.inl.inj h)
    · exact ⟨fun h => hL _ ha (Sum.inl.inj h), hlam⟩
  refine (integrableOn_clusterProduct (G := edgeData κ) rfl hκ hS hx ε i).congr_fun
    (fun u hu => ?_) (isOpen_interiorSliceDomain ε).measurableSet
  refine Tendsto.limUnder_eq ((tendsto_wedgeValue_map L (f := fun t e =>
    ((edgeFactor lam e).hom (edgeData κ) (interiorPoints x ε t (0, u)) fun b => b.elim0).comp
      (interiorPointsDeriv x ε t u)) (H := markedItemForm μ β ε u) (fun e he => ?_) _).congr
    fun t => ?_)
  · rcases e with ⟨b | b, e⟩
    · exact tendstoFactor_mk ((hβ j ε u e.1 e.2 (hu.ne (hL _ he))).congr fun t =>
        ContinuousAlternatingMap.ext fun _ => rfl)
    · exact tendstoFactor_mk ((hμ j ε u e.1 e.2 (hu.ne (hL _ he))).congr fun t =>
        ContinuousAlternatingMap.ext fun _ => rfl)
  · rw [clusterProduct, List.map_map, List.map_map]
    rfl

/-- **The limit product is integrable over the relative positions**, for any constant forms of the
base and any base vectors. -/
theorem integrableOn_markedValue (hx : (𝓡∂ (n + 1)).IsInteriorPoint x)
    (hκ : IsSmoothOnTwoPoints P κ) (hlam : IsSmoothOnTwoPoints P lam)
    (hμ : IsClusterEdgeLimit lam x μ) (hβ : IsClusterEdgeLimit κ x β)
    (hL : ∀ e ∈ L, e.2.1 ≠ e.2.2) (A : List (HomForm (EuclideanSpace ℝ (Fin (n + 1)))))
    (v : Fin d → EuclideanSpace ℝ (Fin (n + 1))) (ε : ℝ) :
    IntegrableOn (markedValue μ β A L v ε) (interiorDomain ε) := by
  rcases lt_or_ge d (degreeSum A) with hd | hd
  · exact (integrableOn_zero (α := ConfigurationVector n j 1)).congr_fun
      (fun u _ => (wedgeValue_append_frame_eq_zero A _ hd v _).symm)
      (isOpen_interiorSliceDomain ε).measurableSet
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hd
    obtain ⟨coef, hc⟩ := exists_coefficients (q := c)
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
      (baseProduct (wedgeForm (degreeSum A) A) (ContinuousLinearMap.id ℝ _) v)
    have key : ∀ u, markedValue μ β A L v ε u = ∑ i, coef i * markedValue μ β [] L
        (fun a => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i a)) ε u := by
      intro u
      have h := (wedgeValue_append_frame A (L.map (markedItemForm μ β ε u))
        (ContinuousLinearMap.id ℝ _) rfl v (interiorFrame n j)).trans (hc _)
      simp only [fibreContraction_apply] at h
      refine Eq.trans (congrArg (fun B => wedgeValue (_ ++ B) _) ?_) h
      exact ((List.map_congr_left fun a _ => rfl).trans (List.map_id _)).symm
    exact (integrable_finsetSum _ fun i _ =>
      (integrableOn_edges hx hκ hlam hμ hβ hL ε i).const_mul (coef i)).congr
        (Eventually.of_forall fun u => (key u).symm)

end Supplements
