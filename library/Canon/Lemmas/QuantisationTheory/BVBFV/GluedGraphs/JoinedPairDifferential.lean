/-
The joined propagator off the seam of a glued manifold.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CrossBoundary
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CrossDifferential
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedDifferential
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.LeafKernel

/-!
# The joined propagator off the seam

Off the seam the pairs of points of a glued manifold are pairs of points of the pieces.  The joined
propagator pulls back to the propagators of the pieces, to the propagator between them and to zero,
so it is smooth at pairs of distinct points, and its differential is the kernel of the joined
representatives.

## Main results

* `QuantisationTheory.BVBFV.IsJoinedForms.isSmoothFormOn_eta`: smoothness.
* `QuantisationTheory.BVBFV.IsJoinedForms.extDeriv_eta`: the differential.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology
open _root_.BVBFV Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {k : ℕ}

/-- **Forms smooth on an open set that agree at its interior points agree on it**, for any
model. -/
theorem eq_of_eq_isInteriorPoint {U : Set M} (hU : IsOpen U)
    {η η' : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
    (h : Manifold.IsSmoothFormOn I U η) (h' : Manifold.IsSmoothFormOn I U η')
    (he : ∀ x ∈ U, I.IsInteriorPoint x → η x = η' x) {x : M} (hx : x ∈ U) : η x = η' x := by
  set e := extChartAt I x
  have hN : interior (range I) ∩ (e.target ∩ e.symm ⁻¹' U) ∈ 𝓝[interior (range I)] (e x) := by
    refine inter_mem self_mem_nhdsWithin (nhdsWithin_mono _ interior_subset ?_)
    refine inter_mem (extChartAt_target_mem_nhdsWithin x) (mem_nhdsWithin_of_mem_nhds ?_)
    refine (continuousAt_extChartAt_symm x).preimage_mem_nhds (hU.mem_nhds ?_)
    rwa [extChartAt_to_inv]
  have hne : (𝓝[interior (range I)] (e x)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (I.range_subset_closure_interior (mem_range_self _))
  have hv : ∀ u ∈ interior (range I) ∩ (e.target ∩ e.symm ⁻¹' U),
      Manifold.formInChartB I x η u = Manifold.formInChartB I x η' u := by
    intro u hu
    have hint : I.IsInteriorPoint (e.symm u) := by
      have hsrc := e.map_target hu.2.1
      rw [extChartAt_source] at hsrc
      rw [ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := (∞ : ℕ∞ω)) (by simp)
        (chart_mem_atlas _ x) hsrc]
      show e (e.symm u) ∈ _
      rw [e.right_inv hu.2.1]
      refine interior_maximal (t := interior (range I) ∩
        I.symm ⁻¹' (chartAt H x).target) (fun w hw => ?_)
        (isOpen_interior.inter ((chartAt H x).open_target.preimage I.continuous_symm)) ?_
      · show w ∈ (extChartAt I x).target
        rw [extChartAt_target]
        exact ⟨hw.2, interior_subset hw.1⟩
      · have h0 : u ∈ (extChartAt I x).target := hu.2.1
        rw [extChartAt_target] at h0
        exact ⟨hu.1, h0.1⟩
    exact congrArg (fun a : E [⋀^Fin k]→L[ℝ] ℝ => a.compContinuousLinearMap
      (tangentCoordChange I x (e.symm u) (e.symm u))) (he _ hu.2.2 hint)
  have hd := tendsto_nhds_unique_of_eventuallyEq
    ((h x hx).continuousWithinAt.mono interior_subset).tendsto
    ((h' x hx).continuousWithinAt.mono interior_subset).tendsto (eventually_of_mem hN hv)
  exact ContinuousAlternatingMap.ext fun v => (Manifold.formInChart_self x η v).symm.trans
    ((congrArg (fun a : E [⋀^Fin k]→L[ℝ] ℝ => a v) hd).trans
      (Manifold.formInChart_self x η' v))

/-- An external product of forms smooth on two sets is smooth on their product. -/
theorem isSmoothFormOn_externalWedge {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] {U : Set M} {V : Set N}
    (hU : IsOpen U) (hV : IsOpen V) {i : ℕ}
    {θ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
    {φ : (y : N) → TangentSpace J y [⋀^Fin i]→L[ℝ] ℝ}
    (hθ : Manifold.IsSmoothFormOn I U θ) (hφ : Manifold.IsSmoothFormOn J V φ) :
    Manifold.IsSmoothFormOn (I.prod J) (U ×ˢ V) (externalWedge θ φ) := by
  obtain ⟨B, hB⟩ := Manifold.WedgeAlgebra.exists_continuousBilinear_wedgeAt (E := E × E')
    (A := ℝ) (p := k) (q := i)
  intro z hz
  have h₁ := hθ.pullback (I := I.prod J) (f := (Prod.fst : M × N → M)) (hU.prod hV)
    (fun _ _ => contMDiffAt_fst) (fun _ h => h.1) z hz
  have h₂ := hφ.pullback (I := I.prod J) (f := (Prod.snd : M × N → N)) (hU.prod hV)
    (fun _ _ => contMDiffAt_snd) (fun _ h => h.2) z hz
  refine ((B.contDiff.comp_contDiffWithinAt h₁).clm_apply h₂).congr (fun w _ => ?_) ?_
  all_goals rw [externalWedge, Manifold.WedgeAlgebra.formInChartB_wedgeForms, Function.comp_apply,
    hB]

/-- Renaming the degree keeps smoothness. -/
theorem isSmoothFormOn_castForm {U : Set M} {p : ℕ} (h : k = p)
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (hη : Manifold.IsSmoothFormOn I U η) :
    Manifold.IsSmoothFormOn I U (castForm h η) := by
  subst h
  exact hη

end General

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n}

/-- The kernel of two families of forms pulled back along maps of the two points. -/
theorem pullback_leafKernel_apply {ι : Type*} [Fintype ι] (deg : ι → ℕ) (hdeg : ∀ r, deg r ≤ n + 1)
    (χ : (r : ι) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (deg r)]→L[ℝ] ℝ)
    (χ' : (r : ι) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - deg r)]→L[ℝ] ℝ)
    {f : P₁.M → P.M} {g : P₂.M → P.M} {x : P₁.M} {y : P₂.M}
    (hf : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f x)
    (hg : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) g y)
    (w : Fin (n + 1) → PointVector n × PointVector n) :
    Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map f g) (leafKernel deg hdeg χ χ') (x, y) w =
      ∑ r, (-1) ^ (n + (n + 1) * deg r) * crossValue
        (show PointVector n [⋀^Fin (deg r)]→L[ℝ] ℝ from
          Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f (χ r) x)
        (show PointVector n [⋀^Fin (n + 1 - deg r)]→L[ℝ] ℝ from
          Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) g (χ' r) y) w := by
  refine (Manifold.pullback_apply _ _ _ _).trans ((leafKernel_apply _ _ _ _ _ _).trans ?_)
  refine Finset.sum_congr rfl fun r _ => congrArg _ ?_
  refine Eq.trans ?_ ((crossValue_comp
    (show PointVector n [⋀^Fin (deg r)]→L[ℝ] ℝ from χ r (f x))
    (show PointVector n [⋀^Fin (n + 1 - deg r)]→L[ℝ] ℝ from χ' r (g y))
    ((show PointVector n →L[ℝ] PointVector n from
      mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f x).comp
        (ContinuousLinearMap.fst ℝ (PointVector n) (PointVector n)))
    ((show PointVector n →L[ℝ] PointVector n from
      mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) g y).comp
        (ContinuousLinearMap.snd ℝ (PointVector n) (PointVector n))) w).trans ?_)
  · refine congrArg (crossValue _ _) (funext fun i => ?_)
    rw [mfderiv_prodMap (p := (x, y)) hf hg]
    rfl
  · rfl

variable {G : BoundaryGluing P₁ P₂ P}
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂}
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta : P.PairForm n} (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta)
include hJ

/-- The propagator pulled back to pairs of the first piece. -/
theorem IsJoinedForms.pullback_eta_fst {p : P₁.M × P₁.M} (h₁ : p.1 ∉ range (seamPointFst G))
    (h₂ : p.2 ∉ range (seamPointFst G)) :
    Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map (G.fold ∘ Sum.inl) (G.fold ∘ Sum.inl)) eta p =
      c₁.gaugeData.eta p := by
  refine ContinuousAlternatingMap.ext fun v => (Manifold.pullback_apply _ _ _ _).trans ?_
  rw [mfderiv_prodMap ((isLocalDiffeomorphAt_fold_inl G h₁).mdifferentiableAt (by simp))
    ((isLocalDiffeomorphAt_fold_inl G h₂).mdifferentiableAt (by simp))]
  exact congrArg (fun a : (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ => a v)
    (hJ.eta_fst p.1 p.2 h₁ h₂)

/-- The propagator pulled back to pairs of the second piece. -/
theorem IsJoinedForms.pullback_eta_snd {p : P₂.M × P₂.M} (h₁ : p.1 ∉ range (seamPointSnd G))
    (h₂ : p.2 ∉ range (seamPointSnd G)) :
    Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map (G.fold ∘ Sum.inr) (G.fold ∘ Sum.inr)) eta p =
      c₂.gaugeData.eta p := by
  refine ContinuousAlternatingMap.ext fun v => (Manifold.pullback_apply _ _ _ _).trans ?_
  rw [mfderiv_prodMap ((isLocalDiffeomorphAt_fold_inr G h₁).mdifferentiableAt (by simp))
    ((isLocalDiffeomorphAt_fold_inr G h₂).mdifferentiableAt (by simp))]
  exact congrArg (fun a : (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ => a v)
    (hJ.eta_snd p.1 p.2 h₁ h₂)

/-- The propagator pulled back to pairs from the second piece to the first. -/
theorem IsJoinedForms.pullback_eta_cross {p : P₂.M × P₁.M} (h₁ : p.1 ∉ range (seamPointSnd G))
    (h₂ : p.2 ∉ range (seamPointFst G)) :
    Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map (G.fold ∘ Sum.inr) (G.fold ∘ Sum.inl)) eta p =
      crossPairForm G c₁ c₂ p := by
  refine ContinuousAlternatingMap.ext fun v => (Manifold.pullback_apply _ _ _ _).trans ?_
  rw [mfderiv_prodMap ((isLocalDiffeomorphAt_fold_inr G h₁).mdifferentiableAt (by simp))
    ((isLocalDiffeomorphAt_fold_inl G h₂).mdifferentiableAt (by simp))]
  exact congrArg (fun a : (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ => a v)
    (hJ.eta_cross p.1 p.2 h₁ h₂)

/-- The propagator pulled back to pairs from the first piece to the second vanishes. -/
theorem IsJoinedForms.pullback_eta_opposite {p : P₁.M × P₂.M}
    (h₁ : p.1 ∉ range (seamPointFst G)) (h₂ : p.2 ∉ range (seamPointSnd G)) :
    Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map (G.fold ∘ Sum.inl) (G.fold ∘ Sum.inr)) eta p = 0 := by
  refine ContinuousAlternatingMap.ext fun v => (Manifold.pullback_apply _ _ _ _).trans ?_
  exact congrArg (fun a : (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ => a _)
    (hJ.eta_opposite p.1 p.2 h₁ h₂)

/-- **The joined propagator is smooth at pairs of distinct points off the seam.** -/
theorem IsJoinedForms.isSmoothFormOn_eta :
    Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (((range G.seam)ᶜ ×ˢ (range G.seam)ᶜ) ∩ {x | x.1 ≠ x.2}) eta := by
  have ho₁ := (isClosed_range_seamPointFst G).isOpen_compl
  have ho₂ := (isClosed_range_seamPointSnd G).isOpen_compl
  rintro ⟨a, b⟩ ⟨⟨ha, hb⟩, hne⟩
  rcases exists_fold_eq_of_notMem_seam G ha with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;>
    rcases exists_fold_eq_of_notMem_seam G hb with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · refine isSmoothFormOn_image_of_pullback_eq
      (U := ((range (seamPointFst G))ᶜ ×ˢ (range (seamPointFst G))ᶜ) ∩ {p | p.1 ≠ p.2})
      ((ho₁.prod ho₁).inter isClosed_diagonal.isOpen_compl)
      (fun p hp => (isLocalDiffeomorphAt_fold_inl G hp.1.1).prodMap
        (isLocalDiffeomorphAt_fold_inl G hp.1.2))
      (θ := c₁.gaugeData.eta) (fun p hp => gf₁.isPropagator.1.contDiffWithinAt p hp.2)
      (fun p hp => hJ.pullback_eta_fst hp.1.1 hp.1.2) _
      ⟨(x, y), ⟨⟨hx, hy⟩, fun h => hne (congrArg (fun z => G.fold (Sum.inl z)) h)⟩, rfl⟩
  · exact isSmoothFormOn_image_of_pullback_eq (ho₁.prod ho₂)
      (fun p hp => (isLocalDiffeomorphAt_fold_inl G hp.1).prodMap
        (isLocalDiffeomorphAt_fold_inr G hp.2))
      (θ := 0) Manifold.isSmoothFormOn_zero
      (fun p hp => hJ.pullback_eta_opposite hp.1 hp.2) _ ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  · exact isSmoothFormOn_image_of_pullback_eq (ho₂.prod ho₁)
      (fun p hp => (isLocalDiffeomorphAt_fold_inr G hp.1).prodMap
        (isLocalDiffeomorphAt_fold_inl G hp.2))
      (isSmoothFormOn_crossPairForm G c₁ c₂)
      (fun p hp => hJ.pullback_eta_cross hp.1 hp.2) _ ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  · refine isSmoothFormOn_image_of_pullback_eq
      (U := ((range (seamPointSnd G))ᶜ ×ˢ (range (seamPointSnd G))ᶜ) ∩ {p | p.1 ≠ p.2})
      ((ho₂.prod ho₂).inter isClosed_diagonal.isOpen_compl)
      (fun p hp => (isLocalDiffeomorphAt_fold_inr G hp.1.1).prodMap
        (isLocalDiffeomorphAt_fold_inr G hp.1.2))
      (θ := c₂.gaugeData.eta) (fun p hp => gf₂.isPropagator.1.contDiffWithinAt p hp.2)
      (fun p hp => hJ.pullback_eta_snd hp.1.1 hp.1.2) _
      ⟨(x, y), ⟨⟨hx, hy⟩, fun h => hne (congrArg (fun z => G.fold (Sum.inr z)) h)⟩, rfl⟩

/-- The kernel of the joined representatives is smooth off the seam. -/
theorem IsJoinedForms.isSmoothFormOn_leafKernel :
    Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((range G.seam)ᶜ ×ˢ (range G.seam)ᶜ)
      (leafKernel (joinedDegree c₁ c₂) (joinedDegree_le c₁ c₂) chi chiDual) :=
  Manifold.isSmoothFormOn_sum _ fun R _ => (isSmoothFormOn_castForm _
    (isSmoothFormOn_externalWedge (isClosed_range_joinedSeam G).isOpen_compl
      (isClosed_range_joinedSeam G).isOpen_compl (hJ.isSmoothFormOn_chi R)
      (hJ.isSmoothFormOn_chiDual R))).smul _

/-- The differential between the pieces at interior points. -/
theorem IsJoinedForms.extDeriv_crossPairForm {x : P₂.M} {y : P₁.M}
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) (hy : (𝓡∂ (n + 1)).IsInteriorPoint y) :
    Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (crossPairForm G c₁ c₂) (x, y) =
      Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map (G.fold ∘ Sum.inr) (G.fold ∘ Sum.inl))
        (leafKernel (joinedDegree c₁ c₂) (joinedDegree_le c₁ c₂) chi chiDual) (x, y) := by
  have hu := mem_interiorTarget (mem_extChartAt_source x) hx
  have hw := mem_interiorTarget (mem_extChartAt_source y) hy
  have hxs : x ∉ range (seamPointSnd G) := fun ⟨s, hs⟩ =>
    symm_ne_incl hu _ ((extChartAt_to_inv x).trans hs.symm)
  have hys : y ∉ range (seamPointFst G) := fun ⟨s, hs⟩ =>
    symm_ne_incl hw _ ((extChartAt_to_inv y).trans hs.symm)
  set U := interiorTarget x ×ˢ interiorTarget y
  have hU : IsOpen U := (isOpen_interiorTarget x).prod (isOpen_interiorTarget y)
  set ζ := (extChartAt (𝓡∂ (n + 1)) x x, extChartAt (𝓡∂ (n + 1)) y y)
  have hext : extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x, y) (x, y) = ζ := by
    rw [extChartAt_prod]; rfl
  refine ContinuousAlternatingMap.ext fun (v : Fin (n + 1) → PointVector n × PointVector n) => ?_
  have h1 : Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (crossPairForm G c₁ c₂) (x, y) v =
      extDeriv (crossReading G c₁ c₂ x y) ζ v := by
    show extDerivWithin (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (x, y) (crossPairForm G c₁ c₂))
      (range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))))
      (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x, y) (x, y)) v = _
    rw [hext, extDerivWithin, fderivWithin_of_mem_nhds (mem_of_superset
      (hU.mem_nhds (show ζ ∈ U from ⟨hu, hw⟩)) fun p hp => by
        rw [ModelWithCorners.range_prod]
        exact ⟨interior_subset hp.1.2, interior_subset hp.2.2⟩)]
    exact congrArg (fun a : (PointVector n × PointVector n) [⋀^Fin (n + 1)]→L[ℝ] ℝ => a v)
      (Filter.EventuallyEq.extDeriv_eq (eventually_of_mem (hU.mem_nhds ⟨hu, hw⟩) fun p hp =>
        formInChartB_crossPairForm G c₁ c₂
          ⟨hp.1.1, fun ⟨s, hs⟩ => symm_ne_incl hp.1 _ hs.symm⟩
          ⟨hp.2.1, fun ⟨s, hs⟩ => symm_ne_incl hp.2 _ hs.symm⟩))
  rw [h1, extDeriv_crossReading G c₁ c₂ x y hu hw v,
    pullback_leafKernel_apply _ _ _ _
      ((isLocalDiffeomorphAt_fold_inr G hxs).mdifferentiableAt (by simp))
      ((isLocalDiffeomorphAt_fold_inl G hys).mdifferentiableAt (by simp)) v,
    Fintype.sum_sum_type, add_comm]
  have hs : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
      [IsManifold (𝓡∂ (n + 1)) ∞ M] {q : ℕ}
      (η : (a : M) → TangentSpace (𝓡∂ (n + 1)) a [⋀^Fin q]→L[ℝ] ℝ) (a : M),
      Manifold.formInChartB (𝓡∂ (n + 1)) a η (extChartAt (𝓡∂ (n + 1)) a a) = η a := fun η a =>
    ContinuousAlternatingMap.ext fun r => Manifold.formInChart_self a η r
  simp only [hs]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => congrArg (_ * ·) ?_)
    (Finset.sum_congr rfl fun k _ => congrArg (_ * ·) ?_)
  · rw [hJ.pullback_chi_snd (Sum.inl k) hxs, hJ.pullback_chiDual_fst (Sum.inl k) hys]
    obtain ⟨Λ, hΛ⟩ := (exists_continuousLinearMap_crossValue
      (Nat.add_sub_cancel' (joinedDegree_le c₁ c₂ (Sum.inl k))) v).2
        (show PointVector n [⋀^Fin _]→L[ℝ] ℝ from c₁.gaugeData.chiDual k y)
    exact ((hΛ _).trans ((map_smul Λ _ _).trans (congrArg _ (hΛ _).symm))).symm
  · rw [hJ.pullback_chi_snd (Sum.inr k) hxs, hJ.pullback_chiDual_fst (Sum.inr k) hys]
    rfl

/-- The differential between the pieces, boundary points included. -/
theorem IsJoinedForms.extDeriv_crossPairForm_of_notMem {x : P₂.M} {y : P₁.M}
    (hx : x ∉ range (seamPointSnd G)) (hy : y ∉ range (seamPointFst G)) :
    Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (crossPairForm G c₁ c₂) (x, y) =
      Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map (G.fold ∘ Sum.inr) (G.fold ∘ Sum.inl))
        (leafKernel (joinedDegree c₁ c₂) (joinedDegree_le c₁ c₂) chi chiDual) (x, y) := by
  have hU : IsOpen ((range (seamPointSnd G))ᶜ ×ˢ (range (seamPointFst G))ᶜ) :=
    (isClosed_range_seamPointSnd G).isOpen_compl.prod (isClosed_range_seamPointFst G).isOpen_compl
  refine eq_of_eq_isInteriorPoint hU ((isSmoothFormOn_crossPairForm G c₁ c₂).extDeriv hU)
    (hJ.isSmoothFormOn_leafKernel.pullback hU
      (fun p hp => ((isLocalDiffeomorphAt_fold_inr G hp.1).prodMap
        (isLocalDiffeomorphAt_fold_inl G hp.2)).contMDiffAt)
      fun p hp => ⟨inr_notMem_preimage_seam G hp.1, inl_notMem_preimage_seam G hp.2⟩)
    (fun p _ hi => ?_) (show (x, y) ∈ _ from ⟨hx, hy⟩)
  have hi' : extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p p ∈
      interior (range (𝓡∂ (n + 1)) ×ˢ range (𝓡∂ (n + 1))) := by
    rw [← ModelWithCorners.range_prod]
    exact hi
  rw [interior_prod_eq, extChartAt_prod] at hi'
  exact hJ.extDeriv_crossPairForm (x := p.1) (y := p.2) hi'.1 hi'.2

omit hJ in
/-- A value at a pair off the seam is determined by the value pulled back. -/
theorem eq_of_pullback_prodMap {A B : PolarisedManifold n} {f : A.M → P.M}
    {g : B.M → P.M} {p : A.M × B.M} {k : ℕ} {η η' : P.PairForm k}
    (hf : IsLocalDiffeomorphAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f p.1)
    (hg : IsLocalDiffeomorphAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ g p.2)
    (h : Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map f g) η p =
      Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map f g) η' p) : η (f p.1, g p.2) = η' (f p.1, g p.2) := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  choose u hu using fun i =>
    ((hf.prodMap hg).mfderivToContinuousLinearEquiv (by simp)).surjective (v i)
  rw [← funext hu]
  exact (Manifold.pullback_apply _ _ _ _).symm.trans ((congrArg (fun a => a u) h).trans
    (Manifold.pullback_apply _ _ _ _))

/-- **The differential of the joined propagator off the seam** is the kernel of the joined
representatives. -/
theorem IsJoinedForms.extDeriv_eta {x : P.M × P.M}
    (h₁ : x.1 ∉ range G.seam) (h₂ : x.2 ∉ range G.seam) (hne : x.1 ≠ x.2) :
    Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) eta x =
      leafKernel (joinedDegree c₁ c₂) (joinedDegree_le c₁ c₂) chi chiDual x := by
  have ho₁ := (isClosed_range_seamPointFst G).isOpen_compl
  have ho₂ := (isClosed_range_seamPointSnd G).isOpen_compl
  have hz : ∀ (R : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)
      (v : Fin (n + 1) → PointVector n × PointVector n),
      (∀ b : PointVector n [⋀^Fin (n + 1 - joinedDegree c₁ c₂ R)]→L[ℝ] ℝ,
        crossValue (0 : PointVector n [⋀^Fin (joinedDegree c₁ c₂ R)]→L[ℝ] ℝ) b v = 0) ∧
      ∀ a : PointVector n [⋀^Fin (joinedDegree c₁ c₂ R)]→L[ℝ] ℝ,
        crossValue a (0 : PointVector n [⋀^Fin (n + 1 - joinedDegree c₁ c₂ R)]→L[ℝ] ℝ) v = 0 := by
    intro R v
    have he := exists_continuousLinearMap_crossValue
      (Nat.add_sub_cancel' (joinedDegree_le c₁ c₂ R)) v
    refine ⟨fun b => ?_, fun a => ?_⟩
    · obtain ⟨Λ, hΛ⟩ := he.2 b
      rw [hΛ, map_zero]
    · obtain ⟨Λ, hΛ⟩ := he.1 a
      rw [hΛ, map_zero]
  obtain ⟨a, b⟩ := x
  rcases exists_fold_eq_of_notMem_seam G h₁ with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;>
    rcases exists_fold_eq_of_notMem_seam G h₂ with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · have hl := isLocalDiffeomorphAt_fold_inl G hx
    have hl' := isLocalDiffeomorphAt_fold_inl G hy
    have hxy : x ≠ y := fun h => hne (congrArg (fun z => G.fold (Sum.inl z)) h)
    refine eq_of_pullback_prodMap hl hl' (p := (x, y)) ((pullback_extDeriv_of_pullback_eq
      (U := ((range (seamPointFst G))ᶜ ×ˢ (range (seamPointFst G))ᶜ) ∩ {p | p.1 ≠ p.2})
      (θ := c₁.gaugeData.eta) ((ho₁.prod ho₁).inter isClosed_diagonal.isOpen_compl)
      (fun p hp => (isLocalDiffeomorphAt_fold_inl G hp.1.1).prodMap
        (isLocalDiffeomorphAt_fold_inl G hp.1.2))
      (fun p hp => gf₁.isPropagator.1.contDiffWithinAt p hp.2)
      (fun p hp => hJ.pullback_eta_fst hp.1.1 hp.1.2) (x := (x, y)) ⟨⟨hx, hy⟩, hxy⟩).trans ?_)
    refine ContinuousAlternatingMap.ext fun v => ?_
    refine Eq.trans ?_ (pullback_leafKernel_apply _ _ _ _ (hl.mdifferentiableAt (by simp))
      (hl'.mdifferentiableAt (by simp)) v).symm
    rw [Fintype.sum_sum_type]
    refine (c₁.extDeriv_propagator (x, y) hxy v).trans ?_
    simp only [hJ.pullback_chi_fst _ hx, hJ.pullback_chiDual_fst _ hy]
    exact ((congrArg₂ (· + ·) rfl (Finset.sum_eq_zero fun R _ =>
      mul_eq_zero_of_right _ ((hz (Sum.inr R) v).1 _))).trans (add_zero _)).symm
  · have hl := isLocalDiffeomorphAt_fold_inl G hx
    have hl' := isLocalDiffeomorphAt_fold_inr G hy
    refine eq_of_pullback_prodMap hl hl' (p := (x, y)) ((pullback_extDeriv_of_pullback_eq
      (U := (range (seamPointFst G))ᶜ ×ˢ (range (seamPointSnd G))ᶜ) (θ := 0) (ho₁.prod ho₂)
      (fun p hp => (isLocalDiffeomorphAt_fold_inl G hp.1).prodMap
        (isLocalDiffeomorphAt_fold_inr G hp.2))
      Manifold.isSmoothFormOn_zero (fun p hp => hJ.pullback_eta_opposite hp.1 hp.2)
      (x := (x, y)) ⟨hx, hy⟩).trans ?_)
    refine (congrFun ((Manifold.extDerivLinear _ (P₁.M × P₂.M) _).map_zero) (x, y)).trans ?_
    refine ContinuousAlternatingMap.ext fun v => ?_
    refine Eq.trans ?_ (pullback_leafKernel_apply _ _ _ _ (hl.mdifferentiableAt (by simp))
      (hl'.mdifferentiableAt (by simp)) v).symm
    rw [Fintype.sum_sum_type]
    simp only [hJ.pullback_chi_fst _ hx, hJ.pullback_chiDual_snd _ hy]
    exact ((congrArg₂ (· + ·) (Finset.sum_eq_zero fun R _ =>
      mul_eq_zero_of_right _ ((hz (Sum.inl R) v).2 _)) (Finset.sum_eq_zero fun R _ =>
      mul_eq_zero_of_right _ ((hz (Sum.inr R) v).1 _))).trans (add_zero _)).symm
  · exact eq_of_pullback_prodMap (isLocalDiffeomorphAt_fold_inr G hx)
      (isLocalDiffeomorphAt_fold_inl G hy) (p := (x, y)) ((pullback_extDeriv_of_pullback_eq
        (θ := crossPairForm G c₁ c₂) (ho₂.prod ho₁)
        (fun p hp => (isLocalDiffeomorphAt_fold_inr G hp.1).prodMap
          (isLocalDiffeomorphAt_fold_inl G hp.2))
        (isSmoothFormOn_crossPairForm G c₁ c₂)
        (fun p hp => hJ.pullback_eta_cross hp.1 hp.2) (x := (x, y)) ⟨hx, hy⟩).trans
          (hJ.extDeriv_crossPairForm_of_notMem hx hy))
  · have hl := isLocalDiffeomorphAt_fold_inr G hx
    have hl' := isLocalDiffeomorphAt_fold_inr G hy
    have hxy : x ≠ y := fun h => hne (congrArg (fun z => G.fold (Sum.inr z)) h)
    refine eq_of_pullback_prodMap hl hl' (p := (x, y)) ((pullback_extDeriv_of_pullback_eq
      (U := ((range (seamPointSnd G))ᶜ ×ˢ (range (seamPointSnd G))ᶜ) ∩ {p | p.1 ≠ p.2})
      (θ := c₂.gaugeData.eta) ((ho₂.prod ho₂).inter isClosed_diagonal.isOpen_compl)
      (fun p hp => (isLocalDiffeomorphAt_fold_inr G hp.1.1).prodMap
        (isLocalDiffeomorphAt_fold_inr G hp.1.2))
      (fun p hp => gf₂.isPropagator.1.contDiffWithinAt p hp.2)
      (fun p hp => hJ.pullback_eta_snd hp.1.1 hp.1.2) (x := (x, y)) ⟨⟨hx, hy⟩, hxy⟩).trans ?_)
    refine ContinuousAlternatingMap.ext fun v => ?_
    refine Eq.trans ?_ (pullback_leafKernel_apply _ _ _ _ (hl.mdifferentiableAt (by simp))
      (hl'.mdifferentiableAt (by simp)) v).symm
    rw [Fintype.sum_sum_type]
    refine (c₂.extDeriv_propagator (x, y) hxy v).trans ?_
    simp only [hJ.pullback_chi_snd _ hx, hJ.pullback_chiDual_snd _ hy]
    exact ((congrArg₂ (· + ·) (Finset.sum_eq_zero fun R _ =>
      mul_eq_zero_of_right _ ((hz (Sum.inl R) v).2 _)) rfl).trans (zero_add _)).symm

end QuantisationTheory.BVBFV
