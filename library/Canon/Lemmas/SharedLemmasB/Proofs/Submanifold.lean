import Canon.HigherFusion.Ribbon.Proofs.CurveSlab
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Submanifolds of a finite-dimensional space: the two definitions agree

A subset of a finite-dimensional real normed space is a smooth submanifold of dimension `d` in two
senses: `HigherBord.IsSubmanifold` asks for local equations, and `Canon.IsSubmanifold` for local
parametrisations by open subsets of `ℝ^d` with smooth retractions. The two conditions are
equivalent: `SharedLemmasB.Submanifold.isSubmanifold_iff`. In a space of infinite dimension they are
not, as the first one counts equations against a dimension that Mathlib reads as zero.
-/

open Set Filter Topology Function Module
open scoped ContDiff

namespace SharedLemmasB.Submanifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ}
  {S : Set E}

/-- A smooth map on a neighbourhood of a point agrees near the point with a smooth map on the whole
space. -/
theorem exists_contDiff_eventuallyEq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {x : E} (hx : x ∈ U) :
    ∃ g : E → G, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨ε, hε, hεU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  let χ : ContDiffBump x := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  refine ⟨fun y => χ y • f y, contDiff_iff_contDiffAt.2 fun y => ?_, ?_⟩
  · by_cases hy : y ∈ Metric.closedBall x ε
    · exact χ.contDiff.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds (hεU hy)))
    · refine (contDiffAt_const (c := (0 : G))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
      have hz' : χ z = 0 := χ.zero_of_le_dist (not_le.1 fun h => hz h).le
      rw [hz', zero_smul]
  · filter_upwards [χ.eventuallyEq_one] with y hy
    rw [hy, Pi.one_apply, one_smul]

/-- A subset with a smooth parametrisation and a smooth retraction near each point has local
equations. -/
theorem isSubmanifold_of_charts (hS : Canon.IsSubmanifold d S) : HigherBord.IsSubmanifold d S := by
  intro x hx
  obtain ⟨c, hxc⟩ := hS x hx
  set A := fderiv ℝ c.coord x
  set B := fderiv ℝ c.param (c.coord x)
  have hcx : c.coord x ∈ c.domain := c.coord_mem x hxc
  have hpx : c.param (c.coord x) = x := c.param_coord x ⟨hx, hxc⟩
  have hA : HasFDerivAt c.coord A x :=
    ((c.contDiffOn_coord.contDiffAt (c.isOpen_source.mem_nhds hxc)).differentiableAt
      (by simp)).hasFDerivAt
  have hB : HasFDerivAt c.param B (c.coord x) :=
    ((c.contDiffOn_param.contDiffAt (c.isOpen_domain.mem_nhds hcx)).differentiableAt
      (by simp)).hasFDerivAt
  have hAB : A ∘L B = ContinuousLinearMap.id ℝ (Fin d → ℝ) := by
    have h1 : HasFDerivAt (c.coord ∘ c.param) (A ∘L B) (c.coord x) :=
      HasFDerivAt.comp _ (hpx.symm ▸ hA) hB
    refine h1.unique ((hasFDerivAt_id _).congr_of_eventuallyEq ?_)
    filter_upwards [c.isOpen_domain.mem_nhds hcx] with t ht using c.coord_param t ht
  have hABv (t : Fin d → ℝ) : A (B t) = t := DFunLike.congr_fun hAB t
  have hker : finrank ℝ A.ker + d = finrank ℝ E := by
    have h1 := LinearMap.finrank_range_add_finrank_ker A.toLinearMap
    rw [LinearMap.range_eq_top.2 fun t => ⟨B t, hABv t⟩, finrank_top, finrank_fin_fun] at h1
    omega
  -- the projection to the kernel of `A` along the range of `B`, in coordinates
  let K : E →L[ℝ] (Fin (finrank ℝ A.ker) → ℝ) := LinearMap.toContinuousLinearMap
    ((finBasis ℝ A.ker).equivFun.toLinearMap ∘ₗ
      (LinearMap.id - (B ∘L A).toLinearMap).codRestrict A.ker fun v => by
        simp [hABv])
  have hK (v : E) : K v = 0 ↔ v = B (A v) := by
    simp [K, Subtype.ext_iff, sub_eq_zero]
  have hKK : K ∘L (ContinuousLinearMap.id ℝ E - B ∘L A) = K := by
    ext1 v
    have h : K (B (A v)) = 0 := (hK _).2 (by rw [hABv])
    simp [h]
  have hKs : Surjective K := fun t => by
    set n : A.ker := (finBasis ℝ A.ker).equivFun.symm t
    have hn : (n : E) - B (A n) = n := by
      rw [show A n = 0 from n.2, map_zero, sub_zero]
    exact ⟨n, (congrArg (finBasis ℝ A.ker).equivFun (Subtype.ext hn)).trans
      ((finBasis ℝ A.ker).equivFun.apply_symm_apply t)⟩
  -- the retraction, and the equation
  set r : E → E := c.param ∘ c.coord
  have hr : ContDiffOn ℝ ∞ r c.source := c.contDiffOn_param.comp c.contDiffOn_coord c.coord_mem
  have hrS {y : E} (hy : y ∈ S ∩ c.source) : r y = y := c.param_coord y hy
  obtain ⟨F, hF, hFr⟩ := exists_contDiff_eventuallyEq c.isOpen_source
    (K.contDiff.comp_contDiffOn (contDiffOn_id.sub hr)) hxc
  have hFK : HasFDerivAt F K x := by
    refine HasFDerivAt.congr_of_eventuallyEq ?_ hFr
    have h1 : HasFDerivAt r (B ∘L A) x := HasFDerivAt.comp x hB hA
    have h2 := K.hasFDerivAt.comp x ((hasFDerivAt_id x).sub h1)
    rwa [hKK] at h2
  -- the equation and the coordinates together are injective near the point
  have hinj : Injective (K.prod A) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 : K v = 0 := congrArg Prod.fst hv
    have h2 : A v = 0 := congrArg Prod.snd hv
    rw [(hK v).1 h1, h2, map_zero]
  let e : E ≃L[ℝ] (Fin (finrank ℝ A.ker) → ℝ) × (Fin d → ℝ) :=
    (LinearEquiv.ofInjectiveOfFinrankEq (K.prod A).toLinearMap hinj
      (by simp [finrank_prod, hker])).toContinuousLinearEquiv
  have hG : HasStrictFDerivAt (fun y => (F y, c.coord y))
      (e : E →L[ℝ] (Fin (finrank ℝ A.ker) → ℝ) × (Fin d → ℝ)) x := by
    have h1 : HasStrictFDerivAt F K x := hFK.fderiv ▸ hF.contDiffAt.hasStrictFDerivAt (by simp)
    exact h1.prodMk ((c.contDiffOn_coord.contDiffAt
      (c.isOpen_source.mem_nhds hxc)).hasStrictFDerivAt (by simp))
  obtain ⟨V, hVF, hV, hxV⟩ := eventually_nhds_iff.1 hFr
  set W : Set E := (hG.toOpenPartialHomeomorph _).source ∩ V
  have hW : IsOpen W := (hG.toOpenPartialHomeomorph _).open_source.inter hV
  have hxW : x ∈ W := ⟨hG.mem_toOpenPartialHomeomorph_source, hxV⟩
  refine ⟨finrank ℝ A.ker, F, hker, hF, hFK.fderiv ▸ hKs, W ∩ (c.source ∩ r ⁻¹' W),
    hW.inter (hr.continuousOn.isOpen_inter_preimage c.isOpen_source hW),
    ⟨hxW, hxc, mem_preimage.2 ((hrS ⟨hx, hxc⟩).symm ▸ hxW)⟩, ?_⟩
  have hF0 {y : E} (hy : y ∈ S ∩ c.source) (hyW : y ∈ W) : F y = 0 := by
    rw [hVF y hyW.2]
    simp [hrS hy]
  ext y
  refine and_congr_left fun ⟨hyW, hyc, hyr⟩ => ⟨fun hy => hF0 ⟨hy, hyc⟩ hyW, fun hy => ?_⟩
  have hs : r y ∈ S ∩ c.source := c.param_mem _ (c.coord_mem y hyc)
  have h : r y = y := (hG.toOpenPartialHomeomorph _).injOn hyr.1 hyW.1
    (Prod.ext ((hF0 hs hyr).trans hy.symm) (c.coord_param _ (c.coord_mem y hyc)))
  exact h ▸ hs.1

/-- A subset of a finite-dimensional space is a submanifold given by local parametrisations with
smooth retractions exactly when it is a submanifold given by local equations. -/
theorem isSubmanifold_iff : Canon.IsSubmanifold d S ↔ HigherBord.IsSubmanifold d S :=
  ⟨isSubmanifold_of_charts, HigherFusion.Ribbon.isSubmanifold_of_localEquations⟩

end SharedLemmasB.Submanifold
