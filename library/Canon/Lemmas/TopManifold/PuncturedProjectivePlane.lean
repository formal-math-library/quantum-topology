/-
The complex projective plane with an open ball removed.
-/
import Canon.TopManifold.Orientation
import Canon.Lemmas.Kirby.ProjectivePlaneOddSquare
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.RelativeCohomology.CupComm
import Canon.Lemmas.RelativeCohomology.CupCover
import Canon.Lemmas.RelativeCohomology.Excision
import Canon.Lemmas.RelativeCohomology.TriadCup
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.SphereFactor
import Canon.Lemmas.SingularHomology.ChartBall
import Canon.Lemmas.SingularHomology.SphereTopology
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.DoubleOrientation
import Canon.Lemmas.TopManifold.MonotoneSublevel
import Mathlib.Analysis.Convex.Contractible

/-!
# The punctured projective plane

`ℂP²` with the open unit ball of an affine chart removed is a compact orientable 4-manifold whose
boundary is the unit sphere of that chart.  Some class of its second cohomology modulo the
boundary has non-zero square, whereas all squares of absolute classes vanish, the manifold being
homotopy equivalent to the 2-sphere.

## Main definitions

* `TopManifold.puncturedPlane`: the manifold, as a subset of `ℂP²`.

## Main results

* `TopManifold.PuncturedPlane.isTopologicalManifold`, `TopManifold.PuncturedPlane.boundary_eq`,
  `TopManifold.PuncturedPlane.nonempty_orientation`.
* `TopManifold.PuncturedPlane.exists_relativeCocycle_cup_self_notMem`: an odd relative square.
* `TopManifold.PuncturedPlane.cup_self_mem_empty`: no odd absolute square.
-/

open Set Metric Topology AlgebraicTopology
open scoped Manifold

noncomputable section

namespace TopManifold

open Kirby Kirby.ProjectivePlane

/-- `ℂP²` without the open unit ball of the affine chart about `[0 : 0 : 1]`. -/
def puncturedPlane : Set ProjectivePlane :=
  (chartInv 2 '' ball 0 1)ᶜ

namespace PuncturedPlane

/-- The sphere the second cohomology of which is used. -/
abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The point with given coordinates lies in the manifold from radius one on. -/
theorem chartInv_mem_iff {y : EuclideanSpace ℝ (Fin 4)} :
    chartInv 2 y ∈ puncturedPlane ↔ 1 ≤ ‖y‖ := by
  rw [puncturedPlane, mem_compl_iff, (isOpenEmbedding_chartInv 2).injective.mem_set_image,
    mem_ball_zero_iff, not_lt]

instance : CompactSpace puncturedPlane :=
  isCompact_iff_compactSpace.1
    ((isOpenEmbedding_chartInv 2).isOpenMap _ isOpen_ball).isClosed_compl.isCompact

instance : SecondCountableTopology puncturedPlane :=
  haveI : SecondCountableTopology ProjectivePlane :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 4)) _
  IsEmbedding.subtypeVal.secondCountableTopology

/-- Off the closed unit ball the manifold has Euclidean charts. -/
theorem exists_chart {x : puncturedPlane} (hx : x.1 ∉ chartInv 2 '' closedBall 0 1) :
    ∃ Φ : OpenPartialHomeomorph puncturedPlane (EuclideanSpace ℝ (Fin 4)), x ∈ Φ.source := by
  let U : Set ProjectivePlane := (chartInv 2 '' closedBall 0 1)ᶜ
  have hU : IsOpen U :=
    ((isCompact_closedBall _ _).image (continuous_chartInv 2)).isClosed.isOpen_compl
  have hUW : U ⊆ puncturedPlane := compl_subset_compl.2 (image_mono ball_subset_closedBall)
  have hi : IsOpenEmbedding (inclusion hUW) :=
    ⟨IsEmbedding.inclusion _, by rw [range_inclusion]; exact hU.preimage continuous_subtype_val⟩
  have : Nonempty U := ⟨⟨x.1, hx⟩⟩
  refine ⟨(hi.toOpenPartialHomeomorph _).symm.trans
    ((hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans
      (chartAt (EuclideanSpace ℝ (Fin 4)) x.1)), ?_⟩
  have h0 := hi.toOpenPartialHomeomorph_left_inv (inclusion hUW) (x := (⟨x.1, hx⟩ : U))
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, mem_inter_iff,
    mem_preimage]
  refine ⟨⟨⟨x.1, hx⟩, mem_univ _, rfl⟩, ?_⟩
  rw [show x = inclusion hUW ⟨x.1, hx⟩ from rfl, h0]
  simp

/-- The part of the affine chart in the manifold. -/
def outside : Set (EuclideanSpace ℝ (Fin 4)) := {y | 1 ≤ ‖y‖}

/-- The chart identifies this part with an open part of the manifold. -/
def outsideMap (y : outside) : puncturedPlane := ⟨chartInv 2 y.1, chartInv_mem_iff.2 y.2⟩

/-- It is an open embedding. -/
theorem isOpenEmbedding_outsideMap : IsOpenEmbedding outsideMap := by
  refine ⟨IsEmbedding.of_comp ?_ continuous_subtype_val
    ((isOpenEmbedding_chartInv 2).isEmbedding.comp IsEmbedding.subtypeVal), ?_⟩
  · exact ((continuous_chartInv 2).comp continuous_subtype_val).subtype_mk _
  · have : range outsideMap = Subtype.val ⁻¹' range (chartInv 2) := by
      ext x
      refine ⟨?_, fun ⟨y, hy⟩ => ?_⟩
      · rintro ⟨y, rfl⟩
        exact ⟨y.1, rfl⟩
      · exact ⟨⟨y, chartInv_mem_iff.1 (hy ▸ x.2)⟩, Subtype.ext hy⟩
    rw [this]
    exact (isOpenEmbedding_chartInv 2).isOpen_range.preimage continuous_subtype_val

/-- On the unit sphere of the chart the manifold has half-space charts. -/
theorem exists_boundaryChart {y : outside} (hy : ‖y.1‖ = 1) :
    ∃ Φ : OpenPartialHomeomorph puncturedPlane (EuclideanHalfSpace 4),
      outsideMap y ∈ Φ.source ∧ (Φ (outsideMap y)).1 0 = 0 := by
  have hy0 : y.1 ≠ 0 := fun h => by simp [h] at hy
  obtain ⟨Φ, hΦ, h0⟩ := exists_halfSpaceChart_of_increasing (S := outside) (p := y) (n := 4)
    finrank_euclideanSpace_fin hy0 (h := fun q => ‖q‖ ^ 2 - 1) (by fun_prop)
    (U := {q | 0 < inner ℝ q y.1}) (isOpen_lt continuous_const (by fun_prop))
    (by
      show 0 < inner ℝ y.1 y.1
      rw [real_inner_self_eq_norm_sq, hy]
      norm_num)
    (fun q hq t ht _ => by
      have hq' : 0 < inner ℝ q y.1 := hq
      have hsq : 0 ≤ ‖t • y.1‖ ^ 2 := sq_nonneg _
      simp only [norm_add_sq_real, inner_smul_right]
      nlinarith [mul_pos ht hq'])
    (fun q _ => by simp [outside]) (by simp [hy])
  have : Nonempty outside := ⟨y⟩
  refine ⟨(isOpenEmbedding_outsideMap.toOpenPartialHomeomorph _).symm.trans Φ, ?_, ?_⟩
  · simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage]
    rw [isOpenEmbedding_outsideMap.toOpenPartialHomeomorph_left_inv outsideMap]
    exact ⟨⟨y, mem_univ _, rfl⟩, hΦ⟩
  · show (Φ ((isOpenEmbedding_outsideMap.toOpenPartialHomeomorph _).symm (outsideMap y))).1 0 = 0
    rw [isOpenEmbedding_outsideMap.toOpenPartialHomeomorph_left_inv outsideMap]
    exact h0

/-- A point of the closed unit ball in the manifold is on the unit sphere. -/
theorem exists_outsideMap_eq {x : puncturedPlane} (hx : x.1 ∈ chartInv 2 '' closedBall 0 1) :
    ∃ y : outside, ‖y.1‖ = 1 ∧ outsideMap y = x := by
  obtain ⟨y, hy, hyx⟩ := hx
  have h1 : 1 ≤ ‖y‖ := chartInv_mem_iff.1 (hyx ▸ x.2)
  exact ⟨⟨y, h1⟩, le_antisymm (mem_closedBall_zero_iff.1 hy) h1, Subtype.ext hyx⟩

/-- It is a 4-manifold. -/
theorem isTopologicalManifold : IsTopologicalManifold 4 puncturedPlane := by
  refine ⟨inferInstance, inferInstance, fun x => ?_⟩
  by_cases hx : x.1 ∈ chartInv 2 '' closedBall 0 1
  · obtain ⟨y, hy, rfl⟩ := exists_outsideMap_eq hx
    obtain ⟨Φ, hΦ, h0⟩ := exists_boundaryChart hy
    exact Or.inr ⟨inferInstance, Φ, hΦ, h0⟩
  · exact Or.inl (exists_chart hx)

/-- Its boundary is the unit sphere of the chart. -/
theorem boundary_eq :
    boundary 4 puncturedPlane = {x | x.1 ∈ chartInv 2 '' closedBall 0 1} := by
  ext x
  refine ⟨fun hb => ?_, fun hx => ?_⟩
  · by_contra hx
    obtain ⟨Φ, hΦ⟩ := exists_chart hx
    exact notMem_boundary_of_mem_source Φ hΦ hb
  · obtain ⟨y, hy, rfl⟩ := exists_outsideMap_eq hx
    exact exists_boundaryChart hy

/-- It is orientable. -/
theorem nonempty_orientation : Nonempty (Orientation 4 puncturedPlane) := by
  obtain ⟨ν⟩ : Nonempty (ROrientation ℤ 4 ProjectivePlane) := by
    have h := (Manifold.isOrientableB_iff_nonempty_rOrientation (I := 𝓡 4)
      (M := ProjectivePlane)).1 ⟨ProjectivePlane.orientation⟩
    rwa [finrank_euclideanSpace_fin] at h
  let U : Set ProjectivePlane := (chartInv 2 '' closedBall 0 1)ᶜ
  have hU : IsOpen U :=
    ((isCompact_closedBall _ _).image (continuous_chartInv 2)).isClosed.isOpen_compl
  let g : ↥(manifoldInterior 4 puncturedPlane) → ProjectivePlane := fun x => x.1.1
  have hg : IsOpenEmbedding g := by
    refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
    have : range g = U := by
      ext p
      refine ⟨?_, fun hp => ?_⟩
      · rintro ⟨x, rfl⟩
        intro h
        exact x.2 (boundary_eq.symm ▸ h : x.1 ∈ boundary 4 puncturedPlane)
      · refine ⟨⟨⟨p, fun h => hp (image_mono ball_subset_closedBall h)⟩, ?_⟩, rfl⟩
        intro _ h
        rw [boundary_eq] at h
        exact hp h
    rw [this]
    exact hU
  obtain ⟨ρ, -⟩ := ROrientation.exists_map_eq g hg ν
  have hchart : ∀ x : ↥(manifoldInterior 4 puncturedPlane),
      ∃ e : OpenPartialHomeomorph ↥(manifoldInterior 4 puncturedPlane)
        (EuclideanSpace ℝ (Fin 4)), x ∈ e.source := fun x => by
    have : Nonempty ↥(manifoldInterior 4 puncturedPlane) := ⟨x⟩
    refine ⟨(hg.toOpenPartialHomeomorph g).trans (chartAt (EuclideanSpace ℝ (Fin 4)) (g x)), ?_⟩
    simp
  refine ⟨⟨ρ.toFun, fun x => ?_⟩⟩
  obtain ⟨e₀, hx₀⟩ := hchart x
  obtain ⟨e, hx, het⟩ := exists_chart_target_eq_univ e₀ hx₀
  obtain ⟨r, hr, μB, hB, hμB⟩ := homologyAlong.exists_ball_of_isLocallyConsistent ℤ
    ρ.isLocallyConsistent (fun x => (ρ.toFun x).span_eq_top) e hx
  exact ⟨e, hx, het, r, hr, μB, hB, hμB⟩

/-- Moving the points of the chart by a map which is the identity outside radius three gives a
continuous map of the plane, read here on a space `P` of parameters and points. -/
theorem continuous_moveInChart {P : Type*} [TopologicalSpace P] {x : P → ProjectivePlane}
    (hx : Continuous x) {G : P → EuclideanSpace ℝ (Fin 4)}
    (hG : ContinuousOn G {p | x p ∈ affine 2})
    (hid : ∀ p, x p ∈ affine 2 → 3 < ‖chartFun 2 (x p)‖ → G p = chartFun 2 (x p)) :
    Continuous fun p => open scoped Classical in
      if x p ∈ affine 2 then chartInv 2 (G p) else x p := by
  classical
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : x p ∈ affine 2
  · have hopen : IsOpen {q | x q ∈ affine 2} := (isOpen_affine 2).preimage hx
    refine ContinuousAt.congr ?_ (Filter.eventually_of_mem (hopen.mem_nhds hp)
      fun q hq => (if_pos hq).symm)
    exact (continuous_chartInv 2).continuousAt.comp (hG.continuousAt (hopen.mem_nhds hp))
  · let K : Set ProjectivePlane := chartInv 2 '' closedBall 0 3
    have hK : IsOpen {q | x q ∉ K} :=
      (((isCompact_closedBall _ _).image (continuous_chartInv 2)).isClosed.isOpen_compl).preimage hx
    have hpK : x p ∉ K := fun ⟨y, _, hy⟩ => hp (hy ▸ chartInv_mem_affine 2 y)
    refine ContinuousAt.congr hx.continuousAt (Filter.eventually_of_mem (hK.mem_nhds hpK)
      fun q hq => ?_)
    show x q = if x q ∈ affine 2 then chartInv 2 (G q) else x q
    by_cases h : x q ∈ affine 2
    · rw [if_pos h, hid q h ?_, chartInv_chartFun h]
      by_contra hle
      exact hq ⟨_, mem_closedBall_zero_iff.2 (not_lt.1 hle), chartInv_chartFun h⟩
    · rw [if_neg h]

open scoped Classical in
/-- The radial projection of the punctured plane onto the manifold. -/
def retraction : C(({origin}ᶜ : Set ProjectivePlane), puncturedPlane) where
  toFun p := ⟨if p.1 ∈ affine 2 then chartInv 2
      ((max ‖chartFun 2 p.1‖ 1 / ‖chartFun 2 p.1‖) • chartFun 2 p.1) else p.1, by
    split_ifs with h
    · have h0 : chartFun 2 p.1 ≠ 0 := fun h0 => p.2 (by
        show p.1 = chartInv 2 0
        rw [← h0, chartInv_chartFun h])
      rw [chartInv_mem_iff, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 h0)]
      exact le_max_right _ _
    · rintro ⟨y, -, hy⟩
      exact h (hy ▸ chartInv_mem_affine 2 y)⟩
  continuous_toFun := by
    refine (continuous_moveInChart continuous_subtype_val
      (G := fun p : ({origin}ᶜ : Set ProjectivePlane) =>
        (max ‖chartFun 2 p.1‖ 1 / ‖chartFun 2 p.1‖) • chartFun 2 p.1) ?_ ?_).subtype_mk _
    · have hc : ContinuousOn (fun p : ({origin}ᶜ : Set ProjectivePlane) => chartFun 2 p.1)
          {p | p.1 ∈ affine 2} :=
        (chart 2).continuousOn.comp continuous_subtype_val.continuousOn fun _ h => h
      refine ((hc.norm.sup continuousOn_const).div hc.norm fun p hp h0 => p.2 ?_).smul hc
      show p.1 = chartInv 2 0
      rw [← norm_eq_zero.1 h0, chartInv_chartFun hp]
    · intro p _ h
      rw [max_eq_left (by linarith), div_self (by linarith), one_smul]

/-- The inclusion into the punctured plane. -/
def toComplOrigin : C(puncturedPlane, ({origin}ᶜ : Set ProjectivePlane)) where
  toFun x := ⟨x.1, fun h => by
    have h1 : chartInv 2 (0 : EuclideanSpace ℝ (Fin 4)) ∈ puncturedPlane :=
      (show x.1 = chartInv 2 0 from h) ▸ x.2
    rw [chartInv_mem_iff, norm_zero] at h1
    linarith⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- The retraction fixes the manifold. -/
theorem retraction_comp_toComplOrigin :
    retraction.comp toComplOrigin = ContinuousMap.id puncturedPlane := by
  refine ContinuousMap.ext fun x => Subtype.ext ?_
  show (retraction (toComplOrigin x)).1 = x.1
  simp only [retraction, toComplOrigin, ContinuousMap.coe_mk]
  split_ifs with h
  · have h1 : 1 ≤ ‖chartFun 2 x.1‖ :=
      chartInv_mem_iff.1 ((chartInv_chartFun h).symm ▸ x.2)
    rw [max_eq_left h1, div_self (by linarith), one_smul, chartInv_chartFun h]
  · rfl

/-- Every cocycle of degree two of the sphere has a coboundary as square. -/
theorem cup_self_mem_sphere {θ : singularCochain S2 (ZMod 2) 2}
    (hθ : θ ∈ singularCocyclesB (ZMod 2) S2 (ZMod 2) 2) :
    cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 2 θ θ ∈
      relativeCoboundaries (ZMod 2) S2 (ZMod 2) (∅ : Set S2) 4 := by
  have hex : ∀ v : S2, ∃ ζ, singularCoboundary (ZMod 2) ({v}ᶜ : Set S2) (ZMod 2) 1 ζ =
      singularCochainMap (ZMod 2) (ZMod 2) 2
        ((ContinuousMap.id S2).restrict ({v}ᶜ : Set S2)) θ := fun v => by
    have := Metric.contractibleSpace_sphere_compl_singleton v
    have h := subsingleton_singularCohomology_of_contractibleSpace (R := ZMod 2) (A := ZMod 2)
      (X := ({v}ᶜ : Set S2)) (two_ne_zero : (2 : ℕ) ≠ 0)
    exact singularCohomologyB.mk_eq_zero_iff.1 (@Subsingleton.elim _ h (Submodule.Quotient.mk
      (singularCocycleMap (ZMod 2) (ZMod 2) 2 ((ContinuousMap.id S2).restrict ({v}ᶜ : Set S2))
        ⟨θ, hθ⟩)) 0)
  let v : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨ζ, hζ⟩ := hex v
  obtain ⟨ξ, hξ⟩ := hex (-v)
  exact cochainCup_mem_relativeCoboundaries_empty_of_cover _ isOpen_compl_singleton
    isOpen_compl_singleton (eq_univ_iff_forall.2 fun x => by
      by_cases h : x = v
      · exact Or.inr fun h' => (ne_neg_of_mem_unit_sphere ℝ v) (h.symm.trans h')
      · exact Or.inl h) hθ hζ hθ hξ

/-- **No absolute class has a non-zero square.** -/
theorem cup_self_mem_empty {φ : singularCochain puncturedPlane (ZMod 2) 2}
    (hφ : φ ∈ singularCocyclesB (ZMod 2) puncturedPlane (ZMod 2) 2) :
    cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 2 φ φ ∈
      relativeCoboundaries (ZMod 2) puncturedPlane (ZMod 2) (∅ : Set puncturedPlane) 4 := by
  let m := LinearMap.mul (ZMod 2) (ZMod 2)
  let π : C(puncturedPlane, S2) := sphereProj.comp toComplOrigin
  let j : C(S2, puncturedPlane) := retraction.comp infinityLine
  have hh : (j.comp π).Homotopic (ContinuousMap.id puncturedPlane) := by
    have h := ((ContinuousMap.Homotopic.refl retraction).comp
      (homotopic_infinityLine_sphereProj.comp (ContinuousMap.Homotopic.refl toComplOrigin)))
    rw [ContinuousMap.id_comp, retraction_comp_toComplOrigin] at h
    exact h
  let θ := singularCocycleMap (ZMod 2) (ZMod 2) 2 j ⟨φ, hφ⟩
  let p := singularCocycleMap (ZMod 2) (ZMod 2) 2 π θ
  have hd : φ - p.1 ∈
      relativeCoboundaries (ZMod 2) puncturedPlane (ZMod 2) (∅ : Set puncturedPlane) 2 := by
    have h := singularCohomologyB.map_apply_eq_of_homotopic (R := ZMod 2) 2 hh
      (Submodule.Quotient.mk ⟨φ, hφ⟩)
    rw [singularCohomologyB.map_mk, singularCohomologyB.map_mk] at h
    obtain ⟨η, hη⟩ := singularCohomologyB.mk_eq_zero_iff.1
      ((Submodule.Quotient.mk_sub _).trans (sub_eq_zero.2 h))
    refine mem_relativeCoboundaries_succ_iff.2 ⟨-η, mem_relativeCochains_empty _, ?_⟩
    rw [map_neg, hη]
    show -(singularCochainMap (ZMod 2) (ZMod 2) 2 (j.comp π) φ -
      singularCochainMap (ZMod 2) (ZMod 2) 2 (ContinuousMap.id _) φ) = _
    rw [singularCochainMap_id, LinearMap.id_apply, singularCochainMap_comp, LinearMap.comp_apply,
      neg_sub]
    rfl
  have habs : ∀ {α : singularCochain puncturedPlane (ZMod 2) 2},
      α ∈ singularCocyclesB (ZMod 2) puncturedPlane (ZMod 2) 2 →
        α ∈ relativeCocycles (ZMod 2) puncturedPlane (ZMod 2) (∅ : Set puncturedPlane) 2 :=
    fun hα => ⟨mem_relativeCochains_empty _, hα⟩
  have hpp : cochainCup m 2 2 p.1 p.1 ∈
      relativeCoboundaries (ZMod 2) puncturedPlane (ZMod 2) (∅ : Set puncturedPlane) 4 := by
    obtain ⟨η, -, hη⟩ := mem_relativeCoboundaries_succ_iff.1 (cup_self_mem_sphere θ.2)
    refine mem_relativeCoboundaries_succ_iff.2
      ⟨singularCochainMap (ZMod 2) (ZMod 2) 3 π η, mem_relativeCochains_empty _, ?_⟩
    rw [← singularCochainMap_singularCoboundary, hη]
    exact singularCochainMap_cochainCup π m 2 2 θ.1 θ.1
  have h1 := cochainCupAux_mem_relativeCoboundaries_left m hd (habs hφ) 4 rfl
  have h2 := cochainCupAux_mem_relativeCoboundaries_right m (habs p.2) hd 4 rfl
  rw [cochainCup_eq_cochainCupAux] at hpp ⊢
  convert Submodule.add_mem _ (Submodule.add_mem _ h1 h2) hpp using 1
  rw [map_sub, map_sub, LinearMap.sub_apply]
  abel

/-- The part of the manifold in the closed ball of radius two. -/
def collar : Set puncturedPlane := {x | x.1 ∈ chartInv 2 '' closedBall 0 2}

/-- The factor by which the collar is squeezed at time `t`. -/
def squeezeFactor (t r : ℝ) : ℝ :=
  ((1 - t) * max r 1 + t * max 1 (min r (2 * r - 3))) / max r 1

open scoped Classical in
/-- The squeezing of the collar onto the boundary. -/
def squeeze : C(unitInterval × puncturedPlane, puncturedPlane) where
  toFun q := ⟨if q.2.1 ∈ affine 2 then chartInv 2
      (squeezeFactor q.1 ‖chartFun 2 q.2.1‖ • chartFun 2 q.2.1) else q.2.1, by
    split_ifs with h
    · have h1 : 1 ≤ ‖chartFun 2 q.2.1‖ :=
        chartInv_mem_iff.1 ((chartInv_chartFun h).symm ▸ q.2.2)
      have ht0 := q.1.2.1
      have ht1 := q.1.2.2
      have hm := le_max_left (1 : ℝ) (min ‖chartFun 2 q.2.1‖ (2 * ‖chartFun 2 q.2.1‖ - 3))
      rw [chartInv_mem_iff, norm_smul, squeezeFactor, max_eq_left h1,
        Real.norm_of_nonneg (div_nonneg (by nlinarith) (by linarith)),
        div_mul_cancel₀ _ (by linarith : ‖chartFun 2 q.2.1‖ ≠ 0)]
      nlinarith
    · exact q.2.2⟩
  continuous_toFun := by
    refine (continuous_moveInChart (continuous_subtype_val.comp continuous_snd)
      (G := fun q : unitInterval × puncturedPlane =>
        squeezeFactor q.1 ‖chartFun 2 q.2.1‖ • chartFun 2 q.2.1) ?_ ?_).subtype_mk _
    · have hc : ContinuousOn (fun q : unitInterval × puncturedPlane => chartFun 2 q.2.1)
          {q | q.2.1 ∈ affine 2} :=
        (chart 2).continuousOn.comp (continuous_subtype_val.comp continuous_snd).continuousOn
          fun _ h => h
      have hf : Continuous fun a : unitInterval × ℝ => squeezeFactor a.1 a.2 := by
        unfold squeezeFactor
        exact Continuous.div (by fun_prop) (by fun_prop) fun a =>
          ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      exact (hf.comp_continuousOn (continuous_fst.continuousOn.prodMk hc.norm)).smul hc
    · intro q h hr
      simp only [Function.comp_apply] at hr ⊢
      rw [squeezeFactor, max_eq_left (by linarith : (1 : ℝ) ≤ ‖chartFun 2 q.2.1‖),
        min_eq_left (by linarith), max_eq_right (by linarith : (1 : ℝ) ≤ ‖chartFun 2 q.2.1‖),
        ← add_mul, sub_add_cancel, one_mul, div_self (by linarith), one_smul]

/-- On the collar the squeezing scales the coordinates. -/
theorem squeeze_collar {x : puncturedPlane} (hx : x ∈ collar) (t : unitInterval) :
    ∃ y : EuclideanSpace ℝ (Fin 4), 1 ≤ ‖y‖ ∧ ‖y‖ ≤ 2 ∧ x.1 = chartInv 2 y ∧
      (squeeze (t, x)).1 = chartInv 2 (((((1 : ℝ) - t) * ‖y‖ + t) / ‖y‖) • y) := by
  obtain ⟨y, hy, hyx⟩ := hx
  have h2 : ‖y‖ ≤ 2 := mem_closedBall_zero_iff.1 hy
  have h1 : 1 ≤ ‖y‖ := chartInv_mem_iff.1 (hyx ▸ x.2)
  refine ⟨y, h1, h2, hyx.symm, ?_⟩
  simp only [squeeze, ContinuousMap.coe_mk]
  rw [if_pos (hyx ▸ chartInv_mem_affine 2 y), ← hyx, chartFun_chartInv, squeezeFactor,
    max_eq_left h1, max_eq_left ((min_le_right _ _).trans (by linarith)), mul_one]

/-- **Some relative class has a non-zero square.** -/
theorem exists_relativeCocycle_cup_self_notMem :
    ∃ φ ∈ relativeCocycles (ZMod 2) puncturedPlane (ZMod 2) (boundary 4 puncturedPlane) 2,
      cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 2 φ φ ∉
        relativeCoboundaries (ZMod 2) puncturedPlane (ZMod 2) (boundary 4 puncturedPlane) 4 := by
  let m := LinearMap.mul (ZMod 2) (ZMod 2)
  obtain ⟨φ, hφ, hn⟩ := ProjectivePlane.exists_mod_two_cocycle_cup_self_notMem
  let B : Set ProjectivePlane := chartInv 2 '' closedBall 0 2
  have hcB : ContractibleSpace B := by
    have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 2) :=
      (convex_closedBall _ _).contractibleSpace (nonempty_closedBall.2 zero_le_two)
    exact ((isOpenEmbedding_chartInv 2).isEmbedding.homeomorphImage _).symm.contractibleSpace
  obtain ⟨ζ, hζ⟩ := singularCohomologyB.mk_eq_zero_iff.1 (@Subsingleton.elim _
    (subsingleton_singularCohomology_of_contractibleSpace (R := ZMod 2) (A := ZMod 2) (X := B)
      (two_ne_zero : (2 : ℕ) ≠ 0))
    (Submodule.Quotient.mk (singularCocycleMap (ZMod 2) (ZMod 2) 2
      ((ContinuousMap.id ProjectivePlane).restrict B) ⟨φ, hφ.2⟩)) 0)
  obtain ⟨φ₁, hφ₁, hd⟩ := exists_relativeCocycle_sub_mem_of_restrict_eq hφ.2 hζ
  have habs : φ₁ ∈ relativeCocycles (ZMod 2) ProjectivePlane (ZMod 2) ∅ 2 :=
    ⟨mem_relativeCochains_empty _, hφ₁.2⟩
  -- the relative square of the cocycle is no coboundary
  have hsq : cochainCup m 2 2 φ₁ φ₁ ∉
      relativeCoboundaries (ZMod 2) ProjectivePlane (ZMod 2) B 4 := fun h => hn (by
    have h0 : cochainCup m 2 2 φ₁ φ₁ ∈
        relativeCoboundaries (ZMod 2) ProjectivePlane (ZMod 2) ∅ 4 := by
      obtain ⟨η, -, hη⟩ := mem_relativeCoboundaries_succ_iff.1 h
      exact mem_relativeCoboundaries_succ_iff.2 ⟨η, mem_relativeCochains_empty _, hη⟩
    have h1 := cochainCupAux_mem_relativeCoboundaries_left m hd hφ 4 rfl
    have h2 := cochainCupAux_mem_relativeCoboundaries_right m habs hd 4 rfl
    rw [cochainCup_eq_cochainCupAux] at h0 ⊢
    convert Submodule.add_mem _ (Submodule.add_mem _ h1 h2) h0 using 1
    rw [map_sub, map_sub, LinearMap.sub_apply]
    abel)
  let ι : C(puncturedPlane, ProjectivePlane) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcollar : ι ⁻¹' B = collar := rfl
  have hbc : boundary 4 puncturedPlane ⊆ collar := by
    rw [boundary_eq]
    exact fun x hx => image_mono (closedBall_subset_closedBall one_le_two) hx
  let c : relativeCocycles (ZMod 2) ProjectivePlane (ZMod 2) B 4 :=
    ⟨cochainCup m 2 2 φ₁ φ₁,
      relativeCochains_le_of_subset (subset_refl B) 4 (cochainCup_mem_relativeCochains_inf m hφ₁.1
        hφ₁.1).1, cochainCup_mem_singularCocycles m hφ₁.2 hφ₁.2⟩
  have hm : MapsTo ι (ι ⁻¹' B) B := fun _ h => h
  refine ⟨singularCochainMap (ZMod 2) (ZMod 2) 2 ι φ₁,
    ⟨relativeCochains_le_of_subset (hcollar ▸ hbc) 2
      (relativeCocycleMap (ZMod 2) (ZMod 2) 2 ι hm ⟨φ₁, hφ₁⟩).2.1,
      (singularCocycleMap (ZMod 2) (ZMod 2) 2 ι ⟨φ₁, hφ₁.2⟩).2⟩, fun h => hsq ?_⟩
  rw [← singularCochainMap_cochainCup] at h
  -- squeeze the collar onto the boundary
  have hs1 : MapsTo (homotopySlice squeeze 1) (ι ⁻¹' B) (boundary 4 puncturedPlane) := by
    intro x hx
    obtain ⟨y, h1, -, -, hs⟩ := squeeze_collar hx 1
    rw [boundary_eq]
    refine ⟨_, mem_closedBall_zero_iff.2 ?_, hs.symm⟩
    simp [norm_smul, inv_mul_cancel₀ (by linarith : ‖y‖ ≠ 0)]
  have hsB : ∀ t, ∀ x ∈ ι ⁻¹' B, squeeze (t, x) ∈ ι ⁻¹' B := by
    intro t x hx
    obtain ⟨y, h1, h2, -, hs⟩ := squeeze_collar hx t
    refine ⟨_, mem_closedBall_zero_iff.2 ?_, hs.symm⟩
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by nlinarith [t.2.1, t.2.2]) (by linarith)),
      div_mul_cancel₀ _ (by linarith : ‖y‖ ≠ 0)]
    nlinarith [t.2.1, t.2.2]
  have hs0 : ∀ x, squeeze (0, x) = x := fun x => Subtype.ext (by
    simp only [squeeze, ContinuousMap.coe_mk]
    split_ifs with ha
    · have h1 : (max ‖chartFun 2 x.1‖ 1) ≠ 0 :=
        ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      simp [squeezeFactor, h1, chartInv_chartFun ha]
    · rfl)
  have hid : MapsTo (ContinuousMap.id puncturedPlane) (ι ⁻¹' B) (ι ⁻¹' B) := fun _ h => h
  have hs : MapsTo (homotopySlice squeeze 1) (ι ⁻¹' B) (ι ⁻¹' B) := fun x hx => hsB 1 x hx
  have hkey := relativeCohomology.map_eq_of_homotopy (ZMod 2) (ZMod 2) 4
    (f := ContinuousMap.id puncturedPlane) (g := homotopySlice squeeze 1) hid hs squeeze hs0
    (fun _ => rfl) hsB
  let d := relativeCocycleMap (ZMod 2) (ZMod 2) 4 ι hm c
  have hzero : relativeCohomology.map (ZMod 2) (ZMod 2) 4 ι hm (Submodule.Quotient.mk c) = 0 := by
    have e1 : relativeCohomology.map (ZMod 2) (ZMod 2) 4 (homotopySlice squeeze 1) hs
        (Submodule.Quotient.mk d) = 0 := by
      obtain ⟨η, hη, hηd⟩ := mem_relativeCoboundaries_succ_iff.1 h
      rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_zero_iff]
      refine mem_relativeCoboundaries_succ_iff.2
        ⟨singularCochainMap (ZMod 2) (ZMod 2) 3 (homotopySlice squeeze 1) η,
          singularCochainMap_mem_relativeCochains_of_mapsTo (ZMod 2) (ZMod 2) 3 _ hs1 hη, ?_⟩
      rw [← singularCochainMap_singularCoboundary, hηd]
      rfl
    rw [relativeCohomology.map_mk]
    rwa [← hkey, relativeCohomology.map_id, LinearMap.id_apply] at e1
  have hcover : interior (range ι) ∪ interior B = univ := by
    refine eq_univ_iff_forall.2 fun p => ?_
    by_cases hp : p ∈ chartInv 2 '' closedBall 0 1
    · refine Or.inr (interior_maximal (image_mono ball_subset_closedBall)
        ((isOpenEmbedding_chartInv 2).isOpenMap _ isOpen_ball) ?_)
      exact image_mono (closedBall_subset_ball one_lt_two) hp
    · refine Or.inl (interior_maximal ?_
        ((isCompact_closedBall _ _).image (continuous_chartInv 2)).isClosed.isOpen_compl hp)
      exact fun q hq => ⟨⟨q, fun h => hq (image_mono ball_subset_closedBall h)⟩, rfl⟩
  exact (relativeCohomology.mk_eq_zero_iff (φ := c)).1
    ((relativeCohomology.bijective_map_excision (R := ZMod 2) (A := ZMod 2) ι
      IsEmbedding.subtypeVal B hcover 4 hm).1 (hzero.trans (map_zero _).symm))

end PuncturedPlane

end TopManifold
