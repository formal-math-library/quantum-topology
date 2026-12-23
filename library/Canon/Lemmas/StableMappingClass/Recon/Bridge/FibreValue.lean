/-
A class with non-zero push-forward does not vanish on the fibres.
-/
import Canon.Lemmas.EilenbergMacLane.Comparison
import Canon.Lemmas.StableMappingClass.Classifying.Nerve
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.VertexIntegrals
import Canon.Lemmas.StableMappingClass.Recon.Bridge.SimplicialClasses
import Canon.Lemmas.StableMappingClass.Recon.Comparison.Basic
import Canon.Lemmas.StableMappingClass.Recon.Comparison.Chains
import Canon.Lemmas.StableMappingClass.Recon.Pushforward.Orbifold
import Canon.Lemmas.StableMappingClass.Recon.Transfer.Basic

/-!
# Non-zero values on the fibres

Let the fibres of `p` over an open set be path connected and form a surface fibration detected by a
class that pushes forward to a scalar.  In degree zero the push-forward is integration along the
fibres, so a class of degree two pushing forward to a non-zero scalar has a non-zero value on a
cycle of each such fibre, and does not vanish along a map identifying a compact space with one.

## Main results

* `StableMappingClass.FibreTransfer.cohomologyMap_simplicialClass_ne_zero`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open AlgebraicTopology Set StableMappingClass.Moduli ModuliIntersectionData
open StableMappingClass.Classifying StableMappingClass.Recon

noncomputable section

namespace StableMappingClass.FibreTransfer

/-- The simplices in the range of an injective map of a compact space to a Hausdorff space are
its images. -/
theorem simplicesIn_range_le_image {F X : Type} [TopologicalSpace F] [CompactSpace F]
    [TopologicalSpace X] [T2Space X] (j : C(F, X)) (hj : Function.Injective j) :
    simplicesIn (range j) ≤
      (⊤ : SSet.Subcomplex _).image (TopCat.toSSet.map (TopCat.ofHom j)) := by
  intro i σ hσ
  have he := j.continuous.isClosedEmbedding hj
  let σ' := (TopCat.of X).toSSetObjEquiv i σ
  refine ⟨((TopCat.of F).toSSetObjEquiv i).symm
    ⟨fun t => (hσ t).choose, he.isInducing.continuous_iff.2 ?_⟩, trivial, ?_⟩
  · exact σ'.continuous.congr fun t => (hσ t).choose_spec.symm
  · apply ((TopCat.of X).toSSetObjEquiv i).injective
    ext t
    exact (hσ t).choose_spec

variable {d : ℕ} {X Y F : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [TopologicalSpace F] [CompactSpace F]
  {weight : X → ℕ} {chart : X → OrbifoldChart (d + 1) X} {weight' : Y → ℕ}
  {chart' : Y → OrbifoldChart d Y} {p : C(X, Y)} {U : Set Y} {e : singularCocyclesB ℂ X ℂ 2}
  {κ z : ℂ}

/-- **A class pushing forward to a non-zero scalar does not vanish on a fibre.** -/
theorem cohomologyMap_simplicialClass_ne_zero (h : IsOrbifoldAtlas weight chart)
    (h' : IsOrbifoldAtlas weight' chart') (hd : d ≠ 0)
    (he : IsPushforward p h.integral h'.integral (ComplexCohomology.of 2 (Submodule.Quotient.mk e))
      (κ • 1))
    (hU : IsOpen U) (hfibre : ∀ y ∈ U, IsPathConnected (p ⁻¹' {y}))
    (hp : IsSurfaceFibration (restrictOver p U)
      (singularCochainMap ℂ ℂ 2 ((ContinuousMap.id X).restrict (p ⁻¹' U)) e.1))
    {ω : ComplexCohomology X} (h2 : IsPureDegree 2 ω) (hz : z ≠ 0)
    (hω : IsPushforward p h.integral h'.integral ω (z • 1)) {y : Y} (hy : y ∈ U) (j : C(F, X))
    (hj : Function.Injective j) (hjy : range j = p ⁻¹' {y}) :
    cohomologyMap ℂ (TopCat.toSSet.map (TopCat.ofHom j)) 2 (simplicialClass 2 ω) ≠ 0 := by
  obtain ⟨a, rfl⟩ := h2
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  intro h0
  rw [simplicialClass_of_mk, cohomologyMap_classOf, classOf_eq_zero_iff] at h0
  obtain ⟨u, hu⟩ := mem_coboundaries_succ.1 h0
  obtain ⟨T, hT⟩ := exists_isTransfer hp (𝟙 _) 1
  have hone : z • (1 : ComplexCohomology Y) =
      ComplexCohomology.of 0 (Submodule.Quotient.mk (z • constantCocycle ℂ Y (1 : ℂ))) := by
    rw [Submodule.Quotient.mk_smul]
    exact ((DirectSum.lof ℂ ℕ (fun i => singularCohomologyB ℂ Y ℂ i) 0).map_smul z _).symm
  have key := (Submodule.mem_bot ℂ).1 (smul_integral_sub_smul_mem_coboundaries h h' hd he hU
    hfibre hp hT (k := 0) (a := φ) (hone ▸ hω))
  let v : (TopCat.toSSet.obj (TopCat.of U)) _⦋0⦌ :=
    ((TopCat.of U).toSSetObjEquiv _).symm (ContinuousMap.const _ ⟨y, hy⟩)
  let g : ((TopCat.toSSet.obj (TopCat.of (p ⁻¹' U))) ⊗ Δ[0] : SSet.{0}) ⟶
      TopCat.toSSet.obj (TopCat.of X) :=
    fst _ _ ≫ TopCat.toSSet.map (TopCat.ofHom ((ContinuousMap.id X).restrict (p ⁻¹' U)))
  have hmem : chainMap g 2 (T 0 v) ∈ supp (simplicesIn (range j)) 2 := by
    refine chainMap_mem_supp g (fun s hs t => ?_) (hT.mem 0 v)
    rw [hjy]
    have h1 := congrArg (fun x => (TopCat.of U).toSSetObjEquiv _ x t) hs
    exact congrArg Subtype.val (h1.trans (TopCat.toSSetObjEquiv_naturality_apply _ v t))
  obtain ⟨w, -, hw⟩ := exists_chainMap_eq _ ⊤
    (Finsupp.supported_mono (simplicesIn_range_le_image j hj _) hmem)
  have hcyc : chainBoundary 1 w = 0 := by
    refine Finsupp.mapDomain_injective
      (fun x x' hx => ((TopCat.of F).toSSetObjEquiv _).injective (ContinuousMap.ext fun t => hj ?_))
      (?_ : chainMap (TopCat.toSSet.map (TopCat.ofHom j)) 1 (chainBoundary 1 w) =
        chainMap _ 1 0)
    · exact congrArg (fun σ => (TopCat.of X).toSSetObjEquiv _ σ t) hx
    · rw [chainMap_chainBoundary, hw, ← chainMap_chainBoundary, hT.cycle, map_zero]
  have hval : Finsupp.linearCombination ℂ φ.1 (chainMap g 2 (T 0 v)) = 0 := by
    rw [← hw, ← linearCombination_pullCochain,
      show SSet.pullCochain (TopCat.toSSet.map (TopCat.ofHom j)) φ.1 =
        SSet.coboundary u from hu.symm, linearCombination_coboundary, hcyc, map_zero]
  rw [← linearCombination_pullCochain] at hval
  have h1 := congrFun key v
  rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, integral_apply] at h1
  change κ • Finsupp.linearCombination ℂ (SSet.pullCochain g φ.1) (T 0 v) -
    (1 : ℂ) • (z * 1) = 0 at h1
  rw [hval, smul_zero, one_smul, zero_sub, neg_eq_zero, mul_one] at h1
  exact hz h1

end StableMappingClass.FibreTransfer
