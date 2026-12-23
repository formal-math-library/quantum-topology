/-
The fundamental class of a compact Riemann surface.
-/
import Canon.Lemmas.EmbeddedContact.ComplexOrientation
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.RiemannSurface.InjectiveMaps
import Canon.Lemmas.SingularHomology.ChainHom
import Canon.Lemmas.SingularHomology.PairAdditivity

/-!
# The fundamental class of a compact Riemann surface

A compact Riemann surface has a fundamental class, for the orientation by the frames `1, i`.  If the
surface is made of finitely many parts, its class is the sum of their classes.

## Main definitions

* `RiemannSurface.fundamentalClass`: the fundamental class.

## Main results

* `RiemannSurface.fundamentalClass_eq_sum`: the class of a surface that is made of parts.
-/

open AlgebraicTopology CategoryTheory EmbeddedContact Function Manifold Module Set
open scoped Manifold ContDiff

noncomputable section

namespace RiemannSurface

variable {Y Z : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] [RiemannSurface Z]

/-- A holomorphic map that is injective on an open set preserves the orientation there. -/
theorem preservesAt_complexOrientation {f : Y → Z} {U : Set Y} (hU : IsOpen U)
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U) (hi : InjOn f U) {x : Y} (hx : x ∈ U) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x ∧
      (complexOrientation Y).PreservesAt (complexOrientation Z) f x := by
  have hd := ((hf x hx).mdifferentiableAt (hU.mem_nhds hx)).hasMFDerivAt
  let e := (StableMappingClass.Moduli.isLocalDiffeomorphAt_of_injOn hU hf hi
    hx).mfderivToContinuousLinearEquiv (by simp)
  set D : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) f x
  have hR : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x (D.restrictScalars ℝ) :=
    ⟨hd.1, HasFDerivWithinAt.restrictScalars ℝ hd.2⟩
  refine ⟨hR.mdifferentiableAt, Manifold.Orientation.preservesAt_of_basis_det_pos
    Complex.finrank_real_complex Complex.finrank_real_complex Complex.basisOneI Complex.basisOneI
    (complexOrientation_toFun x) (complexOrientation_toFun (f x)) ?_⟩
  rw [hR.mfderiv]
  refine lt_of_lt_of_eq ?_ (Basis.det_comp Complex.basisOneI
    (D.toLinearMap.restrictScalars ℝ) Complex.basisOneI).symm
  rw [Basis.det_self, mul_one, LinearMap.det_restrictScalars, LinearMap.det_ring,
    Algebra.norm_complex_apply, Complex.normSq_pos]
  exact fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (e.map_eq_zero_iff.1 h)

/-- The class `c` is **the class of the part** `U` of a surface: it is that of a cycle in `U` which
represents the orientation at every point of `U`. -/
def IsPartClass (U : Set Y) (c : (singularChainComplexB ℤ Y).homology 2) : Prop :=
  ∃ z : singularChain Y 2, singularChainBoundary Y 2 z = 0 ∧ z ∈ singularChainsIn Y U 2 ∧
    (∀ y ∈ U, IsLocalCycleAt (complexOrientation Y) z y) ∧ c =
      cycleClass ℤ (singularChainComplexB ℤ Y) 2 ((singularChainLinearEquivFinsupp ℤ Y 2).symm z)

section

variable (Y) [CompactSpace Y]

/-- **The fundamental class** of a compact Riemann surface: the class of its fundamental cycles. -/
def fundamentalClass : (singularChainComplexB ℤ Y).homology 2 :=
  cycleClass ℤ (singularChainComplexB ℤ Y) 2 ((singularChainLinearEquivFinsupp ℤ Y 2).symm
    (exists_isFundamentalCycle_of_compactSpace (complexOrientation Y)
      Complex.finrank_real_complex).choose)

end

theorem fundamentalClass_eq [CompactSpace Y] {z : singularChain Y 2}
    (hz : IsFundamentalCycle (complexOrientation Y) z) : fundamentalClass Y =
      cycleClass ℤ (singularChainComplexB ℤ Y) 2 ((singularChainLinearEquivFinsupp ℤ Y 2).symm z) :=
  have h := (exists_isFundamentalCycle_of_compactSpace (complexOrientation Y)
      Complex.finrank_real_complex).choose_spec
  (cycleClass_symm_eq_iff _ _ h.boundary_eq_zero hz.boundary_eq_zero).2
    (hz.exists_boundary_eq_sub h)

/-- The image of the fundamental class under an injective holomorphic map. -/
theorem isPartClass_map [CompactSpace Y] {f : C(Y, Z)} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hi : Injective f) : IsPartClass (range f)
      ((HomologicalComplex.homologyMap (singularChainMap ℤ f) 2).hom (fundamentalClass Y)) := by
  obtain ⟨z, hz⟩ := exists_isFundamentalCycle_of_compactSpace (complexOrientation Y)
    Complex.finrank_real_complex
  refine ⟨singularChainPush 2 f z, ?_, singularChainPush_mem_singularChainsIn_of_forall _ f
    mem_range_self z, ?_, ?_⟩
  · rw [singularChainBoundary_singularChainPush, hz.boundary_eq_zero, map_zero]
  · rintro _ ⟨y, rfl⟩
    obtain ⟨hd, ho⟩ := preservesAt_complexOrientation isOpen_univ hf.mdifferentiableOn hi.injOn
      (mem_univ y)
    exact IsLocalCycleAt.push Complex.finrank_real_complex f BoundarylessManifold.isInteriorPoint
      BoundarylessManifold.isInteriorPoint hd ho (fun a h => hi h)
      (hz.2.2 y BoundarylessManifold.isInteriorPoint)
  · rw [fundamentalClass_eq hz, homologyMap_cycleClass_symm _ _ hz.boundary_eq_zero]

/-- **The class of a surface is the sum of the classes of its parts.** -/
theorem fundamentalClass_eq_sum [CompactSpace Y] {K : Type*} [Fintype K] {U : K → Set Y}
    (hd : Pairwise (Disjoint on U)) (hU : ⋃ k, U k = univ)
    {c : K → (singularChainComplexB ℤ Y).homology 2} (hc : ∀ k, IsPartClass (U k) (c k)) :
    fundamentalClass Y = ∑ k, c k := by
  classical
  choose z hb hz ho hc using hc
  have h : IsFundamentalCycle (complexOrientation Y) (∑ k, z k) := by
    refine isFundamentalCycle_iff.2 ⟨Complex.finrank_real_complex, ?_, fun y _ => ?_⟩
    · rw [map_sum, Finset.sum_eq_zero fun k _ => hb k]
      exact Submodule.zero_mem _
    · obtain ⟨k, hk⟩ := mem_iUnion.1 (hU ▸ mem_univ y)
      have hl (l : K) (hl : l ≠ k) : U l ⊆ {y}ᶜ := fun x hx hxy =>
        disjoint_left.1 (hd hl) hx (mem_singleton_iff.1 hxy ▸ hk)
      refine (ho k y hk).of_homologousRel ⟨0, ∑ l ∈ Finset.univ.erase k, z l, Submodule.sum_mem _
        fun l h => singularChainsIn_mono (hl l (Finset.ne_of_mem_erase h)) _ (hz l), ?_⟩
      rw [map_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      abel
  rw [fundamentalClass_eq h, map_sum, cycleClass_sum ℤ 2 _ _
    fun k _ => isCycle_singularChainLinearEquivFinsupp_symm _ (hb k)]
  exact Finset.sum_congr rfl fun k _ => (hc k).symm

end RiemannSurface
