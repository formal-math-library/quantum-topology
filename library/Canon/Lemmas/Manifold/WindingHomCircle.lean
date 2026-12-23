/-
The class of the identity of the circle, and naturality of classes of circle-valued maps.
-/
import Canon.Lemmas.CWComplex.CircleRing
import Canon.Manifold.Period
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Classes of circle-valued maps: naturality and the circle itself

The class in `H¹ = Hom(H₁, ℤ)` of a map to the unit circle is natural in the space, and that of
the identity of the circle is an isomorphism.

## Main results

* `AlgebraicTopology.IsWindingHom.comp_continuousMap`: naturality.
* `AlgebraicTopology.exists_addEquiv_isWindingHom_circle`: the class of the identity.
-/

open CategoryTheory UnitAddCircle
open scoped Real

noncomputable section

namespace AlgebraicTopology

/-- The class of a circle-valued function is natural: for a continuous map `f : Y → X` the class
of `F ∘ f` is the class of `F` composed with the map that `f` induces on first homology. -/
theorem IsWindingHom.comp_continuousMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {F : X → ℂ}
    {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) →+ ℤ}
    (h : IsWindingHom F α) (f : C(Y, X)) :
    IsWindingHom (fun y => F (f y))
      (α.comp (HomologicalComplex.homologyMap (singularChainMap ℤ f) 1).hom.toAddMonoidHom) := by
  refine ⟨h.1.comp f.continuous, fun y => h.2.1 (f y), fun σ θ hσ hθ => ?_⟩
  have hc := isCycle_ofSimplex_one ℤ σ hσ.symm
  show ((α ((HomologicalComplex.homologyMap (singularChainMap ℤ f) 1).hom
    (cycleClass ℤ (singularChainComplexB ℤ Y) 1
      (singularChainComplexB.ofSimplex ℤ 1 σ))) : ℤ) : ℝ) = _
  rw [homologyMap_cycleClass ℤ _ 1 _ hc, singularChainComplexB.map_ofSimplex]
  exact h.2.2 (f.comp σ) θ (congrArg f hσ) hθ

/-- The class of the identity of the circle is an isomorphism. -/
theorem exists_addEquiv_isWindingHom_circle :
    ∃ α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Circle)) ≃+ ℤ,
      IsWindingHom (fun v : Circle => (v : ℂ)) α.toAddMonoidHom := by
  let e : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  let φ := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).mapIso (TopCat.isoOfHomeo (X := TopCat.of Circle) (Y := TopCat.of UnitAddCircle) e.symm)
  refine ⟨φ.toLinearEquiv.toAddEquiv.trans (homologyOneEquivOfRing ℤ).toAddEquiv,
    continuous_subtype_val, fun v => Circle.norm_coe v, fun σ θ hσ hθ => ?_⟩
  have hexp : Complex.exp (2 * π * θ (stdSimplex.vertex 1) * Complex.I) =
      Complex.exp (2 * π * θ (stdSimplex.vertex 0) * Complex.I) := by
    rw [← hθ, ← hθ, hσ]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  have hk' : θ (stdSimplex.vertex 1) = θ (stdSimplex.vertex 0) + k := by
    have h2 : ((θ (stdSimplex.vertex 1) - θ (stdSimplex.vertex 0) - k : ℝ) : ℂ) *
        (2 * π * Complex.I) = 0 := by
      push_cast
      linear_combination hk
    have h3 := Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right Complex.two_pi_I_ne_zero)
    linarith
  have hcomp : (e.symm : C(Circle, UnitAddCircle)).comp σ = coeMap.comp θ := by
    ext s
    show e.symm (σ s) = coeMap (θ s)
    rw [coeMap_apply, Homeomorph.symm_apply_eq]
    refine Subtype.ext ((hθ s).trans ?_)
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, Circle.coe_exp]
    push_cast
    ring_nf
  have hc := isCycle_ofSimplex_one ℤ σ hσ.symm
  show ((homologyOneEquivOfRing ℤ ((HomologicalComplex.homologyMap
    (singularChainMap ℤ (e.symm : C(Circle, UnitAddCircle))) 1).hom
    (cycleClass ℤ (singularChainComplexB ℤ Circle) 1
      (singularChainComplexB.ofSimplex ℤ 1 σ))) : ℤ) : ℝ) = _
  rw [homologyMap_cycleClass ℤ _ 1 _ hc, singularChainComplexB.map_ofSimplex, hcomp,
    homologyOneEquivOfRing_cycleClass ℤ θ k hk', hk']
  simp

end AlgebraicTopology
