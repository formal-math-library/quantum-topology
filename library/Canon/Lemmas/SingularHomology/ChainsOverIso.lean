/-
The singular chains with coefficients in a ring form Mathlib's singular chain complex.
-/
import Canon.Lemmas.Links2.Subdivision.Singular
import Canon.Lemmas.SingularHomology.ChainModule

/-!
# Singular chains with coefficients and Mathlib's singular chain complex

The functor `TopCat.singularChainComplexOver R` is built from the free modules on the singular
simplices.  It is naturally isomorphic to Mathlib's singular chain complex with coefficients in `R`,
and the isomorphism carries the chain of a simplex to the chain of that simplex.
-/

universe u v

open AlgebraicTopology CategoryTheory Opposite Simplicial

namespace TopCat

/-- **The singular chains with coefficients in a commutative ring `R` are Mathlib's singular chain
complex with coefficients in `R`**, naturally in the space, and the chain of a singular simplex
corresponds to the chain of this simplex. -/
theorem exists_singularChainComplexOver_iso (R : Type v) [CommRing R] :
    ∃ e : singularChainComplexOver.{v, u} R ≅
        (singularChainComplexFunctor (ModuleCat.{max u v} R)).obj (ModuleCat.of R (ULift.{u} R)),
      ∀ (X : TopCat.{u}) (n : ℕ) (σ : (toSSet.obj X) _⦋n⦌),
        ((e.hom.app X).f n).hom (Finsupp.single σ 1 : (toSSet.obj X) _⦋n⦌ →₀ R) =
          singularSimplexChain R σ := by
  have hs (X : TopCat.{u}) (n : ℕ) (σ : (toSSet.obj X) _⦋n⦌) :
      (singularChainLinearEquivFinsupp R X n).symm (Finsupp.single σ 1) =
        singularSimplexChain R σ :=
    (LinearEquiv.symm_apply_eq _).2 (singularChainLinearEquivFinsupp_singularSimplexChain R σ).symm
  refine ⟨NatIso.ofComponents (fun X => HomologicalComplex.Hom.isoOfComponents
    (fun n => (singularChainLinearEquivFinsupp R X n).symm.toModuleIso) ?_) fun {X Y} f => ?_,
    fun X n σ => hs X n σ⟩
  · rintro _ j rfl
    refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_)
    refine (congrArg _ (hs X (j + 1) σ)).trans ((d_singularSimplexChain R (X := X) σ).trans ?_)
    refine Eq.trans ?_ (congrArg (singularChainLinearEquivFinsupp R X j).symm
      (Published2.SingularChain.d_single R X j σ)).symm
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => ((map_zsmul _ _ _).trans (congrArg _ (hs X j _))).symm
  · ext n : 1
    refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_)
    refine Eq.trans ?_ ((congrArg _ (hs X n σ)).trans (map_singularSimplexChain R f.hom σ)).symm
    refine (congrArg (singularChainLinearEquivFinsupp R Y n).symm
      (Finsupp.mapDomain_single (f := (toSSet.map f).app (op ⦋n⦌)) (a := σ) (b := (1 : R)))).trans
        (hs Y n _)

end TopCat
