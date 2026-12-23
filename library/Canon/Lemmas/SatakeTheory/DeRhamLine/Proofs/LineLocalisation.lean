import Canon.Lemmas.DerivedGeometry.DeRhamLine.Proofs.LineEquivalence
import Canon.Lemmas.FurtherTheory.DeRhamLine.LinearClause

/-!
# D-modules on the line as a localisation of connections

D-modules on the line are coCartesian families of modules over its points of finite type, the
crystal of a module with connection is given by Taylor transport, and the crystal of the free
connection is a compact generator whose endomorphisms are the Weyl algebra.

## Main results

* `DerivedGeometry.deRham_line_equiv_weylModules_proved`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

namespace DerivedGeometry

open Prestack DeRhamLine

/-- **D-modules on the line localise tuples of connections and complexes over the Weyl algebra.**
Pullback to the de Rham prestack is symmetric monoidal, D-modules on the point are the modules over
the field, and D-modules on the line are the localisation `Λ` of the tuples of modules with
connection and the localisation `L` of the complexes over the Weyl algebra, linearly over complexes
of vector spaces and compatibly with the forgetful functor and the unit.  D-modules with closed
support are computed from these localisations.

Route: the page states the results without proof; the argument is ours.
* Pullback to the de Rham prestack: `Prestack.exists_isToDeRham` and
  `Prestack.isSymMonFunctor_pullback`.
* The point: `Prestack.isEquivalence_pullback_evaluation_ground`.
* The localisations and their clauses: `DeRhamLine.exists_lineLocalizations` and
  `DeRhamLine.exists_lineClauses`. -/
theorem deRham_line_equiv_weylModules_proved (k : Type u) [Field k] [CharZero k] :
    let ground : {R : CommDGAlgCat.{u} k // IsSemifree R} :=
      ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩
    let pt : Prestack k := Spec ((toAnimated k).app _ (algebraVertex ground))
    let line : Prestack k := Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1)))
    let δ := lineDerivation k
    let W := WeylAlgebra k (Fin 1)
    (∀ Y : Prestack k, (∃ q, IsToDeRham (Y := Y) q) ∧ ∀ q, IsToDeRham (Y := Y) q →
      IsSymMonFunctor (qcohProj (deRham Y)) (qcohProj Y) (pullback q)) ∧
    (∀ q₀, IsToDeRham (Y := pt) q₀ →
      IsEquivalence (pullback q₀ ≫ evaluation pt (Spec.dgIdentityPoint (algebraVertex ground)))) ∧
    ∀ q₀ q₁, IsToDeRham (Y := pt) q₀ → IsToDeRham (Y := line) q₁ →
      ∃ (V : nerve (SemifreeOperators ground.1) ⟶ DModTensor pt)
        (Λ : nerve (ConnectionTuples δ) ⟶ DModTensor line)
        (L : nerve (ChainComplex (ModuleCat.{u} W) ℤ) ⟶ DMod line)
        (E : derivedInfinityCategory (ModuleCat.{u} W) ⟶ DMod line)
        (π : line ⟶ pt),
        V ≫ qcohProj (deRham pt) = SemifreeOperators.toNFin ground.1 ∧
        AreNaturallyEquivalentOver (modProj _)
          (V ≫ pullback q₀ ≫ evaluation pt (Spec.dgIdentityPoint (algebraVertex ground)))
          (constantForms ground) ∧
        Λ ≫ qcohProj (deRham line) = ConnectionTuples.toNFin δ ∧
        IsLocalization Λ (ConnectionTuples.quasiIsos δ) ∧
        AreNaturallyEquivalentOver (modProj _)
          (Λ ≫ pullback q₁ ≫
            evaluation line (Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1))))
          (nerveMap (ConnectionTuples.forget δ) ≫ constantForms (polynomialDGAlgebra k 1)) ∧
        IsLinearSymMonFunctor (ConnectionTuples.toNFin δ) (qcohProj (deRham line))
          (nerveMap (constantConnections δ)) (V ≫ dmodPullback π) Λ ∧
        IsLocalization L
          {e | QuasiIso (show ComposableArrows (ChainComplex (ModuleCat.{u} W) ℤ) 1 from e).hom} ∧
        AreNaturallyEquivalentOver (qcohProj (deRham line))
          (nerveMap (toWeylComplex k) ≫ L ≫ (DMod line).ι)
          (nerveMap (ConnectionModule.single δ) ≫ Λ) ∧
        IsEquivalence E ∧
        AreNaturallyEquivalentOver (qcohProj (deRham line))
          (derivedOfFibrant (ModuleCat.{u} W) ≫ E ≫ (DMod line).ι)
          (nerveMap (IsFibrantComplex (ModuleCat.{u} W)).ι ≫ L ≫ (DMod line).ι) ∧
        ∃ h, SymmetricMonoidalInfinityCategory.IsUnitObject ⟨_, qcohProj (deRham line), h⟩
          (L.app _ (ComposableArrows.mk₀
            ((HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj
              (AffineDModule.structureSheaf k (Fin 1))))) := by
  intro ground pt line δ W
  obtain ⟨hY, hpt, hline⟩ := deRham_line_of_equivalence k fun _ _ hinv hL₀s hE₀L =>
    isEquivalence_of_derivedOfFibrant hinv hL₀s hE₀L
  refine ⟨hY, hpt, fun q₀ q₁ hq₀ hq₁ => ?_⟩
  obtain ⟨V, Λ, L, E, π, hV, hVc, hΛ, hΛl, hf, hVπ, hL, hLs, hE, hEL, hu⟩ :=
    hline q₀ q₁ hq₀ hq₁
  exact ⟨V, Λ, L, E, π, hV, hVc, hΛ, hΛl, hf,
    FurtherTheory.DeRhamLine.isLinearSymMonFunctor_of_isLocalization π hΛ hΛl hVπ,
    hL, hLs, hE, hEL, hu⟩

end DerivedGeometry
