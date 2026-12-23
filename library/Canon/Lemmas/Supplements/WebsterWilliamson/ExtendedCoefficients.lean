import Canon.Lemmas.Supplements.WebsterWilliamson.ConstructibleMembers
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.Constructible

/-!
# Constructible sheaves with extended coefficients

Let `O` be a finite free algebra over a ring `A`, such as the ring of integers of a finite extension
of the field of `ℓ`-adic numbers over the ring of `ℓ`-adic integers. The extension of scalars to `O`
preserves constructible sheaves.

## Main result

* `Supplements.WebsterWilliamson.constructibleSheaf_coextendScalars`
-/

open CategoryTheory StatementNotions.WebsterWilliamson WebsterWilliamson QuotientStack

noncomputable section

namespace Supplements.WebsterWilliamson

variable {A O : Type} [CommRing A] [CommRing O] [Algebra A O] [Module.Free A O] [Module.Finite A O]
  {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] [IsAlgClosure k F]

variable (O) in
/-- The extension of scalars to a finite free algebra preserves constructible sheaves. -/
theorem constructibleSheaf_coextendScalars
    {K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} A)} (hK : constructibleSheaf S F A K) :
    constructibleSheaf S F O
      ((sheafCompose _ (ModuleCat.coextendScalars.{0, 0, 0} (algebraMap A O))).obj K) := by
  let b := (Module.Free.chooseBasis A O).map (scalarModuleEquiv A O).symm
  let e (V : ModuleCat.{0} A) := ModuleCat.CoextendScalars.equiv (algebraMap A O) V
  have h : IsPower (ModuleCat.coextendScalars.{0, 0, 0} (algebraMap A O))
      fun V (i : Module.Free.ChooseBasisIndex A O) ↦
        { toFun s := e V s (b i)
          map_zero' := rfl
          map_add' _ _ := rfl } :=
    ⟨fun _ _ _ ↦ rfl, fun V ↦ (b.constr A).symm.bijective.comp (e V).bijective,
      fun {V} U c s hs i ↦ (b.span_eq ▸ Submodule.span_le.2 (Set.range_subset_iff.2 hs) :
        ⊤ ≤ U.comap (e V s)) trivial⟩
  have hK := constructibleSheaf_iff.1 hK
  exact constructibleSheaf_iff.2 ⟨fun p Z hZ hZ' ↦ (hK.1 p Z hZ hZ').imp fun _ hU ↦
    ⟨hU.1, hU.2.1, h.isLocallyConstantOn hU.2.2⟩, fun f ↦ h.isInverseImage hK.2⟩

end Supplements.WebsterWilliamson
