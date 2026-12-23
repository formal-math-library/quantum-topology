import Canon.Lemmas.WeightDuality.CoefficientExt

/-!
# The part of an injective resolution that a scalar kills

Let `a` be a regular element of a ring `R`, and `Q₀` a sheaf of `R`-modules on which multiplication
by `a` is surjective, with kernel `N`. An injective resolution of `Q₀` gives one of `N` over
`R ⧸ a`: its part that `a` kills.

## Main result

* `WebsterWilliamson.exists_coextend_resolution`
-/

open CategoryTheory DerivedCategory Limits Opposite EtaleDuality

namespace WebsterWilliamson

/-- Let `I` be an injective resolution of a sheaf `Q₀` on which multiplication by `a` is surjective
with kernel `N`. The part of `I` that `a` kills is an injective resolution of `N`. -/
theorem exists_coextend_resolution {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C]
    {J : GrothendieckTopology C} {R : Type} [CommRing R] {a : R} (ha : a ∈ nonZeroDivisors R)
    [HasDerivedCategory (Sheaf J (ModuleCat.{0} R))]
    [HasDerivedCategory (Sheaf J (ModuleCat.{0} (R ⧸ Ideal.span {a})))]
    {Q₀ : Sheaf J (ModuleCat.{0} R)} {N : Sheaf J (ModuleCat.{0} (R ⧸ Ideal.span {a}))}
    {i : (restrictSheafScalars J R _).obj N ⟶ Q₀} {w : i ≫ (a • 𝟙 Q₀) = 0}
    (hS : (ShortComplex.mk i (a • 𝟙 Q₀) w).ShortExact)
    {I : CochainComplex (Sheaf J (ModuleCat.{0} R)) ℤ} (n : ℤ) [I.IsStrictlyGE n]
    (hI : ∀ i, Injective (I.X i)) (e : Q.obj I ≅ (singleFunctor _ 0).obj Q₀) :
    let I' := ((coextendSheafScalars J R (R ⧸ Ideal.span {a})).mapHomologicalComplex (.up ℤ)).obj I
    (∀ i, Injective (I'.X i)) ∧ Nonempty (Q.obj I' ≅ (singleFunctor _ 0).obj N) := by
  let G := coextendSheafScalars J R (R ⧸ Ideal.span {a})
  let adj := restrictCoextendSheafAdj J R (R ⧸ Ideal.span {a})
  have : G.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj
  refine ⟨fun i ↦ have := hI i; inferInstanceAs (Injective (G.obj (I.X i))), ?_⟩
  obtain ⟨e'⟩ := nonempty_rightDerivedFunctorPlus_kernel_iso (isExactOnInjectives_counit adj
    (β := Linear.toCatCenter R (Sheaf J (ModuleCat.{0} R)) a) (smul_id_restrictSheafScalars J)
    (fun _ ↦ essImage_restrictSheafScalars J)
    fun I _ ↦ epi_smul_id_of_mem_nonZeroDivisors J ha I) hS
  let K : HomotopyCategory.Plus (Sheaf J (ModuleCat.{0} R)) :=
    ⟨(HomotopyCategory.quotient _ _).obj I, (HomotopyCategory.plus_quotient_obj_iff _).2 ⟨n, ‹_›⟩⟩
  have := G.isIso_rightDerivedUnit_of_injective (K := K) hI
  let i : Plus.Qh.obj K ≅ (Plus.singleFunctor _ 0).obj Q₀ :=
    Plus.ι.preimageIso ((quotientCompQhIso _).app I ≪≫ e ≪≫ (Plus.singleFunctorιIso _ 0).symm.app _)
  exact ⟨(quotientCompQhIso _).symm.app _ ≪≫ Plus.ι.mapIso (asIso (G.rightDerivedFunctorPlusUnit.app
    K) ≪≫ G.rightDerivedFunctorPlus.mapIso i ≪≫ e') ≪≫ (Plus.singleFunctorιIso _ 0).app _⟩

end WebsterWilliamson
