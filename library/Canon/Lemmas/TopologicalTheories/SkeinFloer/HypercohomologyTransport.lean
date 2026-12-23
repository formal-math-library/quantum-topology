/-
Hypercohomology depends only on the object of the derived category.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.ClopenDecomposition
import Canon.MicrolocalSheaf.MicroSupport

/-!
# Hypercohomology along isomorphisms of the derived category

Hypercohomology of bounded below complexes takes isomorphic objects of the derived category to
isomorphic modules.  So on an open piece where the inverse image of a complex is a sheaf in one
degree, its hypercohomology is that of this sheaf.

* `FarTopology.SkeinFloer.nonempty_hypercohomologyIso_of_derivedIso`: invariance.
* `FarTopology.SkeinFloer.nonempty_hypercohomologyIso_openRestrict_of_iso_single`: on a piece.
* `FarTopology.SkeinFloer.finite_finrank_hypercohomology_eq_card_of_iso_single`: the count.
-/

universe u

open CategoryTheory Limits TopologicalSpace Topology Opposite TopCat.Sheaf.Microlocal
open ClassicalLanglands MicrolocalSheaf

noncomputable section

namespace FarTopology.SkeinFloer

variable {k : Type u} [CommRing k] {X Y : TopCat.{u}}

/-- Bounded below complexes isomorphic in the derived category have the same hypercohomology. -/
theorem nonempty_hypercohomologyIso_of_derivedIso
    {K L : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} k) X)}
    (h : letI := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{u} k) X)
      Nonempty (DerivedCategory.Q.obj K.obj ≅ DerivedCategory.Q.obj L.obj)) (n : ℤ) :
    Nonempty ((hypercohomology k X n).obj K ≅ (hypercohomology k X n).obj L) := by
  let := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{u} k) X)
  let := HasDerivedCategory.standard (ModuleCat.{u} k)
  obtain ⟨e⟩ := h
  let q := DerivedCategory.quotientCompQhIso (TopCat.Sheaf (ModuleCat.{u} k) X)
  let e' : DerivedCategory.Plus.Q.obj K ≅ DerivedCategory.Plus.Q.obj L :=
    DerivedCategory.Plus.ι.preimageIso (q.app K.obj ≪≫ e ≪≫ (q.app L.obj).symm)
  exact ⟨((globalSections k X).rightDerivedFunctorPlus ⋙
    DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} k) n).mapIso e'⟩

/-- A sheaf in one degree as a bounded below complex. -/
abbrev singlePlus (d : ℤ) (F : TopCat.Sheaf (ModuleCat.{u} k) X) :
    CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} k) X) :=
  ⟨(CochainComplex.singleFunctor _ d).obj F, d, inferInstance⟩

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

/-- On an open piece where the derived inverse image of a complex is the sheaf `F` in degree `d`,
its hypercohomology is that of `F` in degree `d`. -/
theorem nonempty_hypercohomologyIso_openRestrict_of_iso_single {j : Y ⟶ X}
    (hj : IsOpenEmbedding j) (K : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} k) X)) {d : ℤ}
    {F : TopCat.Sheaf (ModuleCat.{u} k) Y}
    (h : letI := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{u} k) X)
      letI := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{u} k) Y)
      Nonempty ((derivedInverseImage k j).obj (DerivedCategory.Q.obj K.obj) ≅
        (DerivedCategory.singleFunctor _ d).obj F)) (n : ℤ) :
    Nonempty ((hypercohomology k Y n).obj ((openRestrict (R := k) hj).mapCochainComplexPlus.obj K) ≅
      (hypercohomology k Y n).obj (singlePlus d F)) := by
  let := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{u} k) X)
  let := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{u} k) Y)
  obtain ⟨e⟩ := h
  refine nonempty_hypercohomologyIso_of_derivedIso ⟨?_⟩ n
  exact DerivedCategory.Q.mapIso
      (((NatIso.mapHomologicalComplex (hj.sheafPullbackIso (ModuleCat.{u} k))
        (ComplexShape.up ℤ)).app K.obj).symm) ≪≫
    ((TopCat.Sheaf.pullback (ModuleCat.{u} k) j).mapDerivedCategoryFactors.app K.obj).symm ≪≫
    e ≪≫ (DerivedCategory.singleFunctorIsoCompQ _ d).app F

variable {ι : Type*} [Finite ι] {Z : ι → TopCat.{u}} {e : ∀ i, Z i ⟶ X}

/-- **The count**: a complex that on each of finitely many disjoint open pieces covering `X` is a
sheaf in one degree with one-dimensional hypercohomology in degree `n` has finite hypercohomology
in degree `n`, of dimension the number of pieces. -/
theorem finite_finrank_hypercohomology_eq_card_of_iso_single [StrongRankCondition k]
    (he : ∀ i, IsOpenEmbedding (e i))
    (hd : Pairwise fun a b => Disjoint (Set.range (e a)) (Set.range (e b)))
    (hc : ∀ x, ∃ i, x ∈ Set.range (e i))
    (K : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} k) X)) (d : ι → ℤ)
    (F : ∀ i, TopCat.Sheaf (ModuleCat.{u} k) (Z i)) (n : ℤ)
    (h : ∀ i, letI := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{u} k) X)
      letI := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{u} k) (Z i))
      Nonempty ((derivedInverseImage k (e i)).obj (DerivedCategory.Q.obj K.obj) ≅
        (DerivedCategory.singleFunctor _ (d i)).obj (F i)))
    (hF : ∀ i, Nonempty ((hypercohomology k (Z i) n).obj (singlePlus (d i) (F i)) ≃ₗ[k] k)) :
    Module.Finite k ((hypercohomology k X n).obj K) ∧
      Module.finrank k ((hypercohomology k X n).obj K) = Nat.card ι :=
  finite_finrank_hypercohomology_eq_card he hd hc K n fun i =>
    ⟨(nonempty_hypercohomologyIso_openRestrict_of_iso_single (he i) K (h i)
      n).some.toLinearEquiv.trans
      (hF i).some⟩

end FarTopology.SkeinFloer

end
