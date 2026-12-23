import Canon.Lemmas.LanglandsStatement.Satake.SemisimpleLevel
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.IntermediateProducts
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.SelfDualIntermediate
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.GraphDimensions
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.DualVanishing
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LiftIntermediate

/-!
# Products of lifts have no low classes

The product of the lifts of simple modules of the Satake category to the graphs of loops is the
intermediate extension of an irreducible set of pairs of graphs, so it is its own dual. Hence for a
self-dual realisation it has no maps to inverse images along the composition of graphs in degrees
below the relative dimension less that of the jets. By semisimplicity the same holds for the lifts
of all modules of the category, and for products of three.

## Main results

* `SatakeTheory.nonempty_duality_liftProduct_iso`: the product is its own dual.
* `SatakeTheory.IsSelfDual.eq_zero_of_windowModules`: no low classes from the product of two lifts.
* `SatakeTheory.IsSelfDual.eq_zero_of_windowModules_threefold`: nor from the product of three.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands ClassicalLanglands.ProperComparison
  DerivedCategory DerivedGeometry LanglandsSatake LanglandsStatement Opposite TopologicalSpace

namespace SatakeTheory

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_graphAmbient
  smooth_prod smooth_graphComp

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {a b c d : ℕ}

section Simple

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {P : HopfAlgebra.BorelTorus k H X}
  (hG : HopfAlgebra.IsReductive k H)

include hG

/-- The lift of a simple module is the intermediate extension of an irreducible set of graphs of
loops. -/
theorem exists_isIntermediateExtension_graphLift (hab : a ≤ b)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hA : windowModules ρ P a b A) (hS : IsSimpleDModule A) :
    ∃ S ⊆ (graphLocus ρ a b : Set (graphAmbient ρ a b).left), IsLocallyClosed S ∧
      IsIrreducible S ∧
        IsIntermediateExtensionOfStructure (graphAmbient ρ a b) S ((graphLift ρ a b).obj A) := by
  obtain ⟨m, hm, hI⟩ := ρ.exists_isIntersectionCohomology_of_mono hG P (𝟙 A) hA.1 hS
  obtain ⟨h, hi⟩ := isIntermediateExtensionOfStructure_graphLift_schubertCell hG hab hA hm hI
  exact ⟨_, Set.inter_subset_left, (graphLocus ρ a b).isClosed.isLocallyClosed.inter
    ((ρ.isLocallyClosed_schubertCell P m).preimage (graphLattice ρ a b).left.continuous), hi, h⟩

variable (hab : a ≤ b) (hbc : b ≤ c)
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}
  {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
  (hA : windowModules ρ P b c A) (hSA : IsSimpleDModule A)
  (hB : windowModules ρ P a b B) (hSB : IsSimpleDModule B)

include hab hbc hA hSA hB hSB

/-- The product of the lifts of two simple modules is the intermediate extension of an irreducible
set of pairs of graphs of loops. -/
theorem exists_isIntermediateExtension_liftProduct :
    ∃ S ⊆ (OneLabel.pairLocus ρ a b c : Set (graphAmbient ρ b c ⨯ graphAmbient ρ a b).left),
      IsLocallyClosed S ∧ IsIrreducible S ∧
        IsIntermediateExtensionOfStructure (graphAmbient ρ b c ⨯ graphAmbient ρ a b) S
          (liftProduct ρ a b c A B) := by
  obtain ⟨S, hS, hlS, hiS, hS'⟩ := exists_isIntermediateExtension_graphLift hG hbc hA hSA
  obtain ⟨T, hT, hlT, hiT, hT'⟩ := exists_isIntermediateExtension_graphLift hG hab hB hSB
  have := compactSpace_prod (graphAmbient ρ b c) (graphAmbient ρ a b)
  obtain ⟨h, hi⟩ := isIntermediateExtensionOfStructure_externalProduct hlS hiS hlT hiT hS' hT'
  exact ⟨_, fun z hz => ⟨hS hz.1, hT hz.2⟩, (hlS.preimage (Scheme.Hom.continuous _)).inter
    (hlT.preimage (Scheme.Hom.continuous _)), hi, h⟩

variable [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

/-- The product of the lifts of two simple modules is its own dual. -/
theorem nonempty_duality_liftProduct_iso :
    Nonempty ((duality (graphAmbient ρ b c ⨯ graphAmbient ρ a b)).obj
        (op ((singleFunctor _ 0).obj (liftProduct ρ a b c A B))) ≅
      (singleFunctor _ 0).obj (liftProduct ρ a b c A B)) := by
  obtain ⟨S, -, hlS, hiS, hM⟩ :=
    exists_isIntermediateExtension_liftProduct hG hab hbc hA hSA hB hSB
  have := compactSpace_prod (graphAmbient ρ b c) (graphAmbient ρ a b)
  exact nonempty_duality_iso_of_isIntermediateExtension hlS hiS hM

omit [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))] in
/-- The product of the lifts of two simple modules lives on one part of relative dimension. -/
theorem IsSelfDual.isZeroOn_liftProduct (hρ : IsSelfDual ρ)
    (V : (graphAmbient ρ b c ⨯ graphAmbient ρ a b).left.Opens)
    (hV : Disjoint V (relativeDimensionPart (graphComp ρ a b c)
      (((b + c) ^ 2 + (a + b) ^ 2 - (a + c) ^ 2) * ∑ j, ρ.size j ^ 2))) :
    IsZeroOn (liftProduct ρ a b c A B) V := by
  obtain ⟨S, hS, -, -, hM⟩ :=
    exists_isIntermediateExtension_liftProduct hG hab hbc hA hSA hB hSB
  exact fun W hW => hM.2.1 W fun z hz h => hV.le_bot ⟨hW hz, hρ.mem_relativeDimensionPart hab hbc
    (closure_minimal hS (OneLabel.pairLocus ρ a b c).isClosed h)⟩

/-- **No low classes**, for simple modules. -/
theorem IsSelfDual.eq_zero_of_isSimpleDModule (hρ : IsSelfDual ρ)
    {K : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ a c))}
    (hK : IsHolonomicDModule K) {j : ℤ}
    (hj : j < ((b + c) ^ 2 + (a + b) ^ 2 - (a + c) ^ 2) * ∑ j, ρ.size j ^ 2 -
      jetsDimension k H (2 * b))
    (g : (singleFunctor _ 0).obj (liftProduct ρ a b c A B) ⟶
      ((singleFunctor _ 0).obj (transferPullback (graphComp ρ a b c) K))⟦j⟧) : g = 0 := by
  have h0 := hρ.isZeroOn_liftProduct hG hab hbc hA hSA hB hSB
  obtain ⟨e⟩ := nonempty_duality_liftProduct_iso hG hab hbc hA hSA hB hSB
  have hM : IsHolonomicDModule (liftProduct ρ a b c A B) :=
    isHolonomicDModule_liftProduct ρ hA.1.1 hB.1.1
  exact eq_zero_of_dual_windows hG hab hbc hA hB hM e h0 hj hK g

end Simple

section General

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {P : HopfAlgebra.BorelTorus k H X}
  (hG : HopfAlgebra.IsReductive k H) (hdec : ρ.IsSumOfIntersectionCohomologyAtLevels P)

include hG hdec

/-- Maps out of the values of an additive functor at the modules of a window vanish when those out
of its values at simple modules do. -/
theorem eq_zero_of_forall_isSimpleDModule {D : Type*} [Category* D] [Preadditive D]
    (F : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)) ⥤ D) [F.Additive]
    {T : D} (hab : a ≤ b)
    (h : ∀ S, windowModules ρ P a b S → IsSimpleDModule S → ∀ g : F.obj S ⟶ T, g = 0)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hA : windowModules ρ P a b A) (g : F.obj A ⟶ T) : g = 0 := by
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  obtain ⟨r, l, S, s, hS, rfl, ⟨hs⟩⟩ := hdec b A hA.1
  rw [← Category.id_comp g, ← F.map_id, ← CategoryTheory.Limits.IsBilimit.total hs, F.map_sum,
    Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi := MatrixRealisation.IsIntersectionCohomology.isSimpleDModule hG P ρ (hS i).1 (hS i).2
  rw [F.map_comp, Category.assoc, h (S i) ((windowModules_iff hab).2
    ⟨isSatakeModule_of_mono hA.1 (s.ι i) hi.1, hA.2.1.imp fun _ h => ⟨h.1, fun V hV =>
      isZeroOn_of_mono (s.ι i) (h.2 V hV)⟩⟩) hi (F.map (s.ι i) ≫ g), comp_zero]

variable [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

/-- **No low classes** from the product of two lifts to an inverse image along the composition. -/
theorem IsSelfDual.eq_zero_of_windowModules (hρ : IsSelfDual ρ) (hab : a ≤ b) (hbc : b ≤ c)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hA : windowModules ρ P b c A) (hB : windowModules ρ P a b B)
    {K : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ a c))}
    (hK : IsHolonomicDModule K) {j : ℤ}
    (hj : j < ((b + c) ^ 2 + (a + b) ^ 2 - (a + c) ^ 2) * ∑ j, ρ.size j ^ 2 -
      jetsDimension k H (2 * b))
    (g : (singleFunctor _ 0).obj (liftProduct ρ a b c A B) ⟶
      ((singleFunctor _ 0).obj (transferPullback (graphComp ρ a b c) K))⟦j⟧) : g = 0 := by
  have h₁ : ((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).flip.obj
    ((graphLift ρ a b).obj B)).Additive := additive_externalProduct_flip_obj _
  refine eq_zero_of_forall_isSimpleDModule hG hdec (graphLift ρ b c ⋙
    (externalProduct _ _).flip.obj ((graphLift ρ a b).obj B) ⋙ singleFunctor _ 0) hbc
      (fun S hS hs => ?_) hA g
  have h₂ : ((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).obj
    ((graphLift ρ b c).obj S)).Additive := additive_externalProduct_obj _
  exact eq_zero_of_forall_isSimpleDModule hG hdec (graphLift ρ a b ⋙ (externalProduct _ _).obj
    ((graphLift ρ b c).obj S) ⋙ singleFunctor _ 0) hab
      (fun S' hS' hs' => hρ.eq_zero_of_isSimpleDModule hG hab hbc hS hs hS' hs' hK hj) hB

end General

section Threefold

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {P : HopfAlgebra.BorelTorus k H X}
  (hG : HopfAlgebra.IsReductive k H) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)

include hG hab hbc hcd

/-- The product of the lifts of three simple modules is the intermediate extension of an irreducible
set of triples of graphs of loops. -/
theorem exists_isIntermediateExtension_threefold
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient d k))}
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}
    {C : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hA : windowModules ρ P c d A) (hSA : IsSimpleDModule A) (hB : windowModules ρ P b c B)
    (hSB : IsSimpleDModule B) (hC : windowModules ρ P a b C) (hSC : IsSimpleDModule C) :
    ∃ S ⊆ (OneLabel.tripleLocus ρ a b c d :
        Set ((graphAmbient ρ c d ⨯ graphAmbient ρ b c) ⨯ graphAmbient ρ a b).left),
      IsLocallyClosed S ∧ IsIrreducible S ∧ IsIntermediateExtensionOfStructure
        ((graphAmbient ρ c d ⨯ graphAmbient ρ b c) ⨯ graphAmbient ρ a b) S
          (((externalProduct _ _).obj (liftProduct ρ b c d A B)).obj
            ((graphLift ρ a b).obj C)) := by
  obtain ⟨S, hS, hlS, hiS, hS'⟩ :=
    exists_isIntermediateExtension_liftProduct hG hbc hcd hA hSA hB hSB
  obtain ⟨T, hT, hlT, hiT, hT'⟩ := exists_isIntermediateExtension_graphLift hG hab hC hSC
  have := compactSpace_prod (graphAmbient ρ c d) (graphAmbient ρ b c)
  have := compactSpace_prod (graphAmbient ρ c d ⨯ graphAmbient ρ b c) (graphAmbient ρ a b)
  obtain ⟨h, hi⟩ := isIntermediateExtensionOfStructure_externalProduct hlS hiS hlT hiT hS' hT'
  exact ⟨_, fun z hz => ⟨hS hz.1, hT hz.2⟩, (hlS.preimage (Scheme.Hom.continuous _)).inter
    (hlT.preimage (Scheme.Hom.continuous _)), hi, h⟩

variable {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient d k))}
  {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}
  {C : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
  (hA : windowModules ρ P c d A) (hSA : IsSimpleDModule A) (hB : windowModules ρ P b c B)
  (hSB : IsSimpleDModule B) (hC : windowModules ρ P a b C) (hSC : IsSimpleDModule C)

include hA hSA hB hSB hC hSC

/-- The product of the lifts of three simple modules is its own dual. -/
theorem nonempty_duality_threefold_iso [∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))] :
    Nonempty ((duality ((graphAmbient ρ c d ⨯ graphAmbient ρ b c) ⨯ graphAmbient ρ a b)).obj
        (op ((singleFunctor _ 0).obj
          (((externalProduct _ _).obj (liftProduct ρ b c d A B)).obj ((graphLift ρ a b).obj C)))) ≅
      (singleFunctor _ 0).obj
        (((externalProduct _ _).obj (liftProduct ρ b c d A B)).obj ((graphLift ρ a b).obj C))) := by
  obtain ⟨S, -, hlS, hiS, hM⟩ :=
    exists_isIntermediateExtension_threefold hG hab hbc hcd hA hSA hB hSB hC hSC
  have := compactSpace_prod (graphAmbient ρ c d) (graphAmbient ρ b c)
  have := compactSpace_prod (graphAmbient ρ c d ⨯ graphAmbient ρ b c) (graphAmbient ρ a b)
  exact nonempty_duality_iso_of_isIntermediateExtension hlS hiS hM

/-- The product of the lifts of three simple modules is holonomic and lives on one part of relative
dimension. -/
theorem IsSelfDual.isZeroOn_threefold (hρ : IsSelfDual ρ) :
    IsHolonomicDModule
      (((externalProduct _ _).obj (liftProduct ρ b c d A B)).obj ((graphLift ρ a b).obj C)) ∧
    ∀ V : ((graphAmbient ρ c d ⨯ graphAmbient ρ b c) ⨯ graphAmbient ρ a b).left.Opens,
      Disjoint V (relativeDimensionPart
        (prod.map (graphComp ρ b c d) (𝟙 (graphAmbient ρ a b)) ≫ graphComp ρ a b d)
        (((c + d) ^ 2 + (b + c) ^ 2 + (a + b) ^ 2 - (a + d) ^ 2) * ∑ j, ρ.size j ^ 2)) →
      IsZeroOn (((externalProduct _ _).obj (liftProduct ρ b c d A B)).obj ((graphLift ρ a b).obj C))
        V := by
  obtain ⟨S, hS, -, -, hM⟩ :=
    exists_isIntermediateExtension_threefold hG hab hbc hcd hA hSA hB hSB hC hSC
  exact ⟨hM.1, fun V hV W hW => hM.2.1 W fun z hz h => hV.le_bot ⟨hW hz,
    hρ.mem_relativeDimensionPart_threefold hab hbc hcd
      (closure_minimal hS (OneLabel.tripleLocus ρ a b c d).isClosed h)⟩⟩

/-- **No low classes** from the product of three lifts of simple modules to an inverse image along
the two compositions. -/
theorem IsSelfDual.eq_zero_of_isSimpleDModule_threefold (hρ : IsSelfDual ρ)
    [∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    {K : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ a d))}
    (hK : IsHolonomicDModule K) {j : ℤ}
    (hj : j < ((c + d) ^ 2 + (b + c) ^ 2 + (a + b) ^ 2 - (a + d) ^ 2) * ∑ j, ρ.size j ^ 2 -
      (jetsDimension k H (2 * c) + jetsDimension k H (2 * b)))
    (g : (singleFunctor _ 0).obj (((externalProduct _ _).obj (liftProduct ρ b c d A B)).obj
        ((graphLift ρ a b).obj C)) ⟶ ((singleFunctor _ 0).obj (transferPullback
      (prod.map (graphComp ρ b c d) (𝟙 (graphAmbient ρ a b)) ≫ graphComp ρ a b d) K))⟦j⟧) :
    g = 0 := by
  have e := nonempty_duality_threefold_iso hG hab hbc hcd hA hSA hB hSB hC hSC
  have h := hρ.isZeroOn_threefold hG hab hbc hcd hA hSA hB hSB hC hSC
  have key := eq_zero_of_dual_threefold hG hab hbc hcd hA hB hC h.1 e.some h.2 hj hK g
  exact key

omit hSA hSB hSC in
/-- **No low classes** from the product of three lifts to an inverse image along the two
compositions. -/
theorem IsSelfDual.eq_zero_of_windowModules_threefold (hρ : IsSelfDual ρ)
    (hdec : ρ.IsSumOfIntersectionCohomologyAtLevels P)
    [∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    {K : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ a d))}
    (hK : IsHolonomicDModule K) {j : ℤ}
    (hj : j < ((c + d) ^ 2 + (b + c) ^ 2 + (a + b) ^ 2 - (a + d) ^ 2) * ∑ j, ρ.size j ^ 2 -
      (jetsDimension k H (2 * c) + jetsDimension k H (2 * b)))
    (g : (singleFunctor _ 0).obj (((externalProduct _ _).obj (liftProduct ρ b c d A B)).obj
        ((graphLift ρ a b).obj C)) ⟶ ((singleFunctor _ 0).obj (transferPullback
      (prod.map (graphComp ρ b c d) (𝟙 (graphAmbient ρ a b)) ≫ graphComp ρ a b d) K))⟦j⟧) :
    g = 0 := by
  have hl {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom]
      (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    ((externalProduct X Y).obj M).Additive := additive_externalProduct_obj M
  have hr {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom]
      (M : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    ((externalProduct X Y).flip.obj M).Additive := additive_externalProduct_flip_obj M
  refine eq_zero_of_forall_isSimpleDModule hG hdec (graphLift ρ c d ⋙
    (externalProduct _ _).flip.obj ((graphLift ρ b c).obj B) ⋙
      (externalProduct _ _).flip.obj ((graphLift ρ a b).obj C) ⋙ singleFunctor _ 0) hcd
        (fun S hS hs => ?_) hA g
  refine eq_zero_of_forall_isSimpleDModule hG hdec (graphLift ρ b c ⋙
    (externalProduct _ _).obj ((graphLift ρ c d).obj S) ⋙
      (externalProduct _ _).flip.obj ((graphLift ρ a b).obj C) ⋙ singleFunctor _ 0) hbc
        (fun S' hS' hs' => ?_) hB
  refine eq_zero_of_forall_isSimpleDModule hG hdec (graphLift ρ a b ⋙
    (externalProduct _ _).obj (liftProduct ρ b c d S S') ⋙ singleFunctor _ 0) hab
        (fun S'' hS'' hs'' => ?_) hC
  exact hρ.eq_zero_of_isSimpleDModule_threefold hG hab hbc hcd hS hs hS' hs' hS'' hs'' hK hj

end Threefold

end SatakeTheory

end
