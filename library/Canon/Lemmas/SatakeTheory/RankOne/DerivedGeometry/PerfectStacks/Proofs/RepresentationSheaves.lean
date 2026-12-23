import Canon.Lemmas.InfinityCat.Operators.TensorExact
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingStack.Sections.Proofs.DerivedColimits
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingStack.Sections.Proofs.SymmetricMonoidal
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.RepresentationOperators
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# Representations as sheaves

Let the sections over the trivial torsors be equivalent, as a symmetric monoidal
infinity-category, to a stable one, such as the quasi-coherent sheaves on a classifying stack, and
let the complexes of representations give an equivalence of the derived category with the homotopy
category of the sections.  Then representations go to the monoidal homotopy category by a functor
that turns short exact sequences into triangles and keeps coproducts, reaches the unit, sends
finite-dimensional representations to objects with duals and cofree ones to multiples of the
regular one.

See more: BFN, proof of Proposition 3.21.

## Main results

* `DerivedGeometry.PerfectStacks.exists_representationFunctor`: the functor.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe w u

open CategoryTheory Limits Pretriangulated Simplicial Opposite SSet InfinityCat
  InfinityCat.Operators InfinityFoundations MonoidalCategory DerivedGeometry.ComoduleTuple
  SatakeTheory.RankOne.DerivedGeometry.ComoduleTuple DerivedGeometry.TrivialTorsors

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

open _root_.DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {D : SymmetricMonoidalInfinityCategory.{u + 1}}
  {G : (TrivialTorsors.sections k H : SSet.{u + 1}) ⟶ D.total}
  (hG : IsSymMonFunctor (sectionsProj k H) D.proj G)

include hG in
/-- Sections of complexes followed by a symmetric monoidal functor are one. -/
theorem isSymMonFunctor_toSections_comp :
    IsSymMonFunctor (ComoduleTuple.proj k H) D.proj (toSections k H ≫ G) := by
  have h := isSymMonFunctor_toSections k H
  exact ⟨(Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hG.1).trans h.1),
    fun e he => hG.2 _ (h.2 e he)⟩

/-- Objects of the sections, followed by a symmetric monoidal functor, in its target. -/
theorem toSectionsUnderlying_comp_ι :
    toSectionsUnderlying k H ≫ InfinityCat.underlyingMap G hG.1 ≫ (underlying D.proj).ι =
      nerveMap (Functor.Fiber.fiberInclusion : Point k H ⥤ ComoduleTuple k H) ≫
        toSections k H ≫ G := by
  rw [InfinityCat.underlyingMap_ι, toSectionsUnderlying, InfinityCat.fibreMap, Category.assoc,
    Subcomplex.lift_ι_assoc, Category.assoc, ← Category.assoc (underlyingIso k H).hom,
    underlyingIso_hom_ι]

/-- A representation in the monoidal homotopy category is the class of its sections. -/
def representationColoursIso :
    representationClass k H (InfinityCat.underlyingMap G hG.1) ⋙ underlyingToColours D ≅
      representationColours (isSymMonFunctor_toSections_comp hG) :=
  NatIso.ofComponents (fun _ => eqToIso (Subtype.ext rfl)) fun {_ _} f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine Subtype.ext (congrArg SSet.Truncated.HomotopyCategory.homMk
      (SSet.Truncated.Edge.ext ?_))
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (toSectionsUnderlying_comp_ι hG)
      (op ⦋1⦌)) (nerve.edgeMk ((representationPoint k H).map f)).edge).trans ?_
    exact congrArg ((toSections k H ≫ G).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

omit [CharZero k] in
/-- A cofree representation is a sum of copies of the regular one. -/
theorem exists_tensor_iso_cofree {C : Type*} [Category C] [MonoidalCategory C]
    [HasCoproducts.{u} C] (F : Comod.{u, u, u} k H ⥤ C)
    [∀ J : Type u, Limits.PreservesColimitsOfShape (Discrete J) F] {A₀ : C}
    [∀ J : Type u, Limits.PreservesColimitsOfShape (Discrete J) (MonoidalCategory.tensorRight A₀)]
    (e : F.obj ((Comod.cofree k H).obj (ModuleCat.of k k)) ≅ A₀) (W : ModuleCat.{u} k) :
    ∃ X, Nonempty (F.obj ((Comod.cofree k H).obj W) ≅ X ⊗ A₀) := by
  let ι := Module.Free.ChooseBasisIndex k W
  classical
  let i : W ≅ ∐ fun _ : ι => ModuleCat.of k k :=
    ((Module.Free.chooseBasis k W).repr ≪≫ₗ finsuppLequivDFinsupp k).toModuleIso ≪≫
      (ModuleCat.coprodIsoDirectSum fun _ : ι => ModuleCat.of k k).symm
  exact ⟨∐ fun _ : ι => 𝟙_ C, ⟨(Comod.cofree k H ⋙ F).mapIso i ≪≫
    PreservesCoproduct.iso (Comod.cofree k H ⋙ F) _ ≪≫
      Sigma.mapIso (fun _ => e ≪≫ (λ_ A₀).symm) ≪≫
        (PreservesCoproduct.iso (MonoidalCategory.tensorRight A₀) _).symm⟩⟩

variable [HasDerivedCategory.{w} (Comod.{u, u, u} k H)]
  {Φ : DerivedCategory (Comod.{u, u, u} k H) ⥤
    hoFunctor.obj (underlying (sectionsProj k H) : SSet.{u + 1})} [Φ.IsEquivalence]
  (i : toCochainFunctor k H ⋙ DerivedCategory.Q ⋙ Φ ≅ toSectionsHo k H)
  {C : SSet.{u + 1}} {g : (underlying (sectionsProj k H) : SSet.{u + 1}) ⟶ C}

include i in
/-- The class of a representation along an equivalence keeps coproducts. -/
theorem preservesColimitsOfShape_representationClass (hg : InfinityCat.IsEquivalence g)
    (J : Type u) : Limits.PreservesColimitsOfShape (Discrete J) (representationClass k H g) := by
  have := isEquivalence_hoFunctor_map hg
  let K := HomologicalComplex.single (Comod.{u, u, u} k H) (ComplexShape.up ℤ) 0
  have : Limits.PreservesColimitsOfShape (Discrete J)
    (DerivedCategory.Q (C := Comod.{u, u, u} k H)) :=
    inferInstance
  have : Limits.PreservesColimitsOfShape (Discrete J)
      (K ⋙ DerivedCategory.Q ⋙ Φ ⋙ (hoFunctor.map g).toFunctor) :=
    inferInstance
  refine preservesColimitsOfShape_of_natIso (F := K ⋙ DerivedCategory.Q ⋙ Φ ⋙
    (hoFunctor.map g).toFunctor) ?_
  exact Functor.isoWhiskerLeft K ((Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (toCochainFunctor k H).asEquivalence.counitIso.symm _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
        (show toCochainFunctor k H ⋙ DerivedCategory.Q ⋙ Φ ⋙ (hoFunctor.map g).toFunctor ≅
            toSectionsHo k H ⋙ (hoFunctor.map g).toFunctor from
          Functor.isoWhiskerRight i (hoFunctor.map g).toFunctor)) ≪≫
    (Functor.associator K (toCochainFunctor k H).asEquivalence.inverse _).symm

variable (hpres : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
    ∃ h : Quasicategory (moduleCategory R), @InfinityCat.IsPresentable.{u} (moduleCategory R) h)
  [HasShift (hoFunctor.obj (underlyingSSet D)) ℤ] [HasZeroObject (hoFunctor.obj (underlyingSSet D))]
  [Preadditive (hoFunctor.obj (underlyingSSet D))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (underlyingSSet D)) n).Additive]
  [Pretriangulated (hoFunctor.obj (underlyingSSet D))]
  [Preadditive (Colours (isOperatorCategory_homotopyIndex D))]
  [HasShift (Colours (isOperatorCategory_homotopyIndex D)) ℤ]
  [HasZeroObject (Colours (isOperatorCategory_homotopyIndex D))]
  [∀ n : ℤ, (shiftFunctor (Colours (isOperatorCategory_homotopyIndex D)) n).Additive]
  [Pretriangulated (Colours (isOperatorCategory_homotopyIndex D))]
  [HasCoproducts.{u} (Colours (isOperatorCategory_homotopyIndex D))]
  [∀ (X : Colours (isOperatorCategory_homotopyIndex D)) (J : Type u),
    Limits.PreservesColimitsOfShape (Discrete J) (MonoidalCategory.tensorRight X)]
  (L : hoFunctor.obj (underlyingSSet D) ⥤ Colours (isOperatorCategory_homotopyIndex D))
  [L.CommShift ℤ] [L.IsTriangulated]

include hpres i in
/-- **Representations as sheaves.**  There is a functor from representations to the monoidal
homotopy category of `D` that turns short exact sequences into triangles, keeps coproducts, reaches
the unit, sends finite-dimensional representations to objects with duals and cofree ones to
multiples of the regular object; it is the class of the sections of a representation in degree
zero. -/
theorem exists_representationFunctor (hGe : InfinityCat.IsEquivalence G)
    (hD : IsStableCategory (underlyingSSet D))
    (φ : SuspensionIso (underlyingSSet D)
      (shiftFunctor (hoFunctor.obj (underlyingSSet D)) (1 : ℤ)))
    (hd : ∀ T : Triangle (hoFunctor.obj (underlyingSSet D)),
      T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
    (hL : L = underlyingToColours D) :
    ∃ Ψ₀ : Comod.{u, u, u} k H ⥤ Colours (isOperatorCategory_homotopyIndex D),
      Ψ₀ = representationClass k H (InfinityCat.underlyingMap G hG.1) ⋙ L ∧
      (∀ S : ShortComplex (Comod.{u, u, u} k H), S.ShortExact →
        ∃ δ : Ψ₀.obj S.X₃ ⟶ (Ψ₀.obj S.X₁)⟦(1 : ℤ)⟧,
          Triangle.mk (Ψ₀.map S.f) (Ψ₀.map S.g) δ ∈ distTriang _) ∧
      (∀ J : Type u, Limits.PreservesColimitsOfShape (Discrete J) Ψ₀) ∧
      (∀ W : Comod.{u, u, u} k H, Module.Finite k W.carrier →
        ∃ W', Nonempty (ExactPairing (Ψ₀.obj W) W')) ∧
      (∃ V₁, Nonempty (Ψ₀.obj V₁ ≅ 𝟙_ (Colours (isOperatorCategory_homotopyIndex D)))) ∧
      ∃ A₀, Nonempty (Ψ₀.obj ((Comod.cofree k H).obj (ModuleCat.of k k)) ≅ A₀) ∧
        ∀ W, ∃ X, Nonempty (Ψ₀.obj ((Comod.cofree k H).obj W) ≅ X ⊗ A₀) := by
  let E : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨(TrivialTorsors.sections k H : SSet.{u + 1}), sectionsProj k H,
      isSymmetricMonoidal_sectionsProj k H⟩
  have hE := E.isSymmetricMonoidal.isCoCartesianFibration
  have hDc := D.isSymmetricMonoidal.isCoCartesianFibration
  have := hE.1
  have := hDc.1
  have hg : InfinityCat.IsEquivalence (InfinityCat.underlyingMap G hG.1) :=
    (hGe.isEquivalenceOver hE hDc hG.1).isEquivalence_underlyingMap
  let Ψ₀ := representationClass k H (InfinityCat.underlyingMap G hG.1) ⋙ L
  let θ : Ψ₀ ≅ representationColours (isSymMonFunctor_toSections_comp hG) :=
    Functor.isoWhiskerLeft _ (eqToIso hL) ≪≫ representationColoursIso hG
  have : L.IsEquivalence := hL ▸ isEquivalence_underlyingToColours D
  have hsum : ∀ J : Type u, Limits.PreservesColimitsOfShape (Discrete J) Ψ₀ := fun J =>
    have := preservesColimitsOfShape_representationClass i hg J
    inferInstance
  refine ⟨Ψ₀, rfl, fun S hS => ?_, hsum, fun W hW => ?_, ?_, _, ⟨Iso.refl _⟩,
    exists_tensor_iso_cofree Ψ₀ (Iso.refl _)⟩
  · obtain ⟨δ, hδ⟩ := exists_distinguished_representationClass hpres φ hd hD hg hS
    exact ⟨L.map δ ≫ (L.commShiftIso (1 : ℤ)).hom.app _, L.map_distinguished _ hδ⟩
  · obtain ⟨W', ⟨_⟩⟩ := exists_exactPairing_representationColours
      (isSymMonFunctor_toSections_comp hG) W
    exact ⟨W', ⟨exactPairingCongrLeft (θ.app W)⟩⟩
  · obtain ⟨V₁, -, ⟨e⟩⟩ :=
      exists_iso_unit_representationColours (isSymMonFunctor_toSections_comp hG)
    exact ⟨V₁, ⟨θ.app V₁ ≪≫ e⟩⟩

end SatakeTheory.RankOne.DerivedGeometry.PerfectStacks
