import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.AlgebraBaseChange
import Canon.Lemmas.MainEquivalence.HorizontalSections.SquareEdges

/-!
# The sheaves of families of algebras

A family of algebras over the dg points of a prestack has an underlying sheaf.  A map from the
restriction of a family of algebras, or to it, is one from the pullback of the sheaf, or to it.  The
structure map of an affine prestack presents the functions as the direct image of the structure
sheaf, and the homology of algebras over the Ran space is that of their sheaves.

## Main definitions and results

* `MainEquivalence.familySheaf`: the underlying sheaf.
* `MainEquivalence.bijective_map_comp_sheafFrom`: functions are a direct image.
* `MainEquivalence.isUniversalArrowTo_sheafTo`: homology.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory Simplicial
open SSet Opposite DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral
open InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open InfinityCat.sectionsAt
open LanglandsSpectral.StructureArrows (HasCartesianComposites structureUnder)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k} {φ : Y ⟶ Z}

/-- The homotopy category of sheaves. -/
abbrev sheafCat (Y : Prestack k) : Type (u + 1) :=
  ((truncation 2).obj (underlying (sheafTensor Y).proj : SSet.{u + 1})).HomotopyCategory

/-- Pullback on homotopy categories of sheaves. -/
abbrev sheafFunctor (φ : Y ⟶ Z) : sheafCat Z ⥤ sheafCat Y :=
  mapHomotopyCategory ((truncation 2).map (sheafMap φ))

/-- The class of a sheaf. -/
abbrev sheafObject (M : (underlying (sheafTensor Y).proj : SSet.{u + 1}) _⦋0⦌) : sheafCat Y :=
  HomotopyCategory.mk M

/-- The class of a map of sheaves. -/
abbrev sheafHom {M N : (underlying (sheafTensor Y).proj : SSet.{u + 1}) _⦋0⦌} (e : Edge M N) :
    sheafObject M ⟶ sheafObject N :=
  HomotopyCategory.homMk e.toTruncated

/-- **The sheaf of a family of algebras.** -/
def familySheaf (Y : Prestack k) :
    algebraSections Y ⟶ (underlying (sheafTensor Y).proj : SSet.{u + 1}) :=
  (algebrasInSectionsIso (dgPoints.algebra Y)).inv ≫ commutativeAlgebraForget (sheafTensor Y).proj

/-- The sheaf of a restriction is the pullback of the sheaf. -/
theorem restrictAlgebras_familySheaf (φ : Y ⟶ Z) :
    restrictAlgebras φ ≫ familySheaf Y = familySheaf Z ≫ sheafMap φ := by
  have key : ∀ {A B A' B' C D : SSet.{u + 1}} {r : A ⟶ B} {i : B ⟶ B'} {j : A ⟶ A'} {α : A' ⟶ B'}
      {f : B' ⟶ C} {g : A' ⟶ D} {ψ : D ⟶ C}, r ≫ i = j ≫ α → α ≫ f = g ≫ ψ →
        r ≫ i ≫ f = (j ≫ g) ≫ ψ := fun h h' => by
    rw [reassoc_of% h, h', Category.assoc]
  exact key (restrictAlgebras_comp_inv φ)
    (algebrasMap_comp_forget (isSymmetricMonoidalFunctor_pullback φ))

/-- The values of the sheaf are the underlying modules. -/
theorem whiskerLeft_familySheaf (Y : Prestack k) :
    (dgPoints Y : SSet.{u + 1}) ◁ familySheaf Y ≫
        family (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt 1) =
      family (algebraFamilyProj k) (fst _ (Δ[0] : SSet.{u + 1}) ≫ dgPoints.algebra Y)
        trivialParameter ≫ algebraFamilyForget k := by
  let I := algebrasInSectionsIso (dgPoints.algebra Y)
  have key : ∀ {K A B C U M : SSet.{u + 1}} {i : A ⟶ B} {f : B ⟶ C} {j : C ⟶ U} {F : K ⊗ U ⟶ M}
      {G : K ⊗ B ⟶ M}, K ◁ (f ≫ j) ≫ F = G → K ◁ (i ≫ f) ≫ K ◁ j ≫ F = K ◁ i ≫ G := fun h => by
    rw [← h]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  refine (key (algebrasInSectionsIso_forget (dgPoints.algebra Y))).trans ?_
  have h : sectionsAlgebras (dgPoints.algebra Y) = family (algebraFamilyProj k)
      (fst _ (Δ[0] : SSet.{u + 1}) ≫ dgPoints.algebra Y) trivialParameter := by
    rw [sectionsAlgebras, MarkedPair.sectionFamily, family, InfinityCat.sectionFamily,
      ← MonoidalClosed.uncurry_natural_left]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, I.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, h]

/-- The transformation of an edge of sheaves is that of the underlying modules. -/
theorem cylinder_familySheaf {a b : (algebraSections Y) _⦋0⦌} (e : Edge a b)
    {M N : (underlying (sheafTensor Y).proj : SSet.{u + 1}) _⦋0⦌} (e' : Edge M N)
    (h : e'.edge = (familySheaf Y).app _ e.edge) :
    cylinder (q := moduleFamilyProj k) (G := dgPoints.algebra Y ▷ NFin.{u + 1}) (t := NFin.pt 1)
      e' = cylinder e ≫ algebraFamilyForget k := by
  have hs : (SSet.yonedaEquiv.symm e'.edge : Δ[1] ⟶ _) =
      SSet.yonedaEquiv.symm e.edge ≫ familySheaf Y :=
    SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans (h.trans
      ((SSet.yonedaEquiv_comp _ _).trans
        (congrArg ((familySheaf Y).app _) (Equiv.apply_symm_apply _ _))).symm))
  have key : ∀ {K L A B M M' : SSet.{u + 1}} {f : L ⟶ A} {g : A ⟶ B} {l : L ⟶ B} {F : K ⊗ B ⟶ M'}
      {G : K ⊗ A ⟶ M} {o : M ⟶ M'}, l = f ≫ g → K ◁ g ≫ F = G ≫ o →
        K ◁ l ≫ F = (K ◁ f ≫ G) ≫ o := by
    rintro K L A B M M' f g l F G o rfl h
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, h, Category.assoc]
  exact key hs (whiskerLeft_familySheaf Y)

/-- The map of sheaves of a map from the restriction of an algebra. -/
abbrev sheafFrom {a : (algebraSections Z) _⦋0⦌} {N : (algebraSections Y) _⦋0⦌}
    (e : Edge ((restrictAlgebras φ).app _ a) N) :
    Edge ((sheafMap φ).app _ ((familySheaf Z).app _ a)) ((familySheaf Y).app _ N) :=
  e.squareFrom (restrictAlgebras_familySheaf φ)

/-- The map of sheaves of a map to the restriction of an algebra. -/
abbrev sheafTo {b : (algebraSections Y) _⦋0⦌} {C : (algebraSections Z) _⦋0⦌}
    (e : Edge b ((restrictAlgebras φ).app _ C)) :
    Edge ((familySheaf Y).app _ b) ((sheafMap φ).app _ ((familySheaf Z).app _ C)) :=
  e.squareTo (restrictAlgebras_familySheaf φ)

/-- **The sheaf of functions is the direct image of the structure sheaf**: the map under the
structure map of the algebra is couniversal. -/
theorem bijective_map_comp_sheafFrom {a : (algebraSections Z) _⦋0⦌}
    (m : (dgPoints Y : SSet.{u + 1}) ⟶ sectionArrows (algebraFamilyProj k) (universalSectionValue a)
      (dgPoints.algebra Z ≫ unitAlgebras k))
    (hm : m ≫ sectionArrows.proj (algebraFamilyProj k) (universalSectionValue a)
      (dgPoints.algebra Z ≫ unitAlgebras k) = dgPointsMap φ)
    (hy : ∀ y, ∃ x : (Δ[0] : SSet.{u + 1}) ⟶ underObjects (dgPointsMap φ) y,
      IsStronglyInitial (SSet.yonedaEquiv x) ∧
        HasCartesianComposites (x ≫ structureUnder m hm y))
    {N : (algebraSections Y) _⦋0⦌}
    (hN : universalSectionValue N = dgPoints.algebra Y ≫ unitAlgebras k)
    (e : Edge ((restrictAlgebras φ).app _ a) N)
    (he : cylinder e = (β_ _ Δ[1]).hom ≫ sectionArrows.arrow m) (M : sheafCat Z) :
    Function.Bijective fun f : M ⟶ sheafObject ((familySheaf Z).app _ a) =>
      (sheafFunctor φ).map f ≫ sheafHom (sheafFrom e) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have := hq.1
  have := innerFibration_algebraFamilyProj k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensorObj _ _
  have := quasicategory_dgPoints Z
  have : Quasicategory (sectionsAt (moduleFamilyProj k) (dgPoints.algebra Z ▷ NFin.{u + 1})
      (NFin.pt 1) : SSet.{u + 1}) := (underlyingQCat (sheafTensor Z)).property
  have : Quasicategory (sectionsAt (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1})
      (NFin.pt 1) : SSet.{u + 1}) := (underlyingQCat (sheafTensor Y)).property
  obtain ⟨mC, hmC, harr, hu⟩ := StructureArrows.exists_change (p' := moduleFamilyProj k)
    (s' := UnitPower.section_ k) (φ := algebraFamilyForget k)
    (ψ := lift (𝟙 (DGAlgebra k)) (SSet.const (NFin.pt.{u + 1} 1)))
    (algebraFamilyForget_comp k) (unitAlgebras_comp_forget k) (universalSectionValue_comp a)
    (value_forget_inv Z a).symm
    (sectionsAtBase_eq Z).symm (fun _ h => isCartesianEdge_algebraFamilyForget k h) m hm
  obtain ⟨M, rfl⟩ := HomotopyCategory.mk_surjective M
  refine StructureArrows.bijective_map_comp hq (UnitPower.section_comp_proj k)
    (RanContractible.whiskerLeft_underlyingPullback_family φ) M ((familySheaf Z).app _ a)
    (sheafFrom e) ?_ mC hmC ?_ fun y => ?_
  · refine Eq.trans ?_ (value_forget_inv Y N).symm
    rw [hN, sectionsAtBase_eq, Category.assoc (dgPoints.algebra Y), unitAlgebras_comp_forget,
      ← Category.assoc, ← Category.assoc, dgPointsMap_algebra, Category.assoc]
  · exact (cylinder_familySheaf e (sheafFrom e) rfl).trans ((congrArg (· ≫ _) he).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) harr.symm)))
  · obtain ⟨u, hu₁, hu₂⟩ := hy y
    exact ⟨u, hu₁, hu y u hu₂⟩

/-- Isomorphic algebras have couniversal maps of sheaves together. -/
theorem bijective_map_comp_sheafFrom_of_isIso {a C : (algebraSections Z) _⦋0⦌}
    {N : (algebraSections Y) _⦋0⦌} {εA : Edge ((restrictAlgebras φ).app _ a) N}
    {εC : Edge ((restrictAlgebras φ).app _ C) N}
    (hA : ∀ M, Function.Bijective fun f : M ⟶ sheafObject ((familySheaf Z).app _ a) =>
      (sheafFunctor φ).map f ≫ sheafHom (sheafFrom εA))
    {f : HomotopyCategory.mk (V := (truncation 2).obj (algebraSections Z)) C ⟶
      HomotopyCategory.mk a} (hf : IsIso f)
    (h : (mapHomotopyCategory ((truncation 2).map (restrictAlgebras φ))).map f ≫
      HomotopyCategory.homMk εA.toTruncated = HomotopyCategory.homMk εC.toTruncated)
    (M : sheafCat Z) :
    Function.Bijective fun f : M ⟶ sheafObject ((familySheaf Z).app _ C) =>
      (sheafFunctor φ).map f ≫ sheafHom (sheafFrom εC) := by
  have := quasicategory_dgAlgebra k
  have hp := isCoCartesianFibration_algebraFamilyProj k
  have := MarkedPair.quasicategory_sectionsOver hp.1 (dgPoints.algebra Y)
  have := MarkedPair.quasicategory_sectionsOver hp.1 (dgPoints.algebra Z)
  have hs (Y : Prestack k) : Quasicategory (underlying (sheafTensor Y).proj : SSet.{u + 1}) :=
    (underlyingQCat (sheafTensor Y)).property
  have := hs Y
  have := hs Z
  obtain ⟨x, rfl⟩ := TwoCells.exists_homMk_eq f
  let i : sheafObject ((familySheaf Z).app _ C) ⟶ sheafObject ((familySheaf Z).app _ a) :=
    sheafHom (x.map (familySheaf Z))
  have : IsIso i := isIso_homMk_map (familySheaf Z) x
  have hi : (sheafFunctor φ).map i ≫ sheafHom (sheafFrom εA) = sheafHom (sheafFrom εC) :=
    (congrArg (· ≫ _) (SSet.Truncated.mapHomotopyCategory_homMk _ _)).trans
      (homMk_squareFrom (restrictAlgebras_familySheaf φ) x εA εC
        ((congrArg (· ≫ _) (SSet.Truncated.mapHomotopyCategory_homMk _ _).symm).trans h))
  refine (congrArg Function.Bijective (funext fun f => ?_)).mp
    ((hA M).comp (asIso i).homToEquiv.bijective)
  exact (congrArg (· ≫ _) ((sheafFunctor φ).map_comp f i)).trans ((Category.assoc _ _ _).trans
    (congrArg ((sheafFunctor φ).map f ≫ ·) hi))

variable (X : Over (Spec (CommRingCat.of k))) [GeometricallyConnected X.hom] [IsProper X.hom]
  {S : Prestack k}

/-- **The homology of algebras over the Ran space is that of their sheaves.** -/
theorem isUniversalArrowTo_sheafTo {b : (algebraSections (Prestack.prod S (ranSpace X))) _⦋0⦌}
    (hb : IsExtendableSheaf (ranEnlargements S X) (sectionColour b))
    {C : (algebraSections S) _⦋0⦌} {e : Edge b ((restrictAlgebras (ranBase X S)).app _ C)}
    (he : InfinityCat.IsUniversalArrow (restrictAlgebras (ranBase X S)) e) :
    (sheafFunctor (ranBase X S)).IsUniversalArrowTo (N := sheafObject ((familySheaf S).app _ C))
      (sheafHom (sheafTo e)) := by
  have := quasicategory_sheafAlgebras S
  have := quasicategory_sheafAlgebras (Prestack.prod S (ranSpace X))
  let e₀ := e.squareTo (restrictAlgebras_comp_inv (ranBase X S))
  obtain ⟨B, e₁, he₁, ha₁⟩ := exists_homology_extendable X hb
  refine isUniversalArrowTo_of_edge_eq ?_ ?_ ?_ (isUniversalArrowTo_forgetEdge _ he₁
    ((isUniversalArrow_restrictAlgebras_iff e₀ rfl).2 he) ha₁) <;> rfl

variable (k) in
/-- The algebra of scalars. -/
theorem exists_scalars (Y : Prestack k) : ∃ N : (algebraSections Y) _⦋0⦌,
    universalSectionValue N = dgPoints.algebra Y ≫ unitAlgebras k ∧
      Nonempty (colourAt (sheafTensor Y) ((familySheaf Y).app _ N) ≅ 𝟙_ (sheafColours Y)) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨N, hN⟩ := exists_universalSectionValue_eq (p := algebraFamilyProj k)
    (dgPoints.algebra Y ≫ unitAlgebras k)
    (by rw [Category.assoc, unitAlgebras_comp_proj, Category.comp_id]) fun e => by
      rw [NatTrans.comp_app_apply]
      exact isCoCartesianEdge_unitAlgebras _
  obtain ⟨N₀, hN₀, i⟩ := exists_unitSheaf Y
  obtain rfl : (familySheaf Y).app _ N = N₀ := vertex_eq_of_value_eq ((value_forget_inv Y N).trans
    ((congrArg (· ≫ _) hN).trans ((Category.assoc _ _ _).trans ((congrArg (dgPoints.algebra Y ≫ ·)
      (unitAlgebras_comp_forget k)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (sectionsAtBase_eq Y).symm).trans hN₀.symm))))))
  exact ⟨N, hN, i⟩

/-- Scalars restrict to scalars. -/
theorem universalSectionValue_restrictAlgebras (φ : Y ⟶ Z) {N : (algebraSections Z) _⦋0⦌}
    (h : universalSectionValue N = dgPoints.algebra Z ≫ unitAlgebras k) :
    universalSectionValue ((restrictAlgebras φ).app _ N) = dgPoints.algebra Y ≫ unitAlgebras k :=
  (value_app (whiskerLeft_restriction_family (dgPointsMap φ) (dgPointsMap_algebra φ)) N).trans
    ((congrArg (dgPointsMap φ ≫ ·) h).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ unitAlgebras k) (dgPointsMap_algebra φ))))

end MainEquivalence

end
