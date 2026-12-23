import Canon.Lemmas.MainEquivalence.Families.Proofs.HomotopyReadings

/-!
# Comparisons of readings

Objects over tuples may be read at the objects of one category over operations and algebras, with
their images.  Two objects over the same tuple, of the same or of different families, are compared
by maps of their readings at all operations of a class.

## Main definitions and results

* `SatakeTheory.MainEquivalence.ImagedReadings`: readings that commute with maps of operations.
* `SatakeTheory.MainEquivalence.ImagedReadings.ofFamily`: those of a family.
* `SatakeTheory.MainEquivalence.Comparison`: comparisons of two objects.
* `SatakeTheory.MainEquivalence.Comparison.Commutes`: comparisons that commute with two arrows.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory.Sections SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ)
  (hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g)

/-- Tuples of sheaves on the objects over an operation with their images. -/
@[reducible] def ImagedTuples (ρ : Operation π) : SSet.{u + 1} :=
  constantFamily (Prestack.dgPoints.algebra (imagedPrestack q hlift hfac ρ).deRham)
    (moduleFamilyProj k)

/-- The number of sheaves in a tuple. -/
@[reducible] def imagedIndex (ρ : Operation π) :
    ((truncation 2).obj (ImagedTuples hlift hfac ρ)).HomotopyCategory ⥤ FinPtd.{u + 1} :=
  homotopyIndex (constantFamily.proj _ _)

variable {hlift hfac} in
/-- Inverse images of tuples of sheaves along a map of operations. -/
@[reducible] def pullImaged {ρ σ : Operation π} (u : ρ ⟶ σ) :
    ((truncation 2).obj (ImagedTuples hlift hfac σ)).HomotopyCategory ⥤
      ((truncation 2).obj (ImagedTuples hlift hfac ρ)).HomotopyCategory :=
  mapHo (constantFamily.pullback _ _ (Prestack.dgPointsMap
    (ClassicalPrestack.deRhamMap (imagedAlong u))) (Prestack.dgPointsMap_algebra _))

/-- **Readings** of objects over tuples at the objects over operations with their images.  They
commute with maps of operations on the nose. -/
structure ImagedReadings {𝒴 : Type*} [Category* 𝒴] (P : 𝒴 ⥤ O) where
  /-- The readings at one operation. -/
  read (ρ : Operation π) : BaseChange (RootTuple.operator ρ) P ⥤
    ((truncation 2).obj (ImagedTuples hlift hfac ρ)).HomotopyCategory
  read_index (ρ : Operation π) : read ρ ⋙ imagedIndex hlift hfac ρ =
    BaseChange.toBase _ _ ⋙ RootTuple.part ρ
  moveBase_read {ρ σ : Operation π} (u : ρ ⟶ σ) :
    moveBase P (RootTuple.along u) rfl ⋙ read ρ = read σ ⋙ pullImaged u

namespace ImagedReadings

variable {hlift hfac} {C : Type (u + 1)} [Category.{u} C]
  {p : C ⥤ Operation π × CommAlgCat.{u} k}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k} {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  {F : Q ⥤ C} (hF : F ⋙ p = q) {A : SSet.{u + 1}} {α : A ⟶ nerve O} (hα : IsCoCartesianFibration α)
  (m : A ⟶ correspondenceFamily (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd _ _)
    (moduleFamilyProj k)) (hm : m ≫ correspondenceFamily.proj _ _ _ = α)

theorem imagedReading_proj (ρ : Operation π) :
    imagedReading (hlift := hlift) (hfac := hfac) hc hF ρ ≫ constantFamily.proj _ _ =
      pullback.fst _ _ ≫ nerveMap (RootTuple.part ρ) :=
  correspondenceFamily.span_proj _ _ _ _ _

theorem homotopyReading_index (ρ : Operation π) :
    homotopyReading (hlift := hlift) (hfac := hfac) hc hF hα m hm ρ ⋙ imagedIndex hlift hfac ρ =
      BaseChange.toBase _ _ ⋙ RootTuple.part ρ := by
  let r := pullback.lift (pullback.fst (nerveMap (RootTuple.operator ρ)) α) (pullback.snd _ _ ≫ m)
    (familyMap_condition m hm _) ≫ imagedReading (hlift := hlift) (hfac := hfac) hc hF ρ
  let s : ImagedTuples hlift hfac ρ ⟶ nerve FinPtd.{u + 1} := constantFamily.proj _ _
  have h : r ≫ s = pullback.fst _ _ ≫ nerveMap (RootTuple.part ρ) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (imagedReading_proj hc hF ρ)).trans
      (pullback.lift_fst_assoc _ _ _ _))
  have h' : mapHo r ⋙ indexFunctor s = indexFunctor (pullback.fst _ _) ⋙ RootTuple.part ρ :=
    (SegalFibration.mapHo_comp_indexFunctor s r).trans ((congrArg indexFunctor h).trans
      (indexFunctor_comp_nerveMap _ _))
  exact (congrArg (baseChangeHo _ hα ⋙ ·) h').trans
    (congrArg (· ⋙ RootTuple.part ρ) (baseChangeHo_comp_index _ hα))

/-- **The readings of a family** that maps to the sections on correspondences. -/
def ofFamily : ImagedReadings hlift hfac (indexFunctor α) where
  read := homotopyReading hc hF hα m hm
  read_index := homotopyReading_index hc hF hα m hm
  moveBase_read := moveBase_homotopyReading hc hF hα m hm

end ImagedReadings

variable {hlift hfac} {𝒴₁ 𝒴₂ 𝒴₃ : Type*} [Category* 𝒴₁] [Category* 𝒴₂] [Category* 𝒴₃]
  {P₁ : 𝒴₁ ⥤ O} {P₂ : 𝒴₂ ⥤ O} {P₃ : 𝒴₃ ⥤ O} (R₁ : ImagedReadings hlift hfac P₁)
  (R₂ : ImagedReadings hlift hfac P₂) (R₃ : ImagedReadings hlift hfac P₃)
  (Z : ObjectProperty (Operation π))

/-- Identities over the same object lift the same maps. -/
theorem isHomLift_id {A B : O} {g : A ⟶ B} {x₁ : 𝒴₁} {x₂ : 𝒴₂} (h : P₁.IsHomLift g (𝟙 x₁))
    (e : P₁.obj x₁ = P₂.obj x₂) : P₂.IsHomLift g (𝟙 x₂) := by
  have hA := IsHomLift.domain_eq P₁ g (𝟙 x₁)
  have hB := IsHomLift.codomain_eq P₁ g (𝟙 x₁)
  refine IsHomLift.of_fac P₂ g (𝟙 x₂) (e.symm.trans hA) (e.symm.trans hB) ?_
  rw [IsHomLift.fac P₁ g (𝟙 x₁)]
  simp

/-- **Comparisons** of two objects over the same tuple: maps of their readings at the operations of
a class that commute with the choice of positions and with maps of operations. -/
structure Comparison (x₁ : 𝒴₁) (x₂ : 𝒴₂) where
  obj_eq : P₁.obj x₁ = P₂.obj x₂
  /-- The maps of readings. -/
  app {ρ : Operation π} (hρ : Z ρ) (Y : RootTuple ρ)
    (h₁ : P₁.obj x₁ = (RootTuple.operator ρ).obj Y)
    (h₂ : P₂.obj x₂ = (RootTuple.operator ρ).obj Y) :
    (R₁.read ρ).obj ⟨Y, x₁, h₁⟩ ⟶ (R₂.read ρ).obj ⟨Y, x₂, h₂⟩
  isHomLift {ρ : Operation π} (hρ : Z ρ) (Y : RootTuple ρ) (h₁ h₂) :
    (imagedIndex hlift hfac ρ).IsHomLift (𝟙 ((RootTuple.part ρ).obj Y)) (app hρ Y h₁ h₂)
  naturality {ρ : Operation π} (hρ : Z ρ) {Y Y' : RootTuple ρ} (f : Y ⟶ Y') (h₁ h₂ h₁' h₂')
    (e₁ : P₁.IsHomLift ((RootTuple.operator ρ).map f) (𝟙 x₁))
    (e₂ : P₂.IsHomLift ((RootTuple.operator ρ).map f) (𝟙 x₂)) :
    (R₁.read ρ).map (⟨f, 𝟙 x₁, e₁⟩ : (⟨Y, x₁, h₁⟩ : BaseChange _ P₁) ⟶ ⟨Y', x₁, h₁'⟩) ≫
        app hρ Y' h₁' h₂' =
      app hρ Y h₁ h₂ ≫ (R₂.read ρ).map
        (⟨f, 𝟙 x₂, e₂⟩ : (⟨Y, x₂, h₂⟩ : BaseChange _ P₂) ⟶ ⟨Y', x₂, h₂'⟩)
  along {ρ σ : Operation π} (hρ : Z ρ) (hσ : Z σ) (u : ρ ⟶ σ) (Y : RootTuple σ) (h₁ h₂) :
    HEq (app hρ ((RootTuple.along u).obj Y) h₁ h₂) ((pullImaged u).map (app hσ Y h₁ h₂))

namespace Comparison

variable {R₁ R₂ R₃ Z} {x₁ y₁ z₁ : 𝒴₁} {x₂ y₂ z₂ : 𝒴₂} {x₃ : 𝒴₃}

/-- Comparisons commute with two arrows over the same map of tuples if the readings of these do,
wherever they are read. -/
structure Commutes (c : Comparison R₁ R₂ Z x₁ x₂) (d : Comparison R₁ R₂ Z y₁ y₂) (a₁ : x₁ ⟶ y₁)
    (a₂ : x₂ ⟶ y₂) : Prop where
  map_eq : P₁.map a₁ = eqToHom c.obj_eq ≫ P₂.map a₂ ≫ eqToHom d.obj_eq.symm
  map_comp_app {ρ : Operation π} (hρ : Z ρ) {Y Y' : RootTuple ρ} (f : Y ⟶ Y') (h₁ h₂ h₁' h₂')
    (e₁ : P₁.IsHomLift ((RootTuple.operator ρ).map f) a₁)
    (e₂ : P₂.IsHomLift ((RootTuple.operator ρ).map f) a₂) :
    (R₁.read ρ).map (⟨f, a₁, e₁⟩ : (⟨Y, x₁, h₁⟩ : BaseChange _ P₁) ⟶ ⟨Y', y₁, h₁'⟩) ≫
        d.app hρ Y' h₁' h₂' =
      c.app hρ Y h₁ h₂ ≫ (R₂.read ρ).map
        (⟨f, a₂, e₂⟩ : (⟨Y, x₂, h₂⟩ : BaseChange _ P₂) ⟶ ⟨Y', y₂, h₂'⟩)

/-- Comparisons commute with identities. -/
theorem commutes_id (c : Comparison R₁ R₂ Z x₁ x₂) : c.Commutes c (𝟙 x₁) (𝟙 x₂) where
  map_eq := by simp
  map_comp_app hρ _ _ f h₁ h₂ h₁' h₂' e₁ e₂ := c.naturality hρ f h₁ h₂ h₁' h₂' e₁ e₂

/-- Comparisons in turn. -/
def trans (c : Comparison R₁ R₂ Z x₁ x₂) (d : Comparison R₂ R₃ Z x₂ x₃) :
    Comparison R₁ R₃ Z x₁ x₃ where
  obj_eq := c.obj_eq.trans d.obj_eq
  app hρ Y h₁ h₃ := c.app hρ Y h₁ (c.obj_eq.symm.trans h₁) ≫ d.app hρ Y _ h₃
  isHomLift {ρ} hρ Y h₁ h₃ := by
    have := c.isHomLift hρ Y h₁ (c.obj_eq.symm.trans h₁)
    have := d.isHomLift hρ Y (c.obj_eq.symm.trans h₁) h₃
    rw [← Category.comp_id (𝟙 ((RootTuple.part ρ).obj Y))]
    infer_instance
  naturality {ρ} hρ Y Y' f h₁ h₃ h₁' h₃' e₁ e₃ := by
    have e₂ : P₂.IsHomLift ((RootTuple.operator ρ).map f) (𝟙 x₂) :=
      isHomLift_id e₁ c.obj_eq
    rw [← Category.assoc, c.naturality hρ f h₁ (c.obj_eq.symm.trans h₁) h₁' _ e₁ e₂,
      Category.assoc, d.naturality hρ f _ h₃ _ h₃' e₂ e₃, Category.assoc]
  along hρ hσ u Y h₁ h₃ := by
    rw [Functor.map_comp]
    exact heq_comp (Functor.congr_obj (R₁.moveBase_read u) ⟨Y, x₁, h₁⟩)
      (Functor.congr_obj (R₂.moveBase_read u) ⟨Y, x₂, c.obj_eq.symm.trans h₁⟩)
      (Functor.congr_obj (R₃.moveBase_read u) ⟨Y, x₃, h₃⟩) (c.along hρ hσ u Y _ _)
      (d.along hρ hσ u Y _ _)

/-- An arrow over an identity compares the readings of its objects. -/
def ofHom {w₁ : 𝒴₁} (a : x₁ ⟶ w₁) (h : P₁.obj x₁ = P₁.obj w₁) (ha : P₁.map a = eqToHom h) :
    Comparison R₁ R₁ Z x₁ w₁ where
  obj_eq := h
  app {ρ} _ Y h₁ h₂ := (R₁.read ρ).map ⟨𝟙 Y, a, IsHomLift.of_fac' P₁ _ a h₁ h₂ (by
    rw [ha, CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans])⟩
  isHomLift {ρ} _ Y h₁ h₂ := by
    rw [← (RootTuple.part ρ).map_id]
    exact isHomLift_of_comp_eq (R₁.read_index ρ)
      (⟨𝟙 Y, a, _⟩ : (⟨Y, x₁, h₁⟩ : BaseChange _ P₁) ⟶ ⟨Y, w₁, h₂⟩)
  naturality {ρ} _ Y Y' f h₁ h₂ h₁' h₂' e₁ e₂ := by
    rw [← (R₁.read ρ).map_comp, ← (R₁.read ρ).map_comp]
    refine congrArg (R₁.read ρ).map (BaseChange.Hom.ext ?_ ?_)
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
  along {ρ σ} _ _ u Y h₁ h₂ := Functor.hcongr_hom (R₁.moveBase_read u)
    (⟨𝟙 Y, a, _⟩ : (⟨Y, x₁, h₁⟩ : BaseChange _ P₁) ⟶ ⟨Y, w₁, h₂⟩)

end Comparison

end SatakeTheory.MainEquivalence

end
