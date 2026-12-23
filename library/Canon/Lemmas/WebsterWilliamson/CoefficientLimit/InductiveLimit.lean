import Canon.Lemmas.WebsterWilliamson.CoefficientLimit.FieldComplexes
import Canon.Lemmas.WebsterWilliamson.CoefficientLimit.ScalarSystem

/-!
# The equivariant derived category as an inductive limit

The bounded equivariant derived category with coefficients in the algebraic closure of the `ℓ`-adic
numbers is the inductive limit of the categories with coefficients in the finite extensions of the
`ℓ`-adic numbers. The category with coefficients in a finite extension `E` has the same objects as
the one with coefficients in the ring of integers, and its maps are extended to `E`.

## Main result

* `WebsterWilliamson.Adic.exists_isBicolimit`: the inductive limit.
-/

open CategoryTheory Bicategory Idempotents Published2 FurtherNotions.WebsterWilliamson
open ComplementaryLemmas.DirectedPseudoColimit
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace WebsterWilliamson.Adic

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The finite extensions of the `ℓ`-adic numbers in their algebraic closure. -/
abbrev FiniteExtension : Type 1 :=
  ULift.{1} {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]) // FiniteDimensional ℚ_[ℓ] E}

variable {ℓ}

instance (i : FiniteExtension ℓ) : FiniteDimensional ℚ_[ℓ] i.down.1 := i.down.2

instance : IsDirected (FiniteExtension ℓ) (· ≤ ·) where
  directed i j := ⟨⟨⟨i.down.1 ⊔ j.down.1, IntermediateField.finiteDimensional_sup _ _⟩⟩,
    (le_sup_left : i.down.1 ≤ i.down.1 ⊔ j.down.1),
    (le_sup_right : j.down.1 ≤ i.down.1 ⊔ j.down.1)⟩

instance : Nonempty (FiniteExtension ℓ) := ⟨⟨⟨⊥, inferInstance⟩⟩⟩

instance (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) : Fact (⊥ ≤ E) := ⟨bot_le⟩

instance {i j : FiniteExtension ℓ} [h : Fact (i ≤ j)] : Fact (i.down.1 ≤ j.down.1) := h

variable (ℓ) in
/-- The integers of the smallest extension. -/
abbrev SmallestRing : Type := IntegerRing (⊥ : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))

variable (ℓ) in
/-- The finite extensions, as algebras over the ring of integers of the smallest one. -/
def finiteExtensions : FiniteExtension ℓ ⥤ CommAlgCat.{0} (SmallestRing ℓ) where
  obj i := .of _ i.down.1
  map {i j} h :=
    have : Fact (i ≤ j) := ⟨leOfHom h⟩
    CommAlgCat.ofHom ((inclusion i.down.1 j.down.1).restrictScalars _)

/-- The inclusion of a finite extension in the algebraic closure. -/
def finiteExtensionι (i : FiniteExtension ℓ) :
    (finiteExtensions ℓ).obj i ⟶ .of (SmallestRing ℓ) (AlgebraicClosure ℚ_[ℓ]) :=
  CommAlgCat.ofHom { i.down.1.val with commutes' _ := rfl }

theorem exists_finiteExtensionι_eq (b : AlgebraicClosure ℚ_[ℓ]) :
    ∃ i a, finiteExtensionι (ℓ := ℓ) i a = b :=
  ⟨⟨⟨IntermediateField.adjoin ℚ_[ℓ] {b},
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral b)⟩⟩,
      (⟨b, IntermediateField.mem_adjoin_simple_self _ b⟩ : IntermediateField.adjoin ℚ_[ℓ] {b}), rfl⟩

theorem faithful_extend_finiteExtensionι {C : Type*} [Category* C] [Preadditive C]
    [Linear (SmallestRing ℓ) C] (i : FiniteExtension ℓ) :
    (ScalarExtension.extend C (finiteExtensionι i).hom).Faithful := by
  let φ : i.down.1 →ₐ[SmallestRing ℓ] AlgebraicClosure ℚ_[ℓ] :=
    { i.down.1.val with commutes' _ := rfl }
  have : (ScalarExtension.extend C φ).Faithful := inferInstance
  exact this

section System

variable (ℓ) (C : Type 1) [Category.{1} C] [Preadditive C] [Linear (SmallestRing ℓ) C]

/-- The extensions of scalars of a linear category to the finite extensions. -/
abbrev extensionSystem : LocallyDiscrete (FiniteExtension ℓ) ⥤ᵖ Cat.{1, 1} :=
  (finiteExtensions ℓ ⋙ ScalarExtension.karoubiExtension C).toPseudofunctor'

/-- The cocone of the extensions of scalars to the algebraic closure. -/
abbrev extensionCocone : extensionSystem ℓ C ⟶ Bicolimit.constant _
    (Cat.of (Karoubi (ScalarExtension (SmallestRing ℓ) (AlgebraicClosure ℚ_[ℓ]) C))) :=
  ScalarExtension.karoubiCocone C (finiteExtensions ℓ) finiteExtensionι fun _ _ _ ↦ rfl

theorem isBicolimit_extensionCocone : Bicolimit.IsBicolimit (extensionCocone ℓ C) :=
  have := faithful_extend_finiteExtensionι (ℓ := ℓ) (C := C)
  ScalarExtension.isBicolimit_karoubiCocone _ exists_finiteExtensionι_eq

variable {ℓ}

/-- The members of the system are the extensions of scalars. -/
def extensionSystemEquivalence (i : FiniteExtension ℓ) : (extensionSystem ℓ C).obj ⟨i⟩ ≌
    Karoubi (ScalarExtension (SmallestRing ℓ) i.down.1 C) :=
  .refl

/-- The transition functors of the system are the extensions of scalars. -/
abbrev extensionSystemSquare (i j : FiniteExtension ℓ) [h : Fact (i ≤ j)] :
    CatCommSq (extensionSystemEquivalence C i).functor (push (extensionSystem ℓ C) h.out)
      ((functorExtension₂ _ _).obj (ScalarExtension.extend C
        ((inclusion i.down.1 j.down.1).restrictScalars (SmallestRing ℓ))))
      (extensionSystemEquivalence C j).functor :=
  ⟨Iso.refl _⟩

/-- The functors of the cocone are the extensions of scalars. -/
def extensionCoconeIso (i : FiniteExtension ℓ) : (extensionSystemEquivalence C i).functor ⋙
    (functorExtension₂ _ _).obj (ScalarExtension.extend C
      ((IsScalarTower.toAlgHom (IntegerRing i.down.1) i.down.1
        (AlgebraicClosure ℚ_[ℓ])).restrictScalars (SmallestRing ℓ))) ≅
      leg (extensionCocone ℓ C) i :=
  Iso.refl _

variable {C} in
/-- The functors of a composite cocone. -/
def legCompIso {D D' : Cat.{1, 1}} {F : LocallyDiscrete (FiniteExtension ℓ) ⥤ᵖ Cat.{1, 1}}
    (σ : F ⟶ Bicolimit.constant _ D) (f : D ⟶ D') (i : FiniteExtension ℓ) :
    leg σ i ⋙ f.toFunctor ≅ leg (σ ≫ (Bicolimit.constantMap _ _ _).obj f) i :=
  Iso.refl _

end System

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) [S.IsAlgebraic] (F : Type) [Field F]
  [Algebra k F] [IsAlgClosure k F] [NeZero (ℓ : k)]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) [FiniteDimensional ℚ_[ℓ] E]

/-- The equivariant derived category is the inductive limit of the categories with coefficients in
the finite extensions of the `ℓ`-adic numbers, along the extensions of scalars. The functor from the
category with coefficients in `E` is the extension of scalars. -/
theorem exists_isBicolimit :
    ∃ (D : LocallyDiscrete (FiniteExtension ℓ) ⥤ᵖ Cat.{1, 1})
      (e : ∀ i, D.obj ⟨i⟩ ≌ FieldComplex S F i.down.1)
      (τ : D ⟶ Bicolimit.constant _ (Cat.of (RationalComplex S F E))), Bicolimit.IsBicolimit τ ∧
        (∀ (i j : FiniteExtension ℓ) [h : Fact (i ≤ j)], Nonempty (CatCommSq (e i).functor
          (push D h.out) (FieldComplex.extend S F i.down.1 j.down.1) (e j).functor)) ∧
        Nonempty ((e ⟨⟨E, inferInstance⟩⟩).functor ⋙ FieldComplex.toRational S F E ≅
          leg τ ⟨⟨E, inferInstance⟩⟩) := by
  let C := (constructibleComplex S F
    (⊥ : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))).FullSubcategory
  let G := extendCoefficients S F ⊥ E (AlgebraicClosure ℚ_[ℓ])
  have hG : G.toCatHom.toFunctor.IsEquivalence := inferInstanceAs G.IsEquivalence
  exact ⟨extensionSystem ℓ C,
    fun i ↦ (extensionSystemEquivalence C i).trans (fieldEquivalence S F ⊥ i.down.1), _,
    (isBicolimit_iff_isEquivalence (extensionCocone ℓ C) G.toCatHom
      (isBicolimit_extensionCocone ℓ C) (Iso.refl _)).2 hG,
    fun i j _ ↦ ⟨.hComp' (extensionSystemSquare C i j)
      (fieldEquivalenceSquare S F ⊥ i.down.1 j.down.1)⟩,
    ⟨Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (toRationalSquare S F ⊥ E).iso ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (extensionCoconeIso C ⟨⟨E, inferInstance⟩⟩) G ≪≫
      legCompIso (extensionCocone ℓ C) G.toCatHom ⟨⟨E, inferInstance⟩⟩⟩⟩

end WebsterWilliamson.Adic
