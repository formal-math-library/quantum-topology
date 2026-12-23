import Canon.Lemmas.WebsterWilliamson.CoefficientLimit.ExtensionComposites
import Canon.Lemmas.WebsterWilliamson.CoefficientLimit.ScalarMaps
import Canon.Lemmas.WebsterWilliamson.CoefficientLimit.SplitIdempotents

/-!
# Extensions of scalars between finite extensions

The bounded equivariant derived category with coefficients in a finite extension `E` of the `ℓ`-adic
numbers is idempotent complete. A larger extension `E'` gives a functor to the category with
coefficients in `E'`. These functors are compatible.

## Main definitions

* `WebsterWilliamson.Adic.FieldComplex S F E`: the category with coefficients in `E`.
* `WebsterWilliamson.Adic.FieldComplex.extend S F E E'`: the extension of scalars.
-/

open CategoryTheory Idempotents FurtherNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.Adic

section Algebras

variable {ℓ : ℕ} [Fact ℓ.Prime] {E E' E'' : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

instance : Algebra (IntegerRing E) E :=
  RingHom.toAlgebra (R := IntegerRing E) (algebraMap (integralClosure ℤ_[ℓ] E) E)

instance [Fact (E ≤ E')] : Algebra (IntegerRing E) E' :=
  .compHom E' (algebraMap (IntegerRing E) (IntegerRing E'))

instance [Fact (E ≤ E')] : IsScalarTower (IntegerRing E) (IntegerRing E') E' :=
  .of_algebraMap_eq fun _ ↦ rfl

instance [Fact (E ≤ E')] [Fact (E' ≤ E'')] [Fact (E ≤ E'')] :
    IsScalarTower (IntegerRing E) (IntegerRing E') E'' :=
  .of_algebraMap_eq fun _ ↦ rfl

instance : IsScalarTower (IntegerRing E) E (AlgebraicClosure ℚ_[ℓ]) :=
  .of_algebraMap_eq fun _ ↦ rfl

instance : FaithfulSMul (IntegerRing E) E :=
  (faithfulSMul_iff_algebraMap_injective ..).2 Subtype.val_injective

instance [FiniteDimensional ℚ_[ℓ] E] : IsFractionRing (IntegerRing E) E :=
  integralClosure.isFractionRing_of_finite_extension ℚ_[ℓ] E

instance : Algebra.IsAlgebraic (IntegerRing E) E :=
  .tower_bot (IntegerRing E) E (AlgebraicClosure ℚ_[ℓ])

variable (E E') in
/-- The inclusion of a finite extension in a larger one. -/
def inclusion [h : Fact (E ≤ E')] : E →ₐ[IntegerRing E] E' :=
  { IntermediateField.inclusion h.out with commutes' _ := rfl }

end Algebras

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) [S.IsAlgebraic] (F : Type) [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  (E E' E'' : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) [FiniteDimensional ℚ_[ℓ] E]
  [FiniteDimensional ℚ_[ℓ] E'] [FiniteDimensional ℚ_[ℓ] E'']

/-- The bounded equivariant derived category with coefficients in a finite extension `E` of the
`ℓ`-adic numbers: the constructible complexes with coefficients in the ring of integers, after an
extension of scalars. -/
abbrev FieldComplex : Type _ :=
  ScalarExtension (IntegerRing E) E (constructibleComplex S F E).FullSubcategory

/-- The extension of scalars to a larger finite extension. -/
def FieldComplex.extend [Fact (E ≤ E')] : FieldComplex S F E ⥤ FieldComplex S F E' :=
  ScalarExtension.extend _ (inclusion E E') ⋙ ScalarExtension.baseChange E'
    (extendConstructible S F E E') (extendConstructible_map_smul S F E E')

instance : (toKaroubi (FieldComplex S F E)).IsEquivalence where
  essSurj := ⟨fun X ↦ by
    obtain ⟨L, ⟨e⟩⟩ := (essSurj_of (S := S) (F := F) (E := E) (A := E)).mem_essImage X
    exact ⟨(ScalarExtension.of _ _ _).obj L, ⟨e⟩⟩⟩

/-- The complexes with coefficients in a finite extension have coefficients in the algebraic closure.
-/
def FieldComplex.toRational : FieldComplex S F E ⥤ RationalComplex S F E :=
  ScalarExtension.extend _ (IsScalarTower.toAlgHom _ E (AlgebraicClosure ℚ_[ℓ])) ⋙ toKaroubi _

section Squares

variable {A A' B B' K K' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B']
  [Category* K] [Category* K'] {X : A ⥤ K} {P : A ⥤ A'} {G : K ⥤ K'} {X' : A' ⥤ K'}

/-- A commutative square of functors gives one of idempotent completions. -/
abbrev karoubiSquare (s : CatCommSq X P G X') :
    CatCommSq ((functorExtension₂ _ _).obj X) ((functorExtension₂ _ _).obj P)
      ((functorExtension₂ _ _).obj G) ((functorExtension₂ _ _).obj X') where
  iso := (functorExtension₂ _ _).mapIso s.iso

/-- Composites of functors between idempotent completions. -/
def karoubiComp {X' : K ⥤ A'} {Y : A ⥤ A'} (c : X ⋙ X' ≅ Y) :
    (functorExtension₂ _ _).obj X ⋙ (functorExtension₂ _ _).obj X' ≅ (functorExtension₂ _ _).obj Y :=
  (functorExtension₂ _ _).mapIso c

/-- A commutative square, after a functor. -/
abbrev composeSquare (s : CatCommSq X P G X') {U : K' ⥤ B'} {V : A' ⥤ B'} (c : X' ⋙ U ≅ V) :
    CatCommSq X P (G ⋙ U) V where
  iso := (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight s.iso U ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft P c

/-- A composite of functors commutes with its extension to the idempotent completions. -/
abbrev toKaroubiSquare : CatCommSq (toKaroubi A) (X ⋙ G)
    ((functorExtension₂ _ _).obj X ⋙ (functorExtension₂ _ _).obj G) (toKaroubi K') where
  iso := (functorExtension₂CompWhiskeringLeftToKaroubiIso _ _).app (X ⋙ G)

variable [X.IsEquivalence] {T : B ⥤ K} [T.IsEquivalence]

/-- A commutative square, after the inverse of an equivalence. -/
abbrev inverseSquare (s : CatCommSq X P G X') {Q : B ⥤ K'} (t : T ⋙ G ≅ Q) :
    CatCommSq (X.asEquivalence.trans T.asEquivalence.symm).functor P Q X' where
  iso := Functor.isoWhiskerLeft X (Functor.isoWhiskerLeft T.inv t.symm ≪≫
    T.asEquivalence.invFunIdAssoc G) ≪≫ s.iso

/-- Two commutative squares, the second with the inverses of equivalences. -/
abbrev inverseSquare' [X'.IsEquivalence] {T' : B' ⥤ K'} [T'.IsEquivalence] {Q : B ⥤ B'}
    (s : CatCommSq X P G X') (t : CatCommSq T Q G T') :
    CatCommSq (X.asEquivalence.trans T.asEquivalence.symm).functor P Q
      (X'.asEquivalence.trans T'.asEquivalence.symm).functor :=
  .hComp' s (.hInv T.asEquivalence Q G T'.asEquivalence t)

end Squares

variable [Fact (E ≤ E')]

/-- The extensions of scalars of lattices and of coefficients commute. -/
abbrev extendCoefficientsSquare {K K' : Type} [CommRing K] [CommRing K'] [Algebra (IntegerRing E) K]
    [Algebra (IntegerRing E') K] [IsScalarTower (IntegerRing E) (IntegerRing E') K]
    [Algebra (IntegerRing E) K'] [Algebra (IntegerRing E') K']
    [IsScalarTower (IntegerRing E) (IntegerRing E') K'] (φ : K →ₐ[IntegerRing E'] K') :
    CatCommSq (extendCoefficients S F E E' K)
      ((functorExtension₂ _ _).obj (ScalarExtension.extend _ (φ.restrictScalars (IntegerRing E))))
      ((functorExtension₂ _ _).obj (ScalarExtension.extend _ φ)) (extendCoefficients S F E E' K') :=
  karoubiSquare (ScalarExtension.extendSquare _ φ)

/-- The category of complexes with coefficients in `E'` that have lattices over `E`, up to direct
summands, is that of complexes with coefficients in `E'`. -/
def fieldEquivalence : Karoubi (ScalarExtension (IntegerRing E) E'
    (constructibleComplex S F E).FullSubcategory) ≌ FieldComplex S F E' :=
  (extendCoefficients S F E E' E').asEquivalence.trans
    (toKaroubi (FieldComplex S F E')).asEquivalence.symm

/-- The equivalences are compatible with the extensions of scalars to the algebraic closure. -/
abbrev toRationalSquare : CatCommSq (fieldEquivalence S F E E').functor
    ((functorExtension₂ _ _).obj (ScalarExtension.extend _ ((IsScalarTower.toAlgHom
      (IntegerRing E') E' (AlgebraicClosure ℚ_[ℓ])).restrictScalars (IntegerRing E))))
    (FieldComplex.toRational S F E') (extendCoefficients S F E E' (AlgebraicClosure ℚ_[ℓ])) :=
  inverseSquare (extendCoefficientsSquare S F E E' _)
    ((functorExtension₂CompWhiskeringLeftToKaroubiIso _ _).app _)

variable [Fact (E' ≤ E'')] [Fact (E ≤ E'')]

/-- The extensions of scalars of lattices compose. -/
def extendCoefficientsComp (K : Type) [CommRing K] [Algebra (IntegerRing E) K]
    [Algebra (IntegerRing E') K] [Algebra (IntegerRing E'') K]
    [IsScalarTower (IntegerRing E) (IntegerRing E') K]
    [IsScalarTower (IntegerRing E') (IntegerRing E'') K]
    [IsScalarTower (IntegerRing E) (IntegerRing E'') K] :
    extendCoefficients S F E E' K ⋙ extendCoefficients S F E' E'' K ≅
      extendCoefficients S F E E'' K :=
  karoubiComp (ScalarExtension.baseChangeComp _ _ _ (extendConstructibleComp S F E E' E''))

/-- The extensions of scalars to a larger finite extension commute with the inclusions in idempotent
completions. -/
abbrev extendSquare : CatCommSq (toKaroubi _) (FieldComplex.extend S F E E')
    ((functorExtension₂ _ _).obj (ScalarExtension.extend _ (inclusion E E')) ⋙
      extendCoefficients S F E E' E') (toKaroubi _) :=
  toKaroubiSquare

/-- The equivalences are compatible with extensions of scalars. -/
abbrev fieldEquivalenceSquare :
    CatCommSq (fieldEquivalence S F E E').functor ((functorExtension₂ _ _).obj
      (ScalarExtension.extend _ ((inclusion E' E'').restrictScalars (IntegerRing E))))
        (FieldComplex.extend S F E' E'') (fieldEquivalence S F E E'').functor :=
  inverseSquare' (composeSquare (extendCoefficientsSquare S F E E' (inclusion E' E''))
    (extendCoefficientsComp S F E E' E'' E'')) (extendSquare S F E' E'')

end WebsterWilliamson.Adic
