/-
Every presentation of the Picard categorical group compared with braided autoequivalences.
-/
import Canon.Lemmas.CategoricalGroup.MonoidalOfTensorator
import Canon.Lemmas.TensorCat.Picard.PicardModel

/-!
# The comparison of the Picard categorical group with braided autoequivalences

For a presentation of the Picard categorical group of a non-degenerate braided fusion category,
sending a module category to its braided autoequivalence and a module equivalence to the
isomorphism it names is a monoidal equivalence, and on classes a multiplicative bijection.

* `TensorCat.picardComparison`: the functor, with `TensorCat.exists_picardComparison_monoidal`
  and `TensorCat.isEquivalence_picardComparison`.
* `TensorCat.picardClassesEquiv`: the bijection on classes, with its multiplicativity.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory BraidedEquivalenceGroupoid

open SemisimpleModuleCat (TransportData IsModuleFunctor IsModuleComposite)

universe w

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier] (hC : HasTrivialMugerCenter C.carrier)

variable {P : Type (w + 2)} [Category.{w + 2} P] [MonoidalCategory P]
  (d : PicardPresentation k C hC P)

/-- The module equivalence of a morphism of a presentation. -/
abbrev presentedFunctor {X Y : P} (f : X ⟶ Y) :
    (d.obj X).1.toBimod ⟶ (d.obj Y).1.toBimod :=
  d.map f

/-- The product of a presentation. -/
abbrev presentedProduct (X Y : P) :
    FinBimodCat.Composite (d.obj X).1.toBimod (d.obj Y).1.toBimod (d.obj (X ⊗ Y)).1.toBimod :=
  d.tensor X Y

/-- A morphism of a presentation names a morphism of autoequivalences. -/
theorem exists_presented_names {X Y : P} (f : X ⟶ Y) :
    ∃ g, TransportData.Names (picardData hC (d.obj X)) (picardData hC (d.obj Y))
      (presentedFunctor hC d f) g :=
  TransportData.exists_names _ (d.map_isEquiv f).2

/-- The isomorphism named by a morphism of a presentation. -/
def comparisonMap {X Y : P} (f : X ⟶ Y) : picardAut hC (d.obj X) ⟶ picardAut hC (d.obj Y) :=
  (exists_presented_names hC d f).choose

theorem names_comparisonMap {X Y : P} (f : X ⟶ Y) :
    TransportData.Names (picardData hC (d.obj X)) (picardData hC (d.obj Y))
      (presentedFunctor hC d f) (comparisonMap hC d f) :=
  (exists_presented_names hC d f).choose_spec

theorem comparisonMap_eq {X Y : P} {f : X ⟶ Y} {g : picardAut hC (d.obj X) ⟶ picardAut hC (d.obj Y)}
    {F : (d.obj X).1.toBimod ⟶ (d.obj Y).1.toBimod} (i : Nonempty (presentedFunctor hC d f ≅ F))
    (hF : F.toFunctor.IsEquivalence)
    (h : TransportData.Names (picardData hC (d.obj X)) (picardData hC (d.obj Y)) F g) :
    comparisonMap hC d f = g :=
  TransportData.Names.unique hF ((names_comparisonMap hC d f).of_iso i.some) h

/-- The comparison functor. -/
def picardComparison : P ⥤ BraidedAutGroupoid k C.carrier where
  obj X := picardAut hC (d.obj X)
  map f := comparisonMap hC d f
  map_id X := comparisonMap_eq hC d (d.map_id X) (TransportData.isEquivalence_id _)
    (TransportData.names_id _)
  map_comp f g := comparisonMap_eq hC d (d.map_comp f g)
    (have : (presentedFunctor hC d f).toFunctor.IsEquivalence := (d.map_isEquiv f).2
     have : (presentedFunctor hC d g).toFunctor.IsEquivalence := (d.map_isEquiv g).2
     inferInstanceAs ((presentedFunctor hC d f).toFunctor ⋙
       (presentedFunctor hC d g).toFunctor).IsEquivalence)
    ((names_comparisonMap hC d f).comp (names_comparisonMap hC d g))

/-- The tensorator of the comparison. -/
def comparisonμ (X Y : P) : (picardComparison hC d).obj X ⊗ (picardComparison hC d).obj Y ≅
    (picardComparison hC d).obj (X ⊗ Y) :=
  (Groupoid.isoEquivHom _ _).symm (TransportData.exists_tensors (picardData hC (d.obj X))
    (picardData hC (d.obj Y)) (picardData hC (d.obj (X ⊗ Y))) (presentedProduct hC d X Y)).choose

theorem tensors_comparisonμ (X Y : P) :
    TransportData.Tensors (picardData hC (d.obj X)) (picardData hC (d.obj Y))
      (picardData hC (d.obj (X ⊗ Y))) (presentedProduct hC d X Y) (comparisonμ hC d X Y).hom :=
  (TransportData.exists_tensors (picardData hC (d.obj X))
    (picardData hC (d.obj Y)) (picardData hC (d.obj (X ⊗ Y))) (presentedProduct hC d X Y)).choose_spec

theorem comparisonμ_natural {X X' Y Y' : P} (f : X ⟶ X') (g : Y ⟶ Y') :
    (comparisonμ hC d X Y).hom ≫ (picardComparison hC d).map (f ⊗ₘ g) =
      ((picardComparison hC d).map f ⊗ₘ (picardComparison hC d).map g) ≫
        (comparisonμ hC d X' Y').hom :=
  TransportData.tensors_naturality (d.map_isEquiv f).1.1 (d.map_isEquiv _).2 (d.map_tensor f g)
    (names_comparisonMap hC d f) (names_comparisonMap hC d g) (names_comparisonMap hC d _)
    (tensors_comparisonμ hC d X Y) (tensors_comparisonμ hC d X' Y')

/-- **The comparison is monoidal.** -/
theorem exists_picardComparison_monoidal : Nonempty (picardComparison hC d).Monoidal := by
  obtain ⟨Φ, -⟩ := IsCategoricalGroup.exists_coreMonoidal (picardComparison hC d)
    (comparisonμ hC d)
    (fun {X Y} f Z => by
      simpa using (comparisonμ_natural hC d f (𝟙 Z)).symm)
    (fun {X Y} Z f => by
      simpa using (comparisonμ_natural hC d (𝟙 Z) f).symm)
    (fun X Y Z => TransportData.tensors_associativity (d.tensor_isComposite X Y)
      (d.map_associator X Y Z) (d.map_isEquiv _).2 (names_comparisonMap hC d _)
      (tensors_comparisonμ hC d X Y) (tensors_comparisonμ hC d (X ⊗ Y) Z)
      (tensors_comparisonμ hC d Y Z) (tensors_comparisonμ hC d X (Y ⊗ Z)))
  exact ⟨Φ.toMonoidal⟩

/-- **The comparison is an equivalence.** -/
theorem isEquivalence_picardComparison : (picardComparison hC d).IsEquivalence where
  faithful := ⟨fun {X Y f g} h => d.map_injective
    (TransportData.nonempty_iso_of_names hC (d.map_isEquiv f).1.1 (d.map_isEquiv g).1.1
      (d.map_isEquiv f).2 (d.map_isEquiv g).2 (names_comparisonMap hC d f)
      ((show comparisonMap hC d f = comparisonMap hC d g from h) ▸ names_comparisonMap hC d g))⟩
  full := ⟨fun {X Y} g => by
    obtain ⟨F, hF, hF', hFg⟩ := TransportData.exists_equivalence_names hC
      (TransportData.isEquivalent_of_hom hC (d.obj X).2 (d.obj Y).2 g) g
    obtain ⟨f, hf⟩ := d.map_surjective F ⟨⟨hF, hF'⟩, hF'⟩
    exact ⟨f, comparisonMap_eq hC d hf hF' hFg⟩⟩
  essSurj := ⟨fun G => by
    obtain ⟨M, ⟨i⟩⟩ := exists_picardAut_iso hC G
    obtain ⟨X, F, hF⟩ := d.exists_obj M
    obtain ⟨g, -⟩ := TransportData.exists_names (d := picardData hC (d.obj X))
      (d' := picardData hC M) F hF.2
    exact ⟨X, ⟨(Groupoid.isoEquivHom _ _).symm g ≪≫ i⟩⟩⟩

/-- The class of the braided autoequivalence of a class of module categories. -/
def picardClassMap : PicardClasses k C → Skeleton (BraidedAutGroupoid k C.carrier) :=
  Quot.lift (fun M => toSkeleton (picardAut hC M)) fun M N h => by
    obtain ⟨F, -, hF⟩ := h
    obtain ⟨g, -⟩ := TransportData.exists_names (d := picardData hC M) (d' := picardData hC N) F hF
    exact _root_.Quotient.sound ⟨(Groupoid.isoEquivHom _ _).symm g⟩

theorem bijective_picardClassMap : Function.Bijective (picardClassMap hC) := by
  refine ⟨fun x y h => ?_, fun G => ?_⟩
  · induction x using Quot.ind with
    | _ M =>
      induction y using Quot.ind with
      | _ N =>
        obtain ⟨i⟩ := _root_.Quotient.exact h
        exact Quot.sound (TransportData.isEquivalent_of_hom hC M.2 N.2 i.hom)
  · induction G using _root_.Quotient.ind with
    | _ G =>
      obtain ⟨M, hM⟩ := exists_picardAut_iso hC G
      exact ⟨Quot.mk _ M, _root_.Quotient.sound hM⟩

/-- **The bijection on classes.** -/
def picardClassesEquiv : PicardClasses k C ≃ Skeleton (BraidedAutGroupoid k C.carrier) :=
  Equiv.ofBijective _ (bijective_picardClassMap hC)

/-- It sends products to products. -/
theorem picardClassesEquiv_product {M N Q : { M : SemisimpleModuleCat k C // M.IsInvertible }}
    (c : SemisimpleModuleCat.Product M.1 N.1 Q.1) :
    picardClassesEquiv hC (Quot.mk _ Q) =
      picardClassesEquiv hC (Quot.mk _ M) * picardClassesEquiv hC (Quot.mk _ N) := by
  obtain ⟨f, -⟩ := TransportData.exists_tensors (picardData hC M) (picardData hC N)
    (picardData hC Q) c.1
  change toSkeleton (picardAut hC Q) = toSkeleton (picardAut hC M) * toSkeleton (picardAut hC N)
  rw [← Skeleton.toSkeleton_tensorObj]
  exact _root_.Quotient.sound ⟨((Groupoid.isoEquivHom _ _).symm f).symm⟩

end TensorCat

end
