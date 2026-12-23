import Canon.BraidedDualizability.Base.Proofs.ExternalProduct
import Canon.BraidedDualizability.BrFus.Proofs.Closure.ExistenceProducts
import Canon.Lemmas.PrTensor.Proofs.MoritaPr.Comparison
import Canon.Lemmas.TensorCat.SymmetricFamilyIso
import Canon.Lemmas.TensorCat.TC.TensorComparison
import Canon.PrTensor.Presentation.Proofs.Model.CellData
import Canon.PrTensor.Presentation.Proofs.Model4.Product.Flip

/-!
# The monoidal product agrees for any two presentations as braided tensor categories

Let `P` and `P'` be presentations of two functors `A` and `A'` as the same symmetric monoidal
sub-4-category of the 4-category `BrTens` of braided tensor categories. The equivalence between the
homotopy categories of `A⟨1⟩` and `A'⟨1⟩` that carries braided tensor categories and central
algebras to one another carries the monoidal product of `A` to that of `A'`, with the symmetry and
the unit. The same holds for presentations as the 3-category `Tens` of tensor categories.

## Main results

* `PrTensor.BrTensPresentation.exists_equivalence_tensor`,
  `PrTensor.TensPresentation.exists_equivalence_tensor`: the monoidal product of any two
  presentations.
* `PrTensor.BrTensPresentation.exists_tensorLabels`,
  `PrTensor.TensPresentation.exists_tensorLabels`: the monoidal product of a presentation is the
  Deligne–Kelly product and the braiding exchanges its factors.
-/

universe v u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  TensorCat
open FurtherTheory.FusionLoops.HigherCat (isCompleteSegalSpace_zeroSlice)

namespace PrTensor

open TensorCat.LabelComparison (TensorComparison nonempty_tensorComparison_of_labels)
open BrTensPresentation (IsFlip)
open BraidedDualizability.TensModel (productFlip)
open BraidedDualizability.BrTensModel (brProductFlip toTensProduct)

variable {k : Type u} [Field k]

/-- Every product of tensor categories has an exchange of its factors. -/
theorem isFlip_productFlip {C D E : TensCat k} (T : TensCat.Product C D E) :
    IsFlip T.functor (productFlip T).functor := by
  refine ⟨fun p => Iso.refl _, fun f => ?_, fun p q => ?_, ?_⟩
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans
      ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _)).symm
  · exact Category.comp_id _

/-- Every product of braided tensor categories has an exchange of its factors. -/
theorem isFlip_brProductFlip {X Y Z : BrTensCat k} (T : BrTensCat.Product X Y Z) :
    IsFlip T.functor (brProductFlip T).functor :=
  isFlip_productFlip (toTensProduct T)

/-! ### Braided tensor categories -/

namespace BrTensPresentation

variable {S : SubBrTens k} {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}

section Labels

variable (P : BrTensPresentation S A)

/-- Every morphism between labelled objects is the class of a central algebra. -/
theorem exists_homMk_one_eq {X Y : S.Obj}
    (φ : (hoCat.mk (P.obj X) : hoCat (A.obj (1 : ℕ))) ⟶ hoCat.mk (P.obj Y)) :
    ∃ C : S.One X Y, hoCat.homMk (P.one C) = φ := by
  obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice P.complete).1 φ
  exact (P.one_essSurj a).imp fun _ => hoCat.homMk_eq_of_isEquivalentObj

/-- In the symmetric monoidal structure of the homotopy category of a presentation, the object of
`Vect` is the unit and cells multiply by Deligne–Kelly products, along one family of isomorphisms
under which the braiding exchanges the factors. -/
theorem exists_tensorLabels [MonoidalCategory (hoCat (A.obj (1 : ℕ)))]
    [SymmetricCategory (hoCat (A.obj (1 : ℕ)))] (hI : Nonempty (InducedComparisons A)) :
    Nonempty (𝟙_ (hoCat (A.obj (1 : ℕ))) ≅ hoCat.mk (P.obj ⟨BrTensCat.vect k, S.obj_vect⟩)) ∧
    ∃ χ : ∀ {X Y Z : S.Obj}, BrTensCat.Product X.1 Y.1 Z.1 →
        ((hoCat.mk (P.obj X) : hoCat (A.obj (1 : ℕ))) ⊗ hoCat.mk (P.obj Y) ≅ hoCat.mk (P.obj Z)),
      (∀ {X X' Y Y' Z Z' : S.Obj} {C : S.One X X'} {D : S.One Y Y'}
        {T : BrTensCat.Product X.1 Y.1 Z.1} {T' : BrTensCat.Product X'.1 Y'.1 Z'.1}
        {E : S.One Z Z'}, CentralAlg.Product C.1 D.1 T T' E.1 →
          (hoCat.homMk (P.one C) ⊗ₘ hoCat.homMk (P.one D)) ≫ (χ T').hom =
            (χ T).hom ≫ hoCat.homMk (P.one E)) ∧
      ∀ {X Y Z : S.Obj} {T : BrTensCat.Product X.1 Y.1 Z.1} {T' : BrTensCat.Product Y.1 X.1 Z.1},
        IsFlip T.functor T'.functor →
          (β_ (hoCat.mk (P.obj X)) (hoCat.mk (P.obj Y))).hom ≫ (χ T').hom = (χ T).hom := by
  obtain ⟨φ, hφ, hβ⟩ := (isSymmetricTensorFamily_iff_exists_iso_tensor P.monoidal hI
    _ _ _ _ _ _ _ _ _ _ _).1 P.matchesProduct.1
  obtain ⟨-, e, he⟩ := P.obj_vect
  obtain ⟨i⟩ := hoCat.nonempty_iso_of_isEquivalentObj he
  refine ⟨hI.elim fun hI => ⟨hI.unitIso.app (hoCat.mk e) ≪≫ i⟩, fun {X Y Z} T => φ ⟨(X, Y, Z), T⟩,
    fun {X X' Y Y' Z Z' C D T T' E} F =>
      hφ (x := ⟨(X, Y, Z), T⟩) (x' := ⟨(X', Y', Z'), T'⟩) ⟨(C, D, E), F⟩,
    fun {X Y Z T T'} h => ?_⟩
  simpa [hoCat.homMk_idHom] using hβ ⟨(X, Y, Z), T, T', ⟨h⟩⟩

end Labels

/-- **The monoidal product** is the same for any two presentations `P` and `P'` as a sub-4-category
of `BrTens`. The homotopy categories of `A⟨1⟩` and `A'⟨1⟩` are equivalent, by an equivalence that
carries the object of every braided tensor category and the 1-morphism of every central algebra to
those with the same label, and that is compatible with the tensor products which `A` and `A'` induce
there, with their symmetries and with their units. -/
theorem exists_equivalence_tensor (P : BrTensPresentation S A) (P' : BrTensPresentation S A')
    [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
    [MonoidalCategory (hoCat (A'.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A'.obj (1 : ℕ)))]
    (hI : Nonempty (InducedComparisons A)) (hI' : Nonempty (InducedComparisons A')) :
    ∃ (E : hoCat (A.obj (1 : ℕ)) ≌ hoCat (A'.obj (1 : ℕ)))
      (e : ∀ X, E.functor.obj (hoCat.mk (P.obj X)) ≅ hoCat.mk (P'.obj X)),
      (∀ {X Y} (C : S.One X Y), E.functor.map (hoCat.homMk (P.one C)) ≫ (e Y).hom =
        (e X).hom ≫ hoCat.homMk (P'.one C)) ∧
      Nonempty (TensorComparison E.functor) := by
  obtain ⟨E, e, he⟩ := exists_equivalence_obj P P'
  obtain ⟨⟨u⟩, χ, hχ, hβ⟩ := exists_tensorLabels P hI
  obtain ⟨⟨u'⟩, χ', hχ', hβ'⟩ := exists_tensorLabels P' hI'
  refine ⟨E, e, he, nonempty_tensorComparison_of_labels (H := S.One) (fun x => ?_)
    (exists_homMk_one_eq P) e he u u' χ χ' (fun X Y => ?_) (fun C D T T' => ?_)
    fun T => ⟨brProductFlip T, hβ (isFlip_brProductFlip T), hβ' (isFlip_brProductFlip T)⟩⟩
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 x
    exact (P.obj_essSurj x).imp fun _ => hoCat.nonempty_iso_of_isEquivalentObj
  · obtain ⟨Z, hZ, hT⟩ := BraidedDualizability.Closure.exists_obj_product S X.1 Y.1 X.2 Y.2
    exact ⟨⟨Z, hZ⟩, hT⟩
  · obtain ⟨F, hF, ⟨X⟩⟩ :=
      BraidedDualizability.Closure.exists_one_product S T T' C.1 D.1 C.2 D.2
    exact ⟨⟨F, hF⟩, hχ X, hχ' X⟩

end BrTensPresentation

/-! ### Tensor categories -/

namespace TensPresentation

variable {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}

section Labels

variable (P : TensPresentation k A)

/-- Every morphism between labelled objects is the class of a bimodule category. -/
theorem exists_homMk_one_eq {C D : TensCat k}
    (φ : (hoCat.mk (P.obj C) : hoCat (A.obj (1 : ℕ))) ⟶ hoCat.mk (P.obj D)) :
    ∃ M : BimodCatB C D, hoCat.homMk (P.one M) = φ := by
  obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice P.complete).1 φ
  exact (P.one_essSurj a).imp fun _ => hoCat.homMk_eq_of_isEquivalentObj

/-- In the symmetric monoidal structure of the homotopy category of a presentation, the object of
`Vect` is the unit and cells multiply by Deligne–Kelly products, along one family of isomorphisms
under which the braiding exchanges the factors. -/
theorem exists_tensorLabels [MonoidalCategory (hoCat (A.obj (1 : ℕ)))]
    [SymmetricCategory (hoCat (A.obj (1 : ℕ)))] (hI : Nonempty (InducedComparisons A)) :
    Nonempty (𝟙_ (hoCat (A.obj (1 : ℕ))) ≅ hoCat.mk (P.obj (BrTensCat.vect k).toTensCat)) ∧
    ∃ χ : ∀ {C D E : TensCat k}, TensCat.Product C D E →
        ((hoCat.mk (P.obj C) : hoCat (A.obj (1 : ℕ))) ⊗ hoCat.mk (P.obj D) ≅ hoCat.mk (P.obj E)),
      (∀ {C C' D D' E E' : TensCat k} {M : BimodCatB C C'} {N : BimodCatB D D'}
        {T : TensCat.Product C D E} {T' : TensCat.Product C' D' E'} {Q : BimodCatB E E'},
        BimodCatB.ExternalProduct M N T T' Q →
          (hoCat.homMk (P.one M) ⊗ₘ hoCat.homMk (P.one N)) ≫ (χ T').hom =
            (χ T).hom ≫ hoCat.homMk (P.one Q)) ∧
      ∀ {C D E : TensCat k} {T : TensCat.Product C D E} {T' : TensCat.Product D C E},
        IsFlip T.functor T'.functor →
          (β_ (hoCat.mk (P.obj C)) (hoCat.mk (P.obj D))).hom ≫ (χ T').hom = (χ T).hom := by
  obtain ⟨φ, hφ, hβ⟩ := (isSymmetricTensorFamily_iff_exists_iso_tensor P.monoidal hI
    _ _ _ _ _ _ _ _ _ _ _).1 P.matchesProduct.1
  obtain ⟨-, e, he⟩ := P.obj_vect
  obtain ⟨i⟩ := hoCat.nonempty_iso_of_isEquivalentObj he
  refine ⟨hI.elim fun hI => ⟨hI.unitIso.app (hoCat.mk e) ≪≫ i⟩, fun {C D E} T => φ ⟨(C, D, E), T⟩,
    fun {C C' D D' E E' M N T T' Q} X =>
      hφ (x := ⟨(C, D, E), T⟩) (x' := ⟨(C', D', E'), T'⟩) ⟨(M, N, Q), X⟩,
    fun {C D E T T'} h => ?_⟩
  simpa [hoCat.homMk_idHom] using hβ ⟨(C, D, E), T, T', ⟨h⟩⟩

end Labels

/-- **The monoidal product** is the same for any two presentations `P` and `P'` as the 3-category
`Tens`. The homotopy categories of `A⟨1⟩` and `A'⟨1⟩` are equivalent, by an equivalence that carries
the object of every tensor category and the 1-morphism of every bimodule category to those with the
same label, and that is compatible with the tensor products which `A` and `A'` induce there, with
their symmetries and with their units. -/
theorem exists_equivalence_tensor (P : TensPresentation k A) (P' : TensPresentation k A')
    [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
    [MonoidalCategory (hoCat (A'.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A'.obj (1 : ℕ)))]
    (hI : Nonempty (InducedComparisons A)) (hI' : Nonempty (InducedComparisons A')) :
    ∃ (E : hoCat (A.obj (1 : ℕ)) ≌ hoCat (A'.obj (1 : ℕ)))
      (e : ∀ C, E.functor.obj (hoCat.mk (P.obj C)) ≅ hoCat.mk (P'.obj C)),
      (∀ {C D} (M : BimodCatB C D), E.functor.map (hoCat.homMk (P.one M)) ≫ (e D).hom =
        (e C).hom ≫ hoCat.homMk (P'.one M)) ∧
      Nonempty (TensorComparison E.functor) := by
  obtain ⟨E, e, he⟩ := exists_equivalence_obj P P'
  obtain ⟨⟨u⟩, χ, hχ, hβ⟩ := exists_tensorLabels P hI
  obtain ⟨⟨u'⟩, χ', hχ', hβ'⟩ := exists_tensorLabels P' hI'
  refine ⟨E, e, he, nonempty_tensorComparison_of_labels (H := BimodCatB) (fun x => ?_)
    (exists_homMk_one_eq P) e he u u' χ χ' BraidedDualizability.exists_tensProduct
    (fun M N T T' => ?_)
    fun T => ⟨productFlip T, hβ (isFlip_productFlip T), hβ' (isFlip_productFlip T)⟩⟩
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 x
    exact (P.obj_essSurj x).imp fun _ => hoCat.nonempty_iso_of_isEquivalentObj
  · exact (BraidedDualizability.exists_externalProduct M N T T').imp fun _ ⟨X⟩ => ⟨hχ X, hχ' X⟩

end TensPresentation

end PrTensor
