/-
The monoidal product agrees for any two presentations of the 3-category of finite tensor categories.
-/
import Canon.Lemmas.TensorCat.Dual.ExternalProduct
import Canon.Lemmas.TensorCat.Dual.ProductRigid
import Canon.Lemmas.TensorCat.Dual.ProductSwap
import Canon.Lemmas.TensorCat.SymmetricFamilyIso
import Canon.Lemmas.TensorCat.TC.Comparison
import Canon.Lemmas.TensorCat.TC.TensorComparison

/-!
# The monoidal product in presentations of the 3-category of finite tensor categories

Let `P` and `P'` be presentations of two functors `A` and `A'` as the symmetric monoidal 3-category
of finite tensor categories. The equivalence between the homotopy categories of `A⟨1⟩` and `A'⟨1⟩`
that carries tensor categories and bimodule categories to one another carries the monoidal product
of `A` to that of `A'`, with the symmetry and the unit.

## Main results

* `TensorCat.LabelComparison.exists_equivalence_tensor`: the monoidal product of any two
  presentations.
* `TensorCat.LabelComparison.exists_tensorLabels`: the monoidal product of a presentation is the
  Deligne tensor product and the braiding exchanges its factors.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace TensorCat.LabelComparison

variable {k : Type w} [Field k]

open Functor.LaxMonoidal in
/-- Every Deligne product has an exchange of its factors. -/
theorem isFlip_swap {C D E : FinTensorCat.{w, w, w + 1} k} (T : FinTensorCat.Product C D E) :
    T.IsFlip T.swap := by
  refine ⟨fun c d => Iso.refl _, fun f g => ?_, fun c c' d d' => ?_, ?_⟩
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [T.swap_μ]
    exact (Category.comp_id _).trans
      ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _)).symm
  · rw [T.swap_ε]
    exact Category.comp_id _

variable [PerfectField k] {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}

section Labels

variable (P : TCPresentation k A)

/-- Every morphism between labelled objects is the class of a bimodule category. -/
theorem exists_homMk_one_eq {C D : FinTensorCat.{w, w, w + 1} k}
    (φ : (hoCat.mk (P.obj C) : hoCat (A.obj (1 : ℕ))) ⟶ hoCat.mk (P.obj D)) :
    ∃ M : FinBimodCat k C D, hoCat.homMk (P.one M) = φ := by
  obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq
    (FurtherTheory.FusionLoops.HigherCat.isCompleteSegalSpace_zeroSlice P.complete).1 φ
  exact (P.one_essSurj a).imp fun _ => hoCat.homMk_eq_of_isEquivalentObj

/-- In the symmetric monoidal structure of the homotopy category of a presentation, the object of
`Vect` is the unit and cells multiply by Deligne products, along one family of isomorphisms under
which the braiding exchanges the factors. -/
theorem exists_tensorLabels [MonoidalCategory (hoCat (A.obj (1 : ℕ)))]
    [SymmetricCategory (hoCat (A.obj (1 : ℕ)))] (hI : Nonempty (InducedComparisons A)) :
    Nonempty (𝟙_ (hoCat (A.obj (1 : ℕ))) ≅ hoCat.mk (P.obj (FinTensorCat.vect k))) ∧
    ∃ χ : ∀ {C D E : FinTensorCat.{w, w, w + 1} k}, FinTensorCat.Product C D E →
        ((hoCat.mk (P.obj C) : hoCat (A.obj (1 : ℕ))) ⊗ hoCat.mk (P.obj D) ≅ hoCat.mk (P.obj E)),
      (∀ {C C' D D' E E' : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k C C'}
        {N : FinBimodCat k D D'} {TA : FinTensorCat.Product C D E}
        {TB : FinTensorCat.Product C' D' E'} {Q : FinBimodCat k E E'},
        FinBimodCat.ExternalProduct M N TA TB Q →
          (hoCat.homMk (P.one M) ⊗ₘ hoCat.homMk (P.one N)) ≫ (χ TB).hom =
            (χ TA).hom ≫ hoCat.homMk (P.one Q)) ∧
      ∀ {C D E : FinTensorCat.{w, w, w + 1} k} {T : FinTensorCat.Product C D E}
        {T' : FinTensorCat.Product D C E}, T.IsFlip T' →
          (β_ (hoCat.mk (P.obj C)) (hoCat.mk (P.obj D))).hom ≫ (χ T').hom = (χ T).hom := by
  obtain ⟨φ, hφ, hβ⟩ := (isSymmetricTensorFamily_iff_exists_iso_tensor P.monoidal hI
    _ _ _ _ _ _ _ _ _ _ _).1 P.symmetry
  obtain ⟨-, e, he⟩ := P.obj_vect
  obtain ⟨i⟩ := hoCat.nonempty_iso_of_isEquivalentObj he
  refine ⟨hI.elim fun hI => ⟨hI.unitIso.app (hoCat.mk e) ≪≫ i⟩, fun {C D E} T => φ ⟨C, D, E, T⟩,
    fun {C C' D D' E E' M N TA TB Q} X =>
      hφ (x := ⟨C, D, E, TA⟩) (x' := ⟨C', D', E', TB⟩) ⟨M, N, Q, X⟩,
    fun {C D E T T'} h => ?_⟩
  simpa [hoCat.homMk_idHom] using hβ ⟨C, D, E, T, T', ⟨h⟩⟩

end Labels

/-- **The monoidal product** is the same for any two presentations `P` and `P'` of the 3-category of
finite tensor categories. The homotopy categories of `A⟨1⟩` and `A'⟨1⟩` are equivalent, by an
equivalence that carries the object of every finite tensor category and the 1-morphism of every
bimodule category to those with the same label, and that is compatible with the tensor products
which `A` and `A'` induce there, with their symmetries and with their units. -/
theorem exists_equivalence_tensor (P : TCPresentation k A) (P' : TCPresentation k A')
    [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
    [MonoidalCategory (hoCat (A'.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A'.obj (1 : ℕ)))]
    (hI : Nonempty (InducedComparisons A)) (hI' : Nonempty (InducedComparisons A')) :
    ∃ (E : hoCat (A.obj (1 : ℕ)) ≌ hoCat (A'.obj (1 : ℕ)))
      (e : ∀ C, E.functor.obj (hoCat.mk (P.obj C)) ≅ hoCat.mk (P'.obj C)),
      (∀ {C D} (M : FinBimodCat k C D), E.functor.map (hoCat.homMk (P.one M)) ≫ (e D).hom =
        (e C).hom ≫ hoCat.homMk (P'.one M)) ∧
      Nonempty (TensorComparison E.functor) := by
  obtain ⟨E, e, he⟩ := exists_equivalence_obj P P'
  obtain ⟨⟨u⟩, χ, hχ, hβ⟩ := exists_tensorLabels P hI
  obtain ⟨⟨u'⟩, χ', hχ', hβ'⟩ := exists_tensorLabels P' hI'
  refine ⟨E, e, he, nonempty_tensorComparison_of_labels (H := FinBimodCat k) (fun x => ?_)
    (exists_homMk_one_eq P) e he u u' χ χ' FinTensorCat.exists_product (fun M N T T' => ?_)
    fun T => ⟨T.swap, hβ (isFlip_swap T), hβ' (isFlip_swap T)⟩⟩
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 x
    exact (P.obj_essSurj x).imp fun _ => hoCat.nonempty_iso_of_isEquivalentObj
  · exact (FinBimodCat.exists_externalProduct M N T T').imp fun _ ⟨X⟩ => ⟨hχ X, hχ' X⟩

end TensorCat.LabelComparison
