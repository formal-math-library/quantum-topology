import Canon.Lemmas.PrTensor.InducedFunctorExistence
import Canon.Lemmas.PrTensor.Proofs.MoritaPr.Comparison
import Canon.Lemmas.TensorCat.TC.ComparisonComposition

/-!
# Composition agrees for any two presentations as braided tensor categories

Let `P` and `P'` be presentations of two functors `A` and `A'` as the same symmetric monoidal
sub-4-category of the 4-category `BrTens` of braided tensor categories. The equivalences between the
homotopy categories of `A` and `A'` that carry the cells with a label in `A` to those with the same
label in `A'` commute with composition: with that of 1- and 2-morphisms along objects, with that of
2- and 3-morphisms along 1-morphisms and with that of 3- and 4-morphisms along 2-morphisms. The same
holds for presentations as the 3-category `Tens` of tensor categories.

## Main results

* `PrTensor.BrTensPresentation.exists_equivalence_composition`: composition along objects.
* `PrTensor.BrTensPresentation.exists_equivalence_composition_two`: composition along 1-morphisms.
* `PrTensor.BrTensPresentation.exists_equivalence_composition_three`: composition along
  2-morphisms.
* `PrTensor.TensPresentation.exists_equivalence_composition` and
  `PrTensor.TensPresentation.exists_equivalence_composition_two`: the same for tensor categories.
-/

universe v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open FurtherTheory.FusionLoops.HigherCat renaming isCompleteNFoldSegal_homSpace → hom

namespace PrTensor

open TensorCat.LabelComparison

variable {k : Type u} [Field k]

/-! ### Braided tensor categories -/

namespace BrTensPresentation

variable {S : SubBrTens k} {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  (P : BrTensPresentation S A) (P' : BrTensPresentation S A')

/-- **Composition along objects** is the same for any two presentations as a sub-4-category of
`BrTens`. The homotopy categories of 1-morphisms between the objects of braided tensor categories
are equivalent, by equivalences that carry the 1-morphism of every central algebra and the
2-morphism of every centered bimodule category to those with the same label, and that commute with
composition along objects. -/
theorem exists_equivalence_composition :
    ∃ (E : ∀ X Y, hoCat ((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)) ≌
        hoCat ((A'.obj (1 : ℕ)).homSpace (P'.obj X) (P'.obj Y)))
      (e : ∀ {X Y} (C : S.One X Y),
        (E X Y).functor.obj (hoCat.mk (P.one C)) ≅ hoCat.mk (P'.one C)),
      (∀ {X Y} {C D : S.One X Y} (M : S.Two C D),
        (E X Y).functor.map (hoCat.homMk (P.two M)) ≫ (e D).hom =
          (e C).hom ≫ hoCat.homMk (P'.two M)) ∧
      ∀ X Y Z, CommutesWithComposition (E X Y).functor (E Y Z).functor (E X Z).functor := by
  choose E e he using exists_equivalence_one P P'
  refine ⟨E, fun {X Y} => e X Y, fun {X Y _ _} => he X Y, fun X Y Z => ?_⟩
  have := isEquivalence_sides P.complete (P.obj X) (P.obj Y) (P.obj Z)
  have := isEquivalence_sides P'.complete (P'.obj X) (P'.obj Y) (P'.obj Z)
  refine exists_equivalence_of_isNaturalComposite (hom P.complete _ _) (hom P.complete _ _)
    (P.one_hcomp X Y Z) (P'.one_hcomp X Y Z) (fun a b => ?_) (fun {τ τ'} a b => ?_)
    (E X Y) (E Y Z) (E X Z).functor
    (fun τ => e X Y τ.1.1) (fun τ => e Y Z τ.1.2.1) (fun τ => e X Z τ.1.2.2)
    (fun s => he X Y s.1.1) (fun s => he Y Z s.1.2.1) (fun s => he X Z s.1.2.2)
  · obtain ⟨C, hC⟩ := P.one_essSurj a
    obtain ⟨D, hD⟩ := P.one_essSurj b
    obtain ⟨E, hE, ⟨c⟩⟩ :=
      BraidedDualizability.Closure.exists_one_composite S C.1 D.1 C.2 D.2
    exact ⟨⟨(C, D, ⟨E, hE⟩), c⟩, hC, hD⟩
  · obtain ⟨M, hM⟩ := P.two_essSurj a
    obtain ⟨N, hN⟩ := P.two_essSurj b
    obtain ⟨Q, hQ, ⟨c⟩⟩ :=
      BraidedDualizability.Closure.exists_two_hcomposite S τ.2 τ'.2 M.1 N.1 M.2 N.2
    exact ⟨⟨(M, N, ⟨Q, hQ⟩), c⟩, hM, hN⟩

/-- **Composition along 1-morphisms** is the same for any two presentations as a sub-4-category of
`BrTens`. The homotopy categories of 2-morphisms between the 1-morphisms of central algebras are
equivalent, by equivalences that carry the 2-morphism of every centered bimodule category and the
3-morphism of every centered bimodule functor to those with the same label, and that commute with
composition along 1-morphisms. -/
theorem exists_equivalence_composition_two (X Y : S.Obj) :
    ∃ (E : ∀ C D : S.One X Y,
        hoCat (((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).homSpace (P.one C) (P.one D)) ≌
        hoCat (((A'.obj (1 : ℕ)).homSpace (P'.obj X) (P'.obj Y)).homSpace (P'.one C) (P'.one D)))
      (e : ∀ {C D : S.One X Y} (M : S.Two C D),
        (E C D).functor.obj (hoCat.mk (P.two M)) ≅ hoCat.mk (P'.two M)),
      (∀ {C D : S.One X Y} {M N : S.Two C D} (f : S.Three M N),
        (E C D).functor.map (hoCat.homMk (P.three f)) ≫ (e N).hom =
          (e M).hom ≫ hoCat.homMk (P'.three f)) ∧
      ∀ C D F, CommutesWithComposition (E C D).functor (E D F).functor (E C F).functor := by
  choose E e he using exists_equivalence_two P P' (X := X) (Y := Y)
  refine ⟨E, fun {C D} => e C D, fun {C D _ _} => he C D, fun C D F => ?_⟩
  have := isEquivalence_sides (hom P.complete _ _) (P.one C) (P.one D) (P.one F)
  have := isEquivalence_sides (hom P'.complete _ _) (P'.one C) (P'.one D) (P'.one F)
  refine exists_equivalence_of_isNaturalComposite (hom (hom P.complete _ _) _ _)
    (hom (hom P.complete _ _) _ _) (P.two_hcomp C D F) (P'.two_hcomp C D F) (fun a b => ?_)
    (fun {τ τ'} a b => ?_) (E C D) (E D F) (E C F).functor
    (fun τ => e C D τ.1.1) (fun τ => e D F τ.1.2.1) (fun τ => e C F τ.1.2.2)
    (fun s => he C D s.1.1) (fun s => he D F s.1.2.1) (fun s => he C F s.1.2.2)
  · obtain ⟨M, hM⟩ := P.two_essSurj a
    obtain ⟨N, hN⟩ := P.two_essSurj b
    obtain ⟨Q, hQ, ⟨c⟩⟩ := BraidedDualizability.Closure.exists_two_composite S M.1 N.1 M.2 N.2
    exact ⟨⟨(M, N, ⟨Q, hQ⟩), c⟩, hM, hN⟩
  · obtain ⟨f, hf⟩ := P.three_essSurj a
    obtain ⟨g, hg⟩ := P.three_essSurj b
    obtain ⟨h, hh⟩ := PrTensorLemmas.exists_isInducedFunctor τ.2 τ'.2 f.1 g.1
    exact ⟨⟨(f, g, ⟨h, S.three_induced τ.2 τ'.2 hh f.2 g.2⟩), hh⟩, hf, hg⟩

/-- **Composition along 2-morphisms** is the same for any two presentations as a sub-4-category of
`BrTens`. The homotopy categories of 3-morphisms between the 2-morphisms of centered bimodule
categories are equivalent, by equivalences that carry the 3-morphism of every centered bimodule
functor and the 4-morphism of every bimodule transformation to those with the same label, and that
commute with composition along 2-morphisms. -/
theorem exists_equivalence_composition_three {X Y : S.Obj} (C D : S.One X Y) :
    ∃ (E : ∀ M N : S.Two C D,
        hoCat ((((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).homSpace (P.one C)
          (P.one D)).homSpace (P.two M) (P.two N)) ≌
        hoCat ((((A'.obj (1 : ℕ)).homSpace (P'.obj X) (P'.obj Y)).homSpace (P'.one C)
          (P'.one D)).homSpace (P'.two M) (P'.two N)))
      (e : ∀ {M N : S.Two C D} (f : S.Three M N),
        (E M N).functor.obj (hoCat.mk (P.three f)) ≅ hoCat.mk (P'.three f)),
      (∀ {M N : S.Two C D} {f g : S.Three M N} (η : f.1 ⟶ g.1),
        (E M N).functor.map (hoCat.homMk (P.four η)) ≫ (e g).hom =
          (e f).hom ≫ hoCat.homMk (P'.four η)) ∧
      ∀ M N Q, CommutesWithComposition (E M N).functor (E N Q).functor (E M Q).functor := by
  choose E e he using exists_equivalence_three P P' (C := C) (D := D)
  refine ⟨E, fun {M N} => e M N, fun {M N _ _} => he M N, fun M N Q => ?_⟩
  have := isEquivalence_sides (hom (hom P.complete _ _) _ _) (P.two M) (P.two N) (P.two Q)
  have := isEquivalence_sides (hom (hom P'.complete _ _) _ _) (P'.two M) (P'.two N) (P'.two Q)
  refine exists_equivalence_of_isNaturalComposite (hom (hom (hom P.complete _ _) _ _) _ _)
    (hom (hom (hom P.complete _ _) _ _) _ _) (P.three_hcomp M N Q) (P'.three_hcomp M N Q)
    (fun a b => ?_) (fun {τ τ'} a b => ?_) (E M N) (E N Q) (E M Q).functor
    (fun τ => e M N τ.1) (fun τ => e N Q τ.2)
    (fun τ => e M Q ⟨τ.1.1 ≫ τ.2.1, S.three_comp τ.1.2 τ.2.2⟩)
    (fun s => he M N s.1) (fun s => he N Q s.2) (fun s => he M Q _)
  · obtain ⟨f, hf⟩ := P.three_essSurj a
    obtain ⟨g, hg⟩ := P.three_essSurj b
    exact ⟨(f, g), hf, hg⟩
  · obtain ⟨η, hη⟩ := P.four_surjective a
    obtain ⟨θ, hθ⟩ := P.four_surjective b
    exact ⟨(η, θ), hη, hθ⟩

end BrTensPresentation

/-! ### Tensor categories -/

namespace TensPresentation

variable {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3} (P : TensPresentation k A)
  (P' : TensPresentation k A')

/-- **Composition along objects** is the same for any two presentations as the 3-category `Tens`.
The homotopy categories of 1-morphisms between the objects of tensor categories are equivalent, by
equivalences that carry the 1-morphism of every bimodule category and the 2-morphism of every
bimodule functor to those with the same label, and that commute with composition along objects. -/
theorem exists_equivalence_composition :
    ∃ (E : ∀ C D, hoCat ((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj D)) ≌
        hoCat ((A'.obj (1 : ℕ)).homSpace (P'.obj C) (P'.obj D)))
      (e : ∀ {C D} (M : BimodCatB C D),
        (E C D).functor.obj (hoCat.mk (P.one M)) ≅ hoCat.mk (P'.one M)),
      (∀ {C D} {M N : BimodCatB C D} (f : M ⟶ N),
        (E C D).functor.map (hoCat.homMk (P.two f)) ≫ (e N).hom =
          (e M).hom ≫ hoCat.homMk (P'.two f)) ∧
      ∀ B C D, CommutesWithComposition (E B C).functor (E C D).functor (E B D).functor := by
  choose E e he using exists_equivalence_one P P'
  refine ⟨E, fun {C D} => e C D, fun {C D _ _} => he C D, fun B C D => ?_⟩
  have := isEquivalence_sides P.complete (P.obj B) (P.obj C) (P.obj D)
  have := isEquivalence_sides P'.complete (P'.obj B) (P'.obj C) (P'.obj D)
  refine exists_equivalence_of_isNaturalComposite (hom P.complete _ _) (hom P.complete _ _)
    (P.one_hcomp B C D) (P'.one_hcomp B C D) (fun a b => ?_) (fun {τ τ'} a b => ?_)
    (E B C) (E C D) (E B D).functor
    (fun τ => e B C τ.1.1) (fun τ => e C D τ.1.2.1) (fun τ => e B D τ.1.2.2)
    (fun s => he B C s.1.1) (fun s => he C D s.1.2.1) (fun s => he B D s.1.2.2)
  · obtain ⟨M, hM⟩ := P.one_essSurj a
    obtain ⟨N, hN⟩ := P.one_essSurj b
    obtain ⟨Q, ⟨c⟩⟩ := BraidedDualizability.exists_bimodComposite M N
    exact ⟨⟨(M, N, Q), c⟩, hM, hN⟩
  · obtain ⟨f, hf⟩ := P.two_essSurj a
    obtain ⟨g, hg⟩ := P.two_essSurj b
    obtain ⟨h, hh⟩ := PrTensorLemmas.exists_bimodCatHom_isInducedFunctor τ.2 τ'.2 f g
    exact ⟨⟨(f, g, h), hh⟩, hf, hg⟩

/-- **Composition along 1-morphisms** is the same for any two presentations as the 3-category
`Tens`. The homotopy categories of 2-morphisms between the 1-morphisms of bimodule categories are
equivalent, by equivalences that carry the 2-morphism of every bimodule functor and the 3-morphism
of every bimodule transformation to those with the same label, and that commute with composition
along 1-morphisms. -/
theorem exists_equivalence_composition_two (C D : TensCat k) :
    ∃ (E : ∀ M N : BimodCatB C D,
        hoCat (((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj D)).homSpace (P.one M) (P.one N)) ≌
        hoCat (((A'.obj (1 : ℕ)).homSpace (P'.obj C) (P'.obj D)).homSpace (P'.one M) (P'.one N)))
      (e : ∀ {M N : BimodCatB C D} (f : M ⟶ N),
        (E M N).functor.obj (hoCat.mk (P.two f)) ≅ hoCat.mk (P'.two f)),
      (∀ {M N : BimodCatB C D} {f g : M ⟶ N} (η : f ⟶ g),
        (E M N).functor.map (hoCat.homMk (P.three η)) ≫ (e g).hom =
          (e f).hom ≫ hoCat.homMk (P'.three η)) ∧
      ∀ M N Q, CommutesWithComposition (E M N).functor (E N Q).functor (E M Q).functor := by
  choose E e he using exists_equivalence_two P P' (C := C) (D := D)
  refine ⟨E, fun {M N} => e M N, fun {M N _ _} => he M N, fun M N Q => ?_⟩
  have := isEquivalence_sides (hom P.complete _ _) (P.one M) (P.one N) (P.one Q)
  have := isEquivalence_sides (hom P'.complete _ _) (P'.one M) (P'.one N) (P'.one Q)
  refine exists_equivalence_of_isNaturalComposite (hom (hom P.complete _ _) _ _)
    (hom (hom P.complete _ _) _ _) (P.two_hcomp M N Q) (P'.two_hcomp M N Q) (fun a b => ?_)
    (fun {τ τ'} a b => ?_) (E M N) (E N Q) (E M Q).functor
    (fun τ => e M N τ.1) (fun τ => e N Q τ.2) (fun τ => e M Q (τ.1 ≫ τ.2))
    (fun s => he M N s.1) (fun s => he N Q s.2) (fun s => he M Q _)
  · obtain ⟨f, hf⟩ := P.two_essSurj a
    obtain ⟨g, hg⟩ := P.two_essSurj b
    exact ⟨(f, g), hf, hg⟩
  · obtain ⟨η, hη⟩ := P.three_surjective a
    obtain ⟨θ, hθ⟩ := P.three_surjective b
    exact ⟨(η, θ), hη, hθ⟩

end TensPresentation

end PrTensor
