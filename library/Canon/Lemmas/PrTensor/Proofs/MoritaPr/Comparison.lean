import Canon.BraidedDualizability.BrFus.Proofs.Closure.Existence
import Canon.Lemmas.TensorCat.TC.Comparison
import Canon.PrTensor.Presentation

/-!
# Any two presentations as braided tensor categories agree label by label

Let `P` and `P'` be presentations of two functors `A` and `A'` as the same symmetric monoidal
sub-4-category of the 4-category `BrTens` of braided tensor categories. In every dimension the
homotopy categories of `A` and `A'` are equivalent, and the equivalences carry the cells with a
label in `A` to the cells with the same label in `A'`. The same holds for presentations as the
3-category `Tens` of tensor categories.

## Main results

* `PrTensor.BrTensPresentation.exists_equivalence_obj`: objects and 1-morphisms, so braided tensor
  categories with the classes of central algebras between them.
* `PrTensor.BrTensPresentation.exists_equivalence_one`: 1-morphisms and 2-morphisms between two
  objects, so central algebras with the classes of centered bimodule categories between them.
* `PrTensor.BrTensPresentation.exists_equivalence_two`: 2-morphisms and 3-morphisms between two
  1-morphisms, so centered bimodule categories with the classes of the functors between them.
* `PrTensor.BrTensPresentation.exists_equivalence_three`: 3-morphisms and 4-morphisms between two
  2-morphisms, so centered bimodule functors with the transformations between them.
* `PrTensor.TensPresentation.exists_equivalence_obj`, `exists_equivalence_one` and
  `exists_equivalence_two`: the same for tensor categories.
-/

universe v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open FurtherTheory.FusionLoops.HigherCat renaming isCompleteNFoldSegal_homSpace → hom,
  isEquivalentObj_of_hoCat_iso → equivalent_of_iso

namespace TensorCat.LabelComparison

/-- Objects of complete fold Segal spaces that an equivalence of the homotopy categories carries to
one another are equivalent in the one exactly when they are in the other. -/
theorem isEquivalentObj_iff_of_equivalence {n : ℕ} {X Y : NUpleSimplicialSpace.{v} (n + 1)}
    (hX : IsCompleteNFoldSegal X) (hY : IsCompleteNFoldSegal Y) (e : hoCat X ≌ hoCat Y)
    {x x' : X.Obj} {y y' : Y.Obj} (φ : e.functor.obj (hoCat.mk x) ≅ hoCat.mk y)
    (φ' : e.functor.obj (hoCat.mk x') ≅ hoCat.mk y') :
    IsEquivalentObj X x x' ↔ IsEquivalentObj Y y y' :=
  ⟨fun h => equivalent_of_iso hY
      (φ.symm ≪≫ e.functor.mapIso (hoCat.nonempty_iso_of_isEquivalentObj h).some ≪≫ φ'),
    fun h => equivalent_of_iso hX
      (e.functor.preimageIso (φ ≪≫ (hoCat.nonempty_iso_of_isEquivalentObj h).some ≪≫ φ'.symm))⟩

end TensorCat.LabelComparison

namespace PrTensor

open TensorCat.LabelComparison

variable {k : Type u} [Field k]

/-- Arrows that correspond naturally through the span of a space of composition witnesses are
composites. -/
theorem isCompositeArrow_of_isNaturalSpan {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 2)}
    {x y z : X.Obj} {T : Type*} {S : T → T → Type*}
    {F : T → (X.homSpace x y).Obj × (X.homSpace y z).Obj × (X.homSpace x z).Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' → ((X.homSpace x y).homSpace (F τ).1 (F τ').1).Obj ×
      ((X.homSpace y z).homSpace (F τ).2.1 (F τ').2.1).Obj ×
      ((X.homSpace x z).homSpace (F τ).2.2 (F τ').2.2).Obj}
    (h : BrTensPresentation.IsNaturalSpan (X.compFirst x y z) (X.compSecond x y z)
      (X.compComposite x y z) F Fm) (τ : T) :
    IsCompositeArrow X (F τ).1 (F τ).2.1 (F τ).2.2 := by
  obtain ⟨t, _, _, _, h, -⟩ := h
  exact ⟨t τ, isEquivalentObj_of_isInvertibleArrow (h τ).1,
    isEquivalentObj_of_isInvertibleArrow (h τ).2.1, isEquivalentObj_of_isInvertibleArrow (h τ).2.2⟩

/-! ### Braided tensor categories -/

namespace BrTensPresentation

variable {S : SubBrTens k} {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}

section Composites

variable (P : BrTensPresentation S A)

/-- The 1-morphism of a composite of central algebras is a composite of their 1-morphisms. -/
theorem isCompositeArrow_one {X Y Z : S.Obj} {C : S.One X Y} {D : S.One Y Z} {E : S.One X Z}
    (c : CentralAlg.Composite C.1 D.1 E.1) :
    IsCompositeArrow (A.obj (1 : ℕ)) (P.one C) (P.one D) (P.one E) :=
  isCompositeArrow_of_isNaturalSpan (P.one_hcomp X Y Z) ⟨(C, D, E), c⟩

/-- The 2-morphism of a composite of centered bimodule categories is a composite of their
2-morphisms. -/
theorem isCompositeArrow_two {X Y : S.Obj} {C D E : S.One X Y} {M : S.Two C D} {N : S.Two D E}
    {Q : S.Two C E} (c : CenteredBimod.Composite M.1 N.1 Q.1) :
    IsCompositeArrow ((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)) (P.two M) (P.two N)
      (P.two Q) :=
  isCompositeArrow_of_isNaturalSpan (P.two_hcomp C D E) ⟨(M, N, Q), c⟩

/-- The 3-morphism of a composite of centered bimodule functors is a composite of their
3-morphisms. -/
theorem isCompositeArrow_three {X Y : S.Obj} {C D : S.One X Y} {M N Q : S.Two C D}
    (f : S.Three M N) (g : S.Three N Q) :
    IsCompositeArrow (((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).homSpace (P.one C) (P.one D))
      (P.three f) (P.three g) (P.three ⟨f.1 ≫ g.1, S.three_comp f.2 g.2⟩) := by
  obtain ⟨t, _, _, _, h, -⟩ := P.three_hcomp M N Q
  exact ⟨t (f, g), isEquivalentObj_of_isInvertibleArrow (h (f, g)).1,
    isEquivalentObj_of_isInvertibleArrow (h (f, g)).2.1,
    isEquivalentObj_of_isInvertibleArrow (h (f, g)).2.2⟩

end Composites

variable (P : BrTensPresentation S A) (P' : BrTensPresentation S A')

/-- Two presentations as a sub-4-category of `BrTens` have equivalent homotopy categories of
3-morphisms between the 2-morphisms of two centered bimodule categories. The equivalence carries the
3-morphism of every centered bimodule functor to the 3-morphism of the same functor, and the classes
of the 4-morphisms of every bimodule transformation to one another. -/
theorem exists_equivalence_three {X Y : S.Obj} {C D : S.One X Y} (M N : S.Two C D) :
    ∃ (e : hoCat ((((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).homSpace (P.one C)
          (P.one D)).homSpace (P.two M) (P.two N)) ≌
        hoCat ((((A'.obj (1 : ℕ)).homSpace (P'.obj X) (P'.obj Y)).homSpace (P'.one C)
          (P'.one D)).homSpace (P'.two M) (P'.two N)))
      (φ : ∀ f : S.Three M N, e.functor.obj (hoCat.mk (P.three f)) ≅ hoCat.mk (P'.three f)),
      ∀ {f g : S.Three M N} (η : f.1 ⟶ g.1),
        e.functor.map (hoCat.homMk (P.four η)) ≫ (φ g).hom =
          (φ f).hom ≫ hoCat.homMk (P'.four η) :=
  exists_equivalence (hom (hom (hom P.complete _ _) _ _) _ _)
    (hom (hom (hom P'.complete _ _) _ _) _ _)
    P.three P'.three P.four P'.four P.three_essSurj P'.three_essSurj P.four_surjective
    P'.four_surjective
    (fun η θ => ⟨fun h => congrArg (SSet.π₀.mk <| P'.four ·) (P.four_injective η θ h),
      fun h => congrArg (SSet.π₀.mk <| P.four ·) (P'.four_injective η θ h)⟩)
    (fun f => ⟨𝟙 f.1, P.four_id f, P'.four_id f⟩)
    fun η θ => ⟨η ≫ θ, P.four_comp η θ, P'.four_comp η θ⟩

/-- Two presentations as a sub-4-category of `BrTens` have equivalent homotopy categories of
2-morphisms between the 1-morphisms of two central algebras. The equivalence carries the 2-morphism
of every centered bimodule category to the 2-morphism of the same category, and the classes of the
3-morphisms of every centered bimodule functor to one another. -/
theorem exists_equivalence_two {X Y : S.Obj} (C D : S.One X Y) :
    ∃ (e : hoCat (((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).homSpace (P.one C) (P.one D)) ≌
        hoCat (((A'.obj (1 : ℕ)).homSpace (P'.obj X) (P'.obj Y)).homSpace (P'.one C) (P'.one D)))
      (φ : ∀ M : S.Two C D, e.functor.obj (hoCat.mk (P.two M)) ≅ hoCat.mk (P'.two M)),
      ∀ {M N : S.Two C D} (f : S.Three M N),
        e.functor.map (hoCat.homMk (P.three f)) ≫ (φ N).hom =
          (φ M).hom ≫ hoCat.homMk (P'.three f) :=
  exists_equivalence (hom (hom P.complete _ _) _ _) (hom (hom P'.complete _ _) _ _)
    P.two P'.two P.three P'.three P.two_essSurj P'.two_essSurj P.three_essSurj P'.three_essSurj
    (fun {M N} f g =>
      let ⟨e, φ, _⟩ := exists_equivalence_three P P' M N
      isEquivalentObj_iff_of_equivalence (hom (hom (hom P.complete _ _) _ _) _ _)
        (hom (hom (hom P'.complete _ _) _ _) _ _) e (φ f) (φ g))
    (fun M => ⟨⟨𝟙 M.1, S.three_id M.2⟩, P.three_id M, P'.three_id M⟩)
    fun f g => ⟨⟨f.1 ≫ g.1, S.three_comp f.2 g.2⟩,
      P.isCompositeArrow_three f g, P'.isCompositeArrow_three f g⟩

/-- Two presentations as a sub-4-category of `BrTens` have equivalent homotopy categories of
1-morphisms between the objects of two braided tensor categories. The equivalence carries the
1-morphism of every central algebra to the 1-morphism of the same algebra, and the classes of the
2-morphisms of every centered bimodule category to one another. -/
theorem exists_equivalence_one (X Y : S.Obj) :
    ∃ (e : hoCat ((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)) ≌
        hoCat ((A'.obj (1 : ℕ)).homSpace (P'.obj X) (P'.obj Y)))
      (φ : ∀ C : S.One X Y, e.functor.obj (hoCat.mk (P.one C)) ≅ hoCat.mk (P'.one C)),
      ∀ {C D : S.One X Y} (M : S.Two C D),
        e.functor.map (hoCat.homMk (P.two M)) ≫ (φ D).hom = (φ C).hom ≫ hoCat.homMk (P'.two M) :=
  exists_equivalence (hom P.complete _ _) (hom P'.complete _ _)
    P.one P'.one P.two P'.two P.one_essSurj P'.one_essSurj P.two_essSurj P'.two_essSurj
    (fun {C D} M N =>
      let ⟨e, φ, _⟩ := exists_equivalence_two P P' C D
      isEquivalentObj_iff_of_equivalence (hom (hom P.complete _ _) _ _)
        (hom (hom P'.complete _ _) _ _) e (φ M) (φ N))
    (fun C => ⟨⟨CenteredBimod.regular C.1, S.two_regular C.2⟩, P.two_regular C, P'.two_regular C⟩)
    fun M N =>
      let ⟨Q, hQ, ⟨c⟩⟩ := BraidedDualizability.Closure.exists_two_composite S M.1 N.1 M.2 N.2
      ⟨⟨Q, hQ⟩, P.isCompositeArrow_two c, P'.isCompositeArrow_two c⟩

/-- Two presentations as a sub-4-category of `BrTens` have equivalent homotopy categories of
objects. The equivalence carries the object of every braided tensor category to the object of the
same category, and the classes of the 1-morphisms of every central algebra to one another. -/
theorem exists_equivalence_obj :
    ∃ (e : hoCat (A.obj (1 : ℕ)) ≌ hoCat (A'.obj (1 : ℕ)))
      (φ : ∀ X, e.functor.obj (hoCat.mk (P.obj X)) ≅ hoCat.mk (P'.obj X)),
      ∀ {X Y : S.Obj} (C : S.One X Y),
        e.functor.map (hoCat.homMk (P.one C)) ≫ (φ Y).hom = (φ X).hom ≫ hoCat.homMk (P'.one C) :=
  exists_equivalence P.complete P'.complete
    P.obj P'.obj P.one P'.one P.obj_essSurj P'.obj_essSurj P.one_essSurj P'.one_essSurj
    (fun {X Y} C D =>
      let ⟨e, φ, _⟩ := exists_equivalence_one P P' X Y
      isEquivalentObj_iff_of_equivalence (hom P.complete _ _) (hom P'.complete _ _) e (φ C) (φ D))
    (fun X => ⟨⟨CentralAlg.regular X.1, S.one_regular X.2⟩, P.one_regular X, P'.one_regular X⟩)
    fun C D =>
      let ⟨E, hE, ⟨c⟩⟩ := BraidedDualizability.Closure.exists_one_composite S C.1 D.1 C.2 D.2
      ⟨⟨E, hE⟩, P.isCompositeArrow_one c, P'.isCompositeArrow_one c⟩

end BrTensPresentation

/-! ### Tensor categories -/

namespace TensPresentation

variable {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}

section Composites

variable (P : TensPresentation k A)

/-- The 1-morphism of a composite of bimodule categories is a composite of their 1-morphisms. -/
theorem isCompositeArrow_one {B C D : TensCat k} {M : BimodCatB B C} {N : BimodCatB C D}
    {Q : BimodCatB B D} (c : BimodCatB.Composite M N Q) :
    IsCompositeArrow (A.obj (1 : ℕ)) (P.one M) (P.one N) (P.one Q) :=
  isCompositeArrow_of_isNaturalSpan (P.one_hcomp B C D) ⟨(M, N, Q), c⟩

/-- The 2-morphism of a composite of bimodule functors is a composite of their 2-morphisms. -/
theorem isCompositeArrow_two {C D : TensCat k} {M N Q : BimodCatB C D} (f : M ⟶ N) (g : N ⟶ Q) :
    IsCompositeArrow ((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj D)) (P.two f) (P.two g)
      (P.two (f ≫ g)) := by
  obtain ⟨t, _, _, _, h, -⟩ := P.two_hcomp M N Q
  exact ⟨t (f, g), isEquivalentObj_of_isInvertibleArrow (h (f, g)).1,
    isEquivalentObj_of_isInvertibleArrow (h (f, g)).2.1,
    isEquivalentObj_of_isInvertibleArrow (h (f, g)).2.2⟩

end Composites

variable (P : TensPresentation k A) (P' : TensPresentation k A')

/-- Two presentations as the 3-category `Tens` have equivalent homotopy categories of 2-morphisms
between the 1-morphisms of two bimodule categories. The equivalence carries the 2-morphism of every
bimodule functor to the 2-morphism of the same functor, and the classes of the 3-morphisms of every
bimodule transformation to one another. -/
theorem exists_equivalence_two {C D : TensCat k} (M N : BimodCatB C D) :
    ∃ (e : hoCat (((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj D)).homSpace (P.one M) (P.one N)) ≌
        hoCat (((A'.obj (1 : ℕ)).homSpace (P'.obj C) (P'.obj D)).homSpace (P'.one M) (P'.one N)))
      (φ : ∀ f : M ⟶ N, e.functor.obj (hoCat.mk (P.two f)) ≅ hoCat.mk (P'.two f)),
      ∀ {f g : M ⟶ N} (η : f ⟶ g),
        e.functor.map (hoCat.homMk (P.three η)) ≫ (φ g).hom =
          (φ f).hom ≫ hoCat.homMk (P'.three η) :=
  exists_equivalence (hom (hom P.complete _ _) _ _) (hom (hom P'.complete _ _) _ _)
    P.two P'.two P.three P'.three P.two_essSurj P'.two_essSurj P.three_surjective
    P'.three_surjective
    (fun η θ => ⟨fun h => congrArg (SSet.π₀.mk <| P'.three ·) (P.three_injective η θ h),
      fun h => congrArg (SSet.π₀.mk <| P.three ·) (P'.three_injective η θ h)⟩)
    (fun f => ⟨𝟙 f, P.three_id f, P'.three_id f⟩)
    fun η θ => ⟨η ≫ θ, P.three_comp η θ, P'.three_comp η θ⟩

/-- Two presentations as the 3-category `Tens` have equivalent homotopy categories of 1-morphisms
between the objects of two tensor categories. The equivalence carries the 1-morphism of every
bimodule category to the 1-morphism of the same category, and the classes of the 2-morphisms of
every bimodule functor to one another. -/
theorem exists_equivalence_one (C D : TensCat k) :
    ∃ (e : hoCat ((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj D)) ≌
        hoCat ((A'.obj (1 : ℕ)).homSpace (P'.obj C) (P'.obj D)))
      (φ : ∀ M : BimodCatB C D, e.functor.obj (hoCat.mk (P.one M)) ≅ hoCat.mk (P'.one M)),
      ∀ {M N : BimodCatB C D} (f : M ⟶ N),
        e.functor.map (hoCat.homMk (P.two f)) ≫ (φ N).hom = (φ M).hom ≫ hoCat.homMk (P'.two f) :=
  exists_equivalence (hom P.complete _ _) (hom P'.complete _ _)
    P.one P'.one P.two P'.two P.one_essSurj P'.one_essSurj P.two_essSurj P'.two_essSurj
    (fun {M N} f g =>
      let ⟨e, φ, _⟩ := exists_equivalence_two P P' M N
      isEquivalentObj_iff_of_equivalence (hom (hom P.complete _ _) _ _)
        (hom (hom P'.complete _ _) _ _) e (φ f) (φ g))
    (fun M => ⟨𝟙 M, P.two_id M, P'.two_id M⟩)
    fun f g => ⟨f ≫ g, P.isCompositeArrow_two f g, P'.isCompositeArrow_two f g⟩

/-- Two presentations as the 3-category `Tens` have equivalent homotopy categories of objects. The
equivalence carries the object of every tensor category to the object of the same category, and the
classes of the 1-morphisms of every bimodule category to one another. -/
theorem exists_equivalence_obj :
    ∃ (e : hoCat (A.obj (1 : ℕ)) ≌ hoCat (A'.obj (1 : ℕ)))
      (φ : ∀ C, e.functor.obj (hoCat.mk (P.obj C)) ≅ hoCat.mk (P'.obj C)),
      ∀ {C D : TensCat k} (M : BimodCatB C D),
        e.functor.map (hoCat.homMk (P.one M)) ≫ (φ D).hom = (φ C).hom ≫ hoCat.homMk (P'.one M) :=
  exists_equivalence P.complete P'.complete
    P.obj P'.obj P.one P'.one P.obj_essSurj P'.obj_essSurj P.one_essSurj P'.one_essSurj
    (fun {C D} M N =>
      let ⟨e, φ, _⟩ := exists_equivalence_one P P' C D
      isEquivalentObj_iff_of_equivalence (hom P.complete _ _) (hom P'.complete _ _) e (φ M) (φ N))
    (fun C => ⟨BimodCatB.regular C, P.one_regular C, P'.one_regular C⟩)
    fun M N =>
      let ⟨Q, ⟨c⟩⟩ := BraidedDualizability.exists_bimodComposite M N
      ⟨Q, P.isCompositeArrow_one c, P'.isCompositeArrow_one c⟩

end TensPresentation

end PrTensor
