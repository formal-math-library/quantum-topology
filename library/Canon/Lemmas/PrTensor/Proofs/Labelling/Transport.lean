import Canon.Lemmas.PrTensor.Proofs.Labelling.Invariance
import Canon.Lemmas.PrTensor.Proofs.MoritaPr.Unique
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Descend.Map
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Descend.Tens
import Canon.PrTensor.Presentation.Proofs.Transport.Lifts

/-!
# Presentations along levelwise equivalences

Along a levelwise trivial fibration the labels of all cells lift one after the other, and the lifts
label the cells of the source.  So presentations as a sub-4-category of `BrTens`, and as the
3-category of tensor categories, go along levelwise equivalences of functors on Segal's category
with Kan levels, also between universes.

## Main results

* `BraidedDualizability.Transport.nonempty_brTensPresentation_of_isLevelwiseEquivalent`
* `BraidedDualizability.Transport.nonempty_tensPresentation_of_isLevelwiseEquivalent`
-/

universe u v v'

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open BraidedDualizability.BrTensModel.Small (UTrans)
open BraidedDualizability.BrTensModel.Small.UTrans (IsMap)
open ComparisonTheorems.TCPresentation (ofHom)

namespace BraidedDualizability.Transport

variable {k : Type u} [Field k]

section BrTens

variable {S : SubBrTens k} {A B : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}

/-- Labels by a sub-4-category of `BrTens` lift along a levelwise trivial fibration from a symmetric
monoidal complete 4-fold Segal space. -/
theorem exists_carries_of_fibration (b : A ⟶ B) (hb : ∀ m, IsLevelTrivialFibration (b.app m))
    (hA : IsSymmetricMonoidalComplete A) (P : BrTensLabels S B) :
    ∃ Q : BrTensLabels S A, (ofHom (b.app (1 : ℕ))).Carries Q P := by
  have t := hb (1 : ℕ)
  obtain ⟨obj, hobj⟩ : ∃ o : S.Obj → (A.obj (1 : ℕ)).Obj,
      ∀ X, objMap (b.app (1 : ℕ)) (o X) = P.obj X :=
    ⟨fun _ => _, fun X => (t.exists_objMap_eq (P.obj X)).choose_spec⟩
  obtain ⟨one, hone⟩ : ∃ o : ∀ {X Y : S.Obj}, S.One X Y →
      Obj (n := 2 + 1) ((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)),
      ∀ {X Y : S.Obj} (C : S.One X Y),
        objMap (m := 2 + 1) (homSpaceMapOfEq (b.app (1 : ℕ)) (hobj X) (hobj Y)) (o C) = P.one C :=
    ⟨fun {_ _} _ => _, fun {X Y} C =>
      ((t.homSpaceMapOfEq (hobj X) (hobj Y)).exists_objMap_eq (P.one C)).choose_spec⟩
  obtain ⟨two, htwo⟩ : ∃ o : ∀ {X Y : S.Obj} {C D : S.One X Y}, S.Two C D →
      Obj (n := 1 + 1) (((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace (one C) (one D)),
      ∀ {X Y : S.Obj} {C D : S.One X Y} (M : S.Two C D), objMap (m := 1 + 1) (homSpaceMapOfEq
        (homSpaceMapOfEq (b.app (1 : ℕ)) (hobj X) (hobj Y)) (hone C) (hone D)) (o M) = P.two M :=
    ⟨fun {_ _ _ _} _ => _, fun {X Y C D} M =>
      (((t.homSpaceMapOfEq (hobj X) (hobj Y)).homSpaceMapOfEq
        (hone C) (hone D)).exists_objMap_eq (P.two M)).choose_spec⟩
  obtain ⟨three, hthree⟩ : ∃ o : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D},
      S.Three M N → Obj (n := 0 + 1) ((((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace
        (one C) (one D)).homSpace (two M) (two N)),
      ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (F : S.Three M N),
        objMap (m := 0 + 1) (homSpaceMapOfEq (homSpaceMapOfEq (homSpaceMapOfEq
          (b.app (1 : ℕ)) (hobj X) (hobj Y)) (hone C) (hone D)) (htwo M) (htwo N)) (o F) =
            P.three F :=
    ⟨fun {_ _ _ _ _ _} _ => _, fun {X Y C D M N} F => ((((t.homSpaceMapOfEq _ _).homSpaceMapOfEq
      _ _).homSpaceMapOfEq _ _).exists_objMap_eq (P.three F)).choose_spec⟩
  obtain ⟨four, hfour⟩ : ∃ o : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}
      {F G : S.Three M N}, (F.1 ⟶ G.1) →
      (((((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace
        (two M) (two N)).homSpace (three F) (three G)).Obj,
      ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {F G : S.Three M N} (η : F.1 ⟶ G.1),
        objMap (homSpaceMapOfEq (homSpaceMapOfEq (homSpaceMapOfEq (homSpaceMapOfEq
          (b.app (1 : ℕ)) (hobj X) (hobj Y)) (hone C) (hone D)) (htwo M) (htwo N))
          (hthree F) (hthree G)) (o η) = P.four η :=
    ⟨fun {_ _ _ _ _ _ _ _} _ => _, fun {X Y C D M N F G} η =>
      (((((t.homSpaceMapOfEq _ _).homSpaceMapOfEq _ _).homSpaceMapOfEq _ _).homSpaceMapOfEq
        (hthree F) (hthree G)).exists_objMap_eq (P.four η)).choose_spec⟩
  have h₁ := fun X Y : S.Obj => IsMap.homSpace (T := ofHom (b.app (1 : ℕ))) (fun _ _ _ => rfl)
    (hobj X) (hobj Y) (hobj X) (hobj Y)
  have hone' := fun {X Y : S.Obj} (C : S.One X Y) => ((h₁ X Y).obj_eq (one C)).trans (hone C)
  have h₂ := fun {X Y : S.Obj} (C D : S.One X Y) =>
    (h₁ X Y).homSpace (hone' C) (hone' D) (hone C) (hone D)
  have htwo' := fun {X Y : S.Obj} {C D : S.One X Y} (M : S.Two C D) =>
    ((h₂ C D).obj_eq (two M)).trans (htwo M)
  have h₃ := fun {X Y : S.Obj} {C D : S.One X Y} (M N : S.Two C D) =>
    (h₂ C D).homSpace (htwo' M) (htwo' N) (htwo M) (htwo N)
  have hthree' := fun {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (F : S.Three M N) =>
    ((h₃ M N).obj_eq (three F)).trans (hthree F)
  have hfour' := fun {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {F G : S.Three M N}
    (η : F.1 ⟶ G.1) => (((h₃ M N).homSpace (hthree' F) (hthree' G) (hthree F)
      (hthree G)).obj_eq (four η)).trans (hfour η)
  have h : BrTensPresentation.IsLabelling S A obj @one @two @three @four :=
    (brTensLabelsOfLifts b hb hA P hobj @hone @htwo @hthree @hfour).isLabelling
  exact ⟨h.labels, hobj, hone', htwo', hthree', hfour'⟩

/-- Labels by a sub-4-category of `BrTens` go along equivalences of cells. -/
theorem goesAlongCells_brTensLabels (S : SubBrTens k) :
    GoesAlongCells (fun A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4 => Nonempty (BrTensLabels S A))
      (fun A : SegalGamma ⥤ NUpleSimplicialSpace.{v'} 4 => Nonempty (BrTensLabels S A)) :=
  fun U hU hB hT ⟨P⟩ => ⟨(UTrans.exists_carries U hU hB hT P).choose⟩

/-- Labels by a sub-4-category of `BrTens` go along levelwise equivalences to functors on Segal's
category with Kan levels, whatever the universes of the spaces. -/
theorem nonempty_brTensLabels_of_isLevelwiseEquivalent {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{v'} 4} (h : IsLevelwiseEquivalent A B)
    (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K)) (P : Nonempty (BrTensLabels S B)) :
    Nonempty (BrTensLabels S A) :=
  GoesAlongCells.of_isLevelwiseEquivalent (goesAlongCells_brTensLabels.{u, v', max v v'} S)
    (goesAlongCells_brTensLabels S) (goesAlongCells_brTensLabels S)
    (fun b hb hA ⟨P⟩ => ⟨(exists_carries_of_fibration b hb hA P).choose⟩) h kA
    ⟨P.some.symmetricMonoidal, P.some.complete_values⟩ P

/-- A functor levelwise equivalent to a part of `BrTens` is that part. -/
theorem isPartOfBrTens_of_isLevelwiseEquivalent {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{v'} 4} (h : IsLevelwiseEquivalent A B)
    (hB : IsPartOfBrTens S B) : IsPartOfBrTens S A :=
  let ⟨C, C', P, P', F, hC, hF, hB⟩ := isPartOfBrTens_iff.1 hB
  isPartOfBrTens_iff.2 ⟨C, C', P, P', F, hC, hF, h.trans hB⟩

/-- A functor on Segal's category with Kan levels that is levelwise equivalent to one presented as a
sub-4-category of `BrTens` is presented so too, whatever the universes of their spaces. -/
theorem nonempty_brTensPresentation_of_isLevelwiseEquivalent
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {B : SegalGamma ⥤ NUpleSimplicialSpace.{v'} 4}
    (h : IsLevelwiseEquivalent A B) (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K))
    (P : Nonempty (BrTensPresentation S B)) : Nonempty (BrTensPresentation S A) :=
  let ⟨P⟩ := P
  let ⟨Q⟩ := nonempty_brTensLabels_of_isLevelwiseEquivalent h kA ⟨P.toBrTensLabels⟩
  ⟨Q.presentation (isPartOfBrTens_of_isLevelwiseEquivalent h P.isPart)⟩

end BrTens

section Tens

/-- Labels by the 3-category of tensor categories lift along a levelwise trivial fibration from a
symmetric monoidal complete 3-fold Segal space. -/
theorem nonempty_tensLabels_of_fibration {A B : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
    (b : A ⟶ B) (hb : ∀ m, IsLevelTrivialFibration (b.app m)) (hA : IsSymmetricMonoidalComplete A)
    (P : TensLabels k B) : Nonempty (TensLabels k A) := by
  have t := hb (1 : ℕ)
  obtain ⟨obj, hobj⟩ : ∃ o : TensCat k → (A.obj (1 : ℕ)).Obj,
      ∀ C, objMap (b.app (1 : ℕ)) (o C) = P.obj C :=
    ⟨fun _ => _, fun C => (t.exists_objMap_eq (P.obj C)).choose_spec⟩
  obtain ⟨one, hone⟩ : ∃ o : ∀ {C D : TensCat k}, BimodCatB C D →
      Obj (n := 1 + 1) ((A.obj (1 : ℕ)).homSpace (obj C) (obj D)),
      ∀ {C D : TensCat k} (M : BimodCatB C D),
        objMap (m := 1 + 1) (homSpaceMapOfEq (b.app (1 : ℕ)) (hobj C) (hobj D)) (o M) = P.one M :=
    ⟨fun {_ _} _ => _, fun {C D} M =>
      ((t.homSpaceMapOfEq (hobj C) (hobj D)).exists_objMap_eq (P.one M)).choose_spec⟩
  obtain ⟨two, htwo⟩ : ∃ o : ∀ {C D : TensCat k} {M N : BimodCatB C D}, (M ⟶ N) →
      Obj (n := 0 + 1) (((A.obj (1 : ℕ)).homSpace (obj C) (obj D)).homSpace (one M) (one N)),
      ∀ {C D : TensCat k} {M N : BimodCatB C D} (f : M ⟶ N), objMap (m := 0 + 1) (homSpaceMapOfEq
        (homSpaceMapOfEq (b.app (1 : ℕ)) (hobj C) (hobj D)) (hone M) (hone N)) (o f) = P.two f :=
    ⟨fun {_ _ _ _} _ => _, fun {C D M N} f =>
      (((t.homSpaceMapOfEq (hobj C) (hobj D)).homSpaceMapOfEq
        (hone M) (hone N)).exists_objMap_eq (P.two f)).choose_spec⟩
  obtain ⟨three, hthree⟩ : ∃ o : ∀ {C D : TensCat k} {M N : BimodCatB C D} {f g : M ⟶ N},
      (f ⟶ g) → ((((A.obj (1 : ℕ)).homSpace (obj C) (obj D)).homSpace (one M) (one N)).homSpace
        (two f) (two g)).Obj,
      ∀ {C D : TensCat k} {M N : BimodCatB C D} {f g : M ⟶ N} (η : f ⟶ g),
        objMap (homSpaceMapOfEq (homSpaceMapOfEq (homSpaceMapOfEq (b.app (1 : ℕ))
          (hobj C) (hobj D)) (hone M) (hone N)) (htwo f) (htwo g)) (o η) = P.three η :=
    ⟨fun {_ _ _ _ _ _} _ => _, fun {C D M N f g} η => ((((t.homSpaceMapOfEq _ _).homSpaceMapOfEq
      _ _).homSpaceMapOfEq (htwo f) (htwo g)).exists_objMap_eq (P.three η)).choose_spec⟩
  exact ⟨tensLabelsOfLifts b hb hA P hobj @hone @htwo @hthree⟩

variable (k) in
/-- Labels by the 3-category of tensor categories go along equivalences of cells. -/
theorem goesAlongCells_tensLabels :
    GoesAlongCells (fun A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3 => Nonempty (TensLabels k A))
      (fun A : SegalGamma ⥤ NUpleSimplicialSpace.{v'} 3 => Nonempty (TensLabels k A)) :=
  fun U hU hB hT ⟨P⟩ => UTrans.nonempty_tensLabels U hU hB hT P

/-- Labels by the 3-category of tensor categories go along levelwise equivalences to functors on
Segal's category with Kan levels, whatever the universes of the spaces. -/
theorem nonempty_tensLabels_of_isLevelwiseEquivalent {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{v'} 3} (h : IsLevelwiseEquivalent A B)
    (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K)) (P : Nonempty (TensLabels k B)) :
    Nonempty (TensLabels k A) :=
  GoesAlongCells.of_isLevelwiseEquivalent (goesAlongCells_tensLabels.{u, v', max v v'} k)
    (goesAlongCells_tensLabels k) (goesAlongCells_tensLabels k)
    (fun b hb hA ⟨P⟩ => nonempty_tensLabels_of_fibration b hb hA P) h kA P.some.monoidal P

/-- A functor on Segal's category with Kan levels that is levelwise equivalent to one presented as
the 3-category of tensor categories is presented so too, whatever the universes of their spaces. -/
theorem nonempty_tensPresentation_of_isLevelwiseEquivalent
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3} {B : SegalGamma ⥤ NUpleSimplicialSpace.{v'} 3}
    (h : IsLevelwiseEquivalent A B) (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K))
    (P : Nonempty (TensPresentation k B)) : Nonempty (TensPresentation k A) :=
  let ⟨P⟩ := P
  let ⟨Q⟩ := nonempty_tensLabels_of_isLevelwiseEquivalent h kA ⟨P.toTensLabels⟩
  ⟨Q.presentation (P.isMoritaPr.of_isLevelwiseEquivalent kA h)⟩

end Tens

end BraidedDualizability.Transport
