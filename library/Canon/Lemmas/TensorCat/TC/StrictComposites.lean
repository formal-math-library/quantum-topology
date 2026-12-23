/-
Composites along objects in the 3-category of finite tensor categories, with fixed ends.
-/
import Canon.Lemmas.TensorCat.TC.Proofs.FixedEnds
import Canon.Lemmas.TensorCat.TC.Proofs.SourceLabels

/-!
# Composites of labelled cells with fixed ends

A presentation of the 3-category of finite tensor categories reads the composites of 3-morphisms
along an object in spaces of cells with free ends, which determine them only up to nonzero scalars.
Here they are read between fixed ends.

## Main definitions and results

* `TensorCat.TCPresentation.StrictComposites`: relative Deligne tensor products as composites,
  between fixed ends.
* `Canon.TensorMoritaModel.nonempty_strictComposites`: the presentation of a model has them.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherCat.Bridge

namespace TensorCat.TCPresentation

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}

set_option genInjectivity false in
/-- The labels of the presentation `P` have their relative Deligne tensor products as composites
along objects *with fixed ends*: one family of composition witnesses presents the composites in
every dimension. For a composite of two finite bimodule categories it has a witness over the three
objects, for one of bimodule functors an arrow between these witnesses and for one of bimodule
transformations an arrow between these arrows. The sides and the composite of each are the labels,
in the space of the cells between the labels of the ends; for the composite of two transformations
this holds up to a path, so no 3-morphism is changed by a scalar. -/
structure StrictComposites (P : TCPresentation k A) where
  /-- The witness of a composite of bimodule categories. -/
  one {B C D : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k B C} {N : FinBimodCat k C D}
    {Q : FinBimodCat k B D} : FinBimodCat.Composite M N Q →
      ((A.obj (1 : ℕ)).compSpace (P.obj B) (P.obj C) (P.obj D)).Obj
  /-- Its two sides and its composite. -/
  one_eq {B C D : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k B C} {N : FinBimodCat k C D}
    {Q : FinBimodCat k B D} (c : FinBimodCat.Composite M N Q) :
    objMap ((A.obj (1 : ℕ)).compFirst _ _ _) (one c) = P.one M ∧
      objMap ((A.obj (1 : ℕ)).compSecond _ _ _) (one c) = P.one N ∧
        objMap ((A.obj (1 : ℕ)).compComposite _ _ _) (one c) = P.one Q
  /-- The witness of a composite of bimodule functors. -/
  two {B C D : FinTensorCat.{w, w, w + 1} k} {M M' : FinBimodCat k B C} {N N' : FinBimodCat k C D}
    {Q Q' : FinBimodCat k B D} {c : FinBimodCat.Composite M N Q}
    {c' : FinBimodCat.Composite M' N' Q'} {f : M ⟶ M'} {g : N ⟶ N'} {h : Q ⟶ Q'}
    {e : ∀ (m : M.carrier) (n : N.carrier),
      h.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
        (c'.functor.functor.obj (f.toFunctor.obj m)).obj (g.toFunctor.obj n)} :
    c.IsInducedIso c' f g h e →
      (((A.obj (1 : ℕ)).compSpace (P.obj B) (P.obj C) (P.obj D)).homSpace (one c) (one c')).Obj
  /-- Its two sides and its composite. -/
  two_eq {B C D : FinTensorCat.{w, w, w + 1} k} {M M' : FinBimodCat k B C}
    {N N' : FinBimodCat k C D} {Q Q' : FinBimodCat k B D} {c : FinBimodCat.Composite M N Q}
    {c' : FinBimodCat.Composite M' N' Q'} {f : M ⟶ M'} {g : N ⟶ N'} {h : Q ⟶ Q'}
    {e : ∀ (m : M.carrier) (n : N.carrier),
      h.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
        (c'.functor.functor.obj (f.toFunctor.obj m)).obj (g.toFunctor.obj n)}
    (he : c.IsInducedIso c' f g h e) :
    objMap (homSpaceMapOfEq ((A.obj (1 : ℕ)).compFirst _ _ _) (one_eq c).1 (one_eq c').1)
        (two he) = P.two f ∧
      objMap (homSpaceMapOfEq ((A.obj (1 : ℕ)).compSecond _ _ _) (one_eq c).2.1 (one_eq c').2.1)
          (two he) = P.two g ∧
        objMap (homSpaceMapOfEq ((A.obj (1 : ℕ)).compComposite _ _ _) (one_eq c).2.2
          (one_eq c').2.2) (two he) = P.two h
  /-- A composite of bimodule transformations has a witness with these sides and this composite. -/
  exists_three {B C D : FinTensorCat.{w, w, w + 1} k} {M M' : FinBimodCat k B C}
    {N N' : FinBimodCat k C D} {Q Q' : FinBimodCat k B D} {c : FinBimodCat.Composite M N Q}
    {c' : FinBimodCat.Composite M' N' Q'} {f f' : M ⟶ M'} {g g' : N ⟶ N'} {h h' : Q ⟶ Q'}
    {e : ∀ (m : M.carrier) (n : N.carrier),
      h.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
        (c'.functor.functor.obj (f.toFunctor.obj m)).obj (g.toFunctor.obj n)}
    {e' : ∀ (m : M.carrier) (n : N.carrier),
      h'.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
        (c'.functor.functor.obj (f'.toFunctor.obj m)).obj (g'.toFunctor.obj n)}
    {α : f ⟶ f'} {β : g ⟶ g'} {γ : h ⟶ h'}
    (t : SubThreeCat.IsInducedTransformation c c' e e' α β γ) :
    ∃ x : ((((A.obj (1 : ℕ)).compSpace (P.obj B) (P.obj C) (P.obj D)).homSpace (one c)
        (one c')).homSpace (two t.1) (two t.2.1)).Obj,
      objMap (homSpaceMapOfEq (homSpaceMapOfEq ((A.obj (1 : ℕ)).compFirst _ _ _) (one_eq c).1
          (one_eq c').1) (two_eq t.1).1 (two_eq t.2.1).1) x = P.three α ∧
        objMap (homSpaceMapOfEq (homSpaceMapOfEq ((A.obj (1 : ℕ)).compSecond _ _ _) (one_eq c).2.1
            (one_eq c').2.1) (two_eq t.1).2.1 (two_eq t.2.1).2.1) x = P.three β ∧
          IsEquivalentObj ((twoHom (A.obj (1 : ℕ)) (P.one Q) (P.one Q')).homSpace (P.two h)
              (P.two h'))
            (objMap (homSpaceMapOfEq (homSpaceMapOfEq ((A.obj (1 : ℕ)).compComposite _ _ _)
              (one_eq c).2.2 (one_eq c').2.2) (two_eq t.1).2.2 (two_eq t.2.1).2.2) x) (P.three γ)

end TensorCat.TCPresentation

namespace Canon.TensorMoritaModel

open MultiSimplicialSpace
open _root_.TensorCat (FinTensorCat FinBimodCat)
open _root_.TensorCat.FinBimodCat (toOtherFunctor toOtherTransformation)

variable {k : Type w} [Field k] [PerfectField k]

set_option maxHeartbeats 4000000 in
/-- The presentation labelled by the cells of a model has its composites with fixed ends. -/
theorem nonempty_strictComposites (T : TensorMoritaModel k) (p : T.Pairs)
    (hT : ComparisonTheorems.TCPresentation.IsTC k (ofGammaSpace T.category.space)) :
    Nonempty (T.presentation p hT).StrictComposites := by
  obtain ⟨t, ht, fc, hfc, htr⟩ := T.bimoduleComposition.2
  have hr {B C D : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k B C} {N : FinBimodCat k C D}
      {Q : FinBimodCat k B D} (c : FinBimodCat.Composite M N Q) :=
    ht c.toOther c.isRelativeTensor_toOther
  have hv {B C D : FinTensorCat.{w, w, w + 1} k} {M M' : FinBimodCat k B C}
      {N N' : FinBimodCat k C D} {Q Q' : FinBimodCat k B D} {c : FinBimodCat.Composite M N Q}
      {c' : FinBimodCat.Composite M' N' Q'} {f : M ⟶ M'} {g : N ⟶ N'} {h : Q ⟶ Q'}
      {e : ∀ (m : M.carrier) (n : N.carrier),
        h.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
          (c'.functor.functor.obj (f.toFunctor.obj m)).obj (g.toFunctor.obj n)}
      (he : c.IsInducedIso c' f g h e) :=
    exists_hom_triSpace (triObj _ (hr c)) (triObj _ (hr c')) (fc (c.toHorizontalComposite c' e he))
      (hfc _).1 (hfc _).2.1 (hfc _).2.2
  let X := (ofGammaSpace T.category.space).obj (1 : ℕ)
  refine ⟨{
    one c := objMap (triTo (X := X) _ _ _) (triObj _ (hr c))
    one_eq c := ⟨(congrArg (fun χ => objMap χ (triObj _ (hr c))) (triTo_comp_compFirst _ _ _)).trans
        (congrArg (objMap (homTo X _ _)) (objMap_triFace₂_triObj _ (hr c))),
      (congrArg (fun χ => objMap χ (triObj _ (hr c))) (triTo_comp_compSecond _ _ _)).trans
        (congrArg (objMap (homTo X _ _)) (objMap_triFace₀_triObj _ (hr c))),
      (congrArg (fun χ => objMap χ (triObj _ (hr c))) (triTo_comp_compComposite _ _ _)).trans
        (congrArg (objMap (homTo X _ _)) (objMap_triFace₁_triObj _ (hr c)))⟩
    two he := objMap (homToMap (triTo (X := X) _ _ _) _ _) (hv he).choose
    two_eq {_ _ _ _ _ _ _ _ _ c c' _ _ _ _} he := ?_
    exists_three {_ _ _ _ _ _ _ _ _ c c' _ _ _ _ _ _ _ _ _ _ _} s := ?_ }⟩
  · have hs := (hv he).choose_spec
    exact ⟨objMap_homToMap_of_square (triTo_comp_compFirst _ _ _) (objMap_triFace₂_triObj _ (hr c))
        (objMap_triFace₂_triObj _ (hr c')) _ _
        (mapHom_face_cell _ 2 rfl _ _ (by rw [hs]; exact (hfc _).1)),
      objMap_homToMap_of_square (triTo_comp_compSecond _ _ _) (objMap_triFace₀_triObj _ (hr c))
        (objMap_triFace₀_triObj _ (hr c')) _ _
        (mapHom_face_cell _ 0 rfl _ _ (by rw [hs]; exact (hfc _).2.1)),
      objMap_homToMap_of_square (triTo_comp_compComposite _ _ _) (objMap_triFace₁_triObj _ (hr c))
        (objMap_triFace₁_triObj _ (hr c')) _ _
        (mapHom_face_cell _ 1 rfl _ _ (by rw [hs]; exact (hfc _).2.2))⟩
  · obtain ⟨ω, w, h₂, h₀, h₁, hw⟩ := htr _ _ _ _ _
      (FinBimodCat.isHorizontalTransformation_of_isInducedTransformation c c' _ _ s)
    have i := (hv s.1).choose_spec
    have i' := (hv s.2.1).choose_spec
    obtain ⟨z, hz⟩ := exists_hom₂_triSpace _ _ i i' ω h₂ h₀ h₁
    refine ⟨objMap (m := 0) (homToMap (homToMap (triTo (X := X) _ _ _) _ _) _ _) z, ?_, ?_, ?_⟩
    · exact objMap_homToMap₂_of_square (triTo_comp_compFirst _ _ _)
        (objMap_triFace₂_triObj _ (hr c)) (objMap_triFace₂_triObj _ (hr c')) _ _
        (mapHom_face_cell _ 2 rfl _ _ (by rw [i]; exact (hfc _).1))
        (mapHom_face_cell _ 2 rfl _ _ (by rw [i']; exact (hfc _).1)) _ _
        (mapCell₂_face_cell _ 2 rfl z _ ((congrArg (mapCell₂ (faceMap X 2)) hz).trans h₂))
    · exact objMap_homToMap₂_of_square (triTo_comp_compSecond _ _ _)
        (objMap_triFace₀_triObj _ (hr c)) (objMap_triFace₀_triObj _ (hr c')) _ _
        (mapHom_face_cell _ 0 rfl _ _ (by rw [i]; exact (hfc _).2.1))
        (mapHom_face_cell _ 0 rfl _ _ (by rw [i']; exact (hfc _).2.1)) _ _
        (mapCell₂_face_cell _ 0 rfl z _ ((congrArg (mapCell₂ (faceMap X 0)) hz).trans h₀))
    · refine (congrArg (IsEquivalentObj _ · _) (objMap_homToMap₂_of_square
        (triTo_comp_compComposite _ _ _)
        (objMap_triFace₁_triObj _ (hr c)) (objMap_triFace₁_triObj _ (hr c')) _ _
        (mapHom_face_cell _ 1 rfl _ _ (by rw [i]; exact (hfc _).2.2))
        (mapHom_face_cell _ 1 rfl _ _ (by rw [i']; exact (hfc _).2.2)) _ _
        (mapCell₂_face_cell _ 1 rfl z w ((congrArg (mapCell₂ (faceMap X 1)) hz).trans h₁)))).mpr ?_
      exact (isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace
        (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace T.isCompleteNFoldSegal_one
          _ _) _ _) _ _) _ _).2
        (congrArg (SSet.mapπ₀ ((homTo₃ X _ _).app (op (zeroIndex 0)))) hw)

end Canon.TensorMoritaModel
