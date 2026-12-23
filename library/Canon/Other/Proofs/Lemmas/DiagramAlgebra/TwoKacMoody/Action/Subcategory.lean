import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Mixing.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# An action on a stable full subcategory

A full subcategory kept stable by the functors of an action inherits it, with its relations and
with the property of being a representation.

## Main definitions

* `Canon.TwoKacMoody.Action.onSubcategory`: the inherited action.

## Main statements

* `Canon.TwoKacMoody.Action.IsRepresentation.onSubcategory`: it is a representation if the action
  is one.
-/

noncomputable section

open CategoryTheory

namespace Canon.TwoKacMoody.Action

open SignedIndex

universe u v w z

variable {k : Type z} [CommRing k] {C : Type v} [Category.{w} C] [Preadditive C] [Linear k C]
  {I : Type u} (A : Action k C I) (Pr : ObjectProperty C)
  (hPr : ∀ s M, Pr M → Pr ((A.G s).obj M))

/-- The action on the objects with a property that its functors keep. -/
def onSubcategory : Action k Pr.FullSubcategory I where
  G s := Pr.lift (Pr.ι ⋙ A.G s) fun M => hPr s _ M.property
  additive s := ⟨InducedCategory.hom_ext (A.G s).map_add⟩
  linear s := ⟨fun _ r => InducedCategory.hom_ext ((A.G s).map_smul r _)⟩
  dot i :=
    { app := fun M => ObjectProperty.homMk ((A.dot i).app M.obj)
      naturality := fun _ _ f => InducedCategory.hom_ext ((A.dot i).naturality f.hom) }
  cross i j :=
    { app := fun M => ObjectProperty.homMk (A.crossApp i j M.obj)
      naturality := fun _ _ f => InducedCategory.hom_ext (A.crossApp_naturality i j f.hom) }
  unit i :=
    { app := fun M => ObjectProperty.homMk (A.unitApp i M.obj)
      naturality := fun _ _ f => InducedCategory.hom_ext (A.unitApp_naturality i f.hom) }
  counit i :=
    { app := fun M => ObjectProperty.homMk (A.counitApp i M.obj)
      naturality := fun _ _ f => InducedCategory.hom_ext (A.counitApp_naturality i f.hom) }

variable (M : Pr.FullSubcategory)

lemma onSubcategory_dotPow_app (i : I) (n : ℕ) :
    (((A.onSubcategory Pr hPr).dotPow i n).app M).hom = (A.dotPow i n).app M.obj := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· ≫ (A.dot i).app M.obj) ih

lemma onSubcategory_dottedCounit (i : I) (m : ℕ) :
    ((A.onSubcategory Pr hPr).dottedCounit i m M).hom = A.dottedCounit i m M.obj :=
  congrArg (· ≫ A.counitApp i M.obj) (A.onSubcategory_dotPow_app Pr hPr _ i m)

lemma onSubcategory_dottedUnit (i : I) (m : ℕ) :
    ((A.onSubcategory Pr hPr).dottedUnit i m M).hom = A.dottedUnit i m M.obj :=
  congrArg (fun f => A.unitApp i M.obj ≫ (A.G (neg i)).map f)
    (A.onSubcategory_dotPow_app Pr hPr M i m)

lemma hom_sum {X Y : Pr.FullSubcategory} {α : Type*} (s : Finset α) (f : α → (X ⟶ Y)) :
    (∑ a ∈ s, f a).hom = ∑ a ∈ s, (f a).hom :=
  Pr.ι.map_sum f s

lemma onSubcategory_evalTwo (p : MvPolynomial (Fin 2) k) (i j : I) :
    ((A.onSubcategory Pr hPr).evalTwo p i j M).hom = A.evalTwo p i j M.obj :=
  (hom_sum Pr _ _).trans (Finset.sum_congr rfl fun _ _ => congrArg (_ • ·)
    (congrArg₂ (· ≫ ·) (A.onSubcategory_dotPow_app Pr hPr _ i _)
      (congrArg (A.G (pos i)).map (A.onSubcategory_dotPow_app Pr hPr M j _))))

lemma onSubcategory_evalDiff (p : MvPolynomial (Fin 2) k) (i j : I) :
    ((A.onSubcategory Pr hPr).evalDiff p i j M).hom = A.evalDiff p i j M.obj :=
  (hom_sum Pr _ _).trans (Finset.sum_congr rfl fun _ _ => congrArg (_ • ·)
    ((hom_sum Pr _ _).trans (Finset.sum_congr rfl fun _ _ => congrArg₂ (· ≫ ·)
      (congrArg₂ (· ≫ ·) (A.onSubcategory_dotPow_app Pr hPr _ i _)
        (congrArg (fun f => (A.G (pos i)).map ((A.G (pos j)).map f))
          (A.onSubcategory_dotPow_app Pr hPr M i _)))
      (congrArg (A.G (pos i)).map (A.onSubcategory_dotPow_app Pr hPr _ j _)))))

open Polynomial in
/-- An endomorphism in a full subcategory is killed by what kills it outside. -/
lemma aeval_eq_zero_of_hom {M : Pr.FullSubcategory} {f : M ⟶ M} {ψ : k[X]}
    (h : aeval (End.of f.hom) ψ = 0) : aeval (End.of f) ψ = 0 := by
  let φ : End M →ₐ[k] End M.obj :=
    { toFun := fun g => End.of (End.asHom g).hom
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have h1 : aeval (φ (End.of f)) ψ = 0 := h
  rw [aeval_algHom_apply] at h1
  exact InducedCategory.hom_ext h1

variable {A} {Q : I → I → MvPolynomial (Fin 2) k}

/-- The inherited action keeps the quiver Hecke relations. -/
theorem IsQuiverHecke.onSubcategory (h : A.IsQuiverHecke Q) :
    (A.onSubcategory Pr hPr).IsQuiverHecke Q where
  nilHecke_left i M := InducedCategory.hom_ext (h.nilHecke_left i M.obj)
  nilHecke_right i M := InducedCategory.hom_ext (h.nilHecke_right i M.obj)
  dotSlide_left i j hij M := InducedCategory.hom_ext (h.dotSlide_left i j hij M.obj)
  dotSlide_right i j hij M := InducedCategory.hom_ext (h.dotSlide_right i j hij M.obj)
  cross_square i j M := InducedCategory.hom_ext
    ((h.cross_square i j M.obj).trans (A.onSubcategory_evalTwo Pr hPr M _ i j).symm)
  braid i j l hl M := InducedCategory.hom_ext (h.braid i j l hl M.obj)
  braid_difference i j hij M := InducedCategory.hom_ext
    ((h.braid_difference i j hij M.obj).trans (A.onSubcategory_evalDiff Pr hPr M _ i j).symm)

variable {X : Type*} [AddCommGroup X] {Ca : GeneralizedCartanMatrix I}
  {R : GeneralizedRootDatum Ca X} {HW : C → X → Prop}

/-- The inherited action of a representation is a representation. -/
theorem IsRepresentation.onSubcategory (h : A.IsRepresentation R Q HW) :
    (A.onSubcategory Pr hPr).IsRepresentation R Q (fun M => HW M.obj) where
  map_weight s _ _ hM := h.map_weight s hM
  zigzag_pos i _ _ hM := InducedCategory.hom_ext (h.zigzag_pos i hM)
  zigzag_neg i _ _ hM := InducedCategory.hom_ext (h.zigzag_neg i hM)
  nilHecke_left i _ _ hM := InducedCategory.hom_ext (h.nilHecke_left i hM)
  nilHecke_right i _ _ hM := InducedCategory.hom_ext (h.nilHecke_right i hM)
  dotSlide_left i j hij _ _ hM := InducedCategory.hom_ext (h.dotSlide_left i j hij hM)
  dotSlide_right i j hij _ _ hM := InducedCategory.hom_ext (h.dotSlide_right i j hij hM)
  cross_square i j {M _} hM := InducedCategory.hom_ext
    ((h.cross_square i j hM).trans (A.onSubcategory_evalTwo Pr hPr M _ i j).symm)
  braid i j l hl _ _ hM := InducedCategory.hom_ext (h.braid i j l hl hM)
  braid_difference i j hij {M _} hM := InducedCategory.hom_ext
    ((h.braid_difference i j hij hM).trans (A.onSubcategory_evalDiff Pr hPr M _ i j).symm)
  isIso_sigma i j hij {M _} hM := by
    have : IsIso (Pr.ι.map ((A.onSubcategory Pr hPr).sigma i j M)) := h.isIso_sigma i j hij hM
    exact isIso_of_reflects_iso _ Pr.ι
  exists_inverse i {M x} hM := by
    obtain ⟨e, he⟩ := h.exists_inverse i hM
    refine ⟨⟨ObjectProperty.homMk e.crossInv, fun m => ObjectProperty.homMk (e.cupInv m),
      fun m => ObjectProperty.homMk (e.capInv m)⟩, InducedCategory.hom_ext ?_,
      InducedCategory.hom_ext ?_, fun m hm => InducedCategory.hom_ext ?_,
      fun m hm => InducedCategory.hom_ext (he.cupInv_sigma m hm),
      fun m l hm hl => InducedCategory.hom_ext ?_, fun m hm => InducedCategory.hom_ext ?_,
      fun m hm => InducedCategory.hom_ext (he.sigma_capInv m hm),
      fun m l hm hl => InducedCategory.hom_ext ?_,
      fun m hm => InducedCategory.hom_ext (he.cupInv_outside m hm),
      fun m hm => InducedCategory.hom_ext (he.capInv_outside m hm)⟩
    · refine (congrArg (_ + ·) ((hom_sum Pr _ _).trans (Finset.sum_congr rfl fun m _ => ?_))).trans
        he.hom_inv
      exact congrArg (· ≫ e.cupInv m) (A.onSubcategory_dottedCounit Pr hPr M i m)
    · refine (congrArg (_ + ·) ((hom_sum Pr _ _).trans (Finset.sum_congr rfl fun m _ => ?_))).trans
        he.inv_hom
      exact congrArg (e.capInv m ≫ ·) (A.onSubcategory_dottedUnit Pr hPr M i m)
    · exact (congrArg (e.crossInv ≫ ·) (A.onSubcategory_dottedCounit Pr hPr M i m)).trans
        (he.crossInv_counit m hm)
    · refine ((congrArg (e.cupInv m ≫ ·) (A.onSubcategory_dottedCounit Pr hPr M i l)).trans
        (he.cupInv_counit m l hm hl)).trans ?_
      split_ifs <;> rfl
    · exact (congrArg (· ≫ e.crossInv) (A.onSubcategory_dottedUnit Pr hPr M i m)).trans
        (he.unit_crossInv m hm)
    · refine ((congrArg (· ≫ e.capInv l) (A.onSubcategory_dottedUnit Pr hPr M i m)).trans
        (he.unit_capInv m l hm hl)).trans ?_
      split_ifs <;> rfl

end Canon.TwoKacMoody.Action

end
