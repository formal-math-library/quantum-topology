import Canon.AlgebraicTopology.TQFT.Extended.TuraevViro
import Canon.HigherFusion.GappedBoundary.NonBoundingValue
import Canon.HigherFusion.GappedBoundary.TuraevViroTheory
import Canon.HigherFusion.GappedBoundary.TVRT
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.IdentityCompletion
import Canon.Lemmas.HigherCat.LoopActionUnit
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Theories with values in `Fus` as theories of fusion categories

A framed theory in the model of `Fus` that an embedding carries becomes, along the comparison and
the inclusion of `Fus`, a theory in the presented 3-category of finite tensor categories.  Its
values at objects are fusion categories and its values at 1-morphisms semisimple bimodule
categories between them, so it is a Turaev–Viro theory in the sense of
`Bordism.TuraevViroTheory`, of the fusion category that is the value at the point; seen in the
ambient 3-category it is the Turaev–Viro theory of the same category.

## Main results

* `ShortProofs.HigherFusion.exists_bordismTuraevViroTheory`: both theories, for one fusion
  category.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  HigherBord TensorCat HigherFusion

noncomputable section

namespace ShortProofs.HigherFusion

section Eval

variable {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (ι : D ⟶ C)
  (T : (symmMonoidalFun (PBordFrGamma 3 3) D).Obj)

/-- The value at a cell of the image of a theory is the image of its value. -/
theorem evalAt_imageTheory (k : (Fin 3 → SimplexCategory)ᵒᵖ)
    (p : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj k) _⦋0⦌) :
    (symmMonoidalFun.evalAt C k p).app (op ⦋0⦌) (imageTheory ι T) =
      ((ι.app (1 : ℕ)).app k).app (op ⦋0⦌)
        ((symmMonoidalFun.evalAt D k p).app (op ⦋0⦌) T) :=
  have h : symmMonoidalFun.postcomp (PBordFrGamma 3 3) ι ≫ symmMonoidalFun.evalAt C k p =
      symmMonoidalFun.evalAt D k p ≫ (ι.app (1 : ℕ)).app k := coherentNat.postcomp_evalAt _ _ _
  congrArg (fun φ => φ.app (op ⦋0⦌) T) h

/-- The value at an object of the image of a theory is the image of its value. -/
theorem evalObj_imageTheory (p : NUpleSimplicialSpace.Obj ((PBordFrGamma 3 3).obj (1 : ℕ))) :
    (symmMonoidalFun.evalObj C p).app (op ⦋0⦌) (imageTheory ι T) =
      objMap (ι.app (1 : ℕ))
        ((symmMonoidalFun.evalAt D (op (zeroIndex 3)) p).app (op ⦋0⦌) T) :=
  (congrArg (fun φ => φ.app (op ⦋0⦌) (imageTheory ι T)) (symmMonoidalFun.evalObj_eq C p)).trans
    (evalAt_imageTheory ι T _ _)

end Eval

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- An object of the model of `Fus` is a fusion category of the presentation. -/
theorem exists_obj_isEquivalentObj (y : (E.model.obj (1 : ℕ)).Obj) :
    ∃ Φ, IsFusionCat Φ ∧
      IsEquivalentObj (E.tc.obj (1 : ℕ)) (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) y)
        (E.pres.obj Φ) := by
  obtain ⟨Φ, hΦ, he⟩ :=
    ((((E.toFus.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌) y).2 (𝟙 _) (𝟙 _)).1 (𝟙 _)
  simp only [CategoryTheory.Functor.map_id] at he
  exact ⟨Φ, hΦ, isEquivalentObj_symm he⟩

/-- A 1-morphism of the model of `Fus` is a semisimple bimodule category between fusion
categories of the presentation. -/
theorem exists_one_isEquivalentObj
    (f : ((E.model.obj (1 : ℕ)).curry _⦋1⦌).Obj) :
    ∃ (Φ Ψ : FinTensorCat.{0, 0, 1} ℂ) (M : FinBimodCat ℂ Φ Ψ),
      Bordism.TuraevViroTheory.IsFusionCell M ∧
        IsEquivalentObj ((E.tc.obj (1 : ℕ)).curry _⦋1⦌)
          (objMap ((curryMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ))).app (op ⦋1⦌)) f)
          (objMap (TCPresentation.homSpaceArrow _ (E.pres.obj Φ) (E.pres.obj Ψ))
            (E.pres.one M)) := by
  obtain ⟨Φ, Ψ, M, hΦ, hΨ, hM, he⟩ :=
    ((((E.toFus.app (1 : ℕ)).app _).app (op ⦋0⦌) f).2 (𝟙 _) (𝟙 _)).2 (𝟙 _)
  simp only [CategoryTheory.Functor.map_id] at he
  exact ⟨Φ, Ψ, M, ⟨hΦ.1, hΨ.1, hM⟩, isEquivalentObj_symm he⟩

/-- A theory with values in `Fus`, sent to the presented 3-category of finite tensor categories,
is a Turaev–Viro theory of some fusion category in the sense of `Bordism.TuraevViroTheory`; sent
to the ambient 3-category, it is the Turaev–Viro theory of that category. -/
theorem exists_bordismTuraevViroTheory (T : TVRT.TuraevViroTheory E) :
    ∃ (Φ : FinTensorCat.{0, 0, 1} ℂ) (_ : IsMultifusion ℂ Φ.carrier), IsFusionCat Φ ∧
      E.IsTuraevViroTheory Φ (E.theoryIn T) ∧
        ∃ Z : Bordism.TuraevViroTheory E.pres Φ,
          Z.toFieldTheory = imageTheory (E.toFus ≫ fusGamma.ι E.pres) T := by
  obtain ⟨Φ, hΦ, he⟩ := exists_obj_isEquivalentObj E
    ((symmMonoidalFun.evalAt E.model (op (zeroIndex 3)) (PBordFrGamma.point 3)).app (op ⦋0⦌) T)
  have := hΦ.1
  refine ⟨Φ, hΦ.1, hΦ, ⟨_, he, ?_⟩, ⟨imageTheory _ T, ?_, fun c => ?_, fun c => ?_⟩, rfl⟩
  · have h : (PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) (E.theoryIn T) =
        objMap (E.embedding.toAmbient.app (1 : ℕ))
          ((symmMonoidalFun.evalAt E.model (op (zeroIndex 3)) (PBordFrGamma.point 3)).app
            (op ⦋0⦌) T) :=
      evalObj_imageTheory (E.incl ≫ E.partι) T _
    rw [h]
    exact isEquivalentObj_self _ _
  · rw [evalObj_imageTheory]
    exact he
  · obtain ⟨Ψ, hΨ, he'⟩ := exists_obj_isEquivalentObj E
      ((symmMonoidalFun.evalAt E.model (op (zeroIndex 3)) c).app (op ⦋0⦌) T)
    refine ⟨_, ⟨Ψ, hΨ.1, rfl⟩, ?_⟩
    rw [evalObj_imageTheory]
    exact he'
  · obtain ⟨Φ', Ψ', M, hM, he'⟩ := exists_one_isEquivalentObj E
      ((symmMonoidalFun.evalAt E.model _ c).app (op ⦋0⦌) T)
    refine ⟨_, ⟨Φ', Ψ', M, hM, rfl⟩, ?_⟩
    exact (congrArg (fun x => IsEquivalentObj _ x _)
      (evalAt_imageTheory (E.toFus ≫ fusGamma.ι E.pres) T _ c)).mpr he'

end ShortProofs.HigherFusion

end
