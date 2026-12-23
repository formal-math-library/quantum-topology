import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Presentable.Finite

/-!
# Filtered presentations by finitely presentable separators

Let `ι : C ⥤ D` be a full faithful functor that preserves finite colimits, from an essentially
small category with finite colimits to a cocomplete abelian category.  If the values of `ι` are
finitely presentable and separate morphisms, then every object of `D` is a filtered colimit of
values of `ι`: the category of the values over it is filtered, and the comparison from its
colimit is epi by separation and mono by finite presentability.

* `TensorCat.exists_isColimit_of_separating`
-/

universe v u₁ u₂

namespace TensorCat

open CategoryTheory Limits

/-- Every object is a filtered colimit of finitely presentable separators that are closed under
finite colimits. -/
theorem exists_isColimit_of_separating {C : Type u₁} [Category.{v} C] {D : Type u₂}
    [Category.{v} D] [Abelian D] [HasColimitsOfSize.{v, v} D] (ι : C ⥤ D) [ι.Full] [ι.Faithful]
    [HasFiniteColimits C] [PreservesFiniteColimits ι] [Small.{v} (Skeleton C)]
    (hfp : ∀ X : C, IsFinitelyPresentable.{v} (ι.obj X))
    (hext : ∀ ⦃M N : D⦄ (a b : M ⟶ N),
      (∀ (X : C) (p : ι.obj X ⟶ M), p ≫ a = p ≫ b) → a = b) (M : D) :
    ∃ (J : Type v) (_ : SmallCategory J) (_ : IsFiltered J) (F : J ⥤ C) (c : Cocone (F ⋙ ι)),
      c.pt = M ∧ Nonempty (IsColimit c) := by
  have : EssentiallySmall.{v} C :=
    (essentiallySmall_iff C).2 ⟨inferInstance, inferInstance⟩
  let e := equivSmallModel.{v} C
  let S := e.inverse ⋙ ι
  have : HasFiniteColimits (SmallModel.{v} C) :=
    ⟨fun J _ _ => Adjunction.hasColimitsOfShape_of_equivalence e.inverse⟩
  have : PreservesFiniteColimits S := comp_preservesFiniteColimits _ _
  have : HasFiniteColimits (CostructuredArrow S M) :=
    ⟨fun J _ _ => inferInstance⟩
  have : IsFiltered (CostructuredArrow S M) := IsFiltered.of_hasFiniteColimits _
  let Φ := CostructuredArrow.proj S M ⋙ S
  let c : Cocone Φ :=
    { pt := M
      ι := { app := fun j => j.hom
             naturality := fun _ _ f => (CostructuredArrow.w f).trans (Category.comp_id _).symm } }
  let u : ∀ X : C, ι.obj X ≅ S.obj (e.functor.obj X) := fun X => ι.mapIso (e.unitIso.app X)
  let d : colimit Φ ⟶ M := colimit.desc Φ c
  let inc : ∀ j : CostructuredArrow S M, S.obj j.left ⟶ colimit Φ := colimit.ι Φ
  have hcomp : ∀ j : CostructuredArrow S M, inc j ≫ d = j.hom := fun j => colimit.ι_desc c j
  have hinc : ∀ {j l : CostructuredArrow S M} (ψ : j ⟶ l), S.map ψ.left ≫ inc l = inc j :=
    fun ψ => colimit.w Φ ψ
  have : Epi d := ⟨fun a b hab => hext a b fun X p => by
    let j : CostructuredArrow S M := CostructuredArrow.mk (Y := e.functor.obj X) ((u X).inv ≫ p)
    have hj : j.hom ≫ a = j.hom ≫ b := by rw [← hcomp j, Category.assoc, Category.assoc, hab]
    change ((u X).inv ≫ p) ≫ a = ((u X).inv ≫ p) ≫ b at hj
    rwa [Category.assoc, Category.assoc, cancel_epi] at hj⟩
  have : Mono d := Preadditive.mono_of_cancel_zero _ fun {K} g hg =>
    hext g 0 fun X p => by
      have := hfp X
      obtain ⟨j, φ, hφ⟩ :=
        IsFinitelyPresentable.exists_hom_of_isColimit (colimit.isColimit Φ) (p ≫ g)
      change (φ : ι.obj X ⟶ S.obj j.left) ≫ inc j = p ≫ g at hφ
      let f := S.preimage ((u X).inv ≫ φ : S.obj (e.functor.obj X) ⟶ S.obj j.left)
      let z := S.preimage (0 : S.obj (e.functor.obj X) ⟶ S.obj j.left)
      have hfe : S.map f ≫ inc j = (u X).inv ≫ p ≫ g := by
        rw [← hφ]
        exact (congrArg (fun t => t ≫ inc j) (S.map_preimage _)).trans (Category.assoc _ _ _)
      have hf : S.map f ≫ j.hom = S.map z ≫ j.hom := by
        rw [S.map_preimage (0 : S.obj (e.functor.obj X) ⟶ S.obj j.left), zero_comp, ← hcomp j]
        refine (Category.assoc _ _ _).symm.trans ?_
        rw [hfe, Category.assoc, Category.assoc, hg, comp_zero, comp_zero]
      have hc := isColimitCoforkMapOfIsColimit S _ (coequalizerIsCoequalizer f z)
      obtain ⟨a, ha⟩ := Cofork.IsColimit.desc' hc j.hom hf
      let ψ : j ⟶ CostructuredArrow.mk (S := S) (Y := coequalizer f z) a :=
        CostructuredArrow.homMk (coequalizer.π f z) ha
      have h2 : S.map f ≫ inc j = 0 := by
        rw [← hinc ψ, ← S.map_comp_assoc, show f ≫ ψ.left = z ≫ ψ.left from coequalizer.condition f z,
          S.map_comp_assoc,
          S.map_preimage (0 : S.obj (e.functor.obj X) ⟶ S.obj j.left), zero_comp]
      rw [hfe] at h2
      rw [comp_zero, ← cancel_epi (u X).inv, comp_zero]
      exact h2
  have : IsIso d := isIso_of_mono_of_epi _
  exact ⟨_, inferInstance, inferInstance, CostructuredArrow.proj S M ⋙ e.inverse, c, rfl,
    ⟨IsColimit.ofIsoColimit (colimit.isColimit Φ) (Cocone.ext (asIso d) fun j => colimit.ι_desc c j)⟩⟩

end TensorCat
