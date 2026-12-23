import Canon.Lemmas.MainEquivalence.Action.FiniteMaps
import Canon.Lemmas.MainEquivalence.DirectImage.ImageMaps
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Maps of images under the right adjoint of a composite

Let `F ⊣ S` and `H ⊣ Q`, and let `S'` be right adjoint to the composite of `F` and `H`.  Then maps
of images under `S` and `S'` are images under `S` of adjoint maps.  So if `S` preserves coproducts,
the image of the unit object under `S'` is a coproduct of images of the unit object if that under
`Q` is a coproduct of unit objects.

## Main results

* `CategoryTheory.Adjunction.exists_imageMap_eq`
* `CategoryTheory.Adjunction.nonempty_isColimit_unitImageMap`
* `CategoryTheory.Adjunction.bijective_sum_homEquiv`
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.Adjunction

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] {B' : Type u₃}
  [Category.{v₃} B'] {F : A ⥤ B} {F' : A ⥤ B'} {S : B ⥤ A} {S' : B' ⥤ A} (adj : F ⊣ S)
  (adj' : F' ⊣ S') {H : B ⥤ B'} {Q : B' ⥤ B} (adjH : H ⊣ Q) (α : F' ≅ F ⋙ H)

/-- **Maps of images** under the right adjoint of a composite are images of adjoint maps. -/
theorem exists_imageMap_eq : ∃ θ : Q ⋙ S ≅ S', ∀ {X : B} {X' : B'} (x : H.obj X ⟶ X'),
    adj.imageMap adj' α.hom x = S.map (adjH.homEquiv _ _ x) ≫ θ.hom.app X' := by
  let a : F' ⊣ Q ⋙ S := (adj.comp adjH).ofNatIsoLeft α.symm
  refine ⟨a.rightAdjointUniq adj', fun {X X'} x => (adj'.homEquiv _ _).symm.injective ?_⟩
  have h : a.counit.app X' = α.hom.app _ ≫ H.map (adj.counit.app (Q.obj X')) ≫
      adjH.counit.app X' := by
    simp [a, ofNatIsoLeft]
  rw [adj'.homEquiv_naturality_left_symm, imageMap, Equiv.symm_apply_apply]
  refine Eq.trans ?_ (congrArg (F'.map _ ≫ ·)
    ((homEquiv_symm_rightAdjointUniq_hom_app a adj' X').trans h)).symm
  refine Eq.trans ?_ (α.hom.naturality_assoc _ _).symm
  rw [Functor.comp_map, ← Functor.map_comp_assoc]
  refine congrArg (α.hom.app _ ≫ ·) (Eq.trans ?_
    (congrArg (H.map · ≫ _) (adj.counit_naturality (adjH.homEquiv _ _ x))).symm)
  rw [Functor.map_comp_assoc, ← adjH.homEquiv_counit, Equiv.symm_apply_apply]

variable [MonoidalCategory B] [MonoidalCategory B'] [H.Monoidal] {Λ : Type*}
  {t : Λ → (𝟙_ B' ⟶ 𝟙_ B')}

/-- The image of the unit object under the right adjoint of a composite as a coproduct. -/
theorem nonempty_isColimit_unitImageMap [PreservesColimitsOfShape (Discrete Λ) S]
    (h : IsColimit (Cofan.mk (Q.obj (𝟙_ B')) fun l => adjH.homEquiv _ _ (η H ≫ t l))) :
    Nonempty (IsColimit (Cofan.mk (S'.obj (𝟙_ B')) fun l =>
      adj.unitImageMap adj' α.hom ≫ S'.map (t l))) := by
  obtain ⟨θ, hθ⟩ := exists_imageMap_eq adj adj' adjH α
  have hl (l : Λ) : adj.unitImageMap adj' α.hom ≫ S'.map (t l) =
      S.map (adjH.homEquiv _ _ (η H ≫ t l)) ≫ θ.hom.app _ := by
    rw [← hθ, unitImageMap, imageMap, imageMap, ← adj'.homEquiv_naturality_right]
    simp only [Category.assoc]
  refine ⟨IsColimit.ofIsoColimit (isColimitCofanMkObjOfIsColimit S _ _ h)
    (Cofan.ext (θ.app _) fun l => (hl l).symm)⟩

/-- **Maps from the unit object to its image under a right adjoint** are free over the endomorphisms
of the unit object if the endomorphisms of the other unit object are. -/
theorem bijective_sum_homEquiv [Preadditive B] [Preadditive B'] [H.Additive]
    (ht : Function.Bijective fun c : Λ →₀ End (𝟙_ B) =>
      c.sum fun l b => SatakeTheory.MainEquivalence.pulledFunction H b ≫ t l) :
    Function.Bijective fun c : Λ →₀ End (𝟙_ B) =>
      c.sum fun l b => (b : 𝟙_ B ⟶ 𝟙_ B) ≫ adjH.homEquiv _ _ (η H ≫ t l) := by
  let Θ : (𝟙_ B' ⟶ 𝟙_ B') →+ (𝟙_ B ⟶ Q.obj (𝟙_ B')) :=
    (adjH.homAddEquiv _ _).toAddMonoidHom.comp
      (AddMonoidHom.mk' (fun g => η H ≫ g) fun _ _ => Preadditive.comp_add _ _ _ _ _ _)
  have hΘ : Function.Bijective Θ := (adjH.homEquiv _ _).bijective.comp
    (Functor.Monoidal.εIso H).homFromEquiv.bijective
  have h : (fun c : Λ →₀ End (𝟙_ B) =>
      c.sum fun l b => (b : 𝟙_ B ⟶ 𝟙_ B) ≫ adjH.homEquiv _ _ (η H ≫ t l)) = Θ ∘ fun c =>
        c.sum fun l b => SatakeTheory.MainEquivalence.pulledFunction H b ≫ t l := funext fun c => by
    refine Eq.trans ?_ (map_finsuppSum Θ c _).symm
    refine Finset.sum_congr rfl fun l _ => ?_
    refine (adjH.homEquiv_naturality_left _ _).symm.trans (congrArg (adjH.homEquiv _ _) ?_)
    simp [SatakeTheory.MainEquivalence.pulledFunction]
  rw [h]
  exact hΘ.comp ht

end CategoryTheory.Adjunction
