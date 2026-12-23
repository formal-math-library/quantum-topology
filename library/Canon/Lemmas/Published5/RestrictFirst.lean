/-
Restriction of a relative tensor product along an equivalence of right module categories.
-/
import Canon.Lemmas.TensorCat.Dual.CompositeExtension
import Canon.Lemmas.TensorCat.Picard.BraidedUnit
import Canon.Lemmas.TensorCat.RightModuleMop

/-!
# Restriction of the first variable of a relative tensor product

* `Published5.isRelativeDeligneProduct_restrictFirst`: a relative tensor product of `M'` and `N`,
  restricted along an equivalence `M ⥤ M'` of right module categories, is a relative tensor product
  of `M` and `N`.
-/

noncomputable section

namespace Published5

open CategoryTheory hiding BalancedFunctor

open MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxRightLinear Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M M' : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  [Category.{v} M'] [Preadditive M'] [Linear k M'] [MonoidalRightAction C M']
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L] (F : M ⥤ M') [F.RightLinear C]
  [F.IsEquivalence] (hF : IsRightExactLinear k F)

/-- Restriction along an equivalence of right module categories is an equivalence of categories of
balanced functors. -/
theorem isEquivalence_restrictFirstFunctor :
    (BalancedFunctor.restrictFirstFunctor (C := C) (N := N) (L := L) F hF).IsEquivalence where
  faithful := ⟨fun {B B'} η η' h => by
    refine BalancedFunctor.Hom.ext ?_
    exact ((Functor.whiskeringLeft M M' (N ⥤ L)).obj F).map_injective
      (congrArg (fun t => t.natTrans) h)⟩
  full := ⟨fun {B B'} η => by
    obtain ⟨ν, hν⟩ := ((Functor.whiskeringLeft M M' (N ⥤ L)).obj F).map_surjective η.natTrans
    refine ⟨{ natTrans := ν, comm := fun m' c n => ?_ }, BalancedFunctor.Hom.ext hν⟩
    have h (m : M) : (B.balancing (F.obj m) c n).hom ≫ (ν.app (F.obj m)).app (c ⊙ₗ n) =
        (ν.app (F.obj m ⊙ᵣ c)).app n ≫ (B'.balancing (F.obj m) c n).hom := by
      have h := η.comm m c n
      rw [← hν] at h
      change ((B.functor.map (δᵣ F m c)).app n ≫ (B.balancing (F.obj m) c n).hom) ≫
            (ν.app (F.obj m)).app (c ⊙ₗ n) =
          (ν.app (F.obj (m ⊙ᵣ c))).app n ≫
            (B'.functor.map (δᵣ F m c)).app n ≫ (B'.balancing (F.obj m) c n).hom at h
      rw [Category.assoc, ← NatTrans.naturality_app_assoc] at h
      exact ((B.functor.mapIso (Functor.RightLinear.μᵣIso F m c).symm).app n).cancel_iso_hom_left
        _ _ |>.1 h
    let e := F.objObjPreimageIso m'
    rw [← cancel_epi ((B.functor.map (e.hom ⊵ᵣ c)).app n),
      BalancedFunctor.balancing_naturality_left_assoc, NatTrans.naturality_app, reassoc_of% h,
      ← BalancedFunctor.balancing_naturality_left, NatTrans.naturality_app_assoc]⟩
  essSurj := ⟨fun B => by
    let e := F.asEquivalence
    let _ : e.functor.RightLinear C := ‹F.RightLinear C›
    let _ := inverseRightLinear (A := C) e
    refine ⟨B.restrictFirst e.inverse (IsRightExactLinear.inverse e hF),
      ⟨BalancedFunctor.isoMk (Functor.isoWhiskerRight e.unitIso.symm B.functor) fun m c n => ?_⟩⟩
    have key : e.inverse.map (δᵣ e.functor m c) ≫ δᵣ e.inverse (e.functor.obj m) c ≫
        e.unitInv.app m ⊵ᵣ c = e.unitInv.app (m ⊙ᵣ c) := by
      rw [← cancel_epi (e.unit.app (m ⊙ᵣ c)), ← unit_isRightLinear e m c]
      rw [Category.assoc, Category.assoc, ← Functor.map_comp_assoc,
        Functor.RightLinear.μᵣ_comp_δᵣ, CategoryTheory.Functor.map_id, Category.id_comp,
        Functor.RightLinear.μᵣ_comp_δᵣ_assoc, ← MonoidalRightAction.comp_actionHomLeft]
      exact (congrArg (· ⊵ᵣ c) (e.unitIso.hom_inv_id_app m)).trans
        ((MonoidalRightAction.id_actionHomLeft _ _).trans
          (((congrArg (· ≫ _) (unit_isRightLinear e m c)).trans
            (e.unitIso.hom_inv_id_app _)).symm))
    have key' := congrArg (fun t => (B.functor.map t).app n) key
    simp only [Functor.map_comp, NatTrans.comp_app] at key'
    change ((B.functor.map (e.inverse.map (δᵣ e.functor m c))).app n ≫
        (B.functor.map (δᵣ e.inverse (e.functor.obj m) c)).app n ≫
          (B.balancing (e.inverse.obj (e.functor.obj m)) c n).hom) ≫
            (B.functor.map (e.unitInv.app m)).app (c ⊙ₗ n) =
      (B.functor.map (e.unitInv.app (m ⊙ᵣ c))).app n ≫ (B.balancing m c n).hom
    rw [← key', Category.assoc, Category.assoc, Category.assoc, Category.assoc]
    exact congrArg _ (congrArg _ (B.balancing_naturality_left (e.unitInv.app m) c n).symm)⟩

variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- A relative tensor product restricted along an equivalence of right module categories in the
first variable is a relative tensor product. -/
theorem isRelativeDeligneProduct_restrictFirst {B : BalancedFunctor k C M' N P}
    (hB : IsRelativeDeligneProduct k B) :
    IsRelativeDeligneProduct k (B.restrictFirst F hF) where
  abelian := hB.abelian
  isEquivalence L _ _ _ := by
    have := hB.isEquivalence L
    have := isEquivalence_restrictFirstFunctor (C := C) (N := N) (L := L) F hF
    exact Functor.isEquivalence_of_iso
      (F := B.postcompFunctor L ⋙ BalancedFunctor.restrictFirstFunctor F hF)
      (NatIso.ofComponents
        (fun H => BalancedFunctor.isoMk (Iso.refl _) fun m c n => by
          refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
          exact (H.obj.map_comp _ _).symm)
        (fun {H H'} θ => by
          refine BalancedFunctor.Hom.ext ?_
          exact (Category.comp_id _).trans (Category.id_comp _).symm))

end Published5

end
