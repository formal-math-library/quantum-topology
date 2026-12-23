/-
Products of module categories from balanced functors with left lineators, and their transport.
-/
import Canon.Lemmas.TensorCat.CompositePostcomp
import Canon.Lemmas.TensorCat.ModuleEquivalenceInverse
import Canon.Lemmas.TensorCat.Picard.BraidedUnit
import Canon.Lemmas.TensorCat.Picard.ProductTransportExistence

/-!
# Building products of module categories

* `TensorCat.BalancedFunctor.isEquivalence_restrictFirstFunctor`: restriction along a right
  module equivalence is an equivalence of categories of balanced functors, so
  `TensorCat.IsRelativeDeligneProduct.restrictFirst` keeps universality.
* `TensorCat.SemisimpleModuleCat.PreComposite.toComposite`: a universal balanced functor with
  left lineators is a product of module categories.
* `TensorCat.SemisimpleModuleCat.IsModuleComposite.postcomp`: a product followed by a module
  equivalence is a product, so `TensorCat.SemisimpleModuleCat.isInvertible_of_isModuleComposite`:
  factors of a product equivalent to `C` are invertible.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

section Restrict

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M M' : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  [Category.{v} M'] [Preadditive M'] [Linear k M'] [MonoidalRightAction C M']
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- Restriction along a right module equivalence with a compatible left inverse is an
equivalence of categories of balanced functors. -/
theorem BalancedFunctor.isEquivalence_restrictFirstFunctor (F : M ⥤ M') [F.RightLinear C]
    [F.IsEquivalence] (hF : IsRightExactLinear k F) (F' : M' ⥤ M) [F'.RightLinear C]
    (hF' : IsRightExactLinear k F') (ψ : F ⋙ F' ≅ 𝟭 M)
    (hψ : ∀ (m : M) (c : C),
      F'.map (δᵣ F m c) ≫ δᵣ F' (F.obj m) c ≫ ψ.hom.app m ⊵ᵣ c = ψ.hom.app (m ⊙ᵣ c)) :
    (BalancedFunctor.restrictFirstFunctor (C := C) (N := N) (L := L) F hF).IsEquivalence where
  faithful := ⟨fun {B B'} η η' h => by
    refine BalancedFunctor.Hom.ext ?_
    exact ((Functor.whiskeringLeft M M' (N ⥤ L)).obj F).map_injective
      (congrArg BalancedFunctor.Hom.natTrans h)⟩
  full := ⟨fun {B B'} η => by
    let W := (Functor.whiskeringLeft M M' (N ⥤ L)).obj F
    let ν : B.functor ⟶ B'.functor := W.preimage η.natTrans
    have hν : Functor.whiskerLeft F ν = η.natTrans := W.map_preimage η.natTrans
    refine ⟨{ natTrans := ν, comm := fun m' c n => ?_ }, BalancedFunctor.Hom.ext hν⟩
    let m := F.objPreimage m'
    let φ : F.obj m ≅ m' := F.objObjPreimageIso m'
    have h := η.comm m c n
    rw [← hν] at h
    change ((B.functor.map (δᵣ F m c)).app n ≫ (B.balancing (F.obj m) c n).hom) ≫
          (ν.app (F.obj m)).app (c ⊙ₗ n) =
        (ν.app (F.obj (m ⊙ᵣ c))).app n ≫
          (B'.functor.map (δᵣ F m c)).app n ≫ (B'.balancing (F.obj m) c n).hom at h
    rw [Category.assoc, ← NatTrans.naturality_app_assoc] at h
    have h₁ := ((B.functor.mapIso
      (Functor.RightLinear.μᵣIso F m c).symm).app n).cancel_iso_hom_left _ _ |>.1 h
    have e₁ := B.balancing_naturality φ.hom (𝟙 c) (𝟙 n)
    have e₂ := B'.balancing_naturality φ.hom (𝟙 c) (𝟙 n)
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, MonoidalRightAction.actionHom_id,
      MonoidalLeftAction.actionHom_id, MonoidalLeftAction.id_actionHomLeft,
      Category.comp_id] at e₁ e₂
    rw [← cancel_epi ((B.functor.map (φ.hom ⊵ᵣ c)).app n), reassoc_of% e₁,
      NatTrans.naturality_app, reassoc_of% h₁, ← e₂, NatTrans.naturality_app_assoc]⟩
  essSurj := ⟨fun B => ⟨B.restrictFirst F' hF',
    ⟨BalancedFunctor.isoMk
      (Functor.isoWhiskerRight ψ B.functor ≪≫ Functor.leftUnitor B.functor) fun m c n => by
      have e := B.balancing_naturality (ψ.hom.app m) (𝟙 c) (𝟙 n)
      simp only [CategoryTheory.Functor.map_id, Category.id_comp,
        MonoidalRightAction.actionHom_id, MonoidalLeftAction.actionHom_id,
        MonoidalLeftAction.id_actionHomLeft, Category.comp_id] at e
      change ((B.functor.map (F'.map (δᵣ F m c))).app n ≫
          (B.functor.map (δᵣ F' (F.obj m) c)).app n ≫
            (B.balancing (F'.obj (F.obj m)) c n).hom) ≫
          (B.functor.map (ψ.hom.app m)).app (c ⊙ₗ n) ≫ 𝟙 _ =
        ((B.functor.map (ψ.hom.app (m ⊙ᵣ c))).app n ≫ 𝟙 _) ≫ (B.balancing m c n).hom
      rw [Category.comp_id, Category.comp_id, ← hψ]
      simp only [Category.assoc, Functor.map_comp, NatTrans.comp_app]
      exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) e.symm)⟩⟩⟩

/-- Restriction along a right module equivalence keeps universality. -/
theorem IsRelativeDeligneProduct.restrictFirst {B : BalancedFunctor k C M' N L}
    (hB : IsRelativeDeligneProduct k B) (F : M ⥤ M') [F.RightLinear C] [F.IsEquivalence]
    (hF : IsRightExactLinear k F) (F' : M' ⥤ M) [F'.RightLinear C]
    (hF' : IsRightExactLinear k F') (ψ : F ⋙ F' ≅ 𝟭 M)
    (hψ : ∀ (m : M) (c : C),
      F'.map (δᵣ F m c) ≫ δᵣ F' (F.obj m) c ≫ ψ.hom.app m ⊵ᵣ c = ψ.hom.app (m ⊙ᵣ c)) :
    IsRelativeDeligneProduct k (B.restrictFirst F hF) where
  abelian := hB.abelian
  isEquivalence L' _ _ _ := by
    have := hB.isEquivalence L'
    have := BalancedFunctor.isEquivalence_restrictFirstFunctor (N := N) (L := L') F hF F' hF' ψ hψ
    exact Functor.isEquivalence_of_iso
      (F := B.postcompFunctor L' ⋙ BalancedFunctor.restrictFirstFunctor F hF)
      (NatIso.ofComponents
        (fun Φ => BalancedFunctor.isoMk (Iso.refl _) fun m c n => by
          refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
          exact (Φ.obj.map_comp _ _).symm)
        (fun {Φ Φ'} θ => by
          refine BalancedFunctor.Hom.ext ?_
          exact (Category.comp_id _).trans (Category.id_comp _).symm))

end Restrict

namespace SemisimpleModuleCat

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  {M N P P' : SemisimpleModuleCat k C}

/-- A universal balanced functor with left lineators, with the right lineators these give. -/
def PreComposite.toComposite (q : PreComposite M N P)
    (hq : IsRelativeDeligneProduct k q.functor) :
    FinBimodCat.Composite M.toBimod N.toBimod P.toBimod :=
  letI := q.leftLinear
  letI : ∀ m : M.toBimod.carrier, (q.functor.functor.obj m).RightLinear C.carrier := fun m =>
    rightLinearOfLineator (q.functor.functor.obj m) (fun n x => rightLineatorIso q m x n)
      (fun n _ _ g => rightLineatorIso_naturality_middle q m g n)
      (fun g x => rightLineatorIso_naturality_right q m g x)
      (fun n x y => rightLineatorIso_assoc q m n x y)
      (fun n => rightLineatorIso_unit q m n)
  { functor := q.functor
    isRelativeDeligneProduct := hq
    leftLinear := inferInstance
    rightLinear := inferInstance
    isBimoduleBalanced := ⟨q.lineator_natural,
      fun f n x => rightLineatorIso_naturality_left q f n x,
      fun a m n x => linIso_rightLineatorIso q a m n x, q.lineator_balancing,
      fun m y n x => balIso_rightLineatorIso q m y n x⟩ }

/-- It is a product of module categories. -/
theorem PreComposite.isModuleComposite_toComposite (q : PreComposite M N P)
    (hq : IsRelativeDeligneProduct k q.functor) : IsModuleComposite (q.toComposite hq) :=
  fun _ _ _ => rfl

/-- A product of module categories followed by a module equivalence is one. -/
theorem IsModuleComposite.postcomp {c : FinBimodCat.Composite M.toBimod N.toBimod P.toBimod}
    (hc : IsModuleComposite c) (F : P.toBimod ⟶ P'.toBimod) (hF : IsModuleFunctor F)
    (hF' : F.toFunctor.IsEquivalence) : IsModuleComposite (c.postcomp F hF') := by
  intro m x n
  change F.toFunctor.map (δᵣ (c.functor.functor.obj m) n x) ≫
      δᵣ F.toFunctor ((c.functor.functor.obj m).obj n) x =
    F.toFunctor.map (c.functor.balancing m x n).inv ≫
      F.toFunctor.map (δₗ (c.functor.functor.flip.obj n) x m) ≫
        δₗ F.toFunctor x ((c.functor.functor.obj m).obj n)
  exact (congrArg₂ (· ≫ ·) (congrArg F.toFunctor.map (hc m x n)) (hF _ x)).trans
    ((congrArg (· ≫ _) (F.toFunctor.map_comp _ _)).trans (Category.assoc _ _ _))

/-- A module category with a product that is `C` up to module equivalence is invertible. -/
theorem isInvertible_of_isModuleComposite [IsSemisimple C.carrier]
    {c : FinBimodCat.Composite M.toBimod N.toBimod P.toBimod} (hc : IsModuleComposite c)
    (F : (self C).carrier ⥤ P.carrier) [F.LeftLinear C.carrier] [F.IsEquivalence]
    (hF : IsRightExactLinear k F) : IsInvertible M := by
  let : F.asEquivalence.functor.LeftLinear C.carrier := ‹F.LeftLinear C.carrier›
  let : F.asEquivalence.inverse.LeftLinear C.carrier := inverseLeftLinear F.asEquivalence
  have hJ := IsRightExactLinear.inverse F.asEquivalence hF
  let J := moduleFunctor (M := P) (N := self C) F.asEquivalence.inverse hJ
  have hJe : J.toFunctor.IsEquivalence :=
    inferInstanceAs F.asEquivalence.inverse.IsEquivalence
  exact ⟨N, ⟨⟨c.postcomp J hJe, hc.postcomp J (isModuleFunctor_moduleFunctor _ hJ) hJe⟩⟩⟩

end SemisimpleModuleCat

end TensorCat

end
