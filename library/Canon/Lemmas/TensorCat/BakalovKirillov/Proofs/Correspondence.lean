/-
When a modular functor extended by a category and one of Bakalov and Kirillov are the same.
-/
import Canon.Lemmas.TensorCat.BakalovKirillov.Category
import Canon.Lemmas.TensorCat.BakalovKirillov.Proofs.PairMap
import Canon.Lemmas.TensorCat.BakalovKirillov.Proofs.Pairing
import Canon.Lemmas.TensorCat.BakalovKirillov.Proofs.PairingSwap
import Canon.Lemmas.TensorCat.FusionRules

/-!
# Corresponding modular functors

A modular functor extended by `C` sums over one simple object and its dual on the two glued
circles, a modular functor of Bakalov and Kirillov over pairs of simple objects with
multiplicities.  They correspond when they have the same spaces of surfaces and standard spheres and
a multiplicity `r` of `i ⊠ j` acts by the gluing with `i` and its dual, where `j` is turned into
the dual of `i` by the pairing which `r` gives.

Isomorphisms of modular functors on one side are then the same as isomorphisms of the corresponding
ones on the other side.  So the two categories are equivalent as soon as every modular functor on
either side corresponds to one on the other side.

## Main definitions

* `TensorCat.BakalovKirillov.Corresponds τ F φ`: the modular functors `τ` and `F` correspond.

## Main results

* `TensorCat.BakalovKirillov.exists_equivalence_of_corresponds`: the equivalence of categories.
-/

universe v u

open CategoryTheory MonoidalCategory
open BordismB BordismB.ParametrizedSurface

noncomputable section

namespace TensorCat.BakalovKirillov

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {hθ : IsRibbon θ}
  {hC : IsSemisimple C ∧ Finite (SimpleClass C)}

/-- A modular functor `τ` extended by `C` and a modular functor `F` of Bakalov and Kirillov
**correspond** under an isomorphism `φ` of their spaces of surfaces: they give the same morphisms
for standard spheres, and a multiplicity `r` of `i ⊠ j` acts by the gluing of `τ` with `i` and its
dual, where `s` is the morphism from `j` to the dual of `i` given by the pairing of `r`. -/
structure Corresponds (τ : ExtendedModularFunctor C θ hθ hC) (F : RibbonFunctor θ)
    (φ : SurfaceIso τ.surfaceFunctor F.functor.toSurfaceFunctor) : Prop where
  /-- Standard spheres give the same morphisms. -/
  sphereIso_app {S : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n) (l : S.index → C)
    (x : (τ.space S).obj l) : F.data.sphereIso P l ((φ.app S).hom.app l x) = τ.sphereIso P l x
  /-- Gluings correspond. -/
  glue_app {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T) (l : T.index → C)
    (i j : SimpleClass C) (r : F.functor.R.mult i j) (s : j.out ⟶ (i.out)ᘁ)
    (_ : s ▷ i.out ≫ ε_ i.out (i.out)ᘁ = F.data.pairing i j r)
    (x : (τ.space S).obj (G.labels i.out j.out l)) :
    open Classical in
    F.functor.glue G l i j r ((φ.app S).hom.app _ x) =
      (φ.app T).hom.app l ((τ.glueIso G l).symm
        (DirectSum.lof ℂ _ (fun i => (τ.space S).obj (G.labels i.out (i.out)ᘁ l)) i
          ((τ.space S).map (pairMap G (𝟙 i.out) s (𝟙 l)) x)))

open Classical in
/-- An isomorphism of modular functors extended by `C` respects the inclusions of the summands of a
glued surface. -/
theorem _root_.TensorCat.ExtendedModularFunctor.Iso.glueIso_symm_lof
    {τ τ' : ExtendedModularFunctor C θ hθ hC} (ψ : ExtendedModularFunctor.Iso τ τ')
    {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T) (l : T.index → C)
    (i : SimpleClass C) (y : (τ.space S).obj (G.labels i.out (i.out)ᘁ l)) :
    (ψ.app T).hom.app l ((τ.glueIso G l).symm
        (DirectSum.lof ℂ _ (fun i => (τ.space S).obj (G.labels i.out (i.out)ᘁ l)) i y)) =
      (τ'.glueIso G l).symm
        (DirectSum.lof ℂ _ (fun i => (τ'.space S).obj (G.labels i.out (i.out)ᘁ l)) i
          ((ψ.app S).hom.app _ y)) := by
  rw [LinearEquiv.eq_symm_apply]
  refine DFinsupp.ext fun i' => ?_
  rw [ψ.glueIso_app, LinearEquiv.apply_symm_apply, ← DirectSum.single_eq_lof,
    ← DirectSum.single_eq_lof]
  by_cases hi : i = i'
  · subst hi
    rw [DFinsupp.single_eq_same, DFinsupp.single_eq_same]
  · rw [DFinsupp.single_eq_of_ne (Ne.symm hi), DFinsupp.single_eq_of_ne (Ne.symm hi), map_zero]

namespace Corresponds

variable {τ τ' : ExtendedModularFunctor C θ hθ hC} {F F' : RibbonFunctor θ}
  {φ : SurfaceIso τ.surfaceFunctor F.functor.toSurfaceFunctor}
  {φ' : SurfaceIso τ'.surfaceFunctor F'.functor.toSurfaceFunctor}

/-- The isomorphism of the modular functors of Bakalov and Kirillov which an isomorphism of the
corresponding modular functors extended by `C` gives. -/
def hom (h : Corresponds τ F φ) (h' : Corresponds τ' F' φ')
    (hF : ∀ i j, Function.Bijective (F.data.pairing i j))
    (hF' : ∀ i j, Function.Bijective (F'.data.pairing i j)) (ψ : ExtendedModularFunctor.Iso τ τ') :
    F ⟶ F' where
  toSurfaceIso := (φ.symm.trans ψ.toSurfaceIso).trans φ'
  mult i j := (LinearEquiv.ofBijective _ (hF i j)).trans (LinearEquiv.ofBijective _ (hF' i j)).symm
  mult_swap i j r := (hF' j i).1 <| by
    refine (LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _ (hF' j i)) _).trans ?_
    refine (F.data.pairing_swap hθ i j r).trans (Eq.trans ?_ (F'.data.pairing_swap hθ i j _).symm)
    exact congrArg (fun p => θ.hom.app i.out ▷ j.out ≫ (β_ i.out j.out).hom ≫ p)
      (LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _ (hF' i j)) _).symm
  glue_app {S T a b} K l i j r x := by
    obtain ⟨s, hs⟩ := exists_whiskerRight_evaluation (F.data.pairing i j r)
    obtain ⟨y, rfl⟩ : ∃ y, (φ.app S).hom.app _ y = x := ⟨_, φ.hom_inv_apply S _ x⟩
    have hr : s ▷ i.out ≫ ε_ i.out (i.out)ᘁ = F'.data.pairing i j
        ((LinearEquiv.ofBijective _ (hF' i j)).symm (F.data.pairing i j r)) :=
      hs.trans (LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _ (hF' i j)) _).symm
    have h1 := h'.glue_app K l i j _ s hr ((ψ.app S).hom.app _ y)
    rw [h.glue_app K l i j r s hs]
    refine (congrArg (fun z => (φ'.app T).hom.app l ((ψ.app T).hom.app l z))
      (φ.inv_hom_apply T l _)).trans (Eq.trans ?_ (h1.symm.trans (congrArg (fun z =>
        F'.functor.glue K l i j ((LinearEquiv.ofBijective _ (hF' i j)).symm
          (F.data.pairing i j r)) ((φ'.app S).hom.app _ ((ψ.app S).hom.app _ z)))
        (φ.inv_hom_apply S _ y).symm)))
    rw [ψ.glueIso_symm_lof, ψ.app_map]
  sphereIso_app {S n} P l x := by
    refine (h'.sphereIso_app P l _).trans ((ψ.sphereIso_app P l _).trans ?_)
    refine (h.sphereIso_app P l _).symm.trans ?_
    exact congrArg (F.data.sphereIso P l) (φ.hom_inv_apply S l x)
  pairing_mult i j r := LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _ (hF' i j)) _

variable [IsFusion ℂ C]

open Classical in
/-- An isomorphism of modular functors of Bakalov and Kirillov respects the inclusions of the
summands for the corresponding modular functors extended by `C`. -/
theorem glueIso_symm_lof (h : Corresponds τ F φ) (h' : Corresponds τ' F' φ')
    (hF : ∀ i j, Function.Surjective (F.data.pairing i j)) (χ : F ⟶ F') {S T : ParametrizedSurface}
    {a b : S.index} (G : Gluing S a b T) (l : T.index → C) (i : SimpleClass C)
    (y : (τ.space S).obj (G.labels i.out (i.out)ᘁ l)) :
    (φ'.app T).inv.app l ((χ.app T).hom.app l ((φ.app T).hom.app l ((τ.glueIso G l).symm
        (DirectSum.lof ℂ _ (fun i => (τ.space S).obj (G.labels i.out (i.out)ᘁ l)) i y)))) =
      (τ'.glueIso G l).symm
        (DirectSum.lof ℂ _ (fun i => (τ'.space S).obj (G.labels i.out (i.out)ᘁ l)) i
          ((φ'.app S).inv.app _ ((χ.app S).hom.app _ ((φ.app S).hom.app _ y)))) := by
  obtain ⟨e⟩ := SimpleClass.nonempty_dual_out_iso ℂ i ((i.out)ᘁ : C)
  obtain ⟨r, hr⟩ := hF i (SimpleClass.dual ℂ i) (e.hom ▷ i.out ≫ ε_ i.out (i.out)ᘁ)
  obtain ⟨y, rfl⟩ : ∃ y', (τ.space S).map (pairMap G (𝟙 i.out) e.hom (𝟙 l)) y' = y := by
    refine ⟨(τ.space S).map (pairMap G (𝟙 i.out) e.inv (𝟙 l)) y, ?_⟩
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, pairMap_comp, e.inv_hom_id,
      Category.id_comp, Category.id_comp, pairMap_id, CategoryTheory.Functor.map_id,
      ConcreteCategory.id_apply]
  have hr' : e.hom ▷ i.out ≫ ε_ i.out (i.out)ᘁ = F'.data.pairing i _ (χ.mult i _ r) :=
    hr.symm.trans (χ.pairing_mult i _ r).symm
  have h1 := h'.glue_app G l i _ (χ.mult i _ r) e.hom hr'
    ((φ'.app S).inv.app _ ((χ.app S).hom.app _ ((φ.app S).hom.app _ y)))
  rw [φ'.hom_inv_apply] at h1
  rw [← h.glue_app G l i _ r e.hom hr.symm y, χ.glue_app, h1, φ'.inv_hom_apply, φ.app_map,
    χ.app_map]
  exact congrArg (fun z => (τ'.glueIso G l).symm (DirectSum.lof ℂ _
    (fun i => (τ'.space S).obj (G.labels i.out (i.out)ᘁ l)) i z)) (φ'.symm.app_map _ _).symm

/-- The isomorphism of the modular functors extended by `C` which an isomorphism of the
corresponding modular functors of Bakalov and Kirillov gives. -/
def iso (h : Corresponds τ F φ) (h' : Corresponds τ' F' φ')
    (hF : ∀ i j, Function.Surjective (F.data.pairing i j)) (χ : F ⟶ F') :
    ExtendedModularFunctor.Iso τ τ' where
  toSurfaceIso := (φ.trans χ.toSurfaceIso).trans φ'.symm
  glueIso_app {S T a b} G l x i := by
    classical
    obtain ⟨m, rfl⟩ := (τ.glueIso G l).symm.surjective x
    rw [LinearEquiv.apply_symm_apply]
    induction m using DirectSum.induction_on with
    | zero => simp only [map_zero, DirectSum.zero_apply]
    | of j y =>
      refine (congrArg (fun z => τ'.glueIso G l z i)
        (glueIso_symm_lof h h' hF χ G l j y)).trans ?_
      rw [LinearEquiv.apply_symm_apply]
      by_cases hj : j = i
      · subst hj
        rw [DirectSum.lof_apply, DirectSum.of_eq_same]
        rfl
      · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hj), map_zero]
        exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm hj)
    | add m m' hm hm' => rw [map_add, map_add, map_add, DirectSum.add_apply, DirectSum.add_apply,
        map_add, hm, hm']
  sphereIso_app {S n} P l x := by
    refine (h'.sphereIso_app P l _).symm.trans ((congrArg (F'.data.sphereIso P l)
      (φ'.hom_inv_apply S l _)).trans ?_)
    exact (χ.sphereIso_app P l _).trans (h.sphereIso_app P l x)

end Corresponds

omit [RightRigidCategory C] in
/-- An isomorphism of modular functors of Bakalov and Kirillov which induce `θ` is determined by
the isomorphisms of the spaces of surfaces. -/
theorem RibbonFunctor.hom_ext_app {F G : RibbonFunctor θ}
    (hG : ∀ i j, Function.Injective (G.data.pairing i j)) {α β : F ⟶ G}
    (h : ∀ S, α.app S = β.app S) : α = β :=
  RibbonFunctor.Hom.ext (funext h) <| funext fun i => funext fun j => LinearEquiv.ext fun r =>
    hG i j ((α.pairing_mult i j r).trans (β.pairing_mult i j r).symm)

attribute [local instance] ExtendedModularFunctor.category

/-- **The two categories of modular functors are equivalent** if every modular functor on either
side corresponds to one on the other side and the pairings of the symmetric objects are
bijective. -/
theorem exists_equivalence_of_corresponds [IsFusion ℂ C]
    (hF : ∀ (F : RibbonFunctor θ) (i j), Function.Bijective (F.data.pairing i j))
    (h₁ : ∀ τ : ExtendedModularFunctor C θ hθ hC, ∃ F φ, Corresponds τ F φ)
    (h₂ : ∀ F : RibbonFunctor θ, ∃ (τ : ExtendedModularFunctor C θ hθ hC) (φ : _),
      Corresponds τ F φ) :
    ∃ e : ExtendedModularFunctor C θ hθ hC ≌ RibbonFunctor θ, ∀ τ, ∃ φ,
      Corresponds τ (e.functor.obj τ) φ := by
  choose obj φ hφ using h₁
  have hI (F : RibbonFunctor θ) (i j) : Function.Injective (F.data.pairing i j) := (hF F i j).1
  let Φ : ExtendedModularFunctor C θ hθ hC ⥤ RibbonFunctor θ :=
    { obj := obj
      map {τ τ'} ψ := (hφ τ).hom (hφ τ') (hF _) (hF _) ψ
      map_id τ := RibbonFunctor.hom_ext_app (hI _) fun S => by
        change ((φ τ).app S).symm ≪≫ Iso.refl _ ≪≫ (φ τ).app S = Iso.refl _
        simp
      map_comp {τ τ' τ''} ψ ψ' := RibbonFunctor.hom_ext_app (hI _) fun S => by
        change (((φ τ).app S).symm ≪≫ (ψ.app S ≪≫ ψ'.app S)) ≪≫ (φ τ'').app S =
          ((((φ τ).app S).symm ≪≫ ψ.app S) ≪≫ (φ τ').app S) ≪≫
            ((((φ τ').app S).symm ≪≫ ψ'.app S) ≪≫ (φ τ'').app S)
        simp }
  have : Φ.Full :=
    { map_surjective {τ τ'} χ := ⟨(hφ τ).iso (hφ τ') (fun i j => (hF _ i j).2) χ,
        RibbonFunctor.hom_ext_app (hI _) fun S => by
          change (((φ τ).app S).symm ≪≫ (((φ τ).app S ≪≫ χ.app S) ≪≫ ((φ τ').app S).symm)) ≪≫
            (φ τ').app S = χ.app S
          simp⟩ }
  have : Φ.Faithful :=
    { map_injective {τ τ'} ψ ψ' h := ExtendedModularFunctor.Iso.ext <| funext fun S => by
        have h1 : (((φ τ).app S).symm ≪≫ ψ.app S) ≪≫ (φ τ').app S =
            (((φ τ).app S).symm ≪≫ ψ'.app S) ≪≫ (φ τ').app S :=
          congrFun (congrArg (fun χ : RibbonFunctor.Hom _ _ => χ.app) h) S
        have h2 := congrArg (fun e => (φ τ).app S ≪≫ e ≪≫ ((φ τ').app S).symm) h1
        simpa using h2 }
  have : Φ.EssSurj :=
    { mem_essImage F := by
        obtain ⟨τ, ψ, hψ⟩ := h₂ F
        refine ⟨τ, ⟨⟨(hφ τ).hom hψ (hF _) (hF _) (𝟙 τ), hψ.hom (hφ τ) (hF _) (hF _) (𝟙 τ),
          RibbonFunctor.hom_ext_app (hI _) fun S => ?_,
          RibbonFunctor.hom_ext_app (hI _) fun S => ?_⟩⟩⟩
        · change ((((φ τ).app S).symm ≪≫ Iso.refl _) ≪≫ ψ.app S) ≪≫
            (((ψ.app S).symm ≪≫ Iso.refl _) ≪≫ (φ τ).app S) = Iso.refl _
          simp
        · change (((ψ.app S).symm ≪≫ Iso.refl _) ≪≫ (φ τ).app S) ≪≫
            ((((φ τ).app S).symm ≪≫ Iso.refl _) ≪≫ ψ.app S) = Iso.refl _
          simp }
  have : Φ.IsEquivalence := {}
  exact ⟨Φ.asEquivalence, fun τ => ⟨φ τ, hφ τ⟩⟩

end TensorCat.BakalovKirillov
