/-
Classes of module equivalences as monoidal isomorphisms of transported functors.
-/
import Canon.Lemmas.TensorCat.Picard.TransportAutomorphisms
import Canon.Lemmas.TensorCat.Picard.ModuleFunctorBasic
import Canon.Lemmas.TensorCat.Picard.ModuleFunctors

/-!
# Classes of module equivalences and transports

Over a non-degenerate category, module equivalences of module categories with transports are
equal up to isomorphism exactly when they carry the same monoidal isomorphism, and every
monoidal isomorphism is carried once some equivalence exists.

* `TensorCat.SemisimpleModuleCat.TransportIso.carries_of_bimoduleIso`: isomorphic module
  functors carry the same.
* `TensorCat.SemisimpleModuleCat.TransportIso.nonempty_iso_of_carries`: **faithfulness**.
* `TensorCat.SemisimpleModuleCat.TransportIso.exists_equivalence_carries`: **fullness**.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.OplaxRightLinear

universe w v u

namespace SemisimpleModuleCat

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  {M N : SemisimpleModuleCat k C}

/-- A natural isomorphism of module functors that commutes with the left lineators is an
isomorphism of bimodule functors. -/
theorem nonempty_iso_of_leftLinearIso {F G : M.toBimod ⟶ N.toBimod} (hF : IsModuleFunctor F)
    (hG : IsModuleFunctor G) (φ : (underlying F) ≅ (underlying G))
    (h : ∀ (a : C.carrier) (m : M.carrier),
      δₗ (underlying F) a m ≫ a ⊴ₗ φ.hom.app m = φ.hom.app (a ⊙ₗ m) ≫ δₗ (underlying G) a m) :
    Nonempty (F ≅ G) := by
  have h' : ∀ (a : C.carrier) (m : M.carrier),
      δₗ (underlying G) a m ≫ a ⊴ₗ φ.inv.app m = φ.inv.app (a ⊙ₗ m) ≫ δₗ (underlying F) a m := by
    intro a m
    rw [← cancel_epi (φ.hom.app (a ⊙ₗ m)), ← reassoc_of% h a m]
    rw [← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id_app,
      MonoidalLeftAction.actionHomRight_id, Category.comp_id, Iso.hom_inv_id_app_assoc]
  refine ⟨⟨⟨φ.hom, h, fun m d => ?_⟩, ⟨φ.inv, h', fun m d => ?_⟩, ?_, ?_⟩⟩
  · rw [hF m d, hG m d]
    exact h d m
  · rw [hF m d, hG m d]
    exact h' d m
  · exact Subtype.ext φ.hom_inv_id
  · exact Subtype.ext φ.inv_hom_id

namespace TransportIso

variable {L L' : C.carrier ⥤ C.carrier} [L.Monoidal] [L'.Monoidal] {eM : M.TransportIso L}
  {eN : N.TransportIso L'}

/-- Isomorphic bimodule functors carry the same transformations. -/
theorem carries_of_bimoduleIso {F G : M.toBimod ⟶ N.toBimod} (i : F ≅ G) {τ : L ⟶ L'}
    (h : Carries (underlying F) eM eN τ) : Carries (underlying G) eM eN τ :=
  h.of_iso ⟨i.hom.1, i.inv.1, congrArg Subtype.val i.hom_inv_id,
    congrArg Subtype.val i.inv_hom_id⟩ fun x m => i.hom.2.1 x m

variable [IsAlgClosed k] [IsFusion k C.carrier] [M.alphaMinus.IsEquivalence]

/-- **Module equivalences that carry the same transformation are isomorphic.** -/
theorem nonempty_iso_of_carries (hC : HasTrivialMugerCenter C.carrier) [L'.IsEquivalence]
    [N.alphaMinus.IsEquivalence] {F G : M.toBimod ⟶ N.toBimod} (hF : IsModuleFunctor F)
    (hG : IsModuleFunctor G) [(underlying F).IsEquivalence] [(underlying G).IsEquivalence] {τ : L ⟶ L'}
    (h : Carries (underlying F) eM eN τ) (h' : Carries (underlying G) eM eN τ) : Nonempty (F ≅ G) := by
  obtain ⟨_, _, _⟩ : IsRightExactLinear k (underlying F) := F.isRightExactLinear
  obtain ⟨_, _, _⟩ : IsRightExactLinear k (underlying G) := G.isRightExactLinear
  let e := (underlying F).asEquivalence
  let : e.functor.LeftLinear C.carrier := F.leftLinear
  have : e.functor.Additive := ‹(underlying F).Additive›
  have : e.functor.Linear k := ‹(underlying F).Linear k›
  let : e.inverse.LeftLinear C.carrier := inverseLeftLinear e
  let : (e.functor ⋙ e.inverse).LeftLinear C.carrier := leftLinearComp e.functor e.inverse
  let : (e.inverse ⋙ e.functor).LeftLinear C.carrier := leftLinearComp e.inverse e.functor
  let : (e.inverse ⋙ (underlying G)).LeftLinear C.carrier := leftLinearComp e.inverse (underlying G)
  let : (𝟭 M.carrier).LeftLinear C.carrier := leftLinearId
  let : (𝟭 N.carrier).LeftLinear C.carrier := leftLinearId
  obtain ⟨σ, -, hσ⟩ := exists_carries e.inverse eN eM
  -- `F` followed by its inverse is the identity, so `σ` inverts `τ`
  have hMc : Carries (𝟭 M.carrier) eM eM (τ ≫ σ.hom) :=
    (Carries.comp (F := e.functor) h hσ).of_iso e.unitIso.symm fun a m => by
      have hu := unit_comp_map_δₗ_comp_δₗ_inverse e a m
      change (e.inverse.map (δₗ e.functor a m) ≫ δₗ e.inverse a (e.functor.obj m)) ≫
        a ⊴ₗ e.unitInv.app m = e.unitInv.app (a ⊙ₗ m) ≫ 𝟙 (a ⊙ₗ m)
      rw [← cancel_epi (e.unit.app (a ⊙ₗ m)), ← Category.assoc (e.unit.app _), hu,
        ← MonoidalLeftAction.actionHomRight_comp]
      simp
  have h1 : τ ≫ σ.hom = 𝟙 L := hMc.unique (Carries.id eM)
  have h2 : σ.hom ≫ τ = 𝟙 L' := by
    have h3 : σ.inv = τ := by
      rw [← Category.comp_id τ, ← σ.hom_inv_id, reassoc_of% h1]
    rw [← h3, Iso.hom_inv_id]
  have hH : Carries (e.inverse ⋙ (underlying G)) eN eN (𝟙 L') := h2 ▸ Carries.comp hσ h'
  obtain ⟨ψ, hψ⟩ := exists_iso_id_of_carries_id hC eN (e.inverse ⋙ (underlying G))
    ⟨inferInstance, inferInstance, Limits.comp_preservesFiniteColimits _ _⟩ hH
  let φ : (underlying G) ≅ (underlying F) :=
    (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight e.unitIso (underlying G) ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft e.functor ψ ≪≫ Functor.rightUnitor _
  refine (nonempty_iso_of_leftLinearIso hG hF φ fun a m => ?_).map Iso.symm
  have hu := unit_comp_map_δₗ_comp_δₗ_inverse e a m
  have hp := hψ a (e.functor.obj m)
  rw [δₗ_leftLinearComp] at hp
  change δₗ (underlying G) a m ≫ a ⊴ₗ (𝟙 _ ≫ (underlying G).map (e.unit.app m) ≫ 𝟙 _ ≫
      ψ.hom.app (e.functor.obj m) ≫ 𝟙 _) =
    (𝟙 _ ≫ (underlying G).map (e.unit.app (a ⊙ₗ m)) ≫ 𝟙 _ ≫
      ψ.hom.app (e.functor.obj (a ⊙ₗ m)) ≫ 𝟙 _) ≫ δₗ e.functor a m
  simp only [Category.id_comp, Category.comp_id, MonoidalLeftAction.actionHomRight_comp,
    Category.assoc]
  rw [← δₗ_naturality_right_assoc, ← hu]
  simp only [Functor.map_comp, Category.assoc, Functor.comp_obj] at hp ⊢
  rw [hp]
  congr 1
  exact ψ.hom.naturality (δₗ e.functor a m)

/-- **Every monoidal isomorphism is carried**, once one module equivalence exists. -/
theorem exists_equivalence_carries [CharZero k] (hC : HasTrivialMugerCenter C.carrier)
    [L.IsEquivalence] [N.alphaMinus.Full] [N.alphaMinus.Faithful] (eM : M.TransportIso L)
    (eN : N.TransportIso L') (h : M.IsEquivalent N) (τ : L ≅ L') [NatTrans.IsMonoidal τ.hom] :
    ∃ F : M.toBimod ⟶ N.toBimod, IsModuleFunctor F ∧ (underlying F).IsEquivalence ∧
      Carries (underlying F) eM eN τ.hom := by
  obtain ⟨F₀, hF₀, hF₀'⟩ := h
  have : (underlying F₀).IsEquivalence := hF₀'
  obtain ⟨τ₀, _, hτ₀⟩ := exists_carries (underlying F₀) eM eN
  have : NatTrans.IsMonoidal (τ ≪≫ τ₀.symm).hom :=
    inferInstanceAs (NatTrans.IsMonoidal (τ.hom ≫ τ₀.inv))
  obtain ⟨g, hg, hc⟩ := exists_autoequivalence_carries hC eM (τ ≪≫ τ₀.symm)
  let E := M.alphaMinus.obj g
  let F := moduleFunctor (M := M) (N := M) E.toFunctor
    ⟨E.additive, E.linear, E.preservesFiniteColimits⟩
  have : E.toFunctor.IsEquivalence := isEquivalence_alphaMinus_obj hg
  refine ⟨F ≫ F₀, isModuleFunctor_comp (isModuleFunctor_moduleFunctor _ _) hF₀,
    inferInstanceAs (E.toFunctor ⋙ (underlying F₀)).IsEquivalence, ?_⟩
  have hcomp := Carries.comp hc hτ₀
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id] at hcomp
  exact hcomp

end TransportIso

end SemisimpleModuleCat

end TensorCat
