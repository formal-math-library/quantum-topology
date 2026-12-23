/-
The inverse of a bimodule functor whose underlying functor is an equivalence of categories.
-/
import Canon.Lemmas.PrTensor.BalancedUniversal
import Canon.Lemmas.TensorCat.DeligneGenerators
import Canon.Lemmas.TensorCat.RightModuleMop
import Canon.PrTensor.CenteredComposite

/-!
# Inverses of bimodule functors

The inverse of an equivalence of categories whose functor is a bimodule functor is again a
bimodule functor, and unit and counit are bimodule transformations. So the bimodule functors that
are equivalences in the bicategory of bimodule categories, or of centered bimodule categories, are
those whose underlying functors are equivalences of categories.

* `Published5Lemmas.inverseBimoduleFunctor F`: the inverse bimodule functor.
* `Published5Lemmas.exists_inverse_bimodCatB`, `Published5Lemmas.exists_inverse_centeredBimod`:
  inverses up to isomorphism in the two bicategories.
-/

namespace Published5Lemmas

open CategoryTheory MonoidalCategory

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

open TensorCat (BimoduleCategory BimoduleFunctor inverseLeftLinear inverseRightLinear)

open TensorCat.BimoduleCategory (middleAssocIso)

universe w v u

section general

variable {C D : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D]
variable {M N : Type u} [Category.{v} M] [Category.{v} N]
  [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [MonoidalLeftAction C N] [MonoidalRightAction D N]

/-- The counit of an equivalence of right module categories commutes with the lineators. -/
theorem map_δᵣ_inverse_comp_counit (e : M ≌ N) [e.functor.RightLinear D] (n : N) (d : D) :
    letI := inverseRightLinear (A := D) e
    e.functor.map (δᵣ e.inverse n d) ≫ δᵣ e.functor (e.inverse.obj n) d ≫
      e.counit.app n ⊵ᵣ d = e.counit.app (n ⊙ᵣ d) := by
  let _ := inverseRightLinear (A := D) e
  rw [TensorCat.counit_isRightLinear e n d, Functor.RightLinear.δᵣ_comp_μᵣ_assoc,
    ← e.functor.map_comp_assoc, Functor.RightLinear.δᵣ_comp_μᵣ, e.functor.map_id]
  exact Category.id_comp _

/-- The unit of an equivalence of right module categories commutes with the lineators. -/
theorem unit_comp_map_δᵣ_comp_δᵣ_inverse (e : M ≌ N) [e.functor.RightLinear D] (m : M) (d : D) :
    letI := inverseRightLinear (A := D) e
    e.unit.app (m ⊙ᵣ d) ≫ e.inverse.map (δᵣ e.functor m d) ≫
      δᵣ e.inverse (e.functor.obj m) d = e.unit.app m ⊵ᵣ d := by
  let _ := inverseRightLinear (A := D) e
  rw [← TensorCat.unit_isRightLinear e m d, Category.assoc, Category.assoc,
    ← e.inverse.map_comp_assoc, Functor.RightLinear.μᵣ_comp_δᵣ, e.inverse.map_id]
  exact (congrArg (e.unit.app m ⊵ᵣ d ≫ μᵣ e.inverse (e.functor.obj m) d ≫ ·)
    (Category.id_comp _)).trans ((congrArg (e.unit.app m ⊵ᵣ d ≫ ·)
      (Functor.RightLinear.μᵣ_comp_δᵣ e.inverse (e.functor.obj m) d)).trans (Category.comp_id _))

/-- The inverse of an equivalence of categories that is compatible with the middle associators is
compatible with them. -/
theorem middle_inverse [BimoduleCategory C D M] [BimoduleCategory C D N] (e : M ≌ N)
    [e.functor.LeftLinear C] [e.functor.RightLinear D]
    (h : ∀ (c : C) (m : M) (d : D),
      e.functor.map (middleAssocIso c m d).hom ≫ δₗ e.functor c (m ⊙ᵣ d) ≫
          (c ⊴ₗ δᵣ e.functor m d) =
        δᵣ e.functor (c ⊙ₗ m) d ≫ (δₗ e.functor c m ⊵ᵣ d) ≫
          (middleAssocIso c (e.functor.obj m) d).hom) (c : C) (n : N) (d : D) :
    letI := inverseLeftLinear (C := C) e
    letI := inverseRightLinear (A := D) e
    e.inverse.map (middleAssocIso c n d).hom ≫ δₗ e.inverse c (n ⊙ᵣ d) ≫
        (c ⊴ₗ δᵣ e.inverse n d) =
      δᵣ e.inverse (c ⊙ₗ n) d ≫ (δₗ e.inverse c n ⊵ᵣ d) ≫
        (middleAssocIso c (e.inverse.obj n) d).hom := by
  let _ : e.inverse.LeftLinear C := inverseLeftLinear e
  let _ : e.inverse.RightLinear D := inverseRightLinear e
  have hl : ∀ n : N, e.functor.map (δₗ e.inverse c n) ≫ δₗ e.functor c (e.inverse.obj n) ≫
      c ⊴ₗ e.counit.app n = e.counit.app (c ⊙ₗ n) :=
    fun n => TensorCat.map_δₗ_inverse_comp_counit e c n
  have hr : ∀ n : N, e.functor.map (δᵣ e.inverse n d) ≫ δᵣ e.functor (e.inverse.obj n) d ≫
      e.counit.app n ⊵ᵣ d = e.counit.app (n ⊙ᵣ d) := fun n => map_δᵣ_inverse_comp_counit e n d
  apply e.functor.map_injective
  rw [← cancel_mono (δₗ e.functor c (e.inverse.obj n ⊙ᵣ d) ≫
    c ⊴ₗ (δᵣ e.functor (e.inverse.obj n) d ≫ e.counit.app n ⊵ᵣ d))]
  trans e.counit.app ((c ⊙ₗ n) ⊙ᵣ d) ≫ (middleAssocIso c n d).hom
  · rw [e.functor.map_comp, e.functor.map_comp, Category.assoc, Category.assoc,
      δₗ_naturality_right_assoc, ← MonoidalLeftAction.actionHomRight_comp, hr, hl]
    exact e.counit.naturality (middleAssocIso c n d).hom
  · have hm := h c (e.inverse.obj n) d
    rw [e.functor.map_comp, e.functor.map_comp, Category.assoc, Category.assoc,
      MonoidalLeftAction.actionHomRight_comp, reassoc_of% hm, δᵣ_naturality_left_assoc]
    have hn := PrTensorLemmas.actionHomRight_actionHomLeft_middleAssocIso_hom c
      (q := e.functor.obj (e.inverse.obj n)) (q' := n) (e.counit.app n) d
    rw [← hn, ← MonoidalRightAction.comp_actionHomLeft_assoc,
      ← MonoidalRightAction.comp_actionHomLeft_assoc, Category.assoc, hl, reassoc_of% hr]

variable {k : Type w} [Field k] [Preadditive M] [Linear k M] [Preadditive N] [Linear k N]
  [BimoduleCategory C D M] [BimoduleCategory C D N]

/-- The inverse of a bimodule functor whose underlying functor is an equivalence of categories. -/
noncomputable def inverseBimoduleFunctor (F : BimoduleFunctor k C D M N)
    [F.toFunctor.IsEquivalence] : BimoduleFunctor k C D N M :=
  let e := F.toFunctor.asEquivalence
  let _ : e.functor.LeftLinear C := F.leftLinear
  let _ : e.functor.RightLinear D := F.rightLinear
  { toFunctor := e.inverse
    leftLinear := inverseLeftLinear e
    rightLinear := inverseRightLinear e
    isRightExactLinear := by
      have : e.functor.Additive := F.isRightExactLinear.1
      have : e.functor.Linear k := F.isRightExactLinear.2.1
      exact ⟨inferInstance, inferInstance, inferInstance⟩
    middle := fun c n d => middle_inverse e F.middle c n d }

/-- A bimodule functor followed by its inverse is isomorphic to the identity. -/
theorem nonempty_id_iso_comp_inverse (F : BimoduleFunctor k C D M N)
    [F.toFunctor.IsEquivalence] :
    Nonempty (BimoduleFunctor.id k C D M ≅ F.comp (inverseBimoduleFunctor F)) := by
  let e := F.toFunctor.asEquivalence
  let _ : e.functor.LeftLinear C := F.leftLinear
  let _ : e.functor.RightLinear D := F.rightLinear
  let η : BimoduleFunctor.id k C D M ⟶ F.comp (inverseBimoduleFunctor F) :=
    ⟨e.unit, fun c m => (Category.id_comp _).trans
      (TensorCat.unit_comp_map_δₗ_comp_δₗ_inverse e c m).symm,
      fun m d => (Category.id_comp _).trans (unit_comp_map_δᵣ_comp_δᵣ_inverse e m d).symm⟩
  have : IsIso η := TensorCat.BimoduleFunctor.isIso_of_isIso_val η (inferInstanceAs (IsIso e.unit))
  exact ⟨asIso η⟩

/-- The inverse of a bimodule functor followed by the functor is isomorphic to the identity. -/
theorem nonempty_inverse_comp_iso_id (F : BimoduleFunctor k C D M N)
    [F.toFunctor.IsEquivalence] :
    Nonempty ((inverseBimoduleFunctor F).comp F ≅ BimoduleFunctor.id k C D N) := by
  let e := F.toFunctor.asEquivalence
  let _ : e.functor.LeftLinear C := F.leftLinear
  let _ : e.functor.RightLinear D := F.rightLinear
  let η : (inverseBimoduleFunctor F).comp F ⟶ BimoduleFunctor.id k C D N :=
    ⟨e.counit, fun c n => (Category.assoc _ _ _).trans
      ((TensorCat.map_δₗ_inverse_comp_counit e c n).trans (Category.comp_id _).symm),
      fun n d => (Category.assoc _ _ _).trans
      ((map_δᵣ_inverse_comp_counit e n d).trans (Category.comp_id _).symm)⟩
  have : IsIso η :=
    TensorCat.BimoduleFunctor.isIso_of_isIso_val η (inferInstanceAs (IsIso e.counit))
  exact ⟨asIso η⟩

end general

open PrTensor

variable {k : Type u} [Field k]

/-- A morphism of bimodule categories whose underlying functor is an equivalence of categories has
an inverse up to isomorphism. -/
theorem exists_inverse_bimodCatB {A B : TensCat k} {M N : BimodCatB A B} (F : M ⟶ N)
    (hF : F.toBimoduleFunctor.toFunctor.IsEquivalence) :
    ∃ G : N ⟶ M, Nonempty (F ≫ G ≅ 𝟙 M) ∧ Nonempty (G ≫ F ≅ 𝟙 N) := by
  obtain ⟨η⟩ := nonempty_id_iso_comp_inverse F.toBimoduleFunctor
  obtain ⟨ε⟩ := nonempty_inverse_comp_iso_id F.toBimoduleFunctor
  exact ⟨⟨inverseBimoduleFunctor F.toBimoduleFunctor,
    inferInstanceAs (Limits.PreservesColimitsOfSize.{u, u}
      F.toBimoduleFunctor.toFunctor.asEquivalence.inverse)⟩,
    ⟨⟨η.inv, η.hom, η.inv_hom_id, η.hom_inv_id⟩⟩, ⟨⟨ε.hom, ε.inv, ε.hom_inv_id, ε.inv_hom_id⟩⟩⟩

/-- A morphism of centered bimodule categories whose underlying functor is an equivalence of
categories has an inverse up to isomorphism. -/
theorem exists_inverse_centeredBimod {A B : BrTensCat k} {C D : CentralAlg A B}
    {M N : CenteredBimod C D} (F : M ⟶ N)
    (hF : F.toHom.toBimoduleFunctor.toFunctor.IsEquivalence) :
    ∃ G : N ⟶ M, Nonempty (F ≫ G ≅ 𝟙 M) ∧ Nonempty (G ≫ F ≅ 𝟙 N) := by
  obtain ⟨G, ⟨η⟩, ⟨ε⟩⟩ := exists_inverse_bimodCatB F.toHom hF
  refine ⟨⟨G, fun p n => ?_⟩, ⟨⟨η.hom, η.inv, η.hom_inv_id, η.inv_hom_id⟩⟩,
    ⟨⟨ε.hom, ε.inv, ε.hom_inv_id, ε.inv_hom_id⟩⟩⟩
  let f := F.toHom.toBimoduleFunctor.toFunctor
  let g := G.toBimoduleFunctor.toFunctor
  let c := (C.functor.obj p).1
  let d := (D.functor.obj p).1
  let e (n : N.carrier) : f.obj (g.obj n) ⟶ n := ε.hom.1.app n
  have : IsIso (e n ⊵ᵣ d) := ⟨ε.inv.1.app n ⊵ᵣ d,
    (MonoidalRightAction.comp_actionHomLeft ..).symm.trans
      ((congrArg (fun t : G ≫ F.toHom ⟶ G ≫ F.toHom => t.1.app n ⊵ᵣ d) ε.hom_inv_id).trans
        (MonoidalRightAction.id_actionHomLeft ..)),
    (MonoidalRightAction.comp_actionHomLeft ..).symm.trans
      ((congrArg (fun t : 𝟙 N.toBimodCatB ⟶ 𝟙 N.toBimodCatB => t.1.app n ⊵ᵣ d)
        ε.inv_hom_id).trans (MonoidalRightAction.id_actionHomLeft ..))⟩
  have hl : f.map (δₗ g c n) ≫ δₗ f c (g.obj n) ≫ c ⊴ₗ e n = e (c ⊙ₗ n) :=
    (Category.assoc _ _ _).symm.trans ((ε.hom.2.1 c n).trans (Category.comp_id _))
  have hr : f.map (δᵣ g n d) ≫ δᵣ f (g.obj n) d ≫ e n ⊵ᵣ d = e (n ⊙ᵣ d) :=
    (Category.assoc _ _ _).symm.trans ((ε.hom.2.2 n d).trans (Category.comp_id _))
  have hF' := F.centering_comm p (g.obj n)
  apply f.map_injective
  rw [← cancel_mono (δᵣ f (g.obj n) d ≫ e n ⊵ᵣ d)]
  change f.map (g.map (N.centering p n).hom ≫ δᵣ g n d) ≫ _ =
    f.map (δₗ g c n ≫ (M.centering p (g.obj n)).hom) ≫ _
  rw [f.map_comp, f.map_comp, Category.assoc, Category.assoc, hr, reassoc_of% hF',
    ← N.actionHomRight_comp_centering p (e n), reassoc_of% hl]
  exact ε.hom.1.naturality (N.centering p n).hom

end Published5Lemmas
