/-
The double centralizer property says that the canonical functor to the double dual is an
equivalence.
-/
import Canon.Lemmas.TensorCat.DoubleCentralizer.Commutant
import Canon.TensorCat.DoubleDualFunctor

/-!
# The double centralizer property and the double dual

An object of the double dual of a multitensor category `C` with respect to a module category `M` is
a functor `M ⥤ M` that commutes with all module endofunctors of `M`. So the canonical functor from
`C` to the double dual is an equivalence exactly if the action has the double centralizer property.

* `TensorCat.DoubleCentralizer.isDoubleCentralizer_iff`
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

noncomputable section

namespace TensorCat.DoubleCentralizer

section Unit

variable {k : Type w} [Ring k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]

/-- The isomorphism by which a functor `F` commutes with the identity functor is the identity. -/
theorem commute_one {F : M ⥤ M}
    {γ : ∀ (H : ModuleEnd k C M) (n : M), H.toFunctor.obj (F.obj n) ≅ F.obj (H.toFunctor.obj n)}
    (hnat : ∀ {H H' : ModuleEnd k C M} (f : H ⟶ H') (n : M),
      (ModuleEnd.natTrans f).app (F.obj n) ≫ (γ H' n).hom =
        (γ H n).hom ≫ F.map ((ModuleEnd.natTrans f).app n))
    (hmul : ∀ (H H' : ModuleEnd k C M) (n : M), (γ (H ⊗ H') n).hom =
      H.toFunctor.map (γ H' n).hom ≫ (γ H (H'.toFunctor.obj n)).hom) (n : M) :
    (γ (𝟙_ (ModuleEnd k C M)) n).hom = 𝟙 (F.obj n) := by
  have h : (γ (𝟙_ _) n).hom = (γ (𝟙_ _) n).hom ≫ (γ (𝟙_ _) n).hom :=
    (Category.id_comp _).symm.trans ((hnat (λ_ (𝟙_ (ModuleEnd k C M))).hom n).trans
      ((congrArg ((γ (𝟙_ _ ⊗ 𝟙_ _) n).hom ≫ ·) (F.map_id n)).trans
        ((Category.comp_id _).trans (hmul (𝟙_ _) (𝟙_ _) n))))
  exact ((cancel_epi (γ (𝟙_ _) n).hom).1 ((Category.comp_id _).trans h)).symm

end Unit

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultitensor k C] {M : Type u₂} [Category.{v₂} M] [Preadditive M]
  [Linear k M] [MonoidalLeftAction C M] [ActionLinear k C M]

/-- If the canonical functor to the double dual is an equivalence, the action has the double
centralizer property. -/
theorem isDoubleCentralizer_of_isEquivalence [(doubleDualFunctor k C M).IsEquivalence] :
    IsDoubleCentralizer k C M where
  hom_ext h := (doubleDualFunctor k C M).map_injective (ModuleEnd.hom_ext h)
  exists_hom {W Z} η hnat hη := by
    let f : (doubleDualFunctor k C M).obj W ⟶ (doubleDualFunctor k C M).obj Z :=
      ⟨(⟨η, fun _ _ g => hnat g⟩ : actionLeft M W ⟶ actionLeft M Z), fun H n => by
        change μₗ (H : ModuleEnd k C M).toFunctor W n ≫ H.toFunctor.map (η n) =
          η (H.toFunctor.obj n) ≫ μₗ H.toFunctor Z n
        rw [← cancel_mono (δₗ H.toFunctor Z n), Category.assoc, hη H n]
        simp⟩
    exact ⟨(doubleDualFunctor k C M).preimage f, fun n => congrArg
      (fun t => (ModuleEnd.natTrans t).app n) ((doubleDualFunctor k C M).map_preimage f)⟩
  exists_obj F _ _ _ γ hγn hnat hmul := by
    let G : ModuleEnd k (ModuleEnd k C M) M :=
      { toFunctor := F
        additive := inferInstance
        linear := inferInstance
        preservesFiniteColimits := inferInstance
        leftLinear := leftLinearOfIso F γ hnat hγn
          (fun H H' n => (congrArg ((γ (H ⊗ H') n).hom ≫ ·) (F.map_id _)).trans
            ((Category.comp_id _).trans ((hmul H H' n).trans (Category.id_comp _).symm)))
          (fun n => (((Category.id_comp _).trans (F.map_id n)).symm.trans
            (congrArg (· ≫ F.map (𝟙 n)) (commute_one hnat hmul n)).symm)) }
    let e : doubleDualObj k C M ((doubleDualFunctor k C M).objPreimage G) ≅ G :=
      (doubleDualFunctor k C M).objObjPreimageIso G
    exact ⟨_, fun n => ⟨(ModuleEnd.natTrans e.hom).app n, (ModuleEnd.natTrans e.inv).app n,
      congrArg (fun t => (ModuleEnd.natTrans t).app n) e.hom_inv_id,
      congrArg (fun t => (ModuleEnd.natTrans t).app n) e.inv_hom_id⟩,
      fun g => (ModuleEnd.natTrans e.hom).naturality g, fun H n => ModuleEnd.natTrans_μₗ e.hom H n⟩

/-- The action has the double centralizer property exactly if the canonical functor to the double
dual is an equivalence. -/
theorem isDoubleCentralizer_iff :
    IsDoubleCentralizer k C M ↔ (doubleDualFunctor k C M).IsEquivalence := by
  refine ⟨fun h => ?_, fun _ => isDoubleCentralizer_of_isEquivalence⟩
  have : (doubleDualFunctor k C M).Faithful := ⟨fun h' => h.hom_ext fun n =>
    congrArg (fun t => (ModuleEnd.natTrans t).app n) h'⟩
  have : (doubleDualFunctor k C M).Full := ⟨fun f => by
    obtain ⟨φ, hφ⟩ := h.exists_hom (fun n => (ModuleEnd.natTrans f).app n)
      (fun g => (ModuleEnd.natTrans f).naturality g) (fun H n => ModuleEnd.natTrans_μₗ f H n)
    exact ⟨φ, ModuleEnd.hom_ext hφ⟩⟩
  have : (doubleDualFunctor k C M).EssSurj := ⟨fun (G : ModuleEnd k (ModuleEnd k C M) M) => by
    obtain ⟨Z, ψ, hψn, hψH⟩ := h.exists_obj G.toFunctor
      (fun H n => μₗIso G.toFunctor H n)
      (fun H _ _ g => μₗ_naturality_right G.toFunctor H g)
      (fun f n => μₗ_naturality_left G.toFunctor f n)
      (fun H H' n => by
        have h := μₗ_associativity G.toFunctor H H' n
        erw [G.toFunctor.map_id, Category.comp_id, Category.id_comp] at h
        exact h)
    refine ⟨Z, ⟨ModuleEnd.isoMk (NatIso.ofComponents ψ (fun g => hψn g)) fun H n => ?_⟩⟩
    change μₗ (H : ModuleEnd k C M).toFunctor Z n ≫ H.toFunctor.map (ψ n).hom =
      (ψ _).hom ≫ δₗ G.toFunctor H n
    rw [← cancel_mono (μₗ G.toFunctor H n)]
    simp only [Category.assoc, δₗ_comp_μₗ]
    erw [hψH, Category.comp_id, μₗ_comp_δₗ_assoc]
    rfl⟩
  exact { }

end TensorCat.DoubleCentralizer
