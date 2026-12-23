import Canon.Lemmas.DrinfeldCenter.CentralizerForget
import Canon.Lemmas.ModularExtension.Relative.MonoidalIso

/-!
# Functors to the Drinfeld centre with isomorphic underlying functors

Let `G` and `G'` be braided functors from `P` to the Drinfeld centre of `F`, such that every object
of `F` is a retract of the underlying object of some `G' X`. The half-braidings of the values of `G`
and `G'` are determined by the underlying monoidal functors, so a monoidal isomorphism between these
is an isomorphism in the centre: `TensorCat.DrinfeldCenter.monoidallyIso_of_forget`.
-/

universe v v₁ u u₁

namespace TensorCat

namespace DrinfeldCenter

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {F : Type u} [Category.{v} F] [MonoidalCategory F]

/-- A morphism that commutes with the half-braidings at an object commutes with them at every
retract. -/
theorem whiskerRight_comp_halfBraiding_of_retract {Y Y' : DrinfeldCenter F}
    (g : (forget F).obj Y ⟶ (forget F).obj Y') {U V : F} (r : Retract U V)
    (h : g ▷ V ≫ (halfBraiding Y' V).hom = (halfBraiding Y V).hom ≫ V ◁ g) :
    g ▷ U ≫ (halfBraiding Y' U).hom = (halfBraiding Y U).hom ≫ U ◁ g := by
  calc g ▷ U ≫ (halfBraiding Y' U).hom
      = g ▷ U ≫ (forget F).obj Y' ◁ r.i ≫ (forget F).obj Y' ◁ r.r ≫ (halfBraiding Y' U).hom := by
        rw [← whiskerLeft_comp_assoc, r.retract, whiskerLeft_id, Category.id_comp]
    _ = (forget F).obj Y ◁ r.i ≫ (g ▷ V ≫ (halfBraiding Y' V).hom) ≫
          r.r ▷ (forget F).obj Y' := by
        rw [halfBraiding_naturality Y' r.r, ← whisker_exchange_assoc, Category.assoc]
    _ = (forget F).obj Y ◁ r.i ≫ (halfBraiding Y V).hom ≫ r.r ▷ (forget F).obj Y ≫ U ◁ g := by
        rw [h, Category.assoc, whisker_exchange]
    _ = (halfBraiding Y U).hom ≫ U ◁ g := by
        rw [← halfBraiding_naturality_assoc Y r.r, ← whiskerLeft_comp_assoc, r.retract,
          whiskerLeft_id, Category.id_comp]

variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P] [BraidedCategory P]

/-- The half-braiding of a value of a braided functor at the underlying object of another value. -/
theorem halfBraiding_obj_obj (G : P ⥤ DrinfeldCenter F) [G.Braided] (X Y : P) :
    (halfBraiding (G.obj X) ((G ⋙ forget F).obj Y)).hom =
      μ (G ⋙ forget F) X Y ≫ (G ⋙ forget F).map (β_ X Y).hom ≫ δ (G ⋙ forget F) Y X := by
  have h : (β_ (G.obj X) (G.obj Y)).hom = μ G X Y ≫ G.map (β_ X Y).hom ≫ δ G Y X := by
    rw [Functor.LaxBraided.braided_assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  have h1 := congrArg (forget F).map h
  rw [forget_map_braiding_hom, Functor.map_comp, Functor.map_comp] at h1
  exact h1.trans (congrArg₂ (fun a b => a ≫ (forget F).map (G.map (β_ X Y).hom) ≫ b)
    (Category.id_comp _).symm (Category.comp_id _).symm)

/-- A monoidal isomorphism between the underlying functors of two braided functors to the centre
commutes with the half-braidings. -/
theorem whiskerRight_comp_halfBraiding_of_isMonoidal (G G' : P ⥤ DrinfeldCenter F) [G.Braided]
    [G'.Braided] (hdom : ∀ U : F, ∃ X : P, Nonempty (Retract U ((forget F).obj (G'.obj X))))
    (θ : G ⋙ forget F ≅ G' ⋙ forget F) [NatTrans.IsMonoidal θ.hom] (X : P) (U : F) :
    θ.hom.app X ▷ U ≫ (halfBraiding (G'.obj X) U).hom =
      (halfBraiding (G.obj X) U).hom ≫ U ◁ θ.hom.app X := by
  obtain ⟨Y, ⟨r⟩⟩ := hdom U
  refine whiskerRight_comp_halfBraiding_of_retract (Y := G.obj X) (Y' := G'.obj X)
    (θ.hom.app X) r ?_
  let H := G ⋙ forget F
  let H' := G' ⋙ forget F
  have hθ (A B : P) : μ H A B ≫ θ.hom.app (A ⊗ B) = (θ.hom.app A ⊗ₘ θ.hom.app B) ≫ μ H' A B :=
    NatTrans.IsMonoidal.tensor A B
  have hδ (A B : P) : θ.hom.app (A ⊗ B) ≫ δ H' A B = δ H A B ≫ (θ.hom.app A ⊗ₘ θ.hom.app B) := by
    rw [← cancel_epi (μ H A B), reassoc_of% hθ, Functor.Monoidal.μ_δ, Functor.Monoidal.μ_δ_assoc]
    exact Category.comp_id _
  have h1 : (θ.hom.app X ⊗ₘ θ.hom.app Y) ≫ μ H' X Y ≫ H'.map (β_ X Y).hom ≫ δ H' Y X =
      (μ H X Y ≫ H.map (β_ X Y).hom ≫ δ H Y X) ≫ (θ.hom.app Y ⊗ₘ θ.hom.app X) := by
    rw [← reassoc_of% hθ, ← θ.hom.naturality_assoc, hδ, Category.assoc, Category.assoc]
  rw [← cancel_epi ((forget F).obj (G.obj X) ◁ θ.hom.app Y)]
  refine (Category.assoc _ _ _).symm.trans ((congrArg₂ (· ≫ ·)
    (MonoidalCategory.tensorHom_def' (θ.hom.app X) (θ.hom.app Y)).symm
      (halfBraiding_obj_obj G' X Y)).trans (h1.trans ?_))
  rw [MonoidalCategory.tensorHom_def]
  refine (congrArg (· ≫ _) (halfBraiding_obj_obj G X Y).symm).trans ?_
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (halfBraiding_naturality (G.obj X) (θ.hom.app Y)).symm)).trans (Category.assoc _ _ _)

/-- **Braided functors to the centre with isomorphic underlying functors.**  Let every object of `F`
be a retract of the underlying object of some `G' X`. Two braided functors `G` and `G'` to the
Drinfeld centre of `F` are monoidally isomorphic when the underlying functors are. -/
theorem monoidallyIso_of_forget {G G' : P ⥤ DrinfeldCenter F} [G.Braided] [G'.Braided]
    (hdom : ∀ U : F, ∃ X : P, Nonempty (Retract U ((forget F).obj (G'.obj X))))
    (h : Functor.MonoidallyIso (G ⋙ forget F) (G' ⋙ forget F)) : Functor.MonoidallyIso G G' := by
  obtain ⟨θ, hθ⟩ := h
  let t (X : P) : G.obj X ⟶ G'.obj X :=
    homMk (θ.hom.app X) (whiskerRight_comp_halfBraiding_of_isMonoidal G G' hdom θ X)
  have (X : P) : IsIso (t X) :=
    have : IsIso ((forget F).map (t X)) := inferInstanceAs (IsIso (θ.hom.app X))
    isIso_of_reflects_iso (t X) (forget F)
  refine ⟨NatIso.ofComponents (fun X => asIso (t X)) fun f => hom_ext (θ.hom.naturality f), ?_⟩
  constructor
  · exact hom_ext ((congrArg (· ≫ _) (Category.id_comp _).symm).trans
      (hθ.unit.trans (Category.id_comp _)))
  · intro X Y
    exact hom_ext ((congrArg (· ≫ _) (Category.id_comp _).symm).trans
      ((hθ.tensor X Y).trans (congrArg (_ ≫ ·) (Category.id_comp _))))

end DrinfeldCenter

end TensorCat
