/-
The pseudofunctors that are the equivariantization.
-/
import Canon.Lemmas.Bicategory.PointwiseEquivalence
import Canon.Lemmas.Links2.Proofs.TensorCat.RepFunctor
import Canon.Lemmas.TensorCat.Gauging.Correspondence.EquivalenceContainingRep
import Canon.Lemmas.TensorCat.Gauging.Correspondence.Equivariantization

/-!
# The equivariantization is one pseudofunctor up to equivalence

A pseudofunctor from braided `G`-crossed fusion categories to braided fusion categories containing
`Rep(G)` is the equivariantization, in the sense of `TensorCat.IsEquivariantizationFunctor`, exactly
when it is equivalent to the pseudofunctor `X ↦ X^G`.

## Main results

* `TensorCat.Gauging.isEquivariantizationFunctor_iff`
-/

noncomputable section

open CategoryTheory MonoidalCategory Bicategory
open Functor.LaxMonoidal
open scoped CategoryTheory.Bicategory Pseudofunctor.StrongTrans

universe w v u

namespace TensorCat.Gauging

variable {k : Type w} [Field k] [CharZero k] {G : Type w} [Group G] [Finite G]
  {Φ : BraidedGCrossedFusion.{w, w, v, u} k G ⥤ᵖ BraidedFusionContainingRep.{w, v, max u v w} k G}

/-- Two ways to carry the image of a vector along isomorphisms agree when both give the same
vector. -/
theorem comparison_agree {C : Type*} [Category C] {D : Type*} [Category D] (F : C ⥤ D) {U E R : C}
    {U' E' E'' R' : D} {a : U' ⟶ F.obj U} {x : U ⟶ E} {t : E ⟶ R} {s : F.obj R ⟶ R'}
    {j : F.obj E ⟶ E'} {c : E' ⟶ E''} {t' : E'' ⟶ R'} {y : U ⟶ R} {y' : U' ⟶ R'} {x' : U' ⟶ E''}
    (h₁ : x ≫ t = y) (h₂ : (a ≫ F.map y) ≫ s = y') (h₃ : a ≫ F.map x ≫ j ≫ c = x')
    (h₄ : x' ≫ t' = y') : (a ≫ F.map x) ≫ F.map t ≫ s = (a ≫ F.map x) ≫ j ≫ c ≫ t' := by
  subst h₁ h₃
  rw [← h₂] at h₄
  simpa using h₄.symm

/-- The image of a vector, transported back along isomorphisms that match the vectors. -/
theorem comparison_transport {C : Type*} [Category C] {D : Type*} [Category D] (F : C ⥤ D)
    {U E R : C} {U' E' E'' R' : D} {a : U' ⟶ F.obj U} {y : U ⟶ R} {s : F.obj R ⟶ R'}
    {y' : U' ⟶ R'} (t : E ≅ R) (t' : E'' ≅ R') (j : E' ≅ F.obj E) {c : E' ⟶ E''}
    (h₁ : (a ≫ F.map y) ≫ s = y') (h₂ : j.hom ≫ F.map t.hom ≫ s = c ≫ t'.hom) :
    a ≫ F.map (y ≫ t.inv) ≫ j.inv ≫ c = y' ≫ t'.inv := by
  rw [(Iso.eq_comp_inv t').2 h₂.symm, ← h₁]
  simp [← F.map_comp_assoc]

/-- Identities in a composite may be left out. -/
theorem comp_identities_iff {C : Type*} [Category C] {P Q R S : C} {l : P ⟶ S} {a : P ⟶ Q}
    {b : Q ⟶ R} {c : R ⟶ S} :
    l ≫ 𝟙 S = a ≫ 𝟙 Q ≫ b ≫ 𝟙 R ≫ c ≫ 𝟙 S ↔ l = a ≫ b ≫ c := by
  simp

/-- An equivariantization pseudofunctor is equivalent to `X ↦ X^G`. -/
theorem equivalent_of_isEquivariantizationFunctor (h : IsEquivariantizationFunctor Φ) :
    Bicategory.Equivalent _ Φ (equivariantization (k := k) (G := G)) := by
  obtain ⟨e, he, hobj, εX, hε, i, hmon, hnat, hcomp, hid, hemb⟩ := h
  choose θ hθ hθv using fun X => (hε X).exists_iso (Equivariantization.repFunctor_vec X)
  let app (X : BraidedGCrossedFusion.{w, w, v, u} k G) :
      Φ.obj X ⟶ Equivariantization.obj X :=
    { functor := e X
      braided :=
        { toMonoidal := he X
          braided := fun A B => by
            obtain ⟨b, hb, hμ⟩ := (hobj X).2.2.2
            obtain rfl := (Published2.Links.TensorCat.isEquivariantBraiding_iff_eq _ b).1 hb
            exact hμ A B }
      isTensorFunctor := (hobj X).1
      compIso := θ X
      compIso_monoidal := hθ X }
  let nat {X X' : BraidedGCrossedFusion.{w, w, v, u} k G} (F : X ⟶ X') :
      Φ.map F ≫ app X' ≅ app X ≫ Equivariantization.map F :=
    BraidedFusionContainingRep.isoMk (i X X' F) (hmon X X' F) fun V => by
      have := F.isTensorFunctor.additive
      have := F.isTensorFunctor.linear
      have h₁ := (Equivariantization.repFunctor_vec X).map_mapIso
        (Equivariantization.repFunctor_vec X') F.η_γ V
      have key : F.functor.map ((θ X).hom.app V).1 ≫
          ((Equivariantization.repIso F).hom.app V).1 =
            ((i X X' F).inv.app ((Φ.obj X).embedding.obj V)).1 ≫
              ((e X').map ((Φ.map F).compIso.hom.app V)).1 ≫ ((θ X').hom.app V).1 :=
        (((hε X).comp_mapFunctor F.η_γ).2.1 V _).1 (LinearMap.ext fun x =>
          comparison_agree F.functor (hθv X V x) (h₁ x) (hemb X X' F V x) (hθv X' V x))
      exact Equivariant.hom_ext ((Iso.eq_inv_comp ((Equivariant.forget X'.crossed.action).mapIso
        ((i X X' F).app ((Φ.obj X).embedding.obj V)))).1 key)
  let σ : Φ ⟶ equivariantization (k := k) (G := G) :=
    { app := app
      naturality := nat
      naturality_naturality := fun {X X' F F'} τ => BraidedFusionContainingRep.hom₂_ext
        (NatTrans.ext (funext fun A => Equivariant.hom_ext (hnat X X' F F' τ A)))
      naturality_id := fun X => BraidedFusionContainingRep.hom₂_ext
        (NatTrans.ext (funext fun A => Equivariant.hom_ext
          (((Category.comp_id _).trans (hid X A)).trans ((Category.comp_id _).symm.trans
            (congrArg (_ ≫ ·) (Category.comp_id _).symm)))))
      naturality_comp := fun {X X' X''} F F' => BraidedFusionContainingRep.hom₂_ext
        (NatTrans.ext (funext fun A => Equivariant.hom_ext
          (comp_identities_iff.2 (hcomp X X' X'' F F' A)))) }
  refine Pseudofunctor.StrongTrans.equivalent_of_app σ fun X => ?_
  have : (σ.app X).functor.IsEquivalence := (hobj X).2.1
  exact BraidedFusionContainingRep.isEquivalence_of_isEquivalence_functor (σ.app X)

/-- A pseudofunctor equivalent to `X ↦ X^G` is the equivariantization. -/
theorem isEquivariantizationFunctor_of_equivalent
    (h : Bicategory.Equivalent _ Φ (equivariantization (k := k) (G := G))) :
    IsEquivariantizationFunctor Φ := by
  obtain ⟨σ, τ, ⟨a⟩, ⟨c⟩⟩ := h
  have hE (X : BraidedGCrossedFusion.{w, w, v, u} k G) : (σ.app X).functor.IsEquivalence :=
    (CategoryTheory.Equivalence.mk (σ.app X).functor (τ.app X).functor
      ⟨(a.hom.as.app X).app, (a.inv.as.app X).app,
        congrArg (fun t => (t.as.app X).app) a.hom_inv_id,
        congrArg (fun t => (t.as.app X).app) a.inv_hom_id⟩
      ⟨(c.hom.as.app X).app, (c.inv.as.app X).app,
        congrArg (fun t => (t.as.app X).app) c.hom_inv_id,
        congrArg (fun t => (t.as.app X).app) c.inv_hom_id⟩).isEquivalence_functor
  let e (X : BraidedGCrossedFusion.{w, w, v, u} k G) :
      (Φ.obj X).carrier ⥤ Equivariant X.crossed.action := (σ.app X).functor
  let he (X : BraidedGCrossedFusion.{w, w, v, u} k G) : (e X).Monoidal :=
    (σ.app X).braided.toMonoidal
  let θ (X : BraidedGCrossedFusion.{w, w, v, u} k G) :
      repFunctor (k := k) X.crossed.action ≅ (Φ.obj X).embedding ⋙ e X := (σ.app X).compIso.symm
  have hθ (X : BraidedGCrossedFusion.{w, w, v, u} k G) : NatTrans.IsMonoidal (θ X).hom := by
    have : NatTrans.IsMonoidal (σ.app X).compIso.hom := (σ.app X).compIso_monoidal
    exact inferInstanceAs (NatTrans.IsMonoidal (σ.app X).compIso.inv)
  have hv (X : BraidedGCrossedFusion.{w, w, v, u} k G) :=
    Published2.Links.TensorCat.isRepEmbeddingVia_of_iso (Equivariantization.repFunctor_vec X) (θ X)
  let i (X X' : BraidedGCrossedFusion.{w, w, v, u} k G) (F : X ⟶ X') :
      (Φ.map F).functor ⋙ e X' ≅ e X ⋙ BraidedGCrossed.Hom.equivariantFunctor F :=
    ⟨(σ.naturality F).hom.app, (σ.naturality F).inv.app,
      congrArg BraidedFusionContainingRep.Hom₂.app (σ.naturality F).hom_inv_id,
      congrArg BraidedFusionContainingRep.Hom₂.app (σ.naturality F).inv_hom_id⟩
  refine ⟨e, he, fun X => ⟨(σ.app X).isTensorFunctor, hE X, ⟨_, hv X⟩,
      X.crossed.equivariantBraidedCategory,
      fun A B g W hW j => X.crossed.whiskerRight_comp_equivariantBraiding A B hW j,
      fun A B => (σ.app X).braided.braided A B⟩, _, hv, i,
    fun X X' F => (σ.naturality F).hom.isMonoidal, fun X X' F F' τ A => ?_,
    fun X X' X'' F F' A => ?_, fun X A => ?_, fun X X' F V x => ?_⟩
  · exact congrArg (fun t => (t.app.app A).1) (σ.naturality_naturality τ)
  · exact comp_identities_iff.1 (congrArg (fun t => (t.app.app A).1) (σ.naturality_comp F F'))
  · have h := congrArg (fun t => (t.app.app A).1) (σ.naturality_id X)
    exact (Category.comp_id _).symm.trans (h.trans ((congrArg (_ ≫ ·) (Category.comp_id _)).trans
      (Category.comp_id _)))
  · have := F.isTensorFunctor.additive
    have := F.isTensorFunctor.linear
    exact comparison_transport F.functor
      ((Equivariant.forget X.crossed.action).mapIso ((σ.app X).compIso.app V))
      ((Equivariant.forget X'.crossed.action).mapIso ((σ.app X').compIso.app V))
      ((Equivariant.forget X'.crossed.action).mapIso ((i X X' F).app _))
      ((Equivariantization.repFunctor_vec X).map_mapIso
        (Equivariantization.repFunctor_vec X') F.η_γ V x)
      (congrArg Subtype.val ((σ.naturality F).hom.comm V))

/-- **The equivariantization is one pseudofunctor up to equivalence**: a pseudofunctor is the
equivariantization exactly when it is equivalent to `X ↦ X^G`. -/
theorem isEquivariantizationFunctor_iff :
    IsEquivariantizationFunctor Φ ↔
      Bicategory.Equivalent _ Φ (@equivariantization k _ _ G _ _) :=
  ⟨equivalent_of_isEquivariantizationFunctor, isEquivariantizationFunctor_of_equivalent⟩

end TensorCat.Gauging

end
