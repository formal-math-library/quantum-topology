import Canon.Other.Proofs.Lemmas.Category.LoopedAction.Reduced

/-!
# Loops seen from reduced objects

A map from the action of `a` to a reduced object is the action of a map into the action of the dual,
followed by the contraction of the pair, so precomposing it with the loop of `a` changes nothing.
When the objects with right duals generate, the reflection into reduced objects sends all loops to
identities.

## Main results

* `Canon.LoopedAction.loop_comp_of_isReduced`: maps to reduced objects absorb the loop.
* `Canon.LoopedAction.map_loop_eq_id`: the reflection trivialises the loops.
-/

open CategoryTheory Limits MonoidalCategory ExactPairing

noncomputable section

namespace Canon

universe v u vE uE

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]

attribute [local instance] endofunctorMonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace LoopedAction

variable {E : Type uE} [Category.{vE} E] {act : A ⥤ E ⥤ E} [act.Monoidal] (L : LoopedAction act)

omit [BraidedCategory A] in
/-- Coevaluating and then evaluating a pair acting does nothing. -/
theorem coevaluation_pairEval (a : A) [HasRightDual a] (P : E) :
    (act.obj a).map ((ε act).app P ≫ (act.map (η_ a (aᘁ : A))).app P ≫
        (δ act a (aᘁ : A)).app P) ≫
      (μ act (aᘁ : A) a).app ((act.obj a).obj P) ≫ pairEval act ((act.obj a).obj P) a = 𝟙 _ := by
  have h : η_ a (aᘁ : A) ▷ a ≫ (α_ _ _ _).hom ≫ a ◁ ε_ a (aᘁ : A) ≫ (ρ_ a).hom = (λ_ a).hom := by
    rw [evaluation_coevaluation_assoc]; simp
  have h' : (act.map (η_ a (aᘁ : A) ▷ a)).app P ≫ (act.map (α_ _ _ _).hom).app P ≫
      (act.map (a ◁ ε_ a (aᘁ : A))).app P ≫ (act.map (ρ_ a).hom).app P =
      (act.map (λ_ a).hom).app P := by
    simp only [← NatTrans.comp_app, ← Functor.map_comp, h]
  simp [pairEval, h']

/-- A map from the action of a dualizable object to a reduced object absorbs its loop. -/
theorem loop_comp_of_isReduced_of_hasRightDual (a : A) [HasRightDual a] {P Q : E}
    (hQ : L.IsReduced Q) (g : (act.obj a).obj P ⟶ Q) : (L.loop a).hom.app P ≫ g = g := by
  have hc : (L.loop a).hom.app ((act.obj (aᘁ : A)).obj Q) ≫ (μ act (aᘁ : A) a).app Q ≫
      pairEval act Q a = (μ act (aᘁ : A) a).app Q ≫ pairEval act Q a := by
    rw [← cancel_epi ((δ act (aᘁ : A) a).app Q), δ_μ_app_assoc]
    exact hQ a
  have hg : g = (act.obj a).map (((ε act).app P ≫ (act.map (η_ a (aᘁ : A))).app P ≫
        (δ act a (aᘁ : A)).app P) ≫ (act.obj (aᘁ : A)).map g) ≫
      (μ act (aᘁ : A) a).app Q ≫ pairEval act Q a := by
    rw [Functor.map_comp, Category.assoc, μ_naturality_assoc, pairEval_natural,
      ← Category.assoc ((μ act (aᘁ : A) a).app _), ← Category.assoc, coevaluation_pairEval,
      Category.id_comp]
  obtain ⟨u, hu⟩ : ∃ u : P ⟶ (act.obj (aᘁ : A)).obj Q,
      g = (act.obj a).map u ≫ (μ act (aᘁ : A) a).app Q ≫ pairEval act Q a := ⟨_, hg⟩
  rw [hu, ← reassoc_of% (L.loop_natural a u), hc]

/-- A map from the action of an object to a reduced object absorbs its loop, when the dualizable
objects detect maps out of actions. -/
theorem loop_comp_of_isReduced {a : A} {P Q : E}
    (hgen : ∀ f f' : (act.obj a).obj P ⟶ Q,
      (∀ (V : A) [HasRightDual V] (u : V ⟶ a),
        (act.map u).app P ≫ f = (act.map u).app P ≫ f') → f = f')
    (hQ : L.IsReduced Q) (g : (act.obj a).obj P ⟶ Q) : (L.loop a).hom.app P ≫ g = g :=
  hgen _ _ fun V _ u => by
    have h := congr_app (L.naturality u) P
    rw [NatTrans.comp_app, NatTrans.comp_app] at h
    rw [reassoc_of% h, L.loop_comp_of_isReduced_of_hasRightDual V hQ]

/-- A left adjoint to the inclusion of reduced objects sends loops to identities. -/
theorem map_loop_eq_id {D : Type*} [Category D] {R : E ⥤ D} {ι : D ⥤ E} (adj : R ⊣ ι)
    (hι : ∀ Q, L.IsReduced (ι.obj Q)) {a : A} {P : E}
    (hgen : ∀ {Q : E} (f f' : (act.obj a).obj P ⟶ Q),
      (∀ (V : A) [HasRightDual V] (u : V ⟶ a),
        (act.map u).app P ≫ f = (act.map u).app P ≫ f') → f = f') :
    R.map ((L.loop a).hom.app P) = 𝟙 _ := by
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_unit, adj.homEquiv_unit, CategoryTheory.Functor.map_id]
  exact (adj.unit.naturality ((L.loop a).hom.app P)).symm.trans
    ((L.loop_comp_of_isReduced hgen (hι _) _).trans (Category.comp_id _).symm)

omit [BraidedCategory A] [act.Monoidal] in
/-- In a locally finitely presentable category whose finitely presentable objects have right duals,
these detect maps out of cocontinuous actions. -/
theorem hom_ext_of_hasRightDual [IsLocallyFinitelyPresentable.{v} A]
    (hrigid : ∀ X : A, IsFinitelyPresentable.{v} X → Nonempty (HasRightDual X)) (P : E)
    [PreservesColimitsOfSize.{v, v} (act.flip.obj P)] {a : A} {Q : E}
    (f f' : (act.obj a).obj P ⟶ Q)
    (h : ∀ (V : A) [HasRightDual V] (u : V ⟶ a),
      (act.map u).app P ≫ f = (act.map u).app P ≫ f') : f = f' := by
  have := Cardinal.fact_isRegular_aleph0.{v}
  obtain ⟨G, _, hG⟩ := HasCardinalFilteredGenerator.exists_generator A Cardinal.aleph0.{v}
  obtain ⟨J, _, _, ⟨p⟩⟩ := hG.exists_colimitsOfShape a
  refine (isColimitOfPreserves (act.flip.obj P) p.isColimit).hom_ext fun j => ?_
  have := (hrigid _ (hG.le_isCardinalPresentable _ (p.prop_diag_obj j))).some
  exact h (p.diag.obj j) (p.ι.app j)

end LoopedAction

end Canon

end
