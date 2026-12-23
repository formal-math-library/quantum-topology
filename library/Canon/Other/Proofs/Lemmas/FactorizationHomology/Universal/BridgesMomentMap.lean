import Canon.Other.Proofs.FactorizationHomology.MomentMap
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.InternalEnd
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.Basic
import Canon.Other.Proofs.Lemmas.FactorizationHomology.BoundaryAction

/-!
# The moment map of a surface from a looped action

When the loops of a looped action are at values the loops of the marked disc round the puncture, the
contraction at the distinguished object is the component of the quantum moment map, so the algebra
map which gives the contractions on evaluation is a quantum moment map.

## Main results

* `Canon.MarkedInterval.BoundaryAction.contraction_distinguished`
* `Canon.MarkedInterval.BoundaryAction.isQuantumMomentMap_of_contraction`
-/

open CategoryTheory Limits MonoidalCategory MonObj

noncomputable section

namespace Canon.MarkedInterval.BoundaryAction

universe w v u uE uS

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {S : Type uS} [TopologicalSpace S] {o : SurfaceOrientation S}
  {E : Type uE} [Category.{v} E] [Preadditive E] [Linear k E]

attribute [local instance] endofunctorMonoidalCategory

section Evaluation

variable {I : MarkedInterval o} {σ : DiscCocone k A E o} (T : BoundaryAction I σ)

/-- At the distinguished object the inverse associativity of the action is that of the slide. -/
theorem δ_distinguished (a b : A) :
    letI := T.monoidal
    (Functor.OplaxMonoidal.δ T.act a b).app σ.distinguished =
      (T.insertion.tensorIso a b).inv := by
  let := T.monoidal
  rw [← cancel_mono (T.insertion.tensorIso a b).hom, Iso.inv_hom_id, ← T.μ_distinguished a b]
  exact δ_μ_app ..

/-- The oplax unit of the action at the distinguished object forgets an empty disc. -/
theorem η_distinguished :
    letI := T.monoidal
    (Functor.OplaxMonoidal.η T.act).app σ.distinguished = T.insertion.unitIso.hom := by
  let := T.monoidal
  rw [← cancel_mono T.insertion.unitIso.inv, Iso.hom_inv_id, ← T.ε_distinguished]
  exact η_ε_app ..

/-- The internal endomorphisms of the distinguished object, with their evaluation, are the moduli
algebra. -/
theorem isEvaluation_algebra {G : E ⥤ A} (adj : T.act.flip.obj σ.distinguished ⊣ G) :
    letI := T.monoidal
    T.IsEvaluation (RightActionEnd.algebra adj) (RightActionEnd.ev adj σ.distinguished) := by
  let := T.monoidal
  refine ⟨fun c => ?_, ?_, ?_⟩
  · have h := (adj.homEquiv c σ.distinguished).symm.bijective
    rwa [show ⇑(adj.homEquiv c σ.distinguished).symm = fun f : c ⟶ G.obj σ.distinguished =>
      (T.act.map f).app σ.distinguished ≫ RightActionEnd.ev adj σ.distinguished from
        funext fun f => adj.homEquiv_counit c σ.distinguished f] at h
  · exact (RightActionEnd.transpose_ev adj _).trans T.η_distinguished
  · refine (RightActionEnd.actOn_ev adj σ.distinguished).trans ?_
    rw [T.δ_distinguished]
    rfl

end Evaluation

section Puncture

variable [T2Space S] {d : DiscEmbeddings o 1}
  {σ : DiscCocone k A E (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl)}
  (T : d.punctureInterval.BoundaryAction σ)

/-- When loops at values are the loops of the marked disc, the contraction at the distinguished
object is the component of the quantum moment map. -/
theorem contraction_distinguished :
    letI := T.monoidal
    ∀ (L : LoopedAction T.act),
      (∀ {r : ℕ} (e : DiscEmbeddings
          (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r) (a : A)
          (X : Fin r → A),
        (L.loop a).hom.app (σ.value.obj e X) = (T.insertion.loopIso e a X).hom) →
      ∀ (V : A) [HasRightDual V], L.contraction σ.distinguished V =
        (T.insertion.tensorIso (Vᘁ : A) V).inv ≫ T.insertion.momentComponent V := by
  let := T.monoidal
  intro L hL V _
  have hloop : (L.loop V).hom.app ((T.act.obj (Vᘁ : A)).obj σ.distinguished) =
      (T.act.obj V).map (T.insertion.markedValue (Vᘁ : A)).hom ≫
        (T.insertion.loopIso d.punctureInterval.disc V (Fin.cons (Vᘁ : A) Fin.elim0)).hom ≫
        (T.act.obj V).map (T.insertion.markedValue (Vᘁ : A)).inv := by
    rw [← hL, ← Category.assoc, (L.loop V).hom.naturality, Category.assoc, ← Functor.map_comp,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
  simp only [LoopedAction.contraction, JoinCoconeIso.momentComponent, hloop,
    T.δ_distinguished, T.μ_distinguished, T.η_distinguished, Category.assoc]

/-- An algebra map which gives the contractions on evaluation is a quantum moment map. -/
theorem isQuantumMomentMap_of_contraction :
    letI := T.monoidal
    ∀ (L : LoopedAction T.act),
      (∀ {r : ℕ} (e : DiscEmbeddings
          (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r) (a : A)
          (X : Fin r → A),
        (L.loop a).hom.app (σ.value.obj e X) = (T.insertion.loopIso e a X).hom) →
      ∀ {G : E ⥤ A} (adj : T.act.flip.obj σ.distinguished ⊣ G) (F : CoendAlgebra A)
        (f : F.toMon ⟶ RightActionEnd.algebra adj),
        (∀ (V : A) [HasRightDual V], (T.act.map (F.ι V ≫ f.hom)).app σ.distinguished ≫
            RightActionEnd.ev adj σ.distinguished = L.contraction σ.distinguished V) →
        T.IsQuantumMomentMap (RightActionEnd.algebra adj) F f := by
  let := T.monoidal
  intro L hL G adj F f hf
  exact ⟨_, T.isEvaluation_algebra adj, fun V _ =>
    (hf V).trans (T.contraction_distinguished L hL V)⟩

end Puncture

end Canon.MarkedInterval.BoundaryAction

end
