import Canon.Other.Proofs.Lemmas.FactorizationHomology.BoundaryAction
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Criterion.Universal

/-!
# Acting on the distinguished object and the value at the marked disc

Acting on the distinguished object is the value at the marked disc, naturally in the acting object,
so the right adjoint of that value is one of acting on the distinguished object.

## Main results

* `Canon.MarkedInterval.BoundaryAction.exists_adjunction_distinguished`
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.MarkedInterval.BoundaryAction

universe w v u uE uS

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A] {E : Type uE}
  [Category.{v} E] [Preadditive E] [Linear k E] {S : Type uS} [TopologicalSpace S]
  {o : SurfaceOrientation S} {I : MarkedInterval o}
  {σ : DiscCocone k A E o} (T : BoundaryAction I σ)

/-- A right adjoint of the value at the marked disc is one of acting on the distinguished object. -/
theorem exists_adjunction_distinguished {G : E ⥤ A} (adj : σ.oneDisc I.disc ⊣ G) :
    Nonempty (T.act.flip.obj σ.distinguished ⊣ G) := by
  let P : A ⥤ (Fin 1 → A) := DiscTuple.prepend A 0 ⋙ (evaluation _ _).obj Fin.elim0
  let i : T.act.flip.obj σ.distinguished ≅ P ⋙ (σ.value 1).obj ⟨I.disc⟩ :=
    NatIso.ofComponents (fun a => T.insertion.markedValue a) fun f => T.markedValue_natural f
  let j : P ≅ DiscTuple.update (fun _ => 𝟙_ A) 0 :=
    NatIso.ofComponents
      (fun a => Pi.isoMk fun n => eqToIso (by
        obtain rfl : n = 0 := Subsingleton.elim n 0
        exact (Function.update_self (β := fun _ => A) (0 : Fin 1) a fun _ => 𝟙_ A).symm))
      fun {a b} f => by
        funext n
        obtain rfl : n = 0 := Subsingleton.elim n 0
        simp [P, DiscTuple.update, DiscTuple.prepend]
        erw [Fin.cases_zero, eqToIso.hom, eqToIso.hom, eqToHom_trans_assoc]
        exact (Category.id_comp _).symm
  exact ⟨adj.ofNatIsoLeft (i ≪≫ Functor.isoWhiskerRight j _).symm⟩

end Canon.MarkedInterval.BoundaryAction

end
