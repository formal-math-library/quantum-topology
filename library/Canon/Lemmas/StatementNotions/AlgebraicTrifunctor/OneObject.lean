/-
Trifunctors between tricategories with one object.
-/
import Canon.Lemmas.StatementNotions.AlgebraicTrifunctor.NerveEquivalence
import Canon.Lemmas.StatementNotions.HomomorphismStrings.Trifunctors

/-!
# Trifunctors between tricategories with one object

* `StatementNotions.AlgebraicTrifunctor.exists_hom_eq_iff`: they are the monoidal homomorphisms.
-/

universe w v u w' v' u'

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace StatementNotions.AlgebraicTrifunctor

/-- **Trifunctors between tricategories with one object are monoidal homomorphisms**: a
pseudofunctor between monoidal bicategories belongs to a trifunctor exactly if it belongs to a
monoidal homomorphism. -/
theorem exists_hom_eq_iff {A : Type u} [Bicategory.{w, v} A] {B : Type u'} [Bicategory.{w', v'} B]
    (M : MonoidalBicategory A) (M' : MonoidalBicategory B) (F : A ⥤ᵖ B) :
    (∃ G : AlgebraicTrifunctor (indiscreteTricategory PUnit.{1} M)
      (indiscreteTricategory PUnit.{1} M') fun a => a, G.hom ⟨⟩ ⟨⟩ = F) ↔
      ∃ H : MonoidalHomomorphism M M', H.toPseudofunctor = F := by
  let E := SegalTricategory.evaluation (indiscreteTricategory PUnit.{1} M)
  constructor
  · rintro ⟨G, rfl⟩
    exact HomomorphismStrings.exists_homomorphism E (E.comp G) (fun _ _ _ _ => rfl)
      (SegalTricategory.CoherentString.isBiequivalence_arrow
        (𝒯 := indiscreteTricategory PUnit.{1} M) fun _ => PUnit.unit)
  · rintro ⟨H, rfl⟩
    obtain ⟨G, h, -⟩ := exists_nerveEquivalence_hom_eq (E.image H)
      (F := fun _ _ => H.toPseudofunctor) fun v => Bicategory.Equivalence.id _
    exact ⟨G, congrFun (congrFun h ⟨⟩) ⟨⟩⟩

end StatementNotions.AlgebraicTrifunctor
