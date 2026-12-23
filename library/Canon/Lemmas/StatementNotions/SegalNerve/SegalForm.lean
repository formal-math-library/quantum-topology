/-
The monoidal pseudofunctors out of a monoidal bicategory in Segal form.
-/
import Canon.Lemmas.StatementNotions.HomomorphismStrings.MonoidalPseudofunctor
import Canon.Lemmas.StatementNotions.SegalNerve.Segal

/-!
# The Segal form of a monoidal bicategory

* `StatementNotions.exists_isMonoidalPseudofunctor_iff`: every monoidal bicategory has a Segal form,
  and the monoidal pseudofunctors out of this are its monoidal homomorphisms.
-/

universe w v u w' v' u'

open CategoryTheory Bicategory Opposite Simplicial
open StatementNotions.SegalTricategory (CoherentString)

namespace StatementNotions

/-- Every monoidal bicategory `M` has a Segal form `P`. A pseudofunctor from `M` to a monoidal
bicategory is monoidal on `P` exactly if it belongs to a monoidal homomorphism. -/
theorem exists_isMonoidalPseudofunctor_iff {A : Type u} [Bicategory.{w, v} A]
    (M : MonoidalBicategory A) :
    ∃ (P : WeakMonoid.{w, max v w, max u v w}) (e : P.toFunctor.obj (op ⦋1⦌) ⥤ᵖ A),
      e.IsBiequivalence ∧
      Nonempty (IsMonoidalPseudofunctor P (indiscreteTricategory PUnit.{1} M) e) ∧
      ∀ {B : Type u'} [Bicategory.{w', v'} B] (M' : MonoidalBicategory B) (F : A ⥤ᵖ B),
        Nonempty (IsMonoidalPseudofunctor P (indiscreteTricategory PUnit.{1} M') (e.comp F)) ↔
          ∃ H : MonoidalHomomorphism M M', H.toPseudofunctor = F :=
  have E := CoherentString.isMonoidalPseudofunctor_arrow (indiscreteTricategory PUnit.{1} M)
  have he := CoherentString.isBiequivalence_arrow (𝒯 := indiscreteTricategory PUnit.{1} M)
    fun _ => default
  ⟨_, _, he, ⟨E⟩, fun M' F => nonempty_isMonoidalPseudofunctor_iff E he M' F⟩

end StatementNotions
