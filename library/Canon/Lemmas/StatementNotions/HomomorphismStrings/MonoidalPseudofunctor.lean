/-
Monoidal pseudofunctors out of a monoidal bicategory are its monoidal homomorphisms.
-/
import Canon.Lemmas.StatementNotions.HomomorphismStrings.Trifunctors
import Canon.StatementNotions.MonoidalPseudofunctor

/-!
# Monoidal pseudofunctors and monoidal homomorphisms

* `StatementNotions.nonempty_isMonoidalPseudofunctor_iff`: if `P` is the Segal form of a monoidal
  bicategory `M`, then the monoidal pseudofunctors out of `P` are the monoidal homomorphisms out of
  `M`.
-/

universe w₁ v₁ u₁ w v u w' v' u'

noncomputable section

open CategoryTheory Bicategory Opposite Simplicial

namespace StatementNotions

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u} [Bicategory.{w, v} B]
  {M : MonoidalBicategory A} {M' : MonoidalBicategory B} {P : WeakMonoid.{w', v', u'}}

instance (M : MonoidalBicategory A) : Unique (indiscreteTricategory PUnit.{1} M).Obj :=
  inferInstanceAs (Unique PUnit)

/-- A monoidal pseudofunctor, followed by a monoidal homomorphism. -/
def IsMonoidalPseudofunctor.comp {e : P.toFunctor.obj (op ⦋1⦌) ⥤ᵖ A}
    (E : IsMonoidalPseudofunctor P (indiscreteTricategory PUnit.{1} M) e)
    (H : MonoidalHomomorphism M M') :
    IsMonoidalPseudofunctor P (indiscreteTricategory PUnit.{1} M') (e.comp H.toPseudofunctor) where
  toTrifunctor := E.toTrifunctor.image H
  hom_heq := heq_of_eq (congrArg (Pseudofunctor.comp · H.toPseudofunctor) (eq_of_heq E.hom_heq))

/-- The action of a monoidal pseudofunctor on all arrows. -/
theorem IsMonoidalPseudofunctor.edge_eq {e : P.toFunctor.obj (op ⦋1⦌) ⥤ᵖ A}
    (E : IsMonoidalPseudofunctor P (indiscreteTricategory PUnit.{1} M) e)
    (t : CobordismLurie.LabelledSimplex PUnit.{1}) {i j : Fin (t.len + 1)} (ij : i ≤ j) :
    E.edge t ij = (Trifunctor.restrict P.strings t ⟨![i, j], Fin.monotone_iff_le_succ.2 fun p =>
      match p with | 0 => ij⟩).comp e :=
  (E.hom_restrict t ⟨![i, j], Fin.monotone_iff_le_succ.2 fun p => match p with | 0 => ij⟩
    (i := 0) (j := 1) (Fin.zero_le 1)).symm.trans (congrArg (Pseudofunctor.comp _)
      (eq_of_heq E.hom_heq))

/-- Let a monoidal bicategory `M` be given in Segal form, as `P`. A pseudofunctor out of it is
monoidal exactly if it belongs to a monoidal homomorphism. -/
theorem nonempty_isMonoidalPseudofunctor_iff {e : P.toFunctor.obj (op ⦋1⦌) ⥤ᵖ A}
    (E : IsMonoidalPseudofunctor P (indiscreteTricategory PUnit.{1} M) e) (he : e.IsBiequivalence)
    (M' : MonoidalBicategory B) (F : A ⥤ᵖ B) :
    Nonempty (IsMonoidalPseudofunctor P (indiscreteTricategory PUnit.{1} M') (e.comp F)) ↔
      ∃ H : MonoidalHomomorphism M M', H.toPseudofunctor = F := by
  refine ⟨fun ⟨T⟩ => ?_, fun ⟨H, h⟩ => h ▸ ⟨E.comp H⟩⟩
  have h : E.edge ⟨1, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (Fin.zero_le 1) = e := eq_of_heq E.hom_heq
  refine HomomorphismStrings.exists_homomorphism E.toTrifunctor T.toTrifunctor (fun t i j ij => ?_)
    (by rwa [h])
  rw [E.edge_eq, T.edge_eq]
  exact (Pseudofunctor.comp_assoc _ _ _).symm

end StatementNotions
