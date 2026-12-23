import Canon.Lemmas.ClassicalLanglands.BunG.Descent.Fibred
import Canon.Lemmas.StatementNotions.AmpleGenerator.Equivalence
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup
import Canon.Lemmas.StatementNotions.InducedBundle.Inverse
import Canon.Lemmas.StatementNotions.InducedBundle.Semistable

/-!
# Ample generators and isomorphisms of structure groups

## Main results

* `StatementNotions.IsAmpleGenerator.of_iso_pullbackAlong`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands StackModule

namespace StatementNotions

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {A B : Type u} [CommRing A]
  [HopfAlgebra k A] [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
  {C : Over (Spec (CommRingCat.of k))}

attribute [local instance] isAffineHom_asOver flat_asOver locallyOfFinitePresentation_asOver

/-- **An ample generator pulls back along an isomorphism of structure groups to one.** -/
theorem IsAmpleGenerator.of_iso_pullbackAlong
    (φ : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k)) ⟶
      (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of k))) [IsMonHom φ] [IsIso φ]
    {N : StackModule (Bun.toBase (C := C)
      (G := (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of k))))}
    (hN : IsAmpleGenerator Bun.IsSemistable N) {L : StackModule (Bun.toBase (C := C)
      (G := (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k))))}
    (i : L ≅ N.pullbackAlong (inducedBundle C φ) rfl) : IsAmpleGenerator Bun.IsSemistable L := by
  have : IsMonHom (asIso φ).hom := ‹IsMonHom φ›
  have : IsMonHom (inv φ) := inferInstanceAs (IsMonHom (asIso φ).inv)
  let e := CategoryTheory.Equivalence.mk (inducedBundle C φ) (inducedBundle C (inv φ))
    (exists_iso_inducedBundle_comp (IsIso.hom_inv_id φ)).choose
    (exists_iso_inducedBundle_comp (IsIso.inv_hom_id φ)).choose.symm
  have {a b} (f : a ⟶ b) :
      (e.functor ⋙ Bun.toBase).IsStronglyCartesian ((e.functor ⋙ Bun.toBase).map f) f :=
    inferInstanceAs (Bun.toBase.IsStronglyCartesian (Bun.toBase.map f) f)
  have hP : ObjectProperty.inverseImage Bun.IsSemistable e.functor = Bun.IsSemistable :=
    funext fun a => propext (isSemistable_inducedBundle_iff φ)
  exact hP ▸ hN.of_iso_pullback e (fun M hM => ⟨M.pullbackAlong (inducedBundle C (inv φ)) rfl,
    hM.pullbackAlong _ rfl,
    (nonempty_pullbackAlong_comp_iso (IsIso.hom_inv_id φ) hM).map Iso.symm⟩) i

end StatementNotions

end
