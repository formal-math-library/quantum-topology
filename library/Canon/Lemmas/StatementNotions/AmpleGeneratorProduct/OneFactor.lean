/-
Products of ample generators with one factor.
-/
import Canon.Lemmas.StatementNotions.AmpleGeneratorProduct.ExternalProduct
import Canon.Lemmas.StatementNotions.AmpleGeneratorProduct.GroupIsomorphism

/-!
# Products of ample generators with one factor

## Main results

* `StatementNotions.isProductOfAmpleGenerators_of_isSimple`: for a simple group ample generators are
  products of ample generators.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands

namespace StatementNotions

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {A : Type u} [CommRing A]
  [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A] {C : Over (Spec (CommRingCat.of k))}
  {L : StackModule (Bun.toBase (C := C)
    (G := (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k))))}

attribute [local instance] isAffineHom_asOver flat_asOver locallyOfFinitePresentation_asOver

/-- For a simple group an ample generator is the product of one ample generator. -/
theorem isProductOfAmpleGenerators_of_isSimple
    (hA : LieAlgebra.IsSimple k (HopfAlgebra.PointDerivation k A))
    (hL : IsAmpleGenerator Bun.IsSemistable L) : IsProductOfAmpleGenerators L := by
  let G := (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k))
  let N : StackModule (Bun.toBase (C := C) (G := G)) :=
    L.pullbackAlong (inducedBundle C (𝟙 G)) rfl
  have hN : IsAmpleGenerator Bun.IsSemistable N := hL.of_iso_pullbackAlong (𝟙 G) (Iso.refl _)
  obtain ⟨e⟩ := nonempty_externalProduct_iso (A := fun _ => A) (fun _ => 𝟙 G)
    (N := fun _ => N) hN.1
  obtain ⟨e'⟩ := nonempty_pullbackAlong_comp_iso (Category.id_comp (𝟙 G)) hL.1
  exact ⟨1, fun _ => A, _, _, fun _ => inferInstance, fun _ => 𝟙 G, _, fun _ => N,
    ⟨Fan.IsLimit.mk _ (fun s => s.proj 0)
      (fun s i => (Category.comp_id _).trans (congrArg s.proj (Subsingleton.elim 0 i)))
      fun s m hm => (Category.comp_id m).symm.trans (hm 0)⟩,
    fun _ => ⟨inferInstance, hA, hN⟩, ⟨(e ≪≫ e').symm⟩⟩

end StatementNotions
