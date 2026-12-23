/-
Graded vector spaces in the matrix model form a semisimple category, for every group.
-/
import Canon.CategoryTheory.Linear.Semisimple
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Mathlib.CategoryTheory.IsomorphismClasses

/-!
# `Vec_G^ω` is a semisimple category

Over a field `k`, and for every group `G`, finite or not, the category `Vec_G^ω` of
finite-dimensional `G`-graded vector spaces is a semisimple category in the sense of
`CategoryTheory.IsSemisimpleCategory`: every object is a finite direct sum of the
one-dimensional objects `δ_g`, which are simple, and idempotents split. Its simple objects up
to isomorphism correspond to the elements of `G`, so they are finite in number exactly when `G`
is finite.

## Main results

* `TensorCat.VecG.isSemisimpleCategory`: `Vec_G^ω` is a semisimple category.
* `TensorCat.VecG.finite_simpleClasses_iff`: the isomorphism classes of simple objects of
  `Vec_G^ω` are finite in number if and only if `G` is finite.
-/

universe u v

open CategoryTheory CategoryTheory.Limits

namespace TensorCat.VecG

variable {k : Type u} [Field k] {G : Type v} [Group G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- Over a field the category `Vec_G^ω` is semisimple, for every group `G`: each object is a
finite direct sum of one-dimensional objects, a non-zero morphism between simple objects is an
isomorphism, and every idempotent splits. -/
theorem isSemisimpleCategory : IsSemisimpleCategory (VecG k ω) := by
  have schur : ∀ {S T : VecG k ω}, (∃ g, S = single k ω g) → (∃ g, T = single k ω g) →
      ∀ t : S ⟶ T, t ≠ 0 → IsIso t := by
    rintro _ _ ⟨g, rfl⟩ ⟨h, rfl⟩ t ht
    exact isIso_of_ne_zero_single t ht
  have : HasZeroObject (VecG k ω) := hasZeroObject_of_hasFiniteBiproducts _
  have : HasBinaryBiproducts (VecG k ω) := hasBinaryBiproducts_of_finite_biproducts _
  exact
    { isSemisimpleObject := fun X => by
        obtain ⟨n, c, b, hb, ⟨e⟩⟩ := exists_bicone_single X
        exact ⟨n, fun a => single k ω (c a), b, fun a => single_simple (c a), hb, ⟨e.symm⟩⟩
      comp_ne_zero := fun {X Y Z} _ _ _ {f g} hf hg hfg => by
        rcases SemisimpleAbelian.eq_zero_or_isIso_of_simple _ schur exists_cover_single f
          with h | h
        · exact hf h
        · exact hg (by rw [← IsIso.inv_hom_id_assoc f g, hfg, comp_zero])
      toIsIdempotentComplete :=
        SemisimpleAbelian.isIdempotentComplete_of_schur _ _ schur exists_cover_single }

/-- The isomorphism classes of simple objects of `Vec_G^ω` are finite in number exactly when the
group `G` is finite: the objects `δ_g` are simple and pairwise non-isomorphic, and every simple
object is isomorphic to one of them. -/
theorem finite_simpleClasses_iff :
    Finite {x : Quotient (isIsomorphicSetoid (VecG k ω)) // Simple x.out} ↔ Finite G := by
  let φ : G → {x : Quotient (isIsomorphicSetoid (VecG k ω)) // Simple x.out} := fun g =>
    ⟨Quotient.mk _ (single k ω g),
      Simple.of_iso (Quotient.mk_out (s := isIsomorphicSetoid _) (single k ω g)).some⟩
  have hinj : Function.Injective φ := fun g h hgh =>
    single_iso_iff.1 (Quotient.exact (congrArg Subtype.val hgh))
  have hsurj : Function.Surjective φ := by
    rintro ⟨x, hx⟩
    obtain ⟨i, hi⟩ := exists_iso_single_of_simple x.out
    refine ⟨x.out.deg i, Subtype.ext ?_⟩
    calc Quotient.mk (isIsomorphicSetoid (VecG k ω)) (single k ω (x.out.deg i))
        = Quotient.mk (isIsomorphicSetoid (VecG k ω)) x.out :=
          Quotient.sound (s := isIsomorphicSetoid (VecG k ω)) ⟨asIso (incl x.out i)⟩
      _ = x := Quotient.out_eq x
  exact ⟨fun _ => Finite.of_injective φ hinj, fun _ => Finite.of_surjective φ hsurj⟩

end TensorCat.VecG
