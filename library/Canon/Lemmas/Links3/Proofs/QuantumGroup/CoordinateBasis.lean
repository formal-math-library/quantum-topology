import Canon.Lemmas.QuantumGroup.OqSL2.Basic
import Canon.Other.Proofs.Lemmas.QuantumGroup.CoordinateSL2.Basis

/-!
# Kashiwara's basis of the quantum coordinate algebra of `SL(2)`

The quantum coordinate algebra `Canon.CoordinateSL2 q` is the official one, `QuantumGroup.OqSL2`:
the isomorphism `Published3.Links.CoordinateBasis.equiv` takes generators to generators. It takes
the monomials `Canon.CoordinateSL2.basisMonomial` to the members of Kashiwara's canonical basis.
-/

noncomputable section

namespace Published3.Links.CoordinateBasis

open Canon QuantumGroup
open Canon.CoordinateSL2 (gen Rel eq_of_rel basisMonomial)

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- The generators of the official algebra satisfy the relations of the other one. -/
theorem eq_of_rel_oqSL2 ⦃x y : OqSL2 R q⦄ (h : Rel q OqSL2.a OqSL2.b OqSL2.c OqSL2.d x y) :
    x = y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact OqSL2.c_mul_a
  · exact OqSL2.d_mul_b
  · exact OqSL2.b_mul_a
  · exact OqSL2.d_mul_c
  · exact OqSL2.b_mul_c.symm
  · rw [OqSL2.b_mul_c]
    exact OqSL2.a_mul_d
  · rw [OqSL2.b_mul_c]
    exact OqSL2.d_mul_a

/-- The homomorphism to the official quantum coordinate algebra that takes generators to
generators. -/
def toOqSL2 : CoordinateSL2 q →ₐ[R] OqSL2 R q :=
  CoordinateSL2.lift OqSL2.a OqSL2.b OqSL2.c OqSL2.d (eq_of_rel_oqSL2 q)

/-- The homomorphism from the official quantum coordinate algebra that takes generators to
generators. -/
def ofOqSL2 : OqSL2 R q →ₐ[R] CoordinateSL2 q :=
  OqSL2.lift q (gen .a) (gen .b) (gen .c) (gen .d) (eq_of_rel .c_a) (eq_of_rel .d_b)
    (eq_of_rel .b_a) (eq_of_rel .d_c) (eq_of_rel .c_b).symm
    (by rw [eq_of_rel (q := q) .a_d]; exact add_sub_cancel_right _ _)
    (by rw [eq_of_rel (q := q) .d_a, eq_of_rel (q := q) .c_b]; exact add_sub_cancel_right _ _)

/-- The isomorphism of the quantum coordinate algebra with the official one that takes generators
to generators. -/
def equiv : CoordinateSL2 q ≃ₐ[R] OqSL2 R q :=
  AlgEquiv.ofAlgHom (toOqSL2 q) (ofOqSL2 q)
    (OqSL2.algHom_ext (by simp [toOqSL2, ofOqSL2, CoordinateSL2.values])
      (by simp [toOqSL2, ofOqSL2, CoordinateSL2.values])
      (by simp [toOqSL2, ofOqSL2, CoordinateSL2.values])
      (by simp [toOqSL2, ofOqSL2, CoordinateSL2.values]))
    (CoordinateSL2.algHom_ext fun x => by
      obtain rfl | rfl | rfl | rfl := x.eq_or <;>
        simp [toOqSL2, ofOqSL2, CoordinateSL2.values])

/-- The isomorphism takes generators to generators. -/
theorem equiv_gen :
    equiv q (gen .a) = OqSL2.a ∧ equiv q (gen .b) = OqSL2.b ∧
      equiv q (gen .c) = OqSL2.c ∧ equiv q (gen .d) = OqSL2.d :=
  ⟨CoordinateSL2.lift_gen .., CoordinateSL2.lift_gen .., CoordinateSL2.lift_gen ..,
    CoordinateSL2.lift_gen ..⟩

/-- **Kashiwara's basis.** Under the isomorphism of the quantum coordinate algebra with the
official one that takes generators to generators, the basis monomials are exactly the members of
Kashiwara's canonical basis. -/
theorem basisMonomial_agreement :
    Set.range (fun i => equiv q (basisMonomial i)) = OqSL2.kashiwaraBasis R q := by
  obtain ⟨ha, hb, hc, hd⟩ := equiv_gen q
  rw [show (fun i => equiv q (basisMonomial i)) = equiv q ∘ basisMonomial from rfl, Set.range_comp,
    CoordinateSL2.range_basisMonomial]
  ext x
  constructor
  · rintro ⟨_, ⟨l, m, n, rfl⟩ | ⟨l, m, n, hm, rfl⟩, rfl⟩
    · exact .inl ⟨l, m, n, by simp only [map_mul, map_pow, ha, hb, hc]⟩
    · exact .inr ⟨l, m, n, hm, by simp only [map_mul, map_pow, hd, hb, hc]⟩
  · rintro (⟨l, m, n, rfl⟩ | ⟨l, m, n, hm, rfl⟩)
    · exact ⟨_, .inl ⟨l, m, n, rfl⟩, by simp only [map_mul, map_pow, ha, hb, hc]⟩
    · exact ⟨_, .inr ⟨l, m, n, hm, rfl⟩, by simp only [map_mul, map_pow, hd, hb, hc]⟩

end Published3.Links.CoordinateBasis
