/-
The basis of a highest weight module by the reversed global elements.
-/
import Canon.Lemmas.Links3.Proofs.QuantumGroup.GlobalVector
import Canon.Lemmas.Links3.QuantumGroup.CanonicalBasisStar

/-!
# The basis `G(b)* v_λ` and the official global basis of `V(λ)`

The proofs use a basis of an integrable highest weight module that consists of the vectors
`G(b)* v_λ`, where `*` is the anti-involution of Lusztig's algebra `f` that fixes the generators and
`b` runs over the labels with `ε_i(b) ≤ ⟨h_i, λ⟩` for all `i`. Because `*` permutes the canonical
basis of `f`, this is the official global basis of `V(λ)`, with other labels.

## Main results

* `Published3.Links.CanonicalBasis.ofOther_rev`: the anti-involutions of the two versions of `f`
  agree.
* `Published3.Links.HighestWeight.range_lowBasis`: the basis is the official global basis.
-/

open QuantumGroup QuantumGroup.IntegrableModule

namespace Published3.Links

variable {I : Type*} (C : CartanDatum I)

/-- The anti-involutions of the two versions of `f` agree. -/
theorem CanonicalBasis.ofOther_rev (x : Canon.NegativeHalf C.toOther) :
    LusztigAlgebraB.ofOther C (Canon.NegativeHalf.rev C.toOther x) =
      LusztigAlgebraB.star C (LusztigAlgebraB.ofOther C x) := by
  induction x using LusztigBialgebra.induction_theta_mul with
  | one => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul c a ha => simp only [map_smul, ha]
  | theta_mul i a ha =>
    rw [Canon.NegativeHalf.rev_mul, map_mul, ha, map_mul, LusztigAlgebraB.star_mul]
    simp

namespace HighestWeight

variable {I : Type} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
  (lam : P) (hlam : W.IsDominant lam)

/-- A vector of the basis of the proofs in the official module `V(λ)`. -/
theorem moduleEquiv_lowBasis
    (c : (Canon.QuantumGroup.crystalLabelling C.toOther).lowLabels (labels W lam)) :
    moduleEquiv W lam hlam (Canon.QuantumGroup.lowBasis C.toOther (labels W lam) c) =
      LusztigAlgebraB.star C
        (LusztigAlgebraB.ofOther C (Canon.NegativeHalf.globalElement C.toOther c)) •
        vector W lam hlam := by
  rw [Canon.QuantumGroup.lowBasis_apply, moduleEquiv_proj, CanonicalBasis.ofOther_rev]

/-- **The bases agree**: under the isomorphism of the modules the basis `G(b)* v_λ` of the proofs is
the official global basis of `V(λ)`. -/
theorem range_lowBasis :
    Set.range ((Canon.QuantumGroup.lowBasis C.toOther (labels W lam)).map
        (moduleEquiv W lam hlam)) = globalBasis W lam hlam := by
  rw [← (canonical_basis_eq_global_basis_proved C).2 P W lam hlam]
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨Module.Basis.ne_zero _ c, _, ?_, moduleEquiv_lowBasis W lam hlam c⟩
    rw [star_mem_canonicalBasis_iff]
    exact CanonicalBasis.ofOther_mem_canonicalBasis C
      ((CanonicalBasis.canonicalBasis_eq_range C.toOther).ge ⟨c, rfl⟩)
  · rintro ⟨hx, b, hb, rfl⟩
    rw [← star_mem_canonicalBasis_iff, ← CanonicalBasis.image_canonicalBasis,
      CanonicalBasis.canonicalBasis_eq_range] at hb
    obtain ⟨_, ⟨c, rfl⟩, hb⟩ := hb
    have hb' : b = LusztigAlgebraB.ofOther C (Canon.NegativeHalf.rev C.toOther
        (Canon.NegativeHalf.globalElement C.toOther c)) := by
      rw [CanonicalBasis.ofOther_rev, ← LusztigAlgebraB.star_star C b, ← hb]
    rw [hb', ← moduleEquiv_proj] at hx ⊢
    by_cases hc : c ∈ (Canon.QuantumGroup.crystalLabelling C.toOther).lowLabels (labels W lam)
    · refine ⟨⟨c, hc⟩, ?_⟩
      rw [Module.Basis.map_apply, Canon.QuantumGroup.lowBasis_apply]
    · refine absurd ?_ hx
      rw [(Canon.QuantumGroup.crystalLabelling C.toOther).projHighestWeight_rev_globalVec _ hc,
        map_zero]

end HighestWeight

end Published3.Links
