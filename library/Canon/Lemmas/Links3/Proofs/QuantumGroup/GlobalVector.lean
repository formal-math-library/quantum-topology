/-
The global bases of a highest weight module in the two parts of the library.
-/
import Canon.Crystal.GlobalBasis.Proofs
import Canon.Lemmas.Links3.Proofs.QuantumGroup.CanonicalBasis
import Canon.Lemmas.Links3.Proofs.QuantumGroup.LusztigLattice
import Canon.Other.Proofs.Lemmas.QuantumGroup.GenericTensorBound

/-!
# The vectors `G(b) v_λ` and the official global basis of `V(λ)`

The proofs index the global basis of Lusztig's algebra `f` by the crystal `B(∞)` and use the vectors
`G(b) v_λ` of an integrable highest weight module. Under the isomorphism of the modules those that
do not vanish are exactly the members of the official global basis of `V(λ)`, each for one label.

## Main results

* `Published3.Links.HighestWeight.bijOn_globalVector`
* `Published3.Links.HighestWeight.globalVector_eq_zero_iff`
-/

open QuantumGroup QuantumGroup.IntegrableModule

namespace Published3.Links.HighestWeight

variable {I : Type} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
  (lam : P) (hlam : W.IsDominant lam)

/-- The isomorphism of the modules on the images of the elements of Lusztig's algebra `f`. -/
theorem moduleEquiv_proj (x : Canon.NegativeHalf C.toOther) :
    moduleEquiv W lam hlam
        (Canon.QuantumGroup.projHighestWeight C.toOther (labels W lam) x) =
      LusztigAlgebraB.ofOther C x • vector W lam hlam :=
  RootForm.ofOther_proj C (labels W lam) x

/-- The vectors `G(b) v_λ` for the labels `b` that survive in `V(λ)` are linearly independent. -/
theorem linearIndependent_globalVector (D : Canon.CartanDatum I) (m : I → ℕ) :
    LinearIndependent (RatFunc ℚ) fun b : (Canon.QuantumGroup.crystalLabelling D).surviving m =>
      Canon.QuantumGroup.globalVector D m b :=
  ((Canon.QuantumGroup.crystalLabelling D).isNearlyOrthonormal_projHighestWeight_globalVec
    (Canon.QuantumGroup.crystalLabelling_isCompatible D) m).linearIndependent

/-- The vector `G(b) v_λ` vanishes exactly for the labels `b` that do not survive in `V(λ)`. -/
theorem globalVector_eq_zero_iff {D : Canon.CartanDatum I} (m : I → ℕ)
    (b : Canon.NegativeHalf.GlobalLabel D) :
    Canon.QuantumGroup.globalVector D m b = 0 ↔
      b ∉ (Canon.QuantumGroup.crystalLabelling D).surviving m :=
  ⟨fun h hb => (linearIndependent_globalVector D m).ne_zero ⟨b, hb⟩ h,
    (Canon.QuantumGroup.crystalLabelling D).projHighestWeight_globalVec _⟩

/-- **The global bases agree**: under the isomorphism of the modules the vectors `G(b) v_λ` of the
proofs, for the labels `b` that survive in `V(λ)`, are the members of the official global basis of
`V(λ)`, each for one label. -/
theorem bijOn_globalVector :
    Set.BijOn (fun b => moduleEquiv W lam hlam
        (Canon.QuantumGroup.globalVector C.toOther (labels W lam) b))
      ((Canon.QuantumGroup.crystalLabelling C.toOther).surviving (labels W lam))
      (globalBasis W lam hlam) := by
  have hmem (b) : LusztigAlgebraB.ofOther C (Canon.NegativeHalf.globalElement C.toOther b) ∈
      LusztigAlgebraB.canonicalBasis C :=
    CanonicalBasis.ofOther_mem_canonicalBasis C
      ((CanonicalBasis.canonicalBasis_eq_range C.toOther).ge ⟨b, rfl⟩)
  rw [← (canonical_basis_eq_global_basis_proved C).2 P W lam hlam]
  refine ⟨fun b hb => ⟨?_, _, hmem b, moduleEquiv_proj W lam hlam _⟩, fun b hb c hc h => ?_, ?_⟩
  · rw [ne_eq, LinearEquiv.map_eq_zero_iff, globalVector_eq_zero_iff, not_not]
    exact hb
  · exact congrArg Subtype.val ((linearIndependent_globalVector C.toOther (labels W lam)).injective
      (a₁ := ⟨b, hb⟩) (a₂ := ⟨c, hc⟩) ((moduleEquiv W lam hlam).injective h))
  · rintro _ ⟨hx, b, hb, rfl⟩
    rw [← CanonicalBasis.image_canonicalBasis, CanonicalBasis.canonicalBasis_eq_range] at hb
    obtain ⟨_, ⟨b, rfl⟩, rfl⟩ := hb
    rw [← moduleEquiv_proj] at hx ⊢
    refine ⟨b, ?_, rfl⟩
    by_contra hb
    exact hx ((congrArg _ ((globalVector_eq_zero_iff _ b).2 hb)).trans (map_zero _))

end Published3.Links.HighestWeight
