/-
Alternating sums over the affine Weyl group at a root of unity, at a weight of the Weyl alcove.
-/
import Canon.Lemmas.RootSystem.RootOfUnity
import Canon.Lemmas.RootSystem.WeylMultiplicityCount
import Canon.Lemmas.Tilting.Character.Basic

/-!
# The alternating sums over the affine Weyl group

Let `C` be the Cartan datum of a simple Lie algebra, `z` a weight of the Weyl alcove at a root of
unity of order `l`, and `m` a function on the weights with finite support. The alternating sum
`Published3.alternatingOrbitSum C l m z = ∑ w, sgn(w) m(w · z)` over the affine Weyl group has then
finitely many terms that are not zero, since the group acts freely on the alcove. So it is additive
in `m`, and if `m` counts the members `u j · z` of a finite family, it is the sum of the signs of
the `u j`. In the applications `m(κ)` is the multiplicity of the Weyl character of `κ` in the formal
character of a representation of the restricted quantum group.

* `QuantumGroup.CartanDatum.finite_support_weylMultiplicity`: an element of the group ring has
  nonzero multiplicities at finitely many weights only.
* `Published3.alternatingOrbitSum_add`: the alternating sum is additive.
* `Published3.alternatingOrbitSum_card`: the alternating sum of the function that counts a family.
-/

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- An element of the group ring of the weight lattice has a nonzero multiplicity of the Weyl
character of `κ` for finitely many weights `κ` only. -/
theorem finite_support_weylMultiplicity (E : AddMonoidAlgebra ℤ (I → ℤ)) :
    (Function.support (C.weylMultiplicity E)).Finite := by
  refine ((E * C.weylAlternant C.rho).coeff.support.finite_toSet.preimage
    (f := fun κ : I → ℤ => κ + C.rho) (add_left_injective C.rho).injOn).subset fun κ hκ => ?_
  rw [Function.mem_support, weylMultiplicity] at hκ
  rw [Set.mem_preimage, Finset.mem_coe, Finsupp.mem_support_iff]
  intro h0
  rw [h0, ite_self] at hκ
  exact hκ rfl

end QuantumGroup.CartanDatum

namespace QuantumGroup.RestrictedUq

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V]

/-- The formal character of the zero representation is zero. -/
theorem character_of_subsingleton [Subsingleton V]
    (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V) : character ρ = 0 := by
  unfold character
  refine finsum_eq_zero_of_forall_eq_zero fun μ => ?_
  rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, AddMonoidAlgebra.single_zero]

end QuantumGroup.RestrictedUq

namespace Published3

open QuantumGroup

variable {I : Type*} [Fintype I] (C : CartanDatum I) {l : ℕ} {z : I → ℤ}

/-- The alternating sum `∑ w, sgn(w) m(w · z)` of a function `m` on the weight lattice over the
affine Weyl group. -/
noncomputable def alternatingOrbitSum (l : ℕ) (m : (I → ℤ) → ℤ) (z : I → ℤ) : ℤ :=
  ∑ᶠ w : RootOfUnity.affineWeylGroup C l,
    ((LinearEquiv.det (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)).linear : ℤˣ) : ℤ) *
      m (C.dotAction (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) z)

/-- For a weight of the Weyl alcove and a function on the weights with finite support only finitely
many terms of the alternating sum are not zero. -/
theorem finite_support_alternatingOrbitSum (hC : C.IsSimple)
    (hz : z ∈ C.alcove (CartanDatum.reducedOrder l)) {m : (I → ℤ) → ℤ}
    (hm : (Function.support m).Finite) :
    (Function.support fun w : RootOfUnity.affineWeylGroup C l =>
      ((LinearEquiv.det (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)).linear : ℤˣ) : ℤ) *
        m (C.dotAction (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) z)).Finite :=
  (hm.preimage fun _ _ _ _ h => RootOfUnity.eq_of_dotAction_eq C hC hz h).subset
    fun _ hw => right_ne_zero_of_mul hw

/-- The alternating sum at a weight of the Weyl alcove is additive on the functions with finite
support. -/
theorem alternatingOrbitSum_add (hC : C.IsSimple)
    (hz : z ∈ C.alcove (CartanDatum.reducedOrder l)) {m n : (I → ℤ) → ℤ}
    (hm : (Function.support m).Finite) (hn : (Function.support n).Finite) :
    alternatingOrbitSum C l (m + n) z =
      alternatingOrbitSum C l m z + alternatingOrbitSum C l n z := by
  rw [alternatingOrbitSum, alternatingOrbitSum, alternatingOrbitSum,
    ← finsum_add_distrib (finite_support_alternatingOrbitSum C hC hz hm)
      (finite_support_alternatingOrbitSum C hC hz hn)]
  exact finsum_congr fun w => mul_add _ _ _

/-- For a weight `z` of the Weyl alcove and a finite family `u` of elements of the affine Weyl
group, the alternating sum at `z` of the number of indices `j` with `u j · z = x`, as a function of
`x`, is the sum of the signs of the `u j`. -/
theorem alternatingOrbitSum_card [DecidableEq I] (hC : C.IsSimple)
    (hz : z ∈ C.alcove (CartanDatum.reducedOrder l)) {n : ℕ}
    (u : Fin n → RootOfUnity.affineWeylGroup C l) :
    alternatingOrbitSum C l (fun x => ((Finset.univ.filter fun j =>
        C.dotAction (u j : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) z = x).card : ℤ)) z =
      ∑ j, ((LinearEquiv.det (u j : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)).linear : ℤˣ) : ℤ) := by
  classical
  have hterm (w : RootOfUnity.affineWeylGroup C l) :
      ((LinearEquiv.det (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)).linear : ℤˣ) : ℤ) *
          ((Finset.univ.filter fun j => C.dotAction (u j : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) z =
            C.dotAction (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) z).card : ℤ) =
        ∑ j, if u j = w then
          ((LinearEquiv.det (u j : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)).linear : ℤˣ) : ℤ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : u j = w
    · rw [if_pos h, if_pos (by rw [h]), h, Nat.cast_one, mul_one]
    · rw [if_neg h, if_neg fun h' => h (RootOfUnity.eq_of_dotAction_eq C hC hz h'), Nat.cast_zero,
        mul_zero]
  rw [alternatingOrbitSum, finsum_congr hterm, finsum_sum_comm]
  · exact Finset.sum_congr rfl fun j _ => by
      rw [finsum_eq_single _ (u j) fun w hw => if_neg (Ne.symm hw), if_pos rfl]
  · exact fun j _ => (Set.finite_singleton (u j)).subset fun w hw =>
      (of_not_not fun h => hw (if_neg h)).symm

end Published3
