/-
The alternating sums of the indecomposable tilting modules of the alcove.
-/
import Canon.Lemmas.Tilting.Character.Alcove
import Canon.Lemmas.Tilting.FusionRules.AlcoveMultiplicity

/-!
# The alternating sums of the tilting modules of the alcove

For a tilting module `M` of the quantum group at a root of unity `ζ` and a weight `z` of the Weyl
alcove, `a_z(M)` is the alternating sum over the affine Weyl group of the multiplicities of the Weyl
characters of the weights `w · z` in the formal character of `M`
(`Published3.alternatingOrbitSum`).  The formal character of the indecomposable tilting module of a
highest weight `x` of the alcove is the Weyl character of `x`, and the affine Weyl group acts freely
on the weights of the alcove; so `a_z` of that module is `1` for `z = x` and `0` otherwise.

* `Tilting.alcoveMultiplicity_of_mem_alcove`: the alternating sums of the indecomposable tilting
  modules of the alcove.
-/

namespace Tilting

open QuantumGroup Published3

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (ζ : ℂˣ)

/-- The alternating sums of the indecomposable tilting module of a highest weight `x` of the Weyl
alcove: `1` at `x` and `0` at the other weights of the alcove. -/
theorem alcoveMultiplicity_of_mem_alcove (hC : C.IsSimple) {z x : I → ℤ}
    (hz : z ∈ C.alcove (orderOf (ζ ^ 2))) (hx : x ∈ C.alcove (orderOf (ζ ^ 2)))
    {M : Hopf.FDRep ℂ (RestrictedUq (RootDatum.rootLattice C) ℂ ζ)}
    (hM : IsIndecomposableTilting C ζ x M) :
    alternatingOrbitSum C (orderOf ζ) (C.weylMultiplicity (RestrictedUq.character M.ρ)) z =
      if x = z then 1 else 0 := by
  have hxd : C.IsDominant x := C.isDominant_of_mem_alcove hx
  have h1 : C.dotAction (1 : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) z = z := add_sub_cancel_right z C.rho
  rw [character_of_isIndecomposableTilting_of_mem_alcove C hC ζ hx hM, alternatingOrbitSum,
    finsum_eq_single _ 1 fun w hw => ?_]
  · rw [hC.1.weylMultiplicity_weylCharacter hxd, OneMemClass.coe_one, h1]
    exact (congrArg (· * _) (congrArg Units.val (map_one LinearEquiv.det))).trans (one_mul _)
  · rw [hC.1.weylMultiplicity_weylCharacter hxd, if_neg, mul_zero]
    rintro rfl
    rw [← RootOfUnity.reducedOrder_orderOf] at hz hx
    exact hw (RootOfUnity.eq_one_of_dotAction_mem_alcove C hC hz hx)

end Tilting
