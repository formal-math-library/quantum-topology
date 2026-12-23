import Canon.Lemmas.Links3.Proofs.QuantumGroup.NegativeHalf
import Canon.Lemmas.StandardForms.CanonicalBasis.NegativePart
import Canon.Other.Proofs.QuantumGroup.Crystal.Global

/-!
# The divided power forms of the negative half of a quantum group

`Canon.NegativeHalf` embeds into the official quantum group of every lattice datum, with the
negative part `U⁻` as its image.  The embedding carries the form that the divided powers generate
over the Laurent polynomials `R₀[q, q⁻¹]`, for a ring `R₀` of rational numbers, onto the official
integral form of `U⁻`.

## Main definitions and results

* `negHom`, `negHom_theta`, `negHom_injective`, `range_negHom`: the embedding.
* `image_dividedPowerForm`: the form of the divided powers.
-/

noncomputable section

namespace Published3.Links.NegativeHalf

open QuantumGroup RootDatum StandardForms StandardForms.CanonicalBasis

variable {I Λ : Type*} [AddCommGroup Λ] {D : Canon.CartanDatum I}
  (R : LatticeDatum (cartanDatum D) Λ)

/-- The map of the negative half to the official quantum group with `θ_i ↦ F_i`. -/
def negHom : Canon.NegativeHalf D →ₐ[RatFunc ℚ] Uq (RatFunc ℚ) (genericParameter ℚ) R :=
  (CrystalPresentation.toNeg R).comp (lusztigEquiv D)

/-- The embedding carries `θ_i` to `F_i`. -/
theorem negHom_theta (i : I) :
    negHom R (Canon.NegativeHalf.theta i) = Uq.F (RatFunc ℚ) (genericParameter ℚ) R i :=
  (congrArg _ (lusztigEquiv_theta D i)).trans (CrystalPresentation.toNeg_theta R i)

/-- The map of the negative half to the quantum group is injective. -/
theorem negHom_injective : Function.Injective (negHom R) :=
  (CrystalPresentation.toNeg_injective R).comp (lusztigEquiv D).injective

/-- The image of the negative half is the negative part `U⁻` of the quantum group. -/
theorem range_negHom : (negHom R).range = Uq.negPart (RatFunc ℚ) (genericParameter ℚ) R := by
  refine Eq.trans (SetLike.coe_injective ?_) (CrystalPresentation.range_toNeg R)
  exact (lusztigEquiv D).surjective.range_comp _

/-- The embedding carries divided powers to divided powers. -/
theorem negHom_dividedPower (i : I) (n : ℕ) :
    negHom R (Canon.NegativeHalf.dividedPower i n) =
      dividedPowerB (genericParameter ℚ ^ D.d i)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) n :=
  (congrArg _ (lusztigEquiv_dividedPower D i n)).trans
    (CanonicalBasis.negHom_dividedPower (CrystalPresentation.toNeg R)
      (CrystalPresentation.toNeg_theta R) i n)

variable (R₀ : Type*) [CommRing R₀] [Algebra R₀ ℚ] [FaithfulSMul R₀ ℚ]

/-- **The divided power form.**  The embedding carries the form of the negative half over the
Laurent polynomials `R₀[q, q⁻¹]` onto the official integral form of `U⁻`. -/
theorem image_dividedPowerForm :
    negHom R '' (Canon.NegativeHalf.dividedPowerForm D (laurentSubalgebra R₀ ℚ) :
        Set (Canon.NegativeHalf D)) =
      (Uq.lusztigFormNeg R₀ ℚ R : Set (Uq (RatFunc ℚ) (genericParameter ℚ) R)) := by
  have h := AlgHom.map_adjoin ((negHom R).restrictScalars (laurentSubalgebra R₀ ℚ))
    (Set.range fun p : I × ℕ => Canon.NegativeHalf.dividedPower (D := D) p.1 p.2)
  refine congrArg SetLike.coe (h.trans (congrArg (Algebra.adjoin _) ?_))
  ext x
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    exact ⟨p.1, p.2, negHom_dividedPower R p.1 p.2⟩
  · rintro ⟨i, n, rfl⟩
    exact ⟨_, ⟨(i, n), rfl⟩, negHom_dividedPower R i n⟩

end Published3.Links.NegativeHalf
