import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Operators
import Canon.Lemmas.Links3.Proofs.Nichols.NullQuotient
import Canon.Lemmas.Links3.Proofs.Nichols.SkewDerivation
import Canon.Published3.Nichols.Operators

/-!
# Operators on a Nichols algebra of diagonal type

The proofs take the Nichols algebra of a braiding of diagonal type as a quotient of the free algebra
by the null elements. The isomorphism with the official Nichols algebra respects the generators, the
torus action, the two skew derivations and the braided adjoint action.

## Main results

In the namespace `Published3.Links.NicholsOperators`: `nicholsEquiv_gen`, `nicholsEquiv_scale`,
`nicholsEquiv_rightDerivation`, `nicholsEquiv_leftDerivation`, `nicholsEquiv_braidedAdjoint`.
-/

namespace Published3.Links.NicholsOperators

open GarsideBaxter.FiniteGeneration.Pointed NullQuotient

variable {k I : Type*} [Field k] [DecidableEq I] (q : I → I → kˣ)

/-- **The generators** agree. -/
theorem nicholsEquiv_gen (i : I) :
    nicholsEquiv q (NicholsAlgebra.gen q i) = gen (fun i j => (q i j : k)) i :=
  rfl

/-- **The torus actions** agree. -/
theorem nicholsEquiv_scale (c : I → k) (x : NicholsAlgebra q) :
    nicholsEquiv q (NicholsAlgebra.scale q c x) =
      scaleQ (fun i j => (q i j : k)) c (nicholsEquiv q x) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (nicholsIdeal q) x
  exact (scaleQ_nullMk c a).symm

/-- **The right skew derivations** agree. -/
theorem nicholsEquiv_rightDerivation (i : I) (x : NicholsAlgebra q) :
    nicholsEquiv q (NicholsAlgebra.rightDerivation q i x) =
      rightQ (fun i j => (q i j : k)) i (nicholsEquiv q x) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (nicholsIdeal q) x
  rw [nicholsEquiv_mk, rightQ_nullMk, SkewDerivation.rightD_eq]
  rfl

/-- **The left skew derivations** agree. -/
theorem nicholsEquiv_leftDerivation (i : I) (x : NicholsAlgebra q) :
    nicholsEquiv q (NicholsAlgebra.leftDerivation q i x) =
      leftQ (fun i j => (q i j : k)) i (nicholsEquiv q x) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (nicholsIdeal q) x
  rw [nicholsEquiv_mk, leftQ_nullMk, SkewDerivation.leftD_eq]
  rfl

/-- **The braided adjoint actions** agree. -/
theorem nicholsEquiv_braidedAdjoint (i : I) (x : NicholsAlgebra q) :
    nicholsEquiv q (NicholsAlgebra.braidedAdjoint q i x) =
      adQ (fun i j => (q i j : k)) i (nicholsEquiv q x) := by
  rw [adQ_apply, ← nicholsEquiv_scale, ← nicholsEquiv_gen, ← map_mul, ← map_mul, ← map_sub]
  rfl

end Published3.Links.NicholsOperators
