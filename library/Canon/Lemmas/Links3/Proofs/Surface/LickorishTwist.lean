/-
The twists of the proofs on the Casson invariant are the Lickorish twists.
-/
import Canon.Casson.Morita.Proofs.Core.Homomorphisms
import Canon.Published3.Surface.LickorishTwist

/-!
# The twists on the stabiliser of the surface word

The proofs on the core of the Casson invariant use twists about the curves `a_i` and `b_i` and about
the curves that join two neighbouring handles, as automorphisms of the free group that fix the
surface word.  With the inverses of the last two kinds they are the official Lickorish twists; five
of them are the twists `FiniteTypeFoundations.MoritaCore.chainTwo` of a surface of genus two.

## Main results

* `Published3.Links.LickorishTwist.coe_alpha`, `coe_beta_inv`, `coe_gamma_inv`.
* `Published3.Links.LickorishTwist.coe_chainTwo`.
-/

namespace Published3.Links.LickorishTwist

open FiniteTypeFoundations.JohnsonKernel FiniteTypeFoundations.MoritaCore
open Surface.Johnson (genA genB)

variable {n : ℕ}

/-- The twist about `a_i`. -/
theorem coe_alpha (i : Fin (n + 1)) :
    (alpha i : Aut (n + 1)).toMonoidHom = lickorishTwist (.inl i) := by
  refine FreeGroup.ext_hom _ _ fun x => ?_
  by_cases h : x = .inr i <;> simp [alpha, lickorishTwist, genA, genB, h]

/-- The inverse of the twist `beta i` is the twist about `b_i`. -/
theorem coe_beta_inv (i : Fin (n + 1)) :
    (((beta i)⁻¹ : _) : Aut (n + 1)).toMonoidHom = lickorishTwist (.inr (.inl i)) := by
  refine FreeGroup.ext_hom _ _ fun x => ((alpha_beta_inv_gen_of i x).2).trans ?_
  by_cases h : x = .inl i <;> simp [lickorishTwist, genA, genB, h]

/-- The inverse of the twist `gamma i` is the twist about the curve that joins two handles. -/
theorem coe_gamma_inv (i : Fin n) :
    (((gamma i)⁻¹ : _) : Aut (n + 1)).toMonoidHom = lickorishTwist (.inr (.inr i)) := by
  refine FreeGroup.ext_hom _ _ fun x => (gamma_inv_gen i x).trans ?_
  have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
  rcases x with j | j <;> by_cases h : j = i.castSucc <;> by_cases h' : j = i.succ <;>
    simp [lickorishTwist, linkCurve, joinImages, joinWord, genA, genB, h, h', hne, hne.symm]

/-- **The five twists of genus two** are Lickorish twists. -/
theorem coe_chainTwo (i : Fin 5) : (chainTwo i : Aut 2).toMonoidHom =
    lickorishTwist (![.inl 1, .inl 0, .inr (.inl 0), .inr (.inr 0), .inr (.inl 1)] i) := by
  fin_cases i
  exacts [coe_alpha 1, coe_alpha 0, coe_beta_inv 0, coe_gamma_inv 0, coe_beta_inv 1]

end Published3.Links.LickorishTwist
