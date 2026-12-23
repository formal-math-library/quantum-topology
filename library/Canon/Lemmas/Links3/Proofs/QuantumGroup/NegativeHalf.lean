import Canon.Bridge.Proofs.QuantumGroup.Halves
import Canon.Export.QuantumGroup.SerreHalf
import Canon.Lemmas.Links3.Proofs.QuantumGroup.RootDatum

/-!
# The negative half of a quantum group

`Canon.NegativeHalf` is the algebra on generators `θ_i` presented by the quantum Serre relations.
It is isomorphic to the official algebra with this presentation and to Lusztig's algebra `f`, the
quotient of the free algebra by the radical of the form.  The isomorphisms respect the generators
and the second also their divided powers.

## Main definitions and results

* `serreHalfEquiv`, `serreHalfEquiv_theta`: the presented algebra.
* `lusztigEquiv`, `lusztigEquiv_theta`, `lusztigEquiv_dividedPower`: Lusztig's algebra `f`.
-/

noncomputable section

namespace Published3.Links.NegativeHalf

open QuantumGroup RootDatum

variable {I : Type*} (D : Canon.CartanDatum I)

/-- Both algebras are quotients of the free algebra by the same relations. -/
theorem serreRel_eq :
    D.SerreRel = Uq.SerreRel (RatFunc ℚ) (genericParameter ℚ) (cartanDatum D) := by
  have h : ∀ i j : I, D.quantumSerre Canon.qVar (FreeAlgebra.ι (RatFunc ℚ)) i j =
      qSerre (RatFunc ℚ) (genericParameter ℚ ^ D.d i) ((cartanDatum D).serreExp i j)
        (FreeAlgebra.ι (RatFunc ℚ) i) (FreeAlgebra.ι (RatFunc ℚ) j) :=
    otherQuantumSerre_eq (cartanDatum D) _
  funext x y
  refine propext ⟨?_, ?_⟩
  · rintro ⟨i, j, hij⟩
    exact ⟨i, j, hij, h i j, rfl⟩
  · rintro ⟨i, j, hij, rfl, rfl⟩
    exact h i j ▸ .serre i j hij

/-- The algebra presented by the quantum Serre relations is the official one. -/
def serreHalfEquiv : Canon.NegativeHalf D ≃ₐ[RatFunc ℚ] Export.SerreHalf (cartanDatum D) :=
  AlgEquiv.ofAlgHom
    (RingQuot.liftAlgHom (RatFunc ℚ) ⟨Export.SerreHalf.mk (cartanDatum D), fun _ _ h =>
      RingQuot.mkAlgHom_rel (RatFunc ℚ) (serreRel_eq D ▸ h)⟩)
    (RingQuot.liftAlgHom (RatFunc ℚ) ⟨Canon.NegativeHalf.mk D, fun _ _ h =>
      RingQuot.mkAlgHom_rel (RatFunc ℚ) (serreRel_eq D ▸ h)⟩)
    (RingQuot.ringQuot_ext' (RatFunc ℚ) _ _ <| AlgHom.ext fun x =>
      (congrArg _ (RingQuot.liftAlgHom_mkAlgHom_apply (RatFunc ℚ) _ _ x)).trans
        (RingQuot.liftAlgHom_mkAlgHom_apply (RatFunc ℚ) _ _ x))
    (RingQuot.ringQuot_ext' (RatFunc ℚ) _ _ <| AlgHom.ext fun x =>
      (congrArg _ (RingQuot.liftAlgHom_mkAlgHom_apply (RatFunc ℚ) _ _ x)).trans
        (RingQuot.liftAlgHom_mkAlgHom_apply (RatFunc ℚ) _ _ x))

/-- **The presented algebra.**  The isomorphism carries the class of an element of the free algebra
to its class, in particular `θ_i` to `θ_i`. -/
theorem serreHalfEquiv_mk (x : FreeAlgebra (RatFunc ℚ) I) :
    serreHalfEquiv D (Canon.NegativeHalf.mk D x) = Export.SerreHalf.mk (cartanDatum D) x :=
  RingQuot.liftAlgHom_mkAlgHom_apply (RatFunc ℚ) _ _ x

/-- The isomorphism carries `θ_i` to `θ_i`. -/
theorem serreHalfEquiv_theta (i : I) :
    serreHalfEquiv D (Canon.NegativeHalf.theta i) = Export.SerreHalf.theta (cartanDatum D) i :=
  serreHalfEquiv_mk D _

/-- The algebra presented by the quantum Serre relations is Lusztig's algebra `f`. -/
def lusztigEquiv : Canon.NegativeHalf D ≃ₐ[RatFunc ℚ] LusztigAlgebraB (cartanDatum D) :=
  LusztigAlgebraB.ofOther (cartanDatum D)

/-- **The generators.**  The isomorphism with Lusztig's algebra carries `θ_i` to `θ_i`. -/
theorem lusztigEquiv_theta (i : I) :
    lusztigEquiv D (Canon.NegativeHalf.theta i) = LusztigAlgebraB.theta (cartanDatum D) i :=
  LusztigAlgebraB.ofOther_theta (cartanDatum D) i

/-- **The divided powers.**  The isomorphism with Lusztig's algebra carries the divided power
`θ_i^(n)` to the divided power of `θ_i` at `q_i = q ^ d i`. -/
theorem lusztigEquiv_dividedPower (i : I) (n : ℕ) :
    lusztigEquiv D (Canon.NegativeHalf.dividedPower i n) =
      dividedPowerB (genericParameter ℚ ^ D.d i) (LusztigAlgebraB.theta (cartanDatum D) i) n :=
  LusztigAlgebraB.ofOther_dividedPower (cartanDatum D) i n

end Published3.Links.NegativeHalf
