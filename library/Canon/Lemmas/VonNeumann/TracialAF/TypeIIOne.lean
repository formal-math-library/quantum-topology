import Canon.Lemmas.VonNeumann.TracialGNS

/-!
# The closure of an infinite-dimensional algebra with a faithful trace is of type II₁

`TracialData.isIIOneFactor_subAlg`: if the von Neumann algebra of a `*`-subalgebra `B` of tracial
data is a factor, the tracial functional is faithful on `B` and `B` is infinite-dimensional, then
that von Neumann algebra is a factor of type II₁.
-/

open scoped InnerProductSpace

universe u

namespace TracialData

variable {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
variable {D : TracialData H₀}

/-- The von Neumann algebra of a `*`-subalgebra `B` that is a factor is of type II₁ as soon as
the tracial functional is faithful on `B` and `B` is infinite-dimensional: the vector functional
of `Ω` is a trace of it, and the representation embeds `B` in it. -/
theorem isIIOneFactor_subAlg (B : StarSubalgebra ℂ D.alg) (hB : (D.subAlg B).IsFactorB)
    (hfaith : ∀ x ∈ B, D.tr (star x * x) = 0 → x = 0) (hinf : ¬ FiniteDimensional ℂ B) :
    (D.subAlg B).IsIIOneFactor :=
  ⟨hB, not_finiteDimensional_subAlg B hfaith hinf, _, isTrace_subAlg B⟩

end TracialData
