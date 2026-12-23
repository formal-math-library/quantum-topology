import Canon.Algebra.Star.TracialState
import Canon.Analysis.CStarAlgebra.Representation
import Canon.Lemmas.Subfactor.PathMarkov
import Canon.Lemmas.VonNeumann.FiniteDimBound

/-!
# The representation of a trace on a locally finite-dimensional star-algebra

A complex `*`-algebra need not have a representation by bounded operators for each of its positive
functionals. It has one for a faithful tracial state when every element lies in a
finite-dimensional `*`-subalgebra, as in an increasing union of finite-dimensional algebras: left
multiplication by an element of such a subalgebra is bounded, with a constant that does not depend
on the vector it acts on.

## Main results

* `ComparisonTheorems.StronglyAmenable.exists_re_star_mul_le`: left multiplications are bounded.
* `ComparisonTheorems.StronglyAmenable.exists_isGNSTriple`: the trace has a Gelfand–Naimark–Segal
  triple.
-/

open scoped ComplexOrder

universe u v

namespace ComparisonTheorems.StronglyAmenable

variable {A : Type v} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {τ : A →ₗ[ℂ] ℂ}

omit [StarModule ℂ A] in
/-- A faithful tracial state takes non-negative values at the elements `a⋆ a`. -/
theorem apply_star_mul_self_nonneg (hτ : τ.IsFaithfulTracialState) (a : A) :
    0 ≤ τ (star a * a) := by
  obtain rfl | ha := eq_or_ne a 0
  · rw [mul_zero, map_zero]
  · exact (hτ.2.2.2 a ha).le

/-- Left multiplication by an element `a` of a finite-dimensional `*`-subalgebra is bounded for a
faithful tracial state `τ` of the whole algebra: `τ ((a b)⋆ (a b)) ≤ C τ (b⋆ b)` for some constant
`C` and all `b`. -/
theorem exists_re_star_mul_le (hτ : τ.IsFaithfulTracialState) {S : StarSubalgebra ℂ A}
    [Module.Finite ℂ S] {a : A} (ha : a ∈ S) :
    ∃ C : ℝ, ∀ b, (τ (star (a * b) * (a * b))).re ≤ C * (τ (star b * b)).re := by
  obtain ⟨C, c, -, hc⟩ := exists_smul_one_sub_star_mul_self_eq (τ.comp S.subtype.toLinearMap)
    (fun x => apply_star_mul_self_nonneg hτ (x : A))
    (fun x hx => Subtype.ext <| by_contra fun h => (hτ.2.2.2 (x : A) h).ne' hx) ⟨a, ha⟩
  have hc' : star a * a = (C : ℂ) • (1 : A) - star (c : A) * c := by
    rw [← show (C : ℂ) • (1 : A) - star a * a = star (c : A) * c from congrArg Subtype.val hc,
      sub_sub_cancel]
  refine ⟨C, fun b => ?_⟩
  have h1 : star (a * b) * (a * b) = (C : ℂ) • (star b * b) - star ((c : A) * b) * (c * b) :=
    calc star (a * b) * (a * b) = star b * (star a * a) * b := by rw [star_mul]; noncomm_ring
      _ = (C : ℂ) • (star b * b) - star ((c : A) * b) * (c * b) := by
        rw [hc', mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, star_mul]
        simp only [mul_assoc]
  rw [h1, map_sub, map_smul, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul]
  linarith [(Complex.nonneg_iff.1 (apply_star_mul_self_nonneg hτ ((c : A) * b))).1]

/-- **The representation of a trace.** A faithful tracial state of a `*`-algebra all of whose
elements lie in finite-dimensional `*`-subalgebras has a Gelfand–Naimark–Segal triple, on a Hilbert
space of any universe above that of the algebra. -/
theorem exists_isGNSTriple (hτ : τ.IsFaithfulTracialState)
    (hfin : ∀ a : A, ∃ S : StarSubalgebra ℂ A, Module.Finite ℂ S ∧ a ∈ S) :
    ∃ (K : Type (max u v)) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K), π.IsGNSTriple τ Ω := by
  obtain ⟨K, i₁, i₂, i₃, π, Ω, hπ, hd⟩ := AlgebraicGNS.exists_gns.{u, v} τ hτ.2.2.1
    (apply_star_mul_self_nonneg hτ) Set.univ (Algebra.adjoin_univ ℂ A) fun a _ => by
      obtain ⟨S, hS, ha⟩ := hfin a
      exact exists_re_star_mul_le hτ ha
  refine ⟨K, i₁, i₂, i₃, π, Ω, fun b => ?_, hd⟩
  simpa using hπ 1 b

end ComparisonTheorems.StronglyAmenable
