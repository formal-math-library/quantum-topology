import Canon.Lemmas.Subfactor.PathMarkov
import Canon.Lemmas.VonNeumann.TracialVectorData

/-!
# Tracial data from an abstract `*`-algebra with a positive trace

A complex `*`-algebra `A` with a unital positive tracial functional `τ`, generated as an algebra
by elements `a` for which `a⋆ a` is idempotent (for instance by partial isometries), has a
Gelfand–Naimark–Segal representation by bounded operators: left multiplication by such a
generator does not increase `τ (b⋆ b)`. The image of the representation, with the vector
functional of the cyclic vector, is an instance of `TracialData` on which the functional is
faithful.

## Main results

* `TracialData.re_mul_le_of_idempotent`: `τ ((a b)⋆ (a b)) ≤ τ (b⋆ b)` when `a⋆ a` is idempotent.
* `TracialData.exists_of_tracial`: the tracial data of `(A, τ)`, with a surjective
  `*`-homomorphism of `A` onto its algebra that carries `τ` to its faithful functional.
-/

open scoped InnerProductSpace ComplexConjugate ComplexOrder

universe u

namespace TracialData

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

omit [StarModule ℂ A] in
/-- For a positive functional `τ` on a `*`-algebra and an element `a` with `a⋆ a` idempotent,
left multiplication by `a` does not increase `τ (b⋆ b)`: the difference is `τ (c⋆ c)` for
`c = (1 - a⋆ a) b`. -/
theorem re_mul_le_of_idempotent (τ : A →ₗ[ℂ] ℂ) (hpos : ∀ a, 0 ≤ τ (star a * a)) {a : A}
    (ha : star a * a * (star a * a) = star a * a) (b : A) :
    (τ (star (a * b) * (a * b))).re ≤ 1 * (τ (star b * b)).re := by
  have hp : star (star a * a) = star a * a := by rw [star_mul, star_star]
  have hq : star ((1 - star a * a) * b) * ((1 - star a * a) * b) =
      star b * b - star (a * b) * (a * b) := by
    have h1 : star ((1 - star a * a) * b) = star b * (1 - star a * a) := by
      rw [star_mul, star_sub, star_one, hp]
    have h2 : (1 - star a * a) * (1 - star a * a) = 1 - star a * a := by
      rw [mul_sub, sub_mul, sub_mul, one_mul, one_mul, mul_one, ha]
      abel
    rw [h1, mul_assoc, ← mul_assoc (1 - star a * a), h2, sub_mul, one_mul, mul_sub, star_mul]
    simp only [mul_assoc]
  have h := hpos ((1 - star a * a) * b)
  rw [hq, map_sub] at h
  have h' := (Complex.nonneg_iff.mp h).1
  rw [Complex.sub_re] at h'
  linarith

/-- **Tracial data of an abstract `*`-algebra with a positive trace.** Let `τ` be a unital
positive tracial functional on a complex `*`-algebra `A` that sends adjoints to conjugates, and
let `A` be generated as an algebra by a set of elements `a` with `a⋆ a` idempotent. Then there
are, in every universe, a Hilbert space `K`, tracial data `D` on `K` and a surjective
`*`-homomorphism `π` of `A` onto the algebra of `D` that carries `τ` to the functional of `D`;
this functional is faithful on the algebra of `D`. -/
theorem exists_of_tracial {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (τ : A →ₗ[ℂ] ℂ) (hone : τ 1 = 1) (hcomm : ∀ a b, τ (a * b) = τ (b * a))
    (hstar : ∀ a, τ (star a) = conj (τ a)) (hpos : ∀ a, 0 ≤ τ (star a * a))
    (S : Set A) (hgen : Algebra.adjoin ℂ S = ⊤)
    (hS : ∀ a ∈ S, star a * a * (star a * a) = star a * a) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (D : TracialData K) (π : A →⋆ₐ[ℂ] D.alg), Function.Surjective π ∧
        (∀ a, D.tr (π a) = τ a) ∧ ∀ x : D.alg, D.tr (star x * x) = 0 → x = 0 := by
  obtain ⟨K, _, _, _, π, Ω, hπ, hdense⟩ := AlgebraicGNS.exists_gns.{u, 0} τ hstar hpos S hgen
    (fun a ha => ⟨1, fun b => re_mul_le_of_idempotent τ hpos (hS a ha) b⟩)
  have hΩf : ∀ a, ⟪Ω, π a Ω⟫_ℂ = τ a := by
    intro a
    have h := hπ 1 a
    rwa [map_one, one_apply_eq_self, star_one, one_mul] at h
  have hΩ : ‖Ω‖ = 1 := by
    have h := hΩf 1
    rw [map_one, one_apply_eq_self, hone] at h
    have h2 : ‖Ω‖ ^ 2 = 1 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h]
      simp
    nlinarith [norm_nonneg Ω]
  have hrange : ∀ a ∈ π.range, ∃ x, π x = a := fun a ha => ha
  have htr : ∀ a ∈ π.range, ∀ b ∈ π.range, ⟪Ω, (a * b) Ω⟫_ℂ = ⟪Ω, (b * a) Ω⟫_ℂ := by
    intro a ha b hb
    obtain ⟨x, rfl⟩ := hrange a ha
    obtain ⟨y, rfl⟩ := hrange b hb
    rw [← map_mul, ← map_mul, hΩf, hΩf, hcomm]
  have hcyc : ∀ ξ : K, ξ ∈ closure {η : K | ∃ a ∈ π.range, η = a Ω} := by
    intro ξ
    refine closure_mono ?_ (hdense ξ)
    rintro _ ⟨a, rfl⟩
    exact ⟨π a, ⟨a, rfl⟩, rfl⟩
  refine ⟨K, inferInstance, inferInstance, inferInstance, TracialData.ofVector π.range Ω hΩ htr,
    π.codRestrict π.range (fun a => ⟨a, rfl⟩), ?_, fun a => hΩf a,
    fun x h => TracialData.ofVector_faithful π.range Ω hΩ htr hcyc x h⟩
  rintro ⟨a, ha⟩
  obtain ⟨x, rfl⟩ := hrange a ha
  exact ⟨x, rfl⟩

end TracialData
