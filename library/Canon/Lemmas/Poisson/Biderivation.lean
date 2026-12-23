/-
Poisson brackets from skew biderivations.
-/
import Canon.RingTheory.Poisson.TensorProduct
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic.LinearCombination

/-!
# Skew biderivations

A skew-symmetric biderivation is a Poisson bracket as soon as it satisfies the Jacobi identity
on a set of algebra generators, as the Jacobiator is a derivation in each argument.

## Main results

* `PoissonAlgebra.exists_bracket_eq`: the Poisson algebra of such a biderivation.
* `Derivation.eq_of_eqOn_generators`: derivations are determined on generators.
* `PoissonAlgebra.map_bracket_of_generators`: so is the invariance of a bracket.
-/

noncomputable section

/-- Two derivations that agree on a generating set are equal. -/
theorem Derivation.eq_of_eqOn_generators {R A M : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] [AddCommMonoid M] [Module A M] [Module R M] {s : Set A}
    (hs : Algebra.adjoin R s = ⊤) {D D' : Derivation R A M} (h : Set.EqOn D D' s) : D = D' :=
  Derivation.ext fun _ ↦ Derivation.eqOn_adjoin h (hs ▸ Algebra.mem_top)

/-- Two linear maps with the Leibniz rule that agree on a generating set are equal. -/
theorem LinearMap.eq_of_leibniz_of_generators {R A : Type*} [CommSemiring R] [CommRing A]
    [Algebra R A] {s : Set A} (hs : Algebra.adjoin R s = ⊤) {D D' : A →ₗ[R] A}
    (hD : ∀ a c, D (a * c) = D a * c + a * D c) (hD' : ∀ a c, D' (a * c) = D' a * c + a * D' c)
    (h : ∀ x ∈ s, D x = D' x) (a : A) : D a = D' a :=
  DFunLike.congr_fun (Derivation.eq_of_eqOn_generators hs
    (D := Derivation.mk' D fun a c ↦ by rw [hD, smul_eq_mul, smul_eq_mul]; ring)
    (D' := Derivation.mk' D' fun a c ↦ by rw [hD', smul_eq_mul, smul_eq_mul]; ring) h) a

namespace PoissonAlgebra

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- A skew-symmetric biderivation that satisfies the Jacobi identity on generators is a Poisson
bracket. -/
theorem exists_bracket_eq {br : A →ₗ[R] A →ₗ[R] A} (hself : ∀ a, br a a = 0)
    (hleib : ∀ a b c, br a (b * c) = br a b * c + b * br a c) {s : Set A}
    (hs : Algebra.adjoin R s = ⊤)
    (hjac : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, br x (br y z) = br (br x y) z + br y (br x z)) :
    ∃ P : PoissonAlgebra R A, P.bracket = br := by
  have hanti : ∀ a b, br b a = -br a b := fun a b ↦ by
    have := hself (a + b)
    simp only [map_add, LinearMap.add_apply, hself, zero_add, add_zero] at this
    linear_combination this
  let ad : A → Derivation R A A := fun a ↦ Derivation.mk' (br a) fun b c ↦ by
    rw [smul_eq_mul, smul_eq_mul, hleib]; ring
  let J : A → A → A → A := fun a b c ↦ br a (br b c) - br (br a b) c - br b (br a c)
  have hJ : ∀ a b, (∀ z ∈ s, J a b z = 0) → ∀ c, J a b c = 0 := fun a b h c ↦ by
    have hz : ⁅ad a, ad b⁆ - ad (br a b) = 0 := Derivation.eq_of_eqOn_generators hs fun z hz ↦ by
      simp only [Derivation.sub_apply, Derivation.commutator_apply, Derivation.zero_apply]
      rw [← h z hz]
      simp only [J, ad, Derivation.coe_mk']
      ring
    have := DFunLike.congr_fun hz c
    simp only [Derivation.sub_apply, Derivation.commutator_apply, Derivation.zero_apply, ad,
      Derivation.coe_mk'] at this
    simp only [J]
    linear_combination this
  have hswap : ∀ a b c, J a c b = -J a b c := fun a b c ↦ by
    simp only [J]
    rw [hanti b c, map_neg, hanti c (br a b), hanti b (br a c)]
    ring
  have hcyc : ∀ a b c, J b a c = -J a b c := fun a b c ↦ by
    simp only [J]
    rw [hanti a b, map_neg, LinearMap.neg_apply]
    ring
  have h1 : ∀ x ∈ s, ∀ y ∈ s, ∀ c, J x y c = 0 := fun x hx y hy ↦
    hJ x y fun z hz ↦ by simp only [J, hjac x hx y hy z hz]; ring
  have h2 : ∀ x ∈ s, ∀ b c, J x b c = 0 := fun x hx b ↦
    hJ x b fun z hz ↦ by rw [hswap, h1 x hx z hz, neg_zero]
  have h3 : ∀ a b c, J a b c = 0 := fun a b ↦
    hJ a b fun z hz ↦ by rw [hswap, hcyc, h2 z hz, neg_zero, neg_zero]
  refine ⟨⟨br, hself, fun a b c ↦ ?_, hleib⟩, rfl⟩
  have h := h3 a b c
  simp only [J] at h
  linear_combination h

/-- An algebra endomorphism that preserves the bracket on generators preserves it. -/
theorem map_bracket_of_generators (P : PoissonAlgebra R A) (φ : A →ₐ[R] A) {s : Set A}
    (hs : Algebra.adjoin R s = ⊤)
    (h : ∀ x ∈ s, ∀ y ∈ s, φ (P.bracket x y) = P.bracket (φ x) (φ y)) (a b : A) :
    φ (P.bracket a b) = P.bracket (φ a) (φ b) := by
  obtain ⟨hanti, hl⟩ := P.bracket_skew_and_leibniz
  have h0 : ∀ a (r : R), P.bracket a (algebraMap R A r) = 0 := fun a r ↦ by
    have h1 := P.leibniz a 1 1
    simp only [mul_one, one_mul, left_eq_add] at h1
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
  have key : ∀ x, (∀ y ∈ s, φ (P.bracket x y) = P.bracket (φ x) (φ y)) →
      ∀ b, φ (P.bracket x b) = P.bracket (φ x) (φ b) := fun x hx b ↦ by
    have hb : b ∈ Algebra.adjoin R s := hs ▸ Algebra.mem_top
    induction hb using Algebra.adjoin_induction with
    | mem y hy => exact hx y hy
    | algebraMap r => rw [h0, AlgHom.commutes, h0, map_zero]
    | add y z _ _ hy hz => simp only [map_add, hy, hz]
    | mul y z _ _ hy hz => simp only [P.leibniz, map_add, map_mul, hy, hz]
  refine key a (fun y hy ↦ ?_) b
  rw [hanti y a, map_neg, key y (fun z hz ↦ h y hy z hz) a, hanti (φ y) (φ a)]

end PoissonAlgebra
