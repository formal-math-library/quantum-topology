import Mathlib.Algebra.Algebra.Pi
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations

/-!
# Algebras that are finite products

## Main results

* `MainEquivalence.exists_algHom_of_bijective_pi`: maps to a product of algebras.
* `MainEquivalence.mem_prod_pow_iff`: ideals that are principal in one factor and everything in the
  others.
-/

namespace MainEquivalence

variable {k R J : Type*} [CommSemiring k] [CommRing R] [Algebra k R] {S : J → Type*}
  [∀ c, CommRing (S c)] [∀ c, Algebra k (S c)] {e : ∀ c, R →ₐ[k] S c}
  (h : Function.Bijective fun r c ↦ e c r)

include h

/-- An isomorphism of an algebra with a product, moved to an isomorphic algebra. -/
theorem bijective_pi_comp_symm {R' : Type*} [Semiring R'] [Algebra k R'] (a : R ≃ₐ[k] R') :
    Function.Bijective fun r c ↦ (e c).comp a.symm.toAlgHom r :=
  h.comp a.symm.bijective

/-- Maps to an algebra that is a product are tuples of maps to the factors. -/
theorem exists_algHom_of_bijective_pi {B : Type*} [Semiring B] [Algebra k B]
    (φ : ∀ c, B →ₐ[k] S c) : ∃ ψ : B →ₐ[k] R, ∀ c, (e c).comp ψ = φ c := by
  let E : R ≃ₐ[k] ∀ c, S c := .ofBijective (AlgHom.pi e) h
  exact ⟨E.symm.toAlgHom.comp (AlgHom.pi φ), fun c ↦ AlgHom.ext fun b ↦
    congrFun (E.apply_symm_apply fun c ↦ φ c b) c⟩

variable [Finite J] [DecidableEq J]

/-- An element of a finite product lies in an ideal if its components lie in those of the ideal. -/
theorem mem_of_forall_mem_map {I : Ideal R} {r : R} (hr : ∀ c, e c r ∈ I.map (e c).toRingHom) :
    r ∈ I := by
  have := Fintype.ofFinite J
  choose ε hε using fun c ↦ h.2 (Pi.single c (1 : S c))
  have hs (c : J) : Function.Surjective (e c) := fun s ↦
    (h.2 (Pi.single c s)).imp fun r hr ↦ (congrFun hr c).trans (Pi.single_eq_same c s)
  choose j hj hj' using fun c ↦ (Ideal.mem_map_iff_of_surjective (e c).toRingHom (hs c)).1 (hr c)
  have key : r = ∑ c, ε c * j c := h.1 (funext fun c ↦ by
    have h₁ (b : J) : e c (ε b * j b) = Pi.single b (1 : S b) c * e c (j b) :=
      (map_mul (e c) _ _).trans (congrArg (· * e c (j b)) (congrFun (hε b) c))
    refine Eq.trans ?_ (map_sum (e c) _ _).symm
    rw [Finset.sum_eq_single c]
    · rw [h₁, Pi.single_eq_same, one_mul]
      exact (hj' c).symm
    · intro b _ hb
      rw [h₁, Pi.single_eq_of_ne hb.symm, zero_mul]
    · exact fun hc ↦ (hc (Finset.mem_univ c)).elim)
  rw [key]
  exact I.sum_mem fun c _ ↦ I.mul_mem_left _ (hj c)

/-- **Products of powers of ideals in a product of algebras**, when each of the ideals is principal
in one of the factors and everything in the others. -/
theorem mem_prod_pow_iff {I : Type*} [Fintype I] {𝔦 : I → Ideal R} {l : I → J} {x : ∀ c, S c}
    (h₁ : ∀ i, (𝔦 i).map (e (l i)).toRingHom = Ideal.span {x (l i)})
    (h₂ : ∀ i c, l i ≠ c → (𝔦 i).map (e c).toRingHom = ⊤) (m : I → ℕ) {r : R} :
    r ∈ ∏ i, 𝔦 i ^ m i ↔ ∀ c, x c ^ ∑ i with l i = c, m i ∣ e c r := by
  have key (c : J) : (∏ i, 𝔦 i ^ m i).map (e c).toRingHom =
      Ideal.span {x c ^ ∑ i with l i = c, m i} := by
    rw [← Ideal.span_singleton_pow, ← Finset.prod_pow_eq_pow_sum, Finset.prod_filter]
    refine (map_prod (Ideal.mapHom (e c).toRingHom) _ _).trans
      (Finset.prod_congr rfl fun i _ ↦ (Ideal.map_pow _ _ _).trans ?_)
    split_ifs with hi
    · subst hi
      rw [h₁]
    · rw [h₂ i c hi, Ideal.top_pow, Ideal.one_eq_top]
  refine ⟨fun hr c ↦ Ideal.mem_span_singleton.1 (key c ▸ Ideal.mem_map_of_mem (e c).toRingHom hr),
    fun hr ↦ mem_of_forall_mem_map h fun c ↦ ?_⟩
  rw [key c]
  exact Ideal.mem_span_singleton.2 (hr c)

end MainEquivalence
