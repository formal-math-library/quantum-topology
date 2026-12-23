/-
The exact cohomology sequence of a pair, counted in dimensions up to degree two.
-/
import Canon.Lemmas.RelativeCohomology.Forget
import Canon.Lemmas.RelativeCohomology.ForgetEmpty
import Canon.Lemmas.RelativeCohomology.TripleExact
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularHomology.CharZeroRank

/-!
# Dimensions in the exact sequence of a pair

The dimension of the real cohomology of a space is its Betti number, and the exact sequence of a
pair `(X, S)` gives the rank of `H²(X, S; ℝ) → H²(X; ℝ)` from the dimensions in lower degrees.

## Main results

* `AlgebraicTopology.finrank_relativeCohomology_empty`
* `AlgebraicTopology.finrank_range_forget_two_add`
-/

open Set Module

noncomputable section

namespace AlgebraicTopology

/-- The dimension of real cohomology relative to the empty set is the Betti number. -/
theorem finrank_relativeCohomology_empty (X : Type) [TopologicalSpace X] (n : ℕ) :
    finrank ℝ (relativeCohomology ℝ X ℝ ∅ n) = (bettiNumber n X).toNat := by
  rw [(LinearEquiv.ofBijective _
      (relativeCohomology.forget_empty_bijective ℝ ℝ (rfl : (∅ : Set X) = ∅) n)).finrank_eq,
    (LinearEquiv.ofBijective _
      (singularCohomologyB.kronecker_bijective_of_field ℝ X ℝ n)).finrank_eq]
  exact Subspace.dual_finrank_eq.trans (finrank_homology_of_charZero ℝ X n)

variable {X : Type} [TopologicalSpace X] (S : Set X)

/-- **The exact sequence of a pair in dimensions.**  For a pair with cohomology of finite dimension
the rank of `H²(X, S; ℝ) → H²(X; ℝ)` is the alternating sum of the dimensions before it. -/
theorem finrank_range_forget_two_add
    (hX : ∀ n, FiniteDimensional ℝ (relativeCohomology ℝ X ℝ ∅ n))
    (hS : ∀ n, FiniteDimensional ℝ (relativeCohomology ℝ X ℝ S n)) :
    finrank ℝ (LinearMap.range (relativeCohomology.forget ℝ X ℝ S 2)) +
        (bettiNumber 1 S).toNat + finrank ℝ (relativeCohomology ℝ X ℝ S 1) +
          (bettiNumber 0 X).toNat =
      finrank ℝ (relativeCohomology ℝ X ℝ S 2) + (bettiNumber 1 X).toNat +
        (bettiNumber 0 S).toNat + finrank ℝ (relativeCohomology ℝ X ℝ S 0) := by
  have hι : MapsTo ((ContinuousMap.id X).restrict S) (Subtype.val ⁻¹' ∅) ∅ := mapsTo_empty _ _
  let f : ∀ n, relativeCohomology ℝ X ℝ S n →ₗ[ℝ] relativeCohomology ℝ X ℝ ∅ n := fun n =>
    relativeCohomology.map ℝ ℝ n (ContinuousMap.id X) (mapsTo_empty _ _)
  let g : ∀ n, relativeCohomology ℝ X ℝ ∅ n →ₗ[ℝ] relativeCohomology ℝ S ℝ (Subtype.val ⁻¹' ∅) n :=
    fun n => relativeCohomology.map ℝ ℝ n ((ContinuousMap.id X).restrict S) hι
  let δ : ∀ n, relativeCohomology ℝ S ℝ (Subtype.val ⁻¹' ∅) n →ₗ[ℝ]
    relativeCohomology ℝ X ℝ S (n + 1) := relativeCohomology.connecting ℝ ℝ S _
  have hf : finrank ℝ (LinearMap.range (relativeCohomology.forget ℝ X ℝ S 2)) =
      finrank ℝ (LinearMap.range (f 2)) := by
    rw [← (LinearEquiv.ofBijective _ (relativeCohomology.forget_empty_bijective ℝ ℝ
      (rfl : (∅ : Set X) = ∅) 2)).finrank_map_eq (LinearMap.range (f 2)), ← LinearMap.range_comp]
    exact congrArg (fun l => finrank ℝ (LinearMap.range l)) (LinearMap.ext fun c =>
      (relativeCohomology.forget_map_id ℝ ℝ 2 _ c).symm)
  have hB : ∀ n, LinearMap.range (f n) = LinearMap.ker (g n) := fun n =>
    le_antisymm (LinearMap.range_le_ker_iff.2 (LinearMap.ext fun c =>
      relativeCohomology.map_restrict_map_id ℝ ℝ (T := ∅) n _ hι c)) fun c hc =>
        relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero ℝ ℝ (T := ∅) n _ hι c hc
  have hC : ∀ n, LinearMap.range (g n) = LinearMap.ker (δ n) := fun n =>
    le_antisymm (LinearMap.range_le_ker_iff.2 (LinearMap.ext fun c =>
      relativeCohomology.connecting_map_restrict ℝ ℝ (T := ∅) n hι c)) fun c hc =>
        relativeCohomology.exists_map_restrict_eq_of_connecting_eq_zero ℝ ℝ (T := ∅) n
          (empty_subset _) hι c hc
  have hA : ∀ n, LinearMap.range (δ n) = LinearMap.ker (f (n + 1)) := fun n =>
    le_antisymm (LinearMap.range_le_ker_iff.2 (LinearMap.ext fun c =>
      relativeCohomology.map_id_connecting ℝ ℝ (T := ∅) n _ c)) fun c hc =>
        relativeCohomology.exists_connecting_eq_of_map_id_eq_zero ℝ ℝ (T := ∅) n _ c hc
  have h0 : LinearMap.ker (f 0) = ⊥ := LinearMap.ker_eq_bot'.2 fun c hc => by
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    change relativeCohomology.map ℝ ℝ 0 (ContinuousMap.id X) _ _ = 0 at hc
    rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_zero_iff] at hc
    exact (relativeCohomology.mk_eq_zero_iff φ).2 hc
  have hfin : ∀ n, FiniteDimensional ℝ
      (relativeCohomology ℝ S ℝ (Subtype.val ⁻¹' (∅ : Set X)) n) := fun n => by
    have : FiniteDimensional ℝ (LinearMap.ker (δ n)) := by rw [← hC n]; infer_instance
    have : FiniteDimensional ℝ (relativeCohomology ℝ S ℝ (Subtype.val ⁻¹' (∅ : Set X)) n ⧸
      LinearMap.ker (δ n)) := Module.Finite.equiv (δ n).quotKerEquivRange.symm
    exact Module.Finite.of_submodule_quotient (LinearMap.ker (δ n))
  -- the ranks of the three kinds of maps
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℕ, ∀ n, finrank ℝ (LinearMap.range (f n)) = r n := ⟨_, fun _ => rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℕ, ∀ n, finrank ℝ (LinearMap.range (g n)) = s n := ⟨_, fun _ => rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℕ, ∀ n, finrank ℝ (LinearMap.range (δ n)) = t n := ⟨_, fun _ => rfl⟩
  have e0 : r 0 = finrank ℝ (relativeCohomology ℝ X ℝ S 0) := by
    rw [← hr, ← LinearMap.finrank_range_add_finrank_ker (f 0), h0, finrank_bot, add_zero]
  have e1 : ∀ n, r n + s n = (bettiNumber n X).toNat := fun n => by
    rw [← hr, ← hs, hB, add_comm, LinearMap.finrank_range_add_finrank_ker,
      finrank_relativeCohomology_empty]
  have e2 : ∀ n, s n + t n = (bettiNumber n S).toNat := fun n => by
    rw [← hs, ← ht, hC, add_comm, ← finrank_relativeCohomology_empty]
    exact LinearMap.finrank_range_add_finrank_ker (δ n)
  have e3 : ∀ n, t n + r (n + 1) = finrank ℝ (relativeCohomology ℝ X ℝ S (n + 1)) := fun n => by
    rw [← hr, ← ht, hA, add_comm, LinearMap.finrank_range_add_finrank_ker]
  have e4 : t 0 + r 1 = finrank ℝ (relativeCohomology ℝ X ℝ S 1) := e3 0
  have e5 : t 1 + r 2 = finrank ℝ (relativeCohomology ℝ X ℝ S 2) := e3 1
  rw [hf, hr, ← e0, ← e1 0, ← e1 1, ← e2 0, ← e2 1, ← e4, ← e5]
  omega

end AlgebraicTopology
