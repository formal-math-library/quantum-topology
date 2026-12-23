/-
Filtrations from chains of submodules and a count of dimensions.
-/
import Canon.Lemmas.Tilting.Filtration
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Filtrations from a chain of submodules and a count of dimensions

* `Tilting.finrank_subquotient_add`: `dim (N' / N) + dim N = dim N'` for submodules `N ≤ N'` of
  a finite-dimensional module over an algebra over a field.
* `Tilting.HasFiltration.of_chain_of_surjective`: a chain of submodules from `0` to the whole
  module whose successive quotients are images of members of a family, with the dimension of
  the module equal to the sum of the dimensions of these members, is a filtration with
  subquotients in the family.
-/

namespace Tilting

open Module

section Chain

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]
variable {ι : Type*} {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module A (W i)]
  [∀ i, Module k (W i)] [∀ i, IsScalarTower k A (W i)] [∀ i, Module.Finite k (W i)]
variable {V : Type*} [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
  [Module.Finite k V]

/-- A submodule over an algebra of a finite-dimensional module is finite-dimensional. -/
theorem finite_submodule (N : Submodule A V) : Module.Finite k N :=
  Module.Finite.of_injective (N.subtype.restrictScalars k) N.injective_subtype

/-- The dimension of a subquotient `N' / N` of a finite-dimensional module over an algebra:
`dim (N' / N) + dim N = dim N'`. -/
theorem finrank_subquotient_add {N N' : Submodule A V} (h : N ≤ N') :
    finrank k (N' ⧸ N.submoduleOf N') + finrank k N = finrank k N' := by
  have := finite_submodule (k := k) N'
  have h1 := Submodule.finrank_quotient_add_finrank ((N.submoduleOf N').restrictScalars k)
  have h2 : finrank k (N' ⧸ (N.submoduleOf N').restrictScalars k) =
      finrank k (N' ⧸ N.submoduleOf N') :=
    (Submodule.Quotient.restrictScalarsEquiv k (N.submoduleOf N')).finrank_eq
  have h3 : finrank k ((N.submoduleOf N').restrictScalars k) = finrank k N :=
    ((Submodule.submoduleOfEquivOfLe h).restrictScalars k).finrank_eq
  rw [← h2, ← h3]
  exact h1

/-- A chain of submodules `0 = M 0 ≤ M 1 ≤ ⋯ ≤ M (n + 1) = V` of a finite-dimensional module
over an algebra in which every quotient `M (b + 1) / M b` is the image of a member `W (i b)` of
the family, the dimension of `V` being the sum of the dimensions of these members, is a
filtration with subquotients in the family: by the count of dimensions the surjections are
isomorphisms. -/
theorem HasFiltration.of_chain_of_surjective (M : ℕ → Submodule A V) (n : ℕ) (i : ℕ → ι)
    (hmono : ∀ b, M b ≤ M (b + 1)) (h0 : M 0 = ⊥) (hn : M (n + 1) = ⊤)
    (hsurj : ∀ b ≤ n, ∃ f : W (i b) →ₗ[A] (M (b + 1) ⧸ (M b).submoduleOf (M (b + 1))),
      Function.Surjective f)
    (hdim : finrank k V = ∑ b ∈ Finset.range (n + 1), finrank k (W (i b))) :
    HasFiltration A W V := by
  have hfin : ∀ j, Module.Finite k (M j) := fun j => finite_submodule (M j)
  have hsum : ∀ j, ∑ b ∈ Finset.range j,
      finrank k (M (b + 1) ⧸ (M b).submoduleOf (M (b + 1))) = finrank k (M j) := by
    intro j
    induction j with
    | zero =>
      rw [Finset.sum_range_zero, h0]
      exact (finrank_zero_of_subsingleton).symm
    | succ j ih => rw [Finset.sum_range_succ, ih, add_comm, finrank_subquotient_add (hmono j)]
  have hle : ∀ b ∈ Finset.range (n + 1),
      finrank k (M (b + 1) ⧸ (M b).submoduleOf (M (b + 1))) ≤ finrank k (W (i b)) := by
    intro b hb
    obtain ⟨f, hf⟩ := hsurj b (Nat.lt_succ_iff.1 (Finset.mem_range.1 hb))
    have h1 := LinearMap.finrank_range_le (f.restrictScalars k)
    have h2 : LinearMap.range (f.restrictScalars k) = ⊤ := LinearMap.range_eq_top.2 hf
    rwa [h2, finrank_top] at h1
  have htot : ∑ b ∈ Finset.range (n + 1),
      finrank k (M (b + 1) ⧸ (M b).submoduleOf (M (b + 1))) =
      ∑ b ∈ Finset.range (n + 1), finrank k (W (i b)) := by
    rw [hsum, hn, ← hdim]
    exact ((Submodule.topEquiv (R := A) (M := V)).restrictScalars k).finrank_eq
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 htot
  have hchain : ∀ j ≤ n + 1, Relation.ReflTransGen (IsFiltrationStep W) (M 0) (M j) := by
    intro j hj
    induction j with
    | zero => exact Relation.ReflTransGen.refl
    | succ j ih =>
      refine Relation.ReflTransGen.tail (ih (by omega)) ⟨hmono j, i j, ?_⟩
      obtain ⟨f, hf⟩ := hsurj j (by omega)
      have hinj : Function.Injective (f.restrictScalars k) :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (heq j (Finset.mem_range.2 (by omega))).symm).2 hf
      exact ⟨(LinearEquiv.ofBijective f ⟨hinj, hf⟩).symm⟩
  rw [hasFiltration_iff_reflTransGen, ← h0, ← hn]
  exact hchain (n + 1) le_rfl

end Chain

end Tilting
