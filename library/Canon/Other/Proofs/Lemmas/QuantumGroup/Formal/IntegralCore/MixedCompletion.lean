import Canon.Other.Proofs.Lemmas.Algebra.Adic.FiltrationCompletion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.BraidedExpansion

/-!
# Completions of the core that keep track of a second lattice

For a lattice `L`, as the braided core, and a second one `U`, as a power of the mixed form, the
step `k` consists of the elements of `U` that are multiples of `(q; q)ₖ` in `L`. The completion
along these steps is smaller than that of `L`; the sums it consists of have every partial sum in
`U`, which the evaluation at roots of unity needs.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Section 8.7.

## Main definitions

* `Canon.FormalQuantumGroup.mixedStep`, `mixedCompletion`: the steps and the completion.
* `Canon.FormalQuantumGroup.mixedCompletionSubring`: for two subrings it is a subring.

## Main results

* `Canon.FormalQuantumGroup.mixedCompletion_le`: it lies in the completion of the first lattice.
* `Canon.FormalQuantumGroup.map_mem_mixedCompletion`: maps of both lattices act on it.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T)

namespace Canon.FormalQuantumGroup

variable {I : Type*} {a : I → I → ℤ} {d : I → ℂˣ} {m n : ℕ}

/-- The elements of `U` that are multiples of `(q; q)ₖ` in `L`. -/
def mixedStep (L U : AddSubgroup (RootPower a d n)) (k : ℕ) : AddSubgroup (RootPower a d n) :=
  L.map (DistribSMul.toAddMonoidHom _ (rootPochhammer ℂ k)) ⊓ U

/-- The completion along the steps. -/
def mixedCompletion (L U : AddSubgroup (RootPower a d n)) : AddSubgroup (RootPower a d n) :=
  filtrationCompletion (PowerSeries.X : PowerSeries ℂ) (mixedStep L U)

variable {L U : AddSubgroup (RootPower a d n)} {x : RootPower a d n}

theorem mem_mixedStep {k : ℕ} :
    x ∈ mixedStep L U k ↔ (∃ u ∈ L, rootPochhammer ℂ k • u = x) ∧ x ∈ U := by
  simp [mixedStep, AddSubgroup.mem_map]

/-- The steps tend to zero. -/
theorem exists_dvd_of_mem_mixedStep (L U : AddSubgroup (RootPower a d n)) (Q : ℕ) :
    ∃ K, ∀ k, K ≤ k → ∀ y ∈ mixedStep L U k, ∃ z, y = (PowerSeries.X : PowerSeries ℂ) ^ Q • z :=
  ⟨Q, fun k hk y hy ↦ by
    obtain ⟨⟨u, -, rfl⟩, -⟩ := mem_mixedStep.1 hy
    obtain ⟨r, hr⟩ := (pow_dvd_pow (PowerSeries.X : PowerSeries ℂ)
      (show Q ≤ 2 * k by omega)).trans (X_pow_dvd_rootPochhammer ℂ k)
    exact ⟨r • u, by rw [hr, mul_smul]⟩⟩

/-- The completion lies in that of the first lattice. -/
theorem mixedCompletion_le : mixedCompletion L U ≤ integralCompletion L :=
  filtrationCompletion_le_filteredCompletion fun _ _ hy ↦
    let ⟨u, hu, h⟩ := (mem_mixedStep.1 hy).1
    ⟨u, hu, h.symm⟩

/-- A multiple of `(q; q)ₖ` in `L` that lies in `U` is in the completion. -/
theorem smul_mem_mixedCompletion {k : ℕ} (hx : x ∈ L) (hU : rootPochhammer ℂ k • x ∈ U) :
    rootPochhammer ℂ k • x ∈ mixedCompletion L U :=
  mem_filtrationCompletion_of_mem (mem_mixedStep.2 ⟨⟨x, hx, rfl⟩, hU⟩)

/-- An element of both lattices is in the completion. -/
theorem mem_mixedCompletion_of_mem (hx : x ∈ L) (hU : x ∈ U) : x ∈ mixedCompletion L U := by
  simpa [rootPochhammer_zero] using
    smul_mem_mixedCompletion (k := 0) hx (by simpa [rootPochhammer_zero] using hU)

/-- Families of elements of the steps of indices tending to infinity sum into the completion. -/
theorem mem_mixedCompletion_of_hasAdicSum {P : Type*} {ν : P → ℕ}
    (hν : ∀ j, {p | ν p ≤ j}.Finite) {f : P → RootPower a d n}
    (hf : ∀ p, f p ∈ mixedStep L U (ν p))
    (hx : HasAdicSum (PowerSeries.X : PowerSeries ℂ) f x) : x ∈ mixedCompletion L U :=
  mem_filtrationCompletion_of_hasAdicSum hν hf hx

/-- The product of two of the symbols is a multiple of the later one in a stable lattice. -/
theorem rootPochhammer_smul_smul_mem (hL : ∀ j, ∀ y ∈ L, rootPochhammer ℂ j • y ∈ L) (j k : ℕ)
    (hx : x ∈ L) : ∃ u ∈ L, rootPochhammer ℂ (max j k) • u =
      rootPochhammer ℂ j • rootPochhammer ℂ k • x := by
  rcases le_total j k with h | h
  · exact ⟨_, hL j x hx, by rw [max_eq_right h, smul_comm]⟩
  · exact ⟨_, hL k x hx, by rw [max_eq_left h]⟩

variable {L' U' : AddSubgroup (RootPower a d m)}

/-- A linear map that respects both lattices respects the completion. -/
theorem map_mem_mixedCompletion (g : RootPower a d n →ₗ[PowerSeries ℂ] RootPower a d m)
    (hgL : ∀ y ∈ L, g y ∈ L') (hgU : ∀ y ∈ U, g y ∈ U') (hx : x ∈ mixedCompletion L U) :
    g x ∈ mixedCompletion L' U' :=
  map_mem_filtrationCompletion g (fun k y hy ↦ by
    obtain ⟨⟨u, hu, rfl⟩, hyU⟩ := mem_mixedStep.1 hy
    exact mem_mixedStep.2 ⟨⟨g u, hgL u hu, (map_smul g _ u).symm⟩, hgU _ hyU⟩) hx

section Subring

variable (S V : Subring (RootPower a d n))

/-- For two subrings, the first stable under the symbols, the completion is a subring. -/
def mixedCompletionSubring (hS : ∀ j, ∀ y ∈ S, rootPochhammer ℂ j • y ∈ S) :
    Subring (RootPower a d n) :=
  { mixedCompletion S.toAddSubgroup V.toAddSubgroup with
    one_mem' := mem_mixedCompletion_of_mem S.one_mem V.one_mem
    mul_mem' := fun hx hy ↦ mul_mem_filtrationCompletion
      (exists_dvd_of_mem_mixedStep S.toAddSubgroup V.toAddSubgroup) (fun j k y hy z hz ↦ by
        obtain ⟨⟨u, hu, rfl⟩, hyV⟩ := mem_mixedStep.1 hy
        obtain ⟨⟨v, hv, rfl⟩, hzV⟩ := mem_mixedStep.1 hz
        obtain ⟨w, hw, hwuv⟩ := rootPochhammer_smul_smul_mem (L := S.toAddSubgroup) hS j k
          (S.mul_mem hu hv : u * v ∈ S.toAddSubgroup)
        exact mem_mixedStep.2 ⟨⟨w, hw, by rw [hwuv, smul_mul_assoc, mul_smul_comm]⟩,
          V.mul_mem hyV hzV⟩) hx hy }

end Subring

section Basis

variable {ι κ : Type*} {e : ι → RootPower a d n} {s : ι → PowerSeries ℂ} {e' : κ → RootPower a d m}
  {r : κ → PowerSeries ℂ}

end Basis

end Canon.FormalQuantumGroup

end
