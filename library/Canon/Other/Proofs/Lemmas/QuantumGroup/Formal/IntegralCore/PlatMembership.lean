import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.BraidBeads.Absorption
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.BraidCommutator
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.BraidedMerge
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.EvenCrossing
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.EvenFamily
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.EvenLattice
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.MixedFormAntipode
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.MixedFormProducts

/-!
# Plats of commutators of pure braids in the completed plain core

The braid generators preserve the completion of the braided core that keeps track of the mixed
form. So when the value of `⁅σ₁², σ₂²⁆` and its inverse lie in it, so do the values of all
commutators of pure braids. Closed by caps and block products they lie in the completion of the
plain core, and with them the value of every plat whose pure braid has vanishing counts between the
blocks.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Sections 7.10 and 8.7.

## Main definitions

* `Canon.FormalQuantumGroup.evenMixedCompletion`, `evenPlainMixedCompletion`: the two completions.

## Main results

* `Canon.FormalQuantumGroup.one_mem_braidedCore_evenMonomial`: the unit.
* `Canon.FormalQuantumGroup.IsStandardData.braidValue_mem_mixedCompletion`: the commutators.
* `Canon.FormalQuantumGroup.IsStandardData.platValue_mem_mixedCompletion`: the plats of pure
  braids with vanishing counts.
-/

noncomputable section

open scoped LaurentPolynomial commutatorElement

namespace Canon.FormalQuantumGroup

open BraidGroup (natGen)

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}
  {n : ℕ}

variable (D d w) in
/-- The completion of the braided core of the even monomials that keeps track of the mixed
form. -/
abbrev evenMixedCompletion (n : ℕ) : AddSubgroup (RootPower D.a d n) :=
  mixedCompletion (braidedCore (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) n)
    (mixedPower D d w n).toAddSubgroup

variable (D d w) in
/-- The completion of the plain core of the even monomials that keeps track of the mixed form. -/
abbrev evenPlainMixedCompletion (n : ℕ) : AddSubgroup (RootPower D.a d n) :=
  mixedCompletion (braidedCore (evenMonomial D d w) 0 (pbwScaleRoot D) n)
    (mixedPower D d w n).toAddSubgroup

/-- The empty monomial is `1`. -/
theorem evenMonomial_zero : evenMonomial D d w ((0, 0, 0) : PBWIndex w) = 1 := by
  rw [evenMonomial_cartan_zero, pbwMonomial_zero]

omit [Fintype I] [DecidableEq I] in
/-- The empty monomial has weight zero. -/
theorem pbwWeight_zero : pbwWeight D ((0, 0, 0) : PBWIndex w) = 0 := by simp [pbwWeight]

omit [DecidableEq I] in
/-- The scaling root of the empty monomial is `1`. -/
theorem pbwScaleRoot_zero : pbwScaleRoot D ((0, 0, 0) : PBWIndex w) = 1 := by
  simp [pbwScaleRoot, qFactorialRoot]

/-- The unit of a leg is in the plain integral lattice of the even monomials. -/
theorem one_mem_weightSpan_evenMonomial :
    (1 : RootPower D.a d 1) ∈ weightSpan (evenMonomial D d w) (0 : PBWIndex w → I →₀ ℤ) 0 := by
  rw [← map_one (rootLeg D.a d (0 : Fin 1)), ← evenMonomial_zero (w := w)]
  exact Submodule.subset_span ⟨⟨(0, 0, 0), rfl⟩, rfl⟩

/-- The unit of a leg is in the plain lattice of the even monomials. -/
theorem one_mem_weightLattice_evenMonomial :
    (1 : RootPower D.a d 1) ∈
      weightLattice (evenMonomial D d w) (0 : PBWIndex w → I →₀ ℤ) (pbwScaleRoot D) 0 := by
  rw [weightLattice_zero]
  refine Submodule.subset_span ⟨(0, 0, 0), ?_⟩
  simp [evenMonomial_zero, pbwScaleRoot_zero]

/-- The unit is in the braided core of the even monomials. -/
theorem one_mem_braidedCore_evenMonomial :
    (1 : RootPower D.a d n) ∈
      braidedCore (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) n := by
  have e : (1 : RootPower D.a d n) = transmutedTensor D.a d (0 : Fin n → I →₀ ℤ) fun _ ↦ 1 := by
    rw [transmutedTensor_zero, legTensor_apply]
    exact (List.prod_eq_one fun y hy ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
      exact map_one _).symm
  rw [e]
  refine transmutedTensor_mem_braidedCore (fun _ ↦ ?_) fun _ ↦ ?_
  · refine Submodule.subset_span ⟨⟨(0, 0, 0), pbwWeight_zero⟩, ?_⟩
    simp [evenMonomial_zero, pbwScaleRoot_zero]
  · refine Submodule.subset_span ⟨⟨(0, 0, 0), pbwWeight_zero⟩, ?_⟩
    simp [evenMonomial_zero]

variable (h : IsStandardData D d w)

/-- The powers of the mixed form as subrings. -/
def mixedPowerSubring (n : ℕ) : Subring (RootPower D.a d n) :=
  { (mixedPower D d w n).toAddSubgroup with
    one_mem' := one_mem_mixedPower n
    mul_mem' := fun hx hy ↦ h.mul_mem_mixedPower hx hy }

/-- The braided core of the even monomials as a subring. -/
def evenBraidedSubring (n : ℕ) : Subring (RootPower D.a d n) :=
  { braidedCore (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) n with
    one_mem' := one_mem_braidedCore_evenMonomial
    mul_mem' := fun hx hy ↦ h.mul_mem_braidedCore_evenMonomial hx hy }

section Plat

variable
  (hbase : (braidValue h ⁅natGen n 0 ^ 2, natGen n 1 ^ 2⁆ : RootPower D.a d n) ∈
    evenMixedCompletion D d w n)
  (hbase' : (((braidValue h ⁅natGen n 0 ^ 2, natGen n 1 ^ 2⁆)⁻¹ : (RootPower D.a d n)ˣ) :
      RootPower D.a d n) ∈ evenMixedCompletion D d w n)

include hbase hbase' in
/-- The values of commutators of pure braids lie in the completion of the braided core that keeps
track of the mixed form. -/
theorem IsStandardData.braidValue_mem_mixedCompletion {c : BraidGroup n}
    (hc : c ∈ ⁅BraidGroup.pureBraidGroup n, BraidGroup.pureBraidGroup n⁆) :
    (braidValue h c : RootPower D.a d n) ∈ evenMixedCompletion D d w n :=
  braidValue_mem_of_mem_commutator h
    (mixedCompletionSubring (evenBraidedSubring h n) (mixedPowerSubring h n)
      fun _ _ hy ↦ rootPochhammer_smul_mem_braidedCore _ hy)
    (fun _ _ hx ↦ h.conj_swap_mem_evenMixedCompletion rfl hx)
    (fun _ _ hx ↦ h.swap_conj_mem_evenMixedCompletion rfl hx) hbase hbase' hc

end Plat

/-- Caps and block products take what lies in the completion of the braided core into that of the
plain core. -/
theorem IsStandardData.blockMerge_capPairs_mem {m : ℕ}
    (f : Fin m → Fin n) {x : RootPower D.a d (m * 2)}
    (hx : x ∈ evenMixedCompletion D d w (m * 2)) :
    blockMerge D.a d f (capPairs h x) ∈ evenPlainMixedCompletion D d w n := by
  have he := linearIndependent_rootLeg_evenMonomial h
  have h1 : ∀ J K, evenMonomial D d w J * evenMonomial D d w K ∈
      integralSpan D d (evenMonomial D d w) := fun J K ↦ h.mul_mem_integralSpan_evenMonomial
    (Submodule.subset_span ⟨J, rfl⟩) (Submodule.subset_span ⟨K, rfl⟩)
  have h2 := h.smul_evenMonomial_mul_mem_scaledSpan
  have hS1 := h.K_mul_antipode_evenMonomial_mem
  have hS2 := h.smul_K_mul_antipode_evenMonomial_mem h.evenDualLattice_mul_self_le
  have hmulU : ∀ x ∈ mixedLattice D d w, ∀ y ∈ mixedLattice D d w, x * y ∈ mixedLattice D d w :=
    fun _ hx _ hy ↦ h.mul_mem_mixedLattice hx hy
  refine blockMerge_mem_mixedCompletion hmulU one_mem_weightSpan_evenMonomial ?_
    one_mem_weightLattice_evenMonomial ?_ f (capPairs_mem_mixedCompletion hmulU h
      (fun _ hy ↦ h.antipode_mem_mixedLattice hy)
      (capValue_mem_weightSpan h _ h1 hS1)
      (capValue_mem_weightLattice h _ h1 hS1 he h2 hS2) hx)
  · rw [weightSpan_zero]
    intro a ha b hb
    exact map_mem_parameterSpan ((LinearMap.mul (PowerSeries ℂ) (RootPower D.a d 1)).flip b)
      (fun J ↦ map_mem_parameterSpan ((LinearMap.mul (PowerSeries ℂ) (RootPower D.a d 1))
        (rootLeg D.a d 0 (evenMonomial D d w J)))
        (fun K ↦ by simpa using rootLeg_mem_parameterSpan (h1 J K)) hb) ha
  · rw [weightLattice_zero]
    intro a ha b hb
    exact legLattice_mul_mem he h1 h2 ha hb

open BraidGroup (pureBraidGroup crossingCount) in
/-- The value of a plat whose pure braid has vanishing alternating counts between the blocks lies
in the completion of the plain core that keeps track of the mixed form. -/
theorem IsStandardData.platValue_mem_mixedCompletion {m : ℕ}
    (hbase : (braidValue h ⁅natGen (m * 2) 0 ^ 2, natGen (m * 2) 1 ^ 2⁆ :
      RootPower D.a d (m * 2)) ∈ evenMixedCompletion D d w (m * 2))
    (hbase' : (((braidValue h ⁅natGen (m * 2) 0 ^ 2, natGen (m * 2) 1 ^ 2⁆)⁻¹ :
      (RootPower D.a d (m * 2))ˣ) : RootPower D.a d (m * 2)) ∈ evenMixedCompletion D d w (m * 2))
    (f : Fin m → Fin n) (hblock : ∀ ⦃i j l : Fin m⦄, i ≤ j → j ≤ l → f i = f l → f j = f i)
    (p : pureBraidGroup (m * 2))
    (hp : ∀ i j : Fin n, (∑ x : Fin (m * 2) × Fin (m * 2),
      if x.1 < x.2 ∧ positionBlock f x.1 = i ∧ positionBlock f x.2 = j then
        (-1 : ℤ) ^ ((x.1 : ℕ) + (x.2 : ℕ)) *
          crossingCount (p : BraidGroup (m * 2)) id s(x.1, x.2) else 0) = 0) :
    blockMerge D.a d f
        (capPairs h (braidValue h (p : BraidGroup (m * 2)) : RootPower D.a d (m * 2))) ∈
      evenPlainMixedCompletion D d w n :=
  blockMerge_capPairs_braidValue_mem h f hblock _
    (fun _ hg ↦ h.blockMerge_capPairs_mem f
      (h.braidValue_mem_mixedCompletion hbase hbase' hg)) p hp

end Canon.FormalQuantumGroup

end
