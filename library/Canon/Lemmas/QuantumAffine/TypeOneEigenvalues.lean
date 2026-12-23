import Canon.Lemmas.QuantumGroup.QuantumAffine.Presentation
import Canon.QuantumGroup.QuantumAffineModule
import Mathlib.LinearAlgebra.Eigenspace.Pi

/-!
# Modules of type 1 by their eigenvalues

A module over the quantum affine algebra is of type 1 when `c^{1/2}` acts as the identity and the
module is spanned by common eigenvectors of the `k_i`, the eigenvalue of `k_i` being a power of
`q_i`.  In finite dimensions it is enough to look at one `k_i` at a time.

## Main results

* `QuantumGroup.QuantumAffine.isTypeOne_iff_iSup_eigenspace`: a finite-dimensional module is of
  type 1 exactly when `c^{1/2}` acts as the identity and each `k_i` is diagonalisable with powers
  of `q_i` as eigenvalues.
-/

open Module

namespace QuantumGroup.QuantumAffine

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]

/-- If the eigenspaces of the numbers `g n` span, a generalised eigenspace is the eigenspace of one
of these numbers, or zero. -/
theorem exists_eq_of_iSup_eigenspace_eq_top {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M]
    {f : End K M} {g : ι → K} (h : ⨆ n, f.eigenspace (g n) = ⊤) {c : K}
    (hc : f.maxGenEigenspace c ≠ ⊥) :
    ∃ n, g n = c ∧ f.maxGenEigenspace c ≤ f.eigenspace (g n) := by
  have hdis := f.independent_maxGenEigenspace c
  by_cases hn : ∃ n, g n = c
  · obtain ⟨n, rfl⟩ := hn
    refine ⟨n, rfl, fun u hu => ?_⟩
    have hle : (⊤ : Submodule K M) ≤
        f.eigenspace (g n) ⊔ ⨆ (e) (_ : e ≠ g n), f.maxGenEigenspace e := by
      rw [← h]
      refine iSup_le fun m => ?_
      rcases eq_or_ne (g m) (g n) with hm | hm
      · exact hm ▸ le_sup_left
      · exact (End.eigenspace_le_maxGenEigenspace.trans
          (le_iSup₂_of_le (g m) hm le_rfl)).trans le_sup_right
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hle Submodule.mem_top : u ∈ _)
    have hb0 : b = 0 := Submodule.disjoint_def.mp hdis b
      ((Submodule.add_mem_iff_right _ (End.eigenspace_le_maxGenEigenspace ha)).mp hu) hb
    rwa [hb0, add_zero]
  · refine absurd (eq_bot_iff.mpr fun u hu => ?_) hc
    refine Submodule.disjoint_def.mp hdis u hu ((?_ : (⊤ : Submodule K M) ≤ _) Submodule.mem_top)
    rw [← h]
    exact iSup_le fun m => End.eigenspace_le_maxGenEigenspace.trans
      (le_iSup₂_of_le (g m) (fun hm => hn ⟨m, hm⟩) le_rfl)

variable (C q V) in
/-- A finite-dimensional module over the quantum affine algebra is of type 1 exactly when
`c^{1/2}` acts as the identity and each `k_i` is diagonalisable with powers of `q_i` as
eigenvalues. -/
theorem isTypeOne_iff_iSup_eigenspace [FiniteDimensional ℂ V] :
    IsTypeOne C q V ↔ (∀ v : V, cHalf C q 1 • v = v) ∧
      ∀ i, ⨆ n : ℤ, End.eigenspace (Algebra.lsmul ℂ ℂ V (k C q 1 i))
        ((qPow C q i : ℂ) ^ n) = ⊤ := by
  refine and_congr_right fun _ => ⟨fun h i => ?_, fun h => ?_⟩
  · rw [eq_top_iff, ← h]
    refine iSup_le fun y => le_iSup_of_le (y i) fun v hv => End.mem_eigenspace_iff.mpr ?_
    simpa using! hv i
  · have hcomm : Pairwise fun i j => Commute (Algebra.lsmul ℂ ℂ V (k C q 1 i))
        (Algebra.lsmul ℂ ℂ V (k C q 1 j)) :=
      fun i j _ => Commute.map (k_mul_k_comm i j) (Algebra.lsmul ℂ ℂ V)
    have htop := End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
      _ hcomm fun i => eq_top_iff.mpr ?_
    · rw [eq_top_iff, ← htop]
      refine iSup_le fun χ => ?_
      by_cases hχ : ∃ i, (Algebra.lsmul ℂ ℂ V (k C q 1 i)).maxGenEigenspace (χ i) = ⊥
      · obtain ⟨i, hi⟩ := hχ
        exact (iInf_le _ i).trans (hi.le.trans bot_le)
      · push Not at hχ
        choose y hy using fun i => exists_eq_of_iSup_eigenspace_eq_top (h i) (hχ i)
        refine le_iSup_of_le y fun v hv i => ?_
        simpa using! End.mem_eigenspace_iff.mp ((hy i).2 ((Submodule.mem_iInf _).mp hv i))
    · rw [← h i]
      exact iSup_le fun n => End.eigenspace_le_maxGenEigenspace.trans (le_iSup _ _)

end QuantumGroup.QuantumAffine
