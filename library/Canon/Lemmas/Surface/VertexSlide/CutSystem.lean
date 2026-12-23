/-
The curves of a normal curve system, renumbered and run forwards or backwards, as cut curves.
-/
import Canon.Lemmas.Surface.NormalCurve.Reverse
import Canon.Lemmas.Surface.NormalCurvePieces
import Canon.Lemmas.Surface.VertexSlide.States

/-!
# Cut curves of a renumbered and reversed normal system

A normal curve system of a smooth ideal triangulation can be cut at the edges, and each of its
curves, run forwards or backwards, is then a cut curve of the subset swept out by the system
(`Surface.IdealTriangulation.IsCutCurveOf`).  This file records the statement for a
renumbering of the curves with a direction for each of them, the form in which a second curve
system is compared with a first one, curve by curve.

## Main statements

* `Surface.IdealTriangulation.IsNormalSystem.exists_isCutCurveOf_comp_equiv_mul`: the curves of
  a normal system, renumbered and run forwards or backwards, are cut curves of the system, with
  the same union and pairwise disjoint.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {lam : IdealTriangulation S F E}

/-- **Cut curves of a renumbered and reversed normal system.**  Let `γ'` be a normal curve
system of a smooth ideal triangulation, `σ` a renumbering of its curves and `ε i = ± 1` a
direction for each of them.  Then every curve `s ↦ γ' (σ i) (ε i * s)` is a cut curve of the
subset swept out by the system; these curves sweep out the same subset, and two of them with
different indices do not meet. -/
theorem IsNormalSystem.exists_isCutCurveOf_comp_equiv_mul {o : Manifold.Orientation (𝓡∂ 2) S}
    (hsm : lam.IsSmooth (𝓡∂ 2) o) {n n' : ℕ} {γ' : Fin n' → ℝ → S}
    (hn' : lam.IsNormalSystem γ') (σ : Fin n ≃ Fin n') {ε : Fin n → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    ∃ (M : Fin n → ℕ) (T : Fin n → ℤ → ℝ) (G : Fin n → ℤ → F) (A B : Fin n → ℤ → Fin 3)
      (Y : Fin n → ℤ → ℝ → Fin 3 → ℝ),
      (∀ i, lam.IsCutCurveOf (⋃ i, range (γ' i)) (fun s => γ' (σ i) (ε i * s)) (M i) (T i)
        (G i) (A i) (B i) (Y i)) ∧
      (⋃ i, range (γ' i)) = ⋃ i, range (fun s => γ' (σ i) (ε i * s)) ∧
      ∀ i i' s s', γ' (σ i) (ε i * s) = γ' (σ i') (ε i' * s') → i = i' := by
  choose m t g a b y hcs using fun i =>
    (hn'.isEdgeTransverse i).exists_isCutStructure hsm (hn'.contMDiff i) (hn'.periodic i)
      (hn'.exists_mem_edgeSet i)
  have hfin := IsNormalSystem.finite_sideParams hcs
  have key : ∀ i : Fin n, ∃ (M : ℕ) (T : ℤ → ℝ) (G : ℤ → F) (A B : ℤ → Fin 3)
      (Y : ℤ → ℝ → Fin 3 → ℝ),
      lam.IsCutCurveOf (⋃ i, range (γ' i)) (fun s => γ' (σ i) (ε i * s)) M T G A B Y := by
    intro i
    have hsub : (range fun s => γ' (σ i) (ε i * s)) ⊆ ⋃ i, range (γ' i) := by
      rw [range_mul_eq (hε i)]
      exact subset_iUnion (fun i => range (γ' i)) (σ i)
    have hinj : ∀ s s', γ' (σ i) (ε i * s) = γ' (σ i) (ε i * s') → ∃ K : ℤ, s' = s + K :=
      fun s s' hss => hn'.toIsCurveSystem.eq_add_int_of_mul (σ i) (hε i) s s' hss
    rcases hε i with h1 | h1
    · obtain ⟨t'', f'', a'', b'', y'', hcut, hF, -, -, -⟩ :=
        hn'.exists_isCutStructure_of_start hcs (σ i) 0
      refine ⟨m (σ i), t'', f'', a'', b'', y'', ?_, hsub, hfin, hinj, hF⟩
      rw [h1]
      exact hcut
    · obtain ⟨t'', f'', a'', b'', y'', hcut, hF, -, -, -⟩ :=
        hn'.exists_isCutStructure_of_stop hcs (σ i) 0
      refine ⟨m (σ i), t'', f'', a'', b'', y'', ?_, hsub, hfin, hinj, hF⟩
      rw [h1]
      exact hcut
  choose M T G A B Y hcut using key
  obtain ⟨-, hU⟩ := hn'.toIsCurveSystem.comp_equiv_mul σ hε
  exact ⟨M, T, G, A, B, Y, hcut, hU.symm,
    fun i i' s s' h => σ.injective (hn'.eq_imp (σ i) (σ i') _ _ h).1⟩

end IdealTriangulation

end Surface
