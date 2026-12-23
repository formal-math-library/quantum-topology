/-
The inverse of the wheeling map and the Euler degree.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.InverseWheeling
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullMove.EulerDegree

/-!
# Inverse wheeling and the Euler degree

Gluing all legs of a diagram with as many trivalent vertices as legs into an open diagram does
not lower the Euler degree, so the inverse of the wheeling map does not lower it, and the loop
parts of alternating sums of high Euler degree still vanish after it is applied.

## Main results

* `SkeinStructure.LoopExpansion.component_wheelingEquiv_symm_mem_eulerFiltration`
* `SkeinStructure.LoopExpansion.sum_loopPart_wheelingEquiv_symm_log_eq_zero`
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace

variable {k : Type*} [Field k] [CharZero k]

/-- The operator of a balanced combination of diagrams does not lower the Euler degree. -/
theorem diffOp_mem_eulerFiltration {e p : ℕ} {c : OpenSpace k}
    (hc : c ∈ OpenSpace.balancedPart k e) {x : OpenSpace k}
    (hx : x ∈ eulerFiltration k (fun _ : Unit => SiteKind.asterisk) p) :
    diffOp k () (Or.inl rfl) c x ∈ eulerFiltration k (fun _ : Unit => SiteKind.asterisk) p := by
  have h1 : eulerFiltration k (fun _ : Unit => SiteKind.asterisk) p ≤
      (eulerFiltration k (fun _ : Unit => SiteKind.asterisk) p).comap
        (diffOp k () (Or.inl rfl) c) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    refine OpenSpace.balancedPart_le_comap
      ((diffOp k () (Or.inl rfl)).flip (of k (fun _ : Unit => SiteKind.asterisk) D))
      (eulerFiltration k (fun _ : Unit => SiteKind.asterisk) p) e (fun C hV hL => ?_) hc
    classical
    rw [LinearMap.flip_apply, diffOp_of_of, TangleDiagram.diffOp]
    refine Submodule.sum_mem _ fun φ _ => ?_
    split_ifs with hφ
    · refine of_mem_eulerFiltration ?_
      have hv := TangleDiagram.card_V_glueInto C D φ hφ.2
      have hl := TangleDiagram.card_L_glueInto C D φ hφ.2
      omega
    · exact Submodule.zero_mem _
  exact h1 hx

/-- The inverse of the wheeling map does not lower the Euler degree. -/
theorem component_wheelingEquiv_symm_mem_eulerFiltration {p d : ℕ}
    {y : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}
    (hy : GradedCompletion.component _ d y ∈
      eulerFiltration k (fun _ : Unit => SiteKind.asterisk) p) :
    GradedCompletion.component _ d ((wheelingEquiv k).symm y) ∈
      eulerFiltration k (fun _ : Unit => SiteKind.asterisk) p := by
  obtain ⟨Ω', hb, N, e⟩ := exists_component_wheelingEquiv_symm_eq d y
  rw [e, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun e _ => diffOp_mem_eulerFiltration (hb e) hy

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- **Alternating sums of loop parts.**  If, in each degree, the alternating sums of a family of
series of diagrams on the circle over the subsets of each `U` have Euler degree at least `#U`,
then over a set with `2 n + 1` elements the parts with `n + 1` loops of their logarithms,
carried to open diagrams by the Wheeling isomorphism, have alternating sum zero. -/
theorem sum_loopPart_wheelingEquiv_symm_log_eq_zero {n : ℕ}
    (hι : Fintype.card ι = 2 * n + 1)
    (Z : Finset ι → GradedCompletion (degreePart ℂ (fun _ : Unit => SiteKind.circle)))
    (hZ : ∀ (U : Finset ι) (d : ℕ),
      ∑ J ∈ U.powerset, (-1 : ℤ) ^ J.card • GradedCompletion.component _ d (Z J) ∈
        eulerFiltration ℂ (fun _ : Unit => SiteKind.circle) U.card) :
    ∑ I : Finset ι, (-1 : ℂ) ^ I.card • loopPart ℂ (n + 1) ((wheelingEquiv ℂ).symm
        (Kontsevich.symmetrizationInverse (GradedCompletion.log (Z I)))) = 0 := by
  refine GradedCompletion.ext fun d => ?_
  set W := ∑ I : Finset ι, (-1 : ℂ) ^ I.card •
    Kontsevich.symmetrizationInverse (GradedCompletion.log (Z I)) with hW
  have h : GradedCompletion.component _ d W ∈
      eulerFiltration ℂ (fun _ : Unit => SiteKind.asterisk) (Fintype.card ι) := by
    refine (?_ : GradedCompletion.component _ d W = _) ▸
      sum_symmetrizationInverse_log_mem_eulerFiltration Z hZ d
    rw [hW, map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [map_smul, ← Int.cast_smul_eq_zsmul ℂ]
    norm_num
  have h0 := loopComponent_eq_zero_of_mem (n := n) (by rw [hι]; exact Nat.lt_succ_self _)
    (component_wheelingEquiv_symm_mem_eulerFiltration h)
  have e : ∑ I : Finset ι, (-1 : ℂ) ^ I.card • loopPart ℂ (n + 1) ((wheelingEquiv ℂ).symm
      (Kontsevich.symmetrizationInverse (GradedCompletion.log (Z I)))) =
      loopPart ℂ (n + 1) ((wheelingEquiv ℂ).symm W) := by
    simp only [hW, map_sum, map_smul]
  rw [e, loopPart, GradedCompletion.component_mapL, h0, map_zero]

end SkeinStructure.LoopExpansion

end
