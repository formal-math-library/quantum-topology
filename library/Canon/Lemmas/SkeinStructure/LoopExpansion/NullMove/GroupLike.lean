/-
Group-like series have Euler degree at least zero.
-/
import Canon.Lemmas.Jacobi.OneLoop.GroupLike
import Canon.Lemmas.Jacobi.OneLoop.LoopPart
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullMove.EulerDegree

/-!
# The Euler degree of a group-like series

The logarithm among open diagrams of a group-like series of chord diagrams without a term of
degree one is a series of connected diagrams with a loop, whose Euler degree is not negative; so
the series has no part of negative Euler degree.

## Main results

* `SkeinStructure.LoopExpansion.ofChordSpace_mem_eulerFiltration_zero`
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram

variable {k : Type*} [CommRing k]

/-- The Euler degree is additive for the disjoint union of open diagrams. -/
theorem mul_mem_eulerFiltration_open [Invertible (2 : k)] {p q : ℕ} {x y : OpenSpace k}
    (hx : x ∈ eulerFiltration k (fun _ : Unit => SiteKind.asterisk) p)
    (hy : y ∈ eulerFiltration k (fun _ : Unit => SiteKind.asterisk) q) :
    x * y ∈ eulerFiltration k (fun _ : Unit => SiteKind.asterisk) (p + q) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨E, hE, rfl⟩ := hy
      rw [OpenSpace.of_mul_of]
      refine of_mem_eulerFiltration ?_
      change Fintype.card (D.L ⊕ E.L) + (p + q) ≤ Fintype.card (D.V ⊕ E.V)
      simp only [Fintype.card_sum]
      omega
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

/-- A part with at least one loop has Euler degree at least zero. -/
theorem loopComponent_succ_mem_eulerFiltration (n : ℕ) (x : OpenSpace k) :
    loopComponent k (n + 1) x ∈ eulerFiltration k (fun _ : Unit => SiteKind.asterisk) 0 := by
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hof D =>
    rw [loopComponent_of]
    split_ifs with h
    · refine of_mem_eulerFiltration ?_
      have := h.2
      omega
    · exact Submodule.zero_mem _
  | hadd a b ha hb => rw [map_add]; exact add_mem ha hb
  | hsmul c a ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- The empty open diagram has Euler degree zero. -/
theorem one_mem_eulerFiltration_open [Invertible (2 : k)] :
    (1 : OpenSpace k) ∈ eulerFiltration k (fun _ : Unit => SiteKind.asterisk) 0 :=
  Submodule.subset_span ⟨TangleDiagram.empty Unit, le_of_eq (by rfl), OpenSpace.one_def k⟩

/-- The symmetrization keeps the Euler degree. -/
theorem symmetrizationAt_mem_eulerFiltration {K : Type*} [Field K] [CharZero K] {p : ℕ}
    {x : OpenSpace K} (hx : x ∈ eulerFiltration K (fun _ : Unit => SiteKind.asterisk) p) :
    symmetrizationAt K () (fun _ : Unit => SiteKind.asterisk) (fun _ : Unit => SiteKind.circle)
        (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht) x ∈
      eulerFiltration K (fun _ : Unit => SiteKind.circle) p := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [symmetrizationAt]
    erw [TangleSpace.lift_of]
    refine Submodule.smul_mem _ _ (list_sum_mem fun y hy => ?_)
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp hy
    exact of_mem_eulerFiltration hD
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- **A group-like series of chord diagrams without a term of degree one has Euler degree at least
zero.** -/
theorem ofChordSpace_mem_eulerFiltration_zero {G : ChordDiagram.Space.Completed ℂ 1}
    (h0 : (G 0 : ChordDiagram.Space ℂ 1) = 1)
    (hG : ChordDiagram.Space.Completed.IsComulSquare G)
    (h1 : (G 1 : ChordDiagram.Space ℂ 1) = 0) (d : ℕ) :
    ofChordSpace ℂ (G d : ChordDiagram.Space ℂ 1) ∈
      eulerFiltration ℂ (fun _ : Unit => SiteKind.circle) 0 := by
  rw [← Kontsevich.symmetrizationAt_component_symmetrizationInverse G d]
  refine symmetrizationAt_mem_eulerFiltration ?_
  set g := Kontsevich.symmetrizationInverse (ofCompletedChordSpace ℂ G) with hg
  have hg0 : GradedCompletion.component _ 0 g = 1 :=
    Kontsevich.component_zero_symmetrizationInverse h0
  have hX := Kontsevich.component_log_symmetrizationInverse_mem_connectedSpan h0 hG
  have hX1 : GradedCompletion.component _ 1 (GradedCompletion.log g) = 0 := by
    rw [GradedCompletion.component_one_log]
    apply (symmetrizationAt_bijective_of_circle (k := ℂ) (s := ())
      (κ := fun _ : Unit => SiteKind.asterisk) (κ' := fun _ : Unit => SiteKind.circle)
      ⟨Or.inl rfl, rfl⟩ (fun t ht => absurd (Subsingleton.elim t ()) ht)
      (fun t ht => absurd (Subsingleton.elim t ()) ht)).1
    rw [hg, Kontsevich.symmetrizationAt_component_symmetrizationInverse, h1, map_zero, map_zero]
  have hY : ∀ e, GradedCompletion.component _ e (GradedCompletion.log g) ∈
      eulerFiltration ℂ (fun _ : Unit => SiteKind.asterisk) 0 := fun e => by
    rw [← sum_loopComponent_eq_self (hX e)]
    refine Submodule.sum_mem _ fun m _ => ?_
    rcases m with _ | m
    · rw [← component_loopPart, loopPart_zero_eq_zero hX hX1, map_zero]
      exact Submodule.zero_mem _
    · exact loopComponent_succ_mem_eulerFiltration m _
  have hpow : ∀ j e, GradedCompletion.component _ e (GradedCompletion.log g ^ j) ∈
      eulerFiltration ℂ (fun _ : Unit => SiteKind.asterisk) 0 := by
    intro j
    induction j with
    | zero =>
      intro e
      rw [pow_zero, GradedCompletion.component_one]
      split_ifs
      exacts [one_mem_eulerFiltration_open, Submodule.zero_mem _]
    | succ j ih =>
      intro e
      rw [pow_succ, GradedCompletion.component_mul]
      exact Submodule.sum_mem _ fun x _ =>
        (zero_add 0).symm ▸ mul_mem_eulerFiltration_open (ih x.1) (hY x.2)
  rw [← GradedCompletion.exp_log hg0, GradedCompletion.component_exp]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hpow j d)

end SkeinStructure.LoopExpansion

end
