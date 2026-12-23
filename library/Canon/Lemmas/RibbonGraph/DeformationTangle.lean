/-
Deformations of coloured ribbon diagrams without coupons keep the class of framed tangles.
-/
import Canon.Lemmas.RibbonGraph.TangleBridge.Ends
import Canon.Lemmas.RibbonGraph.Deformation

/-!
# The framed tangle class under deformations

The class of framed tangles of a ribbon diagram without coupons between centred boundaries is
known to be constant along smooth families over open intervals of time.  A deformation step is
reparametrised in time by `Real.smoothTransition`, so the class is also an invariant of
`RibbonGraphB.Diagram.IsDeformableTo`.

* `RibbonGraphB.Diagram.IsDeformableTo.coupons_eq_zero_iff`: deformations keep the absence of
  coupons.
* `RibbonGraphB.Diagram.IsDeformableTo.tangleClass_eq`: they keep the class of tangles.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D D' : Diagram A B}

/-- A diagram with given data has the ribbons and framings of these data as its strands. -/
theorem hasStrands_of_data_eq {S : Diagram A B} {Γ : RibbonGraphB} {col : Γ.Colouring C}
    {γ ν : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ} {κ : Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ}
    (h : S.data = ⟨Γ, col, γ, ν, κ⟩) : S.HasStrands Γ γ ν := by
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 h
  subst h₁
  simp only [heq_eq_eq, Prod.mk.injEq] at h₂
  obtain ⟨-, rfl, rfl, -⟩ := h₂
  exact ⟨rfl, fun r t => ⟨rfl, rfl⟩⟩

/-- The two ends of a deformation step have the same graph and the same colours. -/
theorem IsDeformationStep.graph_colouring_eq (h : D.IsDeformationStep D') :
    (⟨D'.graph, D'.colouring⟩ : Σ Γ : RibbonGraphB, Γ.Colouring C) =
      ⟨D.graph, D.colouring⟩ := by
  obtain ⟨γ, ν, κ, -, -, -, -, -, h₁⟩ := h
  exact congrArg (fun p => (⟨p.1, p.2.1⟩ : Σ Γ : RibbonGraphB, Γ.Colouring C)) h₁

/-- Deformations keep the absence of coupons. -/
theorem IsDeformableTo.coupons_eq_zero_iff (h : D.IsDeformableTo D') :
    D.graph.coupons = 0 ↔ D'.graph.coupons = 0 := by
  induction h with
  | rel E E' h =>
    rcases h with h | h
    · rw [coupons_eq_zero_iff_figure, coupons_eq_zero_iff_figure, h]
    · have e : E'.graph = E.graph := congrArg Sigma.fst h.graph_colouring_eq
      rw [e]
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- One step of deformation keeps the class of tangles. -/
theorem IsDeformationStep.tangleClass_eq (h : D.IsDeformationStep D') (h0 : D.graph.coupons = 0)
    (h0' : D'.graph.coupons = 0) (hA : A.IsCentred) (hB : B.IsCentred) :
    D.tangleClass h0 hA hB = D'.tangleClass h0' hA hB := by
  obtain ⟨γ, ν, κ, hγ, hν, -, hS, hD, hD'⟩ := h
  have hφ : ∀ s : ℝ, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hΦ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (Real.smoothTransition p.1, p.2))
      (Ioo (-1 : ℝ) 2 ×ˢ univ) :=
    ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
  refine tangleClass_eq_of_hasStrands h0 hA hB h0' (Γ := D.graph) (a := -1) (b := 2)
    (γ := fun r p => γ r (Real.smoothTransition p.1, p.2))
    (ν := fun r p => ν r (Real.smoothTransition p.1, p.2))
    (fun r => (hγ r).comp hΦ fun p _ => ⟨hφ p.1, mem_univ _⟩)
    (fun r => (hν r).comp hΦ fun p _ => ⟨hφ p.1, mem_univ _⟩)
    (fun s _ => (hS _ (hφ s)).imp fun _ e => hasStrands_of_data_eq e)
    (s := 0) (s' := 1) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ?_ ?_
  · simpa only [Real.smoothTransition.zero] using hasStrands_of_data_eq hD
  · simpa only [Real.smoothTransition.one] using hasStrands_of_data_eq hD'

/-- **Deformations keep the class of framed tangles** of diagrams without coupons between centred
boundaries. -/
theorem IsDeformableTo.tangleClass_eq (h : D.IsDeformableTo D') (h0 : D.graph.coupons = 0)
    (h0' : D'.graph.coupons = 0) (hA : A.IsCentred) (hB : B.IsCentred) :
    D.tangleClass h0 hA hB = D'.tangleClass h0' hA hB := by
  induction h with
  | rel E E' h =>
    rcases h with h | h
    · exact tangleClass_eq_of_figure_eq h0 hA hB (congrArg Prod.fst h) h0'
    · exact h.tangleClass_eq h0 h0' hA hB
  | refl _ => rfl
  | symm _ _ _ ih => exact (ih h0' h0).symm
  | trans E F G h₁ _ ih₁ ih₂ =>
    have hF : F.graph.coupons = 0 := (IsDeformableTo.coupons_eq_zero_iff h₁).1 h0
    exact (ih₁ h0 hF).trans (ih₂ hF h0')

end RibbonGraphB.Diagram

end
