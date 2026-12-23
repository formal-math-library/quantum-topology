import Canon.Models.TangleStacking.StackClause
import Canon.Models.TangleStacking.DegreeSign

open Set Topology RibbonTangle
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

/-- The sign of the degree: between two annuli with the same image, of two stackings of
reparametrised factors, no angle lift of the reparametrisation turns backwards along the level
loop `s = 0`. -/
def StackDegreeSign (Lab : Type w) : Prop :=
  ∀ {A₁ A₂ A B₁ B₂ B : RibbonTangle Lab}, IsReparam A₁ B₁ → IsReparam A₂ B₂ →
    A₁.IsStacking A₂ A → B₁.IsStacking B₂ B →
    ∀ (j : Fin A.annuli) (j' : Fin B.annuli) (ρ : Circle × I ≃ₜ Circle × I),
      (∀ q, A.toFun (.inr (j, q)) = B.toFun (.inr (j', ρ q))) →
      ∀ Θ : C(ℝ × I, ℝ), (∀ θ s, (ρ (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s))) →
        Θ (2 * Real.pi, 0) ≠ Θ (0, 0) - 2 * Real.pi

variable {Lab : Type w}

/-- The degree part of the annulus clause follows from its sign. -/
theorem stackDegreeClause_of_sign (hS : StackDegreeSign Lab) : StackDegreeClause Lab := by
  intro A₁ A₂ A B₁ B₂ B h₁ h₂ h h' j j' ρ hρ
  obtain ⟨Θ, hΘ⟩ := exists_angle_lift ρ
  refine ⟨Θ, hΘ, ?_⟩
  rcases lift_turns_pm_one ρ (stack_side_zero h₁ h₂ h h' hρ) Θ hΘ with hp | hm
  · exact hp
  · exact absurd (hm 0) (hS h₁ h₂ h h' j j' ρ hρ Θ hΘ)

/-- **Stacking respects isotopy, given the sign of the degree** (a variant of the piece
`IsStacking.isotopic_of_isotopic`, with `StackDegreeSign` as a hypothesis). -/
theorem IsStacking.isotopic_of_isotopic_of_sign (hS : StackDegreeSign Lab)
    {T₁ T₁' T₂ T₂' T T' : RibbonTangle Lab}
    (h₁ : T₁.Isotopic T₁') (h₂ : T₂.Isotopic T₂')
    (hs : T.source = T₁.source) (ht : T.target = T₂.target)
    (hs' : T'.source = T₁'.source) (ht' : T'.target = T₂'.target)
    (h : T₁.IsStacking T₂ T) (h' : T₁'.IsStacking T₂' T') : T.Isotopic T' :=
  IsStacking.isotopic_of_isotopic_of_degree (stackDegreeClause_of_sign hS) h₁ h₂ hs ht hs' ht'
    h h'

end TangleStacking
