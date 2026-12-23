import Canon.Models.TangleStacking.SideClause
import Canon.Models.TangleStacking.StackRespects

open Set Topology RibbonTangle
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

/-- The degree part of the annulus clause for stackings of reparametrised factors: between two
annuli with the same image, of two stackings of reparametrised factors, the reparametrisation has
an angle lift that turns once. -/
def StackDegreeClause (Lab : Type w) : Prop :=
  ∀ {A₁ A₂ A B₁ B₂ B : RibbonTangle Lab}, IsReparam A₁ B₁ → IsReparam A₂ B₂ →
    A₁.IsStacking A₂ A → B₁.IsStacking B₂ B →
    ∀ (j : Fin A.annuli) (j' : Fin B.annuli) (ρ : Circle × I ≃ₜ Circle × I),
      (∀ q, A.toFun (.inr (j, q)) = B.toFun (.inr (j', ρ q))) →
      ∃ Θ : C(ℝ × I, ℝ), (∀ θ s, (ρ (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s))) ∧
        ∀ s, Θ (2 * Real.pi, s) = Θ (0, s) + 2 * Real.pi

variable {Lab : Type w}

/-- The annulus clause follows from its degree part (the side part is proved). -/
theorem stackAnnulusClause_of_degree (hD : StackDegreeClause Lab) : StackAnnulusClause Lab :=
  fun h₁ h₂ h h' j j' ρ hρ => ⟨stack_side_zero h₁ h₂ h h' hρ, hD h₁ h₂ h h' j j' ρ hρ⟩

/-- **Stacking respects isotopy, given the degree part of the annulus clause** (a variant of the
piece `IsStacking.isotopic_of_isotopic`, with `StackDegreeClause` as a hypothesis). -/
theorem IsStacking.isotopic_of_isotopic_of_degree (hD : StackDegreeClause Lab)
    {T₁ T₁' T₂ T₂' T T' : RibbonTangle Lab}
    (h₁ : T₁.Isotopic T₁') (h₂ : T₂.Isotopic T₂')
    (hs : T.source = T₁.source) (ht : T.target = T₂.target)
    (hs' : T'.source = T₁'.source) (ht' : T'.target = T₂'.target)
    (h : T₁.IsStacking T₂ T) (h' : T₁'.IsStacking T₂' T') : T.Isotopic T' :=
  IsStacking.isotopic_of_isotopic_of_clause (stackAnnulusClause_of_degree hD) h₁ h₂ hs ht hs'
    ht' h h'

end TangleStacking
