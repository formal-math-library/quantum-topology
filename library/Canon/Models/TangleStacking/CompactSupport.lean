import Canon.Topology.Knot.RibbonTangle.Core

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- An isotopy `φ` of `ℝ³` has compact support: there is a compact set `K` such that, at every
time `t`, `φ (t, p) = p` for every point `p` outside `K`. -/
def IsotopyHasCompactSupport (φ : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ) : Prop :=
  ∃ K : Set (ℝ × ℝ × ℝ), IsCompact K ∧ ∀ (t : ℝ) (p : ℝ × ℝ × ℝ), p ∉ K → φ (t, p) = p

/-- Isotopy of ribbon tangles through an isotopy of `ℝ³` with compact support: the clauses of
`RibbonTangle.Isotopic`, for an isotopy `φ` that moreover is the identity outside a compact set
(`IsotopyHasCompactSupport`). -/
def IsotopicCS (T T' : RibbonTangle Lab) : Prop :=
  T.source = T'.source ∧ T.target = T'.target ∧
    ∃ (φ : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ) (eb : Fin T.bands ≃ Fin T'.bands)
      (ea : Fin T.annuli ≃ Fin T'.annuli) (ρb : Fin T.bands → (I × I ≃ₜ I × I))
      (ρa : Fin T.annuli → (Circle × I ≃ₜ Circle × I)),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧
      (∀ t : ℝ, ∃ ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧
        (∀ p, ψ (φ (t, p)) = p) ∧ ∀ p, φ (t, ψ p) = p) ∧
      (∀ p, φ (0, p) = p) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ (t : ℝ) (p : ℝ × ℝ × ℝ), p.2.2 < ε ∨ 1 - ε < p.2.2 → φ (t, p) = p) ∧
      (∀ c, T'.label (Sum.map eb ea c) = T.label c) ∧
      (∀ b p, φ (1, T.toFun (.inl (b, p))) = T'.toFun (.inl (eb b, ρb b p))) ∧
      (∀ j p, φ (1, T.toFun (.inr (j, p))) = T'.toFun (.inr (ea j, ρa j p))) ∧
      (∀ j, (∀ z, (ρa j (z, 0)).2 = 0) ∧ ∃ Θ : C(ℝ × I, ℝ),
        (∀ θ s, (ρa j (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s))) ∧
        ∀ s, Θ (2 * Real.pi, s) = Θ (0, s) + 2 * Real.pi) ∧
      IsotopyHasCompactSupport φ

/-- Isotopy through an isotopy with compact support is isotopy: forget the support. -/
theorem IsotopicCS.isotopic {T T' : RibbonTangle Lab} (h : IsotopicCS T T') : T.Isotopic T' := by
  obtain ⟨hs, ht, φ, eb, ea, ρb, ρa, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := h
  exact ⟨hs, ht, φ, eb, ea, ρb, ρa, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- The same, as an implication between the two relations. -/
theorem isotopic_of_isotopicCS {T T' : RibbonTangle Lab} : IsotopicCS T T' → T.Isotopic T' :=
  IsotopicCS.isotopic

end TangleStacking
