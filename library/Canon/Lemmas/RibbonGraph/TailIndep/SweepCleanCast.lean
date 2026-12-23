/-
The clean cut along a system of a sweep, for the ribbons of a diagram with the cut ribbons.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.SweepClean

/-!
# The clean cut of a sweep on a diagram with the cut ribbons

`RibbonGraphB.Diagram.TailSystem.Sweep.cut_clean_cast` is
`RibbonGraphB.Diagram.TailSystem.Sweep.cut_clean` for the ribbons of a diagram `E` whose
ribbons are the ribbons cut along a system of the sweep, and for the window of an event: the
parameters of an interval of the ribbon `ρ` of `E` at which the first coordinate of the ribbon,
in the chart of a time `s`, is within the half-width of the tube of its middle. These are the
clauses `injective` and `clear` of `RibbonGraphB.Diagram.ChartEvent` at the time `s`.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

namespace Sweep

variable {τ : D.TailSystem} {c : Fin D.graph.coupons} (S : τ.Sweep c)

/-- **The clean cut of a sweep, on a diagram with the cut ribbons.** In the setting of
`RibbonGraphB.Diagram.TailSystem.Sweep.cut_clean`, let `E` be a diagram whose ribbons are the
ribbons cut along a system of the sweep, `ρ` a ribbon of `E` and `[t₁, t₂] ⊆ [0, 1]` an
interval of parameters at which the ribbon `ρ` cut along `τ` is not loose; let the points of
the static set of `τ` in the image of the tube of the time `s` lie on this ribbon, at
parameters of the window: those of `[t₁, t₂]` at which the first coordinate of the ribbon in
the chart of the time `s` is within `r` of `x₀`. Then, off the window of `ρ`, the ribbons of
`E` cut along the system of the time `s` meet only at equal parameters of one ribbon, and they
meet the image of the tube only in the image of its cable. -/
theorem cut_clean_cast (hτ : τ.IsClear) (hann : ∀ r, D.graph.annular r = false) {μ₀ : ℝ}
    (h0 : 0 < μ₀) (h1 : μ₀ ≤ S.bound) (s : ℝ) {δ η : ℝ} (hf : τ.IsFine δ η)
    (hδz : ∀ ℓ : D.graph.Leg, ℓ.coupon = c → S.z₁ ≤ τ.legLevel ℓ (2 * δ))
    {n : ℝ × ℝ → ℝ × ℝ} {x₀ r ϱ h₁ : ℝ} (hr : 16 * (τ c).halfWidth ≤ r) (hϱ : 0 ≤ ϱ)
    (hh₁ : S.z₀ ≤ h₁)
    (hdet : ∀ z ∈ Ioc (0 : ℝ) h₁, det₂ (S.rows μ₀ (s, z)) (n (s, z)) ≠ 0)
    {A' : Boundary C} {E : Diagram A' B} {s₂ : ℝ}
    (hE : E.HasStrands D.graph.cut ((S.system μ₀ s₂).cutStrand δ)
      ((S.system μ₀ s₂).cutFraming δ))
    {ρ : Fin E.graph.ribbons} {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : t₂ ≤ 1)
    (hloose : ∀ t ∈ Icc t₁ t₂, ¬τ.IsLooseAt c S.a S.z₁
      (Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) ρ)
      (τ.cutParam (Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) ρ) t))
    (hset : ∀ P ∈ τ.staticSet c S.z₁, ∀ p ∈ eventTube x₀ r ϱ h₁,
      P = affineChart S.A (S.rows μ₀) n x₀ (s, p) →
      ∃ t ∈ {t : ℝ | t ∈ Icc t₁ t₂ ∧ |(chartCoord S.A (S.rows μ₀) n x₀
          (s, (S.system μ₀ s).cutStrand δ
            (Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) ρ) t)).1 - x₀| ≤ r},
        τ.cutStrand δ (Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) ρ) t = P)
    (hsplice : ∀ ℓ : D.graph.Leg, ∀ t ∈ Icc 0 (2 * δ),
      τ.splice δ ℓ t ∉ (τ c).chart '' (τ c).band ∧ ∀ p ∈ eventTube x₀ r ϱ h₁,
        τ.splice δ ℓ t ≠ affineChart S.A (S.rows μ₀) n x₀ (s, p)) :
    (∀ r' r'' t t', t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 →
      ¬(r' = ρ ∧ t ∈ Icc t₁ t₂ ∧ |(chartCoord S.A (S.rows μ₀) n x₀
        (s, (S.system μ₀ s).cutStrand δ
          (Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) ρ) t)).1 - x₀| ≤ r) →
      ¬(r'' = ρ ∧ t' ∈ Icc t₁ t₂ ∧ |(chartCoord S.A (S.rows μ₀) n x₀
        (s, (S.system μ₀ s).cutStrand δ
          (Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) ρ) t')).1 - x₀| ≤ r) →
      (S.system μ₀ s).cutStrand δ (Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) r') t =
        (S.system μ₀ s).cutStrand δ (Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) r'') t' →
      r' = r'' ∧ (t = t' ∨ E.graph.annular r' = true ∧ |t - t'| = 1)) ∧
    ∀ r' t', t' ∈ Icc (0 : ℝ) 1 →
      ¬(r' = ρ ∧ t' ∈ Icc t₁ t₂ ∧ |(chartCoord S.A (S.rows μ₀) n x₀
        (s, (S.system μ₀ s).cutStrand δ
          (Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) ρ) t')).1 - x₀| ≤ r) →
      ∀ p ∈ eventTube x₀ r ϱ h₁,
        (S.system μ₀ s).cutStrand δ (Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) r') t' =
          affineChart S.A (S.rows μ₀) n x₀ (s, p) →
        |p.1 - x₀| ≤ r / 16 ∧ p.2.1 = 0 := by
  have hcast : ∀ {a b : Fin E.graph.ribbons},
      Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) a =
        Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) b ↔ a = b := Fin.cast_inj _
  obtain ⟨hinj, hclear⟩ := S.cut_clean hτ hann h0 h1 s hf hδz hr hϱ hh₁ hdet
    (ρ := Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) ρ)
    (W := {t : ℝ | t ∈ Icc t₁ t₂ ∧ |(chartCoord S.A (S.rows μ₀) n x₀
          (s, (S.system μ₀ s).cutStrand δ
            (Fin.cast (congrArg RibbonGraphB.ribbons hE.1 :) ρ) t)).1 - x₀| ≤ r})
    (fun t ht => ⟨⟨ht₁.trans ht.1.1, ht.1.2.trans ht₂⟩, hloose t ht.1⟩) hset hsplice
  refine ⟨fun r' r'' t t' ht ht' h' h'' heq => ?_, fun r' t' ht' h' p hp heq => ?_⟩
  · obtain ⟨h₁', h₂'⟩ := hinj _ _ t t' ht ht' (fun h => h' ⟨hcast.1 h.1, h.2⟩)
      (fun h => h'' ⟨hcast.1 h.1, h.2⟩) heq
    exact ⟨hcast.1 h₁', Or.inl h₂'⟩
  · exact hclear _ t' ht' (fun h => h' ⟨hcast.1 h.1, h.2⟩) p hp heq

end Sweep

end TailSystem

end Diagram

end RibbonGraphB

end
