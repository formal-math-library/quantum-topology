/-
Tail independence along a smooth family of separated systems of tails.
-/
import Canon.Lemmas.RibbonGraph.Tail.FineWidth
import Canon.Lemmas.RibbonGraph.TailIndep.NoEvent

/-!
# Smooth families of separated systems of tails

Let the systems of tails `τ s` of one ribbon diagram depend smoothly on a parameter `s` of an
open interval, and let every `τ s` be separated. Then the diagrams cut along any two of them
have isotopic tangles, for all small splicing widths: the feet of the tails may move with `s`.

* `RibbonGraphB.Diagram.TailSystem.IsSmoothOn.cutsIsotopic_of_isSeparated`: the statement
  above.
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

/-- **A smooth family of separated systems of tails has isotopic cuts.** If the systems of
tails `τ s` of a diagram between centred boundaries depend smoothly on the parameter `s` of an
open interval and are all separated, then for any two parameters of the interval and all small
splicing widths the framed tangles of the diagrams cut along the two systems are isotopic with
free ends. -/
theorem IsSmoothOn.cutsIsotopic_of_isSeparated {a b : ℝ} {τ : ℝ → D.TailSystem}
    (hτ : IsSmoothOn τ (Ioo a b)) (hsep : ∀ s ∈ Ioo a b, (τ s).IsSeparated)
    (hA : A.IsCentred) (hB : B.IsCentred) {s s' : ℝ} (hs : s ∈ Ioo a b) (hs' : s' ∈ Ioo a b) :
    CutsIsotopic (τ s) (τ s') ((τ s).bottom (hsep s hs)) ((τ s').bottom (hsep s' hs')) := by
  classical
  -- the bottoms of the cut diagrams, for all real parameters
  obtain ⟨A', hA'⟩ : ∃ A' : ℝ → Boundary C, ∀ x (hx : x ∈ Ioo a b),
      A' x = (τ x).bottom (hsep x hx) :=
    ⟨fun x => if hx : x ∈ Ioo a b then (τ x).bottom (hsep x hx) else A,
      fun x hx => dif_pos hx⟩
  have hcen : ∀ x ∈ Ioo a b, (A' x).IsCentred := fun x hx => by
    rw [hA' x hx]
    exact isCentred_bottom (hsep x hx) hA
  have hloc : ∀ s₀ ∈ Ioo a b, ∃ ε > 0, ∃ δ₁ > 0, ∀ x ∈ Ioo (s₀ - ε) (s₀ + ε), x ∈ Ioo a b →
      ∀ δ ∈ Ioc 0 δ₁, ∃ E : Diagram (A' x) B,
        E.HasStrands D.graph.cut ((τ x).cutStrand δ) ((τ x).cutFraming δ) := by
    intro s₀ hs₀
    have hnhds : ∀ t : ℝ, Ioo a b ×ˢ (univ : Set ℝ) ∈ 𝓝 (s₀, t) := fun t =>
      prod_mem_nhds (Ioo_mem_nhds hs₀.1 hs₀.2) Filter.univ_mem
    obtain ⟨η, -, hfine⟩ := eventually_isFine τ s₀ (hsep s₀ hs₀)
      (fun ℓ t => (hτ.contDiffOn_cont ℓ).continuousOn.continuousAt (hnhds t))
      (fun ℓ => (hτ.contDiffOn_lead ℓ).continuousOn.continuousAt (Ioo_mem_nhds hs₀.1 hs₀.2))
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := Filter.eventually_prod_iff.1 hfine
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hpa
    obtain ⟨δ₁, hδ₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hpb
    refine ⟨ε, hε, δ₁, hδ₁, fun x hx hxab δ hδ => ?_⟩
    have hf : (τ x).IsFine δ η := hab (hball (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)) (hsub hδ)
    rw [hA' x hxab]
    exact ⟨(τ x).cutDiagram (hsep x hxab) hf _ rfl, hasStrands_cutDiagram _ hf _ rfl⟩
  have key := hτ.cutsIsotopic hcen hB hloc hs hs'
  rwa [hA' s hs, hA' s' hs'] at key

end TailSystem

end Diagram

end RibbonGraphB

end
