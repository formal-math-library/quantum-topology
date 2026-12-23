/-
The span of the parallel arcs in the stated skein algebra of the bigon: the collar normal form
and the result.
-/
import Canon.Lemmas.Skein.BigonCollarFamily
import Canon.Lemmas.Skein.BigonSpan
import Canon.Lemmas.Skein.BigonStraightParam
import Canon.Lemmas.Skein.Wall.GermOfTangle

/-!
# Parallel arcs span the stated skein algebra of the bigon

Every stated tangle of the bigon is isotopic to the thin bands of a germ; the collar of this
germ, pushed to the time `1` with a small width, is a germ which is straight near the walls, and
a wall move brings the ends of its thin bands to the standard levels.  So every stated tangle of
the bigon is isotopic to a collared one, and the contraction of its two state sums by a counit
writes its class as a combination of classes of parallel arcs.

## Main results

* `Skein.Bigon.exists_isCollaredParam`: the collar normal form of the stated tangles of the
  bigon.
* `Skein.Bigon.span_arcs_eq_top`: given a counit and a coproduct, the classes of parallel arcs
  span the stated skein algebra of the bigon.
-/

open scoped Manifold ContDiff TensorProduct
open Set Skein.KRel

noncomputable section

namespace Skein.Bigon

/-- **The collar normal form.**  Every stated tangle of the bigon is isotopic to a collared
stated tangle: the collar of a germ of the tangle, pushed to the time `1` with a small width, is
straight near the walls, and a wall move brings its ends to the standard levels. -/
theorem exists_isCollaredParam
    (T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)) :
    ∃ (T₁ : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)) (δ : ℝ)
      (nL nR n m : ℕ) (c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (σ : Fin m → Bool → ℤˣ),
      T.IsotopicB T₁ ∧
        IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
          (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a ∧
        T₁.1 = (bandSystemSet c a, bandEnds a σ) ∧ IsCollaredParam δ nL nR c a := by
  obtain ⟨n, m, c, a, σ, hg, hthin⟩ := T.exists_isTangleGerm
  have hsnd : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (Prod.snd : ℝ × ℝ × ℝ → ℝ × ℝ) :=
    contDiff_snd.contMDiff
  have hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ (c i) := by
    exact hg.closed.1
  have hconst : IsTangleGermFamily ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (fun _ => c) (fun _ => a) :=
    ⟨fun i => (hc i).comp hsnd,
      fun j => (hg.contMDiffOn j).comp hsnd.contMDiffOn fun _ hq => hq.2, fun _ _ => hg⟩
  obtain ⟨δ₀, hδ₀, hδ₀1, hfam⟩ := exists_collarWidth hconst
  have hF := hfam (fun _ => δ₀) Real.smoothTransition (fun _ => 0) contDiff_const
    Real.smoothTransition.contDiff contDiff_const (fun _ => ⟨hδ₀, le_rfl⟩)
    (fun v => ⟨Real.smoothTransition.nonneg v, Real.smoothTransition.le_one v⟩)
    (fun _ => ⟨le_rfl, zero_le_one⟩)
  refine exists_isCollaredParam_of_isTangleGermFamily hF ?_ σ ?_
  · simp only [Real.smoothTransition.one]
    exact isStraightEnded_collar hg ⟨hδ₀, hδ₀1⟩
  · simp only [Real.smoothTransition.zero, collarArc_zero, collarClosed_zero]
    exact hthin

/-- **The classes of parallel arcs span the stated skein algebra of the bigon**, given a counit
and a coproduct: if `ε` is a linear form with `ε (α_{η, μ}) = δ_{η, μ}` and `Δ` is a coproduct,
then every element is a combination of the classes `α_{η, μ}` of parallel arcs. -/
theorem span_arcs_eq_top (R : Type*) [CommRing R] (r : Rˣ)
    (ε : StatedSkein orientation R r →ₗ[R] R)
    (hε : ∀ (n : ℕ) (η μ : Fin n → ℤˣ), ε (arcs R r η μ) = if η = μ then 1 else 0)
    (Δ : StatedSkein orientation R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein orientation R r)
    (hΔ : IsCoproduct R r Δ) :
    Submodule.span R {x : StatedSkein orientation R r |
      ∃ (n : ℕ) (η μ : Fin n → ℤˣ), x = arcs R r η μ} = ⊤ :=
  span_arcs_eq_top_of_counit_of_isCoproduct R r exists_isCollaredParam ε hε Δ hΔ

end Skein.Bigon
