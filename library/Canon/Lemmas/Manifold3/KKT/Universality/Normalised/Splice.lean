/-
A propagator spliced from forms on the squares of disjoint open sets and on their complement.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.LocalPropagator

/-!
# Spliced propagators

Let disjoint open sets contain closed sets.  A form at the pairs outside the squares of the closed
sets and forms at the squares of the open sets, agreeing where both are given, make one form.  It
is a propagator if the given forms are closed and antisymmetric and near the diagonal and the
lines at infinity add up with a direction map.

## Main results

* `Manifold.exists_isPropagator_splice`: the propagator.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)
/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E₃ M]
  [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M} {e : E₃ → M} {r : ℝ}
  {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {A : Type*} {P V : A → Set M}
  {θ : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ}
  {ν : A → (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ} {G : M × M → E₃} {R : Set (M × M)}

/-- **The spliced propagator.** -/
theorem exists_isPropagator_splice [Finite A] (h : IsStandardAtInfinity o e r τ)
    (hP : ∀ a, IsOpen (P a)) (hPd : Pairwise fun a b => Disjoint (P a) (P b))
    (hV : ∀ a, IsClosed (V a)) (hVP : ∀ a, V a ⊆ P a)
    (hθ : IsSmoothFormOn I₂ (finitePairs e \ ⋃ a, V a ×ˢ V a) θ)
    (hθd : ∀ p ∈ finitePairs e \ ⋃ a, V a ×ˢ V a, extDeriv I₂ θ p = 0)
    (hθs : ∀ p ∈ finitePairs e \ ⋃ a, V a ×ˢ V a, pullback I₂ I₂ Prod.swap θ p = -θ p)
    (hν : ∀ a, IsSmoothFormOn I₂ (finitePairs e ∩ P a ×ˢ P a) (ν a))
    (hνd : ∀ a, ∀ p ∈ finitePairs e ∩ P a ×ˢ P a, extDeriv I₂ (ν a) p = 0)
    (hνs : ∀ a, ∀ p ∈ finitePairs e ∩ P a ×ˢ P a, pullback I₂ I₂ Prod.swap (ν a) p = -ν a p)
    (hνθ : ∀ a, ∀ p ∈ finitePairs e ∩ P a ×ˢ P a, p ∉ V a ×ˢ V a → ν a p = θ p)
    (hR : IsOpen R) (hDR : ∀ p : M × M, p.1 = p.2 ∨ p.1 = e 0 ∨ p.2 = e 0 → p ∈ R)
    (hG : ∀ p ∈ R, p.1 ≠ e 0 → p.2 ≠ e 0 → ContMDiffAt I₂ 𝓘(ℝ, E₃) ∞ G p)
    (hGend : ∀ x y : M, (x, y) ∈ R → x ∈ e '' ball 0 (r / 16) ∨ y ∈ e '' ball 0 (r / 16) →
      G (x, y) = invertedEndField e r y - invertedEndField e r x)
    (hG0 : ∀ x, G (x, x) = 0)
    (hGd : ∀ x, x ≠ e 0 → ∀ v : E₃,
      mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun y => G (x, y)) x (τ x v) = v)
    (hloc : ∀ p : M × M, p.1 = p.2 ∨ p.1 = e 0 ∨ p.2 = e 0 →
      ∃ (W : Set (M × M)) (β : (q : M × M) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ),
        IsOpen W ∧ p ∈ W ∧ IsSmoothFormOn I₂ W β ∧
        ((W ⊆ (⋃ a, V a ×ˢ V a)ᶜ ∧
            ∀ q ∈ W, q ∈ finitePairs e → θ q = directionAngle I₂ G q + β q) ∨
          ∃ a, W ⊆ P a ×ˢ P a ∧
            ∀ q ∈ W, q ∈ finitePairs e → ν a q = directionAngle I₂ G q + β q) ∧
        (∀ y : M, (e 0, y) ∈ W → pullback (𝓡 3) I₂ (fun y : M => (e 0, y)) β y = 0) ∧
        (∀ x : M, (x, e 0) ∈ W → pullback (𝓡 3) I₂ (fun x : M => (x, e 0)) β x = 0) ∧
        ∀ x : M, (x, x) ∈ W → pullback (𝓡 3) I₂ (fun x : M => (x, x)) β x = 0) :
    ∃ η : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ, IsPropagator o e r τ η ∧
      (∀ a, ∀ p ∈ finitePairs e ∩ P a ×ˢ P a, η p = ν a p) ∧
      (∀ p ∈ finitePairs e \ ⋃ a, V a ×ˢ V a, η p = θ p) ∧
      ∀ p ∉ finitePairs e, η p = 0 := by
  classical
  set η : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ := fun p =>
    if p ∈ finitePairs e then if hp : ∃ a, p ∈ P a ×ˢ P a then ν hp.choose p else θ p else 0
    with hη
  have hην : ∀ a, ∀ p ∈ finitePairs e ∩ P a ×ˢ P a, η p = ν a p := by
    intro a p hp
    have hex : ∃ a, p ∈ P a ×ˢ P a := ⟨a, hp.2⟩
    simp only [hη, if_pos hp.1, dif_pos hex]
    have : hex.choose = a := by
      by_contra hne
      exact Set.disjoint_left.1 (hPd hne) hex.choose_spec.1 hp.2.1
    rw [this]
  have hηθ : ∀ p ∈ finitePairs e \ ⋃ a, V a ×ˢ V a, η p = θ p := by
    intro p hp
    by_cases hex : ∃ a, p ∈ P a ×ˢ P a
    · obtain ⟨a, ha⟩ := hex
      rw [hην a p ⟨hp.1, ha⟩, hνθ a p ⟨hp.1, ha⟩ fun hV' => hp.2 (mem_iUnion.2 ⟨a, hV'⟩)]
    · simp only [hη, if_pos hp.1, dif_neg hex]
  have hfo : IsOpen (finitePairs e) := isOpen_finitePairs e
  have hPo : ∀ a, IsOpen (finitePairs e ∩ P a ×ˢ P a) := fun a => hfo.inter ((hP a).prod (hP a))
  have hVo : IsOpen (finitePairs e \ ⋃ a, V a ×ˢ V a) :=
    hfo.sdiff (isClosed_iUnion_of_finite fun a => (hV a).prod (hV a))
  have hcover : ∀ p ∈ finitePairs e,
      p ∈ finitePairs e \ ⋃ a, V a ×ˢ V a ∨ ∃ a, p ∈ finitePairs e ∩ P a ×ˢ P a := by
    intro p hp
    by_cases hV' : p ∈ ⋃ a, V a ×ˢ V a
    · obtain ⟨a, ha⟩ := mem_iUnion.1 hV'
      exact Or.inr ⟨a, hp, hVP a ha.1, hVP a ha.2⟩
    · exact Or.inl ⟨hp, hV'⟩
  have hswapP : ∀ a, ∀ p ∈ finitePairs e ∩ P a ×ˢ P a, p.swap ∈ finitePairs e ∩ P a ×ˢ P a :=
    fun a p hp => ⟨swap_mem_finitePairs hp.1, hp.2.2, hp.2.1⟩
  have hswapV : ∀ p ∈ finitePairs e \ ⋃ a, V a ×ˢ V a,
      p.swap ∈ finitePairs e \ ⋃ a, V a ×ˢ V a := fun p hp =>
    ⟨swap_mem_finitePairs hp.1, fun h' => by
      obtain ⟨a, ha⟩ := mem_iUnion.1 h'
      exact hp.2 (mem_iUnion.2 ⟨a, ha.2, ha.1⟩)⟩
  refine ⟨η, isPropagator_of_local h (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_) hR hDR hG
    hGend hG0 hGd fun p hp => ?_, hην, hηθ, fun p hp => if_neg hp⟩
  · rcases hcover p hp with hp' | ⟨a, hp'⟩
    exacts [hθ.congr hVo hηθ p hp', (hν a).congr (hPo a) (hην a) p hp']
  · rcases hcover p hp with hp' | ⟨a, hp'⟩
    · rw [extDeriv_congr_of_eqOn hVo hηθ hp', hθd p hp']
    · rw [extDeriv_congr_of_eqOn (hPo a) (hην a) hp', hνd a p hp']
  · refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply]
    rcases hcover p hp with hp' | ⟨a, hp'⟩
    · rw [hηθ p hp', hηθ p.swap (hswapV p hp'), ← hθs p hp', pullback_apply]
    · rw [hην a p hp', hην a p.swap (hswapP a p hp'), ← hνs a p hp', pullback_apply]
  · obtain ⟨W, β, hW, hpW, hβ, hval, hl, hr, hd⟩ := hloc p hp
    refine ⟨W, β, hW, hpW, hβ, fun q hq hqf => ?_, hl, hr, hd⟩
    rcases hval with ⟨hWV, hv⟩ | ⟨a, hWP, hv⟩
    · rw [hηθ q ⟨hqf, hWV hq⟩, hv q hq hqf]
    · rw [hην a q ⟨hqf, hWP hq⟩, hv q hq hqf]

end Manifold

end
