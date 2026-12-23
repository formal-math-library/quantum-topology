/-
Framed functions on vector spaces are pulled back to small balls.
-/
import Canon.Lemmas.Published5.IsolatedCritical
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Framed functions near a point

A framed function is pulled back along diffeomorphisms onto open sets.  Its critical points are
isolated, so near every point it is a framed function with at most one critical point.

## Main definitions

* `Manifold.FramedFunction.comap Φ hΦ`: the pullback.

## Main results

* `Manifold.FramedFunction.exists_comap`: the function near the origin.
-/

open Set Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.FramedFunction

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

section Comap

variable (G : FramedFunction 𝓘(ℝ, F) F) (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) E F ∞)
  (hΦ : Φ.source = univ)

/-- The composite of a framed function with a diffeomorphism onto an open set. -/
def comapFun : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ), ℝ⟯ :=
  ⟨fun x => G.toFun (Φ x), G.toFun.contMDiff.comp (contMDiffOn_univ.1 (hΦ ▸ Φ.contMDiffOn))⟩

omit [FiniteDimensional ℝ E] in
/-- The composite, as a relation near a point. -/
theorem comapFun_eventuallyEq (x : E) : G.comapFun Φ hΦ =ᶠ[𝓝 x] G.toFun ∘ Φ :=
  Eventually.of_forall fun _ => rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
include hΦ in
/-- Every point lies in the source. -/
theorem mem_source (x : E) : x ∈ Φ.source := hΦ ▸ mem_univ x

omit [FiniteDimensional ℝ E] in
/-- The critical points of the pullback. -/
theorem isRegularPoint_comapFun_iff {x : E} :
    IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ) (G.comapFun Φ hΦ) x ↔
      IsRegularPoint 𝓘(ℝ, F) 𝓘(ℝ) G.toFun (Φ x) :=
  isRegularPoint_iff_of_partialDiffeomorph (mem_source Φ hΦ x) (G.comapFun_eventuallyEq Φ hΦ x)

omit [FiniteDimensional ℝ E] in
/-- The index is kept by the pullback. -/
theorem morseIndex_comapFun {x : E} (h : ¬ IsRegularPoint 𝓘(ℝ, F) 𝓘(ℝ) G.toFun (Φ x)) :
    morseIndex 𝓘(ℝ, E) (G.comapFun Φ hΦ) x = morseIndex 𝓘(ℝ, F) G.toFun (Φ x) :=
  morseIndex_of_partialDiffeomorph (mem_source Φ hΦ x) (G.comapFun_eventuallyEq Φ hΦ x)
    (G.toFun.contMDiff.contDiff.of_le (by norm_cast)).contDiffAt
    (G.fderiv_eq_zero_of_not_isRegularPoint h)

/-- The differential of the diffeomorphism, as an equivalence. -/
def fderivEquiv (x : E) : E ≃ₗ[ℝ] F :=
  LinearEquiv.ofBijective (fderiv ℝ Φ x).toLinearMap
    (bijective_fderiv_partialDiffeomorph (mem_source Φ hΦ x))

/-- **The pullback** of a framed function along a diffeomorphism onto an open set. -/
def comap : FramedFunction 𝓘(ℝ, E) E where
  toFun := G.comapFun Φ hΦ
  isGeneralizedMorse x := isGeneralizedMorse_of_partialDiffeomorph (mem_source Φ hΦ x)
    (G.comapFun_eventuallyEq Φ hΦ x) G.isGeneralizedMorse
  frame x hx i := (fderivEquiv Φ hΦ x).symm (G.frame (Φ x)
    ((G.isRegularPoint_comapFun_iff Φ hΦ).not.1 hx)
    (Fin.cast (G.morseIndex_comapFun Φ hΦ ((G.isRegularPoint_comapFun_iff Φ hΦ).not.1 hx)) i))
  hessian_frame x hx i j := by
    have h := (G.isRegularPoint_comapFun_iff Φ hΦ).not.1 hx
    have h1 := fderiv_fderiv_of_partialDiffeomorph (mem_source Φ hΦ x)
      (G.comapFun_eventuallyEq Φ hΦ x) (G.toFun.contMDiff.contDiff.of_le (by norm_cast)).contDiffAt
      (G.fderiv_eq_zero_of_not_isRegularPoint h)
    have h2 : ∀ v, fderiv ℝ Φ x ((fderivEquiv Φ hΦ x).symm v) = v :=
      (fderivEquiv Φ hΦ x).apply_symm_apply
    rw [hessian_eq_fderiv, h1, h2, h2, ← hessian_eq_fderiv, G.hessian_frame]
    simp only [Fin.cast_inj]

end Comap

section FramingVector

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The framing vectors of the pullback. -/
theorem fderiv_framingVector_comap (G : FramedFunction 𝓘(ℝ, F) F)
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) E F ∞) (hΦ : Φ.source = univ) (x : E) (i : ℕ) :
    fderiv ℝ Φ x ((G.comap Φ hΦ).framingVector x i) = G.framingVector (Φ x) i := by
  by_cases h : ¬ IsRegularPoint 𝓘(ℝ, F) 𝓘(ℝ) G.toFun (Φ x)
  · have h' : ¬ IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ) (G.comap Φ hΦ).toFun x :=
      (G.isRegularPoint_comapFun_iff Φ hΦ).not.2 h
    have hi : morseIndex 𝓘(ℝ, E) (G.comap Φ hΦ).toFun x = morseIndex 𝓘(ℝ, F) G.toFun (Φ x) :=
      G.morseIndex_comapFun Φ hΦ h
    by_cases h1 : i < morseIndex 𝓘(ℝ, F) G.toFun (Φ x)
    · rw [(G.comap Φ hΦ).framingVector_eq_frame h' (hi ▸ h1), G.framingVector_eq_frame h h1]
      exact (fderivEquiv Φ hΦ x).apply_symm_apply _
    · rw [(G.comap Φ hΦ).framingVector_eq_zero fun _ => hi ▸ h1,
        G.framingVector_eq_zero fun _ => h1]
      exact map_zero _
  · rw [(G.comap Φ hΦ).framingVector_eq_zero fun h' =>
      (h ((G.isRegularPoint_comapFun_iff Φ hΦ).not.1 h')).elim,
      G.framingVector_eq_zero fun h' => (h h').elim]
    exact map_zero _

end FramingVector

/-- **A framed function near a point** is one with at most one critical point. -/
theorem exists_comap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (G : FramedFunction 𝓘(ℝ, E) E) (p : E) :
    ∃ (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞) (hΦ : Φ.source = univ), Φ 0 = p ∧
      ∀ x, ¬ IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ) (G.comap Φ hΦ).toFun x → x = 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_nhdsWithin_iff.1 (G.isGeneralizedMorse.eventually_fderiv_ne_zero p))
  let ρ := OpenPartialHomeomorph.univBall p r
  let Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ :=
    { toPartialEquiv := ρ.toPartialEquiv
      open_source := ρ.open_source
      open_target := ρ.open_target
      contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univBall.contDiffOn.contMDiffOn
      contMDiffOn_invFun := by
        change ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ρ.symm ρ.target
        rw [OpenPartialHomeomorph.univBall_target p hr]
        exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn }
  have hΦ : Φ.source = univ := OpenPartialHomeomorph.univBall_source p r
  have h0 : Φ 0 = p := OpenPartialHomeomorph.univBall_apply_zero p r
  refine ⟨Φ, hΦ, h0, fun x hx => ?_⟩
  have hx' := (G.isRegularPoint_comapFun_iff Φ hΦ).not.1 hx
  have hxb : Φ x ∈ Metric.ball p r := by
    rw [← OpenPartialHomeomorph.univBall_target p hr]
    exact ρ.map_source (hΦ ▸ mem_univ x : x ∈ ρ.source)
  by_contra hne
  refine hball _ hxb (fun h => hne ?_) (G.fderiv_eq_zero_of_not_isRegularPoint hx')
  exact Φ.injOn (hΦ ▸ mem_univ x) (hΦ ▸ mem_univ 0) (h.trans h0.symm)

end Manifold.FramedFunction
