/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCut.Descent
import Canon.Lemmas.Skein.SLnCut.LiftsTilt
import Canon.Lemmas.Skein.SLnCut.StackPosition
import Canon.Lemmas.Skein.SLnCut.SweepChain
import Canon.Lemmas.Surface.EdgeGluingWall

/-!
# The splitting homomorphism from the local invariance of sums over lifts

For an edge gluing every web is isotopic to one with lifts.  If full turns of the framing and
small parameters of every window keep the sums over lifts, then isotopic webs with lifts have
equal sums.  With the vanishing of the sums on the defining relators this gives the splitting
homomorphism of stated `SLₙ` skein algebras.

## Main statements

* `Surface.IsEdgeGluing.exists_isotopic_lifts_nonempty`: every web is isotopic to one with lifts.
* `Surface.IsEdgeGluing.finsum_lifts_eq_of_isotopic`: invariance for all webs with lifts.
* `Surface.IsEdgeGluing.existsUnique_isSplittingHom_of_invariant`: the splitting homomorphism.
-/

open scoped Manifold ContDiff
open Set Skein Skein.SLnCut

universe u

noncomputable section

namespace Surface.IsEdgeGluing

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {a b : Set S₀} {pr : S₀ → S} {n : ℕ}

/-- Along an edge gluing every web is isotopic to one with lifts. -/
theorem exists_isotopic_lifts_nonempty (h : Surface.IsEdgeGluing o₀ o a b pr) (hn : 0 < n)
    (W : FramedWeb (𝓡∂ 2) S n) : ∃ W', W.Isotopic W' ∧ (FramedWeb.lifts pr W').Nonempty := by
  have := h.t2Space
  have := h.t2Space_source
  obtain ⟨nC, nE, c, e, s, W', hiso, hp, hf, hv, -, hT⟩ :=
    Skein.SLnCut.exists_isotopic_isTransverseDrawing finrank_euclideanSpace_fin o
      h.isCutMap.isClosed_wall (fun x hx => by
        obtain ⟨e, ψ, hψ, hsrc⟩ := h.isWallCurve.exists_isWallChart (by simp) o x hx
        exact ⟨e, ψ, hψ, hsrc⟩) W
  exact ⟨W', hiso, h.isCutMap.lifts_nonempty_of_isTransverseDrawing hn hp hT hf hv⟩

/-- **Isotopic webs with lifts have equal sums**, if full turns do not matter and small parameters
of every window agree. -/
theorem finsum_lifts_eq_of_isotopic (h : Surface.IsEdgeGluing o₀ o a b pr) (hn : 2 ≤ n)
    {M : Type*} [AddCommMonoid M] {f : FramedWeb (𝓡∂ 2) S₀ n → M}
    (hfun : ∀ V V' : FramedWeb (𝓡∂ 2) S₀ n, V.Deformation V' → f V = f V')
    (htwist : ∀ e ψ, KRel.IsWallChart o (pr '' a) e ψ → IsTwistInvariant pr (pr '' a) ψ f)
    (hagree : ∀ e ψ χ U Kc, IsSweepWindow o (pr '' a) e ψ χ U Kc →
      ParamsAgree pr (pr '' a) ψ χ f Kc)
    {W W' : FramedWeb (𝓡∂ 2) S n} (hiso : W.Isotopic W') (hW : (FramedWeb.lifts pr W).Nonempty)
    (hW' : (FramedWeb.lifts pr W').Nonempty) :
    ∑ᶠ V ∈ FramedWeb.lifts pr W, f V = ∑ᶠ V ∈ FramedWeb.lifts pr W', f V := by
  have := h.t2Space
  have := h.t2Space_source
  have hw : IsWallCut o₀ o pr (pr '' a) := ⟨h.isCutMap, h.isWallCurve, h.2.2.2.2.1⟩
  obtain ⟨nC, nE, c, e, s, W₁, h₁, hp, hT, hf, hv, hs, hsum⟩ :=
    hw.exists_isotopic_isTransverseDrawing (by omega : 0 < n) hW (M := M)
  obtain ⟨nC', nE', c', e', s', W₁', h₁', hp', hT', hf', hv', hs', hsum'⟩ :=
    hw.exists_isotopic_isTransverseDrawing (by omega : 0 < n) hW' (M := M)
  rw [hsum f hfun, hsum' f hfun]
  exact Skein.SLnCut.finsum_lifts_eq_of_isotopic h hn hfun htwist hagree
    (.trans _ _ _ (.symm _ _ h₁) (.trans _ _ _ hiso h₁')) hp hf hv hs hT hp' hf' hv' hs' hT'

/-- **The splitting homomorphism from local invariance.**  For an edge gluing the splitting
homomorphism exists and is unique if full turns and small parameters of every window keep the
sums of the classes of lifts, and these sums vanish on the defining relators. -/
theorem existsUnique_isSplittingHom_of_invariant (h : Surface.IsEdgeGluing o₀ o a b pr)
    (hn : 2 ≤ n) {R : Type*} [CommRing R] {v : Rˣ}
    (htwist : ∀ e ψ, KRel.IsWallChart o (pr '' a) e ψ →
      IsTwistInvariant (n := n) pr (pr '' a) ψ (StatedSLnSkein.mk o₀ R v))
    (hagree : ∀ e ψ χ U Kc, IsSweepWindow o (pr '' a) e ψ χ U Kc →
      ParamsAgree (n := n) pr (pr '' a) ψ χ (StatedSLnSkein.mk o₀ R v) Kc)
    (hrel : ∀ c ∈ FramedWeb.interiorRelators n o (v ^ 2) ∪ FramedWeb.wallRelators n o v,
      ∃ φ : FramedWeb (𝓡∂ 2) S n → FramedWeb (𝓡∂ 2) S n,
        (∀ W ∈ c.support, W.Isotopic (φ W) ∧ (FramedWeb.lifts pr (φ W)).Nonempty) ∧
        (c.sum fun W r => r • ∑ᶠ U ∈ FramedWeb.lifts pr (φ W),
          StatedSLnSkein.mk o₀ R v U) = 0) :
    ∃! θ : StatedSLnSkein n o R v →ₐ[R] StatedSLnSkein n o₀ R v,
      StatedSLnSkein.IsSplittingHom a b pr θ := by
  have := h.t2Space
  have := h.t2Space_source
  have hn₀ : 0 < n := by omega
  exact StatedSLnSkein.existsUnique_isSplittingHom_of_sumLifts h
    (h.exists_isotopic_lifts_nonempty hn₀)
    (fun W W' => h.finsum_lifts_eq_of_isotopic hn
      (fun V V' hV => StatedSLnSkein.mk_eq_of_isotopic (.rel _ _ hV)) htwist hagree)
    hrel
    (h.isCutMap.exists_isotopic_stack_lifts hn₀ o fun x hx => by
      obtain ⟨e, ψ, hψ, hsrc⟩ := h.isWallCurve.exists_isWallChart (by simp) o x hx
      exact ⟨e, ψ, hψ, hsrc⟩)

end Surface.IsEdgeGluing
