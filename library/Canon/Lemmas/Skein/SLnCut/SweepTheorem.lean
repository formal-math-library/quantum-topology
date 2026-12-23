import Canon.Lemmas.Skein.SLnCut.Invariance
import Canon.Lemmas.Skein.SLnCut.RelatorsBall
import Canon.Lemmas.Skein.SLnCut.RelatorsWall
import Canon.Lemmas.Skein.SLnCut.SweepAgree
import Canon.Lemmas.Skein.SLnCut.TwistInvariant

/-!
# The splitting homomorphism from the local moves

The cut theorem for stated `SLₙ` skein algebras is reduced to what happens in a window at the
seam: exchanges of two heights and events of a sweep keep the sums over lifts.  Full turns of the
framing keep them by the twist relation, and they vanish on the defining relators.

## Main statements

* `Surface.IsEdgeGluing.existsUnique_isSplittingHom_of_moves`: the reduction.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.SLnCut

universe u

noncomputable section

namespace Surface.IsEdgeGluing

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {a b : Set S₀} {pr : S₀ → S} {n : ℕ}

/-- **The splitting homomorphism from the local moves.** -/
theorem existsUnique_isSplittingHom_of_moves (h : Surface.IsEdgeGluing o₀ o a b pr)
    (hn : 2 ≤ n) {R : Type*} [CommRing R] {v : Rˣ}
    (hexchange : ∀ e ψ χ U Kc, IsSweepWindow o (pr '' a) e ψ χ U Kc → ∃ T ∈ 𝓝 (0 : ℝ × ℝ),
      IsExchangeInvariant (n := n) pr (pr '' a) ψ χ U (StatedSLnSkein.mk o₀ R v) Kc T)
    (hevent : ∀ e ψ χ U Kc, IsSweepWindow o (pr '' a) e ψ χ U Kc → ∃ T ∈ 𝓝 (0 : ℝ × ℝ),
      IsEventInvariant (n := n) pr (pr '' a) ψ χ U (StatedSLnSkein.mk o₀ R v) Kc T) :
    ∃! θ : StatedSLnSkein n o R v →ₐ[R] StatedSLnSkein n o₀ R v,
      StatedSLnSkein.IsSplittingHom a b pr θ := by
  have := h.t2Space
  have := h.t2Space_source
  have htwist : ∀ e ψ, KRel.IsWallChart o (pr '' a) e ψ →
      IsTwistInvariant (n := n) pr (pr '' a) ψ (StatedSLnSkein.mk o₀ R v) := fun e ψ hψ =>
    isTwistInvariant_mk h.isCutMap h.2.2.2.2.1 hn hψ v
  have hagree : ∀ e ψ χ U Kc, IsSweepWindow o (pr '' a) e ψ χ U Kc →
      ParamsAgree (n := n) pr (pr '' a) ψ χ (StatedSLnSkein.mk o₀ R v) Kc :=
    fun e ψ χ U Kc hw => hw.paramsAgree (fun x hx => by
        obtain ⟨e, ψ, hψ, hsrc⟩ := h.isWallCurve.exists_isWallChart (by simp) o x hx
        exact ⟨e, ψ, hψ, hsrc⟩) h.isCutMap hn
      (fun V V' hV => StatedSLnSkein.mk_eq_of_isotopic (.rel _ _ hV))
      (htwist e ψ hw.isWallChart) (hexchange e ψ χ U Kc hw) (hevent e ψ χ U Kc hw)
  have hinv : ∀ W W' : FramedWeb (𝓡∂ 2) S n, W.Isotopic W' → (FramedWeb.lifts pr W).Nonempty →
      (FramedWeb.lifts pr W').Nonempty →
      ∑ᶠ V ∈ FramedWeb.lifts pr W, StatedSLnSkein.mk o₀ R v V =
        ∑ᶠ V ∈ FramedWeb.lifts pr W', StatedSLnSkein.mk o₀ R v V := fun W W' =>
    h.finsum_lifts_eq_of_isotopic hn
      (fun V V' hV => StatedSLnSkein.mk_eq_of_isotopic (.rel _ _ hV)) htwist hagree
  exact h.existsUnique_isSplittingHom_of_invariant hn htwist hagree fun c hc =>
    hc.elim (exists_sumLifts_interiorRelators h (by omega) hinv)
      (exists_sumLifts_wallRelators h (by omega) hinv)

end Surface.IsEdgeGluing
