/-
The sign of the linearised equations near an exact solution with given ends.
-/
import Canon.Lemmas.MonopoleFloer.Signs.EndSigns
import Canon.Lemmas.SeibergWitten.VortexSurface.NearSigns

/-!
# Solutions with given ends

A solution near an exact one leads from a generator to another one.  Each of them has a term near
that of the exact solution, and its sign does not depend on the choice of this term.  So the sign of
the linearised equations is the product of the signs of the generators and of the exact solution.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine.exists_eventually_mul_eq`
-/

open Filter Manifold MeasureTheory MonopoleFloer Set SeibergWitten SeibergWitten.VortexSurface
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine

open InstantonKnot

variable {D : SliceDatum} {ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  (hρ : D.IsLimitLine ρ) {σ : D.LimitPath → ℤ} (hσ : IsPathSign ρ σ) {d₀ : D.Slice → Fin 3 → ℝ}
  (hD : D.perturbation = fun _ => (d₀, 0)) {m : ℕ} {b : Fin m → ℝ → ℝ}
  {η : Fin m → D.Slice → Fin 3 → ℝ} {x y : MonopoleFloer.Field D.Slice}
  {z : ℝ → MonopoleFloer.Field D.Slice} {s₀ s₁ : D.Limit} {n₀ : ℤ}
  (hn : D.HasClockSign ρ b η s₀ s₁ z n₀) {w : ℝ → D.Slice → Fin 3 → ℝ} {S : ℝ}
  (h : D.IsRigidLine w S b η x y z) (h₀ : D.IsLimitAt (w (-S)) x s₀) (h₁ : D.IsLimitAt (w S) y s₁)
include hρ hσ hD hn h h₀ h₁

/-- **The sign of the linearised equations near an exact solution**, for given signs of its ends. -/
theorem exists_eventually_mul_eq : ∃ r₀ > 0,
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (Q : TameFamily D.isLocalFrameOn D.field E) {ε : ℕ → E × E}
      {θ : ℕ → ℝ → D.Slice → Fin 3 → ℝ} {c c' : ℕ → D.Change}
      (hr : ∀ n, (c n).datum.HasRegularLines) (hr' : ∀ n, (c' n).datum.HasRegularLines)
      {x' : ∀ n, (c n).datum.Monopole} {y' : ∀ n, (c' n).datum.Monopole}
      {z' : ℕ → ℝ → MonopoleFloer.Field D.Slice}
      {F : ℕ → Problem D.spinc.theory Unit (Fin m → ℝ)},
    Tendsto ε atTop (𝓝 0) →
    (∀ n, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × D.Slice => θ n p.1 p.2) →
    (∀ n t, S ≤ |t| → θ n t = 0) → TendsToPath D.frame univ (fun n t => (θ n t, 0)) 0 →
    (∀ n x, (c n).perturbation x = (w (-S), 0) + Q.map (ε n).1 x) →
    (∀ n x, (c' n).perturbation x = (w S, 0) + Q.map (ε n).2 x) →
    (∀ n, IsPerturbedLine D.isLocalFrameOn D.field (smallChange Q w (θ n) S (ε n)) (x' n).1
      (y' n).1 (z' n)) →
    (∀ n, TendsToField D.frame atTop (z' n) (y' n).1) →
    (∀ r > 0, ∀ᶠ n in atTop, IsNearWithin D.isLocalFrameOn D.field (fun _ _ => r) (z' n) z) →
    (∀ n, (F n).metric () = 1) →
    (∀ n v, D.spinc.theory.IsField v → (F n).term () v = D.pathEquiv (0, fun t =>
      smallChange Q w (θ n) S (ε n) t ((D.pathEquiv.symm v).2 t))) →
    (∀ n v i, (F n).condition () v i =
      curvatureMean D.isLocalFrameOn D.field (b i) (η i) (D.pathEquiv.symm v).2 -
        curvatureMean D.isLocalFrameOn D.field (b i) (η i) z) →
    ∀ᶠ n in atTop, ∀ L, (F n).IsLinearization ((), D.pathEquiv (0, z' n)) L → L.IsInvertible ∧
      corner (bordered L) ∈ D.lines (-1) (by norm_num)
        (Label.term (N := (c' n).datum) (.inl (y' n)))
          (Label.term (N := (c n).datum) (.inl (x' n))) ∧
      ∀ {e : (c n).datum.Label → ℤ} {e' : (c' n).datum.Label → ℤ} {E₀ E₁ : ℤ},
        (∀ (g : (c n).datum.turns) s, e (g • s) = e s) →
        (∀ (g : (c' n).datum.turns) s, e' (g • s) = e' s) →
        (c n).HasEndSign (hr n) σ e r₀ s₀ (x' n).toClass E₀ →
        (c' n).HasEndSign (hr' n) σ e' r₀ s₁ (y' n).toClass E₁ →
          e (.inl (x' n)) * e' (.inl (y' n)) * ρ ((c' n).toLimit (hr' n) (.inl (y' n)))
            ((c n).toLimit (hr n) (.inl (x' n))) (bordered L) = E₀ * E₁ * n₀ := by
  obtain ⟨r₀, hr₀, hU⟩ := h₀.exists_eq_of_hasEndSign hρ hσ
  obtain ⟨r₁, hr₁, hU'⟩ := h₁.exists_eq_of_hasEndSign hρ hσ
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, fun Q ε θ c c' hr hr' x' y' z' F hε hθ hθS hθ0 hc hc' hz hy hzz
    hF hF' hFc => ?_⟩
  filter_upwards [h.eventually_exists_hasEndSign hρ hσ hD hn h₀ h₁ Q hε hθ hθS hθ0 hc hc' hr hr' hz
    hy hzz hF hF' hFc (lt_min hr₀ hr₁)] with n h1 L hL
  obtain ⟨hi, hl, E₀', E₁', h4, h5, h6⟩ := h1 L hL
  refine ⟨hi, hl, fun {e e' E₀ E₁} he he' h7 h8 => ?_⟩
  rw [hU (c n) (hr n) he (h7.mono (min_le_left _ _)) ((h4.mul he).mono (min_le_left _ _)),
    hU' (c' n) (hr' n) he' (h8.mono (min_le_right _ _)) ((h5.mul he').mono (min_le_right _ _)), h6]
  ring

end FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine
