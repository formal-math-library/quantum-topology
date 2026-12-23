/-
An event of the shadows, for marked shadows, from the step at the hybrid.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.Hybrid

/-!
# An event of the shadows from the step at the hybrid

Let a smooth family of band germs move only over a disc of the base chart of a fibre chart, with
regular shadows of the cores at all times of `[a, b]` except one time `c`, at which the shadows
are regular away from one point.  The marked shadows of the cores of the time `a` are carried to
marked shadows of the cores of the time `b` as soon as, for small bump functions at the point and
times `a' < c < b'` close to `c`, the marked shadows of the cores of the time `a'` are carried to
marked shadows of the hybrid cores, which are the cores of the time `b'` near the point and the
cores of the time `a'` away from it (`Skein.Fibred.IsLocalFamily.shadowStep_of_hybrid_step`):
the rest of the way consists of isotopies.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

open Diagram

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {n : ℕ}
  {o : Manifold.Orientation I M} {p : M → F} {s : F → M}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- **An event from the step at the hybrid.**  Let a smooth family of band germs move only over
a disc of the base chart `e` of a fibre chart, with regular shadows of the cores at all times of
`[a, b]` except one time `c` strictly in between, at which the shadows are regular away from the
point `e.symm x₀`.  Suppose that for all small radii `ρ`, all bump functions `χ` at `x₀` of
radius `ρ`, with slope function `σ`, and all times `a' < c < b'` close to `c`, every marked
shadow of the cores of the time `a'` is carried by a chain of isotopies and moves to a marked
shadow of the hybrid cores `s ↦ G (a' + (b' - a') σ i s) i (s, 0)`, provided these form a core
system with regular shadows.  Then every marked shadow of the cores of the time `a` is carried
by a chain of isotopies and moves to a marked shadow of the cores of the time `b`. -/
theorem IsLocalFamily.shadowStep_of_hybrid_step [T2Space M] [T2Space F] [IsManifold J ∞ F]
    (hp : IsFibred o p)
    (hps : IsSectioned I J p s) (hψ : IsFibreChart o p e ψ) {r : ℝ}
    {G : ℝ → Fin n → ℝ × ℝ → M} (hG : IsGermFamily I G) (hloc : IsLocalFamily p e r G)
    {a b c : ℝ} (ha : 0 ≤ a) (hac : a < c) (hcb : c < b) (hb : b ≤ 1)
    (hreg : ∀ u ∈ Icc a b, u ≠ c → IsRegularOver o p (fun i s => G u i (s, 0)) univ)
    {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hc : IsRegularOver o p (fun i s => G c i (s, 0)) {e.symm x₀}ᶜ)
    (hstep : ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      ∀ (χ : EuclideanSpace ℝ (Fin 2) → ℝ) (σ : Fin n → ℝ → ℝ), IsBumpAt χ x₀ ρ →
      (∀ i s, p (G c i (s, 0)) ∈ e.source → σ i s = χ (e (p (G c i (s, 0))))) →
      (∀ i s, p (G c i (s, 0)) ∉ e.source → σ i s = 0) →
      ∃ δ > 0, ∀ a' b' : ℝ, c - δ < a' → a' < c → c < b' → b' < c + δ →
        IsCoreSystem I (fun i s => G (a' + (b' - a') * σ i s) i (s, 0)) →
        IsRegularOver o p (fun i s => G (a' + (b' - a') * σ i s) i (s, 0)) univ →
        ShadowStep o p J (fun i s => G a' i (s, 0))
          (fun i s => G (a' + (b' - a') * σ i s) i (s, 0))) :
    ShadowStep o p J (fun i s => G a i (s, 0)) (fun i s => G b i (s, 0)) := by
  obtain ⟨ρ₀, hρ₀, hstep⟩ := hstep
  -- a bump function at `x₀` of radius `ρ₀`
  let f : ContDiffBump x₀ := ⟨ρ₀ / 2, ρ₀, by positivity, by linarith⟩
  have hχ : IsBumpAt f x₀ ρ₀ :=
    ⟨f.contDiff, fun y => ⟨f.nonneg, f.le_one⟩, fun y hy => f.one_of_mem_closedBall hy,
      fun y hy => f.zero_of_le_dist (not_lt.1 fun h => hy (Metric.mem_ball.2 h))⟩
  obtain ⟨σ, δ₁, hσχ, hσout, hδ₁, h2⟩ :=
    hloc.exists_hybrid_shadowStep (J := J) hp hps hψ hG ha hac hcb hb hreg hc hρ₀ hχ
  obtain ⟨δ₂, hδ₂, h3⟩ := hstep ρ₀ hρ₀ le_rfl f σ hχ hσχ hσout
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have h1' := min_le_left δ₁ δ₂
  have h2' := min_le_right δ₁ δ₂
  obtain ⟨-, -, hcs, hr, hs1, hs2⟩ := h2 (c - min δ₁ δ₂ / 2) (c + min δ₁ δ₂ / 2)
    (by linarith) (by linarith) (by linarith) (by linarith)
  exact hs1.trans ((h3 (c - min δ₁ δ₂ / 2) (c + min δ₁ δ₂ / 2) (by linarith) (by linarith)
    (by linarith) (by linarith) hcs hr).trans hs2)

end Skein.Fibred
