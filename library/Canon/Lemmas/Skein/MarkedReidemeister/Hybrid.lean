/-
The hybrid at an event of the shadows, for marked shadows.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.RegularInterval
import Canon.Lemmas.Skein.Fibred.HybridFamily

/-!
# The hybrid at an event, for marked shadows

Let a smooth family of band germs move only over a disc of the base chart of a fibre chart, with
regular shadows of the cores at all times of `[a, b]` except one time `c`, at which the shadows
are regular away from one point `e.symm x₀`.  Let `χ` be a bump function at `x₀` and `σ` the
slope function which reads `χ` along the shadows of the cores of the time `c`.  For times
`a' < c < b'` close to `c` the hybrid cores `s ↦ G (a' + (b' - a') σ i s) i (s, 0)` are the
cores of the time `b'` near the point and the cores of the time `a'` away from it.

* `Skein.Fibred.IsLocalFamily.exists_hybrid_shadowStep`: the marked shadows of the cores of the
  time `a` are carried by isotopies to marked shadows of the cores of the time `a'`, and the
  marked shadows of the hybrid cores to marked shadows of the cores of the time `b`.

What is left of an event is therefore the step from the cores of the time `a'` to the hybrid
cores, which differ only near the point.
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

/-- **The hybrid at an event, for marked shadows.**  Let a smooth family of band germs move only
over a disc of the base chart `e` of a fibre chart, with regular shadows of the cores at all
times of `[a, b]` except one time `c` strictly in between, at which the shadows are regular away
from the point `e.symm x₀`, and let `χ` be a bump function at `x₀` of radius `ρ`.  Then the
slope function `σ` which reads `χ` along the shadows of the cores of the time `c` in the chart,
and vanishes where the shadow is not in the domain of the chart, and some `δ > 0` have the
following property.  For all times `c - δ < a' < c < b' < c + δ` the hybrid cores
`s ↦ G (a' + (b' - a') σ i s) i (s, 0)` form a core system with regular shadows; every marked
shadow of the cores of the time `a` is carried by isotopies of the surface to a marked shadow of
the cores of the time `a'`; and every marked shadow of the hybrid cores is carried by isotopies
to a marked shadow of the cores of the time `b`. -/
theorem IsLocalFamily.exists_hybrid_shadowStep [T2Space M] [T2Space F] [IsManifold J ∞ F]
    (hp : IsFibred o p)
    (hps : IsSectioned I J p s) (hψ : IsFibreChart o p e ψ) {r : ℝ}
    {G : ℝ → Fin n → ℝ × ℝ → M} (hG : IsGermFamily I G) (hloc : IsLocalFamily p e r G)
    {a b c : ℝ} (ha : 0 ≤ a) (hac : a < c) (hcb : c < b) (hb : b ≤ 1)
    (hreg : ∀ u ∈ Icc a b, u ≠ c → IsRegularOver o p (fun i s => G u i (s, 0)) univ)
    {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hc : IsRegularOver o p (fun i s => G c i (s, 0)) {e.symm x₀}ᶜ) {ρ : ℝ} (hρ : 0 < ρ)
    {χ : EuclideanSpace ℝ (Fin 2) → ℝ} (hχ : IsBumpAt χ x₀ ρ) :
    ∃ (σ : Fin n → ℝ → ℝ) (δ : ℝ),
      (∀ i s, p (G c i (s, 0)) ∈ e.source → σ i s = χ (e (p (G c i (s, 0))))) ∧
      (∀ i s, p (G c i (s, 0)) ∉ e.source → σ i s = 0) ∧ 0 < δ ∧
      ∀ a' b' : ℝ, c - δ < a' → a' < c → c < b' → b' < c + δ →
        a ≤ a' ∧ b' ≤ b ∧
        IsCoreSystem I (fun i s => G (a' + (b' - a') * σ i s) i (s, 0)) ∧
        IsRegularOver o p (fun i s => G (a' + (b' - a') * σ i s) i (s, 0)) univ ∧
        ShadowStep o p J (fun i s => G a i (s, 0)) (fun i s => G a' i (s, 0)) ∧
        ShadowStep o p J (fun i s => G (a' + (b' - a') * σ i s) i (s, 0))
          (fun i s => G b i (s, 0)) := by
  obtain ⟨σ, δ, hσχ, hσout, hδ, -, -, -, -, -, h⟩ :=
    hloc.exists_hybrid_family_of_bump hp hψ hG ha hac hcb hb hreg hc hρ hχ.contDiff hχ.mem_Icc
      hχ.eq_one hχ.eq_zero
  refine ⟨σ, δ, hσχ, hσout, hδ, fun a' b' ha' ha'c hcb' hb' => ?_⟩
  obtain ⟨haa', hb'b, hfam, hlocfam, hregfam⟩ := h a' b' ha' ha'c hcb' hb'
  have hC : IsCoreFamily I (fun u i s => G u i (s, 0)) := hG.isCoreFamily
  have hlocC : IsLocalCoreFamily p e r (fun u i s => G u i (s, 0)) := hloc.isLocalCoreFamily
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  -- the hybrid is the family from the hybrid to the time `b'` at its time `0`
  have hfun0 : (fun i s => G (a' + (b' - a') * (σ i s + 0 * (1 - σ i s))) i (s, 0)) =
      fun i s => G (a' + (b' - a') * σ i s) i (s, 0) := by
    funext i s
    rw [zero_mul, add_zero]
  have hfun1 : (fun i s => G (a' + (b' - a') * (σ i s + 1 * (1 - σ i s))) i (s, 0)) =
      fun i s => G b' i (s, 0) := by
    funext i s
    rw [one_mul, add_sub_cancel, mul_one, add_sub_cancel]
  have hcs : IsCoreSystem I
      (fun i s => G (a' + (b' - a') * (σ i s + 0 * (1 - σ i s))) i (s, 0)) :=
    hfam.isCoreFamily.2 0 h0
  have hr0 := hregfam 0 h0
  rw [hfun0] at hcs hr0
  refine ⟨haa', hb'b, hcs, hr0, ?_, ?_⟩
  · exact shadowStep_of_forall_isRegularOver hp hps hψ hC hlocC ha haa' (by linarith)
      fun u hu => hreg u ⟨hu.1, by linarith [hu.2]⟩ (by linarith [hu.2])
  · have h1 : ShadowStep o p J
        (fun i s => G (a' + (b' - a') * (σ i s + 0 * (1 - σ i s))) i (s, 0))
        (fun i s => G (a' + (b' - a') * (σ i s + 1 * (1 - σ i s))) i (s, 0)) :=
      shadowStep_of_forall_isRegularOver hp hps hψ hfam.isCoreFamily hlocfam.isLocalCoreFamily
        le_rfl zero_le_one le_rfl hregfam
    rw [hfun0, hfun1] at h1
    exact h1.trans (shadowStep_of_forall_isRegularOver hp hps hψ hC hlocC (by linarith) hb'b hb
      fun u hu => hreg u ⟨by linarith [hu.1], hu.2⟩ (by linarith [hu.1]))

end Skein.Fibred
