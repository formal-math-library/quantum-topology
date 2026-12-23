/-
Extension of functions smooth on orthants.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Orthant.HalfSpace
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.TangentCone.Pi

/-!
# Extension from orthants

A function smooth on the set where finitely many coordinates are not negative extends to a smooth
function on the space; so does, near a point, one smooth on that set intersected with an open set.

## Main results

* `QuantisationTheory.BVBFV.exists_contDiff_eqOn_orthant`
* `QuantisationTheory.BVBFV.exists_contDiff_eqOn_orthant_nhds`
-/

open Set Filter
open scoped Topology ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- The set of nonnegative coordinates times a space. -/
theorem convex_orthant (k : ℕ) (E : Type) [AddCommGroup E] [Module ℝ E] :
    Convex ℝ {x : (Fin k → ℝ) × E | ∀ i, 0 ≤ x.1 i} :=
  fun x hx y hy a b ha hb _ i => by
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- An orthant has unique differentials. -/
theorem uniqueDiffOn_orthant (k : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    UniqueDiffOn ℝ {x : (Fin k → ℝ) × E | ∀ i, 0 ≤ x.1 i} := by
  have e : {x : (Fin k → ℝ) × E | ∀ i, 0 ≤ x.1 i} = Ici (0 : Fin k → ℝ) ×ˢ (univ : Set E) := by
    ext x; simp [Pi.le_def]
  rw [e]
  have h : UniqueDiffOn ℝ (Set.pi univ fun _ : Fin k => Ici (0 : ℝ)) :=
    UniqueDiffOn.univ_pi fun _ => uniqueDiffOn_Ici 0
  rw [pi_univ_Ici] at h
  exact h.prod uniqueDiffOn_univ

/-- **Extension from an orthant.** -/
theorem exists_contDiff_eqOn_orthant (k : ℕ) :
    ∀ (E W : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] (f : (Fin k → ℝ) × E → W),
      ContDiffOn ℝ ∞ f {x | ∀ i, 0 ≤ x.1 i} →
        ∃ g, ContDiff ℝ ∞ g ∧ EqOn g f {x | ∀ i, 0 ≤ x.1 i} := by
  induction k with
  | zero =>
    intro E W _ _ _ _ _ _ f hf
    exact ⟨f, contDiffOn_univ.1 (by simpa using hf), fun _ _ => rfl⟩
  | succ k ih =>
    intro E W _ _ _ _ _ _ f hf
    -- the first coordinate last
    let a : ((Fin k → ℝ) × E) × ℝ → (Fin (k + 1) → ℝ) × E := fun p =>
      (Fin.cons p.2 p.1.1, p.1.2)
    let b : (Fin (k + 1) → ℝ) × E → ((Fin k → ℝ) × E) × ℝ := fun x =>
      ((fun i => x.1 i.succ, x.2), x.1 0)
    have ha : ContDiff ℝ ∞ a := by
      refine ContDiff.prodMk (contDiff_pi.2 fun i => ?_) (by fun_prop)
      induction i using Fin.cases with
      | zero => simpa using (contDiff_snd : ContDiff ℝ ∞ fun p : ((Fin k → ℝ) × E) × ℝ => p.2)
      | succ i => simp only [Fin.cons_succ]; fun_prop
    have hb : ContDiff ℝ ∞ b :=
      ((contDiff_pi.2 fun i => (contDiff_apply ℝ ℝ (Fin.succ i)).comp contDiff_fst).prodMk
        contDiff_snd).prodMk ((contDiff_apply ℝ ℝ 0).comp contDiff_fst)
    set S := {x : (Fin k → ℝ) × E | ∀ i, 0 ≤ x.1 i}
    obtain ⟨F, hF, hFe⟩ := exists_eqOn_half (P := (Fin k → ℝ) × E) (S := S) (convex_orthant k E)
      (uniqueDiffOn_orthant k E) (fun c hc => ih E W c hc) (f := f ∘ a)
      (hf.comp ha.contDiffOn fun p hp i => by
        induction i using Fin.cases with
        | zero => simpa [a] using hp.2
        | succ i => simpa [a] using hp.1 i)
    obtain ⟨G, hG, hGe⟩ := ih (E × ℝ) W (fun y => F ((y.1, y.2.1), y.2.2))
      (hF.comp (ContDiff.contDiffOn (by fun_prop)) fun y hy => ⟨hy, mem_univ _⟩)
    refine ⟨fun x => G ((b x).1.1, ((b x).1.2, (b x).2)), hG.comp
      ((contDiff_fst.fst.comp hb).prodMk ((contDiff_fst.snd.comp hb).prodMk
        (contDiff_snd.comp hb))), fun x hx => ?_⟩
    have hbS : (b x).1 ∈ S := fun i => hx i.succ
    refine ((hGe (x := ((b x).1.1, ((b x).1.2, (b x).2))) hbS).trans
      (hFe (x := b x) ⟨hbS, hx 0⟩)).trans ?_
    simp only [Function.comp_apply, a, b]
    congr 2
    exact Fin.cons_self_tail x.1

/-- **Extension near a point.** -/
theorem exists_contDiff_eqOn_orthant_nhds {k : ℕ} {E W : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {U : Set ((Fin k → ℝ) × E)} (hU : IsOpen U) {f : (Fin k → ℝ) × E → W}
    (hf : ContDiffOn ℝ ∞ f (U ∩ {x | ∀ i, 0 ≤ x.1 i})) {x₀ : (Fin k → ℝ) × E} (hx₀ : x₀ ∈ U) :
    ∃ (V : Set ((Fin k → ℝ) × E)) (g : (Fin k → ℝ) × E → W), IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ EqOn g f (V ∩ {x | ∀ i, 0 ≤ x.1 i}) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  let χ : ContDiffBump x₀ := ⟨δ / 4, δ / 2, by linarith, by linarith⟩
  have hsub : tsupport χ ⊆ U := by
    rw [χ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by show δ / 2 < δ; linarith)).trans hball
  set Q := {x : (Fin k → ℝ) × E | ∀ i, 0 ≤ x.1 i}
  have hcut : ContDiffOn ℝ ∞ (fun x => χ x • f x) Q := by
    intro x hx
    by_cases hxU : x ∈ U
    · have hmem : U ∩ Q ∈ 𝓝[Q] x :=
        inter_mem (nhdsWithin_le_nhds (hU.mem_nhds hxU)) self_mem_nhdsWithin
      exact (χ.contDiff.contDiffWithinAt).smul
        ((hf x ⟨hxU, hx⟩).mono_of_mem_nhdsWithin hmem)
    · refine (contDiffWithinAt_const (c := (0 : W))).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds ((isClosed_tsupport χ).isOpen_compl.mem_nhds
          fun h => hxU (hsub h))] with y hy
        simp [image_eq_zero_of_notMem_tsupport hy]
      · simp [image_eq_zero_of_notMem_tsupport fun h => hxU (hsub h)]
  obtain ⟨g, hg, hge⟩ := exists_contDiff_eqOn_orthant k E W _ hcut
  let θ : ContDiffBump x₀ := ⟨δ / 2, δ, by linarith, by linarith⟩
  refine ⟨Metric.ball x₀ (δ / 4), fun x => θ x • g x, Metric.isOpen_ball,
    Metric.mem_ball_self (by linarith),
    (Metric.ball_subset_ball (by linarith)).trans hball, θ.contDiff.smul hg,
    θ.hasCompactSupport.smul_right, fun x hx => ?_⟩
  have h1 : θ x = 1 := θ.one_of_mem_closedBall
    (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by show δ / 4 ≤ δ / 2; linarith) hx.1))
  have h2 : χ x = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx.1)
  simp [h1, hge hx.2, h2]

end QuantisationTheory.BVBFV

end
