/-
Solutions in tubes depend on the fields near the orbit only.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.DiscCutoff
import Canon.Lemmas.SeibergWitten.VortexLine.TubeSolution

/-!
# Solutions in smaller tubes

## Main results

* `SeibergWitten.VortexLine.IsTubeSolution.congr`: the equations in a tube are local.
* `SeibergWitten.VortexLine.IsTubeSolution.exists_contDiff`: in a smaller tube the fields are those
  of a smooth family on the whole plane.
-/

open Complex Metric SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Topology

noncomputable section

namespace SeibergWitten.VortexLine

variable {κ K ρ d d' R : ℝ} {ν : ℝ → ℝ} {μ : ℝ → ℂ} {s s' : ℝ → ℂ → ℝ} {q α b q' α' b' : ℝ → ℂ → ℂ}

/-- The Cauchy-Riemann operators are local. -/
theorem del_congr {q q' η η' : ℂ → ℂ} {z : ℂ} (hq : q' z = q z) (hη : η' =ᶠ[𝓝 z] η) :
    del q' η' z = del q η z ∧ dbar q' η' z = dbar q η z := by
  rw [dbar, del, (wirtinger_congr hη).1, (wirtinger_congr hη).2, hη.self_of_nhds, hq]
  exact ⟨rfl, rfl⟩

/-- The equations in a tube are local. -/
theorem IsTubeSolution.congr (h : IsTubeSolution κ K ρ d ν μ s q α b) (hd : d' ≤ d)
    (hs : ∀ t z, ‖z‖ < d' → s' t z = s t z) (hq : ∀ t z, ‖z‖ < d' → q' t z = q t z)
    (hα : ∀ t z, ‖z‖ < d' → α' t z = α t z) (hb : ∀ t z, ‖z‖ < d' → b' t z = b t z) :
    IsTubeSolution κ K ρ d' ν μ s' q' α' b' := by
  have hn {X : Type} {x x' : ℝ → ℂ → X} (hx : ∀ t z, ‖z‖ < d' → x' t z = x t z) {t : ℝ} {z : ℂ}
      (hz : ‖z‖ < d') : x' t =ᶠ[𝓝 z] x t :=
    (continuous_norm.continuousAt.eventually_lt_const hz).mono fun w hw => hx t w hw
  have ht {X : Type} {x x' : ℝ → ℂ → X} (hx : ∀ t z, ‖z‖ < d' → x' t z = x t z) {z : ℂ}
      (hz : ‖z‖ < d') : (fun t' => x' t' z) = fun t' => x t' z := funext fun t => hx t z hz
  have hsc {t : ℝ} {z : ℂ} (hz : ‖z‖ < d') : (fun w => (s' t w : ℂ)) =ᶠ[𝓝 z] fun w => (s t w : ℂ) :=
    (hn hs (t := t) hz).mono fun _ hw => congrArg ofReal hw
  have hdel {x x' : ℝ → ℂ → ℂ} (hx : ∀ t z, ‖z‖ < d' → x' t z = x t z) {t : ℝ} {z : ℂ}
      (hz : ‖z‖ < d') := del_congr (hq t z hz) (hn hx (t := t) hz)
  have hs' : {p : ℝ × ℂ | ‖p.2‖ < d'} ⊆ {p | ‖p.2‖ < d} := fun p hp => hp.trans_le hd
  exact {
    contDiffOn_line := (h.contDiffOn_line.mono hs').congr fun p hp => hs _ _ hp
    contDiffOn_connection := (h.contDiffOn_connection.mono hs').congr fun p hp => hq _ _ hp
    contDiffOn_first := (h.contDiffOn_first.mono hs').congr fun p hp => hα _ _ hp
    contDiffOn_second := (h.contDiffOn_second.mono hs').congr fun p hp => hb _ _ hp
    curvature_line t z hz := by
      rw [ht hq hz, (hn hq hz).fderiv_eq, hq t z hz, (wirtinger_congr (hsc hz)).2, hα t z hz,
        hb t z hz]
      exact h.curvature_line t z (hz.trans_le hd)
    deriv_first t z hz := by
      rw [ht hα hz, (hn hα hz).fderiv_eq, hs t z hz, hα t z hz, (hdel hb hz).1]
      exact h.deriv_first t z (hz.trans_le hd)
    curvature_plane t z hz := by
      rw [(wirtinger_congr (hn hq hz)).1, hα t z hz, hb t z hz]
      exact h.curvature_plane t z (hz.trans_le hd)
    deriv_second t z hz := by
      rw [ht hb hz, (hn hb hz).fderiv_eq, hs t z hz, hb t z hz, (hdel hα hz).2]
      exact h.deriv_second t z (hz.trans_le hd)
    norm_first_sq_le t z hz := by
      rw [hα t z hz]
      exact h.norm_first_sq_le t z (hz.trans_le hd)
    norm_second_sq_le t z hz := by
      rw [hα t z hz, hb t z hz]
      exact h.norm_second_sq_le t z (hz.trans_le hd)
    norm_del_first_sq_le t z hz := by
      rw [(hdel hα hz).1, hα t z hz]
      exact h.norm_del_first_sq_le t z (hz.trans_le hd)
    norm_dbar_first_le t z hz := by
      rw [(hdel hα hz).2]
      exact h.norm_dbar_first_le t z (hz.trans_le hd)
    norm_second_deriv_le t z hz := by
      rw [(hdel hb hz).1, (hdel hb hz).2]
      exact h.norm_second_deriv_le t z (hz.trans_le hd) }

/-- A family on a tube times a cut-off function. -/
theorem contDiff_discCutoff_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x : ℝ → ℂ → V} (hx : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => x p.1 p.2) {p | ‖p.2‖ < d}) (hR : 0 < R)
    (hd : 2 * R ≤ d) : ContDiff ℝ ∞ fun p : ℝ × ℂ => discCutoff R p.2 • x p.1 p.2 := by
  have ho : IsOpen {p : ℝ × ℂ | ‖p.2‖ < d} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  by_cases hp : ‖p.2‖ < d
  · exact ((contDiff_discCutoff R).comp contDiff_snd).contDiffAt.smul
      (hx.contDiffAt (ho.mem_nhds hp))
  · refine (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq
      (((continuous_norm.comp continuous_snd).continuousAt.eventually_const_lt
        (by linarith : 7 / 4 * R < ‖p.2‖)).mono fun w hw => ?_)
    beta_reduce
    rw [discCutoff_eq_zero hR (le_of_lt hw), zero_smul]

/-- The fields of a solution near the line are those of a smooth family on the plane. -/
theorem IsTubeSolution.exists_contDiff (h : IsTubeSolution κ K ρ d ν μ s q α b) (hR : 0 < R)
    (hd : 4 * R ≤ d) : ∃ (s' : ℝ → ℂ → ℝ) (q' α' b' : ℝ → ℂ → ℂ),
      (ContDiff ℝ ∞ fun p : ℝ × ℂ => s' p.1 p.2) ∧ (ContDiff ℝ ∞ fun p : ℝ × ℂ => q' p.1 p.2) ∧
      (ContDiff ℝ ∞ fun p : ℝ × ℂ => α' p.1 p.2) ∧ (ContDiff ℝ ∞ fun p : ℝ × ℂ => b' p.1 p.2) ∧
      IsTubeSolution κ K ρ (2 * R) ν μ s' q' α' b' ∧ ∀ t z, ‖z‖ < 2 * R →
        q' t z = q t z ∧ α' t z = α t z ∧ b' t z = b t z := by
  have h1 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (x : ℝ → ℂ → V) (t : ℝ) (z : ℂ)
      (hz : ‖z‖ < 2 * R) : discCutoff (2 * R) z • x t z = x t z := by
    rw [discCutoff_eq_one (by positivity) (by linarith), one_smul]
  have h2 : 2 * (2 * R) ≤ d := by linarith
  exact ⟨_, _, _, _, contDiff_discCutoff_smul h.contDiffOn_line (by positivity) h2,
    contDiff_discCutoff_smul h.contDiffOn_connection (by positivity) h2,
    contDiff_discCutoff_smul h.contDiffOn_first (by positivity) h2,
    contDiff_discCutoff_smul h.contDiffOn_second (by positivity) h2,
    h.congr (by linarith) (h1 s) (h1 q) (h1 α) (h1 b), fun t z hz =>
      ⟨h1 q t z hz, h1 α t z hz, h1 b t z hz⟩⟩

end SeibergWitten.VortexLine
