/-
Trajectories from the inner slope of a hill.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.EarlyEnds
import Canon.Lemmas.MonopoleFloer.Push.Gradient
import Canon.Lemmas.MonopoleFloer.Push.Nearby

/-!
# Trajectories from the inner slope

Trajectories of data with hills do not climb over the top from the inner slope, if the height is
larger than their rates.  Those from the first to the second lift of a class cross the top.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.Push.IsLiftIn.eventually_mem_irreducibleClasses`: lifts
  are irreducible.
* `FurtherProofs.MonopoleKnot.SliceDatum.Push.exists_radius_eq`: trajectories cross the top.
* `FurtherProofs.MonopoleKnot.SliceDatum.Push.IsLiftIn.eventually_div_le`: trajectories stay
  behind the top.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {p : D.Slice} {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ} {P : D.Push p σ k}
  {x y : ∀ n, (P.datum n).BlownUpClass} {a : D.BlownUpClass} {I : Set ℝ}

/-- **Lifts are irreducible.** -/
theorem Push.IsLiftIn.eventually_mem_irreducibleClasses (h : P.IsLiftIn I x a) (hI : I ⊆ Ioi 0) :
    ∀ᶠ n in atTop, x n ∈ irreducibleClasses _ _ _ := by
  obtain ⟨c, c₀, h1, h2, h3⟩ := h
  refine h3.mono fun n hn => ⟨c n, hn.1, hn.1.1.1.2.1.lt_of_ne fun h4 => ?_⟩
  have h5 : (0 : ℝ) < (c n).radius ^ 2 / P.radius n ^ 2 := hI hn.2
  simp [← h4] at h5

/-- The radius of a trajectory of a datum with a hill. -/
theorem Push.hasDerivAt_radius {n : ℕ} {x y : (P.datum n).BlownUpClass} {C K : ℝ}
    (hk : IsHillProfile k C K) {γ : ℝ → BlownUp D.Slice} (h : IsTrajectory _ _ _ x y γ) (t : ℝ) :
    HasDerivAt (fun t => (γ t).radius) (-((rate D.isLocalFrameOn D.field
      (D.perturbation + P.family.map (P.small n)) (γ t) + k ((γ t).radius ^ 2 / P.radius n ^ 2)) *
        (γ t).radius)) t := by
  have hd : Differentiable ℝ fun t => (γ t).radius := h.1.2.differentiable (by simp)
  have h1 : deriv (fun t => (γ t).radius) t = -(rate D.isLocalFrameOn D.field
      (P.hill n + P.family.map (P.small n)) (γ t) * (γ t).radius) :=
    congrArg (fun v : Tangent D.Slice => v.2.1) (h.2.2.1 t)
  have h2 := (blownGradient_add_radialTerm D.contMDiff_field D.field_ne_zero
    (isTame_add D.contMDiff_field D.field_ne_zero D.isTame (P.family.isTame (P.small n)))
    (κ := fun x => k (x / P.radius n ^ 2)) (hk.contDiff.comp (contDiff_id.div_const _))
    (h.2.1 t)).1
  rw [P.isPush.eq_add, add_right_comm, h2] at h1
  exact h1 ▸ (hd t).hasDerivAt

/-- A point behind the top of the hill is within its radius. -/
theorem Push.radius_le_of_div_le {n : ℕ} {c : BlownUp D.Slice} (hc : 0 ≤ c.radius)
    (h : c.radius ^ 2 / P.radius n ^ 2 ≤ 1 / 2) : c.radius ≤ P.radius n := by
  have hδ := P.isPush.pos n
  rw [div_le_iff₀ (pow_pos hδ 2)] at h
  exact (sq_le_sq₀ hc hδ.le).1 (by linarith [pow_pos hδ 2])

/-- **Trajectories from the first to the second lift** cross the top of the hill. -/
theorem Push.exists_radius_eq (hx : P.IsFirstLift x a) (hy : P.IsSecondLift y a)
    {γ : ℕ → ℝ → BlownUp D.Slice} (hγ : ∀ᶠ n in atTop, IsTrajectory _ _ _ (x n) (y n) (γ n)) :
    ∀ᶠ n in atTop, ∃ t, (γ n t).radius ^ 2 / P.radius n ^ 2 = 1 / 2 := by
  have ha : a ∉ stableClasses _ _ _ := fun ⟨c, hc, _, h⟩ => by
    obtain ⟨c', hc', -, h'⟩ := hy.1
    linarith [(hc.rate_eq D.contMDiff_field D.field_ne_zero D.isTame hc').2]
  rw [IsFirstLift, if_neg ha] at hx
  obtain ⟨c, c₀, -, -, hc⟩ := hx
  obtain ⟨d, d₀, -, -, hd⟩ := hy.2
  filter_upwards [hγ, hc, hd] with n hn hc hd
  obtain ⟨hs, -, -, ⟨c', hc', h₀⟩, d', hd', h₁⟩ := hn
  have h1 := (hc.1.rate_eq D.contMDiff_field D.field_ne_zero (P.isTame n) hc').1
  have h2 := (hd.1.rate_eq D.contMDiff_field D.field_ne_zero (P.isTame n) hd').1
  have h3 := ((h₀.2.1.pow 2).div_const (P.radius n ^ 2)).eventually_const_lt (h1 ▸ hc.2)
  have h4 := ((h₁.2.1.pow 2).div_const (P.radius n ^ 2)).eventually_lt_const (h2 ▸ hd.2.2)
  exact mem_range_of_exists_le_of_exists_ge
    ((hs.2.continuous.pow 2).div_const (P.radius n ^ 2)) (h4.exists.imp fun _ => le_of_lt)
      (h3.exists.imp fun _ => le_of_lt)

/-- **Trajectories from the inner slope** stay behind the top of the hill. -/
theorem Push.IsLiftIn.eventually_div_le (hx : P.IsLiftIn (Ioo (1 / 4) (1 / 2)) x a) {C K : ℝ}
    (hk : IsHillProfile k C K) (hr : ∀ᶠ n in atTop, ∀ γ, IsTrajectory _ _ _ (x n) (y n) γ →
      ∀ t, (γ t).radius ≤ P.radius n → -K < rate D.isLocalFrameOn D.field
        (D.perturbation + P.family.map (P.small n)) (γ t)) :
    ∀ᶠ n in atTop, ∀ γ, IsTrajectory _ _ _ (x n) (y n) γ → ∀ t,
      (γ t).radius ^ 2 / P.radius n ^ 2 ≤ 1 / 2 := by
  obtain ⟨c, c₀, -, -, h3⟩ := hx
  filter_upwards [h3, hr] with n ⟨hc, h1⟩ hr γ hγ t
  obtain ⟨c', hc', h2⟩ := hγ.2.2.2.1
  rw [(hc'.rate_eq (P.datum n).contMDiff_field D.field_ne_zero (P.isTame n) hc).1] at h1
  obtain ⟨s, hs, hst⟩ := ((((h2.2.1.pow 2).div_const (P.radius n ^ 2)).eventually_lt_const
    h1.2).and (eventually_le_atBot t)).exists
  have hd (s : ℝ) := ((Push.hasDerivAt_radius hk hγ s).pow 2).div_const (P.radius n ^ 2)
  refine image_le_of_deriv_right_lt_deriv_boundary (B := fun _ => 1 / 2) (B' := fun _ => 0)
    (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => (hd s).hasDerivWithinAt)
    hs.le (fun s => hasDerivAt_const s _) (fun r _ h => ?_) (right_mem_Icc.2 hst)
  replace h : (γ r).radius ^ 2 / P.radius n ^ 2 = 1 / 2 := h
  have h5 := hr γ hγ r (Push.radius_le_of_div_le (hγ.2.1 r).2.1 h.le)
  rw [h, hk.apply_half]
  generalize rate _ _ _ (γ r) = Λ at h5 ⊢
  calc _ = -(2 * (Λ + K) * ((γ r).radius ^ 2 / P.radius n ^ 2)) := by push_cast; ring
    _ < 0 := by rw [h]; linarith

end FurtherProofs.MonopoleKnot.SliceDatum
