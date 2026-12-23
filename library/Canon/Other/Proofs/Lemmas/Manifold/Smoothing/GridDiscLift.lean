import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.GridTorus
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Lifting thickened discs to space

A thickened disc in the line times the torus without the holes lifts to space, agreeing with any
continuous lift given on a band at its rim.

## Main results

* `Canon.Smoothing.exists_disc_lift`
-/

noncomputable section

open Set Function Filter Metric Topology

namespace Canon.Smoothing

attribute [-simp] Cone.planeProj_apply Cone.join_apply

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A translation of the projection is zero or has length at least ten. -/
theorem ten_le_norm_sideVec {m : Fin 2 → ℤ} (h : sideVec m ≠ 0) : 10 ≤ ‖sideVec m‖ := by
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! hall
    exact h (by ext i; fin_cases i <;> simp [sideVec, Cone.join_apply, hall])
  refine le_trans ?_ (PiLp.norm_apply_le (sideVec m) i.succ)
  have hm : (1 : ℝ) ≤ |(m i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have hc : sideVec m i.succ = 10 * (m i : ℝ) := by
    fin_cases i <;> simp [sideVec, Cone.join_apply]
  rw [hc, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
  linarith

/-- Two lifts through the projection on a preconnected set that agree at a point agree. -/
theorem eqOn_of_sideQuot_eq {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s)
    {f g : X → E3} (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (h : ∀ x ∈ s, sideQuot (f x) = sideQuot (g x)) {x₀ : X} (hx₀ : x₀ ∈ s) (h₀ : f x₀ = g x₀) :
    EqOn f g s := by
  intro x hx
  by_contra hne
  have hgap : ∀ y ∈ s, f y ≠ g y → 10 ≤ ‖g y - f y‖ := fun y hy hy' => by
    obtain ⟨m, hm⟩ := sideQuot_eq_iff.1 (h y hy)
    rw [hm, add_sub_cancel_left]
    exact ten_le_norm_sideVec fun h0 => hy' (by rw [hm, h0, add_zero])
  obtain ⟨y, hy, hy5 : ‖g y - f y‖ = 5⟩ := hs.intermediate_value hx₀ hx ((hg.sub hf).norm)
    (show (5 : ℝ) ∈ Icc ‖g x₀ - f x₀‖ ‖g x - f x‖ from
      ⟨by rw [h₀, sub_self, norm_zero]; norm_num, by linarith [hgap x hx hne]⟩)
  by_cases hfy : f y = g y
  · rw [hfy, sub_self, norm_zero] at hy5
    norm_num at hy5
  · linarith [hgap y hy hfy]

/-- A thickened disc lifts to space, with given lift of the band at its rim. -/
theorem exists_disc_lift {e : ℂ × ℝ → holeFreeTorus}
    (he : ContinuousOn e (closedBall 0 1 ×ˢ Icc (-1) 1)) {η : ℝ} (hη : 0 < η) (hη1 : η < 1)
    {G : ℂ × ℝ × ℝ → E3} (hG : ContinuousOn G (sphere 0 1 ×ˢ Icc 0 η ×ˢ Icc (-1) 1))
    (hGm : MapsTo G (sphere 0 1 ×ˢ Icc 0 η ×ˢ Icc (-1) 1) holeFree)
    (hGe : ∀ θ : ℂ, ‖θ‖ = 1 → ∀ r ∈ Icc 0 η, ∀ s ∈ Icc (-1 : ℝ) 1,
      e ((1 - r) • θ, s) = holeQuot (G (θ, r, s))) :
    ∃ L : ℂ × ℝ → E3, ContinuousOn L (closedBall 0 1 ×ˢ Icc (-1) 1) ∧
      MapsTo L (closedBall 0 1 ×ˢ Icc (-1) 1) holeFree ∧
      (∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1, holeQuot (L p) = e p) ∧
      ∀ θ : ℂ, ‖θ‖ = 1 → ∀ r ∈ Icc 0 η, ∀ s ∈ Icc (-1 : ℝ) 1,
        L ((1 - r) • θ, s) = G (θ, r, s) := by
  set D := closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1
  set A := sphere (0 : ℂ) 1 ×ˢ Icc 0 η ×ˢ Icc (-1 : ℝ) 1
  have hrim : MapsTo (fun q : ℂ × ℝ × ℝ => ((1 - q.2.1) • q.1, q.2.2)) A D := by
    rintro ⟨θ, r, s⟩ ⟨hθ, hr, hs⟩
    refine ⟨?_, hs⟩
    rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 hθ, mul_one,
      Real.norm_of_nonneg (by linarith [hr.2])]
    linarith [hr.1]
  have hD : Convex ℝ D := (convex_closedBall _ _).prod (convex_Icc _ _)
  have h1 : ((1 : ℂ), (0 : ℝ), (0 : ℝ)) ∈ A :=
    ⟨by simp, ⟨le_rfl, hη.le⟩, by norm_num⟩
  have hbase : ((1 : ℂ), (0 : ℝ)) ∈ D := ⟨by simp, by norm_num⟩
  have := hD.contractibleSpace ⟨_, hbase⟩
  have := hD.locallyPathConnectedSpace
  obtain ⟨L, hL, hL0, hLe⟩ := exists_lift_sideQuot (f := fun p : D => (e p : SideTorus))
    (continuous_subtype_val.comp (continuousOn_iff_continuous_domRestrict.1 he))
    (a₀ := ⟨_, hbase⟩) (x₀ := G (1, 0, 0)) (by
      have := hGe 1 norm_one 0 ⟨le_rfl, hη.le⟩ 0 (by norm_num)
      simp only [sub_zero, one_smul] at this
      rw [this, coe_holeQuot (hGm h1)])
  classical
  let L' : ℂ × ℝ → E3 := fun p => if hp : p ∈ D then L ⟨p, hp⟩ else 0
  have hL' : ∀ (p) (hp : p ∈ D), L' p = L ⟨p, hp⟩ := fun p hp => dif_pos hp
  have hmem : MapsTo L' D holeFree := fun p hp => sideQuot_mem_holeFreeTorus.1 (by
    rw [hL' p hp, hLe]; exact (e p).2)
  have hc : ContinuousOn L' D := continuousOn_iff_continuous_domRestrict.2
    (hL.congr fun p => (hL' p p.2).symm)
  have heq : ∀ p ∈ D, holeQuot (L' p) = e p := fun p hp => Subtype.ext (by
    rw [coe_holeQuot (hmem hp), hL' p hp, hLe])
  refine ⟨L', hc, hmem, heq, fun θ hθ r hr s hs => ?_⟩
  refine eqOn_of_sideQuot_eq (s := A) ?_ (f := fun q => L' ((1 - q.2.1) • q.1, q.2.2))
    (hc.comp (by fun_prop) hrim) hG (fun q hq => ?_) h1 ?_ (x := (θ, r, s))
    ⟨mem_sphere_zero_iff_norm.2 hθ, hr, hs⟩
  · exact (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) _ _).prod
      (isPreconnected_Icc.prod isPreconnected_Icc)
  · rw [← coe_holeQuot (hmem (hrim hq)), heq _ (hrim hq),
      hGe _ (mem_sphere_zero_iff_norm.1 hq.1) _ hq.2.1 _ hq.2.2, coe_holeQuot (hGm hq)]
  · simp only [sub_zero, one_smul]
    rw [hL' _ hbase, hL0]

end Canon.Smoothing

end
