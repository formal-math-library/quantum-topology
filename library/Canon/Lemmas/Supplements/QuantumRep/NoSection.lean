/-
The circle bundle over the moduli space has no continuous section.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HolomorphicFrame
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.ParallelMap
import Canon.Lemmas.FurtherNotions.PrequantumIntegrality.Integrality
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# The circle bundle over the moduli space has no continuous section

A sphere in the base of a circle bundle with connection has a lift that turns over the last of its
closed curves as often as the area of the sphere says.  The angle between the lift and a continuous
section does not turn over the first curve, so it turns over none: if there is a section, all
spheres have area zero.  The moduli space of flat connections has spheres of other areas.

## Main results

* `Supplements.eq_zero_of_winding`: maps of a square to the circle that close up do not wind.
* `Supplements.not_exists_section`: the circle bundle has no continuous section.
-/

open FurtherTheory.Faithful FlatConnection Metric QuantumRep.SUn Set
open scoped Manifold Real

noncomputable section

namespace Supplements

/-- **Closed curves in the circle that are deformed to a constant one do not wind.** -/
theorem eq_zero_of_winding {u : ℝ × ℝ → Circle} {a : ℝ}
    (hu : ContinuousOn u (Icc 0 1 ×ˢ Icc 0 1)) (h0 : ∀ t ∈ Icc (0 : ℝ) 1, u (0, t) = u (0, 0))
    (hp : ∀ s ∈ Icc (0 : ℝ) 1, u (s, 1) = u (s, 0))
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, u (1, t) = Circle.exp (a * t) * u (1, 0)) : a = 0 := by
  let r : ℝ → ℝ := fun t => projIcc 0 1 zero_le_one t
  have hr : Continuous r := continuous_subtype_val.comp continuous_projIcc
  have hr' : ∀ t, r t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc 0 1 zero_le_one t).2
  have r0 : r 0 = 0 := by simp [r]
  have r1 : r 1 = 1 := by simp [r]
  let f : C(ℝ × ℝ, Circle) := ⟨fun y => u (r y.1, r y.2), hu.comp_continuous
    ((hr.comp continuous_fst).prodMk (hr.comp continuous_snd)) fun y => ⟨hr' _, hr' _⟩⟩
  obtain ⟨x, hx⟩ := Circle.exp_surjective (f (0, 0))
  obtain ⟨U, ⟨-, hU⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f (0, 0) x hx
  have hU' : ∀ s t, Circle.exp (U (s, t)) = u (r s, r t) := fun s t => congrFun hU (s, t)
  have key : ∀ {v w : ℝ → ℝ}, Continuous v → Continuous w →
      (∀ t, Circle.exp (v t) = Circle.exp (w t)) → v 0 = w 0 → v 1 = w 1 := fun hv hw h h' =>
    congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq hv hw (funext h) 0 h') 1
  have k0 : U (0, 1) = U (0, 0) := key (v := fun t => U (0, t)) (w := fun _ => U (0, 0))
    (by fun_prop) continuous_const (fun t => by rw [hU', hU', r0, h0 _ (hr' t)]) rfl
  have k1 : U (1, 1) = U (1, 0) := key (v := fun s => U (s, 1)) (w := fun s => U (s, 0))
    (by fun_prop) (by fun_prop) (fun s => by rw [hU', hU', r0, r1, hp _ (hr' s)]) k0
  have k2 : U (1, 1) = a * r 1 + U (1, 0) := key (v := fun t => U (1, t))
    (w := fun t => a * r t + U (1, 0)) (by fun_prop) (by fun_prop)
    (fun t => by rw [Circle.exp_add, hU', hU', r0, r1, h1 _ (hr' t)]) (by simp [r0])
  rw [k1, r1, mul_one] at k2
  linarith

variable {g n : ℕ} {d : ZMod n}

attribute [local instance] irrAction

/-- **The circle bundle over the moduli space has no continuous section**, so it is not a
product. -/
theorem not_exists_section (Q : QuantumModuli g n d) (hn : 2 ≤ n) (hd : 3 ≤ g ∨ n.Coprime d.val)
    {s : irreducibleModuli g n d → Q.CircleBundle} (hs : Continuous s)
    (hπ : ∀ m, Q.proj (s m).1 = m) : False := by
  let := Q.charted
  have := Q.isManifold
  have : NeZero n := ⟨by omega⟩
  have hΩ : IsAtiyahBottForm (2 * ampleMultiple n d) Q.symplecticForm := Q.symplecticForm_eq
  obtain ⟨f, hf⟩ := exists_isSphere Q.smooth_iff hΩ Q.two_le_genus hn (e := -d.val + -1 * n)
    (by simp) (hd.imp_right fun hd =>
      ((Nat.isCoprime_iff_coprime.2 hd.symm).neg_left).add_mul_right_left _)
  have hsurj : Function.Surjective fun p : Q.CircleBundle =>
      (⟨Q.proj p.1, p.2⟩ : irreducibleModuli g n d) := fun m => ⟨s m, Subtype.ext (hπ m)⟩
  obtain ⟨τ, hτc, hτ, k0, kp, k1⟩ := hf.exists_lift (P := Q.CircleBundle)
    (isCircleConnection Q.toPrequantumModuli) (by simp) hsurj Q.curvature
  have hI : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → t ∈ ball (0 : ℝ) 2 := fun ht => by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hI' : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ ball (0 : ℝ × ℝ) 2 := fun y hy =>
    ball_prod_same (0 : ℝ) (0 : ℝ) 2 ▸ ⟨hI hy.1, hI hy.2⟩
  have hfib : ∀ y ∈ ball (0 : ℝ × ℝ) 2, Q.proj (s (f y)).1 = Q.proj (τ y).1 := fun y hy =>
    (hπ _).trans (congrArg Subtype.val (hτ y hy)).symm
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have ha := eq_zero_of_winding (u := fun y => circlePhase (s (f y)).1 (τ y).1)
    (ContinuousOn.circlePhase Q.proj_eq_iff Q.free (continuous_subtype_val.comp_continuousOn
      (hs.comp_continuousOn hf.contMDiff.continuous.continuousOn))
      (continuous_subtype_val.comp_continuousOn (hτc.mono hI')) fun y hy => hfib y (hI' hy))
    (fun t ht => by simp only [hf.first_eq t, k0 t (hI ht)])
    (fun t ht => by simp only [hf.closed t, kp t (hI ht)])
    (fun t ht => circle_eq_of_smul_eq Q.free (p := (s (f (1, 0))).1) (by
      have e1 := circlePhase_smul ((Q.proj_eq_iff _ _).1 (hfib (1, t) (hI' ⟨by simp, ht⟩)))
      have e0 := circlePhase_smul ((Q.proj_eq_iff _ _).1 (hfib (1, 0) (hI' ⟨by simp, i0⟩)))
      rw [mul_smul, e0]
      simp only [hf.last_eq t] at e1 ⊢
      exact e1.trans (congrArg Subtype.val (k1 t (hI ht)))))
  have hn' : (n : ℝ) ≠ 0 := NeZero.ne _
  have h0 : (ampleMultiple n d : ℝ) ≠ 0 := by
    have h1 : 0 < ampleMultiple n d := Nat.div_pos (Nat.gcd_le_left _ (NeZero.pos n))
      (Nat.gcd_pos_of_pos_left _ (NeZero.pos n))
    positivity
  have he : ((-d.val + -1 * n : ℤ) : ℝ) ≠ 0 := by
    have h1 : (-d.val + -1 * n : ℤ) ≠ 0 := by omega
    exact_mod_cast h1
  field_simp at ha
  rw [mul_zero] at ha
  exact mul_ne_zero (by positivity) he ha

end Supplements
