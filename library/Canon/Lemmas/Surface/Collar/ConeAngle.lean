/-
The angle in the cone of a plane tree.
-/
import Canon.Lemmas.Surface.Collar.TreeCone
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Angles in the cone

For a level `H` above a height the top line of the cone is the line itself.  The rays from the
apex carry it to every level, and `Surface.Collar.rayAngle` is the point of the top line on the
ray of a point of the cone.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.Collar.rayAngle`, `Surface.Collar.angle`: the angles of a point of the cone and of a
  point above the graph.
* `Surface.Collar.IsHeight.angle_shift`: moving the line moves the angles.
-/

noncomputable section

open Set Function Filter
open scoped Topology

namespace Surface.Collar

variable {W H : ℝ} {δ : ℝ → ℝ}

/-- The point of the top line on the ray of the point `(x, s)` of the cone. -/
def rayAngle (δ : ℝ → ℝ) (H x s : ℝ) : ℝ :=
  invFun (fun u => coneX δ u H) (H * x / s)

/-- The angle of the point `u` at the level `s`. -/
def angle (δ : ℝ → ℝ) (H u s : ℝ) : ℝ :=
  rayAngle δ H (coneX δ u s) s

namespace IsHeight

theorem translate (h : IsHeight W δ) (a : ℝ) : IsHeight W fun v => δ (v + a) where
  pos := h.pos
  continuous := h.continuous.comp (continuous_id.add continuous_const)
  periodic v := by
    show δ (v + W + a) = δ (v + a)
    rw [add_right_comm]
    exact h.periodic _
  nonneg _ := h.nonneg _
  exists_zero := by
    obtain ⟨z, hz⟩ := h.exists_zero
    exact ⟨z - a, by simpa using hz⟩

theorem rightEnd_translate (h : IsHeight W δ) (a u : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    rightEnd (fun v => δ (v + a)) u σ = rightEnd δ (u + a) σ - a := by
  obtain ⟨h1, h2, -⟩ := (h.translate a).rightEnd_mem u hσ
  obtain ⟨g1, g2, -⟩ := h.rightEnd_mem (u + a) hσ
  refine le_antisymm (rightEnd_le (by linarith) ?_) ?_
  · show δ (_ - a + a) ≤ σ
    rwa [sub_add_cancel]
  · linarith [rightEnd_le (δ := δ) (u := u + a) (σ := σ)
      (v := rightEnd (fun v => δ (v + a)) u σ + a) (by linarith) h2]

theorem levelMid_translate (h : IsHeight W δ) (a u : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    levelMid (fun v => δ (v + a)) u σ = levelMid δ (u + a) σ - a := by
  have := h.reflect.rightEnd_translate (-a) (-u) hσ
  simp only [neg_add_rev, neg_neg] at this
  simp only [levelMid, leftEnd, h.rightEnd_translate a u hσ]
  rw [show (fun v => δ (-v + a)) = fun v => δ (a + -v) by simp [add_comm], this,
    neg_add_rev]
  ring_nf

theorem coneX_translate (h : IsHeight W δ) (a u : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    coneX (fun v => δ (v + a)) u s = coneX δ (u + a) s - a * s := by
  rw [coneX, coneX, max_eq_left hs, intervalIntegral.integral_congr
    (g := fun σ => levelMid δ (u + a) σ - a) fun σ hσ => h.levelMid_translate a u
      (by rw [uIcc_of_le hs] at hσ; exact hσ.1),
    intervalIntegral.integral_sub (h.intervalIntegrable_levelMid (u + a) le_rfl hs)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
  ring

variable (h : IsHeight W δ) (hH : ∀ u, δ u < H)

include h hH

theorem top_pos : 0 < H :=
  (h.nonneg 0).trans_lt (hH 0)

theorem strictMono_top : StrictMono fun u => coneX δ u H :=
  fun u _ huv => h.coneX_lt huv (left_mem_Icc.2 huv.le) (hH u)

theorem surjective_top : Surjective fun u => coneX δ u H := fun x => by
  obtain ⟨u, -, hu⟩ := h.exists_coneX_eq (h.top_pos hH) x
  exact ⟨u, hu⟩

theorem coneX_rayAngle (x s : ℝ) : coneX δ (rayAngle δ H x s) H = H * x / s :=
  rightInverse_invFun (h.surjective_top hH) _

theorem rayAngle_eq {x s θ : ℝ} (hθ : coneX δ θ H = H * x / s) : rayAngle δ H x s = θ :=
  (h.strictMono_top hH).injective ((h.coneX_rayAngle hH x s).trans hθ.symm)

theorem rayAngle_inj {x y s : ℝ} (hs : s ≠ 0) (e : rayAngle δ H x s = rayAngle δ H y s) :
    x = y := by
  have := (h.coneX_rayAngle hH x s).symm.trans ((congrArg (coneX δ · H) e).trans
    (h.coneX_rayAngle hH y s))
  rwa [div_left_inj' hs, mul_right_inj' (h.top_pos hH).ne'] at this

theorem rayAngle_top (θ : ℝ) : rayAngle δ H (coneX δ θ H) H = θ :=
  h.rayAngle_eq hH (by field_simp [(h.top_pos hH).ne'])

theorem continuousOn_rayAngle :
    ContinuousOn (fun p : ℝ × ℝ => rayAngle δ H p.1 p.2) {p | p.2 ≠ 0} := by
  have e : invFun (fun u => coneX δ u H) =
      ((h.strictMono_top hH).orderIsoOfSurjective _ (h.surjective_top hH)).symm :=
    funext fun x => (h.strictMono_top hH).injective
      ((rightInverse_invFun (h.surjective_top hH) x).trans
        (((h.strictMono_top hH).orderIsoOfSurjective _
          (h.surjective_top hH)).apply_symm_apply x).symm)
  have hc : Continuous (invFun fun u => coneX δ u H) := e ▸ OrderIso.continuous _
  exact hc.comp_continuousOn (f := fun p : ℝ × ℝ => H * p.1 / p.2)
    ((continuous_const.mul continuous_fst).continuousOn.div continuous_snd.continuousOn
      fun _ hp => hp)

theorem angle_top (u : ℝ) : angle δ H u H = u :=
  h.rayAngle_top hH u

theorem angle_eq_iff {u v s : ℝ} (hs : s ≠ 0) :
    angle δ H u s = angle δ H v s ↔ coneX δ u s = coneX δ v s :=
  ⟨fun e => h.rayAngle_inj hH hs e, fun e => by rw [angle, angle, e]⟩

theorem exists_angle_eq {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    ∃ u, δ u ≤ s ∧ angle δ H u s = θ := by
  obtain ⟨u, hu, e⟩ := h.exists_coneX_eq hs (coneX δ θ H * s / H)
  exact ⟨u, hu, h.rayAngle_eq hH (by rw [e]; field_simp [(h.top_pos hH).ne'])⟩

theorem continuousOn_angle :
    ContinuousOn (fun p : ℝ × ℝ => angle δ H p.1 p.2) {p | p.2 ≠ 0} :=
  (h.continuousOn_rayAngle hH).comp (f := fun p : ℝ × ℝ => (coneX δ p.1 p.2, p.2))
    (h.continuous_coneX.prodMk continuous_snd).continuousOn fun _ hp => hp

theorem rayAngle_translate (a x : ℝ) {s : ℝ} (hs : 0 < s) :
    rayAngle (fun v => δ (v + a)) H (x - a * s) s = rayAngle δ H x s - a :=
  (h.translate a).rayAngle_eq (fun _ => hH _) (by
    rw [h.coneX_translate a _ (h.top_pos hH).le, sub_add_cancel, h.coneX_rayAngle hH]
    field_simp)

/-- Moving the line moves the angles. -/
theorem angle_shift (a u : ℝ) {s : ℝ} (hs : 0 < s) :
    angle (fun v => δ (v + a)) H u s = angle δ H (u + a) s - a := by
  rw [angle, h.coneX_translate a u hs.le, h.rayAngle_translate hH a _ hs]
  rfl

end IsHeight

end Surface.Collar

end
