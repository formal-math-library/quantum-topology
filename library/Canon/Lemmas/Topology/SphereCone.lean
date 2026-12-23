/-
The radial extension of maps of the unit sphere to the closed unit ball.
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Analysis.Normed.Group.Continuity

/-!
# Radial extension from the sphere to the ball

A self-map `k` of the unit sphere of a real normed space extends radially to the whole space:
the origin is fixed and a nonzero vector `x` goes to `‖x‖ • k (x / ‖x‖)`.

* `Homeomorph.SphereCone.cone k`: the radial extension; it preserves the norm, restricts to `k`
  on the unit sphere, and is compatible with composition and with the identity.
* `Homeomorph.SphereCone.continuous_cone_family`: the radial extensions of a continuous family
  of self-maps of the sphere form a continuous family.
* `Homeomorph.SphereCone.coneHomeomorph k`: the radial extension of a homeomorphism of the unit
  sphere, as a homeomorphism of the closed unit ball.
-/

open Metric

namespace Homeomorph

namespace SphereCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The unit vector in the direction of a nonzero vector, as a point of the unit sphere. -/
noncomputable def dir (x : E) (hx : x ≠ 0) : sphere (0 : E) 1 :=
  ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]⟩

/-- The radial extension of a self-map `k` of the unit sphere to the whole space: the origin is
fixed and a nonzero `x` goes to `‖x‖ • k (x / ‖x‖)`. -/
noncomputable def cone (k : sphere (0 : E) 1 → sphere (0 : E) 1) (x : E) : E :=
  open Classical in if h : x = 0 then 0 else ‖x‖ • (k (dir x h) : E)

/-- The radial extension fixes the origin. -/
theorem cone_zero (k : sphere (0 : E) 1 → sphere (0 : E) 1) : cone k 0 = 0 :=
  dif_pos rfl

/-- The radial extension sends a nonzero `x` to `‖x‖` times the image of its direction. -/
theorem cone_of_ne_zero (k : sphere (0 : E) 1 → sphere (0 : E) 1) {x : E} (hx : x ≠ 0) :
    cone k x = ‖x‖ • (k (dir x hx) : E) :=
  dif_neg hx

/-- The radial extension preserves the norm. -/
theorem norm_cone (k : sphere (0 : E) 1 → sphere (0 : E) 1) (x : E) : ‖cone k x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · rw [hx, cone_zero]
  · rw [cone_of_ne_zero k hx, norm_smul, norm_norm, mem_sphere_zero_iff_norm.1 (k _).2, mul_one]

/-- On the unit sphere the radial extension of `k` is `k`. -/
theorem cone_of_norm_eq_one (k : sphere (0 : E) 1 → sphere (0 : E) 1) {x : E} (hx : ‖x‖ = 1) :
    cone k x = k ⟨x, mem_sphere_zero_iff_norm.2 hx⟩ := by
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx
  have h1 : ∀ v : E, ‖x‖ • v = v := fun v => by rw [hx, one_smul]
  have hd : dir x hx0 = ⟨x, mem_sphere_zero_iff_norm.2 hx⟩ := Subtype.ext (by simp [dir, hx])
  rw [cone_of_ne_zero k hx0, h1, hd]

/-- The radial extension of the identity is the identity. -/
theorem cone_id (x : E) : cone (id : sphere (0 : E) 1 → sphere (0 : E) 1) x = x := by
  by_cases hx : x = 0
  · rw [hx, cone_zero]
  · rw [cone_of_ne_zero _ hx]
    simp [dir, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx)]

/-- Radial extension is compatible with composition. -/
theorem cone_cone (k k' : sphere (0 : E) 1 → sphere (0 : E) 1) (x : E) :
    cone k (cone k' x) = cone (k ∘ k') x := by
  by_cases hx : x = 0
  · rw [hx, cone_zero, cone_zero, cone_zero]
  · have hy : cone k' x ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_cone]
      exact norm_ne_zero_iff.2 hx
    have hd : dir (cone k' x) hy = k' (dir x hx) := by
      apply Subtype.ext
      change ‖cone k' x‖⁻¹ • cone k' x = _
      rw [norm_cone, cone_of_ne_zero k' hx, smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx),
        one_smul]
    rw [cone_of_ne_zero k hy, hd, norm_cone, cone_of_ne_zero _ hx]
    rfl

/-- The radial extensions of a continuous family of self-maps of the unit sphere form a
continuous family. -/
theorem continuous_cone_family {T : Type*} [TopologicalSpace T]
    {Φ : T × sphere (0 : E) 1 → sphere (0 : E) 1} (hΦ : Continuous Φ) :
    Continuous fun p : T × E => cone (fun u => Φ (p.1, u)) p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, x⟩
  by_cases hx : x = 0
  · subst hx
    rw [ContinuousAt, cone_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_cone]
    have h : Continuous fun p : T × E => ‖p.2‖ := continuous_snd.norm
    simpa using h.tendsto (t, 0)
  · have hU : IsOpen {p : T × E | p.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
    refine ContinuousOn.continuousAt ?_ (hU.mem_nhds hx)
    rw [continuousOn_iff_continuous_domRestrict]
    have h : ({p : T × E | p.2 ≠ 0}).domRestrict
        (fun p : T × E => cone (fun u => Φ (p.1, u)) p.2) =
        fun p => ‖p.1.2‖ • (Φ (p.1.1, dir p.1.2 p.2) : E) := by
      funext p
      change cone (fun u => Φ (p.1.1, u)) p.1.2 = _
      exact cone_of_ne_zero _ p.2
    rw [h]
    have hdir : Continuous fun p : {p : T × E | p.2 ≠ 0} => dir p.1.2 p.2 := by
      refine continuous_induced_rng.2 ?_
      change Continuous fun p : {p : T × E | p.2 ≠ 0} => ‖p.1.2‖⁻¹ • p.1.2
      exact (Continuous.inv₀ continuous_subtype_val.snd.norm
        fun p => norm_ne_zero_iff.2 p.2).smul continuous_subtype_val.snd
    exact continuous_subtype_val.snd.norm.smul
      (continuous_subtype_val.comp (hΦ.comp (continuous_subtype_val.fst.prodMk hdir)))

/-- The radial extension of a continuous self-map of the unit sphere is continuous. -/
theorem continuous_cone {k : sphere (0 : E) 1 → sphere (0 : E) 1} (hk : Continuous k) :
    Continuous (cone k) := by
  have h := continuous_cone_family (T := Unit) (Φ := fun p => k p.2) (hk.comp continuous_snd)
  exact h.comp (Continuous.prodMk (continuous_const (y := ())) continuous_id)

/-- The radial extension maps the closed unit ball into itself. -/
theorem cone_mem_closedBall (k : sphere (0 : E) 1 → sphere (0 : E) 1) {x : E}
    (hx : x ∈ closedBall (0 : E) 1) : cone k x ∈ closedBall (0 : E) 1 := by
  rw [mem_closedBall_zero_iff, norm_cone]
  exact mem_closedBall_zero_iff.1 hx

/-- The radial extension of a homeomorphism of the unit sphere, as a homeomorphism of the closed
unit ball. -/
noncomputable def coneHomeomorph (k : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) :
    closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1 where
  toFun x := ⟨cone k x, cone_mem_closedBall k x.2⟩
  invFun x := ⟨cone k.symm x, cone_mem_closedBall k.symm x.2⟩
  left_inv x := by
    apply Subtype.ext
    change cone k.symm (cone k x) = x
    rw [cone_cone, k.symm_comp_self, cone_id]
  right_inv x := by
    apply Subtype.ext
    change cone k (cone k.symm x) = x
    rw [cone_cone, k.self_comp_symm, cone_id]
  continuous_toFun :=
    ((continuous_cone k.continuous).comp continuous_subtype_val).subtype_mk
      fun x => cone_mem_closedBall k x.2
  continuous_invFun :=
    ((continuous_cone k.symm.continuous).comp continuous_subtype_val).subtype_mk
      fun x => cone_mem_closedBall k.symm x.2

/-- The homeomorphism `coneHomeomorph k` of the unit ball is the radial extension of `k`. -/
theorem coneHomeomorph_apply (k : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1)
    (x : closedBall (0 : E) 1) : (coneHomeomorph k x : E) = cone k x := rfl

end SphereCone

end Homeomorph
