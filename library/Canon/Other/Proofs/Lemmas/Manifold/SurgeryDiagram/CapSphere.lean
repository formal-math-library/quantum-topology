import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.ModelFlow
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.Surface
import Canon.Other.Proofs.Manifold.SphereOrientation

/-!
# The cap is a sphere

The plane closed up by the cap is star-shaped about `(0, 0, 1)`: on each ray from there the
function passes zero once.

## Main definitions

* `Canon.SurgeryDiagram.capSphere`, `Canon.SurgeryDiagram.capSphereHomeomorph`.
-/

noncomputable section

open Set Filter Metric Real
open scoped ContDiff Topology RealInnerProductSpace

namespace Canon.SurgeryDiagram

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The plane closed up by the cap. -/
def capSphere : Set (EuclideanSpace ℝ (Fin 3)) := {p | capHeight (‖p‖ ^ 2) = p 2}

/-- The centre of the rays. -/
def capCentre : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1

/-- The excess of the cap over the height along a ray. -/
def capExcess (v : EuclideanSpace ℝ (Fin 3)) (r : ℝ) : ℝ :=
  capHeight (‖capCentre + r • v‖ ^ 2) - (capCentre + r • v) 2

theorem capExcess_zero (v : E3) : capExcess v 0 = -1 := by
  simp [capExcess, capCentre, capHeight_eq_zero]

/-- At a zero on a ray the excess grows. -/
theorem exists_hasDerivAt_capExcess (v : E3) (r : ℝ) :
    ∃ d, HasDerivAt (capExcess v) d r ∧ (capExcess v r = 0 → 0 < r * d) := by
  set p := capCentre + r • v with hp
  obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_capHeight (‖p‖ ^ 2)
  have hγ : HasDerivAt (fun r : ℝ => capCentre + r • v) v r :=
    (((hasDerivAt_id r).smul_const v).const_add capCentre).congr_deriv (one_smul _ _)
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt r hγ
  refine ⟨d * (2 * ⟪p, v⟫) - v 2, ?_, fun h0 => ?_⟩
  · exact ((hd.comp_of_eq r hγ.norm_sq (by rw [hp])).sub h2 : HasDerivAt
      (capExcess v) _ r).congr_deriv
      (by simp [hp])
  have hz : capHeight (‖p‖ ^ 2) = p 2 := sub_eq_zero.1 h0
  have hv : r * v 2 = p 2 - 1 := by simp [hp, capCentre]
  have hi : r * ⟪p, v⟫ = ‖p‖ ^ 2 - p 2 := by
    rw [← real_inner_smul_right, show r • v = p - capCentre by rw [hp, add_sub_cancel_left],
      inner_sub_right, real_inner_self_eq_norm_sq, capCentre, EuclideanSpace.inner_single_right]
    simp
  rw [show r * (d * (2 * ⟪p, v⟫) - v 2) = 2 * d * (r * ⟪p, v⟫) - r * v 2 by ring, hi, hv]
  rcases le_or_gt (‖p‖ ^ 2) 2 with h | h
  · have h00 : d = 0 := IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall fun u => by
      rw [capHeight_eq_zero h]; exact capHeight_nonneg u) hd
    rw [capHeight_eq_zero h] at hz
    rw [h00, ← hz]
    norm_num
  · have hS := smoothTransition.nonneg (‖p‖ ^ 2 - 2)
    have hle : p 2 ≤ ‖p‖ := (le_abs_self _).trans (PiLp.norm_apply_le p 2)
    rw [capHeight] at hz
    have hpos : 0 ≤ ‖p‖ ^ 2 - p 2 := by nlinarith [norm_nonneg p]
    nlinarith [mul_le_mul_of_nonneg_right (hd' h) hpos,
      mul_nonneg hS (sq_nonneg (‖p‖ - 1)), mul_nonneg hS (sub_nonneg.2 hle)]

theorem capExcess_five_pos {v : E3} (hv : ‖v‖ = 1) : 0 < capExcess v 5 := by
  set p := capCentre + (5 : ℝ) • v with hp
  have h1 : 4 ≤ ‖p‖ := by
    have := norm_sub_le p capCentre
    have h5 : ‖p - capCentre‖ = 5 := by simp [hp, norm_smul, hv]
    have h1 : ‖capCentre‖ = 1 := by simp [capCentre]
    linarith
  have h2 : p 2 ≤ ‖p‖ := (le_abs_self _).trans (PiLp.norm_apply_le p 2)
  have h3 := le_capHeight (‖p‖ ^ 2)
  show 0 < capHeight (‖p‖ ^ 2) - p 2
  nlinarith

/-- On a ray there is one zero. -/
theorem capExcess_unique {v : E3} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (h : capExcess v r = 0)
    (h' : capExcess v r' = 0) : r = r' := by
  choose d hd hd' using exists_hasDerivAt_capExcess v
  have key : ∀ a b : ℝ, 0 < a → capExcess v a = 0 → a < b → capExcess v b ≠ 0 :=
    fun a b ha h0 hab => by
      have := pos_of_hasDerivAt_pos_of_zero (g := fun s => capExcess v (exp s))
        (g' := fun s => d (exp s) * exp s)
        (fun s => (hd (exp s)).comp s (Real.hasDerivAt_exp s))
        (fun s hs => by rw [mul_comm]; exact hd' _ hs)
        (s := log a) (t := log b) (by simp [exp_log ha, h0]) (log_lt_log ha hab)
      rw [exp_log (ha.trans hab)] at this
      exact this.ne'
  rcases lt_trichotomy r r' with hlt | e | hlt
  · exact absurd h' (key r r' hr h hlt)
  · exact e
  · exact absurd h (key r' r hr' h' hlt)

theorem sub_capCentre_ne_zero (p : capSphere) : (p : E3) - capCentre ≠ 0 :=
  sub_ne_zero.2 fun e => by
    have := p.2
    rw [e] at this
    simp [capSphere, capCentre, capHeight_eq_zero] at this

/-- A point of the cap seen from the centre. -/
def capProject (p : capSphere) : UnitSphere 2 :=
  ⟨‖(p : E3) - capCentre‖⁻¹ • ((p : E3) - capCentre), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_capCentre_ne_zero p))]⟩

theorem continuous_capProject : Continuous capProject :=
  have h : Continuous fun p : capSphere => (p : E3) - capCentre :=
    continuous_subtype_val.sub continuous_const
  ((h.norm.inv₀ fun p => norm_ne_zero_iff.2 (sub_capCentre_ne_zero p)).smul h).subtype_mk _

theorem capExcess_sub (p : capSphere) :
    capExcess (capProject p).1 ‖(p : E3) - capCentre‖ = 0 := by
  have h := p.2
  simp only [capSphere, mem_ofPred_eq] at h
  rw [capExcess, capProject, smul_inv_smul₀ (norm_ne_zero_iff.2 (sub_capCentre_ne_zero p)),
    add_sub_cancel, h, sub_self]

theorem bijective_capProject : Function.Bijective capProject := by
  refine ⟨fun p q e => ?_, fun v => ?_⟩
  · have hp := norm_pos_iff.2 (sub_capCentre_ne_zero p)
    have hq := norm_pos_iff.2 (sub_capCentre_ne_zero q)
    have hr := capExcess_unique hp hq (capExcess_sub p) (e ▸ capExcess_sub q)
    have e' := congrArg Subtype.val e
    simp only [capProject, ← hr] at e'
    exact Subtype.ext (sub_left_inj.1 (smul_right_injective E3 (inv_ne_zero hp.ne') e'))
  · have hv : ‖(v : E3)‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
    choose d hd _ using exists_hasDerivAt_capExcess v.1
    obtain ⟨r, hr, h0⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 5)
      (fun r _ => (hd r).continuousAt.continuousWithinAt)
      (show (0 : ℝ) ∈ Ioo (capExcess v.1 0) (capExcess v.1 5) from
        ⟨by rw [capExcess_zero]; norm_num, capExcess_five_pos hv⟩)
    refine ⟨⟨capCentre + r • v.1, sub_eq_zero.1 h0⟩, Subtype.ext ?_⟩
    simp [capProject, norm_smul, hv, abs_of_pos hr.1, hr.1.ne']

/-- The cap is compact. -/
instance compactSpace_capSphere : CompactSpace capSphere := by
  refine isCompact_iff_compactSpace.1 ((isCompact_closedBall (0 : E3) 3).of_isClosed_subset
    (isClosed_eq (contDiff_capHeight.continuous.comp (by fun_prop)) (by fun_prop)) fun p hp => ?_)
  simp only [capSphere, mem_ofPred_eq] at hp
  rw [mem_closedBall_zero_iff]
  have := le_capHeight (‖p‖ ^ 2)
  have := (le_abs_self _).trans (PiLp.norm_apply_le p 2)
  nlinarith [norm_nonneg p]

/-- The cap is homeomorphic to the sphere. -/
def capSphereHomeomorph : capSphere ≃ₜ UnitSphere 2 :=
  continuous_capProject.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bijective_capProject)

end Canon.SurgeryDiagram
