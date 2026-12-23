/-
The sign of the Jacobian of a homeomorphism which is smooth off one point.
-/
import Canon.Lemmas.Schoenflies.Smooth.Sphere
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# Orientation of a homeomorphism smooth off one point

Let `H` be a homeomorphism of a real normed space `E` of finite dimension at least two which is
smooth off the origin and whose inverse is smooth off `H 0`.  Its Jacobian determinant vanishes
nowhere off the origin and the punctured space is connected, so the determinant has one sign
there.  The inversion in a unit sphere has negative determinant at every point and a reflection
in a hyperplane has determinant `-1`; so a homeomorphism which agrees near the unit sphere with
`W ∘ inversion`, where `W` has positive determinant, becomes one of positive determinant with
the same image of the unit sphere when it is composed with a reflection.

* `Schoenflies.det_fderiv_pos_of_pos`: the determinant is positive off the origin as soon as it
  is positive at one point.
* `Schoenflies.det_fderiv_pos_of_shell`: the same when the homeomorphism agrees near the unit
  sphere with a map of positive determinant.
* `Schoenflies.det_fderiv_unitInversion_neg`: the inversion reverses the orientation.
* `Schoenflies.exists_reflection`: a linear isometry of determinant `-1`.
* `Schoenflies.exists_homeomorph_det_pos_of_inversion`: the corrected homeomorphism.
-/

open Set Metric Topology Filter
open scoped ContDiff

namespace Schoenflies

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Chain rule for a homeomorphism that is smooth at `z` with inverse smooth at the image of
`z`: the Jacobian determinants of the inverse and of the map multiply to one. -/
theorem det_fderiv_symm_mul_det_fderiv (H : E ≃ₜ E) {z : E} (hs : ContDiffAt ℝ ∞ H z)
    (hs' : ContDiffAt ℝ ∞ H.symm (H z)) :
    (fderiv ℝ H.symm (H z)).det * (fderiv ℝ H z).det = 1 := by
  have h1 : HasFDerivAt H (fderiv ℝ H z) z := (hs.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt H.symm (fderiv ℝ H.symm (H z)) (H z) :=
    (hs'.differentiableAt (by simp)).hasFDerivAt
  have h3 : HasFDerivAt (H.symm ∘ H) ((fderiv ℝ H.symm (H z)).comp (fderiv ℝ H z)) z :=
    h2.comp z h1
  have h4 : (H.symm ∘ H : E → E) = id := funext fun x => H.symm_apply_apply x
  rw [h4] at h3
  have h5 : (fderiv ℝ H.symm (H z)).comp (fderiv ℝ H z) = ContinuousLinearMap.id ℝ E :=
    h3.unique (hasFDerivAt_id z)
  show LinearMap.det ((fderiv ℝ H.symm (H z) : E →L[ℝ] E) : E →ₗ[ℝ] E) *
    LinearMap.det ((fderiv ℝ H z : E →L[ℝ] E) : E →ₗ[ℝ] E) = 1
  rw [← LinearMap.det_comp, ← ContinuousLinearMap.toLinearMap_comp, h5,
    ContinuousLinearMap.coe_id, LinearMap.det_id]

/-- The Jacobian determinant of a homeomorphism that is smooth at `z` with inverse smooth at
the image of `z` does not vanish at `z`. -/
theorem det_fderiv_ne_zero (H : E ≃ₜ E) {z : E} (hs : ContDiffAt ℝ ∞ H z)
    (hs' : ContDiffAt ℝ ∞ H.symm (H z)) : (fderiv ℝ H z).det ≠ 0 :=
  right_ne_zero_of_mul_eq_one (det_fderiv_symm_mul_det_fderiv H hs hs')

/-- **The Jacobian has one sign.**  A homeomorphism `H` of a space of finite dimension at least
two, smooth off the origin and with inverse smooth off `H 0`, has positive Jacobian determinant
at every point other than the origin as soon as it has positive determinant at one such
point. -/
theorem det_fderiv_pos_of_pos [FiniteDimensional ℝ E] (h : 1 < Module.rank ℝ E) (H : E ≃ₜ E)
    (hs : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ H z) (hs' : ∀ y, y ≠ H 0 → ContDiffAt ℝ ∞ H.symm y)
    {z₁ : E} (hz₁ : z₁ ≠ 0) (hpos : 0 < (fderiv ℝ H z₁).det) :
    ∀ z, z ≠ 0 → 0 < (fderiv ℝ H z).det := by
  intro z hz
  have hne : ∀ w, w ≠ 0 → (fderiv ℝ H w).det ≠ 0 := fun w hw =>
    det_fderiv_ne_zero H (hs w hw) (hs' _ fun hw' => hw (H.injective hw'))
  have hcont : ContinuousOn (fun w => (fderiv ℝ H w).det) ({0}ᶜ : Set E) := fun w hw =>
    (ContinuousLinearMap.continuous_det.continuousAt.comp
      ((hs w hw).continuousAt_fderiv (by simp))).continuousWithinAt
  by_contra hneg
  have hle : (fderiv ℝ H z).det ≤ 0 := not_lt.1 hneg
  obtain ⟨w, hw, hw0⟩ := (isConnected_compl_singleton_of_one_lt_rank h (0 : E)).isPreconnected
    |>.intermediate_value (a := z) (b := z₁) hz hz₁ hcont ⟨hle, hpos.le⟩
  exact hne w hw hw0

/-- The Jacobian determinant of a homeomorphism smooth off the origin is positive off the
origin if the homeomorphism agrees near one point other than the origin with a map of
positive determinant there. -/
theorem det_fderiv_pos_of_eventuallyEq [FiniteDimensional ℝ E] (h : 1 < Module.rank ℝ E)
    (H : E ≃ₜ E) (hs : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ H z)
    (hs' : ∀ y, y ≠ H 0 → ContDiffAt ℝ ∞ H.symm y) {W : E → E} {z₁ : E} (hz₁ : z₁ ≠ 0)
    (hW : ∀ᶠ z in 𝓝 z₁, H z = W z) (hpos : 0 < (fderiv ℝ W z₁).det) :
    ∀ z, z ≠ 0 → 0 < (fderiv ℝ H z).det := by
  refine det_fderiv_pos_of_pos h H hs hs' hz₁ ?_
  rwa [Filter.EventuallyEq.fderiv_eq hW]

omit [NormedSpace ℝ E] in
/-- The open shell `9 / 10 < ‖z‖ < 10 / 9` is a neighbourhood of each of its points. -/
theorem shell_mem_nhds {z₁ : E} (h₁ : 9 / 10 < ‖z₁‖) (h₂ : ‖z₁‖ < 10 / 9) :
    ∀ᶠ z in 𝓝 z₁, 9 / 10 ≤ ‖z‖ ∧ ‖z‖ ≤ 10 / 9 := by
  have ho : IsOpen {z : E | 9 / 10 < ‖z‖ ∧ ‖z‖ < 10 / 9} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  filter_upwards [ho.mem_nhds (show z₁ ∈ {z : E | 9 / 10 < ‖z‖ ∧ ‖z‖ < 10 / 9} from ⟨h₁, h₂⟩)]
    with z hz using ⟨hz.1.le, hz.2.le⟩

/-- The Jacobian determinant of a homeomorphism smooth off the origin is positive off the
origin if the homeomorphism agrees on the shell `9 / 10 ≤ ‖z‖ ≤ 10 / 9` with a map `W` whose
determinant is positive at one point of the open shell. -/
theorem det_fderiv_pos_of_shell [FiniteDimensional ℝ E] (h : 1 < Module.rank ℝ E)
    (H : E ≃ₜ E) (hs : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ H z)
    (hs' : ∀ y, y ≠ H 0 → ContDiffAt ℝ ∞ H.symm y) {W : E → E}
    (hshell : ∀ z, 9 / 10 ≤ ‖z‖ → ‖z‖ ≤ 10 / 9 → H z = W z) {z₁ : E} (h₁ : 9 / 10 < ‖z₁‖)
    (h₂ : ‖z₁‖ < 10 / 9) (hpos : 0 < (fderiv ℝ W z₁).det) :
    ∀ z, z ≠ 0 → 0 < (fderiv ℝ H z).det := by
  have hz₁ : z₁ ≠ 0 := norm_pos_iff.1 (by linarith)
  refine det_fderiv_pos_of_eventuallyEq h H hs hs' hz₁ ?_ hpos
  filter_upwards [shell_mem_nhds h₁ h₂] with z hz using hshell z hz.1 hz.2

end Normed

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The reflection in the hyperplane orthogonal to a nonzero vector has determinant `-1`. -/
theorem det_reflection_orthogonal_span [FiniteDimensional ℝ E] {v : E} (hv : v ≠ 0) :
    LinearMap.det ((ℝ ∙ v)ᗮ.reflection.toLinearEquiv : E →ₗ[ℝ] E) = -1 := by
  have := Submodule.det_reflection (𝕜 := ℝ) ((ℝ ∙ v)ᗮ)
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at this
  exact this

/-- **The inversion reverses the orientation**: the Jacobian determinant of the inversion in
the unit sphere about `p` is negative at every point other than `p`. -/
theorem det_fderiv_unitInversion_neg [FiniteDimensional ℝ E] {p z : E} (hz : z ≠ p) :
    (fderiv ℝ (unitInversion p) z).det < 0 := by
  have hfun : unitInversion p = EuclideanGeometry.inversion p 1 :=
    funext (unitInversion_eq_inversion p)
  have hne : z - p ≠ 0 := sub_ne_zero.2 hz
  have hd : 0 < dist z p := dist_pos.2 hz
  rw [hfun, (EuclideanGeometry.hasFDerivAt_inversion hz).fderiv]
  show LinearMap.det (((1 / dist z p) ^ 2 •
    ((ℝ ∙ (z - p))ᗮ.reflection.toLinearEquiv : E →ₗ[ℝ] E)) : E →ₗ[ℝ] E) < 0
  rw [LinearMap.det_smul, det_reflection_orthogonal_span hne]
  have : 0 < ((1 / dist z p) ^ 2) ^ Module.finrank ℝ E := by positivity
  linarith

/-- A space of positive finite dimension has a linear isometry of determinant `-1`, a
reflection in a hyperplane. -/
theorem exists_reflection [FiniteDimensional ℝ E] [Nontrivial E] :
    ∃ R : E ≃ₗᵢ[ℝ] E, LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) = -1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨(ℝ ∙ v)ᗮ.reflection, det_reflection_orthogonal_span hv⟩

/-- **The inside-out case.**  Let `H` be a homeomorphism of a space of finite dimension at least
two, smooth off the origin and with inverse smooth off `H 0`, which agrees on the shell
`9 / 10 ≤ ‖z‖ ≤ 10 / 9` with `W ∘ inversion`, where `W` has positive Jacobian determinant at one
point of the open shell.  Then `H` composed with a reflection `R` is a homeomorphism with the
same value at the origin and the same smoothness, with positive Jacobian determinant off the
origin, which carries the unit sphere onto its image under `W`. -/
theorem exists_homeomorph_det_pos_of_inversion [FiniteDimensional ℝ E]
    (h : 1 < Module.rank ℝ E) {W : E → E} (H : E ≃ₜ E)
    (hs : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ H z) (hs' : ∀ y, y ≠ H 0 → ContDiffAt ℝ ∞ H.symm y)
    (hshell : ∀ z, 9 / 10 ≤ ‖z‖ → ‖z‖ ≤ 10 / 9 → H z = W (unitInversion 0 z))
    {z₁ : E} (h₁ : 9 / 10 < ‖z₁‖) (h₂ : ‖z₁‖ < 10 / 9) (hpos : 0 < (fderiv ℝ W z₁).det) :
    ∃ (R : E ≃ₗᵢ[ℝ] E) (H' : E ≃ₜ E), (∀ z, H' z = H (R z)) ∧ H' 0 = H 0 ∧
      (∀ z, z ≠ 0 → ContDiffAt ℝ ∞ H' z) ∧ (∀ y, y ≠ H 0 → ContDiffAt ℝ ∞ H'.symm y) ∧
      (∀ z, z ≠ 0 → 0 < (fderiv ℝ H' z).det) ∧ H' '' sphere 0 1 = W '' sphere 0 1 := by
  have : Nontrivial E := by
    by_contra hE
    rw [not_nontrivial_iff_subsingleton] at hE
    rw [rank_subsingleton'] at h
    exact absurd h (by norm_num)
  obtain ⟨R, hR⟩ := exists_reflection (E := E)
  have hz₁ : z₁ ≠ 0 := norm_pos_iff.1 (by linarith)
  set u : E := unitInversion 0 z₁ with hu
  have hu0 : u ≠ 0 := unitInversion_zero_ne hz₁
  -- near `z₁` the map `W` is `H ∘ inversion`
  have hWH : ∀ᶠ z in 𝓝 z₁, W z = (H ∘ unitInversion 0) z := by
    filter_upwards [shell_mem_nhds h₁ h₂] with z hz
    have hz0 : 0 < ‖z‖ := by linarith [hz.1]
    have h3 : 9 / 10 ≤ ‖unitInversion 0 z‖ := by
      rw [norm_unitInversion_zero, le_inv_comm₀ (by norm_num) hz0]
      linarith [hz.2]
    have h4 : ‖unitInversion 0 z‖ ≤ 10 / 9 := by
      rw [norm_unitInversion_zero, inv_le_comm₀ hz0 (by norm_num)]
      linarith [hz.1]
    show W z = H (unitInversion 0 z)
    rw [hshell _ h3 h4, unitInversion_involutive 0 z]
  have hdH : HasFDerivAt H (fderiv ℝ H u) u :=
    ((hs u hu0).differentiableAt (by simp)).hasFDerivAt
  have hdI : HasFDerivAt (unitInversion (0 : E)) (fderiv ℝ (unitInversion (0 : E)) z₁) z₁ :=
    ((contDiffAt_unitInversion hz₁).differentiableAt (by simp)).hasFDerivAt
  have hdW : fderiv ℝ W z₁ = (fderiv ℝ H u).comp (fderiv ℝ (unitInversion (0 : E)) z₁) := by
    rw [Filter.EventuallyEq.fderiv_eq hWH]
    exact (hdH.comp z₁ hdI).fderiv
  have hdetW : (fderiv ℝ W z₁).det =
      (fderiv ℝ H u).det * (fderiv ℝ (unitInversion (0 : E)) z₁).det := by
    rw [hdW]
    show LinearMap.det (((fderiv ℝ H u).comp (fderiv ℝ (unitInversion (0 : E)) z₁) :
      E →L[ℝ] E) : E →ₗ[ℝ] E) = _
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  have hHneg : (fderiv ℝ H u).det < 0 := by
    have hI := det_fderiv_unitInversion_neg (E := E) hz₁
    rw [hdetW] at hpos
    by_contra hcon
    have : (fderiv ℝ H u).det * (fderiv ℝ (unitInversion (0 : E)) z₁).det ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (not_lt.1 hcon) hI.le
    linarith
  -- the corrected homeomorphism
  let H' : E ≃ₜ E := R.toHomeomorph.trans H
  have hH' : ∀ z, H' z = H (R z) := fun z => rfl
  have hH'0 : H' 0 = H 0 := by rw [hH', map_zero]
  have hsm : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ H' z := fun z hz =>
    (hs (R z) fun h0 => hz (by simpa using h0)).comp z R.contDiff.contDiffAt
  have hsm' : ∀ y, y ≠ H' 0 → ContDiffAt ℝ ∞ H'.symm y := fun y hy =>
    R.symm.contDiff.contDiffAt.comp y (hs' y (hH'0 ▸ hy))
  have hRu : R (R.symm u) = u := R.apply_symm_apply u
  have hz₂ : R.symm u ≠ 0 := fun h0 => hu0 (by simpa using h0)
  have hd' : HasFDerivAt H' ((fderiv ℝ H u).comp (R.toContinuousLinearEquiv : E →L[ℝ] E))
      (R.symm u) := by
    have hdH' : HasFDerivAt H (fderiv ℝ H u) (R (R.symm u)) := by rwa [hRu]
    exact hdH'.comp (R.symm u) R.toContinuousLinearEquiv.hasFDerivAt
  have hpos' : 0 < (fderiv ℝ H' (R.symm u)).det := by
    rw [hd'.fderiv]
    show 0 < LinearMap.det (((fderiv ℝ H u).comp (R.toContinuousLinearEquiv : E →L[ℝ] E) :
      E →L[ℝ] E) : E →ₗ[ℝ] E)
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    have hR' : LinearMap.det (((R.toContinuousLinearEquiv : E →L[ℝ] E)) : E →ₗ[ℝ] E) = -1 := hR
    rw [hR']
    linarith
  refine ⟨R, H', hH', hH'0, hsm, fun y hy => hsm' y (hH'0 ▸ hy),
    det_fderiv_pos_of_pos h H' hsm hsm' hz₂ hpos', ?_⟩
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hRz : ‖R z‖ = 1 := by rw [R.norm_map]; simpa using hz
    refine ⟨R z, by simpa using hRz, ?_⟩
    rw [hH', hshell _ (by rw [hRz]; norm_num) (by rw [hRz]; norm_num),
      unitInversion_of_norm_eq_one (by simpa using hRz)]
  · rintro ⟨z, hz, rfl⟩
    have hz1 : ‖z‖ = 1 := by simpa using hz
    have hRz : ‖R.symm z‖ = 1 := by rw [R.symm.norm_map]; exact hz1
    refine ⟨R.symm z, by simpa using hRz, ?_⟩
    rw [hH', R.apply_symm_apply, hshell _ (by rw [hz1]; norm_num) (by rw [hz1]; norm_num),
      unitInversion_of_norm_eq_one (by simpa using hz1)]

end Inner

end Schoenflies
