/-
The short closed Reeb orbits of flat data.
-/
import Canon.Lemmas.EmbeddedContact.NondegenerateBelow
import Canon.Lemmas.Manifold.OneFormBracket
import Canon.Lemmas.Manifold3.ReebFlow
import Canon.Lemmas.SeibergWitten.SpinorFlow.VortexSet
import Canon.Lemmas.SeibergWitten.VortexLine.LinearFlow
import Canon.Lemmas.SeibergWitten.VortexSurface.TubeFlow

/-!
# The closed orbits of flat data

Let the Reeb field of a contact form be linear in tubes about its short closed orbits.  These orbits
are nondegenerate, and the second field of the frame lies in the contact planes along them.

## Main results

* `SeibergWitten.VortexSurface.IsFlatBelow.isNondegenerateBelow`: the orbits are nondegenerate.
* `SeibergWitten.VortexSurface.IsFlatBelow.exists_section`: a section of the contact planes.
-/

open EmbeddedContact EmbeddedContact.Ends Manifold Manifold3 Manifold3.Reeb Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten

open VortexLine VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

namespace VortexLine.LinearTube

variable (T : LinearTube e)

private theorem norm_zero_lt (t : ℝ) : ‖((t, 0) : ℝ × ℂ).2‖ < T.radius := by
  simpa using T.radius_pos

/-- The tube is the same after several periods. -/
private theorem modelDeriv_add_mul (k : ℕ) (t : ℝ) :
    modelDeriv T (t + k * T.period, 0) = modelDeriv T (t, 0) := by
  let c : ℝ × ℂ := (k * T.period, 0)
  have h1 : T =ᶠ[𝓝 (t, 0)] fun p => T (p + c) := by
    filter_upwards [eventually_lt (T.norm_zero_lt t)] with p hp
    exact (T.eq_iff _ _ hp (by simpa [c] using hp)).2 ⟨by simp [c], k, by simp [c]⟩
  have h2 : (t + k * T.period, 0) = ((t, 0) : ℝ × ℂ) + c := by simp [c]
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T ((t, 0) + c) (modelDeriv T ((t, 0) + c)) := by
    rw [← h2]
    exact ((contMDiffAt (T.norm_zero_lt _)).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [h2]
  exact ((HasMFDerivAt.comp (t, 0) h3
    ((hasFDerivAt_id (𝕜 := ℝ) (t, (0 : ℂ))).add_const c).hasMFDerivAt).congr_of_eventuallyEq
      h1).mfderiv.symm

end VortexLine.LinearTube

namespace VortexSurface.IsFlatBelow

variable [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {v : Y → Fin 3 → ℝ} {L : ℝ} {ι : Type*}
  {T : ι → LinearTube e}

/-- The projection of a vector to the kernel of a linear form. -/
private theorem apply_sub_smul {a : E3 [⋀^Fin 1]→L[ℝ] ℝ} {u r : E3} (h : a (fun _ => r) = 1) :
    a (fun _ => u - linearForm a u • r) = 0 := by
  show linearForm a _ = 0
  rw [map_sub, map_smul, show linearForm a r = 1 from h, smul_eq_mul, mul_one, sub_self]

/-- Along the closed orbits the contact form is the form of the time. -/
private theorem linearForm_apply (hα : IsReebFrame o he α v) (h : IsFlatBelow v L T) (i : ι) (t : ℝ)
    (p : ℝ × ℂ) : linearForm (α (T i (t, 0))) (modelDeriv (T i) (t, 0) p) = p.1 := by
  obtain ⟨φ, hφ⟩ := exists_isReebFlow hα.isContactForm
  obtain ⟨Φ, hΦ0, hΦ⟩ := (T i).exists_linearFlow
  have h0 (z : ℂ) := LinearTube.flow_add_mul hΦ hΦ0 1 t z
  simp only [Nat.cast_one, one_mul] at h0
  -- the linear flow moves all vectors but zero
  have hi : Function.Injective (Φ (t + (T i).period) - Φ t) :=
    (injective_iff_map_eq_zero _).2 fun z hz => h.eq_zero_of_apply_eq hΦ0 hΦ one_pos (by
      rw [Nat.cast_one, one_mul]
      exact LinearTube.injective_flow hΦ hΦ0 t ((h0 z).symm.trans (sub_eq_zero.1 hz)))
  obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective
    (f := (Φ (t + (T i).period) - Φ t).toLinearMap)).1 hi p.2
  have h1 := apply_flowDifferential hα.isContactForm hφ (T i).period (T i (t, 0))
    (modelDeriv (T i) (t, 0) (0, Φ t z))
  have h2 := flow_trajectory hα.isContactForm hφ
    (LinearTube.isReebOrbit hα (h.field_eq i)).2.1 (T i).period t
  have h3 : T i (t, 0) = T i ((T i).period + t, 0) :=
    ((T i).eq_iff _ _ ((T i).norm_zero_lt t) ((T i).norm_zero_lt _)).2 ⟨rfl, 1, by simp [add_comm]⟩
  have h4 := (T i).modelDeriv_add_mul 1 t
  rw [Nat.cast_one, one_mul] at h4
  rw [LinearTube.flowDifferential_eq hα (h.field_eq i) hφ hΦ, h2, ← h3, h4] at h1
  set A := linearForm (α (T i (t, 0)))
  set D := modelDeriv (T i) (t, 0)
  have h5 : A (D (0, p.2)) = 0 := by
    have h6 : ((0 : ℝ), p.2) = (0, Φ (t + (T i).period) z) - (0, Φ t z) :=
      Prod.ext (sub_zero 0).symm hz.symm
    rw [h6, map_sub, map_sub]
    exact sub_eq_zero.2 h1
  have h6 : A (D (1, 0)) = 1 := by
    have h7 := (T i).mfderiv_line _ ((T i).norm_zero_lt t)
    have h8 := hα.form_apply (T i (t, 0))
    simp only [h.field_eq i _ ((T i).norm_zero_lt t), Fin.sum_univ_three] at h8
    simp only [flow, map_zero, mul_zero, add_zero] at h7
    exact (congrArg A h7).trans (by simpa using h8 : α (T i (t, 0)) (fun _ => e 0 _) = 1)
  have h7 : p = p.1 • (1, 0) + (0, p.2) := by ext <;> simp
  rw [h7, map_add, map_add, map_smul, map_smul, h5, h6]
  simp

/-- The short closed orbits of flat data are nondegenerate. -/
theorem isNondegenerateBelow (hα : IsReebFrame o he α v) (h : IsFlatBelow v L T) :
    IsNondegenerateBelow α L := by
  obtain ⟨φ, hφ⟩ := exists_isReebFlow hα.isContactForm
  refine ⟨φ, hφ, fun x τ hτ hτL hx w hw hwφ => ?_⟩
  have h1 : (fun y => ∑ k, v y k • e k y) = field hα.isContactForm :=
    funext fun y => eq_field _ (hα.isReebVector y)
  obtain ⟨i, t, ht⟩ := h.exists_eq (fun t => φ t x)
    (h1 ▸ isMIntegralCurve_field hα.isContactForm (hφ.2.2 x)) τ ⟨hτ, hτL⟩ (hx.trans (hφ.2.1 x).symm)
  obtain rfl : x = T i (t, 0) := (hφ.2.1 x).symm.trans ht
  -- the time is a multiple of the period
  have h2 := flow_trajectory hα.isContactForm hφ
    (LinearTube.isReebOrbit hα (h.field_eq i)).2.1 τ t
  obtain ⟨-, k, hk⟩ := ((T i).eq_iff _ _ ((T i).norm_zero_lt t) ((T i).norm_zero_lt _)).1
    (hx.symm.trans h2)
  replace hk : τ = k * (T i).period := by linarith [show τ + t = t + k * (T i).period from hk]
  have hk0 : 0 < k := by
    rw [hk] at hτ
    exact_mod_cast pos_of_mul_pos_left hτ (T i).period_pos.le
  lift k to ℕ using hk0.le
  obtain rfl : τ = k * (T i).period := hk
  -- the vector in terms of the linear flow
  obtain ⟨Φ, hΦ0, hΦ⟩ := (T i).exists_linearFlow
  have hD : Function.Bijective (modelDeriv (T i) (t, 0)) :=
    (LinearTube.isInvertible_mfderiv (he := he) ((T i).norm_zero_lt t)).bijective
  obtain ⟨p, rfl⟩ := hD.2 w
  obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective (f := (Φ t).toLinearMap)).1
    (LinearTube.injective_flow hΦ hΦ0 t) p.2
  obtain rfl : p = (0, Φ t z) := Prod.ext ((h.linearForm_apply hα i t p).symm.trans hw) hz.symm
  have h3 := LinearTube.flowDifferential_eq hα (h.field_eq i) hφ hΦ t (k * (T i).period) 0 z
  rw [hwφ, LinearTube.modelDeriv_add_mul, LinearTube.flow_add_mul hΦ hΦ0] at h3
  have h4 := LinearTube.injective_flow hΦ hΦ0 t (congrArg Prod.snd (hD.1 h3))
  rw [h.eq_zero_of_apply_eq hΦ0 hΦ (by exact_mod_cast hk0) h4.symm, map_zero]
  exact map_zero _

/-- The contact planes contain the second field of the frame along the closed orbits of flat
data. -/
theorem exists_section (hα : IsReebFrame o he α v) (h : IsFlatBelow v L T) :
    ∃ ψ : (y : Y) → TangentSpace (𝓡 3) y,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, ψ y⟩ : TangentBundle (𝓡 3) Y)) ∧
      (∀ y, α y (fun _ => ψ y) = 0) ∧ ∀ i, ∀ y ∈ (T i).orbit, ψ y = e 1 y := by
  have h1 (k : Fin 3) := contMDiffOn_univ.1 (he.contMDiffOn k)
  have h2 := hα.isSmoothForm.contMDiff_apply_vectorField (h1 1)
  have h3 := contMDiff_pi_space.1 hα.contMDiff
  refine ⟨fun y => e 1 y - linearForm (α y) (e 1 y) • ∑ k, v y k • e k y,
    (h1 1).sub_section (ContMDiff.smul_section (h2.congr fun y => ?_)
      (.sum_section fun k _ => (h3 k).smul_section (h1 k))),
    fun y => apply_sub_smul (hα.form_apply y), ?_⟩
  · exact congrArg (α y) (funext fun i => by fin_cases i; rfl)
  · rintro i _ ⟨⟨t, z⟩, rfl : z = 0, rfl⟩
    have h4 := h.linearForm_apply hα i t (0, 1)
    have h5 : modelDeriv (T i) (t, 0) (0, 1) = e 1 (T i (t, 0)) :=
      (T i).mfderiv_one _ ((T i).norm_zero_lt t)
    rw [h5] at h4
    simp only [h4]
    exact (congrArg (_ - ·) (zero_smul ℝ _)).trans (sub_zero _)

end VortexSurface.IsFlatBelow

end SeibergWitten
