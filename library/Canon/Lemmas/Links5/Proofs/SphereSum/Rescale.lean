/-
The spheres of the proofs become unit spheres glued by the inversion.
-/
import Canon.Bridge.Proofs.CGP.State.Reading
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Links5.Proofs.SphereSum.Gluing
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.Basic

/-!
# The spheres of the proofs

The proofs glue two spheres of radius two, in balls of radius four, by the inversion followed by a
mirror. Linear maps of the two balls turn this into the inversion in the unit sphere.

## Main definitions

* `Links5.SphereSum.rescale b`: the linear map of the first ball (`false`) and of the second ball
  (`true`).

## Main results

* `Links5.SphereSum.isCollarGluing_rescale`: the balls of the proofs are glued along their collars.
-/

open Set Function Metric EuclideanGeometry Manifold
open FurtherTheory.Disorientation (norm_inversion)
open Canon (collarShell sphereTurn norm_mirror)
open Canon.ModifiedStrand (mirror det_mirror)
open scoped ContDiff

noncomputable section

namespace Links5.SphereSum

universe u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The linear maps which turn the balls of radius `2` of the proofs, glued by the inversion and a
mirror, into unit balls glued by the inversion. -/
def rescale (b : Bool) : E3 ≃L[ℝ] E3 :=
  (if b then .refl ℝ E3 else mirror).trans
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero))

theorem rescale_true (v : E3) : rescale true v = (2 : ℝ) • v := rfl

theorem rescale_false (v : E3) : rescale false v = (2 : ℝ) • mirror v := rfl

theorem norm_rescale (b : Bool) (v : E3) : ‖rescale b v‖ = 2 * ‖v‖ := by
  cases b
  · rw [rescale_false, norm_smul, norm_mirror, Real.norm_two]
  · rw [rescale_true, norm_smul, Real.norm_two]

theorem image_rescale (b : Bool) (r : ℝ) : rescale b '' closedBall 0 r = closedBall 0 (2 * r) := by
  ext v
  rw [mem_closedBall_zero_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [norm_rescale]
    linarith [mem_closedBall_zero_iff.1 hw]
  · intro hv
    refine ⟨(rescale b).symm v, mem_closedBall_zero_iff.2 ?_, (rescale b).apply_symm_apply v⟩
    have := norm_rescale b ((rescale b).symm v)
    rw [(rescale b).apply_symm_apply v] at this
    linarith

theorem image_rescale_ball (b : Bool) (r : ℝ) : rescale b '' ball 0 r = ball 0 (2 * r) := by
  ext v
  rw [mem_ball_zero_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [norm_rescale]
    linarith [mem_ball_zero_iff.1 hw]
  · intro hv
    refine ⟨(rescale b).symm v, mem_ball_zero_iff.2 ?_, (rescale b).apply_symm_apply v⟩
    have := norm_rescale b ((rescale b).symm v)
    rw [(rescale b).apply_symm_apply v] at this
    linarith

theorem sphereTurn_rescale_false (v : E3) :
    sphereTurn (rescale false v) = rescale true (inversion 0 1 v) := by
  have hm : mirror (mirror v) = v := by
    simp only [Canon.ModifiedStrand.mirror_apply_o]
    ext i; fin_cases i <;> simp
  rw [sphereTurn, norm_rescale, rescale_false, rescale_true, map_smul, hm, smul_smul]
  rcases eq_or_ne v 0 with rfl | hv
  · simp [inversion]
  · have := norm_ne_zero_iff.2 hv
    rw [inversion, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, smul_smul, dist_zero_right]
    congr 1
    field_simp
    norm_num

theorem preserves_rescale_true :
    (Orientation.euclidean 3).Preserves (Orientation.euclidean 3) (rescale true) := by
  refine (Orientation.euclidean_preserves_continuousLinearEquiv_iff _).2 ?_
  have h : ((rescale true).toLinearEquiv : E3 →ₗ[ℝ] E3) = (2 : ℝ) • LinearMap.id := by
    ext v : 1
    rfl
  rw [h, LinearMap.det_smul, LinearMap.det_id]
  positivity

theorem preserves_rescale_false :
    (Orientation.euclidean 3).Preserves (-Orientation.euclidean 3) (rescale false) := by
  refine (Orientation.euclidean_reverses_continuousLinearEquiv_iff _).2 ?_
  have h : ((rescale false).toLinearEquiv : E3 →ₗ[ℝ] E3) =
      (2 : ℝ) • (mirror.toLinearEquiv : E3 →ₗ[ℝ] E3) := by
    ext v : 1
    rfl
  have h2 : LinearMap.det (mirror.toLinearEquiv : E3 →ₗ[ℝ] E3) = -1 := det_mirror
  rw [h, LinearMap.det_smul, h2]
  have : (0 : ℝ) < 2 ^ Module.finrank ℝ E3 := by positivity
  linarith

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type u} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o₁ : Manifold.Orientation I₁ M₁} {o : Manifold.Orientation I M}

theorem isCollarGluing_rescale {φ : Bool → E3 → M₁} {e : M₁ → M}
    (hd : ∀ b, IsLocalDiffeomorph (𝓡 3) I₁ ∞ (φ b)) (hi : ∀ b, Injective (φ b))
    (ho : ∀ b, (Orientation.euclidean 3).Preserves o₁ (φ b))
    (hdis : Disjoint (φ false '' closedBall 0 4) (φ true '' closedBall 0 4))
    (he : ∀ p ∉ φ false '' closedBall 0 1 ∪ φ true '' closedBall 0 1,
      IsLocalDiffeomorphAt I₁ I ∞ e p ∧ o₁.PreservesAt o e p)
    (hs : e '' (φ false '' closedBall 0 1 ∪ φ true '' closedBall 0 1)ᶜ = univ)
    (ht : ∀ v ∈ collarShell, e (φ false v) = e (φ true (sphereTurn v)))
    (hq : ∀ p ∉ φ false '' closedBall 0 1 ∪ φ true '' closedBall 0 1,
      ∀ q ∉ φ false '' closedBall 0 1 ∪ φ true '' closedBall 0 1, e p = e q →
        p = q ∨ ∃ v ∈ collarShell, (p = φ false v ∧ q = φ true (sphereTurn v)) ∨
          (q = φ false v ∧ p = φ true (sphereTurn v))) :
    IsCollarGluing o₁ o (fun b => φ b ∘ rescale b) e := by
  have hB : ⋃ b, (φ b ∘ rescale b) '' closedBall 0 (1 / 2) =
      φ false '' closedBall 0 1 ∪ φ true '' closedBall 0 1 := by
    rw [show ⋃ b, (φ b ∘ rescale b) '' closedBall 0 (1 / 2) = _ from iSup_bool_eq, union_comm]
    simp only [image_comp, image_rescale]
    norm_num
  have hrd : ∀ b, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (rescale b) := fun b =>
    (rescale b).toDiffeomorph.isLocalDiffeomorph
  have hsh : ∀ {b x}, 1 / 2 < ‖x‖ → ‖x‖ < 2 → rescale b x ∈ collarShell := fun {b x} h1 h2 =>
    ⟨by rw [norm_rescale]; linarith, by rw [norm_rescale]; linarith⟩
  refine ⟨fun b x => IsLocalDiffeomorphAt.comp _ _ (hrd b x) (hd b _),
    fun b => (hi b).comp (rescale b).injective, fun x => ?_, fun x => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((ho false _).neg).comp (preserves_rescale_false x)
      ((hd false _).mdifferentiableAt (by simp)) ((hrd false x).mdifferentiableAt (by simp))
  · exact (ho true _).comp (preserves_rescale_true x)
      ((hd true _).mdifferentiableAt (by simp)) ((hrd true x).mdifferentiableAt (by simp))
  · simp only [image_comp, image_rescale_ball]
    norm_num only
    exact hdis.mono (image_mono ball_subset_closedBall) (image_mono ball_subset_closedBall)
  · rwa [hB]
  · rwa [hB]
  · intro x h1 h2
    simp only [comp_apply]
    rw [ht _ (hsh h1 h2), sphereTurn_rescale_false]
  · rw [hB]
    intro p hp q hq' hpq
    refine (hq p hp q hq' hpq).imp_right ?_
    rintro ⟨v, hv, h⟩
    obtain ⟨x, rfl⟩ := (rescale false).surjective v
    rw [sphereTurn_rescale_false] at h
    have h1 := hv.1
    have h2 := hv.2
    rw [norm_rescale] at h1 h2
    have h0 : 0 < ‖x‖ := by linarith
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨false, x, by linarith, by linarith, rfl, rfl⟩
    · refine ⟨true, inversion 0 1 x, ?_, ?_, rfl, ?_⟩
      · rw [norm_inversion, one_div, inv_lt_inv₀ two_pos h0]
        linarith
      · rw [norm_inversion, inv_lt_comm₀ h0 two_pos]
        linarith
      · rw [inversion_inversion _ one_ne_zero]
        rfl

end Links5.SphereSum
