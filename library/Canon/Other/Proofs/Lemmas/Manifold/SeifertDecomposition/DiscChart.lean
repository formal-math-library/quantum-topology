import Canon.Other.Proofs.Lemmas.Analysis.RadialScale
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.Basic
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# Positive discs in an oriented surface

The changes between positive discs have positive Jacobian, a positive disc composed with a
positive embedding of the plane is one, and every point is the centre of arbitrarily small ones.

## Main results

* `Canon.IsPositiveDiscChart.det_fderiv_pos`, `Canon.IsPositiveDiscChart.comp`;
* `Canon.discSqueeze`, a squeeze along the rays into a small disc, fixing a smaller one;
* `Canon.exists_isPositiveDiscChart`.
-/

noncomputable section

open Set Filter Topology Metric
open scoped Manifold ContDiff

namespace Canon

/-- The standard coordinates of the complex plane. -/
private abbrev discCoord : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

namespace IsPositiveDiscChart

variable {S : ClosedOrientedManifold 2} {c d : ℂ → S.carrier}

theorem contMDiff (hc : IsPositiveDiscChart S c) : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ c :=
  hc.isLocalDiffeomorph.contMDiff

theorem injective (hc : IsPositiveDiscChart S c) : Function.Injective c :=
  hc.isOpenEmbedding.injective

theorem isOpen_range (hc : IsPositiveDiscChart S c) : IsOpen (range c) :=
  hc.isOpenEmbedding.isOpen_range

private theorem mdifferentiable_chart (hc : IsPositiveDiscChart S c) :
    MDifferentiable (𝓡 2) (𝓡 2) (c ∘ Complex.orthonormalBasisOneI.repr.symm) :=
  (hc.contMDiff.comp discCoord.symm.contDiff.contMDiff).mdifferentiable (by simp)

/-- In the standard coordinates the differential of a map of the plane is the conjugate one. -/
private theorem preservesOrientationAt_conj_iff {g : ℂ → ℂ} {v : EuclideanSpace ℝ (Fin 2)}
    (hg : DifferentiableAt ℝ g (Complex.orthonormalBasisOneI.repr.symm v)) :
    MDifferentiableAt (𝓡 2) (𝓡 2) (discCoord ∘ g ∘ discCoord.symm) v ∧
    (PreservesOrientationAt (standardOrientation 2) (standardOrientation 2) (discCoord ∘ g ∘ discCoord.symm) v ↔
      0 < (fderiv ℝ g (Complex.orthonormalBasisOneI.repr.symm v)).det) := by
  have hd : HasFDerivAt (discCoord ∘ g ∘ discCoord.symm)
      ((discCoord : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
        ((fderiv ℝ g (Complex.orthonormalBasisOneI.repr.symm v)).comp
          (discCoord.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ))) v :=
    discCoord.hasFDerivAt.comp v (hg.hasFDerivAt.comp v discCoord.symm.hasFDerivAt)
  refine ⟨hd.differentiableAt.mdifferentiableAt, ?_⟩
  unfold PreservesOrientationAt differential
  rw [mfderiv_eq_fderiv, hd.fderiv]
  refine (preservesOrientation_self_iff_det_pos _ _).trans (Iff.of_eq (congrArg (0 < ·) ?_))
  exact LinearMap.det_conj (fderiv ℝ g (Complex.orthonormalBasisOneI.repr.symm v)).toLinearMap
    discCoord.toLinearEquiv

/-- The change between two positive discs has positive Jacobian. -/
theorem det_fderiv_pos (hc : IsPositiveDiscChart S c) (hd : IsPositiveDiscChart S d) {g : ℂ → ℂ}
    {z : ℂ} (he : c =ᶠ[𝓝 z] d ∘ g) (hg : DifferentiableAt ℝ g z) : 0 < (fderiv ℝ g z).det := by
  obtain ⟨v, rfl⟩ : ∃ v, Complex.orthonormalBasisOneI.repr.symm v = z :=
    Complex.orthonormalBasisOneI.repr.symm.surjective z
  obtain ⟨hdiff, hiff⟩ := preservesOrientationAt_conj_iff hg
  refine hiff.1 (PreservesOrientationAt.of_comp_left (g := d ∘ Complex.orthonormalBasisOneI.repr.symm)
    (hd.isOrientationPreserving _) ?_ (hd.mdifferentiable_chart _) hdiff)
  refine PreservesOrientationAt.congr (hc.isOrientationPreserving v) ?_
  filter_upwards [(Complex.orthonormalBasisOneI.repr.symm.continuous.tendsto v).eventually he]
    with w hw
  simpa using hw.symm

/-- A positive disc composed with a positive embedding of the plane is one. -/
theorem comp (hc : IsPositiveDiscChart S c) {g : ℂ → ℂ} (hg : IsOpenEmbedding g)
    (hs : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g) (hdet : ∀ z, 0 < (fderiv ℝ g z).det) :
    IsPositiveDiscChart S (c ∘ g) where
  isOpenEmbedding := hc.isOpenEmbedding.comp hg
  isLocalDiffeomorph := fun z => (hs z).comp (K := 𝓡 2) (P := S.carrier) (hc.isLocalDiffeomorph (g z))
  isOrientationPreserving := fun v => by
    obtain ⟨hdiff, hiff⟩ := preservesOrientationAt_conj_iff (v := v)
      (((hs _).contMDiffAt.mdifferentiableAt (by simp)).differentiableAt)
    have h := PreservesOrientationAt.comp (g := c ∘ Complex.orthonormalBasisOneI.repr.symm)
      (hc.isOrientationPreserving _) (hiff.2 (hdet _)) (hc.mdifferentiable_chart _) hdiff
    refine PreservesOrientationAt.congr h (Eventually.of_forall fun w => ?_)
    simp

end IsPositiveDiscChart

/-- The radius function of the squeeze. -/
def squeezeRadius (ε t : ℝ) : ℝ := ε / 2 + 5 * ε * boundedPush ((t - ε / 2) / (5 * ε))

/-- The squeeze of the plane along the rays into the disc of radius `ε` about the origin, fixing
the disc of half that radius. -/
def discSqueeze (ε : ℝ) : ℂ → ℂ := rescaleRadius (squeezeRadius ε)

variable {ε : ℝ}

theorem squeezeRadius_of_le (hε : 0 < ε) {t : ℝ} (ht : t ≤ ε / 2) : squeezeRadius ε t = t := by
  rw [squeezeRadius, boundedPush_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
  field_simp
  ring

theorem squeezeRadius_lt (hε : 0 < ε) (t : ℝ) : squeezeRadius ε t < ε := by
  have := mul_lt_mul_of_pos_left (boundedPush_lt ((t - ε / 2) / (5 * ε)))
    (show 0 < 5 * ε by linarith)
  rw [squeezeRadius]
  linarith

theorem strictMono_squeezeRadius (hε : 0 < ε) : StrictMono (squeezeRadius ε) := fun s t hst => by
  have : (s - ε / 2) / (5 * ε) < (t - ε / 2) / (5 * ε) := by gcongr
  have := mul_lt_mul_of_pos_left (strictMono_boundedPush this) (show 0 < 5 * ε by linarith)
  rw [squeezeRadius, squeezeRadius]
  linarith

theorem squeezeRadius_pos (hε : 0 < ε) {t : ℝ} (ht : 0 < t) : 0 < squeezeRadius ε t := by
  simpa [squeezeRadius_of_le hε (half_pos hε).le] using strictMono_squeezeRadius hε ht

theorem contDiff_squeezeRadius (ε : ℝ) : ContDiff ℝ ∞ (squeezeRadius ε) :=
  contDiff_const.add (contDiff_const.mul (contDiff_boundedPush.comp (by fun_prop)))

theorem deriv_squeezeRadius_pos (hε : 0 < ε) (t : ℝ) : 0 < deriv (squeezeRadius ε) t := by
  have hd : HasDerivAt (squeezeRadius ε)
      (5 * ε * (deriv boundedPush ((t - ε / 2) / (5 * ε)) * (1 / (5 * ε)))) t :=
    (((contDiff_boundedPush.differentiable (by simp) _).hasDerivAt.comp t
      (((hasDerivAt_id' t).sub_const (ε / 2)).div_const (5 * ε))).const_mul (5 * ε)).const_add _
  rw [hd.deriv]
  have := deriv_boundedPush_pos ((t - ε / 2) / (5 * ε))
  positivity

theorem discSqueeze_zero : discSqueeze ε 0 = 0 := smul_zero _

theorem discSqueeze_eq_self (hε : 0 < ε) {z : ℂ} (hz : ‖z‖ ≤ ε / 2) : discSqueeze ε z = z :=
  rescaleRadius_eq_self (squeezeRadius_of_le hε hz)

theorem discSqueeze_eventuallyEq (hε : 0 < ε) : discSqueeze ε =ᶠ[𝓝 0] id :=
  eventually_of_mem (closedBall_mem_nhds _ (half_pos hε)) fun _ hz =>
    discSqueeze_eq_self hε (mem_closedBall_zero_iff.1 hz)

theorem norm_discSqueeze (hε : 0 < ε) (z : ℂ) : ‖discSqueeze ε z‖ = squeezeRadius ε ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [discSqueeze_zero, squeezeRadius_of_le hε (half_pos hε).le]
  · exact norm_rescaleRadius hz (squeezeRadius_pos hε (norm_pos_iff.2 hz)).le

theorem norm_discSqueeze_lt (hε : 0 < ε) (z : ℂ) : ‖discSqueeze ε z‖ < ε :=
  norm_discSqueeze hε z ▸ squeezeRadius_lt hε _

theorem injective_discSqueeze (hε : 0 < ε) : Function.Injective (discSqueeze ε) := fun z w h => by
  have hn := congrArg (‖·‖) h
  simp only [norm_discSqueeze hε] at hn
  have hr := (strictMono_squeezeRadius hε).injective hn
  rcases eq_or_ne z 0 with rfl | hz
  · exact (norm_eq_zero.1 (hr.symm.trans norm_zero)).symm
  · exact injOn_rescaleRadius (strictMono_squeezeRadius hε) (fun _ => squeezeRadius_pos hε) hz
      (norm_ne_zero_iff.1 (hr ▸ norm_ne_zero_iff.2 hz)) h

theorem contDiff_discSqueeze (hε : 0 < ε) : ContDiff ℝ ∞ (discSqueeze ε) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · exact contDiffAt_id.congr_of_eventuallyEq (discSqueeze_eventuallyEq hε)
  · exact contDiffAt_rescaleRadius (contDiff_squeezeRadius ε) hz

theorem det_fderiv_discSqueeze_pos (hε : 0 < ε) (z : ℂ) :
    0 < (fderiv ℝ (discSqueeze ε) z).det := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [(discSqueeze_eventuallyEq hε).fderiv_eq, fderiv_id]
    simp [ContinuousLinearMap.det]
  · exact det_fderiv_rescaleRadius_pos ((contDiff_squeezeRadius ε).differentiable (by simp) _)
      (squeezeRadius_pos hε (norm_pos_iff.2 hz)) (deriv_squeezeRadius_pos hε _) hz

theorem isLocalDiffeomorph_discSqueeze (hε : 0 < ε) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (discSqueeze ε) := fun z => by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
    (contDiff_discSqueeze hε).contMDiff.contMDiffOn (mem_univ z) ?_
  rw [mfderiv_eq_fderiv]
  exact (LinearMap.equivOfDetNeZero (fderiv ℝ (discSqueeze ε) z).toLinearMap
    (det_fderiv_discSqueeze_pos hε z).ne').bijective

theorem isOpenEmbedding_discSqueeze (hε : 0 < ε) : IsOpenEmbedding (discSqueeze ε) :=
  .of_continuous_injective_isOpenMap (contDiff_discSqueeze hε).continuous
    (injective_discSqueeze hε) (isLocalDiffeomorph_discSqueeze hε).isOpenMap

/-- A positive disc shrunk along the rays is one. -/
theorem IsPositiveDiscChart.comp_discSqueeze {S : ClosedOrientedManifold 2} {c : ℂ → S.carrier}
    (hc : IsPositiveDiscChart S c) (hε : 0 < ε) : IsPositiveDiscChart S (c ∘ discSqueeze ε) :=
  hc.comp (isOpenEmbedding_discSqueeze hε) (isLocalDiffeomorph_discSqueeze hε)
    (det_fderiv_discSqueeze_pos hε)

/-- Every point is the centre of positive discs inside any of its neighbourhoods. -/
theorem exists_isPositiveDiscChart (S : ClosedOrientedManifold 2) (x : S.carrier)
    {O : Set S.carrier} (hO : O ∈ 𝓝 x) :
    ∃ c, IsPositiveDiscChart S c ∧ c 0 = x ∧ range c ⊆ O := by
  set e := chartAt (EuclideanSpace ℝ (Fin 2)) x
  have hW : (fun w : ℂ => e x + discCoord w) ⁻¹' (e.target ∩ e.symm ⁻¹' O) ∈ 𝓝 (0 : ℂ) := by
    refine (by fun_prop : Continuous fun w : ℂ => e x + discCoord w).continuousAt.preimage_mem_nhds ?_
    rw [map_zero, add_zero]
    refine inter_mem (e.open_target.mem_nhds (e.map_source (mem_chart_source _ x)))
      ((e.continuousAt_symm (e.map_source (mem_chart_source _ x))).preimage_mem_nhds ?_)
    rwa [e.left_inv (mem_chart_source _ x)]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hW
  set u : ℂ → EuclideanSpace ℝ (Fin 2) := fun z => e x + discCoord (discSqueeze ε z)
  have hu : ∀ z, u z ∈ e.target ∧ e.symm (u z) ∈ O := fun z =>
    hball (mem_ball_zero_iff.2 (norm_discSqueeze_lt hε z))
  have hsm : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ (e.symm ∘ u) :=
    contMDiffOn_chart_symm.comp_contMDiff
      ((contDiff_const.add (discCoord.contDiff.comp (contDiff_discSqueeze hε))).contMDiff) fun z => (hu z).1
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (e.symm ∘ u) := fun z => by
    refine IsLocalDiffeomorphAt.comp (K := 𝓡 2) (P := S.carrier) ?_
      (⟨{ toPartialEquiv := e.symm.toPartialEquiv
          open_source := e.open_target
          open_target := e.open_source
          contMDiffOn_toFun := contMDiffOn_chart_symm
          contMDiffOn_invFun := contMDiffOn_chart }, (hu z).1, fun _ _ => rfl⟩ :
        IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ e.symm (u z))
    exact ((isLocalDiffeomorph_discSqueeze hε z).comp (K := 𝓡 2) (P := EuclideanSpace ℝ (Fin 2))
      (discCoord.toDiffeomorph.isLocalDiffeomorph _)).comp (K := 𝓡 2) (P := EuclideanSpace ℝ (Fin 2))
      (g := fun v => e x + v)
      (({ toEquiv := Equiv.addLeft (e x)
          contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
          contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff } :
        EuclideanSpace ℝ (Fin 2) ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2)).isLocalDiffeomorph _)
  have hinj : Function.Injective (e.symm ∘ u) := fun z w h =>
    (isOpenEmbedding_discSqueeze hε).injective (discCoord.injective (add_left_cancel
      (e.symm.injOn (hu z).1 (hu w).1 h)))
  have h0 : (e.symm ∘ u) 0 = x := by
    simp [u, discSqueeze_zero, e, e.left_inv (mem_chart_source _ x)]
  have hcs : ContMDiff (𝓡 2) (𝓡 2) ∞ ((e.symm ∘ u) ∘ discCoord.symm) :=
    hsm.comp discCoord.symm.contDiff.contMDiff
  have hb : ∀ v, Function.Bijective (differential (𝓡 2) (𝓡 2) ((e.symm ∘ u) ∘ discCoord.symm) v) :=
    fun v => bijective_differential ((discCoord.symm.toDiffeomorph.isLocalDiffeomorph v).comp
      (K := 𝓡 2) (P := S.carrier) (hloc _)) (by simp)
  have hall : ∀ o', PreservesOrientationAt (standardOrientation 2) o'
      ((e.symm ∘ u) ∘ discCoord.symm) 0 → ∀ v, PreservesOrientationAt (standardOrientation 2) o'
        ((e.symm ∘ u) ∘ discCoord.symm) v := fun o' h v =>
    PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ => (hcs y).of_le (by simp)) (fun y _ => hb y) (mem_univ 0) h (mem_univ v)
  rcases preservesOrientationAt_or_neg (o := standardOrientation 2) (o' := S.orientation) (hb 0)
    with h | h
  · exact ⟨e.symm ∘ u, ⟨.of_continuous_injective_isOpenMap hsm.continuous hinj hloc.isOpenMap, hloc,
      hall _ h⟩, h0, range_subset_iff.2 fun z => (hu z).2⟩
  · let κ : ℂ ≃L[ℝ] ℂ := Complex.conjCLE
    refine ⟨(e.symm ∘ u) ∘ κ, ⟨?_, ?_, fun v => ?_⟩, ?_, range_subset_iff.2 fun z => (hu _).2⟩
    · exact (IsOpenEmbedding.of_continuous_injective_isOpenMap hsm.continuous hinj
        hloc.isOpenMap).comp κ.toHomeomorph.isOpenEmbedding
    · exact fun z => (κ.toDiffeomorph.isLocalDiffeomorph z).comp (K := 𝓡 2) (P := S.carrier)
        (hloc _)
    · have hk : HasFDerivAt (discCoord ∘ κ ∘ discCoord.symm) ((discCoord : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
          ((κ : ℂ →L[ℝ] ℂ).comp (discCoord.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ))) v :=
        discCoord.hasFDerivAt.comp v (κ.hasFDerivAt.comp v discCoord.symm.hasFDerivAt)
      have hrev : PreservesOrientationAt (standardOrientation 2) (-standardOrientation 2)
          (discCoord ∘ κ ∘ discCoord.symm) v := by
        refine (preservesOrientationAt_or_neg ?_).resolve_left fun hp => ?_
        · exact bijective_differential (((discCoord.symm.trans κ).trans
            discCoord).toDiffeomorph.isLocalDiffeomorph v) (by simp)
        · unfold PreservesOrientationAt differential at hp
          rw [mfderiv_eq_fderiv, hk.fderiv] at hp
          have := (preservesOrientation_self_iff_det_pos _ _).1 hp
          erw [LinearMap.det_conj] at this
          simp [κ, Complex.det_conjAe] at this
          linarith
      refine PreservesOrientationAt.congr (PreservesOrientationAt.comp
        (preservesOrientationAt_neg_left_iff.2 (hall _ h _)) hrev
        (hcs.mdifferentiableAt (by simp)) hk.differentiableAt.mdifferentiableAt)
        (Eventually.of_forall fun w => ?_)
      exact congrArg (e.symm ∘ u) (discCoord.symm_apply_apply _).symm
    · simpa [κ] using h0

end Canon

end
