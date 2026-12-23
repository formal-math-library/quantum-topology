/-
Parametrisations and frames of three-space that are standard at infinity.
-/
import Canon.Lemmas.Manifold.Orientation.EuclideanDet
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.Manifold.PropagatorModels.GaussForm

/-!
# Parametrisations and frames of three-space that are standard at infinity

In inverted coordinates, in which the point at infinity is the origin, all parametrisations and all
frames that are standard at infinity are known: the parametrisations are the smooth injective maps
of the unit ball with positive Jacobian, and the frames are the smooth families of matrices with
positive determinant, applied to the frame of translations, that are the identity near the origin.

## Main results

* `Manifold.PropagatorSanity.isEndParametrisation_iff`
* `Manifold.PropagatorSanity.isStandardAtInfinity_iff`
-/

noncomputable section

namespace Manifold.PropagatorSanity

open Set Module EuclideanGeometry
open scoped Manifold ContDiff RealInnerProductSpace

/-- A map of three-space parametrises a neighbourhood of infinity exactly if it is smooth and
injective with positive Jacobian on the open unit ball. -/
theorem isEndParametrisation_iff {e : E → E} :
    IsEndParametrisation invertedOrientation e ↔ ContDiffOn ℝ ∞ e (Metric.ball 0 1) ∧
      InjOn e (Metric.ball 0 1) ∧ ∀ w ∈ Metric.ball (0 : E) 1, 0 < (fderiv ℝ e w).det := by
  have ho : -invertedOrientation = Orientation.euclidean 3 := Orientation.neg_neg _
  unfold IsEndParametrisation
  simp only [ho, Orientation.euclidean_preservesAt_iff_fderiv_det_pos]
  refine ⟨fun ⟨h, hi, hd⟩ => ⟨fun w hw => ?_, hi, hd⟩, fun ⟨h, hi, hd⟩ => ⟨fun w => ?_, hi, hd⟩⟩
  · exact ((h ⟨w, hw⟩).contMDiffAt.contDiffAt).contDiffWithinAt
  · have hn := Metric.isOpen_ball.mem_nhds w.2
    have hs : ∀ᶠ y in nhds (w : E), ContDiffAt ℝ ∞ e y := by
      filter_upwards [hn] with y hy using h.contDiffAt (Metric.isOpen_ball.mem_nhds hy)
    exact isLocalDiffeomorphAt_of_hasFDerivAt_bijective hs
      (hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
      ((fderiv ℝ e w : E →ₗ[ℝ] E).equivOfDetNeZero (hd w w.2).ne').bijective

/-- A frame of three-space is standard at infinity exactly if it is the frame of translations
changed by a smooth family of matrices with positive determinant that is the identity within the
radius. -/
theorem isStandardAtInfinity_iff {r : ℝ} {g : E → E ≃ₗ[ℝ] E} :
    IsStandardAtInfinity invertedOrientation (id : E → E) r
        (fun p => (g p).trans (translations p)) ↔
      0 < r ∧ r ≤ 1 ∧ (∀ v, ContDiffOn ℝ ∞ (fun p => g p v) {0}ᶜ) ∧
        (∀ p, p ≠ 0 → 0 < LinearMap.det (g p : E →ₗ[ℝ] E)) ∧
        ∀ p, p ≠ 0 → ‖p‖ < r → g p = LinearEquiv.refl ℝ E := by
  have hmap : ∀ p : E, p ≠ 0 → (_root_.Orientation.map (Fin (finrank ℝ E))
      ((g p).trans (translations p)) ((Orientation.euclidean 3).toFun 0) =
        invertedOrientation.toFun p ↔ 0 < LinearMap.det (g p : E →ₗ[ℝ] E)) := fun p hp => by
    have ht : _root_.Orientation.map (Fin (finrank ℝ E)) ((g p).trans (translations p))
        ((Orientation.euclidean 3).toFun 0) = _root_.Orientation.map (Fin (finrank ℝ E))
          (translations p) (_root_.Orientation.map (Fin (finrank ℝ E)) (g p)
            ((Orientation.euclidean 3).toFun 0)) := by
      generalize (Orientation.euclidean 3).toFun 0 = o₀
      induction o₀ using Module.Ray.ind with | _ v hv => rfl
    rw [ht, ← map_translations hp]
    exact (Equiv.apply_eq_iff_eq _).trans (_root_.Orientation.map_eq_iff_det_pos _ (g p) (by simp))
  constructor
  · rintro ⟨-, h0, h1, hf, ho, hs⟩
    refine ⟨h0, h1, fun v p hp => ContDiffAt.contDiffWithinAt ?_,
      fun p hp => (hmap p hp).1 (ho p hp), fun p hp hr => ?_⟩
    · have hb : ∀ i, ContDiffAt ℝ ∞ (fun q => g q (EuclideanSpace.single i 1)) p := fun i => by
        have h := contMDiffAt_vectorSpace_iff_contDiffAt.1
          ((hf.contMDiffOn i).contMDiffAt (isOpen_compl_singleton.mem_nhds hp))
        refine (((contDiffAt_invert hp).fderiv_right (m := ∞) le_rfl).clm_apply
          h).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_compl_singleton.mem_nhds hp] with q hq
        exact ((translations q).symm_apply_apply _).symm.trans (translations_symm_apply hq _)
      have hv : (fun q => g q v) = fun q => ∑ i, v i • g q (EuclideanSpace.single i 1) := by
        funext q
        conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v, map_sum]
        simp
      rw [hv]
      exact ContDiffAt.sum fun i _ => (hb i).const_smul (v i)
    · ext v : 1
      refine (translations p).injective ((hs p hp hr v).trans ?_)
      rw [mfderiv_id]
      exact fderiv_invert_invert hp v
  · rintro ⟨h0, h1, hg, hd, hr⟩
    refine ⟨isEndParametrisation_id, h0, h1, ?_, fun p hp => (hmap p hp).2 (hd p hp),
      fun w hw hlt v => ?_⟩
    · have hb : ∀ p : E, (fun i => (g p).trans (translations p) (EuclideanSpace.single i 1)) =
          ⇑((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map ((g p).trans (translations p))) := by
        intro p
        funext i
        rw [Basis.map_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      refine ⟨fun {p} _ => ?_, fun {p} _ => ?_, fun i p hp => ?_⟩
      · show LinearIndependent ℝ fun i => (g p).trans (translations p) (EuclideanSpace.single i 1)
        rw [hb]
        exact ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map _).linearIndependent
      · show ⊤ ≤ Submodule.span ℝ
          (Set.range fun i => (g p).trans (translations p) (EuclideanSpace.single i 1))
        rw [hb]
        exact ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map _).span_eq.ge
      · have hv := (hg (EuclideanSpace.single i 1)).contDiffAt (isOpen_compl_singleton.mem_nhds hp)
        have h : ContDiffAt ℝ ∞ (fun q : E => ‖q‖ ^ 2 • g q (EuclideanSpace.single i 1) -
            (2 * ⟪q, g q (EuclideanSpace.single i 1)⟫) • q) p :=
          ((contDiff_norm_sq ℝ).contDiffAt.smul hv).sub
            ((contDiffAt_const.mul (contDiffAt_id.inner ℝ hv)).smul contDiffAt_id)
        refine (contMDiffAt_vectorSpace_iff_contDiffAt.2
          (h.congr_of_eventuallyEq ?_)).contMDiffWithinAt
        filter_upwards [isOpen_compl_singleton.mem_nhds hp] with q hq using translations_apply hq _
    · show translations w (g w v) = _
      rw [hr w hw hlt, mfderiv_id]
      exact (fderiv_invert_invert hw v).symm

end Manifold.PropagatorSanity
