/-
The four-ball has at most one Spin^c structure.
-/
import Canon.Lemmas.Checks.SpinCFour.Arc
import Canon.Lemmas.Checks.SpinCFour.ContractibleComplement
import Canon.Manifold.Models.ClosedBallFrame

/-!
# The `Spin^c` structure of the four-ball

Finitely many interior points of the ball are moved, by a diffeomorphism, onto a radius.  The
complement of the radius is star-shaped, so any two pairs of the ball are homologous and the ball
has at most one `Spin^c` structure.

## Main results

* `Checks.SpinCFour.homologous_ball`: two pairs of the ball are homologous.
* `Checks.SpinCFour.subsingleton_spinCStructure_ball`: the ball has at most one structure.
-/

open Set Metric Module Manifold
open FloerAnalysis FloerAnalysis.LoopSurgery
open scoped ContDiff unitInterval

noncomputable section

namespace Checks.SpinCFour

private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The vectors of a tube as vectors of four-space, the standard bases going to each other. -/
def tubeToSpace : TubeVector ≃L[ℝ] E4 :=
  (tubeBasis.equiv (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (Equiv.refl _)).toContinuousLinearEquiv

/-- The standard frame of the ball. -/
def ballFrame (x : ClosedBall 4) : TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) x :=
  ((ClosedBall.derivEquiv x).symm : E4 →L[ℝ] E4).comp (tubeToSpace : TubeVector →L[ℝ] E4)

/-- The standard frame of the ball is positive. -/
theorem isTubeReading_ballFrame :
    IsTubeReading (ClosedBall.orientation 4) (fun x : ClosedBall 4 => x) ballFrame := by
  refine ⟨?_, fun x => ?_, fun x B hB => ?_⟩
  · exact (ClosedBall.tangentHomeomorph 4).symm.continuous.comp
      (continuous_fst.prodMk (tubeToSpace.continuous.comp continuous_snd))
  · exact (ClosedBall.derivEquiv x).symm.bijective.comp tubeToSpace.bijective
  · refine (ClosedBall.orientation_eq_iff_det_pos x _).2 ?_
    refine one_pos.trans_eq ?_
    rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det_self]
    congr 1
    funext i
    rw [Basis.reindex_apply, Equiv.symm_apply_apply, hB]
    refine Eq.symm (((ClosedBall.derivEquiv x).apply_symm_apply
      (tubeToSpace (tubeBasis i))).trans ?_)
    exact tubeBasis.equiv_apply i _ (Equiv.refl _)

/-- The radius of the ball. -/
def radius (t : Icc (0 : ℝ) 1) : ClosedBall 4 :=
  ClosedBall.mk ((t : ℝ) • EuclideanSpace.single 0 1) (by
    simpa [norm_smul, abs_of_nonneg t.2.1] using t.2.2)

/-- The radius is smooth. -/
theorem contMDiff_radius : ContMDiff (𝓡∂ 1) (𝓡∂ 4) ∞ radius :=
  ClosedBall.contMDiff_mk (m := ⊤) (contMDiff_subtypeVal_Icc.smul contMDiff_const) _

/-- The complement of the radius is star-shaped. -/
theorem contractibleSpace_compl_radius :
    ContractibleSpace ((range radius)ᶜ : Set (ClosedBall 4)) := by
  let c : E4 := -EuclideanSpace.single 0 1
  have hc : ‖c‖ = 1 := by simp [c]
  have hn : ∀ (t : I) (x : ClosedBall 4), ‖(1 - (t : ℝ)) • x.val + (t : ℝ) • c‖ ≤ 1 := fun t x => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hc, Real.norm_of_nonneg t.2.1,
      Real.norm_of_nonneg (by linarith [t.2.2])]
    nlinarith [x.norm_val_le, t.2.1, t.2.2]
  have hr : ∀ (t : I) (x : ClosedBall 4), x ∉ range radius →
      ClosedBall.mk _ (hn t x) ∉ range radius := by
    rintro t x hx ⟨s, hs⟩
    have h1 : (s : ℝ) • (EuclideanSpace.single 0 1 : E4) = (1 - (t : ℝ)) • x.val + (t : ℝ) • c :=
      congrArg ClosedBall.val hs
    have h2 : ((s : ℝ) + t) • (EuclideanSpace.single 0 1 : E4) = (1 - (t : ℝ)) • x.val := by
      rw [add_smul, h1]
      simp [c]
    rcases eq_or_lt_of_le t.2.2 with h | h
    · rw [h, sub_self, zero_smul] at h2
      have := congrArg (· 0) h2
      simp at this
      linarith [s.2.1]
    · have h0 : 0 < 1 - (t : ℝ) := by linarith
      have h3 : x.val = (((s : ℝ) + t) / (1 - t)) • (EuclideanSpace.single 0 1 : E4) := by
        rw [div_eq_inv_mul, mul_smul, h2, smul_smul, inv_mul_cancel₀ h0.ne', one_smul]
      have h4 : 0 ≤ ((s : ℝ) + t) / (1 - t) := div_nonneg (add_nonneg s.2.1 t.2.1) h0.le
      refine hx ⟨⟨_, h4, ?_⟩, ClosedBall.ext h3.symm⟩
      have := x.norm_val_le
      rwa [h3, norm_smul, Real.norm_of_nonneg h4, PiLp.norm_single, norm_one, mul_one] at this
  refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨ClosedBall.mk c hc.le, ?_⟩, ⟨⟨⟨fun p =>
    ⟨ClosedBall.mk _ (hn p.1 p.2.1), hr p.1 p.2.1 p.2.2⟩, ?_⟩, fun x => ?_, fun x => ?_⟩⟩⟩
  · rintro ⟨s, hs⟩
    have h1 : (s : ℝ) • (EuclideanSpace.single 0 1 : E4) = c := congrArg ClosedBall.val hs
    have h2 := congrArg (fun v : E4 => v 0) h1
    simp [c] at h2
    linarith [s.2.1]
  · refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have hv : Continuous fun p : I × ((range radius)ᶜ : Set (ClosedBall 4)) => p.2.1.val :=
      ClosedBall.continuous_val.comp (continuous_subtype_val.comp continuous_snd)
    fun_prop
  · exact Subtype.ext (ClosedBall.ext (by simp))
  · exact Subtype.ext (ClosedBall.ext (by simp))

/-- **Two pairs of the ball are homologous.** -/
theorem homologous_ball (S S' : AlmostComplexPair (ClosedBall.orientation 4)) :
    S.Homologous S' := by
  classical
  have hW : IsPreconnected {x : ClosedBall 4 | ‖x.val‖ < 1} := by
    refine ClosedBall.isEmbedding_val.isInducing.isPreconnected_image.1 ?_
    convert (convex_ball (0 : E4) 1).isPreconnected using 1
    ext v
    simp only [mem_image, mem_ofPred_eq, mem_ball_zero_iff]
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hv => ⟨ClosedBall.mk v hv.le, hv, rfl⟩⟩
  have hγ : ∀ t : Icc (0 : ℝ) 1, (t : ℝ) ∈ Ioo (0 : ℝ) 1 → ‖(radius t).val‖ < 1 := fun t ht => by
    show ‖(t : ℝ) • (EuclideanSpace.single 0 1 : E4)‖ < 1
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg ht.1.le]
    exact ht.2
  obtain ⟨hinj, hvel⟩ := injective_and_mfderiv_ne_zero_of_segment ClosedBall.contMDiff_val
    contMDiff_radius (v := EuclideanSpace.single 0 1) (w := 0) (by simp) fun t => (add_zero _).symm
  obtain ⟨φ, hC, hPC, -⟩ := exists_isEmbeddedOneManifold_preimage contMDiff_radius hinj hvel
    (isOpen_lt ClosedBall.continuous_val.norm continuous_const) hW
    (fun x => (ClosedBall.isInteriorPoint_iff x).2) hγ (S.punctures ∪ S'.punctures)
    fun p hp => (ClosedBall.isInteriorPoint_iff p).1
      ((Finset.mem_union.1 hp).elim (S.isInterior p) (S'.isInterior p))
  have : ContractibleSpace ((φ ⁻¹' range radius)ᶜ : Set (ClosedBall 4)) :=
    have := contractibleSpace_compl_radius
    (φ.toHomeomorph.sets (s := (φ ⁻¹' range radius)ᶜ) (t := (range radius)ᶜ)
      rfl).toHomotopyEquiv.contractibleSpace
  exact homologous_of_contractibleSpace isTubeReading_ballFrame S S' hC (by simpa using hPC)

/-- **The four-ball has at most one `Spin^c` structure.** -/
theorem subsingleton_spinCStructure_ball :
    Subsingleton (SpinCStructure (ClosedBall.orientation 4)) :=
  ⟨Quot.ind fun S => Quot.ind fun S' => Quot.sound (homologous_ball S S')⟩

end Checks.SpinCFour
