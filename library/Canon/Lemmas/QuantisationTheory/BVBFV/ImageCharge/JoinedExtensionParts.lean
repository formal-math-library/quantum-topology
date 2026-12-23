/-
The joined propagator with its values on the seam on the parts of the boundary.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedPairRegion
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.JoinedExtension

/-!
# The values on the seam vanish on the parts of the boundary

Off the seam the joined propagator vanishes on the parts of the boundary.  So does it with its
values on the seam: those are values of the propagators of the pieces at a seam point, and these
propagators vanish on the parts of the boundaries of the pieces.

## Main results

* `QuantisationTheory.BVBFV.IsJoinedForms.vanishesOnParts_seamExtendedEta`: the vanishing.
-/

open Set Function
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂)
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  (p : P.M → G.S) {eta : P.PairForm n}

/-- The first point on the first part of the boundary, the second on the seam. -/
theorem seamExtendedEta_incl_fst_eq_zero {z : P.N} (hz : z ∈ P.aPart) {y : P.M}
    (hy : y ∈ range G.seam) (u : Fin n → SeamVector n) (w : Fin n → PointVector n) :
    (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from
        seamExtendedEta G c₁ c₂ p eta (P.incl z, y))
      (fun i => ((show SeamVector n →L[ℝ] PointVector n from
        mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z) (u i), w i)) = 0 := by
  rcases exists_outer_eq G z with ⟨a, he, ha, hincl, hA⟩ | ⟨a, he, ha, hincl, hA⟩
  · rw [hincl, seamExtendedEta_inl_seam G c₁ c₂ p eta ha hy]
    rfl
  · rw [mfderiv_incl_of_outer_inr G he, hincl, seamExtendedEta_inr_seam G c₁ c₂ p eta ha hy]
    refine Eq.trans ?_ (gf₂.isPropagator.2.1 a (hA.1 hz) (seamPointSnd G (p y))
      (fun h => ha ⟨p y, h.symm⟩)
      (fun i => mfderiv (𝓡 n) (𝓡 n) G.outer z (u i))
      fun i => seamTangentSnd G (p y) (footTangent G p y (w i)))
    refine congrArg (fun f => (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from
      c₂.gaugeData.eta (P₂.incl a, seamPointSnd G (p y))) f) (funext fun i => Prod.ext ?_ rfl)
    exact inverse_apply_of_bijective (bijective_foldTangentSnd G _) _

/-- The first point on the seam, the second on the second part of the boundary. -/
theorem seamExtendedEta_incl_snd_eq_zero {z : P.N} (hz : z ∈ P.bPart) {x : P.M}
    (hx : x ∈ range G.seam) (u : Fin n → SeamVector n) (w : Fin n → PointVector n) :
    (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from
        seamExtendedEta G c₁ c₂ p eta (x, P.incl z))
      (fun i => (w i, (show SeamVector n →L[ℝ] PointVector n from
        mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z) (u i))) = 0 := by
  rcases exists_outer_eq G z with ⟨a, he, ha, hincl, hA⟩ | ⟨a, he, ha, hincl, hA⟩
  · rw [mfderiv_incl_of_outer_inl G he, hincl, seamExtendedEta_seam_inl G c₁ c₂ p eta hx ha]
    refine Eq.trans ?_ (gf₁.isPropagator.2.2.1 a (fun h => hz (hA.2 h))
      (seamPointFst G (p x)) (fun h => ha ⟨p x, h⟩)
      (fun i => mfderiv (𝓡 n) (𝓡 n) G.outer z (u i))
      fun i => seamTangentFst G (p x) (footTangent G p x (w i)))
    refine congrArg (fun f => (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from
      c₁.gaugeData.eta (seamPointFst G (p x), P₁.incl a)) f) (funext fun i => Prod.ext rfl ?_)
    exact inverse_apply_of_bijective (bijective_foldTangentFst G _) _
  · rw [hincl, seamExtendedEta_seam_inr G c₁ c₂ p eta hx ha]
    rfl

variable {G c₁ c₂}

/-- **With its values on the seam the joined propagator vanishes on the parts of the boundary.** -/
theorem IsJoinedForms.vanishesOnParts_seamExtendedEta
    (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta) :
    VanishesOnParts P univ (seamExtendedEta G c₁ c₂ p eta) := by
  have hoff : ∀ z : P.N, P.incl z ∉ range G.seam := fun z => by
    rcases exists_outer_eq G z with ⟨a, -, ha, hincl, -⟩ | ⟨a, -, ha, hincl, -⟩ <;> rw [hincl]
    exacts [inl_notMem_preimage_seam G ha, inr_notMem_preimage_seam G ha]
  refine ⟨fun z hz y hne _ => ContinuousAlternatingMap.ext fun v => ?_,
    fun z hz x hne _ => ContinuousAlternatingMap.ext fun v => ?_⟩
  · refine (Manifold.pullback_apply _ _ _ _).trans ?_
    rw [mfderiv_prodMap (p := (z, y)) (P.smooth_incl.mdifferentiableAt (by simp))
      mdifferentiableAt_id, mfderiv_id]
    by_cases hy : y ∈ range G.seam
    · exact seamExtendedEta_incl_fst_eq_zero G c₁ c₂ p hz hy (fun i => (v i).1) fun i => (v i).2
    · refine Eq.trans ?_ (hJ.eta_incl_fst_eq_zero hz hy hne (fun i => (v i).1) fun i => (v i).2)
      exact congrArg (fun f : (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ => f _)
        (seamExtendedEta_off G c₁ c₂ p eta (hoff z) hy)
  · refine (Manifold.pullback_apply _ _ _ _).trans ?_
    rw [mfderiv_prodMap (p := (x, z)) mdifferentiableAt_id
      (P.smooth_incl.mdifferentiableAt (by simp)), mfderiv_id]
    by_cases hx : x ∈ range G.seam
    · exact seamExtendedEta_incl_snd_eq_zero G c₁ c₂ p hz hx (fun i => (v i).2) fun i => (v i).1
    · refine Eq.trans ?_ (hJ.eta_incl_snd_eq_zero hz hx hne (fun i => (v i).2) fun i => (v i).1)
      exact congrArg (fun f : (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ => f _)
        (seamExtendedEta_off G c₁ c₂ p eta hx (hoff z))

end QuantisationTheory.BVBFV

end
