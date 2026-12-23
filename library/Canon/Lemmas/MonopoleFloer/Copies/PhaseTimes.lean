/-
The pairs along copies which are run through in different times.
-/
import Canon.Lemmas.MonopoleFloer.Copies.PhasedFamilies
import Canon.Lemmas.SeibergWitten.LargeField.MeanValueFamily
import Canon.Lemmas.SeibergWitten.TransportPhase

/-!
# Copies in different times

Along an isotopy of copies the spinors follow the frames by parallel transport. So the pairs at the
end do not depend on the time in which the copies are run through.

## Main result

* `FurtherProofs.MonopoleKnot.IsPhasedFamily.eq_of_time`
-/

open scoped ContDiff Manifold Matrix Quaternion
open Set Manifold MonopoleFloer SeibergWitten SeibergWitten.LargeField

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : ℝ → Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (hE : IsFrameFamily e) (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e 0) univ)
  {Φ : ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
  (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Y => Φ p.1 p.2)

/-- The components of a frame which is carried back. -/
private def backCoeff (Φ : ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y) (x : Y) (u : ℝ) (i j : Fin 3) : ℝ :=
  he.coeff j ((Φ u).symm (Φ u x)) (mfderiv (𝓡 3) (𝓡 3) (Φ u).symm (Φ u x) (e u i (Φ u x)))

include hE hΦ in
private theorem contDiff_backCoeff [T2Space Y] (x : Y) (i j : Fin 3) :
    ContDiff ℝ ∞ fun u => backCoeff he Φ x u i j := by
  let η : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ :=
    ofFrame he fun k _ => (Pi.single j (1 : ℝ) : Fin 3 → ℝ) k
  have hη (y : Y) (v : TangentSpace (𝓡 3) y) : η y (fun _ => v) = he.coeff j y v :=
    (ofFrame_apply he _ _ v).trans (by simp [Pi.single_apply])
  have h0 : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Y => (Φ p.1).symm p.2 := fun _ =>
    contMDiffAt_symm_family hΦ BoundarylessManifold.isInteriorPoint
  have h1 (k : Fin 3) := HeegaardPlug.contMDiff_pullback_family
    (isSmoothForm_ofFrame he (a := fun k _ => (Pi.single j (1 : ℝ) : Fin 3 → ℝ) k)
      fun _ => contMDiff_const) (θ := fun s => (Φ s).symm) h0
        (contMDiffOn_univ.1 (he.contMDiffOn k))
  have h2 : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod (𝓡 3)) ∞ fun u : ℝ => (u, Φ u x) :=
    contMDiff_id.prodMk (hΦ.comp (contMDiff_id.prodMk contMDiff_const))
  refine contMDiff_iff_contDiff.1 ((contMDiff_finsetSum (t := Finset.univ) fun k _ =>
    ((hE.frameMatrix he i k).comp h2).mul ((h1 k).comp h2)).congr fun u => ?_)
  let L (v : EuclideanSpace ℝ (Fin 3)) : ℝ := he.coeff j ((Φ u).symm (Φ u x))
    (mfderiv (𝓡 3) (𝓡 3) (Φ u).symm (Φ u x) v)
  have h4 (c : Fin 3 → ℝ) (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
      L (∑ k, c k • v k) = ∑ k, c k * L (v k) := by
    refine (congrArg (he.coeff j _) (map_sum (mfderiv (𝓡 3) (𝓡 3) (Φ u).symm (Φ u x)) _
      _)).trans ((map_sum (he.coeff j _) _ _).trans (Finset.sum_congr rfl fun k _ => ?_))
    exact (congrArg (he.coeff j _) (map_smul _ _ _)).trans (map_smul _ _ _)
  exact (congrArg L (sum_frameMatrix_smul he (e u) i (Φ u x)).symm).trans
    ((h4 _ _).trans (Finset.sum_congr rfl fun k _ => congrArg (_ * ·) (hη _ _).symm))

/-- The rotations along copies are the coefficients of the frames. -/
private theorem rotation_eq_backCoeff {u : ℝ} {R : Y → Matrix (Fin 3) (Fin 3) ℝ}
    (hR : ∀ y i, mfderiv (𝓡 3) (𝓡 3) (Φ u).symm y (e u i y) = ∑ k, R y i k • e 0 k ((Φ u).symm y))
    (x : Y) (i j : Fin 3) : R (Φ u x) i j = backCoeff he Φ x u i j :=
  (he.coeff_sum_smul (mem_univ ((Φ u).symm (Φ u x))) (R (Φ u x) i) j).symm.trans
    (congrArg (he.coeff j ((Φ u).symm (Φ u x))) (hR (Φ u x) i)).symm

include hE he hΦ in
/-- **The pairs along copies do not depend on the time** in which the copies are run through. -/
theorem IsPhasedFamily.eq_of_time [T2Space Y] {m : Y → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) {ψ ψ' : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ' : ContDiff ℝ ∞ ψ') (h0 : ψ 0 = 0) (h0' : ψ' 0 = 0) (h1 : ψ 1 = ψ' 1) {ξ ξ' : ℝ → Y → ℝ}
    (hξ : ξ 1 = ξ' 1) {I I' : ℝ → PairIso Y Y}
    (h : IsPhasedFamily m (fun v => e (ψ v)) (fun v => Φ (ψ v)) ξ I)
    (h' : IsPhasedFamily m (fun v => e (ψ' v)) (fun v => Φ (ψ' v)) ξ' I') :
    (I 1).map = (I' 1).map ∧ (I 1).form = (I' 1).form ∧ (I 1).spinor = (I' 1).spinor := by
  obtain ⟨R, -, hR, hf, hs⟩ := h.exists_rotation
  obtain ⟨R', -, hR', hf', hs'⟩ := h'.exists_rotation
  simp only [h0] at hR
  simp only [h0'] at hR'
  have h2 (v : ℝ) (x : Y) (i j : Fin 3) : R v (Φ (ψ v) x) i j = backCoeff he Φ x (ψ v) i j :=
    rotation_eq_backCoeff he (hR v) x i j
  have h2' (v : ℝ) (x : Y) (i j : Fin 3) : R' v (Φ (ψ' v) x) i j = backCoeff he Φ x (ψ' v) i j :=
    rotation_eq_backCoeff he (hR' v) x i j
  have h3 : R 1 = R' 1 := funext fun y => Matrix.ext fun i j => by
    have h3 := h2 1 ((Φ (ψ 1)).symm y) i j
    have h4 := h2' 1 ((Φ (ψ 1)).symm y) i j
    rw [← h1] at h4
    rw [(Φ (ψ 1)).apply_symm_apply] at h3 h4
    exact h3.trans h4.symm
  have h4 (x : Y) : turnAlong (fun r => (R r (Φ (ψ r) x))ᵀ *ᵥ m (Φ (ψ r) x)) 1 =
      turnAlong (fun r => (R' r (Φ (ψ' r) x))ᵀ *ᵥ m (Φ (ψ' r) x)) 1 := by
    let n (u : ℝ) (j : Fin 3) : ℝ := ∑ i, backCoeff he Φ x u i j * m (Φ u x) i
    have hn : ContDiff ℝ ∞ n := contDiff_pi.2 fun j => ContDiff.sum fun i _ =>
      (contDiff_backCoeff hE he hΦ x i j).mul (contMDiff_iff_contDiff.1
        ((contMDiff_pi_space.1 hm i).comp (hΦ.comp (contMDiff_id.prodMk contMDiff_const))))
    have h4 : (fun r => (R r (Φ (ψ r) x))ᵀ *ᵥ m (Φ (ψ r) x)) = fun r => n (ψ r) :=
      funext₂ fun r j => by simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, h2, n]
    have h5 : (fun r => (R' r (Φ (ψ' r) x))ᵀ *ᵥ m (Φ (ψ' r) x)) = fun r => n (ψ' r) :=
      funext₂ fun r j => by simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, h2', n]
    rw [h4, h5, turnAlong_comp hn hψ h0, turnAlong_comp hn hψ' h0', h1]
  refine ⟨?_, funext fun y => ContinuousLinearEquiv.ext (funext fun a => ?_),
    funext fun y => ContinuousLinearEquiv.ext (funext fun p => ?_)⟩
  · rw [h.map_eq, h'.map_eq, h1]
  · rw [hf, hf', h3]
  · obtain ⟨x, rfl⟩ := (Φ (ψ 1)).surjective y
    have h5 := hs' 1 x p
    rw [← h1, ← h3, ← h4, ← hξ] at h5
    exact (hs 1 x p).trans h5.symm

end FurtherProofs.MonopoleKnot
