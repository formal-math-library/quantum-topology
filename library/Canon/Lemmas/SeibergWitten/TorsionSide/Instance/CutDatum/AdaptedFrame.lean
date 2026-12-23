/-
A positive frame of a cut manifold adapted to the collars of its seams.
-/
import Canon.Lemmas.Manifold.FrameIdentification.LocalPullback
import Canon.Lemmas.SeibergWitten.Reduction.Main
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CutDatum.Pieces

/-!
# Frames adapted to seams

The coordinates of a datum on an end are positive, so those of the collar of a seam are positive
on the manifold.  Hence, once a manifold cut along tori has a positive frame, it has one which is
adapted to the collars of all seams.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.det_collarMatrix_seamCollar_pos`: the collars are positive.
* `SeibergWitten.TorsionSide.TorusCut.IsMatched.exists_adaptedFrame`: the frame.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Function Module Manifold

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut

open Cylinder

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}

/-- The differential of a side of a seam is that of the piece followed by the inclusion. -/
theorem mfderiv_sideMap (s : Fin C.numSeams × Bool) (y v : Fin 3 → ℝ) :
    (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.sideMap d s) y v : EuclideanSpace ℝ (Fin 3)) =
      mfderiv (𝓡 3) (𝓡 3) (C.incl (C.side s).1)
        ((P _).endMap (C.side s).2 ((d _).endCoord (C.side s).2) y)
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3)
          ((P _).endMap (C.side s).2 ((d _).endCoord (C.side s).2)) y v) := by
  have hΦ := (P _).isTorusCollar_endMap (C.side s).2 ((d _).endCoord (C.side s).2)
    ((d _).endCoord_two _) (|y 2| + 1)
  have h := ((C.isLocalDiffeomorph_incl (C.side s).1).mdifferentiable (by simp) _).hasMFDerivAt.comp y
    ((hΦ.contMDiffAt (mem_slab.2 (lt_add_one |y 2|))).mdifferentiableAt (by simp)).hasMFDerivAt
  exact congrArg (fun D : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) => D v) h.mfderiv

/-- **The collars of the seams are positive.** -/
theorem det_collarMatrix_seamCollar_pos
    {f : Fin 3 → (x : M.carrier) → TangentSpace (𝓡 3) x}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (hpos : ∀ x, ((hf.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = M.orientation.toFun x)
    (k : Fin C.numSeams) {w : ℝ} (hw : 1 < w) {y : Fin 3 → ℝ} (hy : y ∈ slab w) :
    0 < (collarMatrix hf (C.seamCollar d k) y).det := by
  have hΦ : IsTorusCollar (𝓡 3) (C.seamCollar d k) (C.seamPeriods d k) w :=
    IsMatched.isTorusCollar_seamCollar k w
  set z : Fin 3 → ℝ := Pi.single 2 1 with hz
  have hz2 : 0 < z 2 := by simp [z]
  have hzs : z ∈ slab w := by simpa [z, mem_slab] using hw
  -- the sign at height one, where the coordinates are those of the datum
  have hone : 0 < (collarMatrix hf (C.seamCollar d k) z).det := by
    set s : Fin C.numSeams × Bool := (k, false)
    set a := (C.side s).1
    obtain ⟨f', hf', happ⟩ := exists_scaledPullbackFrame (C.isLocalDiffeomorph_incl a) hf
      (a := fun _ _ => (1 : ℝ)) (fun _ => contMDiff_const) fun _ _ => one_ne_zero
    set p := (P a).endMap (C.side s).2 ((d a).endCoord (C.side s).2) z
    have hor := orientation_of_scaledPullback (C.preserves_incl a) hf hpos hf'
      (x := p) (a := fun _ => (1 : ℝ)) (by simp) fun i => happ p i
    have hF := det_frameMatrix_pos_of_orientation_eq hf' (d a).isFrame
      (finCongr finrank_euclideanSpace_fin.symm) p (hor.trans ((d a).orientation_eq p).symm)
    have hT : (axisTurn (direction (d a).isFrame (d a).endField p)).det = 1 := by
      have hx : 0 < (d a).exhaustion p := by
        rw [show p = (P a).endMap (C.side s).2 ((d a).endCoord (C.side s).2) z from rfl,
          (d a).exhaustion_endMap _ hz2]
        exact hz2
      exact (axisTurn_orthogonal ((d a).direction_two p hx)
        ((d a).isRotatedFlatRegion.sum_direction_sq p hx)).2
    have hmat : collarMatrix hf (C.seamCollar d k) z =
        axisTurn (direction (d a).isFrame (d a).endField p) *
          frameMatrix hf' (d a).frame p := by
      ext j l
      have hv : (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.seamCollar d k) z (Pi.single j 1) :
          EuclideanSpace ℝ (Fin 3)) = ∑ m, (axisTurn (direction (d a).isFrame (d a).endField p) *
            frameMatrix hf' (d a).frame p) j m • f m (C.seamCollar d k z) := by
        refine (mfderiv_sideMap s z _).trans ?_
        rw [(d a).mfderiv_endMap _ z hz2 j]
        have h1 : flatField (d a).isFrame (d a).endField j p = ∑ m,
            (axisTurn (direction (d a).isFrame (d a).endField p) *
              frameMatrix hf' (d a).frame p) j m • f' m p := by
          simp only [flatField, Matrix.mul_apply, Finset.sum_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← sum_frameMatrix_smul hf' (d a).frame q p, Finset.smul_sum]
          exact Finset.sum_congr rfl fun m _ => smul_smul _ _ _
        refine (congrArg (mfderiv (𝓡 3) (𝓡 3) (C.incl a) p) h1).trans ?_
        refine (map_sum (mfderiv (𝓡 3) (𝓡 3) (C.incl a) p) _ _).trans ?_
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [map_smul, happ, one_smul]
        rfl
      simp only [collarMatrix, Matrix.of_apply]
      exact (congrArg (hf.coeff l (C.seamCollar d k z)) hv).trans
        (hf.coeff_sum_smul (mem_univ _) _ l)
    rw [hmat, Matrix.det_mul, hT, one_mul]
    exact hF
  -- and everywhere, as the determinant does not vanish on the slab
  have hcont : ContinuousOn (fun v => (collarMatrix hf (C.seamCollar d k) v).det) (slab w) :=
    fun v hv => by
      simp only [Matrix.det_fin_three]
      have hc : ∀ i j, ContinuousWithinAt
          (fun u => collarMatrix hf (C.seamCollar d k) u i j) (slab w) v := fun i j =>
        (hΦ.contDiffAt_collarMatrix hf hv i j).continuousAt.continuousWithinAt
      exact (((((((hc 0 0).mul (hc 1 1)).mul (hc 2 2)).sub
        (((hc 0 0).mul (hc 1 2)).mul (hc 2 1))).sub (((hc 0 1).mul (hc 1 0)).mul (hc 2 2))).add
        (((hc 0 1).mul (hc 1 2)).mul (hc 2 0))).add (((hc 0 2).mul (hc 1 0)).mul (hc 2 1))).sub
        (((hc 0 2).mul (hc 1 1)).mul (hc 2 0))
  have hconv : Convex ℝ (slab w) := by
    rw [show slab w = (fun v : Fin 3 → ℝ => v 2) ⁻¹' Ioo (-w) w from by
      ext v
      exact (abs_lt : |v 2| < w ↔ _)]
    exact (convex_Ioo (-w) w).linear_preimage
      (LinearMap.proj 2 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ)
  by_contra hneg
  obtain ⟨v, hv, h0⟩ := hconv.isPreconnected.intermediate_value hy hzs hcont
    ⟨not_lt.1 hneg, hone.le⟩
  exact hΦ.det_collarMatrix_ne_zero hf hv h0

/-- **A positive frame adapted to all seams**, from a positive frame. -/
theorem IsMatched.exists_adaptedFrame (h : C.IsMatched d r)
    {f : Fin 3 → (x : M.carrier) → TangentSpace (𝓡 3) x}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (hpos : ∀ x, ((hf.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = M.orientation.toFun x) :
    ∃ (e : Fin 3 → (x : M.carrier) → TangentSpace (𝓡 3) x)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ),
      (∀ x, ((he.toBasisAt (mem_univ x)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation = M.orientation.toFun x) ∧
      ∀ k, ∃ φ, IsAdaptedFrame (𝓡 3) (C.seamCollar d k) (C.seamPeriods d k) 1 e φ := by
  obtain ⟨e, he, hdet, -, had⟩ := exists_isAdaptedFrame (ι := Fin C.numSeams)
    (fun _ => two_pos) (fun k => IsMatched.isTorusCollar_seamCollar (d := d) k 2)
    (fun i j hij => (h.disjoint_seamCollar hij).mono (image_subset_range _ _)
      (image_subset_range _ _)) hf
    fun k y hy => det_collarMatrix_seamCollar_pos hf hpos k one_lt_two hy
  refine ⟨e, he, fun x =>
    (orientation_eq_of_det_frameMatrix_pos _ hf he (hdet x)).trans (hpos x), fun k => ?_⟩
  obtain ⟨φ, hφ⟩ := had k
  exact ⟨φ, by simpa using hφ⟩

end SeibergWitten.TorsionSide.TorusCut

end
