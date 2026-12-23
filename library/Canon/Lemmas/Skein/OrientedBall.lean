/-
Oriented coordinate balls of `ℝ³`: the identity, and the quarter turn of a coordinate ball.
-/
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Skein.TrivialKnot

/-!
# Oriented coordinate balls and the quarter turn

The standard pictures of the skein relations live in `ℝ³` and are carried into a manifold by
oriented coordinate balls.  This file gives the identity of `ℝ³` as an oriented coordinate ball,
and shows that an oriented coordinate ball may be turned by a quarter turn about the third
coordinate axis: the quarter turn preserves the standard orientation and the standard cube.

## Main definitions and results

* `Skein.quarterTurn`: the quarter turn `(x, y, z) ↦ (-y, x, z)` of `ℝ³`.
* `Skein.preserves_quarterTurn`: it preserves the standard orientation.
* `Skein.isOrientedBall_id`: the identity is an oriented coordinate ball of `ℝ³`.
* `Skein.IsOrientedBall.comp_quarterTurn`: an oriented coordinate ball composed with the quarter
  turn is an oriented coordinate ball.
* `Skein.inftySmoothing_eq_image_quarterTurn`, `Skein.zeroSmoothing_eq_image_quarterTurn`: the
  quarter turn exchanges the two smoothings of the standard crossing.
* `Skein.exists_isTrivialUnion_empty`: the image of the standard flat annulus under an oriented
  coordinate ball is a framed link, the union of the empty link with a trivial framed knot.
* `Skein.IsCrossStrip.of_eq_flip`, `Skein.IsCrossStrip.of_eq_reverse`: a band of a picture which
  is a lengthwise piece of a band stays one when it is run through with the other transverse
  direction, or backwards.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-- The matrix of the quarter turn of `ℝ³` about the third coordinate axis. -/
def quarterTurnMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -1, 0; 1, 0, 0; 0, 0, 1]

/-- The quarter turn has determinant `1`. -/
theorem det_quarterTurnMatrix : quarterTurnMatrix.det = 1 := by
  simp [quarterTurnMatrix, Matrix.det_fin_three]

/-- The quarter turn of `ℝ³` about the third coordinate axis, as a linear map: it sends
`(x, y, z)` to `(-y, x, z)`. -/
def quarterTurnLin : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Matrix.toLpLin 2 2 quarterTurnMatrix

/-- The quarter turn has determinant `1` as a linear map. -/
theorem det_quarterTurnLin : LinearMap.det quarterTurnLin = 1 := by
  unfold quarterTurnLin
  rw [Matrix.toLpLin_eq_toLin, LinearMap.det_toLin, det_quarterTurnMatrix]

/-- The quarter turn sends `(x, y, z)` to `(-y, x, z)`. -/
theorem quarterTurnLin_apply (p : EuclideanSpace ℝ (Fin 3)) :
    quarterTurnLin p = !₂[-p 1, p 0, p 2] := by
  ext k
  fin_cases k <;>
    simp [quarterTurnLin, quarterTurnMatrix, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]

/-- The quarter turn of `ℝ³` about the third coordinate axis, `(x, y, z) ↦ (-y, x, z)`, as a
continuous linear equivalence. -/
def quarterTurn : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (LinearMap.equivOfDetNeZero quarterTurnLin
    (by rw [det_quarterTurnLin]; exact one_ne_zero)).toContinuousLinearEquiv

/-- The quarter turn sends `(x, y, z)` to `(-y, x, z)`. -/
theorem quarterTurn_apply (p : EuclideanSpace ℝ (Fin 3)) :
    quarterTurn p = !₂[-p 1, p 0, p 2] :=
  quarterTurnLin_apply p

/-- The quarter turn maps the standard cube into itself. -/
theorem quarterTurn_mem_standardBall {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) :
    quarterTurn p ∈ standardBall := by
  intro k
  rw [quarterTurn_apply]
  fin_cases k
  · simpa using hp 1
  · simpa using hp 0
  · simpa using hp 2

/-- The quarter turn preserves the standard orientation of `ℝ³`. -/
theorem preserves_quarterTurn :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) quarterTurn := by
  have h := Manifold.Orientation.preserves_ofModel_continuousLinearEquiv quarterTurn
    (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation)
  have hmap : Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))
      quarterTurn.toLinearEquiv
      (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) =
      Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation := by
    rw [Orientation.map_eq_iff_det_pos _ _ (by simp)]
    have : (quarterTurn.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
        = quarterTurnLin := by
      ext p : 1
      rfl
    rw [this, det_quarterTurnLin]
    exact one_pos
  rw [hmap] at h
  exact h

/-- The inverse of the quarter turn sends `(x, y, z)` to `(y, -x, z)`. -/
theorem quarterTurn_symm_apply (p : EuclideanSpace ℝ (Fin 3)) :
    quarterTurn.symm p = !₂[p 1, -p 0, p 2] := by
  rw [ContinuousLinearEquiv.symm_apply_eq, quarterTurn_apply]
  ext k
  fin_cases k <;> simp

/-- The image of a set under the quarter turn, as a set of points. -/
theorem image_quarterTurn (S : Set (EuclideanSpace ℝ (Fin 3))) :
    quarterTurn '' S = {p | !₂[p 1, -p 0, p 2] ∈ S} := by
  ext p
  rw [ContinuousLinearEquiv.image_eq_preimage_symm]
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, quarterTurn_symm_apply]

/-- The quarter turn maps the standard cube onto itself. -/
theorem image_quarterTurn_standardBall : quarterTurn '' standardBall = standardBall := by
  rw [image_quarterTurn]
  ext p
  simp only [standardBall, Set.mem_ofPred_eq]
  constructor
  · intro h k
    fin_cases k
    · simpa using h 1
    · simpa using h 0
    · simpa using h 2
  · intro h k
    fin_cases k
    · simpa using h 1
    · simpa using h 0
    · simpa using h 2

/-- The quarter turn carries the `0`-smoothing onto the `∞`-smoothing. -/
theorem inftySmoothing_eq_image_quarterTurn : inftySmoothing = quarterTurn '' zeroSmoothing := by
  rw [image_quarterTurn]
  ext p
  simp only [zeroSmoothing, inftySmoothing, Set.mem_ofPred_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  rw [show -p 0 - p 1 = -(p 0 + p 1) by ring, abs_neg, show p 1 + -p 0 = p 1 - p 0 by ring]

/-- The quarter turn carries the `∞`-smoothing onto the `0`-smoothing. -/
theorem zeroSmoothing_eq_image_quarterTurn : zeroSmoothing = quarterTurn '' inftySmoothing := by
  rw [image_quarterTurn]
  ext p
  simp only [zeroSmoothing, inftySmoothing, Set.mem_ofPred_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  rw [show p 1 + -p 0 = p 1 - p 0 by ring, show -p 0 - p 1 = -(p 0 + p 1) by ring,
    smoothAbs_neg]

/-- The image of the standard cube under a map composed with the quarter turn. -/
theorem image_comp_quarterTurn_standardBall {M : Type*} (φ : EuclideanSpace ℝ (Fin 3) → M) :
    (φ ∘ quarterTurn) '' standardBall = φ '' standardBall := by
  rw [Set.image_comp, image_quarterTurn_standardBall]

/-- The image of a picture in the standard cube under a map composed with the quarter turn is
the image of the turned picture. -/
theorem image_comp_quarterTurn {M : Type*} (φ : EuclideanSpace ℝ (Fin 3) → M)
    (S : Set (EuclideanSpace ℝ (Fin 3))) :
    (φ ∘ quarterTurn) '' (S ∩ standardBall) = φ '' (quarterTurn '' S ∩ standardBall) := by
  rw [Set.image_comp, Set.image_inter quarterTurn.injective, image_quarterTurn_standardBall]

/-- A band of a standard picture which is a lengthwise piece of a band of a family stays one
when it is run through with the opposite transverse direction. -/
theorem IsCrossStrip.of_eq_flip {M : Type*} {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    {φ ψ : EuclideanSpace ℝ (Fin 3) → M} {σ σ' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsCrossStrip b φ σ) (hσ : ∀ t s, ψ (σ' (t, s)) = φ (σ (t, -s))) :
    IsCrossStrip b ψ σ' := by
  obtain ⟨i, t₀, c, e, hc, he, h⟩ := h
  refine ⟨i, t₀, c, -e, hc, by rwa [abs_neg], fun t ht s hs => ?_⟩
  rw [hσ, ← h t ht (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩, neg_mul, mul_neg]

/-- A band of a standard picture which is a lengthwise piece of a band of a family stays one
when it is run through backwards. -/
theorem IsCrossStrip.of_eq_reverse {M : Type*} {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    {φ ψ : EuclideanSpace ℝ (Fin 3) → M} {σ σ' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsCrossStrip b φ σ) (hσ : ∀ t s, ψ (σ' (t, s)) = φ (σ (-t, s))) :
    IsCrossStrip b ψ σ' := by
  obtain ⟨i, t₀, c, e, hc, he, h⟩ := h
  refine ⟨i, t₀, -c, e, neg_ne_zero.2 hc, he, fun t ht s hs => ?_⟩
  rw [hσ, ← h (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ s hs, neg_mul, mul_neg]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The identity is an oriented coordinate ball of `ℝ³` with its standard orientation. -/
theorem isOrientedBall_id :
    IsOrientedBall (Manifold.Orientation.euclidean 3) (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :=
  ⟨contMDiff_id, Manifold.Orientation.Preserves.id _, Set.injOn_id _⟩

/-- The image of the standard flat annulus under an oriented coordinate ball is a framed link,
and it is the union of the empty link with a trivial framed knot. -/
theorem exists_isTrivialUnion_empty [T2Space M] {o : Manifold.Orientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall o φ) :
    ∃ T : FramedLink I M, (T : Set M) = φ '' standardAnnulus ∧ IsTrivialUnion o ∅ T := by
  have hset : bandSet (fun _ : Fin 1 => fun p => φ (tiltedBand 0 p)) = φ '' standardAnnulus := by
    rw [bandSet_comp φ fun _ : Fin 1 => tiltedBand 0, bandSet_tiltedBand_zero]
  refine ⟨⟨φ '' standardAnnulus, 1, _, SkeinModule.isBandFamily_comp_tiltedBand hφ 0, hset.symm⟩,
    rfl, φ, hφ, by simp, ?_⟩
  show φ '' standardAnnulus = (∅ : Set M) ∪ φ '' standardAnnulus
  rw [Set.empty_union]

/-- An oriented coordinate ball turned by a quarter turn about the third coordinate axis is an
oriented coordinate ball. -/
theorem IsOrientedBall.comp_quarterTurn {o : Manifold.Orientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall o φ) :
    IsOrientedBall o (φ ∘ quarterTurn) := by
  obtain ⟨h1, h2, h3⟩ := hφ
  refine ⟨h1.comp quarterTurn.contDiff.contMDiff, fun x => ?_, ?_⟩
  · have hd1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ (quarterTurn x) :=
      h1.mdifferentiableAt (by simp)
    have hd2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        quarterTurn x :=
      (quarterTurn.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)
    exact (h2 (quarterTurn x)).comp (preserves_quarterTurn x) hd1 hd2
  · intro p hp q hq hpq
    exact quarterTurn.injective
      (h3 (quarterTurn_mem_standardBall hp) (quarterTurn_mem_standardBall hq) hpq)

end Skein
