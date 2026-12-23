/-
The mirror image of the skein relations: reversing the orientation of the manifold.
-/
import Canon.Skein.Module
import Canon.Lemmas.Skein.OrientedBall
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Skein.Pictures
import Canon.Lemmas.Manifold.Orientation.Neg
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Reversing the orientation exchanges the two smoothings

The reflection `(x, y, z) ↦ (-x, y, z)` of `ℝ³` maps the standard crossing onto itself, exchanges
its two smoothings and reverses the orientation.  Hence a skein triple `(L₊, L₀, L∞)` of an
oriented manifold is a skein triple `(L₊, L∞, L₀)` of the manifold with the reversed orientation,
and the skein module of the reversed manifold at `A` is the skein module of the manifold at
`A⁻¹`, by the identity on framed links.

## Main definitions and results

* `Skein.crossingMirror`: the reflection `(x, y, z) ↦ (-x, y, z)` of `ℝ³`.
* `Skein.reverses_crossingMirror`: it reverses the standard orientation.
* `Skein.image_crossingMirror_crossingTangle`, `Skein.image_crossingMirror_zeroSmoothing`,
  `Skein.image_crossingMirror_inftySmoothing`, `Skein.image_crossingMirror_standardAnnulus`: its
  effect on the standard pictures.
* `Skein.IsOrientedBall.comp_crossingMirror`: an oriented coordinate ball of the reversed
  manifold, composed with the reflection, is an oriented coordinate ball of the manifold.
* `Skein.isSkeinTriple_neg_iff`: `IsSkeinTriple (-o) L₊ L₀ L∞ ↔ IsSkeinTriple o L₊ L∞ L₀`.
* `Skein.isTrivialUnion_neg_iff`: unions with a trivial framed knot do not depend on the
  orientation.
* `Skein.skeinSubmodule_neg`: `skeinSubmodule (-o) R A = skeinSubmodule o R A⁻¹`.
* `Skein.SkeinModule.negEquiv`: the linear equivalence between the skein module of the reversed
  manifold at `A` and the skein module of the manifold at `A⁻¹`, fixing the classes of framed
  links.
* `Skein.SkeinModule.mk_skeinTriple_neg`: in the skein module of the reversed manifold,
  `[L₊] = A [L∞] + A⁻¹ [L₀]` for a skein triple `(L₊, L₀, L∞)` of the manifold.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-- The matrix of the reflection of `ℝ³` in the plane `x = 0`. -/
def crossingMirrorMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1, 0, 0; 0, 1, 0; 0, 0, 1]

/-- The reflection has determinant `-1`. -/
theorem det_crossingMirrorMatrix : crossingMirrorMatrix.det = -1 := by
  simp [crossingMirrorMatrix, Matrix.det_fin_three]

/-- The reflection of `ℝ³` in the plane `x = 0`, as a linear map: it sends `(x, y, z)` to
`(-x, y, z)`. -/
def crossingMirrorLin : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Matrix.toLpLin 2 2 crossingMirrorMatrix

/-- The reflection has determinant `-1` as a linear map. -/
theorem det_crossingMirrorLin : LinearMap.det crossingMirrorLin = -1 := by
  unfold crossingMirrorLin
  rw [Matrix.toLpLin_eq_toLin, LinearMap.det_toLin, det_crossingMirrorMatrix]

/-- The reflection sends `(x, y, z)` to `(-x, y, z)`. -/
theorem crossingMirrorLin_apply (p : EuclideanSpace ℝ (Fin 3)) :
    crossingMirrorLin p = !₂[-p 0, p 1, p 2] := by
  ext k
  fin_cases k <;>
    simp [crossingMirrorLin, crossingMirrorMatrix, Matrix.toLpLin_apply, dotProduct,
      Fin.sum_univ_three]

/-- The reflection of `ℝ³` in the plane `x = 0`, `(x, y, z) ↦ (-x, y, z)`, as a continuous
linear equivalence. -/
def crossingMirror : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (LinearMap.equivOfDetNeZero crossingMirrorLin
    (by rw [det_crossingMirrorLin]; norm_num)).toContinuousLinearEquiv

/-- The reflection sends `(x, y, z)` to `(-x, y, z)`. -/
theorem crossingMirror_apply (p : EuclideanSpace ℝ (Fin 3)) :
    crossingMirror p = !₂[-p 0, p 1, p 2] :=
  crossingMirrorLin_apply p

/-- The reflection is an involution. -/
theorem crossingMirror_crossingMirror (p : EuclideanSpace ℝ (Fin 3)) :
    crossingMirror (crossingMirror p) = p := by
  rw [crossingMirror_apply, crossingMirror_apply]
  ext k
  fin_cases k <;> simp

/-- The reflection is its own inverse. -/
theorem crossingMirror_symm_apply (p : EuclideanSpace ℝ (Fin 3)) :
    crossingMirror.symm p = !₂[-p 0, p 1, p 2] := by
  rw [ContinuousLinearEquiv.symm_apply_eq, ← crossingMirror_apply, crossingMirror_crossingMirror]

/-- The image of a set under the reflection, as a set of points. -/
theorem image_crossingMirror (S : Set (EuclideanSpace ℝ (Fin 3))) :
    crossingMirror '' S = {p | !₂[-p 0, p 1, p 2] ∈ S} := by
  ext p
  rw [ContinuousLinearEquiv.image_eq_preimage_symm]
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, crossingMirror_symm_apply]

/-- The reflection reverses the standard orientation of `ℝ³`. -/
theorem reverses_crossingMirror :
    (Manifold.Orientation.euclidean 3).Reverses (Manifold.Orientation.euclidean 3)
      crossingMirror := by
  have h := Manifold.Orientation.preserves_ofModel_continuousLinearEquiv crossingMirror
    (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation)
  have hmap : Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))
      crossingMirror.toLinearEquiv
      (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) =
      -Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation := by
    rw [Orientation.map_eq_neg_iff_det_neg _ _ (by simp)]
    have : (crossingMirror.toLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = crossingMirrorLin := by
      ext p : 1
      rfl
    rw [this, det_crossingMirrorLin]
    norm_num
  rw [hmap] at h
  exact h

/-- The reflection maps the standard cube into itself. -/
theorem crossingMirror_mem_standardBall {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) :
    crossingMirror p ∈ standardBall := by
  intro k
  rw [crossingMirror_apply]
  fin_cases k
  · simpa using hp 0
  · simpa using hp 1
  · simpa using hp 2

/-- The reflection maps the standard cube onto itself. -/
theorem image_crossingMirror_standardBall : crossingMirror '' standardBall = standardBall := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact crossingMirror_mem_standardBall hp
  · intro p hp
    exact ⟨crossingMirror p, crossingMirror_mem_standardBall hp, crossingMirror_crossingMirror p⟩

/-- The reflection maps the standard crossing onto itself: it reverses the direction of the upper
strand and turns the lower band over. -/
theorem image_crossingMirror_crossingTangle :
    crossingMirror '' crossingTangle = crossingTangle := by
  rw [image_crossingMirror]
  ext p
  simp only [crossingTangle, Set.mem_ofPred_eq, Set.mem_union]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  rw [hill_neg, abs_neg]

/-- The reflection carries the `0`-smoothing onto the `∞`-smoothing. -/
theorem image_crossingMirror_zeroSmoothing : crossingMirror '' zeroSmoothing = inftySmoothing := by
  rw [image_crossingMirror]
  ext p
  simp only [zeroSmoothing, inftySmoothing, Set.mem_ofPred_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  rw [show p 1 - -p 0 = p 0 + p 1 by ring, show -p 0 + p 1 = p 1 - p 0 by ring]

/-- The reflection carries the `∞`-smoothing onto the `0`-smoothing. -/
theorem image_crossingMirror_inftySmoothing : crossingMirror '' inftySmoothing = zeroSmoothing := by
  rw [← image_crossingMirror_zeroSmoothing, ← Set.image_comp]
  have : (crossingMirror ∘ crossingMirror : EuclideanSpace ℝ (Fin 3) → _) = id :=
    funext crossingMirror_crossingMirror
  rw [this, Set.image_id]

/-- The reflection maps the standard flat annulus onto itself. -/
theorem image_crossingMirror_standardAnnulus :
    crossingMirror '' standardAnnulus = standardAnnulus := by
  rw [image_crossingMirror]
  ext p
  simp only [standardAnnulus, Set.mem_ofPred_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  rw [neg_mul_neg]

/-- The reflection reverses the direction of the upper band of the standard crossing. -/
theorem crossingMirror_overStrip (t s : ℝ) :
    crossingMirror (overStrip (t, s)) = overStrip (-t, s) := by
  rw [crossingMirror_apply]
  ext k
  fin_cases k <;> simp [overStrip, hill_neg]

/-- The reflection turns the lower band of the standard crossing over. -/
theorem crossingMirror_underStrip (t s : ℝ) :
    crossingMirror (underStrip (t, s)) = underStrip (t, -s) := by
  rw [crossingMirror_apply]
  ext k
  fin_cases k <;> simp [underStrip, neg_div]

/-- The image of a picture in the standard cube under a map composed with the reflection is the
image of the reflected picture. -/
theorem image_comp_crossingMirror {M : Type*} (φ : EuclideanSpace ℝ (Fin 3) → M)
    (S : Set (EuclideanSpace ℝ (Fin 3))) :
    (φ ∘ crossingMirror) '' (S ∩ standardBall) = φ '' (crossingMirror '' S ∩ standardBall) := by
  rw [Set.image_comp, Set.image_inter crossingMirror.injective, image_crossingMirror_standardBall]

/-- The image of the standard cube under a map composed with the reflection. -/
theorem image_comp_crossingMirror_standardBall {M : Type*} (φ : EuclideanSpace ℝ (Fin 3) → M) :
    (φ ∘ crossingMirror) '' standardBall = φ '' standardBall := by
  rw [Set.image_comp, image_crossingMirror_standardBall]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- An oriented coordinate ball of the manifold with the reversed orientation, composed with the
reflection of `ℝ³`, is an oriented coordinate ball of the manifold. -/
theorem IsOrientedBall.comp_crossingMirror {o : Manifold.Orientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall (-o) φ) :
    IsOrientedBall o (φ ∘ crossingMirror) := by
  obtain ⟨h1, h2, h3⟩ := hφ
  have h2' : (-Manifold.Orientation.euclidean 3).Preserves o φ := by
    rw [← Manifold.Orientation.preserves_neg_neg_iff, Manifold.Orientation.neg_neg]
    exact h2
  refine ⟨h1.comp crossingMirror.contDiff.contMDiff, fun x => ?_, ?_⟩
  · have hd1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ (crossingMirror x) :=
      h1.mdifferentiableAt (by simp)
    have hd2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        crossingMirror x :=
      (crossingMirror.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)
    exact (h2' (crossingMirror x)).comp (reverses_crossingMirror x) hd1 hd2
  · intro p hp q hq hpq
    exact crossingMirror.injective
      (h3 (crossingMirror_mem_standardBall hp) (crossingMirror_mem_standardBall hq) hpq)

/-- Reversing the orientation of the manifold exchanges the two smoothings: a skein triple
`(L₊, L₀, L∞)` for the reversed orientation is a skein triple `(L₊, L∞, L₀)` for the
orientation. -/
theorem IsSkeinTriple.of_neg {o : Manifold.Orientation I M} {Lp L0 Li : FramedLink I M}
    (h : IsSkeinTriple (-o) Lp L0 Li) : IsSkeinTriple o Lp Li L0 := by
  obtain ⟨φ, hφ, ⟨n, b, hb, hLb, hover, hunder⟩, hp, h0, hi, hd0, hdi⟩ := h
  refine ⟨φ ∘ crossingMirror, hφ.comp_crossingMirror, ⟨n, b, hb, hLb, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact hover.of_eq_reverse fun t s => by
      rw [Function.comp_apply, crossingMirror_overStrip]
  · exact hunder.of_eq_flip fun t s => by
      rw [Function.comp_apply, crossingMirror_underStrip]
  · rw [image_comp_crossingMirror_standardBall, image_comp_crossingMirror,
      image_crossingMirror_crossingTangle]
    exact hp
  · rw [image_comp_crossingMirror_standardBall, image_comp_crossingMirror,
      image_crossingMirror_zeroSmoothing]
    exact hi
  · rw [image_comp_crossingMirror_standardBall, image_comp_crossingMirror,
      image_crossingMirror_inftySmoothing]
    exact h0
  · rw [image_comp_crossingMirror_standardBall]
    exact hdi
  · rw [image_comp_crossingMirror_standardBall]
    exact hd0

/-- Reversing the orientation of the manifold exchanges the two smoothings of a skein triple. -/
theorem isSkeinTriple_neg_iff {o : Manifold.Orientation I M} {Lp L0 Li : FramedLink I M} :
    IsSkeinTriple (-o) Lp L0 Li ↔ IsSkeinTriple o Lp Li L0 :=
  ⟨IsSkeinTriple.of_neg, fun h => IsSkeinTriple.of_neg (o := -o) (by
    rw [Manifold.Orientation.neg_neg]
    exact h)⟩

/-- A union with a trivial framed knot for the reversed orientation is one for the
orientation. -/
theorem IsTrivialUnion.of_neg {o : Manifold.Orientation I M} {L L' : FramedLink I M}
    (h : IsTrivialUnion (-o) L L') : IsTrivialUnion o L L' := by
  obtain ⟨φ, hφ, hdisj, hL'⟩ := h
  refine ⟨φ ∘ crossingMirror, hφ.comp_crossingMirror, ?_, ?_⟩
  · rw [image_comp_crossingMirror_standardBall]
    exact hdisj
  · rw [Set.image_comp, image_crossingMirror_standardAnnulus]
    exact hL'

/-- Unions with a trivial framed knot do not depend on the orientation of the manifold. -/
theorem isTrivialUnion_neg_iff {o : Manifold.Orientation I M} {L L' : FramedLink I M} :
    IsTrivialUnion (-o) L L' ↔ IsTrivialUnion o L L' :=
  ⟨IsTrivialUnion.of_neg, fun h => IsTrivialUnion.of_neg (o := -o) (by
    rw [Manifold.Orientation.neg_neg]
    exact h)⟩

variable (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ)

/-- The skein relators of the manifold with the reversed orientation at `A` are the skein
relators of the manifold at `A⁻¹`. -/
theorem skeinRelators_neg : skeinRelators (-o) R A = skeinRelators o R A⁻¹ := by
  ext x
  rw [SkeinModule.mem_skeinRelators, SkeinModule.mem_skeinRelators, inv_inv]
  constructor
  · rintro (⟨Lp, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩)
    · exact Or.inl ⟨Lp, Li, L0, isSkeinTriple_neg_iff.1 h, sub_right_comm _ _ _⟩
    · exact Or.inr ⟨L, L', isTrivialUnion_neg_iff.1 h, by rw [add_comm (_ * _) (_ * _)]⟩
  · rintro (⟨Lp, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩)
    · exact Or.inl ⟨Lp, Li, L0, isSkeinTriple_neg_iff.2 h, sub_right_comm _ _ _⟩
    · exact Or.inr ⟨L, L', isTrivialUnion_neg_iff.2 h, by rw [add_comm (_ * _) (_ * _)]⟩

/-- The submodule of skein relations of the manifold with the reversed orientation at `A` is the
submodule of skein relations of the manifold at `A⁻¹`. -/
theorem skeinSubmodule_neg : skeinSubmodule (-o) R A = skeinSubmodule o R A⁻¹ := by
  unfold skeinSubmodule
  rw [skeinRelators_neg]

/-- The skein module of the manifold with the reversed orientation at `A` is the skein module of
the manifold at `A⁻¹`: the linear equivalence which sends the class of every framed link to the
class of the same framed link. -/
def SkeinModule.negEquiv : SkeinModule (-o) R A ≃ₗ[R] SkeinModule o R A⁻¹ :=
  Submodule.quotEquivOfEq _ _ (skeinSubmodule_neg o R A)

/-- The equivalence between the skein module of the manifold with the reversed orientation at `A`
and the skein module of the manifold at `A⁻¹` fixes the classes of framed links. -/
theorem SkeinModule.negEquiv_mk (L : FramedLink I M) :
    SkeinModule.negEquiv o R A (SkeinModule.mk (-o) R A L) = SkeinModule.mk o R A⁻¹ L :=
  rfl

/-- The inverse equivalence fixes the classes of framed links. -/
theorem SkeinModule.negEquiv_symm_mk (L : FramedLink I M) :
    (SkeinModule.negEquiv o R A).symm (SkeinModule.mk o R A⁻¹ L) = SkeinModule.mk (-o) R A L :=
  rfl

/-- The skein relation read in the manifold with the reversed orientation: for a skein triple
`(L₊, L₀, L∞)` of the manifold, `[L₊] = A [L∞] + A⁻¹ [L₀]` in the skein module of the reversed
manifold. -/
theorem SkeinModule.mk_skeinTriple_neg {Lp L0 Li : FramedLink I M} (h : IsSkeinTriple o Lp L0 Li) :
    SkeinModule.mk (-o) R A Lp =
      (A : R) • SkeinModule.mk (-o) R A Li + ((A⁻¹ : Rˣ) : R) • SkeinModule.mk (-o) R A L0 :=
  SkeinModule.mk_skeinTriple (-o) R A (isSkeinTriple_neg_iff.2 h)

end Skein
