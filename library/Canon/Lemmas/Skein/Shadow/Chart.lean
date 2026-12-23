/-
Skein triples through a covering by three-space, in a skew affine chart.
-/
import Canon.Lemmas.Skein.Shadow.Basic
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Skein triples in a skew affine chart upstairs

Let `π : ℝ³ → M` be a covering of an oriented 3-manifold with deck lattice `ℤ² × 0`
(`Skein.IsLatticeCover`).  The affine chart `Skein.Shadow.skewChart q₀ u v η` with `u`, `v` a
positive basis of the plane and `η > 0`, injective modulo the lattice on the standard ball, gives
the oriented coordinate ball `p ↦ π (skewChart q₀ u v η p)` of `M`.  A family of bands upstairs
which is in standard position in this chart (`Skein.Shadow.IsStandardAt`), together with two
sets which are the standard smoothings in the chart and agree with the bands outside, gives a
skein triple of `M`.

## Main results

* `Skein.Shadow.contDiff_skewChart`, `Skein.Shadow.det_fderiv_skewChart`: the chart is smooth
  with Jacobian determinant `det u v * η`.
* `Skein.Shadow.IsStandardAt.isOrientedBall`: the oriented coordinate ball.
* `Skein.Shadow.IsStandardAt.isSkeinTriple`: the skein triple.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein

namespace Shadow

/-- The skew affine chart in coordinates. -/
theorem skewChart_apply (q₀ : EuclideanSpace ℝ (Fin 3)) (u v : ℝ × ℝ) (η : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    skewChart q₀ u v η p k =
      q₀ k + ![p 0 * u.1 + p 1 * v.1, p 0 * u.2 + p 1 * v.2, η * p 2] k := by
  fin_cases k <;> simp [skewChart]

/-- The skew affine chart is smooth. -/
theorem contDiff_skewChart (q₀ : EuclideanSpace ℝ (Fin 3)) (u v : ℝ × ℝ) (η : ℝ) :
    ContDiff ℝ ∞ (skewChart q₀ u v η) := by
  rw [contDiff_euclidean]
  intro k
  have h0 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 0 :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 1 :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  simp only [skewChart_apply]
  fin_cases k
  · exact contDiff_const.add ((h0.mul contDiff_const).add (h1.mul contDiff_const))
  · exact contDiff_const.add ((h0.mul contDiff_const).add (h1.mul contDiff_const))
  · exact contDiff_const.add (contDiff_const.mul h2)

/-- The derivative of the skew affine chart, in coordinates. -/
theorem fderiv_skewChart_apply (q₀ : EuclideanSpace ℝ (Fin 3)) (u v : ℝ × ℝ) (η : ℝ)
    (x w : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    fderiv ℝ (skewChart q₀ u v η) x w k =
      ![w 0 * u.1 + w 1 * v.1, w 0 * u.2 + w 1 * v.2, η * w 2] k := by
  have hd : DifferentiableAt ℝ (skewChart q₀ u v η) x :=
    (contDiff_skewChart q₀ u v η).differentiable (by simp) x
  have h1 := ((hasFDerivWithinAt_euclidean (t := univ)).1
    hd.hasFDerivAt.hasFDerivWithinAt k).hasFDerivAt Filter.univ_mem
  have hp : ∀ j : Fin 3, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x :=
    fun j => (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  fin_cases k
  · have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => skewChart q₀ u v η y 0)
        (u.1 • (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
          v.1 • (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x := by
      simp only [skewChart_apply]
      exact (((hp 0).mul_const u.1).add ((hp 1).mul_const v.1)).const_add _
    have h3 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L w) (h1.unique h2)
    simpa [mul_comm] using h3
  · have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => skewChart q₀ u v η y 1)
        (u.2 • (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
          v.2 • (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x := by
      simp only [skewChart_apply]
      exact (((hp 0).mul_const u.2).add ((hp 1).mul_const v.2)).const_add _
    have h3 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L w) (h1.unique h2)
    simpa [mul_comm] using h3
  · have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => skewChart q₀ u v η y 2)
        (η • (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x := by
      simp only [skewChart_apply]
      exact ((hp 2).const_mul η).const_add _
    have h3 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L w) (h1.unique h2)
    simpa using h3

/-- The Jacobian determinant of the skew affine chart. -/
theorem det_fderiv_skewChart (q₀ : EuclideanSpace ℝ (Fin 3)) (u v : ℝ × ℝ) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (fderiv ℝ (skewChart q₀ u v η) x).det = det u v * η := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe, fderiv_skewChart_apply]
  simp [det]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The skew affine chart of a family of bands in standard position, followed by the covering,
is an oriented coordinate ball downstairs. -/
theorem IsStandardAt.isOrientedBall {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π gridLattice) {o : Manifold.Orientation I M}
    (ho : (Manifold.Orientation.euclidean 3).Preserves o π) {n : ℕ}
    {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {q₀ : EuclideanSpace ℝ (Fin 3)}
    {u v : ℝ × ℝ} {η : ℝ} (hs : IsStandardAt b q₀ u v η) :
    IsOrientedBall o fun p => π (skewChart q₀ u v η p) := by
  have haff := contDiff_skewChart q₀ u v η
  refine ⟨hπ.1.comp haff.contMDiff, fun x => ?_, fun p hp q hq hpq => ?_⟩
  · have hdet : 0 < (fderiv ℝ (skewChart q₀ u v η) x).det := by
      rw [det_fderiv_skewChart]
      exact mul_pos hs.det_pos hs.pos
    have h1 := Manifold.Orientation.preservesAt_ofModel_of_det_pos
      (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) hdet
    exact Manifold.Orientation.PreservesAt.comp
      (f := skewChart q₀ u v η) (g := π) (x := x) (ho (skewChart q₀ u v η x)) h1
      (hπ.1.mdifferentiableAt (by simp)) (haff.contMDiff.mdifferentiableAt (by simp))
  · exact hs.injOn p hp q hq ((hπ.2.2.2 _ _).1 hpq)

/-- A skein triple through a covering of a 3-manifold by `ℝ³`, in a skew affine chart in which
the family of bands upstairs is in standard position: the link `L₊` is the image of the family;
in the chart cube the saturations of the two other sets upstairs are the standard smoothings;
and outside the saturation of the cube the three saturations agree. -/
theorem IsStandardAt.isSkeinTriple {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π gridLattice) {o : Manifold.Orientation I M}
    (ho : (Manifold.Orientation.euclidean 3).Preserves o π) {n : ℕ}
    {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hb : IsBandFamilyMod gridLattice b)
    {q₀ : EuclideanSpace ℝ (Fin 3)} {u v : ℝ × ℝ} {η : ℝ} (hs : IsStandardAt b q₀ u v η)
    {S0 Si : Set (EuclideanSpace ℝ (Fin 3))} {Lp L0 Li : FramedLink I M}
    (hLp : (Lp : Set M) = π '' bandSet b) (hL0 : (L0 : Set M) = π '' S0)
    (hLi : (Li : Set M) = π '' Si)
    (h0 : saturation gridLattice S0 ∩ skewChart q₀ u v η '' standardBall =
      skewChart q₀ u v η '' (zeroSmoothing ∩ standardBall))
    (hi : saturation gridLattice Si ∩ skewChart q₀ u v η '' standardBall =
      skewChart q₀ u v η '' (inftySmoothing ∩ standardBall))
    (hd0 : saturation gridLattice (bandSet b) \
        saturation gridLattice (skewChart q₀ u v η '' standardBall) =
      saturation gridLattice S0 \ saturation gridLattice (skewChart q₀ u v η '' standardBall))
    (hdi : saturation gridLattice (bandSet b) \
        saturation gridLattice (skewChart q₀ u v η '' standardBall) =
      saturation gridLattice Si \ saturation gridLattice (skewChart q₀ u v η '' standardBall)) :
    IsSkeinTriple o Lp L0 Li := by
  have himg : ∀ S : Set (EuclideanSpace ℝ (Fin 3)),
      (fun p => π (skewChart q₀ u v η p)) '' S = π '' (skewChart q₀ u v η '' S) :=
    fun S => (image_image π (skewChart q₀ u v η) S).symm
  refine ⟨fun p => π (skewChart q₀ u v η p), hs.isOrientedBall hπ ho,
    ⟨n, fun i p => π (b i p), hπ.isBandFamily hb, hLp.trans (bandSet_comp π b).symm, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, t₀, c, e, hc, he, h⟩ := hs.cross_over
    exact ⟨i, t₀, c, e, hc, he, fun t ht s hs' => (hπ.2.2.2 _ _).2 (h t ht s hs')⟩
  · obtain ⟨i, t₀, c, e, hc, he, h⟩ := hs.cross_under
    exact ⟨i, t₀, c, e, hc, he, fun t ht s hs' => (hπ.2.2.2 _ _).2 (h t ht s hs')⟩
  · rw [himg, himg, hLp, hπ.image_inter_image, hs.inter]
  · rw [himg, himg, hL0, hπ.image_inter_image, h0]
  · rw [himg, himg, hLi, hπ.image_inter_image, hi]
  · rw [himg, hLp, hL0]
    exact hπ.image_diff_image_eq hd0
  · rw [himg, hLp, hLi]
    exact hπ.image_diff_image_eq hdi

end Shadow

end Skein
