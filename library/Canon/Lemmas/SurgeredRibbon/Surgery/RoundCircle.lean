/-
The surgery on a round circle with framing plus or minus one by a map that moves only points near
the disc of the circle.
-/
import Canon.CGP.SurgeryPresentation
import Canon.Lemmas.CGP.RoundSimilarity
import Canon.Lemmas.Export.CGP.SphereGluing.Moves
import Canon.Lemmas.Knot.LocallyPlanar
import Canon.Lemmas.Knot.StereoIsotopy
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.ShortProofs.SurgeryHQFT.SurgeryMapSource
import Canon.Lemmas.SurgeredRibbon.Round
import Canon.Lemmas.SurgeredRibbon.Surgery.SupportedTwist
import Canon.Lemmas.SurgeredRibbon.Surgery.TubeSupport
import Canon.SurgeredRibbon.RoundBand

/-!
# Surgery on a round circle, with support

Read in the 3-sphere, a round circle of space in a plane of constant first coordinate is the image
of the great circle under a rotation followed by a similarity.  So surgery on it with framing `±1`
gives the 3-sphere back, by a map that is the identity outside any given neighbourhood of the cube
around the circle.

## Main results

* `CGP.SphereSimilarity.diffeomorph`: a similarity as a diffeomorphism of the 3-sphere.
* `RibbonGraphB.exists_isSurgeryMap_roundCircle`
-/

open scoped Manifold ContDiff Topology
open Set Metric

noncomputable section

namespace CGP.SphereSimilarity

/-- The similarity `x ↦ k x + c` as a diffeomorphism of the 3-sphere. -/
def diffeomorph {k : ℝ} (hk : k ≠ 0) (c : EuclideanSpace ℝ (Fin 3)) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toFun := map c hk
  invFun := map (-(k⁻¹ • c)) (inv_ne_zero hk)
  left_inv := map_map _ _ hk (inv_ne_zero hk) fun x => by
    rw [smul_add, inv_smul_smul₀ hk, add_neg_cancel_right]
  right_inv := map_map _ _ (inv_ne_zero hk) hk fun x => by
    rw [smul_add, smul_inv_smul₀ hk, smul_neg, smul_inv_smul₀ hk, neg_add_cancel_right]
  contMDiff_toFun := contMDiff_map c hk
  contMDiff_invFun := contMDiff_map _ (inv_ne_zero hk)

theorem diffeomorph_stereoInv {k : ℝ} (hk : k ≠ 0) (c x : EuclideanSpace ℝ (Fin 3)) :
    diffeomorph hk c (Knot.stereoInv x) = Knot.stereoInv (k • x + c) :=
  map_stereoInv c hk x

/-- A similarity with a positive factor preserves the orientation of the 3-sphere. -/
theorem preserves_diffeomorph {k : ℝ} (hk : 0 < k) (c : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (diffeomorph hk.ne' c) := by
  have hrank : (1 : Cardinal) < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hpre : IsPreconnected (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    have := isPreconnected_iff_preconnectedSpace.1
      (isPreconnected_sphere hrank (0 : EuclideanSpace ℝ (Fin 4)) 1)
    exact isPreconnected_univ
  have hd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => k • x + c)
      (k • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) 0 :=
    ((hasFDerivAt_id _).const_smul k).add_const c
  refine fun y => Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
    (n := (∞ : WithTop ℕ∞)) (by simp) hpre
    (fun x _ => (diffeomorph hk.ne' c).isLocalDiffeomorph x)
    (mem_univ (Knot.stereoInv 0)) ?_ (mem_univ y)
  refine Manifold.Orientation.PreservesAt.of_semiconj
    (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_) (Knot.preserves_stereoInv 0)
    (Knot.preserves_stereoInv _) (diffeomorph_stereoInv hk.ne' c)
    hd.differentiableAt.mdifferentiableAt
    (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
    (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
    ((diffeomorph hk.ne' c).contMDiff.mdifferentiableAt (by simp))
  rw [hd.fderiv]
  simp [ContinuousLinearMap.det, hk]

end CGP.SphereSimilarity

namespace RibbonGraphB

open Knot.SphereTube Manifold3.UnknotSurgery

/-- The cyclic exchange of the first three coordinates of `ℝ⁴`. -/
def cycleCoords : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2)

theorem cycleCoords_apply (v : EuclideanSpace ℝ (Fin 4)) :
    cycleCoords v = !₂[v 2, v 0, v 1, v 3] := by
  ext i
  fin_cases i <;> exact congrArg v (by decide)

theorem det_cycleCoords : LinearMap.det (cycleCoords.toLinearEquiv :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1 := by
  have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (cycleCoords.toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      !![0, 0, 1, 0; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [cycleCoords_apply]
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, h]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

/-- The cyclic exchange as a diffeomorphism of the 3-sphere. -/
def cycleDiffeomorph : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  { toEquiv := Manifold.sphereEquiv cycleCoords
    contMDiff_toFun := (Manifold.contMDiff_sphereEquiv _).of_le (by simp)
    contMDiff_invFun := (Manifold.contMDiff_sphereEquiv cycleCoords.symm).of_le (by simp) }

theorem preserves_cycleDiffeomorph :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) cycleDiffeomorph := by
  refine (Manifold.preserves_sphereEquiv_iff 3 cycleCoords).2 ?_
  rw [det_cycleCoords]
  exact one_pos

/-- The rotation and the similarity that carry the great circle to the round circle of centre `q`
and radius `ρ`. -/
def roundPlacement (q : ℝ × ℝ × ℝ) {ρ : ℝ} (hρ : 0 < ρ) : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 :=
  cycleDiffeomorph.trans (CGP.SphereSimilarity.diffeomorph hρ.ne' !₂[q.1, q.2.1, q.2.2])

theorem roundPlacement_apply (q : ℝ × ℝ × ℝ) {ρ : ℝ} (hρ : 0 < ρ) (x : S3) :
    roundPlacement q hρ x =
      CGP.SphereSimilarity.diffeomorph hρ.ne' !₂[q.1, q.2.1, q.2.2] (cycleDiffeomorph x) := rfl

theorem preserves_roundPlacement (q : ℝ × ℝ × ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (roundPlacement q hρ) :=
  preserves_cycleDiffeomorph.diffeomorph_trans (CGP.SphereSimilarity.preserves_diffeomorph hρ _)

theorem coe_cycleDiffeomorph (x : S3) : (cycleDiffeomorph x : EuclideanSpace ℝ (Fin 4)) =
    !₂[(x : EuclideanSpace ℝ (Fin 4)) 2, (x : EuclideanSpace ℝ (Fin 4)) 0,
      (x : EuclideanSpace ℝ (Fin 4)) 1, (x : EuclideanSpace ℝ (Fin 4)) 3] :=
  cycleCoords_apply _

/-- The great circle goes to the round circle. -/
theorem roundPlacement_greatCircle (q : ℝ × ℝ × ℝ) {ρ : ℝ} (hρ : 0 < ρ) (i : Fin 1) (t : ℝ) :
    roundPlacement q hρ (greatCircle i t) =
      CGP.sphereChart (roundCircle q ρ (t / (2 * Real.pi))) := by
  have h1 : ‖(!₂[0, Real.cos t, Real.sin t] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) one_pos.le).1 ?_
    rw [Knot.norm_sq_eq_sum_three]
    simp
  have h2 : cycleDiffeomorph (greatCircle i t) =
      Knot.stereoInv !₂[0, Real.cos t, Real.sin t] := Subtype.ext (by
    rw [coe_cycleDiffeomorph, coe_greatCircle, Knot.stereoInv_of_norm_eq_one h1]
    ext j
    fin_cases j <;> simp)
  rw [roundPlacement_apply, h2, CGP.SphereSimilarity.diffeomorph_stereoInv, CGP.sphereChart,
    roundCircle, mul_div_cancel₀ t (by positivity : 2 * Real.pi ≠ 0)]
  congr 1
  ext j
  fin_cases j <;> simp [add_comm]

/-- The points below a positive height go into a given neighbourhood of the cube around the round
circle. -/
theorem exists_roundPlacement_mem {q : ℝ × ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ) {U : Set (ℝ × ℝ × ℝ)}
    (hU : IsOpen U) (hqU : closedBall q ρ ⊆ U) :
    ∃ c > (0 : ℝ), ∀ x : S3, (x : EuclideanSpace ℝ (Fin 4)) 3 < c →
      roundPlacement q hρ x ∈ CGP.sphereChart '' U := by
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall q ρ).exists_thickening_subset_open hU hqU
  set r : ℝ := 1 + δ / (2 * ρ) with hr
  have hr1 : 1 < r := by
    have : 0 < δ / (2 * ρ) := by positivity
    linarith
  have hrρ : (r - 1) * ρ < δ := by
    rw [hr]
    have : (1 + δ / (2 * ρ) - 1) * ρ = δ / 2 := by field_simp; ring
    linarith
  refine ⟨(r ^ 2 - 1) / (r ^ 2 + 1), div_pos (by nlinarith) (by positivity), fun x hx => ?_⟩
  rcases Knot.eq_spherePole_or_exists_stereoInv (cycleDiffeomorph x) with h | ⟨u, hu⟩
  · exfalso
    have h3 := congrArg (fun y : S3 => (y : EuclideanSpace ℝ (Fin 4)) 3) h
    simp only [coe_cycleDiffeomorph] at h3
    have : (x : EuclideanSpace ℝ (Fin 4)) 3 = 1 := by simpa [Knot.spherePole] using h3
    rw [this, lt_div_iff₀ (by positivity)] at hx
    linarith
  · have h3 := congrArg (fun y : S3 => (y : EuclideanSpace ℝ (Fin 4)) 3) hu
    simp only [coe_cycleDiffeomorph, Knot.stereoInv_apply] at h3
    have h3' : (‖u‖ ^ 2 - 1) / (‖u‖ ^ 2 + 1) = (x : EuclideanSpace ℝ (Fin 4)) 3 := by simpa using h3
    rw [← h3', div_lt_div_iff₀ (by positivity) (by positivity)] at hx
    have hur : ‖u‖ < r := lt_of_pow_lt_pow_left₀ 2 (by linarith) (by nlinarith)
    refine ⟨(ρ * u 0 + q.1, ρ * u 1 + q.2.1, ρ * u 2 + q.2.2), hδU ?_, ?_⟩
    · rw [mem_thickening_iff]
      refine ⟨(ρ * (u 0 / r) + q.1, ρ * (u 1 / r) + q.2.1, ρ * (u 2 / r) + q.2.2), ?_, ?_⟩
      · have hi : ∀ i, |ρ * (u i / r)| ≤ ρ := fun i => by
          rw [abs_mul, abs_of_pos hρ, abs_div, abs_of_pos (by linarith : 0 < r)]
          refine mul_le_of_le_one_right hρ.le ((div_le_one (by linarith)).2 ?_)
          exact (PiLp.norm_apply_le u i).trans hur.le
        rw [mem_closedBall, Prod.dist_eq, Prod.dist_eq]
        simp only [Real.dist_eq, add_sub_cancel_right]
        exact max_le (hi 0) (max_le (hi 1) (hi 2))
      · have hi : ∀ i, |ρ * u i - ρ * (u i / r)| < δ := fun i => by
          have e : ρ * u i - ρ * (u i / r) = (r - 1) * ρ * (u i / r) := by
            have : r ≠ 0 := by linarith
            field_simp
          rw [e, abs_mul, abs_of_pos (mul_pos (by linarith) hρ), abs_div,
            abs_of_pos (by linarith : 0 < r)]
          refine lt_of_le_of_lt (mul_le_of_le_one_right (mul_pos (by linarith) hρ).le
            ((div_le_one (by linarith)).2 ?_)) hrρ
          exact (PiLp.norm_apply_le u i).trans hur.le
        rw [Prod.dist_eq, Prod.dist_eq]
        simpa [Real.dist_eq] using ⟨hi 0, hi 1, hi 2⟩
    · rw [roundPlacement_apply, ← hu, CGP.SphereSimilarity.diffeomorph_stereoInv, CGP.sphereChart]
      congr 1
      ext j
      fin_cases j <;> simp

/-- **Surgery on a round circle framed `±1`, with support.** Let `A` be a tube, with framing `±1`,
of the round circle of centre `q` and radius `ρ`, inside a neighbourhood of the cube around the
circle.  The 3-sphere is the result of the surgery by a map that is the identity outside this
neighbourhood. -/
theorem exists_isSurgeryMap_roundCircle {q : ℝ × ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) (hqU : closedBall q ρ ⊆ U) {K : Knot.Link (𝓡 3) S3 1}
    (hK : ∀ t, K 0 t = CGP.sphereChart (roundCircle q ρ (t / (2 * Real.pi)))) (A : Knot.Tube K)
    (hA : A.PreservesOrientation (Manifold.sphereOrientation 3)) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hf : (A.corePair 0).sphereLinkingNumber 0 1 = ε)
    (hAU : ∀ p, A 0 p ∈ CGP.sphereChart '' U) :
    ∃ φ : S3 → S3, Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) A 0 1
        (Manifold.sphereOrientation 3) φ ∧
      ∀ x ∉ CGP.sphereChart '' U, φ x = x := by
  obtain ⟨c, hc, hcU⟩ := exists_roundPlacement_mem hρ hU hqU
  obtain ⟨g, hg, hgc⟩ := exists_isSurgeryMap_fix hε hc
  set P := roundPlacement q hρ
  have hP := preserves_roundPlacement q hρ
  have hO : IsOpen (CGP.sphereChart '' U) :=
    (Knot.isOpenEmbedding_stereoInv_triple.comp
      (Homeomorph.prodAssoc ℝ ℝ ℝ).symm.isOpenEmbedding).isOpenMap U hU
  have hg₁ := (hg.mapDiffeo P hP).comp_diffeomorph P hP
  obtain ⟨s, hs, hsU⟩ := Export.SphereGluing.exists_squeeze_subset ((tube ε).mapDiffeo P)
    (fun _ => hO) fun i t => ⟨roundCircle q ρ (t / (2 * Real.pi)),
      hqU (roundCircle_mem_closedBall q hρ.le _), (roundPlacement_greatCircle q hρ i t).symm⟩
  have hg₂ := Export.SphereGluing.isSurgeryMap_squeeze hg₁ s hs
  let B : Knot.Tube K := (((tube ε).mapDiffeo P).squeeze s hs).copy K fun i t => by
    rw [Subsingleton.elim i 0, hK]
    exact (roundPlacement_greatCircle q hρ 0 t).symm
  have hg₃ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) B 0 1
      (Manifold.sphereOrientation 3) (P ∘ g ∘ P.symm) :=
    hg₂.of_equiv B (Equiv.refl _) fun _ _ => rfl
  have hBf : (B.corePair 0).sphereLinkingNumber 0 1 = ε := by
    have e : B.corePair 0 = (((tube ε).mapDiffeo P).squeeze s hs).corePair 0 :=
      Knot.Link.ext fun _ _ => rfl
    rw [e, Export.SphereGluing.sphereLinkingNumber_corePair_squeeze _ hg₁.2.1 s hs,
      Export.SphereGluing.sphereLinkingNumber_corePair_of_eq (T := tube ε) P hP fun _ => rfl,
      sphereLinkingNumber_corePair_tube]
  obtain ⟨φ, hφ, hφs⟩ := Knot.Tube.exists_isSurgeryMap_eqOn A B hA
    (fun i => by rw [Subsingleton.elim i 0, hf, hBf]) hg₃
  refine ⟨φ, hφ, fun x hx => ?_⟩
  rw [hφs x (fun i p e => hx (e ▸ (Subsingleton.elim i 0 ▸ hAU p)))
    fun i p e => hx (e ▸ hsU i p)]
  have h3 : c ≤ (P.symm x : EuclideanSpace ℝ (Fin 4)) 3 := le_of_not_gt fun h => hx (by
    have := hcU _ h
    rwa [show roundPlacement q hρ (P.symm x) = x from P.apply_symm_apply x] at this)
  show P (g (P.symm x)) = x
  rw [hgc _ h3, P.apply_symm_apply]

end RibbonGraphB
