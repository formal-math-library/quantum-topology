/-
Cut-off stereographic projections of the 3-sphere.
-/
import Canon.Lemmas.Analysis.PlaneRotation
import Canon.Lemmas.Knot.StereographicEquivalence
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Skein.Projections
import Canon.Lemmas.Skein.SphereRotation

/-!
# Projections of the 3-sphere to Euclidean 3-space

The 3-sphere minus a point is `ℝ³`, by the stereographic projection from that point.  To use this
for framed links, which are compact and miss some point, the projection is cut off near its
centre, so that it is a smooth map of the whole sphere, and the centre is moved to the pole by a
rotation joined to the identity.

## Main definitions and results

* `Skein.cutStereo η`: the stereographic projection of `ℝ⁴` cut off above the height `1 - 2 η`.
* `Skein.signedStereoInv ε`: the inverse stereographic projection `ℝ³ → S³` composed with the
  scaling by `ε = ±1`; `Skein.exists_sign_preserves`: for every orientation of the sphere one of
  the two preserves orientation.
* `Skein.cutoffProjection ε η A`: the cut-off projection from the point which the rotation `A`
  carries to the pole, a left inverse of `signedStereoInv ε` up to `A` away from the cut.
* `Skein.hasProjections_sphere`: the 3-sphere has projections to `ℝ³` in the sense of
  `Skein.HasProjections`.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open Knot (stereoInv stereoProj spherePole)

/-- A smooth cut-off function of the height: it is `1` for `t ≤ 1 - 2 η` and `0` for
`t ≥ 1 - η`. -/
def heightCutoff (η t : ℝ) : ℝ :=
  Real.smoothTransition ((1 - η - t) / η)

/-- The cut-off function is `1` up to the height `1 - 2 η`. -/
theorem heightCutoff_of_le {η t : ℝ} (hη : 0 < η) (ht : t ≤ 1 - 2 * η) : heightCutoff η t = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hη]; linarith)

/-- The cut-off function is `0` from the height `1 - η` on. -/
theorem heightCutoff_of_ge {η t : ℝ} (hη : 0 < η) (ht : 1 - η ≤ t) : heightCutoff η t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)

/-- The cut-off function is smooth. -/
theorem contDiff_heightCutoff (η : ℝ) : ContDiff ℝ ∞ (heightCutoff η) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const η)

/-- The stereographic projection of `ℝ⁴` cut off near the hyperplane of height `1`, where it is
not defined: the stereographic projection times a function of the height which is `1` up to the
height `1 - 2 η` and `0` from the height `1 - η` on. -/
def cutStereo (η : ℝ) (z : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  heightCutoff η (z 3) • stereoProj z

/-- Up to the height `1 - 2 η` the cut-off stereographic projection is the stereographic
projection. -/
theorem cutStereo_of_le {η : ℝ} (hη : 0 < η) {z : EuclideanSpace ℝ (Fin 4)}
    (hz : z 3 ≤ 1 - 2 * η) : cutStereo η z = stereoProj z := by
  rw [cutStereo, heightCutoff_of_le hη hz, one_smul]

/-- The cut-off stereographic projection is smooth on all of `ℝ⁴`. -/
theorem contDiff_cutStereo {η : ℝ} (hη : 0 < η) : ContDiff ℝ ∞ (cutStereo η) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  have hc3 : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 4) => z 3 :=
    contDiff_euclidean.1 contDiff_id 3
  rcases lt_or_ge (z 3) 1 with hz | hz
  · have h1 : ContDiffAt ℝ ∞ stereoProj z :=
      (Knot.contDiffOn_stereoProj z hz.ne).contDiffAt
        ((isOpen_ne_fun hc3.continuous continuous_const).mem_nhds hz.ne)
    exact (((contDiff_heightCutoff η).comp hc3).contDiffAt).smul h1
  · have h0 : cutStereo η =ᶠ[nhds z] fun _ => 0 := by
      have hopen : IsOpen {w : EuclideanSpace ℝ (Fin 4) | 1 - η < w 3} :=
        isOpen_lt continuous_const hc3.continuous
      filter_upwards [hopen.mem_nhds (show 1 - η < z 3 by linarith)] with w hw
      rw [cutStereo, heightCutoff_of_ge hη (le_of_lt hw), zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq h0

/-- On the unit sphere below the height `1 - 2 η`, the inverse stereographic projection undoes
the cut-off stereographic projection. -/
theorem stereoInv_cutStereo {η : ℝ} (hη : 0 < η) {z : EuclideanSpace ℝ (Fin 4)} (hz : ‖z‖ = 1)
    (h3 : z 3 ≤ 1 - 2 * η) : (stereoInv (cutStereo η z) : EuclideanSpace ℝ (Fin 4)) = z := by
  rw [cutStereo_of_le hη h3]
  exact Knot.stereoInv_stereoProj hz (by linarith)

/-! ### Rotations of the 3-sphere -/

/-- The maps of the 3-sphere induced by a smooth family of linear isometries of `ℝ⁴` depend
smoothly on the parameter and the point jointly. -/
theorem contMDiff_sphereEquiv_family
    {R : ℝ → EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hRs : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 4) => R q.1 q.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => Manifold.sphereEquiv (R p.1) p.2 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 4) => R q.1 q.2 := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hRs.contMDiff
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) ∞
      fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (p.1, (p.2 : EuclideanSpace ℝ (Fin 4))) :=
    contMDiff_fst.prodMk (contMDiff_coe_sphere.comp contMDiff_snd)
  exact (h1.comp h2).codRestrict_sphere fun p => by simp

/-- A framed link of the 3-sphere is isotopic to its image under the end of a smooth path of
linear isometries of `ℝ⁴` starting at the identity. -/
theorem FramedLink.isotopic_of_coe_eq_image_sphereEquiv
    {R : ℝ → EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hR0 : R 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 4)))
    (hRs : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 4) => R q.1 q.2)
    {L L' : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : (L' : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
      Manifold.sphereEquiv (R 1) '' (L : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    L.IsotopicB L' := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine (FramedLink.bandIsotopic_of_inverse_families (L := L) (L₀ := L) (L₁ := L')
    (fun u => Manifold.sphereEquiv (R u)) (fun u => Manifold.sphereEquiv (R u).symm)
    (contMDiff_sphereEquiv_family hRs)
    (fun u _ => (Manifold.contMDiff_sphereEquiv (n := 3) (R u).symm).of_le le_top)
    (fun u _ x => (Manifold.sphereEquiv (R u)).symm_apply_apply x)
    (fun u _ y => (Manifold.sphereEquiv (R u)).apply_symm_apply y) ?_ h).isotopic
  have h0 : (Manifold.sphereEquiv (R 0) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = id := by
    funext x
    rw [hR0]
    exact Subtype.ext rfl
  rw [h0, image_id]

/-! ### The chart of the 3-sphere and its cut-off inverses -/

/-- The inverse stereographic projection of `ℝ³` onto the 3-sphere minus the pole, composed with
the scaling of `ℝ³` by `ε`.  For `ε = 1` it is the inverse stereographic projection and for
`ε = -1` its mirror image, which has the other orientation. -/
def signedStereoInv (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  stereoInv (ε • x)

/-- The signed inverse stereographic projection is smooth. -/
theorem contMDiff_signedStereoInv (ε : ℝ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (signedStereoInv ε) :=
  Knot.contMDiff_stereoInv.comp (contDiff_const_smul ε).contMDiff

/-- The signed inverse stereographic projection is injective. -/
theorem signedStereoInv_injective {ε : ℝ} (hε : ε * ε = 1) : Injective (signedStereoInv ε) := by
  intro x y h
  have h1 : ε • x = ε • y := Knot.stereoInv_injective h
  have h2 := congrArg (fun v => ε • v) h1
  simpa [smul_smul, hε] using h2

/-- The stereographic projection of the 3-sphere from the point which the linear isometry `A`
carries to the pole, cut off near that point and scaled by `ε`: a smooth map of the whole
3-sphere to `ℝ³`. -/
def cutoffProjection (ε η : ℝ) (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 3) :=
  ε • cutStereo η (A (y : EuclideanSpace ℝ (Fin 4)))

/-- The cut-off projection is smooth. -/
theorem contMDiff_cutoffProjection (ε : ℝ) {η : ℝ} (hη : 0 < η)
    (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (cutoffProjection ε η A) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 4) => ε • cutStereo η (A z) :=
    ((contDiff_cutStereo hη).comp A.contDiff).const_smul ε
  exact h.contMDiff.comp contMDiff_coe_sphere

/-- Away from the cut, the signed inverse stereographic projection undoes the cut-off projection
up to the rotation `A`. -/
theorem signedStereoInv_cutoffProjection {ε : ℝ} (hε : ε * ε = 1) {η : ℝ} (hη : 0 < η)
    (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : (A (y : EuclideanSpace ℝ (Fin 4))) 3 ≤ 1 - 2 * η) :
    signedStereoInv ε (cutoffProjection ε η A y) = Manifold.sphereEquiv A y := by
  apply Subtype.ext
  show (stereoInv (ε • ε • cutStereo η (A y)) : EuclideanSpace ℝ (Fin 4)) = A y
  rw [smul_smul, hε, one_smul]
  exact stereoInv_cutStereo hη (by simp) hy

/-- The part of the 3-sphere below the height `1 - 2 η` after the rotation `A` is open. -/
theorem isOpen_setOf_apply_three_lt (η : ℝ)
    (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    IsOpen {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (A (y : EuclideanSpace ℝ (Fin 4))) 3 < 1 - 2 * η} :=
  isOpen_lt ((EuclideanSpace.proj 3).continuous.comp
    (A.continuous.comp continuous_subtype_val)) continuous_const

/-- The scaling of `ℝ³` by `-1` reverses the standard orientation. -/
theorem preservesAt_neg_euclidean_neg_one_smul (x : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.Orientation.euclidean 3).PreservesAt (-Manifold.Orientation.euclidean 3)
      (fun v : EuclideanSpace ℝ (Fin 3) => (-1 : ℝ) • v) x := by
  apply Manifold.Orientation.euclidean_preservesAt_neg_of_det_neg
  have h : ∀ j : Fin 3, fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 3) => (-1 : ℝ) • v) x
      (EuclideanSpace.single j (1 : ℝ)) =
      (-1 : ℝ) • (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis j := by
    intro j
    have h1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => (-1 : ℝ) • v)
        ((-1 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x :=
      (hasFDerivAt_id x).const_smul (-1 : ℝ)
    rw [h1.fderiv]
    simp
  simp only [h]
  rw [show (fun j : Fin 3 => (-1 : ℝ) • (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis j) =
    fun j => (fun _ : Fin 3 => (-1 : ℝ)) j • (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis j from rfl,
    AlternatingMap.map_smul_univ, Module.Basis.det_self]
  norm_num [Fin.prod_univ_three]

/-- For every orientation of the 3-sphere, one of the two signed inverse stereographic
projections carries the standard orientation of `ℝ³` to it. -/
theorem exists_sign_preserves
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ ε : ℝ, ε * ε = 1 ∧ (Manifold.Orientation.euclidean 3).Preserves o (signedStereoInv ε) := by
  rcases Manifold.eq_sphereOrientation_or_eq_neg 3 (by norm_num) o with rfl | rfl
  · refine ⟨1, by norm_num, ?_⟩
    have h : signedStereoInv 1 = stereoInv := by
      funext x
      simp [signedStereoInv]
    rw [h]
    exact Knot.preserves_stereoInv
  · refine ⟨-1, by norm_num, fun x => ?_⟩
    have h1 : (-Manifold.Orientation.euclidean 3).PreservesAt (-Manifold.sphereOrientation 3)
        stereoInv ((-1 : ℝ) • x) :=
      Manifold.Orientation.PreservesAt.neg_neg (Knot.preserves_stereoInv _)
    exact Manifold.Orientation.PreservesAt.comp h1 (preservesAt_neg_euclidean_neg_one_smul x)
      (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
      ((contDiff_const_smul (n := ∞) (-1 : ℝ)).contMDiff.mdifferentiableAt (by simp))

variable {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- The cut-off projection is injective away from the cut. -/
theorem injOn_cutoffProjection {ε : ℝ} (hε : ε * ε = 1) {η : ℝ} (hη : 0 < η)
    (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    InjOn (cutoffProjection ε η A) {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (A (y : EuclideanSpace ℝ (Fin 4))) 3 < 1 - 2 * η} := by
  intro y hy y' hy' h
  have h1 := congrArg (signedStereoInv ε) h
  rw [signedStereoInv_cutoffProjection hε hη A (le_of_lt hy),
    signedStereoInv_cutoffProjection hε hη A (le_of_lt hy')] at h1
  exact (Manifold.sphereEquiv A).injective h1

/-- The cut-off projection preserves orientation away from the cut, when the signed inverse
stereographic projection and the rotation do. -/
theorem preservesAt_cutoffProjection {ε : ℝ} (hε : ε * ε = 1)
    (hεo : (Manifold.Orientation.euclidean 3).Preserves o (signedStereoInv ε)) {η : ℝ}
    (hη : 0 < η) {A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hA : o.Preserves o (Manifold.sphereEquiv A))
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : (A (y : EuclideanSpace ℝ (Fin 4))) 3 < 1 - 2 * η) :
    o.PreservesAt (Manifold.Orientation.euclidean 3) (cutoffProjection ε η A) y := by
  have heq : (Manifold.sphereEquiv A : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) =ᶠ[nhds y]
      signedStereoInv ε ∘ cutoffProjection ε η A := by
    filter_upwards [(isOpen_setOf_apply_three_lt η A).mem_nhds hy] with y' hy'
    exact (signedStereoInv_cutoffProjection hε hη A (le_of_lt hy')).symm
  exact Manifold.Orientation.PreservesAt.of_comp_left (hεo _)
    ((hA y).congr_of_eventuallyEq heq)
    ((contMDiff_signedStereoInv ε).mdifferentiable (by simp) _)
    ((contMDiff_cutoffProjection ε hη A).mdifferentiable (by simp) _)

/-- **The 3-sphere has projections to `ℝ³`.**  For the signed inverse stereographic projection
`j`, oriented for the orientation `o` of the 3-sphere: every compact proper subset of the
3-sphere lies in a set on which a cut-off stereographic projection from a point outside is
injective and preserves orientation, and a framed link in that set is isotopic, by a rotation, to
the image under `j` of its projection. -/
theorem hasProjections_sphere {ε : ℝ} (hε : ε * ε = 1)
    (hεo : (Manifold.Orientation.euclidean 3).Preserves o (signedStereoInv ε)) :
    HasProjections o (Manifold.Orientation.euclidean 3) (signedStereoInv ε) := by
  intro C hC hCne
  obtain ⟨p, hp⟩ : ∃ p, p ∉ C := by
    by_contra h
    exact hCne (eq_univ_of_forall fun y => not_not.1 fun hy => h ⟨y, hy⟩)
  obtain ⟨R, hR0, hR1, hRs⟩ := exists_rotation_path_pole p
  have hA : o.Preserves o (Manifold.sphereEquiv (R 1)) :=
    preserves_sphereEquiv_of_det_pos o (R 1) (det_pos_of_path hR0 hRs 1)
  have hcont : Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (R 1 (y : EuclideanSpace ℝ (Fin 4))) 3 :=
    (EuclideanSpace.proj 3).continuous.comp ((R 1).continuous.comp continuous_subtype_val)
  have hlt : ∀ y ∈ C, (R 1 (y : EuclideanSpace ℝ (Fin 4))) 3 < 1 := by
    intro y hy
    have hne : Manifold.sphereEquiv (R 1) y ≠ spherePole := by
      intro h
      have h1 : R 1 (y : EuclideanSpace ℝ (Fin 4)) = R 1 (p : EuclideanSpace ℝ (Fin 4)) := by
        rw [hR1]
        exact congrArg Subtype.val h
      exact hp (Subtype.ext ((R 1).injective h1) ▸ hy)
    have h3 : (R 1 (y : EuclideanSpace ℝ (Fin 4))) 3 ≠ 1 :=
      Knot.apply_three_ne_one_of_ne_spherePole hne
    have hle : (R 1 (y : EuclideanSpace ℝ (Fin 4))) 3 ≤ 1 := by
      have h4 := PiLp.norm_apply_le (R 1 (y : EuclideanSpace ℝ (Fin 4))) 3
      rw [LinearIsometryEquiv.norm_map, Real.norm_eq_abs] at h4
      have h5 : ‖(y : EuclideanSpace ℝ (Fin 4))‖ = 1 := by simp
      rw [h5] at h4
      exact (le_abs_self _).trans h4
    exact lt_of_le_of_ne hle h3
  obtain ⟨η, hη, hCη⟩ : ∃ η : ℝ, 0 < η ∧
      ∀ y ∈ C, (R 1 (y : EuclideanSpace ℝ (Fin 4))) 3 < 1 - 2 * η := by
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun y hy => absurd hy (notMem_empty y)⟩
    · obtain ⟨y₀, hy₀, hmax⟩ := hC.exists_isMaxOn hne hcont.continuousOn
      refine ⟨(1 - (R 1 (y₀ : EuclideanSpace ℝ (Fin 4))) 3) / 3, by linarith [hlt y₀ hy₀],
        fun y hy => ?_⟩
      have h1 : (R 1 (y : EuclideanSpace ℝ (Fin 4))) 3 ≤ (R 1 (y₀ : EuclideanSpace ℝ (Fin 4))) 3 :=
        hmax hy
      linarith [hlt y₀ hy₀]
  refine ⟨cutoffProjection ε η (R 1), {y | (R 1 (y : EuclideanSpace ℝ (Fin 4))) 3 < 1 - 2 * η},
    contMDiff_cutoffProjection ε hη (R 1), hCη, injOn_cutoffProjection hε hη (R 1),
    fun y hy => preservesAt_cutoffProjection hε hεo hη hA hy, fun L K hLV hK => ?_⟩
  apply FramedLink.isotopic_of_coe_eq_image_sphereEquiv hR0 hRs
  rw [FramedLink.coe_map (contMDiff_signedStereoInv ε) (signedStereoInv_injective hε) hεo, hK,
    image_image]
  exact image_congr fun y hy => signedStereoInv_cutoffProjection hε hη (R 1) (le_of_lt (hLV hy))

end Skein
