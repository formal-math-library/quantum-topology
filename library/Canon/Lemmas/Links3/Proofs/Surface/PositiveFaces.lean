/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FareySet.PositiveFaces
import Canon.Lemmas.Links3.Proofs.Surface.IdealTriangulation
import Canon.Lemmas.Surface.PositiveFaceMap
import Canon.Bridge.Proofs.Manifold.SmoothOrientation

/-!
# The faces of an ideal triangulation are positively oriented

The characteristic maps of a `Canon.IdealTriangulation` are smooth and preserve orientation.  The
faces of the triangulation by ideal triangles that it gives are the same maps after a change of the
parameters of the triangle which fixes the corners, and such a change preserves orientation too.

## Main results

* `Published3.Links.PositiveFaces.localSign_eq_one_of_corners`: a map of the triangle that fixes
  the corners preserves orientation.
* `Published3.Links.PositiveFaces.isPositiveFaceMap_idealTriangulation`: the faces are positively
  oriented.
-/

open Filter Set Topology Surface
open scoped Manifold ContDiff

namespace Published3.Links.PositiveFaces

/-- The closed triangle of the complex plane with the corners `0`, `1` and `i`. -/
def closedComplexTriangle : Set ℂ := {w | 0 ≤ w.re ∧ 0 ≤ w.im ∧ w.re + w.im ≤ 1}

/-- **A map of the triangle that fixes the corners preserves orientation.** -/
theorem localSign_eq_one_of_corners {κ : ℂ → ℂ} (hc : ContinuousOn κ closedComplexTriangle)
    (hi : InjOn κ closedComplexTriangle)
    (hm : MapsTo κ closedComplexTriangle closedComplexTriangle) (h0 : κ 0 = 0) (h1 : κ 1 = 1)
    (hI : κ Complex.I = Complex.I) {w : ℂ} (hw : w ∈ openComplexTriangle) :
    Complex.localSign κ w = 1 := by
  -- the circle through the corners is the unit circle in the coordinate `S`
  set c : ℂ := ((√2 / 2 : ℝ) : ℂ) with hcdef
  have hc0 : c ≠ 0 := by
    rw [hcdef, Complex.ofReal_ne_zero]
    positivity
  set S : ℂ → ℂ := fun z => (z - (1 / 2 + 1 / 2 * Complex.I)) / c with hS
  have hSc : Continuous S := by fun_prop
  have hSi : Function.Injective S := fun y y' h => by
    have h' : (y - (1 / 2 + 1 / 2 * Complex.I)) / c = (y' - (1 / 2 + 1 / 2 * Complex.I)) / c := h
    rwa [div_left_inj' hc0, sub_left_inj] at h'
  have hnorm : ∀ z, Complex.normSq (S z) = 1 + 2 * (z.re * (z.re - 1) + z.im * (z.im - 1)) := by
    intro z
    rw [hS, Complex.normSq_div, hcdef, Complex.normSq_ofReal, Complex.normSq_apply]
    have : √2 / 2 * (√2 / 2) = 1 / 2 := by
      have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      linarith
    rw [this]
    simp
    ring
  have hlt : ∀ z ∈ closedComplexTriangle, z ≠ 0 → z ≠ 1 → z ≠ Complex.I → ‖S z‖ < 1 := by
    intro z hz n0 n1 nI
    rw [← sq_lt_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq, hnorm]
    obtain ⟨a0, a1, a2⟩ := hz
    have e1 : z.re * (z.re - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos a0 (by linarith)
    have e2 : z.im * (z.im - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos a1 (by linarith)
    by_contra hcon
    have f1 : z.re * (z.re - 1) = 0 := by linarith
    have f2 : z.im * (z.im - 1) = 0 := by linarith
    rcases mul_eq_zero.1 f1 with g1 | g1 <;> rcases mul_eq_zero.1 f2 with g2 | g2
    · exact n0 (Complex.ext g1 g2)
    · exact nI (Complex.ext (by simpa using g1) (by simpa using sub_eq_zero.1 g2))
    · exact n1 (Complex.ext (by simpa using sub_eq_zero.1 g1) (by simpa using g2))
    · linarith
  have hang : ∀ z : ℂ, Complex.normSq (S z) = 1 →
      (((S z).arg : Real.Angle).toCircle : ℂ) = S z := by
    intro z hz
    have h : ‖S z‖ = 1 := by
      rw [Complex.normSq_eq_norm_sq] at hz
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hz
    rw [Real.Angle.toCircle_coe]
    exact congrArg Subtype.val (Circle.exp_arg ⟨S z, mem_sphere_zero_iff_norm.2 h⟩)
  have hcorner : ∀ z : ℂ, z = 0 ∨ z = 1 ∨ z = Complex.I → Complex.normSq (S z) = 1 := by
    rintro z (rfl | rfl | rfl) <;> rw [hnorm] <;> simp
  have hne : ∀ y z : ℂ, Complex.normSq (S y) = 1 → Complex.normSq (S z) = 1 → y ≠ z →
      ((S y).arg : Real.Angle) ≠ (S z).arg := fun y z hy hz hyz h =>
    hyz (hSi (by rw [← hang y hy, ← hang z hz, h]))
  have hD : {w : ℂ | 0 < w.re ∧ 0 ≤ w.im ∧ w.re + w.im < 1} ⊆ closedComplexTriangle :=
    fun z hz => ⟨hz.1.le, hz.2.1, hz.2.2.le⟩
  have m0 : (0 : ℂ) ∈ closedComplexTriangle := by simp [closedComplexTriangle]
  have m1 : (1 : ℂ) ∈ closedComplexTriangle := by simp [closedComplexTriangle]
  have mI : Complex.I ∈ closedComplexTriangle := by simp [closedComplexTriangle]
  -- the criterion for a map that fixes the corners, read in the disc
  have key : ∀ k : ℂ → ℂ, ContinuousOn k closedComplexTriangle → InjOn k closedComplexTriangle →
      MapsTo k closedComplexTriangle closedComplexTriangle → k 0 = 0 → k 1 = 1 →
      k Complex.I = Complex.I → (Complex.localSign (S ∘ k) w = 1 ↔
        sbtw ((S 0).arg : Real.Angle) (S 1).arg (S Complex.I).arg) := by
    intro k kc ki km k0 k1 kI
    have hlim : ∀ z ∈ closedComplexTriangle, Complex.normSq (S z) = 1 → k z = z →
        Tendsto (S ∘ k) (𝓝[{w : ℂ | 0 < w.re ∧ 0 ≤ w.im ∧ w.re + w.im < 1}] z)
          (𝓝 (((S z).arg : Real.Angle).toCircle : ℂ)) := by
      intro z hz hz1 hkz
      rw [hang z hz1]
      have := (hSc.continuousAt (x := k z)).tendsto.comp ((kc z hz).mono hD).tendsto
      rwa [hkz] at this
    refine Complex.localSign_eq_one_iff_sbtw_of_triangle (hSc.comp_continuousOn (kc.mono hD))
      (fun y hy y' hy' h => ki (hD hy) (hD hy') (hSi h)) (fun z a0 a1 a2 => ?_)
      (hne _ _ (hcorner _ (by simp)) (hcorner _ (by simp)) zero_ne_one)
      (hne _ _ (hcorner _ (by simp)) (hcorner _ (by simp)) fun h => by
        simpa using congrArg Complex.re h)
      (hne _ _ (hcorner _ (by simp)) (hcorner _ (by simp)) Complex.I_ne_zero.symm)
      (hlim _ m0 (hcorner _ (by simp)) k0) (hlim _ m1 (hcorner _ (by simp)) k1)
      (hlim _ mI (hcorner _ (by simp)) kI) hw.1 hw.2.1 hw.2.2
    have hz : z ∈ closedComplexTriangle := hD ⟨a0, a1, a2⟩
    refine hlt _ (km hz) (fun h => ?_) (fun h => ?_) fun h => ?_
    · have := ki hz m0 (h.trans k0.symm)
      rw [this] at a0
      simp at a0
    · have := ki hz m1 (h.trans k1.symm)
      rw [this] at a2
      simp at a2
    · have := ki hz mI (h.trans kI.symm)
      rw [this] at a0
      simp at a0
  have h2 : Complex.localSign (S ∘ κ) w = 1 := by
    rw [key κ hc hi hm h0 h1 hI, ← key id continuousOn_id (injOn_id _) (mapsTo_id _) rfl rfl rfl]
    exact Complex.localSign_sub_div_eq_one _ hc0 w
  have hsub : openComplexTriangle ⊆ closedComplexTriangle :=
    fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
  rwa [Complex.localSign_comp isOpen_openComplexTriangle (hc.mono hsub) (hi.mono hsub) isOpen_univ
    hSc.continuousOn hSi.injOn hw (mem_univ _), Complex.localSign_sub_div_eq_one _ hc0,
    one_mul] at h2

variable {M : Canon.MarkedSurface} (T : Canon.IdealTriangulation M)

/-- The orientation of a marked surface. -/
noncomputable abbrev orientation (M : Canon.MarkedSurface) :
    Manifold.Orientation (𝓡∂ 2) M.carrier :=
  Manifold.Orientation.ofOther M.orientation

/-- A map of the plane whose differential carries the standard frame to a positive frame preserves
orientation. -/
theorem preservesAt_of_isPositiveFrame {g : EuclideanSpace ℝ (Fin 2) → M.carrier}
    {z : EuclideanSpace ℝ (Fin 2)} (h : Canon.MarkedSurface.IsPositiveFrame (g z)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g z (EuclideanSpace.single 0 (1 : ℝ)))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g z (EuclideanSpace.single 1 (1 : ℝ)))) :
    (Manifold.Orientation.euclidean 2).PreservesAt (orientation M) g z := by
  rw [Manifold.Orientation.preservesAt_iff_other]
  let b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)
  have ho : (Manifold.Orientation.euclidean 2).toFun z = b.orientation :=
    (Module.Basis.orientation_reindex _ _).symm
  obtain ⟨w, hw, hray, hpos⟩ := h
  have key := (Canon.preservesOrientation_rayOfNeZero_iff
    (A := (Canon.differential (𝓡 2) (𝓡∂ 2) g z).toLinearMap) b.det_ne_zero hw rfl b).2 (by
      rw [b.det_self, one_mul]
      refine lt_of_lt_of_eq hpos (congrArg w (funext fun i => ?_))
      obtain ⟨j, rfl⟩ := (finCongr finrank_euclideanSpace_fin.symm).surjective i
      fin_cases j <;> simp [Canon.frameMap, Canon.differential, b] <;> rfl)
  rw [hray] at key
  rw [ho]
  exact key

/-- The given characteristic map of a face, in barycentric coordinates, is positively oriented. -/
theorem isPositiveFaceMap_face (f : Fin T.numFaces) :
    MarkedSurface.IsPositiveFaceMap (orientation M) fun x =>
      T.face f (triangleHomeomorph (toSimplex x)) := by
  have hopen : IsOpen Canon.stdTriangleInterior := by
    rw [show Canon.stdTriangleInterior = {p | ∀ i, 0 < planeToTriangle p i} from
      Set.ext fun _ => mem_stdTriangleInterior_iff]
    exact isOpen_planeToTriangle_pos
  refine MarkedSurface.isPositiveFaceMap_of_preservesAt _ fun p hp hpos => ⟨T.face f, ?_, ?_,
    preservesAt_of_isPositiveFrame (T.face_positive f p (mem_stdTriangleInterior_iff.2 hpos)),
    Eventually.of_forall fun q hq => congrArg (T.face f) ?_⟩
  · exact ((T.face_contMDiffOn f _ (mem_stdTriangleInterior_iff.2 hpos)).contMDiffAt
      (hopen.mem_nhds (mem_stdTriangleInterior_iff.2 hpos))).mdifferentiableAt (by simp)
  · filter_upwards [hopen.mem_nhds (mem_stdTriangleInterior_iff.2 hpos)] with q hq
    exact ((T.face_contMDiffOn f).continuousOn q hq).continuousAt (hopen.mem_nhds hq)
  · exact (congrArg Subtype.val (triangleHomeomorph.apply_symm_apply
      ⟨q, mem_stdTriangle_of_mem hq⟩)).symm

/-- A point of the triangle as a complex number. -/
theorem planeToComplex_symm_mem_iff {w : ℂ} :
    Manifold.planeToComplex.symm w ∈ Canon.stdTriangle ↔ w ∈ closedComplexTriangle := by
  rw [mem_stdTriangle_iff, planeToTriangle_planeToComplex_symm]
  refine ⟨fun h => ⟨h 1, h 2, by linarith [show 0 ≤ 1 - w.re - w.im from h 0]⟩, fun h i => ?_⟩
  fin_cases i
  exacts [show 0 ≤ 1 - w.re - w.im by linarith [h.2.2], h.1, h.2.1]

open Classical in
/-- The change of parameters of a face, as a map of the complex plane. -/
noncomputable def parameterChange (f : Fin T.numFaces) (w : ℂ) : ℂ :=
  if h : w ∈ closedComplexTriangle then
    Manifold.planeToComplex (parametrisation T f
      (triangleHomeomorph.symm ⟨_, planeToComplex_symm_mem_iff.2 h⟩))
  else w

/-- The change of parameters at a point of the triangle. -/
theorem parameterChange_of_mem (f : Fin T.numFaces) {w : ℂ} (h : w ∈ closedComplexTriangle) :
    parameterChange T f w = Manifold.planeToComplex (parametrisation T f
      (triangleHomeomorph.symm ⟨_, planeToComplex_symm_mem_iff.2 h⟩)) :=
  dif_pos h

/-- The change of parameters is a map of the triangle. -/
theorem mapsTo_parameterChange (f : Fin T.numFaces) :
    MapsTo (parameterChange T f) closedComplexTriangle closedComplexTriangle := fun w hw => by
  rw [parameterChange_of_mem T f hw, ← planeToComplex_symm_mem_iff,
    LinearIsometryEquiv.symm_apply_apply]
  exact (parametrisation T f _).2

/-- The change of parameters is continuous on the triangle. -/
theorem continuousOn_parameterChange (f : Fin T.numFaces) :
    ContinuousOn (parameterChange T f) closedComplexTriangle := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (Manifold.planeToComplex.continuous.comp (continuous_subtype_val.comp
    ((parametrisation T f).continuous.comp (triangleHomeomorph.symm.continuous.comp
      ((Manifold.planeToComplex.symm.continuous.comp continuous_subtype_val).subtype_mk
        fun w => planeToComplex_symm_mem_iff.2 w.2))))).congr fun w => ?_
  exact (parameterChange_of_mem T f w.2).symm

/-- The change of parameters is injective on the triangle. -/
theorem injOn_parameterChange (f : Fin T.numFaces) :
    InjOn (parameterChange T f) closedComplexTriangle := fun w hw w' hw' h => by
  rw [parameterChange_of_mem T f hw, parameterChange_of_mem T f hw'] at h
  exact Manifold.planeToComplex.symm.injective (congrArg Subtype.val
    (triangleHomeomorph.symm.injective ((parametrisation T f).injective
      (Subtype.ext (Manifold.planeToComplex.injective h)))))

/-- The change of parameters fixes the corners. -/
theorem parameterChange_vertex (f : Fin T.numFaces) (k : Fin 3) {w : ℂ}
    (h : Manifold.planeToComplex.symm w = Canon.stdTriangleVertex k) :
    parameterChange T f w = w := by
  have hw : w ∈ closedComplexTriangle := by
    rw [← planeToComplex_symm_mem_iff, h, ← coe_triangleHomeomorph_corner]
    exact (triangleHomeomorph _).2
  have e : triangleHomeomorph.symm ⟨_, planeToComplex_symm_mem_iff.2 hw⟩ = triangleCorner k := by
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext (h.trans (coe_triangleHomeomorph_corner k).symm)
  rw [parameterChange_of_mem T f hw, e, parametrisation_corner, ← h,
    LinearIsometryEquiv.apply_symm_apply]

/-- The change of parameters keeps the open triangle. -/
theorem mapsTo_parameterChange_open (f : Fin T.numFaces) :
    MapsTo (parameterChange T f) openComplexTriangle openComplexTriangle := by
  have hsub : openComplexTriangle ⊆ closedComplexTriangle :=
    fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
  have hint : interior closedComplexTriangle ⊆ openComplexTriangle := by
    rw [show closedComplexTriangle = Manifold.planeToComplex.symm.toHomeomorph ⁻¹' Canon.stdTriangle
      from Set.ext fun _ => planeToComplex_symm_mem_iff.symm, ← Homeomorph.preimage_interior,
      Canon.interior_stdTriangle]
    intro w hw
    have := planeToComplex_mem_openComplexTriangle (mem_stdTriangleInterior_iff.1 hw)
    rwa [show Manifold.planeToComplex (Manifold.planeToComplex.symm.toHomeomorph w) = w from
      LinearIsometryEquiv.apply_symm_apply _ _] at this
  have himage : parameterChange T f '' openComplexTriangle ⊆ interior closedComplexTriangle :=
    interior_maximal ((mapsTo_parameterChange T f).mono_left hsub).image_subset
      (Complex.isOpen_image_of_continuousOn_of_injOn isOpen_openComplexTriangle
        ((continuousOn_parameterChange T f).mono hsub) ((injOn_parameterChange T f).mono hsub))
  exact fun w hw => hint (himage ⟨w, hw, rfl⟩)

/-- The point of the triangle with a given complex coordinate. -/
theorem coe_triangleHomeomorph_complexTriangle {w : ℂ} (hw : w ∈ openComplexTriangle) :
    (triangleHomeomorph (toSimplex (complexTriangle w)) : EuclideanSpace ℝ (Fin 2)) =
      Manifold.planeToComplex.symm w := by
  have h := planeToTriangle_mem_of_pos (planeToTriangle_pos_of_mem hw)
  rw [complexTriangle_of_mem h]
  exact congrArg Subtype.val (triangleHomeomorph.apply_symm_apply ⟨_, mem_stdTriangle_of_mem h⟩)

/-- The faces of the triangulation by ideal triangles are positively oriented. -/
theorem isPositiveFaceMap_idealTriangulation (f : Fin T.numFaces) :
    MarkedSurface.IsPositiveFaceMap (orientation M) fun x =>
      ((idealTriangulation T).faceMap f x : M.carrier) := by
  have hsub : openComplexTriangle ⊆ closedComplexTriangle :=
    fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
  have hw : (⟨1 / 4, 1 / 4⟩ : ℂ) ∈ openComplexTriangle := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_num
  refine (MarkedSurface.isPositiveFaceMap_iff_localSign_change (isPositiveFaceMap_face T f)
    ?_ ?_ ?_ ((idealTriangulation T).injOn_val_faceMap f) isOpen_openComplexTriangle subset_rfl
    ((continuousOn_parameterChange T f).mono hsub) ((injOn_parameterChange T f).mono hsub)
    (mapsTo_parameterChange_open T f) (fun w hw => congrArg (T.face f) ?_) hw).2
    (localSign_eq_one_of_corners (continuousOn_parameterChange T f) (injOn_parameterChange T f)
      (mapsTo_parameterChange T f) ?_ ?_ ?_ hw)
  · exact (T.face_continuousOn f).comp_continuous
      (continuous_subtype_val.comp (triangleHomeomorph.continuous.comp continuous_toSimplex))
      fun x => (triangleHomeomorph _).2
  · intro w hw w' hw' h
    dsimp only at h
    rw [coe_triangleHomeomorph_complexTriangle hw, coe_triangleHomeomorph_complexTriangle hw'] at h
    exact Manifold.planeToComplex.symm.injective (T.face_injOn f
      (mem_stdTriangleInterior_iff.2 (planeToTriangle_pos_of_mem hw))
      (mem_stdTriangleInterior_iff.2 (planeToTriangle_pos_of_mem hw')) h)
  · exact continuous_subtype_val.comp ((idealTriangulation T).continuous_faceMap f)
  · rw [coe_triangleHomeomorph_complexTriangle (mapsTo_parameterChange_open T f hw),
      parameterChange_of_mem T f (hsub hw), LinearIsometryEquiv.symm_apply_apply]
    refine congrArg (fun x => (parametrisation T f x : EuclideanSpace ℝ (Fin 2))) ?_
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext (coe_triangleHomeomorph_complexTriangle hw).symm
  · exact parameterChange_vertex T f 0 (by simp [Canon.stdTriangleVertex])
  · exact parameterChange_vertex T f 1 (by
      ext i; fin_cases i <;> simp [Canon.stdTriangleVertex, Manifold.planeToComplex])
  · exact parameterChange_vertex T f 2 (by
      ext i; fin_cases i <;> simp [Canon.stdTriangleVertex, Manifold.planeToComplex])

end Published3.Links.PositiveFaces
