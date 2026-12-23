/-
The closed hemisphere as a domain in the oriented two-sphere.
-/
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.SphereHalfPlane
import Canon.Lemmas.Surface.DiscType

/-!
# The hemisphere in the sphere

The closed upper hemisphere, over the half-plane, is smoothly included in the two-sphere with a
differential that is the identity in preferred charts; what it leaves out closes up to a disc.
-/

namespace StableMappingClass.Hemisphere

open Set Function
open SeifertSurface.Hemisphere SeifertSurface.Equator
open scoped Manifold ContDiff

noncomputable section

local instance : ChartedSpace (EuclideanHalfSpace 2) Hemi := hemiChartedSpace
local instance : IsManifold (𝓡∂ 2) ∞ Hemi := hemiIsManifold
local instance : ChartedSpace (EuclideanHalfSpace 2) Sphere2 := sphereChartedSpace
local instance : IsManifold (𝓡∂ 2) ∞ Sphere2 := sphereIsManifold

/-- The sphere as an oriented surface. -/
def sphereOrientation : Manifold.Orientation (𝓡∂ 2) Sphere2 where
  toFun _ := (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation
  locally_const x := by
    filter_upwards [chart_source_mem_nhds (EuclideanHalfSpace 2) x] with y hy
    have h := tangentCoordChange_det_pos hy
    let A := (tangentCoordChange (𝓡∂ 2) y x y).toLinearMap.equivOfDetNeZero h.ne'
    exact ⟨A, fun _ => rfl, (Orientation.map_eq_iff_det_pos _ A (by simp)).2 h⟩

/-- The closed upper hemisphere in the sphere. -/
def incl (p : Hemi) : Sphere2 := ⟨p.1, p.2.1⟩

/-- In preferred charts the inclusion is a translation. -/
theorem writtenInExtChartAt_incl (x : Hemi) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : 0 ≤ v 0) :
    writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) x incl v = v + shift := by
  show WithLp.toLp 2 ![max (phi (idx x) (psi (idx x) ((𝓡∂ 2).symm v).1) 0 + 3) 0,
    phi (idx x) (psi (idx x) ((𝓡∂ 2).symm v).1) 1] = _
  rw [symm_val hv, phi_psi]
  exact E2_ext (by simp [shift]; linarith) (by simp [shift])

/-- The inclusion of the hemisphere has the identity as derivative in preferred charts. -/
theorem hasMFDerivAt_incl (x : Hemi) :
    HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) incl x (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
  have hc : Continuous incl := continuous_subtype_val.subtype_mk _
  refine ⟨hc.continuousAt, ?_⟩
  refine ((hasFDerivAt_id _).add_const shift).hasFDerivWithinAt.congr (fun v hv => ?_) ?_
  · exact writtenInExtChartAt_incl x (by rwa [range_modelWithCornersEuclideanHalfSpace] at hv)
  · exact writtenInExtChartAt_incl x ((chartAt (EuclideanHalfSpace 2) x x).2)

/-- The inclusion of the hemisphere in the sphere is smooth. -/
theorem contMDiff_incl : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ incl := fun x => by
  refine contMDiffAt_iff.2 ⟨(continuous_subtype_val.subtype_mk _).continuousAt, ?_⟩
  refine (contDiffWithinAt_id.add (contDiffWithinAt_const (c := shift))).congr (fun v hv => ?_) ?_
  · exact writtenInExtChartAt_incl x (by rwa [range_modelWithCornersEuclideanHalfSpace] at hv)
  · exact writtenInExtChartAt_incl x ((chartAt (EuclideanHalfSpace 2) x x).2)

/-- The derivative of the inclusion of the hemisphere is bijective everywhere. -/
theorem bijective_mfderiv_incl (x : Hemi) :
    Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) incl x) := by
  rw [(hasMFDerivAt_incl x).mfderiv]
  exact bijective_id

/-- The hemisphere, oriented by the sphere. -/
def hemiOrientation : Manifold.Orientation (𝓡∂ 2) Hemi :=
  sphereOrientation.comap incl (contMDiff_incl.of_le (by simp)) bijective_mfderiv_incl

/-- The inclusion has the closed upper hemisphere as image. -/
theorem range_incl : range incl = {p : Sphere2 | 0 ≤ p.1.1 2} := by
  ext p
  exact ⟨by rintro ⟨q, rfl⟩; exact q.2.2, fun hp => ⟨⟨p.1, p.2, hp⟩, rfl⟩⟩

/-- The reflection of the sphere in the plane of the great circle. -/
def flip : Sphere2 ≃ₜ Sphere2 where
  toFun p := ⟨⟨WithLp.toLp 2 ![p.1.1 0, p.1.1 1, -p.1.1 2, 0], by
    have h := norm_sq_E4 p.1.1
    rw [norm_eq_of_mem_sphere p.1, show p.1.1 3 = 0 from p.2] at h
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_four, Real.sqrt_eq_one]
    simpa using h.symm⟩, rfl⟩
  invFun p := ⟨⟨WithLp.toLp 2 ![p.1.1 0, p.1.1 1, -p.1.1 2, 0], by
    have h := norm_sq_E4 p.1.1
    rw [norm_eq_of_mem_sphere p.1, show p.1.1 3 = 0 from p.2] at h
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_four, Real.sqrt_eq_one]
    simpa using h.symm⟩, rfl⟩
  left_inv p := Subtype.ext <| Subtype.ext <|
    E4_ext (by simp) (by simp) (by simp) (by simpa using p.2.symm)
  right_inv p := Subtype.ext <| Subtype.ext <|
    E4_ext (by simp) (by simp) (by simp) (by simpa using p.2.symm)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The rest of the sphere closes up to the closed lower hemisphere. -/
theorem closure_compl_range_incl :
    closure (range incl)ᶜ = {p : Sphere2 | p.1.1 2 ≤ 0} := by
  rw [range_incl]
  have hc : Continuous fun p : Sphere2 => p.1.1 2 :=
    (PiLp.continuous_apply 2 _ 2).comp (continuous_subtype_val.comp continuous_subtype_val)
  refine subset_antisymm
    (closure_minimal (fun p (hp : ¬ (0 : ℝ) ≤ p.1.1 2) => le_of_lt (not_le.1 hp))
    (isClosed_le hc continuous_const)) fun p hp => ?_
  rcases lt_or_eq_of_le (α := ℝ) hp with h | h
  · exact subset_closure h.not_ge
  have hn := norm_sq_E4 p.1.1
  rw [norm_eq_of_mem_sphere p.1, show p.1.1 3 = 0 from p.2, h] at hn
  let γ : ℝ → Sphere2 := fun t => ⟨⟨WithLp.toLp 2
    ![p.1.1 0 * Real.cos t, p.1.1 1 * Real.cos t, -Real.sin t, 0], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_four, Real.sqrt_eq_one]
      simp [mul_pow, sq_abs]
      linear_combination -Real.cos t ^ 2 * hn + Real.sin_sq_add_cos_sq t⟩, rfl⟩
  have hγ : Continuous γ := by fun_prop
  have h0 : γ 0 = p :=
    Subtype.ext <| Subtype.ext <| E4_ext (by simp [γ]) (by simp [γ]) (by simp [γ, h])
      (by simpa [γ] using p.2.symm)
  rw [← h0]
  refine (hγ.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)) |> fun hT =>
    mem_closure_of_tendsto hT ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
  simpa [γ] using Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2

/-- The closed lower hemisphere is a disc. -/
theorem isOfType_lower : Surface.IsOfType ↥{p : Sphere2 | p.1.1 2 ≤ 0} 0 1 0 := by
  let e : Sphere2 ≃ₜ Surface.standard 0 :=
    (flip.trans homeomorphUnitSphere).trans
      (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm)
  refine ⟨fun _ => Surface.stereoPlane, ∅, fun _ => Surface.isOpenEmbedding_stereoPlane,
    fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => by simp, rfl, ⟨?_⟩⟩
  refine (e.sets ?_).trans (Homeomorph.setCongr Surface.compl_stereoPlane_ball.symm)
  ext p
  show p.1.1 2 ≤ (0 : ℝ) ↔ (0 : ℝ) ≤ -p.1.1 2
  exact neg_nonneg.symm

/-- The point `(1, 0, 0, 0)` of the great circle. -/
def eastPoint : Sphere2 :=
  ⟨⟨WithLp.toLp 2 ![1, 0, 0, 0], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_four]⟩, rfl⟩

/-- The great circle without `(1, 0, 0, 0)`, parametrised by stereographic projection. -/
def stereo (t : ℝ) : Hemi :=
  ofCoords (WithLp.toLp 2 ![(t ^ 2 - 1) / (t ^ 2 + 1), 2 * t / (t ^ 2 + 1), 0, 0])
    (by have : t ^ 2 + 1 ≠ 0 := by positivity
        simp only [Matrix.cons_val]
        field_simp
        ring) (by simp) (by simp)

/-- The parametrisation of the great circle is continuous. -/
theorem continuous_stereo : Continuous stereo := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => ?_)) _) _
  fin_cases i
  · exact ((continuous_pow 2).sub continuous_const).div
      ((continuous_pow 2).add continuous_const) fun t => by positivity
  · exact (continuous_const.mul continuous_id).div
      ((continuous_pow 2).add continuous_const) fun t => by positivity
  · exact continuous_const
  · exact continuous_const

/-- Stereographic projection parametrises the boundary of the hemisphere minus one point. -/
theorem range_stereo : range stereo = (𝓡∂ 2).boundary Hemi \ {ptOne} := by
  rw [boundary_hemi]
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨by simp [stereo, ofCoords], fun h => ?_⟩
    have h0 := congrArg (fun q : Hemi => q.1.1 0) (h : stereo t = ptOne)
    have : t ^ 2 + 1 ≠ 0 := by positivity
    simp [stereo, ptOne, ofCoords] at h0
    field_simp at h0
    linarith
  · rintro ⟨hp : p.1.1 2 = 0, hne⟩
    have hn := norm_sq_E4 p.1.1
    rw [norm_eq_of_mem_sphere p.1, show p.1.1 3 = 0 from p.2.1, hp] at hn
    have hx : 1 - p.1.1 0 ≠ 0 := fun h => hne (Subtype.ext (Subtype.ext (E4_ext
      (by simp [ptOne, ofCoords]; linarith) (by simp [ptOne, ofCoords]; nlinarith)
      (by simpa [ptOne, ofCoords] using hp) (by simpa [ptOne, ofCoords] using p.2.1))))
    refine ⟨p.1.1 1 / (1 - p.1.1 0), Subtype.ext (Subtype.ext (E4_ext ?_ ?_
      (by simpa [stereo, ofCoords] using hp.symm) (by simpa [stereo, ofCoords] using p.2.1.symm)))⟩
    all_goals
      have h1 : (p.1.1 1 / (1 - p.1.1 0)) ^ 2 + 1 ≠ 0 := by positivity
      simp [stereo, ofCoords]
      rw [div_eq_iff h1]
      field_simp
    · linear_combination -(1 - p.1.1 0) * hn
    · linear_combination p.1.1 1 * hn

/-- The boundary of the hemisphere is connected. -/
theorem isConnected_boundary_hemi : IsConnected ((𝓡∂ 2).boundary Hemi) := by
  let γ : ℝ → Hemi := fun t => ofCoords (WithLp.toLp 2 ![Real.cos t, Real.sin t, 0, 0])
    (by simp) (by simp) (by simp)
  have hγ : Continuous γ := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => ?_)) _) _
    fin_cases i <;> simp <;> fun_prop
  have hr : range γ = (𝓡∂ 2).boundary Hemi := by
    rw [boundary_hemi]
    refine subset_antisymm (by rintro _ ⟨t, rfl⟩; simp [γ, ofCoords]) fun p hp => ?_
    replace hp : p.1.1 2 = 0 := hp
    have hn := norm_sq_E4 p.1.1
    rw [norm_eq_of_mem_sphere p.1, show p.1.1 3 = 0 from p.2.1, hp] at hn
    let z : ℂ := ⟨p.1.1 0, p.1.1 1⟩
    have hz : ‖z‖ = 1 := by
      rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
      simp [z]
      linarith
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz
    refine ⟨z.arg, Subtype.ext (Subtype.ext (E4_ext ?_ ?_ (by simpa [γ, ofCoords] using hp.symm)
      (by simpa [γ, ofCoords] using p.2.1.symm)))⟩
    · simp [γ, ofCoords, Complex.cos_arg hz0, hz, z]
    · simp [γ, ofCoords, Complex.sin_arg, hz, z]
  exact hr ▸ isConnected_range hγ

/-- The point `(1, 0, 0, 0)` is on the boundary of the hemisphere. -/
theorem ptOne_mem_boundary : ptOne ∈ (𝓡∂ 2).boundary Hemi := by
  rw [boundary_hemi]
  simp [ptOne, ofCoords]

section Sum

variable {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 2) M'] {f : M → M'}

/-- A hemisphere and further surfaces in the sphere and further surfaces: the boundary points
that do not go to the boundary form one component, the great circle. -/
theorem glued_sumMap (hf : MapsTo f ((𝓡∂ 2).boundary M) ((𝓡∂ 2).boundary M')) :
    (𝓡∂ 2).boundary (Hemi ⊕ M) \ Sum.map incl f ⁻¹' (𝓡∂ 2).boundary (Sphere2 ⊕ M') =
      connectedComponentIn ((𝓡∂ 2).boundary (Hemi ⊕ M)) (Sum.inl ptOne) := by
  have hb : (Sum.inl ptOne : Hemi ⊕ M) ∈ Sum.inl '' (𝓡∂ 2).boundary Hemi :=
    mem_image_of_mem _ ptOne_mem_boundary
  rw [ModelWithCorners.boundary_disjointUnion, ModelWithCorners.boundary_disjointUnion,
    boundary_sphere, image_empty, empty_union]
  refine subset_antisymm ?_ fun p hp => ⟨connectedComponentIn_subset _ _ hp, ?_⟩
  · rintro _ ⟨⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩, h⟩
    · exact (isConnected_boundary_hemi.isPreconnected.image _
        continuous_inl.continuousOn).subset_connectedComponentIn hb subset_union_left
        (mem_image_of_mem _ hq)
    · exact absurd (mem_image_of_mem _ (hf hq)) h
  · obtain ⟨q, rfl⟩ := isPreconnected_connectedComponentIn.subset_isClopen
      ⟨isClosed_range_inl, isOpen_range_inl⟩
      ⟨_, mem_connectedComponentIn (Or.inl hb), ptOne, rfl⟩ hp
    rintro ⟨_, _, h⟩
    cases h

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [ChartedSpace (EuclideanHalfSpace 2) M'] in
/-- What a hemisphere and further surfaces leave out of the sphere and these surfaces is a
disc. -/
theorem isOfType_sumMap (hf : Surjective f) :
    Surface.IsOfType ↥(closure (range (Sum.map incl f))ᶜ) 0 1 0 := by
  have h : (range (Sum.map incl f))ᶜ = Sum.inl '' (range incl)ᶜ := by
    ext (p | p)
    · simp
    · obtain ⟨q, rfl⟩ := hf p
      simp
  have hc : closure (range (Sum.map incl f))ᶜ = Sum.inl '' {p : Sphere2 | p.1.1 2 ≤ 0} := by
    rw [h, ← closure_compl_range_incl]
    exact (Topology.IsClosedEmbedding.inl.closure_image_eq _)
  exact (isOfType_lower.of_homeomorph
    (Topology.IsEmbedding.inl.homeomorphImage _)).of_homeomorph (Homeomorph.setCongr hc.symm)

end Sum

/-- The closed hemisphere without `(1, 0, 0, 0)`. -/
def punctured : TopologicalSpace.Opens Hemi := ⟨{ptOne}ᶜ, isOpen_compl_singleton⟩

/-- The punctured hemisphere lies in the sphere as the hemisphere without `(1, 0, 0, 0)`. -/
theorem range_punctured :
    range (incl ∘ (Subtype.val : punctured → Hemi)) = range incl \ {eastPoint} := by
  rw [range_comp, Subtype.range_coe]
  show incl '' {ptOne}ᶜ = _
  have hi : Injective incl := fun p q h => Subtype.ext (congrArg (fun r : Sphere2 => r.1) h)
  rw [compl_eq_univ_sdiff, image_sdiff hi, image_univ, image_singleton]
  rfl

/-- The punctured hemisphere is not closed in the sphere. -/
theorem not_isClosed_range_punctured :
    ¬ IsClosed (range (incl ∘ (Subtype.val : punctured → Hemi))) := by
  intro h
  have hmem : ptOne ∈ closure ((𝓡∂ 2).boundary Hemi \ {ptOne}) := by
    let γ : ℝ → Hemi := fun t => ofCoords (WithLp.toLp 2 ![Real.cos t, Real.sin t, 0, 0])
      (by simp) (by simp) (by simp)
    have hγ : Continuous γ := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i => ?_)) _) _
      fin_cases i <;> simp <;> fun_prop
    have h0 : γ 0 = ptOne := Subtype.ext (Subtype.ext (by simp [γ, ptOne, ofCoords]))
    rw [← h0]
    refine mem_closure_of_tendsto ((hγ.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))) ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
    refine ⟨by rw [boundary_hemi]; simp [γ, ofCoords], fun h' => ?_⟩
    have h1 := congrArg (fun q : Hemi => q.1.1 1) ((h' : γ t = _).trans h0)
    simp [γ, ptOne, ofCoords] at h1
    exact (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne' h1
  have h' : incl ptOne ∈ range (incl ∘ (Subtype.val : punctured → Hemi)) := by
    refine h.closure_subset (map_mem_closure contMDiff_incl.continuous hmem fun p hp => ?_)
    exact ⟨⟨p, hp.2⟩, rfl⟩
  rw [range_punctured] at h'
  exact h'.2 rfl

/-- The boundary of the punctured hemisphere is connected. -/
theorem isConnected_boundary_punctured : IsConnected ((𝓡∂ 2).boundary punctured) := by
  rw [ModelWithCorners.boundary_open]
  have hs : IsConnected ((𝓡∂ 2).boundary Hemi \ {ptOne}) :=
    range_stereo ▸ isConnected_range continuous_stereo
  refine ⟨?_, Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_⟩
  · obtain ⟨p, hp, hp'⟩ := hs.nonempty
    exact ⟨⟨p, hp'⟩, hp⟩
  · convert hs.isPreconnected using 1
    ext p
    exact ⟨fun ⟨q, hq, h⟩ => h ▸ ⟨hq, q.2⟩, fun h => ⟨⟨p, h.2⟩, h.1, rfl⟩⟩

/-- What the punctured hemisphere leaves out closes up to a disc. -/
theorem isOfType_punctured :
    Surface.IsOfType ↥(closure (range (incl ∘ (Subtype.val : punctured → Hemi)))ᶜ) 0 1 0 := by
  refine isOfType_lower.of_homeomorph (Homeomorph.setCongr ?_)
  rw [range_punctured, sdiff_eq, compl_inter, compl_compl, closure_union, closure_compl_range_incl,
    closure_singleton, union_eq_left.2]
  rintro _ rfl
  simp [eastPoint]

end

end StableMappingClass.Hemisphere
