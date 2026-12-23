/-
Discs and spheres from curves of finite energy on the half plane and the plane.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Bridge.Disc
import Canon.Lemmas.Symplectic.GromovCompactness.Puncture.Extend

/-!
# Components of limits

A curve of finite energy on the half plane or on the plane closes up at infinity to a disc or a
sphere, whose area is its energy.

## Main definitions

* `Symplectic.GromovCompactness.discOfHalfPlane v q`: the disc, `q` at the point of infinity.
* `Symplectic.GromovCompactness.sphereOfPlane v q`: the sphere.

## Main results

* `isDisc_discOfHalfPlane`, `reparametrise_discOfHalfPlane`, `isSphere_sphereOfPlane`.
* `IsCurveSetting.exists_isDisc`, `IsCurveSetting.exists_isSphere`: with areas.
-/

open Set Metric Filter JHolomorphic MeasureTheory
open Canon.Models.RiemannSphereOnePoint (sphereInv sphereInv_zero sphereInv_coe_of_ne)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Symplectic.GromovCompactness

/-- The denominator of the Cayley map. -/
theorem denom_cayleyGL (z : ℂ) : cayleyGL 1 0 * z + cayleyGL 1 1 = z + 1 := by
  simp [cayleyGL, Matrix.GeneralLinearGroup.mkOfDetNeZero]

/-- The Cayley map in the coordinate `z`. -/
theorem mobiusMap_cayleyGL (z : ℂ) : mobiusMap cayleyGL z = (1 - z) / (z + 1) := by
  rw [mobiusMap_eq_div, denom_cayleyGL]
  simp [cayleyGL, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  ring

/-- Off `-1` the Cayley map is an involution. -/
theorem mobiusMap_cayleyGL_self {z : ℂ} (hz : z ≠ -1) :
    mobiusMap cayleyGL z ≠ -1 ∧ mobiusMap cayleyGL (mobiusMap cayleyGL z) = z := by
  have h1 : z + 1 ≠ 0 := fun h => hz (eq_neg_of_add_eq_zero_left h)
  have h2 : mobiusMap cayleyGL z + 1 ≠ 0 := by
    rw [mobiusMap_cayleyGL, div_add_one h1]
    rw [show 1 - z + (z + 1) = 2 by ring]
    simp [h1]
  refine ⟨fun h => h2 (by rw [h]; ring), ?_⟩
  rw [mobiusMap_cayleyGL, mobiusMap_cayleyGL, div_eq_iff (by rwa [mobiusMap_cayleyGL] at h2)]
  field_simp
  ring

/-- The Cayley map takes the disc less `-1` to the half plane, interior to interior. -/
theorem re_mobiusMap_cayleyGL {z : ℂ} (hz : z ≠ -1) :
    (z ∈ closedBall (0 : ℂ) 1 → 0 ≤ (mobiusMap cayleyGL z).re) ∧
      (z ∈ ball (0 : ℂ) 1 ↔ 0 < (mobiusMap cayleyGL z).re) := by
  obtain ⟨hne, heq⟩ := mobiusMap_cayleyGL_self hz
  have hd : cayleyGL 1 0 * mobiusMap cayleyGL z + cayleyGL 1 1 ≠ 0 := by
    rw [denom_cayleyGL]; exact fun h => hne (eq_neg_of_add_eq_zero_left h)
  have h1 := mapsHalfSphere_cayleyGL.mem_closedBall_iff hd
  have h2 := mapsHalfSphere_cayleyGL.mem_ball_iff hd
  rw [heq] at h1 h2
  exact ⟨h1.1, h2⟩

/-- About `-1` the disc is read by the Cayley map at the opposite point, inverted. -/
theorem planeInv_cayleyGL_neg {z : ℂ} (hz1 : z ≠ -1) (hz : z ≠ 1) :
    Complex.equivRealProdCLM (mobiusMap cayleyGL (-z)) ≠ 0 ∧
      planeInv (Complex.equivRealProdCLM (mobiusMap cayleyGL (-z))) =
        Complex.equivRealProdCLM (mobiusMap cayleyGL z) := by
  have hne : mobiusMap cayleyGL (-z) ≠ 0 := by
    simp only [mobiusMap_cayleyGL, sub_neg_eq_add]
    refine div_ne_zero (fun h => hz1 ?_) fun h => hz ?_
    · linear_combination h
    · linear_combination -h
  refine ⟨fun h => hne (Complex.equivRealProdCLM.injective (h.trans (map_zero _).symm)), ?_⟩
  rw [planeInv_eq_inv, ContinuousLinearEquiv.symm_apply_apply]
  congr 1
  simp only [mobiusMap_cayleyGL, sub_neg_eq_add, inv_div]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] {L : Set M}

/-- The map of the disc that is the curve `v` after the Cayley map, with value `q` at `-1`. -/
def discOfHalfPlane (v : ℝ × ℝ → M) (q : M) (z : ℂ) : M :=
  if z = -1 then q else v (Complex.equivRealProdCLM (mobiusMap cayleyGL z))

/-- The map of the sphere that is the curve `v` on the plane, with value `q` at `∞`. -/
def sphereOfPlane (v : ℝ × ℝ → M) (q : M) (x : OnePoint ℂ) : M :=
  x.elim q fun z => v (Complex.equivRealProdCLM z)

omit [TopologicalSpace M] in
/-- Read on the half plane, the disc is the curve. -/
theorem reparametrise_discOfHalfPlane (v : ℝ × ℝ → M) (q : M) {z : ℝ × ℝ} (hz : z ∈ halfPlane) :
    reparametrise (discOfHalfPlane v q) cayleyGL (planePoint z) = v z := by
  have hy : Complex.equivRealProdCLM.symm z ≠ -1 := fun h => by
    have h0 := mem_halfPlane_iff_re.1 hz
    rw [h] at h0
    norm_num at h0
  obtain ⟨h1, h2⟩ := mobiusMap_cayleyGL_self hy
  show discOfHalfPlane v q (mobiusMap cayleyGL (Complex.equivRealProdCLM.symm z)) = v z
  rw [discOfHalfPlane, if_neg h1, h2, ContinuousLinearEquiv.apply_symm_apply]

variable [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E]
  {J : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

omit [FiniteDimensional ℝ E] in
/-- An almost complex structure squares to minus one. -/
theorem apply_apply_of_isAlmostComplexStructure (hJ : IsAlmostComplexStructure J) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, E) x) : J x (J x ξ) = -ξ := by
  simpa using congrArg (fun T => T ξ) (hJ.comp_self x)

/-- **The disc.**  A curve on the half plane that extends about infinity closes up to a disc. -/
theorem isDisc_discOfHalfPlane (hJ : IsAlmostComplexStructure J) {v w : ℝ × ℝ → M}
    (hv : IsHolomorphicOn L J halfPlane univ v) (hw : IsHolomorphicOn L J halfPlane univ w)
    (hwv : ∀ z, z ≠ 0 → w z = v (planeInv z)) :
    IsDisc J L (discOfHalfPlane v (w 0)) := by
  have hsq := apply_apply_of_isAlmostComplexStructure hJ
  set C := closedBall (0 : ℂ) 1
  set U := discOfHalfPlane v (w 0)
  have hint : interior C = ball 0 1 := interior_closedBall _ one_ne_zero
  have hm1 : ∀ z ∈ interior C, z ≠ -1 := fun z hz h => by simp [hint, h] at hz
  set O : Set ℂ := {z | z ≠ -1}
  have hO : IsOpen O := isOpen_ne
  have hd : DifferentiableOn ℂ (mobiusMap cayleyGL) O :=
    (differentiableOn_mobiusMap _).mono fun z hz => by
      rw [mem_ofPred_eq, denom_cayleyGL]; exact fun h => hz (eq_neg_of_add_eq_zero_left h)
  obtain ⟨h1, h1eq⟩ := hv.comp_conformal_complex hsq (C := C) hO hd
    (fun z hz => ⟨mem_univ _, mem_halfPlane_iff_re.2 (by
      rw [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
      exact (re_mobiusMap_cayleyGL hz.2).1 hz.1)⟩)
    (fun z hz => mem_interior_halfPlane_iff_re.2 (by
      rw [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
      exact (re_mobiusMap_cayleyGL hz.2).2.1 (hint ▸ hz.1)))
  have hU1 : ∀ z ∈ O, U z = (v ∘ Complex.equivRealProdCLM ∘ mobiusMap cayleyGL) z :=
    fun z hz => if_neg hz
  -- the chart about `-1`
  set O₂ : Set ℂ := {z | z ≠ 1}
  set f₂ : ℂ → ℂ := fun z => mobiusMap cayleyGL (-z)
  have hd₂ : DifferentiableOn ℂ f₂ O₂ := hd.comp (differentiable_id.neg.differentiableOn)
    fun z hz h => hz (neg_inj.1 h)
  obtain ⟨h2, -⟩ := hw.comp_conformal_complex hsq (C := C) (O := O₂) isOpen_ne hd₂
    (fun z hz => ⟨mem_univ _, mem_halfPlane_iff_re.2 (by
      rw [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
      exact (re_mobiusMap_cayleyGL fun h => hz.2 (neg_inj.1 h)).1 (by simpa [C] using hz.1))⟩)
    (fun z hz => mem_interior_halfPlane_iff_re.2 (by
      rw [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
      exact (re_mobiusMap_cayleyGL fun h => hz.2 (neg_inj.1 h)).2.1
        (by simpa [hint] using hz.1)))
  have hU2 : ∀ z ∈ O₂, U z = (w ∘ Complex.equivRealProdCLM ∘ f₂) z := by
    intro z hz
    rcases eq_or_ne z (-1) with rfl | hz1
    · rw [show U (-1) = w 0 from if_pos rfl]
      simp only [Function.comp_apply, f₂, mobiusMap_cayleyGL, neg_neg, sub_self, zero_div, map_zero]
    obtain ⟨hne, heq⟩ := planeInv_cayleyGL_neg hz1 hz
    rw [show U z = _ from if_neg hz1, Function.comp_apply, Function.comp_apply, hwv _ hne, heq]
  have hsmooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U C := by
    refine contMDiffOn_of_locally_contMDiffOn fun z hz => ?_
    rcases eq_or_ne z (-1) with rfl | hz1
    · exact ⟨O₂, isOpen_ne, by norm_num [O₂], h2.congr fun y hy => hU2 y hy.2⟩
    · exact ⟨O, hO, hz1, h1.congr fun y hy => hU1 y hy.2⟩
  refine ⟨jHolomorphic_of_equation_interior hJ (convex_closedBall _ _)
    (by rw [hint]; exact nonempty_ball.2 one_pos) hsmooth fun z hz => ?_, fun z hz => ?_⟩
  · have hev : U =ᶠ[𝓝 z] v ∘ Complex.equivRealProdCLM ∘ mobiusMap cayleyGL :=
      eventually_of_mem (hO.mem_nhds (hm1 z hz)) hU1
    rw [hev.mfderiv_eq, hev.eq_of_nhds]
    exact h1eq z ⟨hz, hm1 z hz⟩
  · rcases eq_or_ne z (-1) with rfl | hz1
    · rw [show U (-1) = w 0 from if_pos rfl]
      exact hw.edge 0 ⟨mem_univ _, by simp [halfPlane]⟩ (by simp [interior_halfPlane])
    rw [hU1 z hz1]
    refine hv.edge _ ⟨mem_univ _, mem_halfPlane_iff_re.2 ?_⟩ fun h => ?_
    · rw [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
      exact (re_mobiusMap_cayleyGL hz1).1 (sphere_subset_closedBall hz)
    · rw [mem_interior_halfPlane_iff_re, Function.comp_apply,
        ContinuousLinearEquiv.symm_apply_apply, ← (re_mobiusMap_cayleyGL hz1).2] at h
      exact (mem_ball.1 h).ne (mem_sphere.1 hz)

/-- **The sphere.**  A curve on the plane that extends about infinity closes up to a sphere. -/
theorem isSphere_sphereOfPlane (hJ : IsAlmostComplexStructure J) {v w : ℝ × ℝ → M}
    (hv : IsHolomorphicOn L J univ univ v) (hw : IsHolomorphicOn L J univ univ w)
    (hwv : ∀ z, z ≠ 0 → w z = v (planeInv z)) :
    IsSphere J (sphereOfPlane v (w 0)) := by
  have hsq := apply_apply_of_isAlmostComplexStructure hJ
  have key : ∀ {f : ℝ × ℝ → M}, IsHolomorphicOn L J univ univ f →
      JHolomorphic.IsHolomorphicOn J (fun z : ℂ => f (Complex.equivRealProdCLM z)) univ := by
    intro f hf
    obtain ⟨h1, h2⟩ := hf.comp_conformal_complex hsq (C := univ) isOpen_univ differentiableOn_id
      (by simp [MapsTo]) (by simp [MapsTo])
    simp only [inter_univ, interior_univ] at h1 h2
    exact jHolomorphic_of_equation_interior hJ convex_univ (by simp) h1 fun z _ =>
      h2 z (mem_univ z)
  refine ⟨key hv, ?_⟩
  have heq : (fun z : ℂ => sphereOfPlane v (w 0) (sphereInv (z : OnePoint ℂ))) =
      fun z : ℂ => w (Complex.equivRealProdCLM z) := by
    funext z
    rcases eq_or_ne z 0 with rfl | hz
    · rw [sphereInv_zero, map_zero]; rfl
    · have hz' : Complex.equivRealProdCLM z ≠ 0 := fun h =>
        hz (Complex.equivRealProdCLM.injective (h.trans (map_zero _).symm))
      rw [sphereInv_coe_of_ne hz]
      show v (Complex.equivRealProdCLM z⁻¹) = w (Complex.equivRealProdCLM z)
      rw [hwv _ hz', planeInv_eq_inv, ContinuousLinearEquiv.symm_apply_apply]
  rw [heq]
  exact key hw

variable {σ : SymplecticForm 𝓘(ℝ, E) M} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : M → W} {Ω : M → W →L[ℝ] W →L[ℝ] ℝ}
  {Js : Option ℕ → ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : Option ℕ}
  {v : ℝ × ℝ → M}

/-- A curve of finite energy on a whole side extends about infinity. -/
theorem IsCurveSetting.exists_about_infty (h : IsCurveSetting L e Ω Js) {S : Set (ℝ × ℝ)}
    (hS : IsCurveSide S) (hv : IsHolomorphicOn L (Js i) S univ v)
    (hE : energyOn Ω e S v univ ≠ ⊤) :
    ∃ w, IsHolomorphicOn L (Js i) S univ w ∧ ∀ z, z ≠ 0 → w z = v (planeInv z) := by
  obtain ⟨w, hw, hwv⟩ := h.exists_isHolomorphicOn_planeInv hS hv (R := 0) (subset_univ _)
    (ne_top_of_le_ne_top hE (energyOn_mono (subset_univ _)))
  exact ⟨w, by simpa using hw, hwv⟩

omit [FiniteDimensional ℝ E] in
/-- **The area of the disc** that a curve on the half plane closes up to is the energy. -/
theorem IsCurveSetting.energyOn_eq_area_discOfHalfPlane (h : IsCurveSetting L e Ω Js)
    (hσ : σ.IsTamed (Js i))
    (hΩσ : ∀ (x : M) (ξ η : TangentSpace 𝓘(ℝ, E) x),
      Ω x (pushTangent e x ξ) (pushTangent e x η) = σ.toFun x ![ξ, η])
    {q : M} (hd : IsDisc (Js i) L (discOfHalfPlane v q)) :
    energyOn Ω e halfPlane v univ =
      ENNReal.ofReal (σ.area (discOfHalfPlane v q) (closedBall 0 1)) ∧
      0 ≤ σ.area (discOfHalfPlane v q) (closedBall 0 1) := by
  obtain ⟨hen, hnn⟩ := energyOn_discReading_univ h.target.contMDiff h.continuous_form h.form_self
    hΩσ hσ hd (h.sq_apply i) mapsHalfSphere_cayleyGL
  refine ⟨?_, hnn⟩
  rw [← hen]
  exact energyOn_congr_compl (IsCurveSide.isSideSet (Or.inr rfl)).isClosed.measurableSet
    MeasurableSet.univ (B := ∅) fun z hz => (reparametrise_discOfHalfPlane v _ hz.1).symm

/-- **A disc component**: a curve of finite energy on the half plane is, read on the disc, a disc
whose area is the energy. -/
theorem IsCurveSetting.exists_isDisc (h : IsCurveSetting L e Ω Js)
    (hJ : IsAlmostComplexStructure (Js i)) (hσ : σ.IsTamed (Js i))
    (hΩσ : ∀ (x : M) (ξ η : TangentSpace 𝓘(ℝ, E) x),
      Ω x (pushTangent e x ξ) (pushTangent e x η) = σ.toFun x ![ξ, η])
    (hv : IsHolomorphicOn L (Js i) halfPlane univ v) (hE : energyOn Ω e halfPlane v univ ≠ ⊤) :
    ∃ w, IsHolomorphicOn L (Js i) halfPlane univ w ∧ (∀ z, z ≠ 0 → w z = v (planeInv z)) ∧
      IsDisc (Js i) L (discOfHalfPlane v (w 0)) ∧
      energyOn Ω e halfPlane v univ =
        ENNReal.ofReal (σ.area (discOfHalfPlane v (w 0)) (closedBall 0 1)) ∧
      0 ≤ σ.area (discOfHalfPlane v (w 0)) (closedBall 0 1) := by
  obtain ⟨w, hw, hwv⟩ := h.exists_about_infty (Or.inr rfl) hv hE
  have hd := isDisc_discOfHalfPlane hJ hv hw hwv
  exact ⟨w, hw, hwv, hd, h.energyOn_eq_area_discOfHalfPlane hσ hΩσ hd⟩

/-- **A sphere component**: a curve of finite energy on the plane is a sphere whose area is the
energy. -/
theorem IsCurveSetting.exists_isSphere (h : IsCurveSetting L e Ω Js)
    (hJ : IsAlmostComplexStructure (Js i)) (hσ : σ.IsTamed (Js i))
    (hΩσ : ∀ (x : M) (ξ η : TangentSpace 𝓘(ℝ, E) x),
      Ω x (pushTangent e x ξ) (pushTangent e x η) = σ.toFun x ![ξ, η])
    (hv : IsHolomorphicOn L (Js i) univ univ v) (hE : energyOn Ω e univ v univ ≠ ⊤) :
    ∃ w, IsHolomorphicOn L (Js i) univ univ w ∧ (∀ z, z ≠ 0 → w z = v (planeInv z)) ∧
      IsSphere (Js i) (sphereOfPlane v (w 0)) ∧
      energyOn Ω e univ v univ =
        ENNReal.ofReal (σ.area (fun z : ℂ => sphereOfPlane v (w 0) (z : OnePoint ℂ)) univ) ∧
      0 ≤ σ.area (fun z : ℂ => sphereOfPlane v (w 0) (z : OnePoint ℂ)) univ := by
  obtain ⟨w, hw, hwv⟩ := h.exists_about_infty (Or.inl rfl) hv hE
  have hs := isSphere_sphereOfPlane hJ hv hw hwv
  set u : ℂ → M := fun z => sphereOfPlane v (w 0) (z : OnePoint ℂ)
  have hu : JHolomorphic.IsHolomorphicOn (Js i) u univ := hs.1
  have hvu : u ∘ Complex.equivRealProdCLM.symm = v := by
    funext z
    exact congrArg v (Complex.equivRealProdCLM.apply_symm_apply z)
  have he := h.target.contMDiff
  have hlin := energyOn_equivRealProd_eq_lintegral he hΩσ hu.1 convex_univ MeasurableSet.univ
    subset_rfl
  simp only [preimage_univ, hvu] at hlin
  have hdens : ∀ z, Ω (u z) (fderivWithin ℝ (e ∘ u) univ z 1)
      (fderivWithin ℝ (e ∘ u) univ z Complex.I) = σ.toFun (u z)
        ![mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z Complex.I] :=
    fun z => by
      rw [fderivWithin_embedding_eq he hu.1 (by simp), fderivWithin_embedding_eq he hu.1 (by simp)]
      exact hΩσ _ _ _
  have hd := (contMDiffOn_iff_contDiffOn.1 (he.comp_contMDiffOn hu.1)).continuousOn_fderivWithin
    uniqueDiffOn_univ (by simp)
  have hc := (((h.continuous_form.comp_continuousOn hu.1.continuousOn).clm_apply
    (hd.clm_apply continuousOn_const)).clm_apply (hd.clm_apply continuousOn_const)).congr
      fun z _ => (hdens z).symm
  have hint : IntegrableOn (fun z => σ.toFun (u z)
      ![mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z Complex.I])
      univ := by
    refine ⟨hc.aestronglyMeasurable MeasurableSet.univ,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z =>
        area_density_nonneg hσ hu (by simp))).2 ?_⟩
    rw [← hlin]
    exact hE.lt_top
  obtain ⟨hen, hnn⟩ := energyOn_equivRealProd he hΩσ hσ hu convex_univ MeasurableSet.univ
    subset_rfl hint
  simp only [preimage_univ, hvu] at hen
  exact ⟨w, hw, hwv, hs, hen, hnn⟩

end Symplectic.GromovCompactness
