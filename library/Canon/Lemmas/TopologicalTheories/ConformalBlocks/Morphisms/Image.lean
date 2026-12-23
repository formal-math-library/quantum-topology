/-
Images of pointed curves under diffeomorphisms of marked surfaces.
-/
import Canon.Bordism.MarkedMorphismComp
import Canon.TopologicalTheories.ConformalBlocks.Vacua
import Canon.Lemmas.ConformalBlock.Coordinates.Biholomorphism
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Paths.DilationPath
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Canon.Lemmas.StableMappingClass.Moduli.Maps.OpenEmbedding

/-!
# Images of pointed curves

A diffeomorphism of marked surfaces carries the complex structure, the points and the coordinates
of a pointed curve to those of a pointed curve on the other surface.  Images compose, invert and
respect the adding of further points.

## Main definitions and results

* `FarTopology.ConformalBlocks.PointedCurve.image`: the image curve.
* `FarTopology.ConformalBlocks.PointedCurve.isImage_image`: every curve has an image.
* `FarTopology.ConformalBlocks.PointedCurve.IsImage.symm`, `IsImage.trans`: inverse and composite.
* `FarTopology.ConformalBlocks.PointedCurve.IsImage.isExtension`: images respect extensions.
-/

open Set Filter Topology BordismB BordismB.MarkedSurface
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

/-- The inverse of a diffeomorphism, as a homeomorphism onto the curve of a complex structure. -/
def ComplexStructure.toCurve {S T : BordismB.ClosedOrientedManifold 2} (C : ComplexStructure S)
    (φ : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.carrier) : T.carrier ≃ₜ C.Curve :=
  φ.symm.toHomeomorph

/-- The complex structure carried over by a diffeomorphism which preserves orientation. -/
def ComplexStructure.image {S T : BordismB.ClosedOrientedManifold 2} (C : ComplexStructure S)
    (φ : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.carrier) (hφ : S.orientation.Preserves T.orientation φ) :
    ComplexStructure T where
  chartedSpace := (C.toCurve φ).chartedSpacePullback
  isRiemannSurface :=
    letI := (C.toCurve φ).chartedSpacePullback (H := ℂ)
    { toIsManifold := (C.toCurve φ).isManifold_pullback 𝓘(ℂ) ω
      toT2Space := inferInstance }
  contMDiffOn_chart := by
    rintro _ ⟨e, he, rfl⟩
    exact (C.contMDiffOn_chart e he).comp φ.symm.contMDiff.contMDiffOn fun y hy => hy.2
  preservesAt_chart := by
    rintro _ ⟨e, he, rfl⟩ y hy
    exact (C.preservesAt_chart e he _ hy.2).comp (hφ.diffeomorph_symm y)
      (((C.contMDiffOn_chart e he).contMDiffAt (e.open_source.mem_nhds hy.2)).mdifferentiableAt
        (by simp))
      (φ.symm.mdifferentiable (by simp) y)

/-- The diffeomorphism is a biholomorphism onto the carried complex structure. -/
def ComplexStructure.imageEquiv {S T : BordismB.ClosedOrientedManifold 2} (C : ComplexStructure S)
    (φ : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.carrier) (hφ : S.orientation.Preserves T.orientation φ) :
    Diffeomorph 𝓘(ℂ) 𝓘(ℂ) C.Curve (C.image φ hφ).Curve ω :=
  letI := (C.toCurve φ).chartedSpacePullback (H := ℂ)
  ((C.toCurve φ).diffeomorphPullback 𝓘(ℂ) ω).symm

variable {S T U : MarkedSurface} {m m' : ℕ}

/-- The bijection of the marked points of a diffeomorphism of marked surfaces. -/
def markedEquiv (φ : Morphism.MarkedDiffeo S T) : S.points ≃ T.points :=
  φ.1.toEquiv.subtypeEquiv fun x => (φ.2.apply_mem_points_iff x).symm

/-- The bijection of the indices of the points of a curve and of its image. -/
def indexEquiv (φ : Morphism.MarkedDiffeo S T) (m : ℕ) : PointIndex S m ≃ PointIndex T m :=
  (markedEquiv φ).sumCongr (Equiv.refl (Fin m))

namespace PointedCurve

/-- The coordinate ray condition is carried by a diffeomorphism of marked surfaces. -/
theorem coord_ray_comp_symm (c : PointedCurve S m) (φ : Morphism.MarkedDiffeo S T) (q : T.points)
    (v : TangentSpace (𝓡 2) (q : T.surface.carrier)) (hv : v ≠ 0)
    (hray : rayOfNeZero ℝ v hv = T.ray q) :
    (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (c.coord (.inl ((markedEquiv φ).symm q)) ∘ φ.1.symm)
        (q : T.surface.carrier) v : ℂ).im = 0 ∧
      0 < (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (c.coord (.inl ((markedEquiv φ).symm q)) ∘ φ.1.symm)
        (q : T.surface.carrier) v : ℂ).re := by
  set p := (markedEquiv φ).symm q
  obtain ⟨hp, hr⟩ := φ.2.symm.ray_eq q
  rw [← hray, Module.Ray.map_apply] at hr
  set A := φ.1.symm.mfderivToContinuousLinearEquiv Morphism.infty_ne_zero (q : T.surface.carrier)
  have hd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (c.coord (.inl p)) (φ.1.symm q) := by
    refine ((c.contMDiffOn_coord (.inl p)).contMDiffAt
      ((c.insertion.coord (.inl p)).open_source.mem_nhds ?_)).mdifferentiableAt (by simp)
    show (p : S.surface.carrier) ∈ (c.insertion.coord (.inl p)).source
    exact c.point_inl p ▸ (c.insertion.2 (.inl p)).2.1
  rw [mfderiv_comp_apply (x := (q : T.surface.carrier)) hd
    (φ.1.symm.mdifferentiable Morphism.infty_ne_zero _)]
  exact c.coord_ray p (A v) (A.map_ne_zero_iff.2 hv) hr.symm

/-- **The image of a pointed curve** under a diffeomorphism of marked surfaces. -/
def image (c : PointedCurve S m) (φ : Morphism.MarkedDiffeo S T) : PointedCurve T m where
  complexStructure := c.complexStructure.image φ.1 φ.2.1
  insertion :=
    let P := c.insertion.pushforward (c.complexStructure.imageEquiv φ.1 φ.2.1)
    ⟨((indexEquiv φ m).symm.toEmbedding.trans P.1.1, fun i => P.coord ((indexEquiv φ m).symm i)),
      fun i => P.2 ((indexEquiv φ m).symm i)⟩
  point_inl q := (congrArg φ.1 (c.point_inl ((markedEquiv φ).symm q))).trans
    (φ.1.apply_symm_apply _)
  exists_point_mem y := by
    obtain ⟨i, hi⟩ := c.exists_point_mem (φ.1.symm y)
    refine ⟨indexEquiv φ m i, ?_⟩
    show φ.1 (c.point ((indexEquiv φ m).symm (indexEquiv φ m i))) ∈ connectedComponent y
    rw [Equiv.symm_apply_apply, ← φ.1.apply_symm_apply y]
    exact φ.1.continuous.image_connectedComponent_subset _ (mem_image_of_mem _ hi)
  coord_ray q v hv hray := c.coord_ray_comp_symm φ q v hv hray

/-- The image is an image. -/
theorem isImage_image (c : PointedCurve S m) (φ : Morphism.MarkedDiffeo S T) :
    IsImage φ c (c.image φ) := by
  refine ⟨(c.complexStructure.imageEquiv φ.1 φ.2.1).mdifferentiable (by simp), fun _ => rfl,
    fun k => .of_forall fun y => congrArg (c.coord (.inr k)) (φ.1.symm_apply_apply y),
    fun p => .of_forall fun y => ?_⟩
  show c.coord (.inl ((markedEquiv φ).symm (markedEquiv φ p))) (φ.1.symm (φ.1 y)) = _
  rw [Equiv.symm_apply_apply, φ.1.symm_apply_apply]

namespace IsImage

variable {φ : Morphism.MarkedDiffeo S T} {ψ : Morphism.MarkedDiffeo T U}
  {c : PointedCurve S m} {c' : PointedCurve T m} {c'' : PointedCurve U m}

/-- The points of an image are the images of the points. -/
theorem point_eq (h : IsImage φ c c') (i : PointIndex S m) :
    c'.point (indexEquiv φ m i) = φ.1 (c.point i) := by
  rcases i with p | k
  · exact (c'.point_inl (markedEquiv φ p)).trans (congrArg φ.1 (c.point_inl p).symm)
  · exact h.2.1 k

/-- The coordinates of an image, read through the diffeomorphism, are the coordinates. -/
theorem coord_eventuallyEq (h : IsImage φ c c') (i : PointIndex S m) :
    c'.coord (indexEquiv φ m i) ∘ φ.1 =ᶠ[𝓝 (c.point i)] c.coord i := by
  rcases i with p | k
  · have e : c.point (.inl p) = (p : S.surface.carrier) := c.point_inl p
    rw [e]
    exact h.2.2.2 p
  · exact h.2.2.1 k

/-- The inverse of the diffeomorphism is holomorphic from an image back. -/
theorem mdifferentiable_symm (h : IsImage φ c c') :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := c'.complexStructure.Curve)
      (M' := c.complexStructure.Curve) φ.1.symm := by
  intro y
  have : Nonempty S.surface.carrier := ⟨φ.1.symm y⟩
  have : Nonempty c.complexStructure.Curve := this
  have he : IsOpenEmbedding (φ.1 : c.complexStructure.Curve → c'.complexStructure.Curve) :=
    φ.1.toHomeomorph.isOpenEmbedding
  refine ((StableMappingClass.Moduli.mdifferentiableOn_invFun h.1 he y
    (φ.1.surjective y)).mdifferentiableAt
      (mem_of_superset univ_mem fun z _ => φ.1.surjective z)).congr_of_eventuallyEq
    (.of_forall fun z => φ.1.injective ?_)
  exact (φ.1.apply_symm_apply z).trans (Function.rightInverse_invFun φ.1.surjective z).symm

/-- A diffeomorphism as a biholomorphism between a curve and its image. -/
def biholomorph (h : IsImage φ c c') :
    Diffeomorph 𝓘(ℂ) 𝓘(ℂ) c.complexStructure.Curve c'.complexStructure.Curve ω where
  toEquiv := φ.1.toEquiv
  contMDiff_toFun := contMDiffOn_univ.1 (StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn isOpen_univ
    h.1.mdifferentiableOn)
  contMDiff_invFun := contMDiffOn_univ.1 (StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn isOpen_univ
    h.mdifferentiable_symm.mdifferentiableOn)

/-- A curve is its own image under the identity. -/
protected theorem refl (c : PointedCurve S m) :
    IsImage ⟨_, Morphism.isMarkedDiffeo_refl S⟩ c c :=
  ⟨mdifferentiable_id, fun _ => rfl, fun _ => .of_forall fun _ => rfl,
    fun _ => .of_forall fun _ => rfl⟩

/-- **The original curve is the image of its image** under the inverse. -/
protected theorem symm (h : IsImage φ c c') : IsImage ⟨φ.1.symm, φ.2.symm⟩ c' c := by
  refine ⟨h.mdifferentiable_symm, fun k => ?_, fun k => ?_, fun q => ?_⟩
  · rw [h.2.1 k]
    exact (φ.1.symm_apply_apply _).symm
  · have e := φ.1.symm.continuous.tendsto (c'.point (.inr k))
    rw [h.2.1 k, φ.1.symm_apply_apply] at e
    filter_upwards [(h.2.1 k) ▸ e.eventually (h.2.2.1 k)] with y hy
    exact ((φ.1.apply_symm_apply y) ▸ hy).symm
  · set p := (markedEquiv φ).symm q
    filter_upwards [(φ.1.symm.continuous.tendsto (q : T.surface.carrier)).eventually (h.2.2.2 p)]
      with y hy
    rw [φ.1.apply_symm_apply] at hy
    have e : (⟨φ.1 p, (φ.2.apply_mem_points_iff p).2 p.2⟩ : T.points) = q :=
      (markedEquiv φ).apply_symm_apply q
    rw [e] at hy
    exact hy.symm

/-- **An image of an image** is the image under the composite. -/
protected theorem trans (h : IsImage φ c c') (h' : IsImage ψ c' c'') :
    IsImage (Morphism.MarkedDiffeo.trans φ ψ) c c'' := by
  refine ⟨h'.1.comp h.1, fun k => ?_, fun k => ?_, fun p => ?_⟩
  · rw [h'.2.1 k, h.2.1 k]
    rfl
  · have e := (φ.1.continuous.tendsto (c.point (.inr k))).eventually (h.2.1 k ▸ h'.2.2.1 k)
    filter_upwards [e, h.2.2.1 k] with y hy hy'
    exact hy.trans hy'
  · filter_upwards [(φ.1.continuous.tendsto (p : S.surface.carrier)).eventually
      (h'.2.2.2 (markedEquiv φ p)), h.2.2.2 p] with y hy hy'
    exact hy.trans hy'

/-- **Images respect extensions.** -/
theorem isExtension {j : Fin m ↪ Fin m'} {d : PointedCurve S m'} {d' : PointedCurve T m'}
    (h : IsImage φ c c') (h' : IsImage φ d d') (hj : IsExtension j c d) :
    IsExtension j c' d' := by
  refine ⟨?_, fun i => ?_⟩
  · intro y
    have e := ((h'.1.comp hj.1).comp h.mdifferentiable_symm) y
    refine e.congr_of_eventuallyEq (.of_forall fun z => ?_)
    exact (φ.1.apply_symm_apply z).symm
  · obtain ⟨i, rfl⟩ := (indexEquiv φ m).surjective i
    have hi : (indexEquiv φ m i).map id j = indexEquiv φ m' (i.map id j) := by
      rcases i with p | k <;> rfl
    rw [hi, h'.point_eq, h.point_eq, (hj.2 i).1]
    refine ⟨rfl, ?_⟩
    have e := (h'.coord_eventuallyEq (i.map id j))
    rw [(hj.2 i).1] at e
    have e' := φ.1.symm.continuous.tendsto (φ.1 (c.point i))
    rw [φ.1.symm_apply_apply] at e'
    filter_upwards [e'.eventually ((e.trans (hj.2 i).2).trans (h.coord_eventuallyEq i).symm)]
      with y hy
    simpa using hy

/-- Two images of one curve extend one another. -/
theorem isExtension_refl {d : PointedCurve T m} (h : IsImage φ c c') (h' : IsImage φ c d) :
    IsExtension (Function.Embedding.refl _) c' d :=
  h.isExtension h' ⟨mdifferentiable_id, fun i =>
    ⟨by cases i <;> rfl, by cases i <;> exact .of_eq rfl⟩⟩

end IsImage

end PointedCurve

end FarTopology.ConformalBlocks

end
