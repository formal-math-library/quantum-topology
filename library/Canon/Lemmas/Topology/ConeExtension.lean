/-
The radial extension of maps between subsets of a sphere and orientation-preserving maps of
spheres: first properties.
-/
import Canon.Topology.OrientationPreserving
import Canon.Lemmas.Topology.OrientationPreserving
import Canon.Lemmas.Topology.SphereDegree
import Canon.Lemmas.Topology.LocalDegree

/-!
# Radial extensions and orientation-preserving maps of spheres

* `Sphere.coneExtension f`: the radial extension by zero of a map `f` between subsets of the unit
  sphere; it maps `s • p` to `s • f p` (`Sphere.coneExtension_smul`), and the radial extension of
  a composite is the composite of the radial extensions (`Sphere.coneExtension_comp`).
* `Sphere.isOrientationPreserving_iff_of_radial`: `f` preserves orientation if and only if any
  given map of the ambient space that restricts to the radial extension of `f` on the cone over
  the domain preserves orientation at the points of the interior of the domain; in particular
  this holds for `Sphere.coneExtension f`.
* `Sphere.IsOrientationPreserving.comp`, `Sphere.IsOrientationPreserving.symm`,
  `Sphere.IsOrientationPreserving.restrict`: composites, inverses and restrictions of
  orientation-preserving maps; `Sphere.isOrientationPreserving_iff_restrict_interior`: only the
  interior of the domain matters.
* `LinearIsometryEquiv.det_eq_one_of_isOrientationPreservingAt`: a linear isometry of a
  finite-dimensional real inner product space that preserves orientation at some point, in the
  sense of local degree one, has determinant `1`.
* `LinearIsometryEquiv.joinedToOne_of_det_eq_one`: a linear isometry of determinant `1` is joined
  to the identity through linear isometries (it is a product of reflections in hyperplanes, an
  even number of them, and a product of two reflections is joined to the identity by moving one
  mirror onto the other).
* `LinearIsometryEquiv.isOrientationPreservingAt_iff_det_eq_one`: a linear isometry preserves
  orientation at a point if and only if its determinant is `1`.
* `Sphere.isOrientationPreserving_iff_det_eq_one`: the restriction of a linear isometry to a
  subset of the unit sphere with nonempty interior preserves orientation if and only if the
  isometry has determinant `1`. In particular rotations of a sphere preserve orientation and
  reflections do not.
* `ContinuousLinearMap.isOrientationPreservingAt_iff_det_pos`: a linear map preserves orientation
  at a point if and only if its determinant is positive.
* `isOrientationPreservingAt_smul_self`: a radial rescaling `y ↦ ρ y • y`, with `ρ` positive and
  constant on rays, preserves orientation away from the origin.
* `Sphere.isOrientationPreserving_normalize_iff`: the map `p ↦ A p / ‖A p‖` of the unit sphere
  induced by an invertible linear map `A` preserves orientation on a set with nonempty interior
  if and only if `A` has positive determinant.
-/

open Metric Filter Topology Set

namespace Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U V W U' V' : Set (sphere (0 : E) 1)}

/-- The radial extension of a map `f : U → V` between subsets of the unit sphere of `E`: the map
`E → E` sending `y` to `‖y‖ • f (y / ‖y‖)` when `y / ‖y‖` lies in `U`, and to `0` otherwise (in
particular at `y = 0`). It maps each open ray through a point `p` of `U` linearly onto the ray
through `f p`. -/
noncomputable def coneExtension (f : U → V) (y : E) : E :=
  ‖y‖ • Function.extend (fun p : U => ((p : sphere (0 : E) 1) : E))
    (fun p : U => ((f p : sphere (0 : E) 1) : E)) 0 (‖y‖⁻¹ • y)

/-- The radial extension vanishes at the origin. -/
theorem coneExtension_zero (f : U → V) : coneExtension f 0 = 0 := by
  simp [coneExtension]

/-- The radial extension of `f` maps the point `s • p` of the ray through `p` to `s • f p`. -/
theorem coneExtension_smul (f : U → V) (p : U) {s : ℝ} (hs : 0 < s) :
    coneExtension f (s • ((p : sphere (0 : E) 1) : E)) = s • ((f p : sphere (0 : E) 1) : E) := by
  have hp : ‖((p : sphere (0 : E) 1) : E)‖ = 1 := norm_eq_of_mem_sphere _
  have hnorm : ‖s • ((p : sphere (0 : E) 1) : E)‖ = s := by
    rw [norm_smul, hp, mul_one, Real.norm_of_nonneg hs.le]
  have hinj : Function.Injective (fun p : U => ((p : sphere (0 : E) 1) : E)) :=
    fun a b h => Subtype.ext (Subtype.ext h)
  unfold coneExtension
  rw [hnorm, smul_smul, inv_mul_cancel₀ hs.ne', one_smul, hinj.extend_apply]

/-- On the sphere, the radial extension of `f` is `f`. -/
theorem coneExtension_coe (f : U → V) (p : U) :
    coneExtension f ((p : sphere (0 : E) 1) : E) = ((f p : sphere (0 : E) 1) : E) := by
  simpa using coneExtension_smul f p one_pos

/-- The radial extension of `f : U → V` vanishes off the cone over `U`. -/
theorem coneExtension_of_forall_ne (f : U → V) {y : E}
    (hy : ∀ p : U, ((p : sphere (0 : E) 1) : E) ≠ ‖y‖⁻¹ • y) : coneExtension f y = 0 := by
  unfold coneExtension
  rw [Function.extend_apply' _ _ _ (by rintro ⟨p, hp⟩; exact hy p hp)]
  simp

/-- A nonzero point whose normalisation is the point `p` of the sphere is on the ray of `p`. -/
theorem eq_norm_smul_of_eq {y p : E} (hy : y ≠ 0) (hp : p = ‖y‖⁻¹ • y) : y = ‖y‖ • p := by
  rw [hp, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hy), one_smul]

/-- The radial extension of a composite is the composite of the radial extensions. -/
theorem coneExtension_comp (g : V → W) (f : U → V) :
    coneExtension (g ∘ f) = coneExtension g ∘ coneExtension f := by
  funext y
  rw [Function.comp_apply]
  by_cases hy0 : y = 0
  · subst hy0
    simp [coneExtension_zero]
  by_cases hy : ∃ p : U, ((p : sphere (0 : E) 1) : E) = ‖y‖⁻¹ • y
  · obtain ⟨p, hp⟩ := hy
    have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy0
    have key : coneExtension (g ∘ f) (‖y‖ • ((p : sphere (0 : E) 1) : E)) =
        coneExtension g (coneExtension f (‖y‖ • ((p : sphere (0 : E) 1) : E))) := by
      rw [coneExtension_smul _ _ hpos, coneExtension_smul _ _ hpos, coneExtension_smul _ _ hpos]
      rfl
    rwa [← eq_norm_smul_of_eq hy0 hp] at key
  · push Not at hy
    rw [coneExtension_of_forall_ne _ hy, coneExtension_of_forall_ne _ hy, coneExtension_zero]

/-- Near a point `x` of an open subset `O` of the sphere, every point of `E` lies on the ray of a
point of `O`. -/
theorem eventually_exists_smul {O : Set (sphere (0 : E) 1)} (hO : IsOpen O)
    {x : sphere (0 : E) 1} (hx : x ∈ O) :
    ∀ᶠ y in 𝓝 (x : E), ∃ q ∈ O, ∃ s : ℝ, 0 < s ∧ y = s • (q : E) := by
  obtain ⟨T, hT, rfl⟩ := isOpen_induced_iff.1 hO
  have hx0 : (x : E) ≠ 0 := ne_zero_of_mem_unit_sphere x
  have hcont : ContinuousAt (fun y : E => ‖y‖⁻¹ • y) (x : E) :=
    (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.2 hx0)).smul continuousAt_id
  have hxT : ‖(x : E)‖⁻¹ • (x : E) ∈ T := by
    rw [norm_eq_of_mem_sphere x, inv_one, one_smul]
    exact hx
  filter_upwards [hcont (hT.mem_nhds hxT), isOpen_ne.mem_nhds hx0] with y hyT hy0
  have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have hmem : ‖y‖⁻¹ • y ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  exact ⟨⟨‖y‖⁻¹ • y, hmem⟩, hyT, ‖y‖, hpos, eq_norm_smul_of_eq hy0 rfl⟩

/-- Two maps between subsets of the sphere that agree on an open subset of the sphere have radial
extensions that agree near every point of that open subset. -/
theorem coneExtension_eventuallyEq_of_eqOn {f : U → V} {f' : U' → V'}
    {O : Set (sphere (0 : E) 1)} (hO : IsOpen O) (hOU : O ⊆ U) (hOU' : O ⊆ U')
    (h : ∀ q (hq : q ∈ O), ((f ⟨q, hOU hq⟩ : sphere (0 : E) 1) : E) = f' ⟨q, hOU' hq⟩)
    {x : sphere (0 : E) 1} (hx : x ∈ O) :
    coneExtension f =ᶠ[𝓝 (x : E)] coneExtension f' := by
  filter_upwards [eventually_exists_smul hO hx] with y hy
  obtain ⟨q, hq, s, hs, rfl⟩ := hy
  rw [coneExtension_smul f ⟨q, hOU hq⟩ hs, coneExtension_smul f' ⟨q, hOU' hq⟩ hs, h q hq]

/-- Near a point of an open subset `U` of the sphere, the radial extension of `f : U → V` agrees
with every map `F : E → E` that extends `f` and is positively homogeneous on the rays through
`U`, for instance with every linear map that extends `f`. -/
theorem coneExtension_eventuallyEq (hU : IsOpen U) (f : U → V) (F : E → E)
    (hF : ∀ (p : U) (s : ℝ), 0 < s →
      F (s • ((p : sphere (0 : E) 1) : E)) = s • ((f p : sphere (0 : E) 1) : E)) (x : U) :
    coneExtension f =ᶠ[𝓝 ((x : sphere (0 : E) 1) : E)] F := by
  filter_upwards [eventually_exists_smul hU x.2] with y hy
  obtain ⟨q, hq, s, hs, rfl⟩ := hy
  rw [coneExtension_smul f ⟨q, hq⟩ hs, hF ⟨q, hq⟩ s hs]

/-- The radial extension of a continuous map on an open subset `U` of the sphere is continuous
near every point of `U`. -/
theorem eventually_continuousAt_coneExtension (hU : IsOpen U) {f : U → V} (hf : Continuous f)
    (x : U) :
    ∀ᶠ y in 𝓝 ((x : sphere (0 : E) 1) : E), ContinuousAt (coneExtension f) y := by
  -- the open cone over `U`
  set C : Set E := {y | ∀ᶠ z in 𝓝 y, ∃ q ∈ U, ∃ s : ℝ, 0 < s ∧ z = s • (q : E)} with hC
  have hCopen : IsOpen C := by
    rw [isOpen_iff_eventually]
    intro y hy
    exact hy.eventually_nhds
  have hxC : ((x : sphere (0 : E) 1) : E) ∈ C := eventually_exists_smul hU x.2
  have hCU : ∀ y ∈ C, ∃ q ∈ U, ∃ s : ℝ, 0 < s ∧ y = s • (q : E) := fun y hy => hy.self_of_nhds
  have hne : ∀ y ∈ C, y ≠ 0 := by
    intro y hy
    obtain ⟨q, -, s, hs, rfl⟩ := hCU y hy
    exact smul_ne_zero hs.ne' (ne_zero_of_mem_unit_sphere q)
  have hsph : ∀ y ∈ C, ‖y‖⁻¹ • y ∈ sphere (0 : E) 1 := by
    intro y hy
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne y hy))]
  have hmemU : ∀ y (hy : y ∈ C), (⟨‖y‖⁻¹ • y, hsph y hy⟩ : sphere (0 : E) 1) ∈ U := by
    intro y hy
    obtain ⟨q, hq, s, hs, rfl⟩ := hCU y hy
    have : (⟨‖s • (q : E)‖⁻¹ • s • (q : E), hsph _ hy⟩ : sphere (0 : E) 1) = q := by
      apply Subtype.ext
      change ‖s • (q : E)‖⁻¹ • s • (q : E) = q
      rw [norm_smul, norm_eq_of_mem_sphere q, mul_one, Real.norm_of_nonneg hs.le, smul_smul,
        inv_mul_cancel₀ hs.ne', one_smul]
    rw [this]
    exact hq
  have hcontOn : ContinuousOn (coneExtension f) C := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hN : Continuous fun y : C => (⟨⟨‖(y : E)‖⁻¹ • (y : E), hsph y y.2⟩, hmemU y y.2⟩ : U) := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      exact (continuous_subtype_val.norm.inv₀ fun y => norm_ne_zero_iff.2 (hne y y.2)).smul
        continuous_subtype_val
    have hval : Continuous fun y : C =>
        ‖(y : E)‖ • ((f ⟨⟨‖(y : E)‖⁻¹ • (y : E), hsph y y.2⟩, hmemU y y.2⟩ :
          sphere (0 : E) 1) : E) :=
      continuous_subtype_val.norm.smul
        (continuous_subtype_val.comp (continuous_subtype_val.comp (hf.comp hN)))
    refine hval.congr fun y => ?_
    have h1 := coneExtension_smul f ⟨⟨‖(y : E)‖⁻¹ • (y : E), hsph y y.2⟩, hmemU y y.2⟩
      (norm_pos_iff.2 (hne y y.2))
    rw [← h1]
    change _ = coneExtension f (y : E)
    congr 1
    exact (eq_norm_smul_of_eq (hne y y.2) rfl).symm
  filter_upwards [hCopen.mem_nhds hxC] with y hy
  exact hcontOn.continuousAt (hCopen.mem_nhds hy)

/-- Near a point of the interior of `U`, any two maps of `E` that restrict to the radial extension
of `f : U → V` on the cone over `U` agree. -/
theorem eventuallyEq_of_radial {f : U → V} {F G : E → E}
    (hF : ∀ (p : U) (s : ℝ), 0 < s →
      F (s • ((p : sphere (0 : E) 1) : E)) = s • ((f p : sphere (0 : E) 1) : E))
    (hG : ∀ (p : U) (s : ℝ), 0 < s →
      G (s • ((p : sphere (0 : E) 1) : E)) = s • ((f p : sphere (0 : E) 1) : E))
    {x : sphere (0 : E) 1} (hx : x ∈ interior U) : F =ᶠ[𝓝 (x : E)] G := by
  filter_upwards [eventually_exists_smul isOpen_interior hx] with y hy
  obtain ⟨q, hq, s, hs, rfl⟩ := hy
  rw [hF ⟨q, interior_subset hq⟩ s hs, hG ⟨q, interior_subset hq⟩ s hs]

variable [FiniteDimensional ℝ E]

/-- A map `f` between subsets of the sphere preserves orientation if and only if a given map `F`
of `E` that restricts to the radial extension of `f` on the cone over the domain `U` preserves
orientation at every point of the interior of `U`: the choice of `F` plays no role. -/
theorem isOrientationPreserving_iff_of_radial {f : U → V} {F : E → E}
    (hF : ∀ (p : U) (s : ℝ), 0 < s →
      F (s • ((p : sphere (0 : E) 1) : E)) = s • ((f p : sphere (0 : E) 1) : E)) :
    IsOrientationPreserving f ↔
      ∀ x ∈ interior U, IsOrientationPreservingAt F ((x : sphere (0 : E) 1) : E) := by
  constructor
  · rintro ⟨G, hG, h⟩ x hx
    exact (h x hx).congr (eventuallyEq_of_radial hG hF hx)
  · exact fun h => ⟨F, hF, h⟩

/-- A map between subsets of the sphere preserves orientation if and only if its radial extension
by zero preserves orientation at every point of the interior of its domain. -/
theorem isOrientationPreserving_iff_coneExtension {f : U → V} :
    IsOrientationPreserving f ↔ ∀ x ∈ interior U,
      IsOrientationPreservingAt (coneExtension f) ((x : sphere (0 : E) 1) : E) :=
  isOrientationPreserving_iff_of_radial fun p _ hs => coneExtension_smul f p hs

/-- A map defined on an open subset of the sphere preserves orientation if and only if its radial
extension by zero preserves orientation at every point of its domain. -/
theorem isOrientationPreserving_iff_forall_coneExtension (hU : IsOpen U) {f : U → V} :
    IsOrientationPreserving f ↔
      ∀ x : U, IsOrientationPreservingAt (coneExtension f) ((x : sphere (0 : E) 1) : E) := by
  rw [isOrientationPreserving_iff_coneExtension, hU.interior_eq]
  exact ⟨fun h x => h x x.2, fun h x hx => h ⟨x, hx⟩⟩

/-- A map between subsets of the sphere that preserves orientation is continuous at the points of
the interior of its domain. -/
theorem IsOrientationPreserving.continuousAt {f : U → V} (hf : IsOrientationPreserving f)
    {x : U} (hx : (x : sphere (0 : E) 1) ∈ interior U) : ContinuousAt f x := by
  have h1 : ContinuousAt (coneExtension f) ((x : sphere (0 : E) 1) : E) :=
    (isOrientationPreserving_iff_coneExtension.1 hf _ hx).1
  have h2 : ContinuousAt (fun p : U => coneExtension f ((p : sphere (0 : E) 1) : E)) x :=
    ContinuousAt.comp (f := fun p : U => ((p : sphere (0 : E) 1) : E)) h1
      (continuous_subtype_val.comp continuous_subtype_val).continuousAt
  have h3 : ContinuousAt (fun p : U => ((f p : sphere (0 : E) 1) : E)) x :=
    h2.congr (Filter.Eventually.of_forall fun p => coneExtension_coe f p)
  rw [Topology.IsInducing.subtypeVal.continuousAt_iff,
    Topology.IsInducing.subtypeVal.continuousAt_iff]
  exact h3

/-- A map defined on an open subset of the sphere that preserves orientation is continuous. -/
theorem IsOrientationPreserving.continuous (hU : IsOpen U) {f : U → V}
    (hf : IsOrientationPreserving f) : Continuous f :=
  continuous_iff_continuousAt.2 fun x => hf.continuousAt (hU.interior_eq.symm ▸ x.2)

/-- A map between subsets of the sphere that preserves orientation takes its value at a point of
the interior of its domain only once near that point. -/
theorem IsOrientationPreserving.eventually_ne {f : U → V} (hf : IsOrientationPreserving f)
    {x : U} (hx : (x : sphere (0 : E) 1) ∈ interior U) : ∀ᶠ p in 𝓝[≠] x, f p ≠ f x := by
  have h1 := (isOrientationPreserving_iff_coneExtension.1 hf x hx).eventually_ne
  have hcoe : Continuous fun p : U => ((p : sphere (0 : E) 1) : E) :=
    continuous_subtype_val.comp continuous_subtype_val
  have h2 : Tendsto (fun p : U => ((p : sphere (0 : E) 1) : E)) (𝓝[≠] x)
      (𝓝[≠] ((x : sphere (0 : E) 1) : E)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hcoe.continuousAt.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with p hp h
    exact hp (Subtype.ext (Subtype.ext h))
  filter_upwards [h2.eventually h1] with p hp h
  apply hp
  rw [coneExtension_coe, coneExtension_coe, h]

/-- The composite of two orientation-preserving maps between subsets of the sphere preserves
orientation, if the middle set is open. -/
theorem IsOrientationPreserving.comp (hV : IsOpen V) {g : V → W} {f : U → V}
    (hg : IsOrientationPreserving g) (hf : IsOrientationPreserving f) :
    IsOrientationPreserving (g ∘ f) := by
  rw [isOrientationPreserving_iff_coneExtension] at hf ⊢
  rw [isOrientationPreserving_iff_forall_coneExtension hV] at hg
  intro x hx
  rw [coneExtension_comp]
  refine IsOrientationPreservingAt.comp ?_ (hf x hx)
  rw [coneExtension_coe f ⟨x, interior_subset hx⟩]
  exact hg (f ⟨x, interior_subset hx⟩)

/-- The inverse of an orientation-preserving homeomorphism between open subsets of the sphere
preserves orientation. -/
theorem IsOrientationPreserving.symm {f : U ≃ₜ V} (hU : IsOpen U) (hV : IsOpen V)
    (hf : IsOrientationPreserving f) : IsOrientationPreserving f.symm := by
  rw [isOrientationPreserving_iff_forall_coneExtension hU] at hf
  rw [isOrientationPreserving_iff_forall_coneExtension hV]
  intro z
  have hx := hf (f.symm z)
  have hfx : coneExtension f (((f.symm z : U) : sphere (0 : E) 1) : E) =
      ((z : sphere (0 : E) 1) : E) := by
    rw [coneExtension_coe, f.apply_symm_apply]
  have := hx.of_leftInverse (k := coneExtension f.symm) ?_ ?_ ?_
  · rwa [hfx] at this
  · rw [hfx, coneExtension_coe]
  · rw [hfx]
    exact eventually_continuousAt_coneExtension hV f.symm.continuous z
  · rw [hfx]
    filter_upwards [eventually_exists_smul hV z.2] with y hy
    obtain ⟨q, hq, s, hs, rfl⟩ := hy
    rw [coneExtension_smul f.symm ⟨q, hq⟩ hs, coneExtension_smul f _ hs, f.apply_symm_apply]

/-- Orientation preservation is a local property that depends only on the values of the map as
points of the sphere: two maps between subsets of the sphere that have the same values on an open
subset `O` of their domains preserve orientation together at the points of `O`. -/
theorem isOrientationPreservingAt_coneExtension_iff_of_eqOn {f : U → V} {f' : U' → V'}
    {O : Set (sphere (0 : E) 1)} (hO : IsOpen O) (hOU : O ⊆ U) (hOU' : O ⊆ U')
    (h : ∀ q (hq : q ∈ O), ((f ⟨q, hOU hq⟩ : sphere (0 : E) 1) : E) = f' ⟨q, hOU' hq⟩)
    {x : sphere (0 : E) 1} (hx : x ∈ O) :
    IsOrientationPreservingAt (coneExtension f) (x : E) ↔
      IsOrientationPreservingAt (coneExtension f') (x : E) :=
  ⟨fun hf => hf.congr (coneExtension_eventuallyEq_of_eqOn hO hOU hOU' h hx),
    fun hf => hf.congr (coneExtension_eventuallyEq_of_eqOn hO hOU' hOU (fun q hq => (h q hq).symm)
      hx)⟩

/-- The restriction of an orientation-preserving map to a subset of its domain preserves
orientation, whatever set its values are taken in. -/
theorem IsOrientationPreserving.restrict {f : U → V} (hf : IsOrientationPreserving f)
    (hUU' : U' ⊆ U) (f' : U' → V')
    (h : ∀ p : U', ((f' p : sphere (0 : E) 1) : E) = f ⟨p, hUU' p.2⟩) :
    IsOrientationPreserving f' := by
  rw [isOrientationPreserving_iff_coneExtension] at hf ⊢
  intro x hx
  exact (isOrientationPreservingAt_coneExtension_iff_of_eqOn isOpen_interior
    (interior_subset.trans hUU') interior_subset (fun q hq => (h ⟨q, interior_subset hq⟩).symm)
    hx).1 (hf x (interior_mono hUU' hx))

/-- A map between subsets of the sphere preserves orientation if each point of the interior of
its domain has an open neighbourhood in the sphere, contained in the domain, on which the map
agrees with an orientation-preserving map. -/
theorem isOrientationPreserving_of_forall_exists_isOpen {f : U → V}
    (h : ∀ x ∈ interior U, ∃ (O : Set (sphere (0 : E) 1)) (V' : Set (sphere (0 : E) 1))
      (f' : O → V') (hOU : O ⊆ U), IsOpen O ∧ x ∈ O ∧ IsOrientationPreserving f' ∧
        ∀ p : O, ((f' p : sphere (0 : E) 1) : E) = f ⟨p, hOU p.2⟩) :
    IsOrientationPreserving f := by
  rw [isOrientationPreserving_iff_coneExtension]
  intro x hx
  obtain ⟨O, V', f', hOU, hO, hxO, hf', hff'⟩ := h x hx
  exact (isOrientationPreservingAt_coneExtension_iff_of_eqOn hO hOU subset_rfl
    (fun q hq => (hff' ⟨q, hq⟩).symm) hxO).2
    ((isOrientationPreserving_iff_forall_coneExtension hO).1 hf' ⟨x, hxO⟩)

/-- A map between subsets of the sphere preserves orientation if and only if its restriction to
the interior of its domain does: the points of the domain outside its interior play no role. -/
theorem isOrientationPreserving_iff_restrict_interior {f : U → V} :
    IsOrientationPreserving f ↔
      IsOrientationPreserving fun p : interior U => f ⟨p, interior_subset p.2⟩ := by
  refine ⟨fun h => h.restrict interior_subset _ fun p => rfl, fun h => ?_⟩
  exact isOrientationPreserving_of_forall_exists_isOpen fun x hx =>
    ⟨interior U, V, _, interior_subset, isOpen_interior, hx, h, fun p => rfl⟩

/-- The identity of a subset of the sphere preserves orientation. -/
theorem isOrientationPreserving_id : IsOrientationPreserving (id : U → U) :=
  ⟨id, fun _ _ _ => rfl, fun _ _ => isOrientationPreservingAt_id _⟩

end Sphere

section Isometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace LinearIsometryEquiv

/-- The formula for the reflection in the hyperplane orthogonal to a vector. -/
theorem reflection_orthogonal_span_singleton_apply (v x : E) :
    (ℝ ∙ v)ᗮ.reflection x = x - (2 * (inner ℝ v x / ‖v‖ ^ 2)) • v := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [neg_sub, two_nsmul, two_mul, add_smul]

/-- A linear isometry is *joined to the identity* if there is a family of linear isometries,
parametrised by the real line and jointly continuous, which is the given isometry at time `0` and
the identity at time `1`. -/
def JoinedToOne (A : E ≃ₗᵢ[ℝ] E) : Prop :=
  ∃ Γ : ℝ → E ≃ₗᵢ[ℝ] E, Continuous (fun p : ℝ × E => Γ p.1 p.2) ∧ Γ 0 = A ∧ Γ 1 = 1

/-- The identity is joined to the identity. -/
theorem joinedToOne_one : JoinedToOne (1 : E ≃ₗᵢ[ℝ] E) :=
  ⟨fun _ => 1, continuous_snd, rfl, rfl⟩

/-- A product of linear isometries joined to the identity is joined to the identity. -/
theorem JoinedToOne.mul {A B : E ≃ₗᵢ[ℝ] E} (hA : JoinedToOne A) (hB : JoinedToOne B) :
    JoinedToOne (A * B) := by
  obtain ⟨Γ, hΓ, h0, h1⟩ := hA
  obtain ⟨Δ, hΔ, k0, k1⟩ := hB
  refine ⟨fun t => Γ t * Δ t, ?_, ?_, ?_⟩
  · exact hΓ.comp (continuous_fst.prodMk hΔ)
  · change Γ 0 * Δ 0 = A * B
    rw [h0, k0]
  · change Γ 1 * Δ 1 = 1
    rw [h1, k1, mul_one]

/-- A conjugate of a linear isometry joined to the identity is joined to the identity. -/
theorem JoinedToOne.conj {A : E ≃ₗᵢ[ℝ] E} (hA : JoinedToOne A) (C : E ≃ₗᵢ[ℝ] E) :
    JoinedToOne (C * A * C⁻¹) := by
  obtain ⟨Γ, hΓ, h0, h1⟩ := hA
  refine ⟨fun t => C * Γ t * C⁻¹, ?_, ?_, ?_⟩
  · exact C.continuous.comp (hΓ.comp (continuous_fst.prodMk (C⁻¹.continuous.comp continuous_snd)))
  · change C * Γ 0 * C⁻¹ = C * A * C⁻¹
    rw [h0]
  · change C * Γ 1 * C⁻¹ = 1
    rw [h1, mul_one, mul_inv_cancel]

/-- The reflection in the hyperplane orthogonal to the zero vector is the identity. -/
theorem reflection_orthogonal_span_singleton_zero :
    (ℝ ∙ (0 : E))ᗮ.reflection = 1 := by
  ext x
  rw [reflection_orthogonal_span_singleton_apply, smul_zero, sub_zero]
  rfl

/-- The product of two reflections in hyperplanes is joined to the identity. -/
theorem joinedToOne_reflection_mul_reflection {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    JoinedToOne ((ℝ ∙ u)ᗮ.reflection * (ℝ ∙ v)ᗮ.reflection) := by
  by_cases h : ∃ t : ℝ, (1 - t) • u + t • v = 0
  · obtain ⟨t, ht⟩ := h
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [sub_zero, one_smul, zero_smul, add_zero] at ht
      exact hu ht
    have ht1 : t - 1 ≠ 0 := by
      intro h1
      have h1' : t = 1 := by linarith
      rw [h1', sub_self, zero_smul, one_smul, zero_add] at ht
      exact hv ht
    have hspan : (ℝ ∙ u) = (ℝ ∙ v) := by
      have e : t • v = (t - 1) • u := by
        have h2 : (t - 1) • u = -((1 - t) • u) := by rw [← neg_smul, neg_sub]
        rw [h2, eq_neg_iff_add_eq_zero, add_comm]
        exact ht
      rw [← Submodule.span_singleton_smul_eq (IsUnit.mk0 _ ht1) u,
        ← Submodule.span_singleton_smul_eq (IsUnit.mk0 _ ht0) v, e]
    have key : ∀ (K K' : Submodule ℝ E) [K.HasOrthogonalProjection]
        [K'.HasOrthogonalProjection], K = K' → K.reflection = K'.reflection := by
      intro K K' _ _ hK
      subst hK
      rfl
    rw [key (ℝ ∙ u)ᗮ (ℝ ∙ v)ᗮ (by rw [hspan]), Submodule.reflection_mul_reflection]
    exact joinedToOne_one
  · have hw : ∀ t : ℝ, (1 - t) • u + t • v ≠ 0 := fun t ht => h ⟨t, ht⟩
    refine ⟨fun t => (ℝ ∙ ((1 - t) • u + t • v))ᗮ.reflection * (ℝ ∙ v)ᗮ.reflection, ?_, ?_, ?_⟩
    · have hw' : Continuous (fun p : ℝ × E => (1 - p.1) • u + p.1 • v) := by fun_prop
      have hy : Continuous (fun p : ℝ × E => (ℝ ∙ v)ᗮ.reflection p.2) :=
        (ℝ ∙ v)ᗮ.reflection.continuous.comp continuous_snd
      have key : (fun p : ℝ × E => ((ℝ ∙ ((1 - p.1) • u + p.1 • v))ᗮ.reflection *
          (ℝ ∙ v)ᗮ.reflection) p.2) = fun p : ℝ × E => (ℝ ∙ v)ᗮ.reflection p.2 -
            (2 * (inner ℝ ((1 - p.1) • u + p.1 • v) ((ℝ ∙ v)ᗮ.reflection p.2) /
              ‖(1 - p.1) • u + p.1 • v‖ ^ 2)) • ((1 - p.1) • u + p.1 • v) := by
        funext p
        exact reflection_orthogonal_span_singleton_apply _ _
      rw [key]
      refine hy.sub (Continuous.smul (continuous_const.mul ((hw'.inner hy).div
        (hw'.norm.pow 2) fun p => ?_)) hw')
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hw p.1))
    · change (ℝ ∙ ((1 - (0 : ℝ)) • u + (0 : ℝ) • v))ᗮ.reflection * (ℝ ∙ v)ᗮ.reflection = _
      rw [sub_zero, one_smul, zero_smul, add_zero]
    · change (ℝ ∙ ((1 - (1 : ℝ)) • u + (1 : ℝ) • v))ᗮ.reflection * (ℝ ∙ v)ᗮ.reflection = _
      rw [sub_self, zero_smul, one_smul, zero_add, Submodule.reflection_mul_reflection]

/-- A product of reflections in hyperplanes is joined to the identity, or becomes so after
multiplication with one more reflection. -/
theorem joinedToOne_prod_reflection_or (l : List E) :
    JoinedToOne (l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod ∨
      ∃ v : E, v ≠ 0 ∧
        JoinedToOne ((l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod * (ℝ ∙ v)ᗮ.reflection) := by
  induction l with
  | nil => exact Or.inl (by rw [List.map_nil, List.prod_nil]; exact joinedToOne_one)
  | cons u l ih =>
    rw [List.map_cons, List.prod_cons]
    by_cases hu : u = 0
    · rw [hu, reflection_orthogonal_span_singleton_zero, one_mul]
      exact ih
    · have hinv : ((ℝ ∙ u)ᗮ.reflection)⁻¹ = (ℝ ∙ u)ᗮ.reflection :=
        inv_eq_of_mul_eq_one_right (Submodule.reflection_mul_reflection _)
      rcases ih with ih | ⟨v, hv, ih⟩
      · refine Or.inr ⟨u, hu, ?_⟩
        have := ih.conj (ℝ ∙ u)ᗮ.reflection
        rwa [hinv] at this
      · refine Or.inl ?_
        have h1 := (ih.conj (ℝ ∙ u)ᗮ.reflection).mul (joinedToOne_reflection_mul_reflection hu hv)
        have e : (ℝ ∙ u)ᗮ.reflection * ((l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod *
            (ℝ ∙ v)ᗮ.reflection) * ((ℝ ∙ u)ᗮ.reflection)⁻¹ *
              ((ℝ ∙ u)ᗮ.reflection * (ℝ ∙ v)ᗮ.reflection) =
            (ℝ ∙ u)ᗮ.reflection * (l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod := by
          have hvv := Submodule.reflection_mul_reflection (ℝ ∙ v)ᗮ
          rw [mul_assoc _ _ ((ℝ ∙ u)ᗮ.reflection * (ℝ ∙ v)ᗮ.reflection), inv_mul_cancel_left,
            mul_assoc, mul_assoc, hvv, mul_one]
        rwa [e] at h1

/-- A linear isometry joined to the identity preserves orientation at every point. -/
theorem JoinedToOne.isOrientationPreservingAt [FiniteDimensional ℝ E] {A : E ≃ₗᵢ[ℝ] E}
    (hA : JoinedToOne A) (x : E) : IsOrientationPreservingAt A x := by
  obtain ⟨Γ, hΓ, h0, h1⟩ := hA
  refine isOrientationPreservingAt_of_homotopy A.continuous.continuousAt one_pos
    (fun t y => Γ t (y - x)) ?_ (fun y _ => ?_) (fun y _ => ?_) (fun t _ y hy => ?_)
  · exact (hΓ.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))).continuousOn
  · rw [h0, map_sub]
  · rw [h1]
    rfl
  · rw [Ne, (Γ t).map_eq_zero_iff, sub_eq_zero]
    exact hy.2

variable [FiniteDimensional ℝ E]

/-- A linear isometry that preserves orientation at a point has determinant `1`. -/
theorem det_eq_one_of_isOrientationPreservingAt (R : E ≃ₗᵢ[ℝ] E) {x : E}
    (h : IsOrientationPreservingAt R x) : LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) = 1 := by
  obtain ⟨ε, hε, hr⟩ := h.exists_sphere_homotopy
  obtain ⟨F, hF, hne, h0, h1⟩ := hr (ε / 2) (half_pos hε) (half_lt_self hε)
  have hr0 : ε / 2 ≠ 0 := (half_pos hε).ne'
  refine SphereDegree.det_eq_one_of_homotopy R
    (fun p => (ε / 2)⁻¹ • F (unitInterval.symm p.1, p.2)) ?_ (fun p => ?_) (fun u => ?_)
    (fun u => ?_)
  · exact (hF.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      continuous_snd)).const_smul _
  · exact smul_ne_zero (inv_ne_zero hr0) (hne _)
  · simp only [unitInterval.symm_zero]
    rw [h1, smul_smul, inv_mul_cancel₀ hr0, one_smul]
  · simp only [unitInterval.symm_one]
    rw [h0, map_add, map_smul, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr0, one_smul]

/-- The determinant of the linear isometry `y ↦ -y` is `(-1) ^ n`, where `n` is the dimension. -/
theorem det_neg : LinearMap.det (((LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E).toLinearEquiv :
    E →ₗ[ℝ] E)) = (-1) ^ Module.finrank ℝ E := by
  have h2 : ((LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E).toLinearEquiv : E →ₗ[ℝ] E) =
      (-1 : ℝ) • LinearMap.id := by
    ext v
    simp
  rw [h2, LinearMap.det_smul, LinearMap.det_id, mul_one]

/-- A linear isometry of determinant `1` is joined to the identity. -/
theorem joinedToOne_of_det_eq_one (R : E ≃ₗᵢ[ℝ] E)
    (hR : LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) = 1) : JoinedToOne R := by
  obtain ⟨l, -, hl⟩ := R.reflections_generate_dim
  rcases joinedToOne_prod_reflection_or l with h | ⟨v, hv, h⟩
  · rwa [hl]
  · exfalso
    rw [← hl] at h
    have h1 := det_eq_one_of_isOrientationPreservingAt _ (h.isOrientationPreservingAt 0)
    have h2 : LinearMap.det (((R * (ℝ ∙ v)ᗮ.reflection : E ≃ₗᵢ[ℝ] E).toLinearEquiv : E →ₗ[ℝ] E))
        = LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) *
          LinearMap.det (((ℝ ∙ v)ᗮ.reflection.toLinearEquiv : E →ₗ[ℝ] E)) := by
      rw [← LinearMap.det_comp]
      rfl
    rw [h2, hR, SphereDegree.det_reflection_orthogonal_singleton hv] at h1
    norm_num at h1

/-- A linear isometry of determinant `1` preserves orientation at every point. -/
theorem isOrientationPreservingAt_of_det_eq_one (R : E ≃ₗᵢ[ℝ] E)
    (hR : LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) = 1) (x : E) :
    IsOrientationPreservingAt R x :=
  (joinedToOne_of_det_eq_one R hR).isOrientationPreservingAt x

/-- A linear isometry preserves orientation at a point if and only if its determinant is `1`. -/
theorem isOrientationPreservingAt_iff_det_eq_one (R : E ≃ₗᵢ[ℝ] E) (x : E) :
    IsOrientationPreservingAt R x ↔ LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) = 1 :=
  ⟨R.det_eq_one_of_isOrientationPreservingAt,
    fun h => isOrientationPreservingAt_of_det_eq_one R h x⟩

end LinearIsometryEquiv

namespace Sphere

variable [FiniteDimensional ℝ E] {U V : Set (sphere (0 : E) 1)}

/-- If the restriction of a linear isometry to a subset of the unit sphere with nonempty interior
preserves orientation, then the isometry has determinant `1`. -/
theorem det_eq_one_of_isOrientationPreserving (R : E ≃ₗᵢ[ℝ] E) (hne : (interior U).Nonempty)
    {f : U → V} (hf : ∀ p : U, ((f p : sphere (0 : E) 1) : E) = R (p : sphere (0 : E) 1))
    (h : IsOrientationPreserving f) : LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) = 1 := by
  obtain ⟨x, hx⟩ := hne
  exact R.det_eq_one_of_isOrientationPreservingAt
    ((isOrientationPreserving_iff_of_radial (F := R) fun p s _ => by rw [map_smul, hf]).1 h x hx)

/-- The restriction of a linear isometry of determinant `1` to a subset of the unit sphere
preserves orientation. -/
theorem isOrientationPreserving_of_det_eq_one (R : E ≃ₗᵢ[ℝ] E)
    (hR : LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) = 1) {f : U → V}
    (hf : ∀ p : U, ((f p : sphere (0 : E) 1) : E) = R (p : sphere (0 : E) 1)) :
    IsOrientationPreserving f :=
  ⟨R, fun p s _ => by rw [map_smul, hf], fun _ _ => R.isOrientationPreservingAt_of_det_eq_one hR _⟩

/-- The restriction of a linear isometry to a subset of the unit sphere with nonempty interior
preserves orientation if and only if the isometry has determinant `1`. -/
theorem isOrientationPreserving_iff_det_eq_one (R : E ≃ₗᵢ[ℝ] E) (hne : (interior U).Nonempty)
    {f : U → V} (hf : ∀ p : U, ((f p : sphere (0 : E) 1) : E) = R (p : sphere (0 : E) 1)) :
    IsOrientationPreserving f ↔ LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) = 1 :=
  ⟨det_eq_one_of_isOrientationPreserving R hne hf,
    fun h => isOrientationPreserving_of_det_eq_one R h hf⟩

end Sphere

end Isometry

section Linear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A linear map preserves orientation at a point if and only if its determinant is positive. -/
theorem ContinuousLinearMap.isOrientationPreservingAt_iff_det_pos (L : E →L[ℝ] E) (x : E) :
    IsOrientationPreservingAt L x ↔ 0 < L.det := by
  refine ⟨fun h => ?_, fun h => L.isOrientationPreservingAt_of_det_pos h x⟩
  rcases lt_trichotomy L.det 0 with hneg | hzero | hpos
  · exact absurd h (not_isOrientationPreservingAt_of_hasFDerivAt L.hasFDerivAt hneg)
  · exfalso
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero (f := (L : E →ₗ[ℝ] E)) hzero).ne'
    have hLv : L v = 0 := hv
    have htend : Tendsto (fun s : ℝ => x + s • v) (𝓝[≠] 0) (𝓝[≠] x) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hc : Continuous (fun s : ℝ => x + s • v) := by fun_prop
        have h0 := hc.tendsto 0
        rw [zero_smul, add_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        rw [mem_compl_iff, mem_singleton_iff, add_eq_left]
        exact smul_ne_zero hs hv0
    have hev := htend.eventually h.eventually_ne
    obtain ⟨s, hs⟩ := hev.exists
    exact hs (by rw [map_add, map_smul, hLv, smul_zero, add_zero])
  · exact hpos

end Linear

section Rescaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A radial rescaling `y ↦ ρ y • y` preserves orientation at every point `x ≠ 0` near which the
factor `ρ` is continuous, if `ρ` is positive away from the origin and constant on every open ray
from the origin. -/
theorem isOrientationPreservingAt_smul_self {ρ : E → ℝ} {x : E} (hx : x ≠ 0)
    (hc : ∀ᶠ y in 𝓝 x, ContinuousAt ρ y) (hpos : ∀ y : E, y ≠ 0 → 0 < ρ y)
    (hρ : ∀ (s : ℝ) (y : E), 0 < s → ρ (s • y) = ρ y) :
    IsOrientationPreservingAt (fun y => ρ y • y) x := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hc
  have hδpos : 0 < min ε ‖x‖ := lt_min hε (norm_pos_iff.2 hx)
  have hne0 : ∀ y ∈ ball x (min ε ‖x‖), y ≠ 0 := by
    intro y hy h0
    rw [h0, mem_ball, dist_zero_left] at hy
    exact absurd (hy.trans_le (min_le_right _ _)) (lt_irrefl _)
  have hcont : ∀ y ∈ ball x (min ε ‖x‖), ContinuousAt ρ y := fun y hy =>
    hball (lt_of_lt_of_le (mem_ball.1 hy) (min_le_left _ _))
  refine isOrientationPreservingAt_of_homotopy ?_ hδpos
    (fun t y => ((1 - t) * ρ y + t) • y - ((1 - t) * ρ x + t) • x) ?_ (fun y _ => ?_)
    (fun y _ => ?_) (fun t ht y hy h => ?_)
  · exact (hcont x (mem_ball_self hδpos)).smul continuousAt_id
  · refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.smul ?_ continuous_snd.continuousOn
      refine ((continuous_const.sub continuous_fst).continuousOn.mul ?_).add
        continuous_fst.continuousOn
      intro p hp
      exact ((hcont p.2 hp.2.1).comp continuousAt_snd).continuousWithinAt
    · exact (Continuous.smul (by fun_prop) continuous_const).continuousOn
  · simp
  · simp
  · have hy0 := hne0 y hy.1
    have cpos : ∀ z : E, z ≠ 0 → 0 < (1 - t) * ρ z + t := by
      intro z hz
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · rw [← h0]
        simpa using hpos z hz
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) (hpos z hz).le) h0
    have e : y = (((1 - t) * ρ y + t)⁻¹ * ((1 - t) * ρ x + t)) • x := by
      rw [mul_smul, ← sub_eq_zero.1 h, smul_smul, inv_mul_cancel₀ (cpos y hy0).ne', one_smul]
    have hρy : ρ y = ρ x := by
      rw [e]
      exact hρ _ _ (mul_pos (inv_pos.2 (cpos y hy0)) (cpos x hx))
    rw [hρy, inv_mul_cancel₀ (cpos x hx).ne', one_smul] at e
    exact hy.2 e

/-- For invertible linear maps `B` and `C`, the radial rescaling `z ↦ (‖B z‖ / ‖C z‖) • z`
preserves orientation at every point other than the origin. -/
theorem isOrientationPreservingAt_norm_div_norm_smul (B C : E ≃L[ℝ] E) {z : E} (hz : z ≠ 0) :
    IsOrientationPreservingAt (fun y : E => (‖B y‖ * ‖C y‖⁻¹) • y) z := by
  refine isOrientationPreservingAt_smul_self hz ?_ (fun y hy => ?_) (fun s y hs => ?_)
  · filter_upwards [isOpen_ne.mem_nhds hz] with y hy
    exact (B.continuous.norm.continuousAt).mul
      ((C.continuous.norm.continuousAt).inv₀ (norm_ne_zero_iff.2 ((C.map_ne_zero_iff).2 hy)))
  · exact mul_pos (norm_pos_iff.2 ((B.map_ne_zero_iff).2 hy))
      (inv_pos.2 (norm_pos_iff.2 ((C.map_ne_zero_iff).2 hy)))
  · rw [map_smul, map_smul, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_inv,
      mul_mul_mul_comm, mul_inv_cancel₀ hs.ne', one_mul]

end Rescaling

namespace Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Set (sphere (0 : E) 1)}

/-- An invertible linear map `A` of `E` induces the map `p ↦ A p / ‖A p‖` of the unit sphere.
Its restriction to a subset of the sphere with nonempty interior preserves orientation if and
only if `A` has positive determinant. -/
theorem isOrientationPreserving_normalize_iff (A : E ≃L[ℝ] E) (hne : (interior U).Nonempty)
    {f : U → V} (hf : ∀ p : U, ((f p : sphere (0 : E) 1) : E) =
      ‖A (p : sphere (0 : E) 1)‖⁻¹ • A (p : sphere (0 : E) 1)) :
    IsOrientationPreserving f ↔ 0 < (A : E →L[ℝ] E).det := by
  have hx0 : ∀ x : sphere (0 : E) 1, (x : E) ≠ 0 := fun x => ne_zero_of_mem_unit_sphere _
  have hF : ∀ (p : U) (s : ℝ), 0 < s →
      (fun y : E => (‖y‖ * ‖A y‖⁻¹) • A y) (s • ((p : sphere (0 : E) 1) : E)) =
        s • ((f p : sphere (0 : E) 1) : E) := fun p s hs => by
    simp only
    rw [hf, map_smul, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hs,
      norm_eq_of_mem_sphere, mul_one, mul_inv, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul,
      smul_comm]
  have hDA : ((fun z : E => (‖A.symm z‖ * ‖z‖⁻¹) • z) ∘ A) = fun y => (‖y‖ * ‖A y‖⁻¹) • A y := by
    funext y
    rw [Function.comp_apply, A.symm_apply_apply]
  have hD'F : ((fun w : E => (‖w‖ * ‖A.symm w‖⁻¹) • w) ∘ fun y => (‖y‖ * ‖A y‖⁻¹) • A y) = A := by
    funext y
    by_cases hy : y = 0
    · simp [hy]
    · have hAy : A y ≠ 0 := (A.map_ne_zero_iff).2 hy
      have h1 : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
      have h2 : ‖A y‖ ≠ 0 := norm_ne_zero_iff.2 hAy
      simp only [Function.comp_apply, map_smul, A.symm_apply_apply, norm_smul, norm_mul, norm_inv,
        norm_norm, smul_smul]
      have : ‖y‖ * ‖A y‖⁻¹ * ‖A y‖ * (‖y‖ * ‖A y‖⁻¹ * ‖y‖)⁻¹ * (‖y‖ * ‖A y‖⁻¹) = 1 := by
        field_simp
      rw [this, one_smul]
  rw [isOrientationPreserving_iff_of_radial (F := fun y : E => (‖y‖ * ‖A y‖⁻¹) • A y) hF]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := hne
    have h1 := h x hx
    have hFx : (fun y : E => (‖y‖ * ‖A y‖⁻¹) • A y) (x : E) ≠ 0 := by
      refine smul_ne_zero (mul_ne_zero (norm_ne_zero_iff.2 (hx0 x)) (inv_ne_zero ?_)) ?_
      · exact norm_ne_zero_iff.2 ((A.map_ne_zero_iff).2 (hx0 x))
      · exact (A.map_ne_zero_iff).2 (hx0 x)
    have h2 : IsOrientationPreservingAt ((fun w : E => (‖w‖ * ‖A.symm w‖⁻¹) • w) ∘
        fun y => (‖y‖ * ‖A y‖⁻¹) • A y) (x : E) :=
      IsOrientationPreservingAt.comp
        (isOrientationPreservingAt_norm_div_norm_smul (ContinuousLinearEquiv.refl ℝ E) A.symm hFx)
        h1
    rw [hD'F] at h2
    exact ((A : E →L[ℝ] E).isOrientationPreservingAt_iff_det_pos _).1 h2
  · intro h x _
    have h1 : IsOrientationPreservingAt A (x : E) :=
      (A : E →L[ℝ] E).isOrientationPreservingAt_of_det_pos h _
    have h2 : IsOrientationPreservingAt ((fun z : E => (‖A.symm z‖ * ‖z‖⁻¹) • z) ∘ A) (x : E) :=
      IsOrientationPreservingAt.comp (isOrientationPreservingAt_norm_div_norm_smul A.symm
        (ContinuousLinearEquiv.refl ℝ E) ((A.map_ne_zero_iff).2 (hx0 x))) h1
    rw [hDA] at h2
    exact h2

end Sphere
