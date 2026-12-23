/-
The surface with boundary in which a given map is holomorphic.
-/
import Canon.Lemmas.RiemannSurface.HalfPlaneCharts
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Wirtinger

/-!
# Recoordinatisation by a map

Let `f` be a map of a Riemann surface with boundary to the plane which is holomorphic on an open
set and elsewhere, in the coordinates of the surface, is after an affine change a diffeomorphism
respecting the half-plane.  Then the affine changes of `f` together with the old charts on the open
set form a second structure of Riemann surface with boundary on the same smooth surface, in which
`f` is holomorphic; in an old coordinate its complex structure is `pulledStructure`.

## Main definitions

* `BorderedRiemannSurface.pulledStructure`: the complex structure pulled back by a map of the
  plane.
* `BorderedRiemannSurface.IsAdapted`: the structures in which a map is holomorphic.

## Main results

* `BorderedRiemannSurface.exists_isAdapted`: the existence.
* `BorderedRiemannSurface.IsAdapted.mem_boundary_iff`: the boundary is the old one.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Complex StableMappingClass.Moduli

noncomputable section

namespace BorderedRiemannSurface

open EuclideanHalfSpace DiscBranchedCover

/-- The complex structure of the plane for which a map with the given Wirtinger derivatives at the
point is complex linear there. -/
def pulledStructure (f : ℂ → ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  let μ := wirtingerBar f z / wirtinger f z
  (I * (1 + normSq μ) / (1 - normSq μ)) • ContinuousLinearMap.id ℝ ℂ +
    (2 * I * μ / (1 - normSq μ)) • (conjCLE : ℂ →L[ℝ] ℂ)

/-- The value of the structure. -/
theorem pulledStructure_apply (f : ℂ → ℂ) (z v : ℂ) :
    pulledStructure f z v =
      I * (1 + normSq (wirtingerBar f z / wirtinger f z)) /
          (1 - normSq (wirtingerBar f z / wirtinger f z)) * v +
        2 * I * (wirtingerBar f z / wirtinger f z) /
          (1 - normSq (wirtingerBar f z / wirtinger f z)) * conj v := by
  simp [pulledStructure]

/-- Where the map is holomorphic the structure is the standard one. -/
theorem pulledStructure_of_wirtingerBar_eq_zero {f : ℂ → ℂ} {z : ℂ} (h : wirtingerBar f z = 0)
    (v : ℂ) : pulledStructure f z v = I * v := by
  simp [pulledStructure_apply, h]

/-- The map is complex linear for the structure where it is regular or holomorphic. -/
theorem fderiv_pulledStructure {f : ℂ → ℂ} {z : ℂ}
    (h : ‖wirtingerBar f z‖ < ‖wirtinger f z‖ ∨ wirtingerBar f z = 0) (v : ℂ) :
    fderiv ℝ f z (pulledStructure f z v) = I * fderiv ℝ f z v := by
  rw [fderiv_apply_eq f z (pulledStructure f z v), fderiv_apply_eq f z v]
  rcases h with h | h
  · set a := wirtinger f z
    set c := wirtingerBar f z
    have ha : a ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at h
      exact absurd h (norm_nonneg c).not_gt
    obtain ⟨μ, hμ⟩ : ∃ μ, c / a = μ := ⟨_, rfl⟩
    have hc : c = a * μ := by rw [← hμ, mul_div_cancel₀ _ ha]
    have hμ1 : normSq μ < 1 := by
      rw [← hμ, normSq_eq_norm_sq, norm_div, div_pow, div_lt_one (by positivity)]
      exact pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
    have hd : (1 - (normSq μ : ℂ)) ≠ 0 := by
      rw [← ofReal_one, ← ofReal_sub, ofReal_ne_zero]
      linarith
    have hμμ : μ * conj μ = normSq μ := mul_conj μ
    rw [pulledStructure_apply, hμ, hc]
    simp only [map_add, map_mul, map_div₀, conj_I, map_one, map_sub, conj_ofReal, map_ofNat,
      conj_conj]
    field_simp
    linear_combination (-2 * v) * hμμ
  · rw [pulledStructure_of_wirtingerBar_eq_zero h, h]
    ring

variable {X : Type*} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]

section Manifold

variable [IsManifold (𝓡∂ 2) ∞ X] {e e' : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}

omit cs [IsManifold (𝓡∂ 2) ∞ X] in
/-- The coordinates of the points inside common to two charts form an open set. -/
theorem isOpen_inner (e e' : OpenPartialHomeomorph X (EuclideanHalfSpace 2)) :
    IsOpen {z : ℂ | 0 < z.im ∧ ofComplex z ∈ (e.symm ≫ₕ e').source} :=
  (isOpen_lt continuous_const continuous_im).inter
    ((e.symm ≫ₕ e').open_source.preimage continuous_ofComplex)

omit [IsManifold (𝓡∂ 2) ∞ X] in
/-- Changes between charts of the smooth structure are smooth in the complex coordinate. -/
theorem contDiffOn_change (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X)
    (he' : e' ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X) :
    ContDiffOn ℝ ∞ (fun z => coord e' (param e z))
      {z : ℂ | 0 < z.im ∧ ofComplex z ∈ (e.symm ≫ₕ e').source} := by
  have h := (mem_groupoid_of_pregroupoid.1 (IsManifold.compatible_of_mem_maximalAtlas he he')).1
  refine (contDiff_fromModel.comp_contDiffOn (h.comp contDiff_toModel.contDiffOn fun z hz =>
    ⟨hz.2, ?_⟩)).congr fun z _ => ?_
  · rw [range_modelWithCornersEuclideanHalfSpace]
    simpa using hz.1.le
  · rfl

/-- The boundary points are those with real coordinate in any chart of the smooth structure. -/
theorem coord_im_eq_zero_iff_of_mem_maximalAtlas (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X)
    {q : X} (hq : q ∈ e.source) : (coord e q).im = 0 ↔ q ∈ (𝓡∂ 2).boundary X := by
  have hchart : ∀ x, cs.chartAt x ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X :=
    IsManifold.chart_mem_maximalAtlas
  have hcomp : ∀ {e e' : OpenPartialHomeomorph X (EuclideanHalfSpace 2)},
      e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X → e' ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X →
        e.symm ≫ₕ e' ∈ contDiffGroupoid ∞ (𝓡∂ 2) :=
    fun h h' => IsManifold.compatible_of_mem_maximalAtlas h h'
  let C : ChartedSpace (EuclideanHalfSpace 2) X :=
    { atlas := IsManifold.maximalAtlas (𝓡∂ 2) ∞ X
      chartAt := fun x => cs.chartAt x
      mem_chart_source := fun x => cs.mem_chart_source x
      chart_mem_atlas := hchart }
  exact @DiscBranchedCover.coord_im_eq_zero_iff X _ C
    (@IsManifold.mk _ _ _ _ _ _ _ _ _ X _ C (@HasGroupoid.mk _ _ X _ C _ hcomp)) e he q hq

/-- Changes of charts of the smooth structure keep the inside. -/
theorem im_change_pos (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X)
    (he' : e' ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X) {z : ℂ}
    (hz : 0 < z.im ∧ ofComplex z ∈ (e.symm ≫ₕ e').source) :
    0 < (coord e' (param e z)).im := by
  refine (coord_im_nonneg e' _).lt_of_ne' fun h0 => ?_
  have h1 := (coord_im_eq_zero_iff_of_mem_maximalAtlas he (e.map_target hz.2.1)).2
    ((coord_im_eq_zero_iff_of_mem_maximalAtlas he' hz.2.2).1 h0)
  rw [show coord e (e.symm (ofComplex z)) = z from coord_param e ⟨hz.1.le, hz.2.1⟩] at h1
  exact hz.1.ne' h1

/-- In the chart `e` the map is, after an affine change, the coordinate. -/
def IsAffineCoordinate (f : X → ℂ) (e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)) : Prop :=
  ∃ a c : ℂ, a ≠ 0 ∧ ∀ p ∈ e.source, coord e p = a * f p + c

omit [IsManifold (𝓡∂ 2) ∞ X] in
/-- From an affine coordinate of the map to a chart in which it is holomorphic the change is
holomorphic. -/
theorem differentiableAt_change_of_isAffineCoordinate {f : X → ℂ}
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X) (he' : e' ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X)
    (hf : IsAffineCoordinate f e) {z : ℂ}
    (hz : 0 < z.im ∧ ofComplex z ∈ (e.symm ≫ₕ e').source)
    (hol : DifferentiableAt ℂ (fun w => f (param e' w)) (coord e' (param e z))) :
    DifferentiableAt ℂ (fun w => coord e' (param e w)) z := by
  obtain ⟨a, c, -, hac⟩ := hf
  set g := fun w => coord e' (param e w)
  set S := {w : ℂ | 0 < w.im ∧ ofComplex w ∈ (e.symm ≫ₕ e').source}
  have hS : S ∈ 𝓝 z := (isOpen_inner e e').mem_nhds hz
  have hg : DifferentiableAt ℝ g z :=
    ((contDiffOn_change he he').differentiableOn (by simp)).differentiableAt hS
  set k := fun w => a * f (param e' w) + c
  have hk : HasDerivAt k (deriv k (g z)) (g z) := ((hol.const_mul a).add_const c).hasDerivAt
  have hid : (k ∘ g) =ᶠ[𝓝 z] id := by
    filter_upwards [hS] with w hw
    show a * f (param e' (coord e' (param e w))) + c = w
    rw [param_coord e' (q := param e w) hw.2.2,
      show a * f (param e w) + c = coord e (param e w) from (hac _ (e.map_target hw.2.1)).symm]
    exact coord_param e ⟨hw.1.le, hw.2.1⟩
  have h2 := (hk.hasFDerivAt.restrictScalars ℝ).comp z hg.hasFDerivAt
  have h3 := h2.unique ((hasFDerivAt_id (𝕜 := ℝ) z).congr_of_eventuallyEq hid)
  have h4 : ∀ v, fderiv ℝ g z v * deriv k (g z) = v := fun v => by
    simpa using congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h3
  have hne : deriv k (g z) ≠ 0 := fun h0 => by simpa [h0] using h4 1
  rw [differentiableAt_complex_iff_differentiableAt_real]
  refine ⟨hg, mul_right_cancel₀ hne ?_⟩
  rw [h4, smul_eq_mul, mul_assoc, h4, mul_one]

end Manifold

section Adapted

variable {Y : Type*} [TopologicalSpace Y] (C : ChartedSpace (EuclideanHalfSpace 2) Y)
  [cy : ChartedSpace (EuclideanHalfSpace 2) Y]

/-- A second structure of Riemann surface with boundary on the smooth surface, for which `f` is
holomorphic inside, and whose complex structure in an old coordinate is the one pulled back by
`f` where `f` is regular or holomorphic. -/
structure IsAdapted (f : Y → ℂ) : Prop where
  /-- It is a Riemann surface with boundary. -/
  surface : @BorderedRiemannSurface Y _ C
  /-- Its charts belong to the smooth structure. -/
  subset_maximalAtlas : C.atlas ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ Y
  /-- The map is holomorphic inside. -/
  holomorphic : ∀ e ∈ C.atlas,
    DifferentiableOn ℂ (f ∘ e.symm ∘ ofComplex) {z | 0 < z.im ∧ ofComplex z ∈ e.target}
  /-- The derivative of a change from an old coordinate is complex linear for the pulled
  structure. -/
  intertwines : ∀ e ∈ cy.atlas, ∀ e' ∈ C.atlas, ∀ z : ℂ, 0 < z.im →
    ofComplex z ∈ (e.symm ≫ₕ e').source →
    ‖wirtingerBar (f ∘ e.symm ∘ ofComplex) z‖ < ‖wirtinger (f ∘ e.symm ∘ ofComplex) z‖ ∨
      wirtingerBar (f ∘ e.symm ∘ ofComplex) z = 0 →
    ∀ v : ℂ, fderiv ℝ (fun w => coord e' (param e w)) z
        (pulledStructure (f ∘ e.symm ∘ ofComplex) z v) =
      I * fderiv ℝ (fun w => coord e' (param e w)) z v

/-- The boundary of an adapted structure is the old one. -/
theorem IsAdapted.mem_boundary_iff [IsManifold (𝓡∂ 2) ∞ Y] {f : Y → ℂ}
    (h : IsAdapted C f) (q : Y) :
    q ∈ @ModelWithCorners.boundary _ _ _ _ _ _ _ (𝓡∂ 2) Y _ C ↔ q ∈ (𝓡∂ 2).boundary Y := by
  rw [← coord_im_eq_zero_iff_of_mem_maximalAtlas
    (h.subset_maximalAtlas (C.chart_mem_atlas q)) (C.mem_chart_source q)]
  exact (@DiscBranchedCover.coord_im_eq_zero_iff Y _ C h.surface.toIsManifold _
    (C.chart_mem_atlas q) _ (C.mem_chart_source q)).symm

end Adapted

variable [BorderedRiemannSurface X]

/-- **Recoordinatisation.** A map holomorphic on an open set and, off it, after an affine change
a local diffeomorphism respecting the half-plane has an adapted structure. -/
theorem exists_isAdapted {f : X → ℂ} {O : Set X} (hO : IsOpen O)
    (hol : ∀ e ∈ atlas (EuclideanHalfSpace 2) X, DifferentiableOn ℂ (f ∘ e.symm ∘ ofComplex)
      {z | 0 < z.im ∧ ofComplex z ∈ e.target ∧ e.symm (ofComplex z) ∈ O})
    (hreg : ∀ p ∉ O, ∃ e ∈ atlas (EuclideanHalfSpace 2) X, p ∈ e.source ∧
      ∃ Θ : OpenPartialHomeomorph ℂ ℂ, coord e p ∈ Θ.source ∧
        (∀ z ∈ Θ.source, 0 ≤ (Θ z).im ↔ 0 ≤ z.im) ∧ ContDiffOn ℝ ∞ Θ Θ.source ∧
        ContDiffOn ℝ ∞ Θ.symm Θ.target ∧ ∃ a c : ℂ, a ≠ 0 ∧
          ∀ z ∈ Θ.source, z ∈ half e → Θ z = a * f (param e z) + c) :
    ∃ C : ChartedSpace (EuclideanHalfSpace 2) X, IsAdapted C (cy := cs) f := by
  set A : Set (OpenPartialHomeomorph X (EuclideanHalfSpace 2)) :=
    {e | e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X ∧ (IsAffineCoordinate f e ∨
      ∃ e₀ ∈ atlas (EuclideanHalfSpace 2) X, e.source ⊆ e₀.source ∩ O ∧ EqOn e e₀ e.source)}
  -- every point has such a chart
  have hchart : ∀ p, ∃ e ∈ A, p ∈ e.source := fun p => by
    by_cases hp : p ∈ O
    · refine ⟨(chartAt _ p).restr O, ⟨restr_mem_maximalAtlas _
        (IsManifold.chart_mem_maximalAtlas p) hO, .inr ⟨_, chart_mem_atlas _ p, ?_, ?_⟩⟩, ?_⟩
      · rw [OpenPartialHomeomorph.restr_source, hO.interior_eq]
      · exact fun q _ => rfl
      · rw [OpenPartialHomeomorph.restr_source, hO.interior_eq]
        exact ⟨mem_chart_source _ p, hp⟩
    · obtain ⟨e, he, hpe, Θ, hpΘ, hsign, hc, hc', a, c, ha, hac⟩ := hreg p hp
      refine ⟨e ≫ₕ restrictPlane Θ hsign, ⟨trans_restrictPlane_mem_maximalAtlas Θ hsign
        (IsManifold.subset_maximalAtlas he) hc hc', .inl ⟨a, c, ha, fun q hq => ?_⟩⟩, hpe, hpΘ⟩
      show toComplex (restrictPlane Θ hsign (e q)) = _
      rw [toComplex_restrictPlane Θ hsign (v := e q) hq.2,
        show toComplex (e q) = coord e q from rfl, hac (coord e q) hq.2 (coord_mem_half e hq.1),
        param_coord e hq.1]
  choose ch hch using hchart
  have hmax : ∀ {e}, e ∈ A → e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X := fun he => he.1
  -- the restricted charts agree with old ones
  have hold : ∀ {e e₀ : OpenPartialHomeomorph X (EuclideanHalfSpace 2)},
      e.source ⊆ e₀.source ∩ O → EqOn e e₀ e.source → ∀ v ∈ e.target,
      v ∈ e₀.target ∧ e₀.symm v = e.symm v ∧ e.symm v ∈ O := fun {e e₀} hs he v hv => by
    have h1 := e.map_target hv
    have h2 : e₀ (e.symm v) = v := (he h1).symm.trans (e.right_inv hv)
    exact ⟨h2 ▸ e₀.map_source (hs h1).1, by conv_lhs => rw [← h2, e₀.left_inv (hs h1).1],
      (hs h1).2⟩
  have hholA : ∀ e ∈ A, DifferentiableOn ℂ (f ∘ e.symm ∘ ofComplex)
      {z | 0 < z.im ∧ ofComplex z ∈ e.target} := by
    rintro e ⟨-, ⟨a, c, ha, hac⟩ | ⟨e₀, he₀, hs, heq⟩⟩
    · refine ((differentiableOn_id.sub_const c).div_const a).congr fun z hz => ?_
      have h1 := hac _ (e.map_target hz.2)
      rw [show coord e (e.symm (ofComplex z)) = z from coord_param e ⟨hz.1.le, hz.2⟩] at h1
      show f (param e z) = (z - c) / a
      rw [eq_div_iff ha, eq_sub_iff_add_eq, mul_comm]
      exact h1.symm
    · intro z hz
      refine ((hol e₀ he₀ z ⟨hz.1, (hold hs heq _ hz.2).1, ?_⟩).mono fun w hw =>
        ⟨hw.1, (hold hs heq _ hw.2).1, ?_⟩).congr (fun w hw => ?_) ?_
      · rw [(hold hs heq _ hz.2).2.1]
        exact (hold hs heq _ hz.2).2.2
      · rw [(hold hs heq _ hw.2).2.1]
        exact (hold hs heq _ hw.2).2.2
      · simp only [Function.comp_apply, (hold hs heq _ hw.2).2.1]
      · simp only [Function.comp_apply, (hold hs heq _ hz.2).2.1]
  have hholo : ∀ e ∈ A, ∀ e' ∈ A, ∀ z : ℂ, 0 < z.im → ofComplex z ∈ (e.symm ≫ₕ e').source →
      DifferentiableAt ℂ (fun w => coord e' (param e w)) z := fun e he e' he' z hz hzs => by
    have hS := (isOpen_inner e e').mem_nhds (show z ∈ {w : ℂ | _ ∧ _} from ⟨hz, hzs⟩)
    have hfe : DifferentiableAt ℂ (f ∘ e.symm ∘ ofComplex) z :=
      (hholA e he).differentiableAt (mem_of_superset hS fun w hw => ⟨hw.1, hw.2.1⟩)
    rcases he'.2 with ⟨a, c, -, hac⟩ | ⟨e₀', he₀', hs', heq'⟩
    · refine ((hfe.const_mul a).add_const c).congr_of_eventuallyEq ?_
      filter_upwards [hS] with w hw
      exact hac _ hw.2.2
    rcases he.2 with haff | ⟨e₀, he₀, hs, heq⟩
    · have hw := im_change_pos (hmax he) (hmax he') ⟨hz, hzs⟩
      refine differentiableAt_change_of_isAffineCoordinate (hmax he) (hmax he') haff ⟨hz, hzs⟩
        ((hholA e' he').differentiableAt (((isOpen_lt continuous_const continuous_im).inter
          (isOpen_preimage_target e')).mem_nhds ⟨hw, ?_⟩))
      show ofComplex (coord e' (param e z)) ∈ e'.target
      rw [coord, ofComplex_toComplex]
      exact e'.map_source hzs.2
    · have h0 : ∀ w ∈ {w : ℂ | 0 < w.im ∧ ofComplex w ∈ (e.symm ≫ₕ e').source},
          ofComplex w ∈ (e₀.symm ≫ₕ e₀').source ∧
            coord e' (param e w) = toComplex (e₀' (e₀.symm (ofComplex w))) := fun w hw => by
        obtain ⟨h1, h2, -⟩ := hold hs heq _ hw.2.1
        refine ⟨⟨h1, ?_⟩, ?_⟩
        · show e₀.symm (ofComplex w) ∈ e₀'.source
          rw [h2]
          exact (hs' hw.2.2).1
        · rw [h2]
          exact congrArg toComplex (heq' hw.2.2)
      exact ((BorderedRiemannSurface.isHolomorphicInside e₀ he₀ e₀' he₀').differentiableAt
        (mem_of_superset hS fun w hw => ⟨hw.1, (h0 w hw).1⟩)).congr_of_eventuallyEq
        (mem_of_superset hS fun w hw => (h0 w hw).2)
  suffices hint : ∀ e ∈ atlas (EuclideanHalfSpace 2) X, ∀ e' ∈ A, ∀ z : ℂ, 0 < z.im →
      ofComplex z ∈ (e.symm ≫ₕ e').source →
      ‖wirtingerBar (f ∘ e.symm ∘ ofComplex) z‖ < ‖wirtinger (f ∘ e.symm ∘ ofComplex) z‖ ∨
        wirtingerBar (f ∘ e.symm ∘ ofComplex) z = 0 →
      ∀ v : ℂ, fderiv ℝ (fun w => coord e' (param e w)) z
          (pulledStructure (f ∘ e.symm ∘ ofComplex) z v) =
        I * fderiv ℝ (fun w => coord e' (param e w)) z v from
    have hcomp : ∀ {e e' : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}, e ∈ A → e' ∈ A →
        e.symm ≫ₕ e' ∈ contDiffGroupoid ∞ (𝓡∂ 2) :=
      fun h h' => IsManifold.compatible_of_mem_maximalAtlas (hmax h) (hmax h')
    have hsub : A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X := fun e he => hmax he
    let C : ChartedSpace (EuclideanHalfSpace 2) X :=
      ⟨A, ch, fun p => (hch p).2, fun p => (hch p).1⟩
    ⟨C, @IsAdapted.mk X _ C cs f (@BorderedRiemannSurface.mk X _ C
      (@IsManifold.mk _ _ _ _ _ _ _ _ _ X _ C (@HasGroupoid.mk _ _ X _ C _ hcomp)) inferInstance
      fun e he e' he' z hz => (hholo e he e' he' z hz.1 hz.2).differentiableWithinAt)
      hsub hholA hint⟩
  intro e he e' he' z hz hzs hW v
  have hS := (isOpen_inner e e').mem_nhds (show z ∈ {w : ℂ | _ ∧ _} from ⟨hz, hzs⟩)
  rcases he'.2 with ⟨a, c, ha, hac⟩ | ⟨e₀', he₀', hs', heq'⟩
  · -- the change is an affine change of the map
    have heq : (fun w => coord e' (param e w)) =ᶠ[𝓝 z]
        fun w => a * (f ∘ e.symm ∘ ofComplex) w + c := by
      filter_upwards [hS] with w hw using hac _ hw.2.2
    have hd : DifferentiableAt ℝ (f ∘ e.symm ∘ ofComplex) z := by
      refine ((((contDiffOn_change (IsManifold.subset_maximalAtlas he) (hmax he')).differentiableOn
        (by simp)).differentiableAt hS).sub_const c |>.const_mul a⁻¹).congr_of_eventuallyEq ?_
      filter_upwards [heq] with w hw
      rw [hw, add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
    rw [heq.fderiv_eq, fderiv_add_const, fderiv_const_mul hd]
    simp only [smul_apply, smul_eq_mul, fderiv_pulledStructure hW]
    ring
  · -- both charts are old ones on the open set
    have h0 : ∀ w ∈ {w : ℂ | 0 < w.im ∧ ofComplex w ∈ (e.symm ≫ₕ e').source},
        ofComplex w ∈ (e.symm ≫ₕ e₀').source ∧ e.symm (ofComplex w) ∈ O ∧
          coord e' (param e w) = toComplex (e₀' (e.symm (ofComplex w))) := fun w hw =>
      ⟨⟨hw.2.1, (hs' hw.2.2).1⟩, (hs' hw.2.2).2, congrArg toComplex (heq' hw.2.2)⟩
    have hg : DifferentiableAt ℂ (fun w => coord e' (param e w)) z :=
      ((BorderedRiemannSurface.isHolomorphicInside e he e₀' he₀').differentiableAt
        (mem_of_superset hS fun w hw => ⟨hw.1, (h0 w hw).1⟩)).congr_of_eventuallyEq
        (mem_of_superset hS fun w hw => (h0 w hw).2.2)
    have hfz : DifferentiableAt ℂ (f ∘ e.symm ∘ ofComplex) z := (hol e he).differentiableAt
      (mem_of_superset hS fun w hw => ⟨hw.1, hw.2.1, (h0 w hw).2.1⟩)
    rw [pulledStructure_of_wirtingerBar_eq_zero (wirtinger_of_differentiableAt hfz).2,
      hg.fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars', ← smul_eq_mul,
      map_smul, smul_eq_mul]

end BorderedRiemannSurface
