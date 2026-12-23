/-
Expansions of meromorphic one-forms at points with coordinates.
-/
import Canon.Lemmas.ConformalBlock.Coordinates.Expansion
import Canon.Lemmas.ConformalBlock.Sugawara.VectorFields
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.FormExpansion
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Covector

/-!
# Forms and their expansions

A field of covectors is expanded at a point by the series of its coefficient in the coordinate
there.  For a form holomorphic off finitely many points the residues of the expansions add up to
zero, one with power series for expansions is a holomorphic form off the points, and a tuple of
power series orthogonal to the expansions of all functions is that of a holomorphic form.

## Main results

* `FarTopology.ConformalBlocks.isHolomorphicFormOn_of_locally`.
* `FarTopology.ConformalBlocks.sum_coeff_neg_one_eq_zero`: the residue theorem.
* `FarTopology.ConformalBlocks.exists_mem_holomorphicForms_eq`: removal of the points.
* `FarTopology.ConformalBlocks.exists_isFormExpansion_of_orthogonal`.
-/

open Set Filter Topology
open StableMappingClass.Moduli (chartMem)
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

namespace IsFormExpansion

variable {η η' : CovectorField X} {φ : OpenPartialHomeomorph X ℂ} {d d' : LaurentSeries ℂ}

/-- Expansions of forms add. -/
theorem add (h : IsFormExpansion η φ d) (h' : IsFormExpansion η' φ d') :
    IsFormExpansion (η + η') φ (d + d') := by
  obtain ⟨f, hf, he⟩ := h
  obtain ⟨f', hf', he'⟩ := h'
  refine ⟨f + f', hf.add_series hf', ?_⟩
  filter_upwards [he, he'] with y hy hy' v
  show η y v + η' y v = (f (φ y) + f' (φ y)) * _
  rw [hy v, hy' v, add_mul]

/-- The expansion of a multiple of a form. -/
theorem smul (h : IsFormExpansion η φ d) (a : ℂ) : IsFormExpansion (a • η) φ (a • d) := by
  obtain ⟨f, hf, he⟩ := h
  refine ⟨a • f, hf.smul_series a, ?_⟩
  filter_upwards [he] with y hy v
  show a * η y v = a * f (φ y) * _
  rw [hy v, mul_assoc]

/-- The zero form is expanded by zero. -/
theorem zero (φ : OpenPartialHomeomorph X ℂ) : IsFormExpansion (0 : CovectorField X) φ 0 :=
  ⟨0, Eventually.of_forall fun s => by simp, Eventually.of_forall fun y v => by simp⟩

/-- The expansion of a finite sum of forms. -/
theorem sum {α : Type*} {s : Finset α} {η : α → CovectorField X} {d : α → LaurentSeries ℂ}
    (h : ∀ a ∈ s, IsFormExpansion (η a) φ (d a)) :
    IsFormExpansion (∑ a ∈ s, η a) φ (∑ a ∈ s, d a) := by
  induction s using Finset.cons_induction with
  | empty => simpa using IsFormExpansion.zero φ
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).add
      (ih fun b hb => h b (Finset.mem_cons_of_mem hb))

/-- The expansion of a form times a function is the product of the expansions. -/
theorem mul_function (h : IsFormExpansion η φ d) {G : X → ℂ} {c : LaurentSeries ℂ}
    (hG : c.IsExpansionAtZero (G ∘ φ.symm)) (h0 : (0 : ℂ) ∈ φ.target) :
    IsFormExpansion (fun y => G y • η y) φ (c * d) := by
  obtain ⟨f, hf, he⟩ := h
  refine ⟨(G ∘ φ.symm) * f, hG.mul_series hf, ?_⟩
  filter_upwards [he, mem_nhdsWithin_of_mem_nhds (φ.open_source.mem_nhds (φ.map_target h0))]
    with y hy hys v
  show G y * η y v = G (φ.symm (φ y)) * f (φ y) * _
  rw [hy v, φ.left_inv hys, mul_assoc]

end IsFormExpansion

/-- The points next to zero in a coordinate are next to the point. -/
theorem tendsto_symm_nhdsNE {Y : Type*} [TopologicalSpace Y] (φ : OpenPartialHomeomorph Y ℂ)
    (h0 : (0 : ℂ) ∈ φ.target) : Tendsto φ.symm (𝓝[≠] 0) (𝓝[≠] φ.symm 0) := by
  refine tendsto_nhdsWithin_iff.2
    ⟨(φ.continuousAt_symm h0).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (φ.open_target.mem_nhds h0), self_mem_nhdsWithin]
    with s hs (hs0 : s ≠ 0) heq
  exact hs0 (φ.symm.injOn hs h0 heq)

/-- The points next to one point of a finite set are off the set. -/
theorem eventually_notMem_of_finite {Y : Type*} [TopologicalSpace Y] [T1Space Y] {Q : Set Y}
    (hQ : Q.Finite) (x : Y) : ∀ᶠ y in 𝓝[≠] x, y ∉ Q := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    ((hQ.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds (by simp)), self_mem_nhdsWithin]
    with y hy (hne : y ≠ x) hyQ
  exact hy ⟨hyQ, hne⟩

variable [ChartedSpace ℂ X] [RiemannSurface X]

/-- A form has one expansion in a coordinate. -/
theorem IsFormExpansion.unique (hC : HasRegularCharts X) {η : CovectorField X}
    {φ : OpenPartialHomeomorph X ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    (h0 : (0 : ℂ) ∈ φ.target) {d d' : LaurentSeries ℂ} (h : IsFormExpansion η φ d)
    (h' : IsFormExpansion η φ d') : d = d' := by
  obtain ⟨f, hf, he⟩ := h
  obtain ⟨f', hf', he'⟩ := h'
  refine (hf.of_eventuallyEq ?_).eq_series hf'
  filter_upwards [(tendsto_symm_nhdsNE φ h0).eventually (he.and he'),
    mem_nhdsWithin_of_mem_nhds (φ.open_target.mem_nhds h0)] with s hs hst
  refine hC.eq_of_mul_eq hφ (φ.map_target hst) fun v => ?_
  have h1 := (hs.1 v).symm.trans (hs.2 v)
  rwa [φ.right_inv hst] at h1

omit [RiemannSurface X] in
/-- A form holomorphic on an open set is, near each of its points, an analytic coefficient times
the differential of any coordinate there. -/
theorem IsHolomorphicFormOn.exists_analyticAt {η : CovectorField X} {U : Set X}
    (hη : IsHolomorphicFormOn η U) (hU : IsOpen U) {φ : OpenPartialHomeomorph X ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) {x : X} (hx : x ∈ φ.source ∩ U) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (φ x) ∧ ∀ᶠ y in 𝓝 x, ∀ v : TangentSpace (𝓡 2) y,
      η y v = g (φ y) * coordinateDifferential φ y v := by
  obtain ⟨f, hf, hη⟩ := hη φ hφ
  have hS : IsOpen (φ.source ∩ U) := φ.open_source.inter hU
  exact ⟨f, hf.analyticAt ((φ.isOpen_image_of_subset_source hS inter_subset_left).mem_nhds
    (mem_image_of_mem φ hx)), eventually_of_mem (hS.mem_nhds hx) fun y hy => hη y hy⟩

/-- **A form which is holomorphic near each point of a set is holomorphic on it.** -/
theorem isHolomorphicFormOn_of_locally (hC : HasRegularCharts X) {η : CovectorField X} {U : Set X}
    (h : ∀ x ∈ U, ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X, x ∈ φ.source ∧ ∃ g : ℂ → ℂ,
      AnalyticAt ℂ g (φ x) ∧ ∀ᶠ y in 𝓝 x, ∀ v : TangentSpace (𝓡 2) y,
        η y v = g (φ y) * coordinateDifferential φ y v) :
    IsHolomorphicFormOn η U := by
  intro e he
  choose v hv using fun (w : ℂ) (hw : w ∈ e.target) => hC.exists_eq_one he (e.map_target hw)
  classical
  set f : ℂ → ℂ := fun w => if hw : w ∈ e.target then η (e.symm w) (v w hw) else 0 with hf
  have key : ∀ x ∈ e.source ∩ U, ∃ G : ℂ → ℂ, AnalyticAt ℂ G (e x) ∧
      ∀ᶠ y in 𝓝 x, f (e y) = G (e y) ∧ ∀ u : TangentSpace (𝓡 2) y,
        η y u = f (e y) * coordinateDifferential e y u := by
    intro x hx
    obtain ⟨φ, hφ, hxφ, g, hg, heta⟩ := h x hx.2
    have hd := differentiableOn_maximalAtlas_change he hφ
    have hex : e x ∈ (e.symm ≫ₕ φ).source :=
      ⟨e.map_source hx.1, by simpa [e.left_inv hx.1] using hxφ⟩
    have hτ : AnalyticAt ℂ (e.symm ≫ₕ φ) (e x) :=
      hd.analyticAt ((e.symm ≫ₕ φ).open_source.mem_nhds hex)
    have hG : AnalyticAt ℂ (fun w => g ((e.symm ≫ₕ φ) w) * deriv (e.symm ≫ₕ φ) w) (e x) :=
      (hg.comp_of_eq hτ (by simp [e.left_inv hx.1])).mul hτ.deriv
    refine ⟨_, hG, ?_⟩
    filter_upwards [heta, φ.open_source.mem_nhds hxφ, e.open_source.mem_nhds hx.1]
      with y hy hyφ hye
    have hrep : ∀ u : TangentSpace (𝓡 2) y, η y u =
        g ((e.symm ≫ₕ φ) (e y)) * deriv (e.symm ≫ₕ φ) (e y) * coordinateDifferential e y u :=
      fun u => by
        rw [hy u, coordinateDifferential_change hC he hφ hye hyφ u, mul_assoc]
        simp [e.left_inv hye]
    have hfy : f (e y) = g ((e.symm ≫ₕ φ) (e y)) * deriv (e.symm ≫ₕ φ) (e y) := by
      have hgen : ∀ (z : X), z = y → ∀ u : TangentSpace (𝓡 2) z,
          coordinateDifferential e z u = 1 →
            η z u = g ((e.symm ≫ₕ φ) (e y)) * deriv (e.symm ≫ₕ φ) (e y) := by
        rintro z rfl u hu
        rw [hrep u, hu, mul_one]
      simp only [hf, dif_pos (e.map_source hye)]
      exact hgen _ (e.left_inv hye) _ (hv _ _)
    exact ⟨hfy, fun u => by rw [hfy]; exact hrep u⟩
  refine ⟨f, ?_, fun x hx u => ?_⟩
  · rintro w ⟨x, hx, rfl⟩
    obtain ⟨G, hG, hev⟩ := key x hx
    refine (hG.differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [e.open_target.mem_nhds (e.map_source hx.1),
      (e.continuousAt_symm (e.map_source hx.1)).eventually
        (show ∀ᶠ y in 𝓝 (e.symm (e x)), f (e y) = G (e y) by
          rw [e.left_inv hx.1]; exact hev.mono fun y hy => hy.1)] with w hw hw'
    rwa [e.right_inv hw] at hw'
  · obtain ⟨G, -, hev⟩ := key x hx
    exact hev.self_of_nhds.2 u

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [RiemannSurface X] in
/-- A coordinate at the zero of another one is analytic in it. -/
theorem analyticAt_change_zero {e φ : OpenPartialHomeomorph X ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    (h0 : (0 : ℂ) ∈ φ.target) (hx : φ.symm 0 ∈ e.source) :
    AnalyticAt ℂ (e.symm ≫ₕ φ) (e (φ.symm 0)) ∧
      deriv (e.symm ≫ₕ φ) (e (φ.symm 0)) ≠ 0 ∧ (e.symm ≫ₕ φ) (e (φ.symm 0)) = 0 := by
  have hs : e (φ.symm 0) ∈ (e.symm ≫ₕ φ).source :=
    ⟨e.map_source hx, by simpa [e.left_inv hx] using φ.map_target h0⟩
  have hs' : (0 : ℂ) ∈ (φ.symm ≫ₕ e).source := ⟨h0, hx⟩
  have hval : (e.symm ≫ₕ φ) (e (φ.symm 0)) = 0 := by simp [e.left_inv hx, φ.right_inv h0]
  have h1 := (differentiableOn_maximalAtlas_change he hφ).analyticAt
    ((e.symm ≫ₕ φ).open_source.mem_nhds hs)
  have h2 := (differentiableOn_maximalAtlas_change hφ he).differentiableAt
    ((φ.symm ≫ₕ e).open_source.mem_nhds hs')
  refine ⟨h1, fun h => ?_, hval⟩
  have hid : (e.symm ≫ₕ φ) ∘ (φ.symm ≫ₕ e) =ᶠ[𝓝 0] id := by
    filter_upwards [(φ.symm ≫ₕ e).open_source.mem_nhds hs'] with w hw
    show φ (e.symm (e (φ.symm w))) = id w
    rw [e.left_inv (show φ.symm w ∈ e.source from hw.2),
      φ.right_inv (show w ∈ φ.target from hw.1)]
    rfl
  have h3 := hid.deriv_eq
  rw [deriv_comp (0 : ℂ) (h := (φ.symm ≫ₕ e : ℂ → ℂ)) (h₂ := (e.symm ≫ₕ φ : ℂ → ℂ))
    h1.differentiableAt h2] at h3
  rw [show (φ.symm ≫ₕ e) (0 : ℂ) = e (φ.symm 0) from rfl, h, zero_mul, deriv_id] at h3
  exact zero_ne_one h3

/-- The residue of a coefficient in a coordinate is read in the expansion of the form. -/
theorem residue_eq_coeff (hC : HasRegularCharts X) {η : CovectorField X}
    {e φ : OpenPartialHomeomorph X ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (h0 : (0 : ℂ) ∈ φ.target)
    (hx : φ.symm 0 ∈ e.source) {d : LaurentSeries ℂ} (hd : IsFormExpansion η φ d) {F : ℂ → ℂ}
    (hF : ∀ᶠ y in 𝓝[≠] φ.symm 0, ∀ v : TangentSpace (𝓡 2) y,
      η y v = F (e y) * coordinateDifferential e y v) :
    TopologicalRecursion.HasResidue F (e (φ.symm 0)) (d.coeff (-1)) := by
  obtain ⟨f, hf, hη⟩ := hd
  obtain ⟨hχ, hχ', hχ0⟩ := analyticAt_change_zero he hφ h0 hx
  set χ : ℂ → ℂ := ⇑(e.symm ≫ₕ φ)
  have hm : MeromorphicAt f (χ (e (φ.symm 0))) := hχ0.symm ▸ hf.meromorphicAt
  have hev : (fun w => f (χ w) * deriv χ w) =ᶠ[𝓝[≠] e (φ.symm 0)] F := by
    have ht : Tendsto e.symm (𝓝[≠] e (φ.symm 0)) (𝓝[≠] φ.symm 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h := (e.continuousAt_symm (e.map_source hx)).tendsto
        rw [e.left_inv hx] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (e.open_target.mem_nhds (e.map_source hx)),
          self_mem_nhdsWithin] with w hw (hne : w ≠ e (φ.symm 0)) heq
        exact hne (by rw [← e.right_inv hw, heq])
    filter_upwards [ht.eventually (hη.and hF),
      mem_nhdsWithin_of_mem_nhds (e.open_target.mem_nhds (e.map_source hx)),
      ht.eventually (mem_nhdsWithin_of_mem_nhds (φ.open_source.mem_nhds (φ.map_target h0)))]
      with w hw hwt hwφ
    refine hC.eq_of_mul_eq he (e.map_target hwt) fun v => ?_
    have h1 := (hw.1 v).symm.trans (hw.2 v)
    rw [coordinateDifferential_change hC he hφ (e.map_target hwt) hwφ v, e.right_inv hwt,
      ← mul_assoc] at h1
    exact h1
  have hmF : MeromorphicAt F (e (φ.symm 0)) :=
    ((hm.comp_analyticAt hχ).mul hχ.deriv.meromorphicAt).congr hev
  have hres := TopologicalRecursion.hasResidue_residue hmF
  rwa [← TopologicalRecursion.residue_congr hev,
    TopologicalRecursion.residue_comp_mul_deriv hχ hχ0 hχ' (hχ0 ▸ hm), hf.residue_eq] at hres

/-- The differential of a function is expanded by the derivative of its expansion. -/
theorem isFormExpansion_coordinateDifferential (hC : HasRegularCharts X)
    {φ : OpenPartialHomeomorph X ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    (h0 : (0 : ℂ) ∈ φ.target) {G : X → ℂ} {c : LaurentSeries ℂ}
    (hG : ∀ᶠ y in 𝓝[≠] φ.symm 0, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y)
    (hc : c.IsExpansionAtZero (G ∘ φ.symm)) :
    IsFormExpansion (fun y => coordinateDifferential G y) φ
      (HahnSeries.single (-1 : ℤ) (1 : ℂ) * LaurentSeries.eulerDerivation ℂ c) := by
  refine ⟨deriv (G ∘ φ.symm), ?_, ?_⟩
  · refine ((LaurentSeries.isExpansionAtZero_monomial (-1) 1).mul_series
      hc.eulerDerivation).of_eventuallyEq ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    simp only [Pi.mul_apply, one_mul, zpow_neg_one]
    rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  · filter_upwards [hG, mem_nhdsWithin_of_mem_nhds (φ.open_source.mem_nhds (φ.map_target h0))]
      with y hy hys v
    have hd : DifferentiableAt ℂ (G ∘ φ.symm) (φ y) :=
      mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (φ y)
        (g := G) (f := φ.symm) (by rwa [φ.left_inv hys])
        (((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
          (φ.open_target.mem_nhds (φ.map_source hys))).mdifferentiableAt (by simp)))
    rw [mfderiv_eq_wirtinger hC hφ hys (hd.restrictScalars ℝ) v,
      (StableMappingClass.Moduli.wirtinger_of_differentiableAt hd).1,
      (StableMappingClass.Moduli.wirtinger_of_differentiableAt hd).2, zero_mul, add_zero]

/-- The differential of a function holomorphic near each point of an open set is holomorphic
there. -/
theorem isHolomorphicFormOn_coordinateDifferential (hC : HasRegularCharts X) {U : Set X}
    (hU : IsOpen U) {G : X → ℂ} (hG : ∀ x ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G x) :
    IsHolomorphicFormOn (fun y => coordinateDifferential G y) U := by
  refine isHolomorphicFormOn_of_locally hC fun x hx => ?_
  have hφ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x
  set φ := chartAt ℂ x
  have hd : DifferentiableOn ℂ (G ∘ φ.symm) (φ.target ∩ φ.symm ⁻¹' U) := fun w hw =>
    (mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp w (g := G) (f := φ.symm)
      (hG _ hw.2) (((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
        (φ.open_target.mem_nhds hw.1)).mdifferentiableAt (by simp)))).differentiableWithinAt
  have hxφ : x ∈ φ.source := mem_chart_source ℂ x
  refine ⟨φ, hφ, hxφ, deriv (G ∘ φ.symm), (hd.analyticAt
    ((φ.isOpen_inter_preimage_symm hU).mem_nhds
      ⟨φ.map_source hxφ, by simpa [φ.left_inv hxφ] using hx⟩)).deriv, ?_⟩
  filter_upwards [φ.open_source.mem_nhds hxφ, hU.mem_nhds hx] with y hys hyU v
  have hd' := hd.differentiableAt ((φ.isOpen_inter_preimage_symm hU).mem_nhds
    ⟨φ.map_source hys, by simpa [φ.left_inv hys] using hyU⟩)
  rw [mfderiv_eq_wirtinger hC hφ hys (hd'.restrictScalars ℝ) v,
    (StableMappingClass.Moduli.wirtinger_of_differentiableAt hd').1,
    (StableMappingClass.Moduli.wirtinger_of_differentiableAt hd').2, zero_mul, add_zero]

/-- A form times a function, both holomorphic on an open set, is holomorphic there. -/
theorem IsHolomorphicFormOn.mul_function (hC : HasRegularCharts X) {η : CovectorField X}
    {U : Set X} (hη : IsHolomorphicFormOn η U) (hU : IsOpen U) {G : X → ℂ}
    (hG : ∀ x ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G x) :
    IsHolomorphicFormOn (fun y => G y • η y) U := by
  refine isHolomorphicFormOn_of_locally hC fun x hx => ?_
  have hφ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x
  set φ := chartAt ℂ x
  have hxφ : x ∈ φ.source := mem_chart_source ℂ x
  obtain ⟨g, hg, he⟩ := hη.exists_analyticAt hU hφ ⟨hxφ, hx⟩
  refine ⟨φ, hφ, hxφ, (G ∘ φ.symm) * g, AnalyticAt.mul
    (StableMappingClass.Moduli.analyticAt_comp_symm ⟨φ, chart_mem_atlas ℂ x⟩ (φ.map_source hxφ)
      ?_) hg, ?_⟩
  · rw [φ.left_inv hxφ]
    exact eventually_of_mem (hU.mem_nhds hx) fun y hy => hG y hy
  · filter_upwards [he, φ.open_source.mem_nhds hxφ] with y hy hys v
    show G y * η y v = G (φ.symm (φ y)) * g (φ y) * _
    rw [hy v, φ.left_inv hys, mul_assoc]

section Insertion

variable {ι : Type*} (P : CFT.InsertionData X ι)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] in
/-- The coordinate at a point takes the value zero there. -/
theorem zero_mem_coord_target (i : ι) : (0 : ℂ) ∈ (P.coord i).target :=
  (P.2 i).2.2 ▸ (P.coord i).map_source (P.2 i).2.1

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] in
/-- The point is the zero of its coordinate. -/
theorem coord_symm_zero_eq_point (i : ι) : (P.coord i).symm 0 = P.point i :=
  ((P.coord i).eq_symm_apply (P.2 i).2.1 (zero_mem_coord_target P i)).2 (P.2 i).2.2 |>.symm

/-- A form holomorphic next to a point with analytic coefficient has a power series there. -/
theorem exists_isFormExpansion_of_isHolomorphicFormOn {η : CovectorField X} {U : Set X}
    (hη : IsHolomorphicFormOn η U) (hU : IsOpen U) {i : ι} (hi : P.point i ∈ U) :
    ∃ d : LaurentSeries ℂ, (∀ n < 0, d.coeff n = 0) ∧ IsFormExpansion η (P.coord i) d := by
  obtain ⟨g, hg, he⟩ := hη.exists_analyticAt hU (P.2 i).1 ⟨(P.2 i).2.1, hi⟩
  rw [(P.2 i).2.2] at hg
  obtain ⟨d, hd, hd0⟩ := LaurentSeries.exists_isExpansionAtZero_of_analyticAt hg
  exact ⟨d, hd0, g, hd, by
    rw [coord_symm_zero_eq_point P i]; exact he.filter_mono nhdsWithin_le_nhds⟩

variable [Fintype ι]

open scoped Classical in
/-- **Forms with power series at the points are holomorphic**, once their values there are
corrected. -/
theorem exists_mem_holomorphicForms_eq (hC : HasRegularCharts X) {η : CovectorField X}
    (hη : IsHolomorphicFormOn η (range P.point)ᶜ) {d : ι → LaurentSeries ℂ}
    (hd : ∀ i, IsFormExpansion η (P.coord i) (d i)) (hd0 : ∀ i, ∀ n < 0, (d i).coeff n = 0) :
    ∃ η' ∈ holomorphicForms X, ∀ y ∉ range P.point, η' y = η y := by
  choose f hf hfη using hd
  choose A hA hfA _ using fun i => (hf i).exists_eq_zpow_mul (N := 0) (hd0 i)
  let η' : CovectorField X := fun y =>
    if h : y ∈ range P.point then A h.choose 0 • coordinateDifferential (P.coord h.choose) y
    else η y
  have hoff : ∀ y ∉ range P.point, η' y = η y := fun y hy => dif_neg hy
  refine ⟨η', isHolomorphicFormOn_of_locally hC fun x _ => ?_, hoff⟩
  have hU : IsOpen (range P.point)ᶜ := (finite_range P.point).isClosed.isOpen_compl
  by_cases hx : x ∈ range P.point
  · obtain ⟨i, rfl⟩ := hx
    refine ⟨P.coord i, (P.2 i).1, (P.2 i).2.1, A i, (P.2 i).2.2.symm ▸ hA i, ?_⟩
    have hi := hfη i
    rw [coord_symm_zero_eq_point P i] at hi
    have hnear : ∀ᶠ y in 𝓝[≠] P.point i, ∀ v : TangentSpace (𝓡 2) y,
        η' y v = A i (P.coord i y) * coordinateDifferential (P.coord i) y v := by
      have ht : Tendsto (P.coord i) (𝓝[≠] P.point i) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · rw [← (P.2 i).2.2]
          exact ((P.coord i).continuousAt (P.2 i).2.1).tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [mem_nhdsWithin_of_mem_nhds
            ((P.coord i).open_source.mem_nhds (P.2 i).2.1), self_mem_nhdsWithin]
            with y hy (hne : y ≠ P.point i) h0
          exact hne ((P.coord i).injOn hy (P.2 i).2.1 (h0.trans (P.2 i).2.2.symm))
      filter_upwards [hi, ht.eventually (hfA i),
        eventually_notMem_of_finite (finite_range P.point) (P.point i)] with y hy hyA hoffy v
      rw [hoff y hoffy, hy v, hyA, zpow_zero, one_mul]
    rw [eventually_nhdsWithin_iff] at hnear
    filter_upwards [hnear] with y hy
    by_cases hyi : y = P.point i
    · subst hyi
      intro v
      have hmem : P.point i ∈ range P.point := ⟨i, rfl⟩
      simp only [η', dif_pos hmem]
      rw [P.point_injective hmem.choose_spec, (P.2 i).2.2]
      rfl
    · exact hy hyi
  · have hφ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x
    obtain ⟨g, hg, he⟩ := hη.exists_analyticAt hU hφ ⟨mem_chart_source ℂ x, hx⟩
    refine ⟨chartAt ℂ x, hφ, mem_chart_source ℂ x, g, hg, ?_⟩
    filter_upwards [he, hU.mem_nhds hx] with y hy hyU v
    rw [hoff y hyU, hy v]

variable [CompactSpace X]

/-- **The residue theorem for forms.** -/
theorem sum_coeff_neg_one_eq_zero (hC : HasRegularCharts X) {η : CovectorField X}
    (hη : IsHolomorphicFormOn η (range P.point)ᶜ) {d : ι → LaurentSeries ℂ}
    (hd : ∀ i, IsFormExpansion η (P.coord i) (d i)) : ∑ i, (d i).coeff (-1) = 0 := by
  classical
  set Q : Finset X := Finset.univ.image P.point with hQdef
  have hQ : ∀ {x : X}, x ∉ Q → x ∈ (range P.point)ᶜ := fun {x} hx => by simpa [hQdef] using hx
  choose f hf hfη using fun e : atlas ℂ X => hη e.1 (IsManifold.subset_maximalAtlas e.2)
  have hsum := StableMappingClass.Moduli.sum_circleIntegral_eq_zero Q (θ := f)
    (fun e z hz hzQ => (hf e).analyticAt
      ((e.1.isOpen_image_of_subset_source
        (e.1.open_source.inter (finite_range P.point).isClosed.isOpen_compl)
        inter_subset_left).mem_nhds ⟨_, ⟨e.1.map_target hz, hQ hzQ⟩, e.1.right_inv hz⟩))
    fun e e' z hz hzQ => by
      have hy : e'.1.symm z ∈ e'.1.source := e'.1.map_target hz.1
      refine hC.eq_of_mul_eq (IsManifold.subset_maximalAtlas e'.2) hy fun v => ?_
      have h1 := hfη e' _ ⟨hy, hQ hzQ⟩ v
      rw [hfη e (e'.1.symm z) ⟨hz.2, hQ hzQ⟩ v, coordinateDifferential_change hC
        (IsManifold.subset_maximalAtlas e'.2) (IsManifold.subset_maximalAtlas e.2) hy hz.2,
        e'.1.right_inv hz.1, ← mul_assoc] at h1
      exact h1.symm
  have hres : ∀ i, TopologicalRecursion.HasResidue (f (chartMem (P.point i)))
      (chartAt ℂ (P.point i) (P.point i)) ((d i).coeff (-1)) := fun i => by
    have hx : P.point i ∈ (chartAt ℂ (P.point i)).source := mem_chart_source ℂ _
    have h := residue_eq_coeff hC (IsManifold.chart_mem_maximalAtlas (P.point i)) (P.2 i).1
      (zero_mem_coord_target P i) (by rw [coord_symm_zero_eq_point P i]; exact hx) (hd i)
      (F := f (chartMem (P.point i))) (by
        rw [coord_symm_zero_eq_point P i]
        filter_upwards [eventually_notMem_of_finite (finite_range P.point) (P.point i),
          mem_nhdsWithin_of_mem_nhds ((chartAt ℂ (P.point i)).open_source.mem_nhds hx)]
          with y hy hys v
        exact hfη _ y ⟨hys, hy⟩ v)
    rwa [coord_symm_zero_eq_point P i] at h
  have hlim := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) => hres i
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [hsum] with r hr
  rw [Finset.sum_image fun i _ j _ hij => P.point_injective hij] at hr
  rw [← Finset.mul_sum, hr, mul_zero]

/-- **Orthogonal tuples of power series are expansions of holomorphic forms.** -/
theorem exists_isFormExpansion_of_orthogonal (hC : HasRegularCharts X)
    {w : ι → LaurentSeries ℂ} (hw : w ∈ CFT.InsertionData.powerTuples ι)
    (horth : ∀ g ∈ P.expansions, ∑ i, (g i * w i).coeff (-1) = 0) :
    ∃ η ∈ holomorphicForms X, ∀ i, IsFormExpansion η (P.coord i) (w i) := by
  classical
  obtain ⟨Φ, hΦ⟩ := P.exists_residuePairing
  let S : (ι × ℕ →₀ ℂ) →ₗ[ℂ] (ι → LaurentSeries ℂ) :=
    Finsupp.linearCombination ℂ CFT.InsertionData.polarMonomial
  let lam : (ι → LaurentSeries ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun t => ∑ i, (t i * w i).coeff (-1)
      map_add' := fun t u => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a t => by
        simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum, Pi.smul_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← HahnSeries.C_mul_eq_smul, mul_assoc, HahnSeries.C_mul_eq_smul,
          HahnSeries.coeff_smul, smul_eq_mul] }
  have hker : LinearMap.ker Φ ≤ LinearMap.ker (lam.comp S) := by
    intro q hq
    obtain ⟨F, -, hF, hFp⟩ := (StableMappingClass.Moduli.exists_principalParts_iff
      P.point_injective (p := fun i => P.polarFunction i q)
      fun i => P.meromorphicAt_polarFunction i q).2 fun θ hθ => by
        filter_upwards [hΦ q ⟨θ, hθ⟩] with r hr
        rw [hr, LinearMap.mem_ker.1 hq, LinearMap.zero_apply]
    choose h hh hfe using hFp
    choose p hp hexp using fun i => P.exists_expansion_of_principalPart i (hh i) (hfe i)
    have h1 := horth (fun i => S q i + p i) ⟨F, hF, hexp⟩
    simp only [add_mul, HahnSeries.coeff_add, Finset.sum_add_distrib] at h1
    rw [Finset.sum_eq_zero (f := fun i => (p i * w i).coeff (-1)) fun i _ =>
      LaurentSeries.coeff_mul_eq_zero_of_lt (hp i) (hw i) (by omega), add_zero] at h1
    exact h1
  -- the functional is the pairing with one form
  obtain ⟨θ, hθ⟩ : ∃ θ, ∀ q, lam (S q) = Φ q θ := by
    obtain ⟨μ, hμ⟩ := LinearMap.exists_extend
      (((LinearMap.ker Φ).liftQ (lam.comp S) hker).comp Φ.quotKerEquivRange.symm.toLinearMap)
    obtain ⟨θ, rfl⟩ := (Module.evalEquiv ℂ (RiemannSurface.holomorphicOneForms X)).surjective μ
    refine ⟨θ, fun q => ?_⟩
    have h1 := LinearMap.congr_fun hμ ⟨Φ q, LinearMap.mem_range_self Φ q⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply,
      Submodule.liftQ_apply, Submodule.subtype_apply, Module.evalEquiv_apply,
      Module.Dual.eval_apply] at h1
    exact h1.symm
  set η₀ : CovectorField X := covectorOfForm (θ : atlas ℂ X → ℂ → ℂ)
  have hη₀ : η₀ ∈ holomorphicForms X := covectorOfForm_mem hC θ.2
  choose d hd0 hd using fun i =>
    exists_isFormExpansion_of_isHolomorphicFormOn P (i := i) hη₀ isOpen_univ (mem_univ _)
  refine ⟨(2 * (Real.pi : ℂ) * Complex.I) • η₀, (holomorphicForms X).smul_mem _ hη₀, fun i => ?_⟩
  suffices heq : w i = (2 * (Real.pi : ℂ) * Complex.I) • d i from heq ▸ (hd i).smul _
  refine HahnSeries.ext (funext fun n => ?_)
  rcases lt_or_ge n 0 with hn | hn
  · rw [hw i n hn, HahnSeries.coeff_smul, hd0 i n hn, smul_zero]
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  set q : ι × ℕ →₀ ℂ := Finsupp.single (i, k) 1
  have hlamq : lam (S q) = (w i).coeff (k : ℤ) := by
    simp only [S, q, Finsupp.linearCombination_single, one_smul]
    show ∑ j, (CFT.InsertionData.polarMonomial (i, k) j * w j).coeff (-1) = _
    rw [Finset.sum_eq_single i (fun j _ hj => by
        simp [CFT.InsertionData.polarMonomial, hj])
      (fun h => absurd (Finset.mem_univ i) h), CFT.InsertionData.polarMonomial, Pi.single_eq_same]
    have h := HahnSeries.coeff_single_mul_add (r := (1 : ℂ)) (b := -((k : ℤ) + 1)) (a := (k : ℤ))
      (x := w i)
    rwa [one_mul, show (k : ℤ) + -((k : ℤ) + 1) = -1 by ring] at h
  -- the residue at the point
  set e := chartAt ℂ (P.point i)
  have hx : (P.coord i).symm 0 ∈ e.source := by
    rw [coord_symm_zero_eq_point P i]; exact mem_chart_source ℂ _
  have hG : LaurentSeries.IsExpansionAtZero (HahnSeries.single (-((k : ℤ) + 1)) (1 : ℂ))
      ((fun y => P.coord i y ^ (-((k : ℤ) + 1))) ∘ (P.coord i).symm) := by
    refine (LaurentSeries.isExpansionAtZero_monomial _ 1).of_eventuallyEq ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((P.coord i).open_target.mem_nhds (zero_mem_coord_target P i))] with s hs
    simp [(P.coord i).right_inv hs]
  have hres := residue_eq_coeff hC (IsManifold.chart_mem_maximalAtlas (P.point i)) (P.2 i).1
    (zero_mem_coord_target P i) hx ((hd i).mul_function hG (zero_mem_coord_target P i))
    (F := fun z => P.polarFunction i q z * (θ : atlas ℂ X → ℂ → ℂ) (chartMem (P.point i)) z) (by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hx)] with y hy v
      show _ * covectorOfForm _ y v = _
      rw [covectorOfForm_apply hC (fun a b z hz _ => (θ.2 a b).2.2 z hz) (chartMem (P.point i))
        hy v, ← mul_assoc]
      simp [CFT.InsertionData.polarFunction, q, e.left_inv hy, e, chartMem])
  rw [coord_symm_zero_eq_point P i] at hres
  have hcoef : (HahnSeries.single (-((k : ℤ) + 1)) (1 : ℂ) * d i).coeff (-1) =
      (d i).coeff (k : ℤ) := by
    have h := HahnSeries.coeff_single_mul_add (r := (1 : ℂ)) (b := -((k : ℤ) + 1)) (a := (k : ℤ))
      (x := d i)
    rwa [one_mul, show (k : ℤ) + -((k : ℤ) + 1) = -1 by ring] at h
  rw [hcoef] at hres
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (∮ z in C(e (P.point i), r), P.polarFunction i q z *
        (θ : atlas ℂ X → ℂ → ℂ) (chartMem (P.point i)) z) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Φ q θ := by
    filter_upwards [hΦ q θ] with r hr
    rw [← hr, Finset.sum_eq_single i (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ i) h)]
    simp [CFT.InsertionData.polarFunction, q, Ne.symm hj, circleIntegral]
  have h2 : (d i).coeff (k : ℤ) = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Φ q θ :=
    tendsto_nhds_unique hres (tendsto_const_nhds.congr' (hev.mono fun r hr => hr.symm))
  rw [HahnSeries.coeff_smul, smul_eq_mul, ← hlamq, hθ q, h2, ← mul_assoc,
    mul_inv_cancel₀ (by simp [Real.pi_ne_zero]), one_mul]

end Insertion

end FarTopology.ConformalBlocks

end
