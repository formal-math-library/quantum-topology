/-
The Riemann mapping theorem for simply connected Riemann surfaces.
-/
import Canon.Lemmas.Kleinian.Uniformisation.HalfPlaneAutomorphism
import Canon.Lemmas.Port.Topology.Plane.RiemannMap
import Canon.Lemmas.Surface.PlaneChartsDomain
import Canon.Geometry.Manifold.RiemannSurface
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# The Riemann mapping theorem on surfaces

A simply connected Riemann surface with an injective holomorphic function that omits a value is
the upper half-plane: a square root of the distance to the value omits a disc, so the surface is a
bounded plane domain on which functions without zeros have logarithms.

## Main results

* `StatementNotions.OpenModuli.exists_range_eq_upperHalfPlane`: the Riemann mapping theorem.
-/

open Set Metric Topology Function Filter Complex
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

variable {E : Type*} [TopologicalSpace E] [ChartedSpace ℂ E] [RiemannSurface E]

/-- A continuous logarithm of a holomorphic function is holomorphic. -/
theorem mdifferentiable_of_exp_eq {f L : E → ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hL : Continuous L) (h : ∀ x, exp (L x) = f x) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) L := fun x => by
  set φ := chartAt ℂ x
  have hx := mem_chart_source ℂ x
  have hs : ContinuousAt φ.symm (φ x) := φ.continuousAt_symm (φ.map_source hx)
  have h1 : DifferentiableAt ℂ (f ∘ φ.symm) (φ x) := mdifferentiableAt_iff_differentiableAt.1
    ((hf _).comp (φ x) (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) (φ.map_source hx)))
  have h2 : DifferentiableAt ℂ (L ∘ φ.symm) (φ x) := Port.differentiableAt_of_exp_eq
    (hL.continuousAt.comp hs) (Eventually.of_forall fun w => h _) h1
  refine (h2.mdifferentiableAt.comp x
    (mdifferentiableAt_atlas (chart_mem_atlas ℂ x) hx)).congr_of_eventuallyEq ?_
  filter_upwards [φ.open_source.mem_nhds hx] with y hy
  exact congrArg L (φ.left_inv hy).symm

omit [RiemannSurface E] in
/-- A function without zeros on a simply connected surface has a logarithm. -/
theorem exists_continuous_exp_eq [SimplyConnectedSpace E] {f : E → ℂ} (hf : Continuous f)
    (h0 : ∀ x, f x ≠ 0) : ∃ L : E → ℂ, Continuous L ∧ ∀ x, exp (L x) = f x := by
  have : LocallyPathConnectedSpace E := ChartedSpace.locallyPathConnectedSpace ℂ E
  obtain ⟨x₀⟩ : Nonempty E := inferInstance
  obtain ⟨L, ⟨-, hL⟩, -⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts ⟨f, hf⟩
    (exp_log (h0 x₀)) h0
  exact ⟨L, L.continuous, congrFun hL⟩

omit [RiemannSurface E] in
/-- An injective continuous function on a surface is an open embedding. -/
theorem isOpenEmbedding_of_injective {f : E → ℂ} (hf : Continuous f) (hi : Injective f) :
    IsOpenEmbedding f :=
  .of_continuous_injective_isOpenMap hf hi fun _ hU =>
    Brouwer.isOpen_image_of_injOn_of_charts (E := ℂ) (F := ℂ) rfl
      (fun x => ⟨chartAt ℂ x, mem_chart_source ℂ x⟩)
      (fun z => ⟨OpenPartialHomeomorph.refl ℂ, mem_univ z⟩) hU hf.continuousOn hi.injOn

/-- **The Riemann mapping theorem** for a simply connected surface with an injective holomorphic
function that omits a value: it is the upper half-plane. -/
theorem exists_range_eq_upperHalfPlane [SimplyConnectedSpace E] {g : E → ℂ}
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (hi : Injective g) (hne : range g ≠ univ) :
    ∃ b : E → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) b ∧ Injective b ∧ range b = {z | 0 < z.im} := by
  obtain ⟨a, ha⟩ := (ne_univ_iff_exists_notMem _).1 hne
  obtain ⟨x₀⟩ : Nonempty E := inferInstance
  -- a square root of the distance to an omitted value
  have hga : ∀ x, g x - a ≠ 0 := fun x h => ha ⟨x, sub_eq_zero.1 h⟩
  have hgad : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun x => g x - a := fun x =>
    (differentiableAt_id.sub_const a).mdifferentiableAt.comp x (hg x)
  obtain ⟨L, hLc, hL⟩ := exists_continuous_exp_eq hgad.continuous hga
  have hLd := mdifferentiable_of_exp_eq hgad hLc hL
  set s : E → ℂ := fun x => exp (L x / 2) with hs
  have hsd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) s := fun x =>
    (show DifferentiableAt ℂ (fun w => exp (w / 2)) (L x) by fun_prop).mdifferentiableAt.comp x
      (hLd x)
  have hs2 : ∀ x, s x * s x = g x - a := fun x => by rw [hs, ← exp_add, add_halves, hL]
  have hs0 : ∀ x, s x ≠ 0 := fun x => exp_ne_zero _
  have hsi : Injective s := fun x y h => hi (sub_left_injective (b := a) (by
    show g x - a = g y - a
    rw [← hs2, ← hs2, h]))
  have hsum : ∀ x y, s x + s y ≠ 0 := fun x y h => by
    have h1 : s x = -s y := eq_neg_of_add_eq_zero_left h
    have h2 : x = y := hi (sub_left_injective (b := a) (by
      show g x - a = g y - a
      rw [← hs2, ← hs2, h1]; ring))
    subst h2
    exact hs0 x (by linear_combination h / 2)
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1
    (isOpenEmbedding_of_injective hsd.continuous hsi).isOpen_range (s x₀) (mem_range_self x₀)
  have hfar : ∀ x, ρ ≤ ‖s x + s x₀‖ := fun x => by
    by_contra! h
    obtain ⟨y, hy⟩ := hball (show -s x ∈ ball (s x₀) ρ by
      rwa [mem_ball_iff_norm, ← norm_neg, neg_sub', neg_neg, sub_neg_eq_add])
    exact hsum y x (by rw [hy, neg_add_cancel])
  -- a bounded injection
  set b₁ : E → ℂ := fun x => (s x + s x₀)⁻¹ with hb₁
  have hb₁d : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) b₁ := fun x =>
    (show DifferentiableAt ℂ (fun w => (w + s x₀)⁻¹) (s x) from
      (differentiableAt_id.add_const (s x₀)).inv (hsum x x₀)).mdifferentiableAt.comp x (hsd x)
  have hb₁i : Injective b₁ := fun x y h => hsi (add_left_injective _ (inv_injective h))
  have hb₁o := isOpenEmbedding_of_injective hb₁d.continuous hb₁i
  obtain ⟨f, k, hf, hfm, hk, hkm, hinv⟩ := Port.exists_invOn_ball_of_hasLogOn hb₁o.isOpen_range
    (isConnected_range hb₁d.continuous) (isBounded_iff_forall_norm_le.2 ⟨ρ⁻¹, by
      rintro _ ⟨x, rfl⟩
      rw [hb₁, norm_inv]
      exact inv_anti₀ hρ (hfar x)⟩) fun u hu hu0 => by
        obtain ⟨Λ, hΛ, he⟩ := exists_continuous_exp_eq (f := u ∘ b₁)
          (hu.continuousOn.comp_continuous hb₁d.continuous mem_range_self)
          fun x => hu0 _ (mem_range_self x)
        refine ⟨Λ ∘ invFun b₁, ?_, ?_⟩
        · rintro _ ⟨x, rfl⟩
          refine ContinuousAt.continuousWithinAt ?_
          rw [ContinuousAt, ← hb₁o.map_nhds_eq, tendsto_map'_iff]
          simp only [comp_def, leftInverse_invFun hb₁i _]
          exact hΛ.tendsto x
        · rintro _ ⟨x, rfl⟩
          rw [comp_apply, leftInverse_invFun hb₁i, he, comp_apply]
  have hmem : ∀ x, k (b₁ x) ∈ ball (0 : ℂ) 1 := fun x => hkm (mem_range_self x)
  have hcd : ∀ u ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ Kleinian.Uniformisation.cayleyPoint u :=
    fun u hu => by
      have := Kleinian.Uniformisation.one_sub_ne_zero_of_norm_lt_one (mem_ball_zero_iff.1 hu)
      unfold Kleinian.Uniformisation.cayleyPoint
      fun_prop (disch := assumption)
  refine ⟨fun x => Kleinian.Uniformisation.cayleyPoint (k (b₁ x)), fun x => ?_, fun x y h => ?_, ?_⟩
  · exact (hcd _ (hmem x)).mdifferentiableAt.comp x
      ((hk.differentiableAt (hb₁o.isOpen_range.mem_nhds (mem_range_self x))).mdifferentiableAt.comp
        x (hb₁d x))
  · have h1 := congrArg Kleinian.Uniformisation.cayleyCoord h
    simp only [Kleinian.Uniformisation.cayleyCoord_cayleyPoint (mem_ball_zero_iff.1 (hmem _))] at h1
    exact hb₁i (hinv.2.injOn (mem_range_self x) (mem_range_self y) h1)
  · refine Subset.antisymm (range_subset_iff.2 fun x =>
      Kleinian.Uniformisation.im_cayleyPoint_pos (mem_ball_zero_iff.1 (hmem x))) fun z hz => ?_
    have hu := mem_ball_zero_iff.2 (Kleinian.Uniformisation.norm_cayleyCoord_lt_one hz)
    obtain ⟨x, hx⟩ := hfm hu
    exact ⟨x, by
      show Kleinian.Uniformisation.cayleyPoint (k (b₁ x)) = z
      rw [hx, hinv.1 hu, Kleinian.Uniformisation.cayleyPoint_cayleyCoord hz]⟩

end StatementNotions.OpenModuli

end
