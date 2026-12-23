/-
The complex structure that a transverse pair of measured foliations induces.
-/
import Canon.Surface.MeasuredFoliationPair
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The complex structure of a pair of foliations

The natural coordinates of a transverse pair of measured foliations are charts of exactly one
complex structure on the surface with its marked points.  Away from the singular points they are
holomorphic functions of each other, and a coordinate `h` centred at a point with `p` prongs is a
holomorphic function of them, as `(e - a) ^ 2 = h ^ p`.  At the singular points themselves the
changes of coordinates are continuous, so they are holomorphic there too.
-/

open Set Filter
open scoped Topology Manifold ContDiff

namespace Surface.TransverseMeasuredFoliations

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}

/-- A change of coordinates is holomorphic at a point near which the new coordinate, put into a
function with a non-zero derivative there, is a holomorphic function of the old one. -/
theorem differentiableAt_change {c d : OpenPartialHomeomorph Sbar ℂ} {y : Sbar} (hc : y ∈ c.source)
    (hd : y ∈ d.source) {f k : ℂ → ℂ} {f' : ℂ} (hf : HasStrictDerivAt f f' (d y)) (hf' : f' ≠ 0)
    (hk : DifferentiableAt ℂ k (c y)) (h : ∀ᶠ w in 𝓝 y, f (d w) = k (c w)) :
    DifferentiableAt ℂ (d ∘ c.symm) (c y) := by
  have h₁ : ∀ᶠ z in 𝓝 (c y), f (d (c.symm z)) = k z := by
    filter_upwards [(c.tendsto_symm hc).eventually h, c.eventually_right_inverse' hc] with z hz hz'
    rw [hz, hz']
  have h₂ : ∀ᶠ z in 𝓝 (c y), hf.localInverse f f' (d y) hf' (f (d (c.symm z))) = d (c.symm z) :=
    ((d.continuousAt hd).tendsto.comp (c.tendsto_symm hc)).eventually
      (hf.hasStrictFDerivAt_equiv hf').eventually_left_inverse
  have h₃ : DifferentiableAt ℂ (hf.localInverse f f' (d y) hf' ∘ k) (c y) :=
    DifferentiableAt.comp _
      (h.self_of_nhds ▸ (hf.to_localInverse hf').hasDerivAt.differentiableAt) hk
  refine h₃.congr_of_eventuallyEq ?_
  filter_upwards [h₁, h₂] with z hz hz'
  show d (c.symm z) = hf.localInverse f f' (d y) hf' (k z)
  rw [← hz, hz']

variable (F : TransverseMeasuredFoliations ι)

/-- A natural coordinate, as a coordinate of the surface with its marked points. -/
noncomputable abbrev lift (e : OpenPartialHomeomorph S ℂ) : OpenPartialHomeomorph Sbar ℂ :=
  e.lift_openEmbedding F.isOpenEmbedding

/-- The coordinate `c` of the surface with its marked points and the natural coordinates are
holomorphic functions of each other. -/
def IsHolomorphic (c : OpenPartialHomeomorph Sbar ℂ) : Prop :=
  ∀ e ∈ F.charts, ∀ y ∈ (F.lift e).source ∩ c.source,
    DifferentiableAt ℂ (c ∘ (F.lift e).symm) (F.lift e y) ∧
      DifferentiableAt ℂ (F.lift e ∘ c.symm) (c y)

/-- What holds near a point of the surface holds near its image. -/
theorem eventually_image (hι : Topology.IsOpenEmbedding ι) {x : S} {P : Sbar → Prop}
    (h : ∀ᶠ w in 𝓝 x, P (ι w)) : ∀ᶠ y in 𝓝 (ι x), P y :=
  hι.map_nhds_eq x ▸ h

variable {F}

/-- Natural coordinates are holomorphic functions of each other. -/
theorem isHolomorphic_lift {e : OpenPartialHomeomorph S ℂ} (he : e ∈ F.charts) :
    F.IsHolomorphic (F.lift e) := by
  have key : ∀ e ∈ F.charts, ∀ e' ∈ F.charts, ∀ y ∈ (F.lift e).source ∩ (F.lift e').source,
      DifferentiableAt ℂ (F.lift e' ∘ (F.lift e).symm) (F.lift e y) := by
    rintro e he e' he' _ ⟨⟨x, hx, rfl⟩, x', hx', hxx⟩
    obtain rfl := F.isOpenEmbedding.injective hxx
    obtain ⟨σ, c, h⟩ := F.compatible e he e' he' x' ⟨hx, hx'⟩
    refine differentiableAt_change (f := id) (k := fun z => ((σ : ℤ) : ℂ) * z + c)
      (mem_image_of_mem _ hx) (mem_image_of_mem _ hx') (hasStrictDerivAt_id _) one_ne_zero
      ((differentiableAt_id.const_mul _).add_const _) (eventually_image F.isOpenEmbedding ?_)
    filter_upwards [h] with w hw
    rwa [OpenPartialHomeomorph.lift_openEmbedding_apply,
      OpenPartialHomeomorph.lift_openEmbedding_apply]
  exact fun e' he' y hy => ⟨key e' he' e he y hy, key e he e' he' y hy.symm⟩

/-- A coordinate `h` centred at a singular or marked point with `(e - a) ^ 2 = h ^ p` for the
natural coordinates is holomorphic. -/
theorem isHolomorphic_prong {q : Sbar} {p : ℕ} {h : OpenPartialHomeomorph Sbar ℂ}
    (hq : q ∈ ι '' F.singular ∪ (range ι)ᶜ) (hp : 1 ≤ p) (hs : q ∈ h.source) (h0 : h q = 0)
    (H : ∀ e ∈ F.charts, ∀ x ∈ e.source, ι x ∈ h.source →
      ∃ a : ℂ, ∀ᶠ w in 𝓝 x, (e w - a) ^ 2 = h (ι w) ^ p) : F.IsHolomorphic h := by
  rintro e he _ ⟨⟨x, hx, rfl⟩, hxh⟩
  obtain ⟨a, ha⟩ := H e he x hx hxh
  have hne : h (ι x) ≠ 0 := fun h' => by
    have hqx : ι x = q := h.injOn hxh hs (h'.trans h0.symm)
    rcases hq with ⟨x', hx', hxq⟩ | hq
    · obtain rfl := F.isOpenEmbedding.injective (hqx.trans hxq.symm)
      exact disjoint_left.1 (F.disjoint_singular e he) hx hx'
    · exact hq ⟨x, hqx⟩
  have hev : ∀ᶠ y in 𝓝 (ι x), (F.lift e y - a) ^ 2 = h y ^ p := by
    refine eventually_image F.isOpenEmbedding ?_
    filter_upwards [ha] with w hw
    rwa [OpenPartialHomeomorph.lift_openEmbedding_apply]
  have hne' : F.lift e (ι x) - a ≠ 0 := fun h' => by
    have := hev.self_of_nhds
    rw [h', zero_pow two_ne_zero] at this
    exact hne (pow_eq_zero_iff (by omega)|>.1 this.symm)
  constructor
  · refine differentiableAt_change (f := fun u => u ^ p) (k := fun z => (z - a) ^ 2)
      (mem_image_of_mem _ hx) hxh (hasStrictDerivAt_pow p _) ?_ (by fun_prop)
      (hev.mono fun y hy => hy.symm)
    exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (pow_ne_zero _ hne)
  · refine differentiableAt_change (f := fun u => (u - a) ^ 2) (k := fun z => z ^ p) hxh
      (mem_image_of_mem _ hx)
      (HasStrictDerivAt.fun_pow ((hasStrictDerivAt_id _).sub_const a) 2) ?_ (by fun_prop) hev
    simpa using hne'

/-- Every point has a holomorphic coordinate. -/
theorem exists_isHolomorphic (F : TransverseMeasuredFoliations ι) (y : Sbar) :
    ∃ c : OpenPartialHomeomorph Sbar ℂ, F.IsHolomorphic c ∧ y ∈ c.source := by
  by_cases hy : y ∈ ι '' F.singular ∪ (range ι)ᶜ
  · obtain ⟨p, h, hp, -, hs, h0, H⟩ := F.prongs y hy
    exact ⟨h, isHolomorphic_prong hy hp hs h0 H, hs⟩
  · obtain ⟨x, rfl⟩ : y ∈ range ι := not_not.1 fun h => hy (Or.inr h)
    obtain ⟨e, he, hx⟩ := F.exists_chart x fun h => hy (Or.inl (mem_image_of_mem _ h))
    exact ⟨_, isHolomorphic_lift he, mem_image_of_mem _ hx⟩

/-- Two holomorphic coordinates are holomorphic functions of each other, also at the singular and
the marked points. -/
theorem IsHolomorphic.differentiableOn {c d : OpenPartialHomeomorph Sbar ℂ} (hc : F.IsHolomorphic c)
    (hd : F.IsHolomorphic d) : DifferentiableOn ℂ (d ∘ c.symm) (c.symm ≫ₕ d).source := by
  have := F.t2Space
  have key : ∀ y ∈ c.source ∩ d.source, y ∉ ι '' F.singular ∪ (range ι)ᶜ →
      DifferentiableAt ℂ (d ∘ c.symm) (c y) := by
    intro y ⟨hyc, hyd⟩ hy
    obtain ⟨x, rfl⟩ : y ∈ range ι := not_not.1 fun h => hy (Or.inr h)
    obtain ⟨e, he, hx⟩ := F.exists_chart x fun h => hy (Or.inl (mem_image_of_mem _ h))
    have hxe : ι x ∈ (F.lift e).source := mem_image_of_mem _ hx
    have h₁ := (hc e he (ι x) ⟨hxe, hyc⟩).2
    have h₂ := (hd e he (ι x) ⟨hxe, hyd⟩).1
    have hval : (F.lift e ∘ c.symm) (c (ι x)) = F.lift e (ι x) := congrArg _ (c.left_inv hyc)
    refine (DifferentiableAt.comp (c (ι x)) (hval ▸ h₂) h₁).congr_of_eventuallyEq ?_
    filter_upwards [(c.tendsto_symm hyc).eventually ((F.lift e).eventually_left_inverse hxe)]
      with z hz
    exact (congrArg d hz).symm
  intro z hz
  have hzt : z ∈ c.target := hz.1
  have hzd : c.symm z ∈ d.source := hz.2
  have hfin : (ι '' F.singular ∪ (range ι)ᶜ).Finite :=
    (F.finite_singular.image ι).union F.finite_punctures
  let U : Set Sbar := (c.source ∩ d.source) ∩ ((ι '' F.singular ∪ (range ι)ᶜ) \ {c.symm z})ᶜ
  have hU : U ∈ 𝓝 (c.symm z) :=
    ((c.open_source.inter d.open_source).inter (hfin.subset sdiff_subset).isClosed.isOpen_compl
      ).mem_nhds ⟨⟨c.map_target hzt, hzd⟩, fun h => h.2 rfl⟩
  have hV : c.target ∩ c.symm ⁻¹' U ∈ 𝓝 z :=
    inter_mem (c.open_target.mem_nhds hzt) (c.continuousAt_symm hzt hU)
  have hcont : ContinuousAt (d ∘ c.symm) z :=
    ContinuousAt.comp (d.continuousAt hzd) (c.continuousAt_symm hzt)
  have hdiff := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hV).1
    ⟨fun w ⟨⟨hwt, hwU⟩, hwz⟩ => ?_, hcont⟩
  · exact (hdiff.differentiableAt hV).differentiableWithinAt
  · have := key (c.symm w) hwU.1 fun h => hwU.2 ⟨h, fun h' => hwz (c.symm.injOn hwt hzt h')⟩
    rw [c.right_inv hwt] at this
    exact this.differentiableWithinAt

/-- The changes of charts of a complex structure are the holomorphic ones. -/
theorem mem_contDiffGroupoid_iff {f : OpenPartialHomeomorph ℂ ℂ} :
    f ∈ contDiffGroupoid ω 𝓘(ℂ) ↔
      DifferentiableOn ℂ f f.source ∧ DifferentiableOn ℂ f.symm f.target := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  have key : ∀ {g : ℂ → ℂ} {s : Set ℂ}, IsOpen s → (ContDiffOn ℂ ω g s ↔ DifferentiableOn ℂ g s) :=
    fun hs => ⟨fun h => h.differentiableOn (by simp), fun h => h.contDiffOn hs⟩
  simp [contDiffPregroupoid, key f.open_source, key f.open_target]

/-- In a complex structure with the natural coordinates among its charts, the charts are the
holomorphic coordinates. -/
theorem mem_maximalAtlas_iff [ChartedSpace ℂ Sbar] [IsManifold 𝓘(ℂ) ω Sbar]
    (hF : ∀ e ∈ F.charts, F.lift e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Sbar)
    {c : OpenPartialHomeomorph Sbar ℂ} :
    c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Sbar ↔ F.IsHolomorphic c := by
  have change : ∀ {c d : OpenPartialHomeomorph Sbar ℂ}, c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Sbar →
      d ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Sbar → ∀ y ∈ c.source ∩ d.source,
        DifferentiableAt ℂ (d ∘ c.symm) (c y) := fun {c d} hc hd y hy =>
    (mem_contDiffGroupoid_iff.1 (IsManifold.compatible_of_mem_maximalAtlas hc hd)).1.differentiableAt
      ((c.symm ≫ₕ d).open_source.mem_nhds ⟨c.map_source hy.1, by simpa [c.left_inv hy.1] using hy.2⟩)
  have holo : ∀ {c}, c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Sbar → F.IsHolomorphic c :=
    fun hc e he y hy => ⟨change (hF e he) hc y hy, change hc (hF e he) y hy.symm⟩
  refine ⟨holo, fun hc => _root_.mem_maximalAtlas_iff.2 fun d hd => ?_⟩
  have hd' := holo (IsManifold.subset_maximalAtlas (I := 𝓘(ℂ)) (n := ω) hd)
  exact ⟨mem_contDiffGroupoid_iff.2 ⟨hc.differentiableOn hd', hd'.differentiableOn hc⟩,
    mem_contDiffGroupoid_iff.2 ⟨hd'.differentiableOn hc, hc.differentiableOn hd'⟩⟩

/-- **The pair induces exactly one complex structure** on the surface with its marked points: the
one of which the natural coordinates are charts. -/
theorem existsUnique_complexStructure (F : TransverseMeasuredFoliations ι) :
    ∃! A : Set (OpenPartialHomeomorph Sbar ℂ),
      (∃ _ : ChartedSpace ℂ Sbar, IsManifold 𝓘(ℂ) ω Sbar ∧
        IsManifold.maximalAtlas 𝓘(ℂ) ω Sbar = A) ∧
      ∀ e ∈ F.charts, e.lift_openEmbedding F.isOpenEmbedding ∈ A := by
  choose c hc hy using F.exists_isHolomorphic
  refine ⟨{c | F.IsHolomorphic c}, ⟨⟨⟨{c | F.IsHolomorphic c}, c, hy, hc⟩, ?_⟩,
    fun e he => isHolomorphic_lift he⟩, ?_⟩
  · let _ : ChartedSpace ℂ Sbar := ⟨{c | F.IsHolomorphic c}, c, hy, hc⟩
    have hM : IsManifold 𝓘(ℂ) ω Sbar := isManifold_of_contDiffOn _ _ _ fun c d hc hd => by
      simpa using (hc.differentiableOn hd).contDiffOn (n := ω) (c.symm ≫ₕ d).open_source
    have hF : ∀ e ∈ F.charts, F.lift e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Sbar := fun e he =>
      IsManifold.subset_maximalAtlas (show F.lift e ∈ atlas ℂ Sbar from isHolomorphic_lift he)
    exact ⟨hM, Set.ext fun d => mem_maximalAtlas_iff hF⟩
  · rintro _ ⟨⟨_, hM, rfl⟩, hF⟩
    exact Set.ext fun d => mem_maximalAtlas_iff hF

end Surface.TransverseMeasuredFoliations
