/-
Stable curves as complex curves with nodes.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Construct
import Canon.Lemmas.StableMappingClass.Moduli.NodalSpace.Charts
import Canon.Lemmas.StableMappingClass.Moduli.NodalSpace.Nodes

/-!
# Stable curves as complex curves with nodes

A stable curve, given by its normalisation and the pairs of branches at its nodes, presents a
compact complex curve with nodes: the normalisation is mapped holomorphically onto that curve, and
only the two branches of each node have the same image.  Two stable curves have the same class in
the moduli space exactly when the curves that they present are isomorphic.

## Main definition

* `StableMappingClass.NodalSpace.IsPresentation`.

## Main results

* `StableMappingClass.NodalSpace.exists_isPresentation_glued`: every stable curve presents its
  nodal curve.
* `StableMappingClass.NodalSpace.mk_eq_mk_iff_exists_structomorph`: the classes of stable curves are
  the isomorphism classes of curves with nodes and marked points.
-/

open Filter Function Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.NodalSpace

section Normalisation

variable {X S : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace S] {ν : X → S} {c : OpenPartialHomeomorph S Node} {i : Bool} {x : X}

/-- A coordinate on an axis is holomorphic. -/
theorem IsAxialAt.analyticAt (h : IsAxialAt ν c i x) :
    AnalyticAt ℂ (fun z => (c (ν ((chartAt ℂ x).symm z)) : ℂ × ℂ)) (chartAt ℂ x x) := by
  obtain ⟨φ, hφ, hx, h⟩ := h
  have hx' : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  have h1 : Tendsto (chartAt ℂ x).symm (𝓝 (chartAt ℂ x x)) (𝓝 x) := by
    simpa only [ContinuousAt, (chartAt ℂ x).left_inv hx'] using
      (chartAt ℂ x).continuousAt_symm ((chartAt ℂ x).map_source hx')
  refine (AnalyticAt.comp (g := fun z => (axis i z : ℂ × ℂ))
    (f := fun z => φ ((chartAt ℂ x).symm z)) (analyticAt_axis i _)
    (analyticAt_transition (IsManifold.chart_mem_maximalAtlas x) hφ hx' hx)).congr ?_
  filter_upwards [h1.eventually h] with z hz
  rw [comp_apply, hz]

omit [RiemannSurface X] in
/-- A coordinate on an axis, read on another Riemann surface. -/
theorem IsAxialAt.comp {X' : Type*} [TopologicalSpace X'] [ChartedSpace ℂ X'] [RiemannSurface X']
    {f : X' → X} {x : X'} (h : IsAxialAt ν c i (f x)) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hi : Injective f) : IsAxialAt (fun y => ν (f y)) c i x := by
  obtain ⟨φ, hφ, hx, h⟩ := h
  obtain ⟨ψ, hψ, hs, -, hval⟩ := Moduli.Necks.exists_chart_of_injOn (u := fun y => φ (f y))
    (φ.open_source.preimage hf.continuous) (((contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn
      (by simp)).comp hf.mdifferentiableOn fun _ h => h)
    (fun y hy z hz hyz => hi (φ.injOn hy hz hyz)) ⟨x, hx⟩
  exact ⟨ψ, hψ, hs ▸ hx, by
    filter_upwards [hf.continuous.continuousAt.eventually h] with y hy
    rw [hy, hval]⟩

variable [ChartedSpace Node S]

/-- **Curves with nodes that identify the same points of biholomorphic Riemann surfaces are
isomorphic.** -/
theorem IsNormalisation.exists_structomorph {X' S' : Type*} [TopologicalSpace X']
    [ChartedSpace ℂ X'] [RiemannSurface X'] [TopologicalSpace S'] [ChartedSpace Node S']
    {ν' : X' → S'}
    (hν : IsNormalisation ν) (hν' : IsNormalisation ν') (e : RiemannSurface.Biholomorph X X')
    (h : ∀ x y, ν x = ν y ↔ ν' (e.toEquiv x) = ν' (e.toEquiv y)) :
    ∃ f : Structomorph nodeGroupoid S S', ∀ x, f.toHomeomorph (ν x) = ν' (e.toEquiv x) := by
  have he : Continuous fun x => ν' (e.toEquiv x) :=
    hν'.continuous.comp e.mdifferentiable_toFun.continuous
  have he' : Continuous fun x => ν (e.toEquiv.symm x) :=
    hν.continuous.comp e.mdifferentiable_invFun.continuous
  have hq := hν.isClosedMap.isQuotientMap hν.continuous hν.surjective
  have hq' := hν'.isClosedMap.isQuotientMap hν'.continuous hν'.surjective
  let f : S → S' := fun s => ν' (e.toEquiv (surjInv hν.surjective s))
  let f' : S' → S := fun s => ν (e.toEquiv.symm (surjInv hν'.surjective s))
  have hf : ∀ x, f (ν x) = ν' (e.toEquiv x) := fun x =>
    (h _ _).1 (surjInv_eq hν.surjective (ν x))
  have hf' : ∀ x, f' (ν' x) = ν (e.toEquiv.symm x) := fun x => (h _ _).2 (by
    rw [e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply, surjInv_eq hν'.surjective])
  let F : S ≃ₜ S' :=
    { toFun := f
      invFun := f'
      left_inv := fun s => by
        obtain ⟨x, rfl⟩ := hν.surjective s
        rw [hf, hf', e.toEquiv.symm_apply_apply]
      right_inv := fun s => by
        obtain ⟨x, rfl⟩ := hν'.surjective s
        rw [hf', hf, e.toEquiv.apply_symm_apply]
      continuous_toFun := hq.continuous_iff.2 (he.congr fun x => (hf x).symm)
      continuous_invFun := hq'.continuous_iff.2 (he'.congr fun x => (hf' x).symm) }
  refine ⟨⟨F, fun c c' hc hc' => ?_⟩, hf⟩
  refine symm_trans_mem_nodeGroupoid (ν := ν) hν.continuous hν.isClosedMap hν.surjective
    (hν.isAxialAt c hc) fun x hx => ?_
  have hx' : ν' (e.toEquiv x) ∈ c'.source := by simpa [F, hf] using hx
  obtain ⟨i, hi⟩ := hν'.isAxialAt c' hc' _ hx'
  obtain ⟨φ, hφ, hxφ, h1⟩ := hi.comp e.mdifferentiable_toFun e.toEquiv.injective
  exact ⟨i, φ, hφ, hxφ, h1.mono fun y hy => by simpa [F, hf] using hy⟩

end Normalisation

variable {g n : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace Node S]

/-- The stable curve `C` **presents** the complex curve with nodes `S` with the marked points `p`:
its normalisation is mapped holomorphically onto `S`, the marked points of `C` go to those of `S`,
and two points have the same image only if they are the two branches of a node. -/
structure IsPresentation (C : StableNodalCurve g n) (p : Fin n → S) (ν : C.carrier → S) : Prop where
  continuous : Continuous ν
  surjective : Surjective ν
  analyticAt : ∀ c ∈ atlas Node S, ∀ x, ν x ∈ c.source →
    AnalyticAt ℂ (fun z => (c (ν ((chartAt ℂ x).symm z)) : ℂ × ℂ)) (chartAt ℂ x x)
  eq_iff : ∀ x y, ν x = ν y ↔ C.toGlued x = C.toGlued y
  mark : ∀ k, ν (C.mark k) = p k

variable {C D : StableNodalCurve g n} {p : Fin n → S} {ν : C.carrier → S}

/-- The node pairs are the pairs of different points with the same image. -/
theorem IsPresentation.mem_nodePairs_iff (h : IsPresentation C p ν) {x y : C.carrier} :
    s(x, y) ∈ C.nodePairs ↔ x ≠ y ∧ ν x = ν y := by
  rw [h.eq_iff, Moduli.toGlued_eq_iff]
  exact ⟨fun hxy => ⟨fun h => Moduli.not_isDiag_of_mem_nodePairs hxy (Sym2.mk_isDiag_iff.2 h),
    Or.inr hxy⟩, fun hxy => hxy.2.resolve_left hxy.1⟩

/-- **The normalisation of a stable curve is the normalisation of the curve with nodes that it
presents.** -/
theorem IsPresentation.isNormalisation [T2Space S] (h : IsPresentation C p ν) :
    IsNormalisation ν := by
  have := C.compactSpace
  exact isNormalisation_of_finite h.continuous h.continuous.isClosedMap h.surjective h.analyticAt
    (Moduli.finite_branchSet C) fun x y hxy hne => Moduli.mem_branchSet_iff.2
      ⟨_, h.mem_nodePairs_iff.2 ⟨hne, hxy⟩, Sym2.mem_mk_left _ _⟩

variable (C) in
/-- **Every stable curve presents its nodal curve**, which is a complex curve with nodes. -/
theorem exists_isPresentation_glued : ∃ (_ : ChartedSpace Node C.Glued)
    (_ : HasGroupoid C.Glued nodeGroupoid),
      IsPresentation C (fun k => C.toGlued (C.mark k)) C.toGlued :=
  ⟨gluedChartedSpace C, hasGroupoid_glued C, @IsPresentation.mk _ _ _ _ (gluedChartedSpace C) _ _ _
    (Moduli.continuous_toGlued C) (Moduli.surjective_toGlued C)
    (fun _ hc x hx => (hc x hx).choose_spec.analyticAt) (fun _ _ => Iff.rfl) fun _ => rfl⟩

/-- **Two stable curves have the same class exactly when the curves that they present are
isomorphic**, by an isomorphism that respects the marked points. -/
theorem mk_eq_mk_iff_exists_structomorph [T2Space S] {S' : Type*} [TopologicalSpace S'] [T2Space S']
    [ChartedSpace Node S'] {p' : Fin n → S'} {ν' : D.carrier → S'} (h : IsPresentation C p ν)
    (h' : IsPresentation D p' ν') : StableNodalCurve.Moduli.mk C = StableNodalCurve.Moduli.mk D ↔
      ∃ f : Structomorph nodeGroupoid S S', ∀ k, f.toHomeomorph (p k) = p' k := by
  rw [Moduli.mk_eq_mk_iff]
  constructor
  · rintro ⟨e, he, hm⟩
    obtain ⟨f, hf⟩ := h.isNormalisation.exists_structomorph h'.isNormalisation e fun x y => by
      by_cases hxy : x = y
      · simp [hxy]
      · have h1 := h.mem_nodePairs_iff (x := x) (y := y)
        rw [← (Sym2.map.injective e.toEquiv.injective).mem_set_image, he, Sym2.map_mk,
          h'.mem_nodePairs_iff, e.toEquiv.injective.ne_iff] at h1
        simpa [hxy] using h1.symm
    exact ⟨f, fun k => by rw [← h.mark, hf, ← hm, h'.mark]⟩
  · rintro ⟨f, hf⟩
    obtain ⟨e, he⟩ := (h.isNormalisation.structomorph_comp f).exists_biholomorph h'.isNormalisation
    refine ⟨e, ?_, fun k => ?_⟩
    · ext z
      induction z with | _ x y
      obtain ⟨x, rfl⟩ := e.toEquiv.surjective x
      obtain ⟨y, rfl⟩ := e.toEquiv.surjective y
      rw [← Sym2.map_mk, (Sym2.map.injective e.toEquiv.injective).mem_set_image, Sym2.map_mk,
        h.mem_nodePairs_iff, h'.mem_nodePairs_iff, he, he, f.toHomeomorph.injective.eq_iff,
        e.toEquiv.injective.ne_iff]
    · refine Moduli.eq_of_toGlued_eq (Moduli.mark_notMem_branchSet D k) ((h'.eq_iff _ _).1 ?_)
      rw [h'.mark, he, h.mark, hf]

end StableMappingClass.NodalSpace
