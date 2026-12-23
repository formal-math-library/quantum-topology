/-
Gluing stable curves as complex curves with nodes.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Gluing
import Canon.Lemmas.StableMappingClass.Moduli.NodalSpace.Presentation

/-!
# The glued curve is a quotient

A stable curve is the gluing of others along pairs of marked points exactly when the complex curve
with nodes that it presents is the disjoint union of the ones that they present, with these pairs of
marked points identified.

## Main definition

* `StableMappingClass.NodalSpace.IsHolomorphicMap`: holomorphic maps of complex curves with nodes.

## Main result

* `StableMappingClass.NodalSpace.isGluing_iff`.
-/

open Filter Function Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.NodalSpace

attribute [local instance] Moduli.sigmaChartedSpace Moduli.riemannSurface_sigma

section Holomorphic

variable {T S : Type*} [TopologicalSpace T] [ChartedSpace Node T] [TopologicalSpace S]
  [ChartedSpace Node S]

/-- A map of complex curves with nodes is **holomorphic** if it is so in the charts. -/
structure IsHolomorphicMap (F : T → S) : Prop where
  continuous : Continuous F
  isHolomorphicAt : ∀ c ∈ atlas Node T, ∀ c' ∈ atlas Node S, ∀ r ∈ c.source, F r ∈ c'.source →
    IsHolomorphicAt (fun p => c' (F (c.symm p))) (c r)

/-- A holomorphic map, composed with a holomorphic map of a Riemann surface. -/
theorem IsHolomorphicMap.analyticAt {F : T → S} (hF : IsHolomorphicMap F) {X : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] {ν : X → T} {x : X} (hν : ContinuousAt ν x)
    (h : AnalyticAt ℂ (fun z => (chartAt Node (ν x) (ν ((chartAt ℂ x).symm z)) : ℂ × ℂ))
      (chartAt ℂ x x)) {c : OpenPartialHomeomorph S Node} (hc : c ∈ atlas Node S)
    (hx : F (ν x) ∈ c.source) :
    AnalyticAt ℂ (fun z => (c (F (ν ((chartAt ℂ x).symm z))) : ℂ × ℂ)) (chartAt ℂ x x) := by
  let φ := chartAt ℂ x
  let d := chartAt Node (ν x)
  have hxφ : x ∈ φ.source := mem_chart_source ℂ x
  have hd : ν x ∈ d.source := mem_chart_source Node _
  obtain ⟨G, hG, hGF⟩ := hF.isHolomorphicAt d (chart_mem_atlas Node _) c hc _ hd hx
  have h1 : Tendsto φ.symm (𝓝 (φ x)) (𝓝 x) := by
    simpa only [ContinuousAt, φ.left_inv hxφ] using φ.continuousAt_symm (φ.map_source hxφ)
  have h2 : Tendsto (fun z => ν (φ.symm z)) (𝓝 (φ x)) (𝓝 (ν x)) := hν.tendsto.comp h1
  refine (AnalyticAt.comp (g := G) (f := fun z => (d (ν (φ.symm z)) : ℂ × ℂ))
    (by rwa [φ.left_inv hxφ]) h).congr ?_
  filter_upwards [h2.eventually ((d.continuousAt hd).eventually hGF),
    h2.eventually (d.open_source.mem_nhds hd)] with z h3 h4
  rw [comp_apply, ← h3, d.left_inv h4]

/-- A map that is covered by an injective holomorphic map of the normalisations is holomorphic. -/
theorem isHolomorphicMap_of_injective {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {μ : X → T}
    {ν : Y → S} (hμ : IsNormalisation μ) (hν : IsNormalisation ν) {i : X → Y}
    (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i) (hinj : Injective i) {F : T → S}
    (hF : ∀ x, F (μ x) = ν (i x)) : IsHolomorphicMap F where
  continuous := (hμ.isClosedMap.isQuotientMap hμ.continuous hμ.surjective).continuous_iff.2
    ((hν.continuous.comp hi.continuous).congr fun x => (hF x).symm)
  isHolomorphicAt c hc c' hc' r hr hr' := isHolomorphicAt_iff.2 fun j hj => by
    obtain ⟨x, rfl, hx⟩ := exists_isAxialAt hμ.isClosedMap hμ.surjective (hμ.isAxialAt c hc) hr hj
    obtain ⟨φ, hφ, hxφ, hφx, -, hs⟩ := hx.eventually_symm hμ.continuous.continuousAt hr
    obtain ⟨k, hk⟩ := hν.isAxialAt c' hc' (i x) (hF x ▸ hr')
    obtain ⟨ψ, hψ, hxψ, hψν⟩ := hk.comp hi hinj
    have h1 : Tendsto φ.symm (𝓝 (φ x)) (𝓝 x) := by
      simpa only [ContinuousAt, φ.left_inv hxφ] using φ.continuousAt_symm (φ.map_source hxφ)
    rw [← hφx]
    refine (AnalyticAt.comp (g := fun z => (axis k z : ℂ × ℂ)) (f := fun z => ψ (φ.symm z))
      (analyticAt_axis k _) (analyticAt_transition hφ hψ hxφ hxψ)).congr ?_
    filter_upwards [hs, h1.eventually hψν] with z h2 h3
    rw [comp_apply, h2, hF, h3]

end Holomorphic

variable {g n : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace Node S] [T2Space S]
  {C : StableNodalCurve g n} {p : Fin n → S} {ν : C.carrier → S} {ι : Type} {gs ns : ι → ℕ}
  {Cs : ∀ v, StableNodalCurve (gs v) (ns v)} {joins : Set (Sym2 (Σ v, Fin (ns v)))}
  {leg : Fin n → Σ v, Fin (ns v)} {T : ι → Type*} [∀ v, TopologicalSpace (T v)]
  [∀ v, ChartedSpace Node (T v)] [∀ v, T2Space (T v)] {q : ∀ v, Fin (ns v) → T v}
  {μ : ∀ v, (Cs v).carrier → T v}

/-- The marked point of a family of curves with nodes with a given label. -/
abbrev pointOf (q : ∀ v, Fin (ns v) → T v) (a : Σ v, Fin (ns v)) : Σ v, T v :=
  ⟨a.1, q a.1 a.2⟩

/-- **The glued curve is a quotient**: the stable curve `C` is the gluing of the curves `Cs v` along
`joins` exactly when the complex curve that it presents is the image of the disjoint union of the
ones that they present by a holomorphic map that identifies only the pairs of marked points in
`joins`, and its marked points are the images of the remaining ones. -/
theorem isGluing_iff [Finite ι] (h : IsPresentation C p ν)
    (hT : ∀ v, IsPresentation (Cs v) (q v) (μ v)) : C.IsGluing Cs joins leg ↔
      (∀ a, a ∈ range leg ∨ ∃ z ∈ joins, a ∈ z) ∧ (∀ z ∈ joins, ¬ z.IsDiag) ∧
        ∃ F : (Σ v, T v) → S, Surjective F ∧ (∀ v, IsHolomorphicMap fun r => F ⟨v, r⟩) ∧
          (∀ r s, F r = F s ↔ r = s ∨ s(r, s) ∈ Sym2.map (pointOf q) '' joins) ∧
            ∀ j, p j = F (pointOf q (leg j)) := by
  let π : (Σ v, (Cs v).carrier) → Σ v, T v := fun y => ⟨y.1, μ y.1 y.2⟩
  have hπ : Surjective π := fun ⟨v, r⟩ => by
    obtain ⟨x, rfl⟩ := (hT v).surjective r
    exact ⟨⟨v, x⟩, rfl⟩
  have hmark : ∀ y a, π y = pointOf q a ↔ y = Moduli.markOf Cs a := by
    rintro ⟨v, x⟩ ⟨w, k⟩
    constructor
    · intro h1
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h1
      exact Sigma.ext rfl (heq_of_eq (Moduli.eq_of_toGlued_eq (Moduli.mark_notMem_branchSet _ k)
        (((hT v).eq_iff _ _).1 (((hT v).mark k).trans (eq_of_heq h2).symm))).symm)
    · rintro ⟨⟩
      exact Sigma.ext rfl (heq_of_eq ((hT w).mark k))
  have hpair : ∀ y y', s(y, y') ∈ ⋃ v, Sym2.map (Sigma.mk v) '' (Cs v).nodePairs ↔
      y ≠ y' ∧ π y = π y' := by
    rintro ⟨v, x⟩ ⟨w, x'⟩
    rw [mem_iUnion]
    constructor
    · rintro ⟨u, z, hz, hzy⟩
      induction z with | _ a b
      obtain ⟨h1, h2⟩ := (hT u).mem_nodePairs_iff.1 hz
      rcases Sym2.eq_iff.1 hzy with ⟨⟨⟩, ⟨⟩⟩ | ⟨⟨⟩, ⟨⟩⟩
      exacts [⟨fun h => h1 (by simpa using h), Sigma.ext rfl (heq_of_eq h2)⟩,
        ⟨fun h => h1.symm (by simpa using h), Sigma.ext rfl (heq_of_eq h2.symm)⟩]
    · rintro ⟨h1, h2⟩
      obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 h2
      exact ⟨v, s(x, x'), (hT v).mem_nodePairs_iff.2 ⟨fun h => h1 (by rw [h]), eq_of_heq h3⟩, rfl⟩
  have hjoin : ∀ y y', s(π y, π y') ∈ Sym2.map (pointOf q) '' joins ↔
      s(y, y') ∈ Sym2.map (Moduli.markOf Cs) '' joins := by
    refine fun y y' => exists_congr fun z => and_congr_right fun _ => ?_
    induction z with | _ a b
    rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff, Sym2.eq_iff]
    simp only [eq_comm (a := pointOf q _), eq_comm (a := Moduli.markOf Cs _), hmark]
  have hmp : ∀ a, π (Moduli.markOf Cs a) = pointOf q a := fun a => (hmark _ a).2 rfl
  have hset : ∀ I : (Σ v, (Cs v).carrier) → C.carrier,
      (⋃ v, Sym2.map (fun x => I ⟨v, x⟩) '' (Cs v).nodePairs) ∪
        Sym2.map (fun a => I (Moduli.markOf Cs a)) '' joins =
      Sym2.map I '' ((⋃ v, Sym2.map (Sigma.mk v) '' (Cs v).nodePairs) ∪
        Sym2.map (Moduli.markOf Cs) '' joins) := fun I => by
    rw [image_union, image_iUnion]
    simp only [image_image, Sym2.map_map]
    rfl
  constructor
  · rintro ⟨hcov, i, hi, hb, hpairs, hleg⟩
    let I : (Σ v, (Cs v).carrier) → C.carrier := fun y => i y.1 y.2
    have hI : Injective I := hb.1
    have hnode := hpairs.trans (hset I)
    have key : ∀ y y', ν (I y) = ν (I y') ↔
        π y = π y' ∨ s(π y, π y') ∈ Sym2.map (pointOf q) '' joins := fun y y' => by
      rw [h.eq_iff, Moduli.toGlued_eq_iff, hI.eq_iff, hnode, ← Sym2.map_mk,
        (Sym2.map.injective hI).mem_set_image, mem_union, hpair, hjoin]
      by_cases hy : y = y'
      · simp [hy]
      · simp [hy]
    let F : (Σ v, T v) → S := fun r => ν (I (surjInv hπ r))
    have hF : ∀ y, F (π y) = ν (I y) := fun y => (key _ _).2 (Or.inl (surjInv_eq hπ _))
    refine ⟨hcov, fun z hz hzd => ?_, F, fun s => ?_, fun v => ?_, fun r s => ?_, fun j => ?_⟩
    · exact Moduli.not_isDiag_of_mem_nodePairs (hpairs.ge (Or.inr ⟨z, hz, rfl⟩)) (by
        induction z with | _ a b
        rw [Sym2.mk_isDiag_iff] at hzd
        simp [hzd])
    · obtain ⟨x, rfl⟩ := h.surjective s
      obtain ⟨y, rfl⟩ := hb.2 x
      exact ⟨π y, hF y⟩
    · exact isHolomorphicMap_of_injective (hT v).isNormalisation h.isNormalisation (hi v).1
        (hi v).2.injective fun x => hF ⟨v, x⟩
    · obtain ⟨y, rfl⟩ := hπ r
      obtain ⟨y', rfl⟩ := hπ s
      rw [hF, hF, key]
    · rw [← hmp, hF, ← h.mark, hleg]
  · rintro ⟨hcov, hd, F, hFs, hF, hFf, hFl⟩
    have := fun v => (Cs v).compactSpace
    have hNc : Continuous fun y => F (π y) :=
      continuous_sigma fun v => (hF v).continuous.comp (hT v).continuous
    have hN : IsNormalisation fun y => F (π y) := by
      refine isNormalisation_of_finite hNc hNc.isClosedMap (hFs.comp hπ) ?_
        (E := ⋃ v, Sigma.mk v '' ((Cs v).branchSet ∪ range (Cs v).mark))
        (finite_iUnion fun v => ((Moduli.finite_branchSet _).union (finite_range _)).image _) ?_
      · rintro c hc ⟨v, x⟩ hx
        have h1 := (hF v).analyticAt (hT v).continuous.continuousAt
          ((hT v).analyticAt _ (chart_mem_atlas Node _) x (mem_chart_source Node _)) hc hx
        rw [Moduli.chartAt_sigmaMk_apply]
        exact h1
      · intro y y' hy hne
        rw [mem_iUnion]
        rcases (hFf _ _).1 hy with h1 | h1
        · obtain ⟨v, z, hz, hzy⟩ := mem_iUnion.1 ((hpair y y').2 ⟨hne, h1⟩)
          obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.1 (hzy ▸ Sym2.mem_mk_left y y')
          exact ⟨v, x, Or.inl (Moduli.mem_branchSet_iff.2 ⟨z, hz, hx⟩), rfl⟩
        · obtain ⟨z, -, hzy⟩ := (hjoin y y').1 h1
          obtain ⟨a, -, rfl⟩ := Sym2.mem_map.1 (hzy ▸ Sym2.mem_mk_left y y')
          exact ⟨a.1, _, Or.inr ⟨a.2, rfl⟩, rfl⟩
    obtain ⟨e, he⟩ := hN.exists_biholomorph h.isNormalisation
    refine ⟨hcov, fun v x => e.toEquiv ⟨v, x⟩, fun v => ⟨e.mdifferentiable_toFun.comp
      (Moduli.mdifferentiable_sigmaMk v), (Moduli.biholHomeomorph e).isOpenEmbedding.comp .sigmaMk⟩,
      e.toEquiv.bijective, ?_, fun j => ?_⟩
    · refine Eq.trans ?_ (hset e.toEquiv).symm
      ext z
      induction z with | _ x x'
      obtain ⟨y, rfl⟩ := e.toEquiv.surjective x
      obtain ⟨y', rfl⟩ := e.toEquiv.surjective x'
      rw [h.mem_nodePairs_iff, ← Sym2.map_mk,
        (Sym2.map.injective e.toEquiv.injective).mem_set_image, mem_union, hpair, he, he, hFf,
        e.toEquiv.injective.ne_iff, ← hjoin, and_or_left]
      refine or_congr_right (and_iff_right_of_imp fun h1 => ?_)
      rintro rfl
      obtain ⟨z, hz, hzy⟩ := (hjoin y y).1 h1
      refine hd z hz ?_
      induction z with | _ a b
      obtain ⟨h2, h3⟩ | ⟨h2, h3⟩ := Sym2.eq_iff.1 hzy
      exacts [Moduli.injective_markOf Cs (h2.trans h3.symm),
        Moduli.injective_markOf Cs (h2.trans h3.symm)]
    · refine Moduli.eq_of_toGlued_eq (Moduli.mark_notMem_branchSet C j) ((h.eq_iff _ _).1 ?_)
      rw [h.mark, hFl, he, ← hmp]

end StableMappingClass.NodalSpace
