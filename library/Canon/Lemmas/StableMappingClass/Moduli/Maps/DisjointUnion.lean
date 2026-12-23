/-
Disjoint unions of Riemann surfaces and their connected components.
-/
import Canon.Geometry.Manifold.RiemannSurface.Moduli
import Canon.Lemmas.StableMappingClass.Moduli.Maps.OpenEmbedding

/-!
# Disjoint unions of Riemann surfaces

The disjoint union of a family of Riemann surfaces is a Riemann surface, and the inclusions are
holomorphic.  When a space is covered by the disjoint open images of finitely many embedded
spaces, its components are theirs, so their number and the sum of their genera add up.

## Main results

* `riemannSurface_sigma`, `mdifferentiable_sigmaMk`, `mdifferentiable_of_comp_sigmaMk`.
* `image_connectedComponent_eq`, `connectedComponent_apply`, `genus_connectedComponent_apply`.
* `genus_component`, `sum_genus_and_card_of_partition`.
-/

open Function Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- An open embedding with closed range carries components onto components. -/
theorem image_connectedComponent_eq {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {φ : X → Z} (hφ : IsOpenEmbedding φ) (hc : IsClosed (range φ)) (x : X) :
    φ '' connectedComponent x = connectedComponent (φ x) := by
  refine (hφ.continuous.image_connectedComponent_subset x).antisymm fun z hz => ?_
  have hsub : connectedComponent (φ x) ⊆ range φ :=
    IsClopen.connectedComponent_subset ⟨hc, hφ.isOpen_range⟩ (mem_range_self x)
  obtain ⟨y, rfl⟩ := hsub hz
  exact mem_image_of_mem φ ((isPreconnected_connectedComponent.preimage_of_isOpenMap
    hφ.injective hφ.isOpenMap hsub).subset_connectedComponent
      (show x ∈ φ ⁻¹' connectedComponent (φ x) from mem_connectedComponent) hz)

section Sigma

variable {ι : Type*} {X : ι → Type*} [∀ v, TopologicalSpace (X v)] [∀ v, ChartedSpace ℂ (X v)]

/-- The charts of a disjoint union are those of the summands. -/
@[instance_reducible]
def sigmaChartedSpace : ChartedSpace ℂ (Σ v, X v) where
  atlas := ⋃ v, (fun e => e.lift_openEmbedding (IsOpenEmbedding.sigmaMk (i := v))) '' atlas ℂ (X v)
  chartAt p := (chartAt ℂ p.2).lift_openEmbedding IsOpenEmbedding.sigmaMk
  mem_chart_source p := ⟨p.2, mem_chart_source ℂ p.2, rfl⟩
  chart_mem_atlas p := mem_iUnion.2 ⟨p.1, mem_image_of_mem _ (chart_mem_atlas ℂ p.2)⟩

attribute [local instance] sigmaChartedSpace

/-- The chart of the disjoint union at a point of a summand, on that summand. -/
theorem chartAt_sigmaMk_apply (v : ι) (x y : X v) :
    chartAt ℂ (⟨v, x⟩ : Σ w, X w) ⟨v, y⟩ = chartAt ℂ x y :=
  OpenPartialHomeomorph.lift_openEmbedding_apply _ _

variable [∀ v, RiemannSurface (X v)]

/-- A disjoint union of Riemann surfaces is a Riemann surface. -/
theorem riemannSurface_sigma : RiemannSurface (Σ v, X v) where
  compatible {e} e' he he' := by
    obtain ⟨v, f, hf, rfl⟩ := mem_iUnion.1 he
    obtain ⟨w, f', hf', rfl⟩ := mem_iUnion.1 he'
    by_cases h : v = w
    · subst h
      rw [OpenPartialHomeomorph.lift_openEmbedding_trans]
      exact (contDiffGroupoid ω 𝓘(ℂ)).compatible hf hf'
    · refine ContDiffGroupoid.mem_of_source_eq_empty _ (eq_empty_of_forall_notMem ?_)
      rintro x ⟨-, hx⟩
      obtain ⟨y, -, hy⟩ := hx
      exact h (congrArg Sigma.fst hy).symm

attribute [local instance] riemannSurface_sigma

omit [∀ v, RiemannSurface (X v)] in
/-- The inclusion of a summand is holomorphic. -/
theorem mdifferentiable_sigmaMk (v : ι) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Sigma.mk v : X v → Σ w, X w) := by
  intro x
  rw [mdifferentiableAt_iff]
  refine ⟨continuous_sigmaMk.continuousAt, ?_⟩
  refine differentiableWithinAt_id.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds ((chartAt ℂ x).open_target.mem_nhds
      (by simp : extChartAt 𝓘(ℂ) x x ∈ (chartAt ℂ x).target))] with y hy
    simp [writtenInExtChartAt, chartAt_sigmaMk_apply, (chartAt ℂ x).right_inv hy]
  · simp [writtenInExtChartAt, chartAt_sigmaMk_apply]

/-- A map out of a disjoint union is holomorphic when it is so on each summand. -/
theorem mdifferentiable_of_comp_sigmaMk {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {f : (Σ v, X v) → Y} (h : ∀ v, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun x => f ⟨v, x⟩) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := by
  rintro ⟨v, x⟩
  have : Nonempty (X v) := ⟨x⟩
  have he : IsOpenEmbedding (Sigma.mk v : X v → Σ w, X w) := IsOpenEmbedding.sigmaMk
  have hn : range (Sigma.mk v : X v → Σ w, X w) ∈ 𝓝 (⟨v, x⟩ : Σ w, X w) :=
    he.isOpen_range.mem_nhds (mem_range_self x)
  refine ((h v (invFun (Sigma.mk v) ⟨v, x⟩)).comp _
    ((mdifferentiableOn_invFun (mdifferentiable_sigmaMk v) he).mdifferentiableAt hn)
      ).congr_of_eventuallyEq ?_
  filter_upwards [hn] with p hp
  exact congrArg f (invFun_eq (f := Sigma.mk v) hp).symm

end Sigma

section Partition

/-- Homeomorphic surfaces have the same genus. -/
theorem genus_eq_of_homeomorph {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']
    (e : S ≃ₜ S') : Surface.genus S = Surface.genus S' := by
  unfold Surface.genus Surface.HasGenus
  congr 1
  ext g
  exact ⟨fun ⟨B, hB, ⟨f⟩⟩ => ⟨B, hB, ⟨e.symm.trans f⟩⟩, fun ⟨B, hB, ⟨f⟩⟩ => ⟨B, hB, ⟨e.trans f⟩⟩⟩

/-- The genus of a component as a point of the space of components. -/
theorem genus_component {S : Type*} [TopologicalSpace S] (x : S) :
    Surface.genus {y // ConnectedComponents.mk y = ConnectedComponents.mk x} =
      Surface.genus (connectedComponent x) := by
  change Surface.genus ↥(ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x}) = _
  rw [connectedComponents_preimage_singleton]

variable {ι : Type*} {X : ι → Type*} [∀ v, TopologicalSpace (X v)] {Y : Type*} [TopologicalSpace Y]
  {i : ∀ v, X v → Y}

/-- The image of a summand is clopen. -/
theorem isClopen_range_of_partition (he : ∀ v, IsOpenEmbedding (i v))
    (hb : Bijective fun p : Σ v, X v => i p.1 p.2) (v : ι) : IsClopen (range (i v)) := by
  refine ⟨isOpen_compl_iff.1 ?_, (he v).isOpen_range⟩
  have : (range (i v))ᶜ = ⋃ w ∈ {w | w ≠ v}, range (i w) := by
    ext y
    obtain ⟨⟨w, x⟩, rfl⟩ := hb.2 y
    simp only [mem_compl_iff, mem_range, mem_iUnion, mem_ofPred_eq, exists_prop]
    refine ⟨fun h => ⟨w, fun hw => h (hw ▸ ⟨x, rfl⟩), x, rfl⟩, ?_⟩
    rintro ⟨w', hw', x', hx'⟩ ⟨z, hz⟩
    exact hw' ((congrArg Sigma.fst (hb.1 (a₁ := ⟨w', x'⟩) (a₂ := ⟨w, x⟩) hx')).trans
      (congrArg Sigma.fst (hb.1 (a₁ := ⟨v, z⟩) (a₂ := ⟨w, x⟩) hz)).symm)
  rw [this]
  exact isOpen_biUnion fun w _ => (he w).isOpen_range

/-- The component of a point of a summand is the image of its component there. -/
theorem connectedComponent_apply (he : ∀ v, IsOpenEmbedding (i v))
    (hb : Bijective fun p : Σ v, X v => i p.1 p.2) (v : ι) (x : X v) :
    connectedComponent (i v x) = i v '' connectedComponent x :=
  (image_connectedComponent_eq (he v) (isClopen_range_of_partition he hb v).1 x).symm

/-- The genus of the component of a point of a summand. -/
theorem genus_connectedComponent_apply (he : ∀ v, IsOpenEmbedding (i v))
    (hb : Bijective fun p : Σ v, X v => i p.1 p.2) (v : ι) (x : X v) :
    Surface.genus (connectedComponent (i v x)) = Surface.genus (connectedComponent x) := by
  rw [connectedComponent_apply he hb]
  exact genus_eq_of_homeomorph ((he v).isEmbedding.homeomorphImage _).symm

/-- The components of a space covered by disjoint summands are theirs. -/
theorem bijective_connectedComponentsMap (he : ∀ v, IsOpenEmbedding (i v))
    (hb : Bijective fun p : Σ v, X v => i p.1 p.2) :
    Bijective fun q : Σ v, ConnectedComponents (X v) =>
      (he q.1).continuous.connectedComponentsMap q.2 := by
  refine ⟨?_, fun K => ?_⟩
  · rintro ⟨v, K⟩ ⟨w, L⟩ h
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe L
    have h' : i v x ∈ i w '' connectedComponent y :=
      connectedComponent_apply he hb w y ▸ ConnectedComponents.coe_eq_coe'.1 h
    obtain ⟨z, hz, hzx⟩ := h'
    obtain ⟨rfl, hzx⟩ := Sigma.mk.inj_iff.1 (hb.1 (a₁ := ⟨w, z⟩) (a₂ := ⟨v, x⟩) hzx)
    obtain rfl := eq_of_heq hzx
    exact Sigma.ext rfl (heq_of_eq (ConnectedComponents.coe_eq_coe'.2 hz))
  · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe K
    obtain ⟨⟨v, x⟩, rfl⟩ := hb.2 y
    exact ⟨⟨v, ConnectedComponents.mk x⟩, rfl⟩

/-- **The genera and the numbers of components of the summands add up.** -/
theorem sum_genus_and_card_of_partition [Fintype ι] [∀ v, Finite (ConnectedComponents (X v))]
    (he : ∀ v, IsOpenEmbedding (i v)) (hb : Bijective fun p : Σ v, X v => i p.1 p.2) :
    (∑ᶠ K : ConnectedComponents Y, Surface.genus {y // ConnectedComponents.mk y = K}) =
        ∑ v, ∑ᶠ K : ConnectedComponents (X v),
          Surface.genus {x // ConnectedComponents.mk x = K} ∧
      Nat.card (ConnectedComponents Y) = ∑ v, Nat.card (ConnectedComponents (X v)) := by
  classical
  let e := Equiv.ofBijective _ (bijective_connectedComponentsMap he hb)
  have : ∀ v, Fintype (ConnectedComponents (X v)) := fun v => Fintype.ofFinite _
  refine ⟨?_, ?_⟩
  · rw [← finsum_comp_equiv e, finsum_eq_sum_of_fintype, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun K _ => ?_
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
    refine ((genus_eq_of_homeomorph ?_).trans (genus_connectedComponent_apply he hb v x)).trans
      (genus_eq_of_homeomorph ?_)
    · exact Homeomorph.setCongr (s := {y | ConnectedComponents.mk y = _})
        (ext fun y => ConnectedComponents.coe_eq_coe')
    · exact Homeomorph.setCongr (t := {z | ConnectedComponents.mk z = _})
        (ext fun z => ConnectedComponents.coe_eq_coe'.symm)
  · rw [← Nat.card_congr e, Nat.card_sigma]

end Partition

end StableMappingClass.Moduli
