/-
Cut systems of compact surfaces with several components.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.BandCut
import Canon.Lemmas.StatementNotions.OpenModuli.FillingGlue

/-!
# Cut systems of compact surfaces

Cut systems of the components of a surface form a cut system of the surface. So every compact
oriented surface without closed components has a cut system.

## Main results

* `StatementNotions.OpenModuli.isCutSystem_sigma_iff`: cut systems of the parts of a surface.
* `StatementNotions.OpenModuli.exists_isCutSystem_of_compactSpace`: the cut system.
-/

open Set Function Metric Topology TopologicalSpace Manifold
open scoped ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace (EuclideanHalfSpace 2) P]

section Parts

variable {A : Type*} {U : A → Opens P} {ι : A → Type*}

omit [T2Space P] in
/-- Strips of open parts of a surface as strips of the surface. -/
abbrev sigmaStrips (κ : ∀ a, ι a → Strip (U a)) (p : Σ a, ι a) : Strip P :=
  (κ p.1 p.2).map (isLocalDiffeomorph_subtype_val (U p.1)) Subtype.val_injective

variable (hd : Pairwise fun a b => Disjoint (U a : Set P) (U b)) (κ : ∀ a, ι a → Strip (U a))

include hd

omit [T2Space P] in
/-- The points of a part on arcs of disjoint parts. -/
theorem coe_mem_iUnion_arc_iff {a : A} (x : U a) :
    (x : P) ∈ ⋃ p, range (sigmaStrips κ p).arc.1 ↔ x ∈ ⋃ i, range (κ a i).arc.1 := by
  simp only [mem_iUnion, sigmaStrips, range_arc_map]
  constructor
  · rintro ⟨⟨b, i⟩, y, hy, hyx⟩
    obtain rfl | hab := eq_or_ne b a
    · exact ⟨i, Subtype.val_injective hyx ▸ hy⟩
    · exact (disjoint_left.1 (hd hab) y.2 (hyx ▸ x.2)).elim
  · rintro ⟨i, hi⟩
    exact ⟨⟨a, i⟩, x, hi, rfl⟩

/-- The pieces into which arcs of disjoint clopen parts cut a surface are pieces of the parts. -/
theorem connectedComponentIn_compl_arc [Finite (Σ a, ι a)] (hU : ∀ a, IsClosed (U a : Set P))
    {a : A} {x : U a} (hx : x ∉ ⋃ i, range (κ a i).arc.1) :
    connectedComponentIn (⋃ p, range (sigmaStrips κ p).arc.1)ᶜ (x : P) =
      Subtype.val '' connectedComponentIn (⋃ i, range (κ a i).arc.1)ᶜ x := by
  have : Finite (ι a) := .of_injective (Sigma.mk a) sigma_mk_injective
  have h1 : (⋃ p, range (sigmaStrips κ p).arc.1)ᶜ = Subtype.val '' (⋃ i, range (κ a i).arc.1)ᶜ ∪
      ((⋃ p, range (sigmaStrips κ p).arc.1)ᶜ ∩ (U a : Set P)ᶜ) := by
    refine Subset.antisymm (fun y hy => ?_) (union_subset ?_ inter_subset_left)
    · by_cases hya : y ∈ U a
      · exact .inl ⟨⟨y, hya⟩, fun h => hy ((coe_mem_iUnion_arc_iff hd κ ⟨y, hya⟩).2 h), rfl⟩
      · exact .inr ⟨hy, hya⟩
    · rintro _ ⟨y, hy, rfl⟩ h
      exact hy ((coe_mem_iUnion_arc_iff hd κ y).1 h)
  rw [h1]
  exact connectedComponentIn_image_union (U a).isOpenEmbedding'
    (isClosed_iUnion_arc (κ a)).isOpen_compl
    ((isClosed_iUnion_arc (sigmaStrips κ)).isOpen_compl.inter (hU a).isOpen_compl)
    (disjoint_left.2 (by rintro _ ⟨y, -, rfl⟩ h; exact h.2 y.2)) hx

variable {κ} in
/-- Arcs of disjoint clopen parts form a cut system of a surface if they cut the parts. -/
theorem isCutSystem_sigma_iff [Finite (Σ a, ι a)] (hU : ∀ a, IsClosed (U a : Set P))
    (hc : ∀ x, ∃ a, x ∈ U a) : IsCutSystem (sigmaStrips κ) ↔ ∀ a, IsCutSystem (κ a) := by
  have hs : ∀ p, range (sigmaStrips κ p).arc.1 = Subtype.val '' range (κ p.1 p.2).arc.1 := fun p =>
    range_arc_map _ _ _
  refine ⟨fun h a => ⟨fun i j hij => ?_, fun x hx => ?_⟩,
    fun h => ⟨fun p q hpq => ?_, fun x hx => ?_⟩⟩
  · have h1 := h.disjoint (sigma_mk_injective.ne hij)
    beta_reduce at h1
    rw [hs, hs] at h1
    exact (disjoint_image_iff Subtype.val_injective).1 h1
  · have h1 := h.simplyConnected x fun hx' => hx ((coe_mem_iUnion_arc_iff hd κ x).1 hx')
    rw [connectedComponentIn_compl_arc hd κ hU hx] at h1
    exact (IsEmbedding.subtypeVal.isSimplyConnected_image).1 h1
  · beta_reduce
    rw [hs, hs]
    obtain ⟨a, i⟩ := p
    obtain ⟨b, j⟩ := q
    obtain rfl | hab := eq_or_ne a b
    · exact (disjoint_image_iff Subtype.val_injective).2
        ((h a).disjoint fun h => hpq (congrArg (Sigma.mk a) h))
    · exact (hd hab).mono (Subtype.coe_image_subset _ _) (Subtype.coe_image_subset _ _)
  · obtain ⟨a, ha⟩ := hc x
    have h1 : (⟨x, ha⟩ : U a) ∉ ⋃ i, range (κ a i).arc.1 := fun h =>
      hx ((coe_mem_iUnion_arc_iff hd κ ⟨x, ha⟩).2 h)
    rw [connectedComponentIn_compl_arc hd κ hU h1]
    exact (IsEmbedding.subtypeVal.isSimplyConnected_image).2 ((h a).simplyConnected _ h1)

end Parts

omit [T2Space P] in
/-- The strips of a cut system may be numbered differently. -/
theorem IsCutSystem.comp_equiv {α β : Type*} {κ : α → Strip P} (h : IsCutSystem κ) (e : β ≃ α) :
    IsCutSystem (κ ∘ e) := by
  have h1 : ⋃ i, range ((κ ∘ e) i).arc.1 = ⋃ i, range (κ i).arc.1 :=
    e.surjective.iUnion_comp fun i => range (κ i).arc.1
  refine ⟨fun i j hij => h.disjoint (e.injective.ne hij), ?_⟩
  rw [h1]
  exact h.simplyConnected

/-- **Compact oriented surfaces have cut systems**, if every component meets the boundary, and away
from finitely many given points. -/
theorem exists_isCutSystem_of_compactSpace [IsManifold (𝓡∂ 2) ∞ P] [CompactSpace P]
    (o : Manifold.Orientation (𝓡∂ 2) P)
    (hP : ∀ x : P, (connectedComponent x ∩ (𝓡∂ 2).boundary P).Nonempty) {X : Set P}
    (hX : X.Finite) :
    ∃ (d : ℕ) (κ : Fin d → Strip P) (C : Set P), IsCutSystem κ ∧ IsCompact C ∧ Disjoint C X ∧
      ∀ i, range (κ i).toFun ⊆ C := by
  have : LocallyConnectedSpace P := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) P
  have hcl : ∀ a : ConnectedComponents P, IsClopen (ConnectedComponents.mk ⁻¹' {a}) := fun a =>
    (isClopen_discrete {a}).preimage ConnectedComponents.continuous_coe
  let U : ConnectedComponents P → Opens P := fun a => ⟨ConnectedComponents.mk ⁻¹' {a}, (hcl a).2⟩
  have key : ∀ a, ∃ (d : ℕ) (κ : Fin d → Strip (U a)) (C : Set (U a)), IsCutSystem κ ∧ IsCompact C ∧
      Disjoint C (Subtype.val ⁻¹' X) ∧ ∀ i, range (κ i).toFun ⊆ C := fun a => by
    have : CompactSpace (U a) := isCompact_iff_compactSpace.1 (hcl a).1.isCompact
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    have hx : (U (x : ConnectedComponents P) : Set P) = connectedComponent x :=
      connectedComponents_preimage_singleton
    have : ConnectedSpace (U x) :=
      isConnected_iff_connectedSpace.1 (hx ▸ isConnected_connectedComponent)
    refine exists_isCutSystem_of_connectedSpace (o.restrictOpens (U x)) ?_
      (hX.preimage Subtype.val_injective.injOn)
    obtain ⟨y, hy, hyb⟩ := hP x
    refine ⟨⟨y, hx.ge hy⟩, ?_⟩
    rwa [ModelWithCorners.boundary_open]
  choose d κ C hκ hC hCX hκC using key
  have hfin : Finite (ConnectedComponents P) := inferInstance
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ a, Fin (d a))
  have h := (isCutSystem_sigma_iff (U := U) (fun a b hab => disjoint_left.2 fun x hx hx' =>
    hab (hx.symm.trans hx')) (fun a => (hcl a).1) fun x => ⟨x, rfl⟩).2 hκ
  refine ⟨n, _, ⋃ a, Subtype.val '' C a, h.comp_equiv e.symm, ?_, ?_, fun i => ?_⟩
  · exact isCompact_iUnion fun a => (hC a).image continuous_subtype_val
  · refine disjoint_iUnion_left.2 fun a => disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ hyX
    exact disjoint_left.1 (hCX a) hy hyX
  · rintro _ ⟨z, rfl⟩
    exact mem_iUnion.2 ⟨_, _, hκC _ _ ⟨z, rfl⟩, rfl⟩

end StatementNotions.OpenModuli
