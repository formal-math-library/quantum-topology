/-
The boundary of a glued manifold.
-/
import Canon.Lemmas.QuantisationTheory.BlobBoundary.Basic
import Canon.Lemmas.TopManifold.BoundaryGluing

/-!
# The boundary of a glued manifold

Gluing a manifold to itself along two copies of a seam in its boundary turns the points of the
seam off its rim into interior points; what is left of the boundary is the boundary of the glued
manifold.

## Main results

* `QuantisationTheory.BlobBoundary.notMem_boundarySet_of_halves`: a manifold that is locally two
  halves matched along their boundaries has no boundary there.
* `QuantisationTheory.BlobBoundary.proj_fst_notMem_boundarySet`: a glued seam point off the rim is
  an interior point.
* `QuantisationTheory.BlobBoundary.boundarySet_gluing`: the boundary of the glued manifold.
-/

open Set Topology BlobComplex

noncomputable section

namespace QuantisationTheory.BlobBoundary

variable {k : ℕ}

/-- If over the open set `V` a surjection splits `X` into two open halves, is injective on each,
and the boundary points of each half are those with a partner in the other, then no point of `V`
is a boundary point. -/
theorem notMem_boundarySet_of_halves {X W : Manifold (k + 1)} (π : C(X, W))
    (hπ : Function.Surjective π) {V : Set W} (hV : IsOpen V) {U₁ U₂ : Set X} (h₁ : IsOpen U₁)
    (h₂ : IsOpen U₂) (hd : Disjoint U₁ U₂) (hcov : π ⁻¹' V ⊆ U₁ ∪ U₂)
    (i₁ : InjOn π (U₁ ∩ π ⁻¹' V)) (i₂ : InjOn π (U₂ ∩ π ⁻¹' V))
    (b₁ : ∀ x ∈ U₁ ∩ π ⁻¹' V, (x ∈ X.boundarySet ↔ π x ∈ π '' U₂))
    (b₂ : ∀ x ∈ U₂ ∩ π ⁻¹' V, (x ∈ X.boundarySet ↔ π x ∈ π '' U₁)) {w : W} (hw : w ∈ V) :
    w ∉ W.boundarySet := by
  have hr : IsClosedMap (V.restrictPreimage π) := π.continuous.isClosedMap.restrictPreimage V
  -- each half is a manifold with boundary, closed in `V`
  have half : ∀ {U U' : Set X}, IsOpen U → IsOpen U' → Disjoint U U' → π ⁻¹' V ⊆ U ∪ U' →
      InjOn π (U ∩ π ⁻¹' V) → (∀ x ∈ U ∩ π ⁻¹' V, (x ∈ X.boundarySet ↔ π x ∈ π '' U')) →
      IsClosed {v : V | v.1 ∈ π '' U} ∧
      (∀ a : {v : V | v.1 ∈ π '' U},
        ∃ Φ : OpenPartialHomeomorph {v : V | v.1 ∈ π '' U} (EuclideanHalfSpace (k + 1)),
          a ∈ Φ.source) ∧
      TopManifold.boundary (k + 1) {v : V | v.1 ∈ π '' U} =
        {a : {v : V | v.1 ∈ π '' U} | a.1 ∈ {v : V | v.1 ∈ π '' U'}} := by
    intro U U' hU hU' hdis hc hi hb
    let D : Set (π ⁻¹' V) := {x | x.1 ∈ U}
    have hD : IsClosed D := by
      rw [← isOpen_compl_iff]
      have : Dᶜ = {x : π ⁻¹' V | x.1 ∈ U'} := by
        ext x
        exact ⟨fun h => (hc x.2).resolve_left h, fun h h' => disjoint_left.1 hdis h' h⟩
      rw [this]
      exact hU'.preimage continuous_subtype_val
    have hrange : {v : V | v.1 ∈ π '' U} = range fun x : D => V.restrictPreimage π x.1 := by
      ext v
      constructor
      · rintro ⟨x, hx, hxv⟩
        exact ⟨⟨⟨x, show π x ∈ V from hxv ▸ v.2⟩, hx⟩, Subtype.ext hxv⟩
      · rintro ⟨x, rfl⟩
        exact ⟨x.1.1, x.2, rfl⟩
    have hce : IsClosedEmbedding fun x : D => V.restrictPreimage π x.1 :=
      .of_continuous_injective_isClosedMap
        ((π.continuous.restrictPreimage).comp continuous_subtype_val)
        (fun a b h => Subtype.ext (Subtype.ext (hi ⟨a.2, a.1.2⟩ ⟨b.2, b.1.2⟩
          (congrArg Subtype.val h))))
        (hr.comp hD.isClosedEmbedding_subtypeVal.isClosedMap)
    let E : D ≃ₜ {v : V | v.1 ∈ π '' U} :=
      hce.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange.symm)
    have hEv : ∀ x : D, (E x).1.1 = π x.1.1 := fun _ => rfl
    have hjO : IsOpenEmbedding fun x : D => x.1.1 :=
      (hV.preimage π.continuous).isOpenEmbedding_subtypeVal.comp
        (hU.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal
    refine ⟨hrange ▸ hce.isClosed_range, fun a => ?_, ?_⟩
    · exact ((X.isTopologicalManifold.of_isOpenEmbedding hjO).of_homeomorph
        E).exists_halfSpace_chart a
    · ext a
      obtain ⟨x, rfl⟩ := E.surjective a
      show E x ∈ _ ↔ (E x).1.1 ∈ π '' U'
      rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding E.isOpenEmbedding,
        ← TopManifold.mem_boundary_iff_of_isOpenEmbedding hjO, hEv]
      exact hb _ ⟨x.2, x.1.2⟩
  obtain ⟨cl₁, ch₁, bd₁⟩ := half h₁ h₂ hd hcov i₁ b₁
  obtain ⟨cl₂, ch₂, bd₂⟩ := half h₂ h₁ hd.symm (hcov.trans (union_comm _ _).subset) i₂ b₂
  obtain ⟨Ψ, hΨ⟩ := TopManifold.exists_chart_of_isClosed_union cl₁ cl₂
    (eq_univ_of_forall fun v => by
      obtain ⟨x, hx⟩ := hπ v.1
      rcases hcov (show x ∈ π ⁻¹' V from show π x ∈ V from hx ▸ v.2) with h | h
      exacts [Or.inl ⟨x, h, hx⟩, Or.inr ⟨x, h, hx⟩])
    ch₁ ch₂ bd₁ bd₂ ⟨w, hw⟩
  exact fun h => TopManifold.notMem_boundary_of_mem_source Ψ hΨ
    ((TopManifold.mem_boundary_iff_of_isOpenEmbedding hV.isOpenEmbedding_subtypeVal ⟨w, hw⟩).1 h)

variable {X W : Manifold (k + 1)} (g : Gluing X W)

/-- A glued seam point off the rim is an interior point. -/
theorem proj_fst_notMem_boundarySet {p : g.seam} (hp : p ∉ g.seam.rim) :
    g.proj (g.fst p).1 ∉ W.boundarySet := by
  have hc : ∀ f : C(g.seam, X.boundary), IsCompact (range fun q => (f q).1) := fun f =>
    isCompact_range (continuous_subtype_val.comp f.continuous)
  obtain ⟨G₁, G₂, hG₁, hG₂, hs₁, hs₂, hG⟩ := SeparatedNhds.of_isCompact_isCompact
    (hc g.fst) (hc g.snd) (Set.disjoint_left.2 fun x ⟨q, hq⟩ ⟨r, hr⟩ =>
      Set.disjoint_left.1 g.disjoint_range (mem_range_self q)
        ⟨r, Subtype.ext (hr.trans hq.symm)⟩)
  obtain ⟨O₁, hO₁, e₁⟩ := isOpen_induced_iff.1 (isOpen_image_compl_rim g.fst_injective)
  obtain ⟨O₂, hO₂, e₂⟩ := isOpen_induced_iff.1 (isOpen_image_compl_rim g.snd_injective)
  have m₁ : ∀ z : X.boundary, z.1 ∈ O₁ ↔ z ∈ g.fst '' g.seam.rimᶜ := fun z => by
    rw [← e₁]; rfl
  have m₂ : ∀ z : X.boundary, z.1 ∈ O₂ ↔ z ∈ g.snd '' g.seam.rimᶜ := fun z => by
    rw [← e₂]; rfl
  let U₁ := O₁ ∩ G₁
  let U₂ := O₂ ∩ G₂
  have n₁ : ∀ {r}, (g.snd r).1 ∉ U₁ := fun {r} h =>
    Set.disjoint_left.1 hG h.2 (hs₂ (mem_range_self r))
  have n₂ : ∀ {r}, (g.fst r).1 ∉ U₂ := fun {r} h =>
    Set.disjoint_left.1 hG (hs₁ (mem_range_self r)) h.2
  have a₁ : (g.fst p).1 ∈ U₁ := ⟨(m₁ _).2 ⟨p, hp, rfl⟩, hs₁ (mem_range_self p)⟩
  have a₂ : (g.snd p).1 ∈ U₂ := ⟨(m₂ _).2 ⟨p, hp, rfl⟩, hs₂ (mem_range_self p)⟩
  let V := (g.proj '' (U₁ ∪ U₂)ᶜ)ᶜ
  have hV : IsOpen V :=
    (g.proj.continuous.isClosedMap _
      ((hO₁.inter hG₁).union (hO₂.inter hG₂)).isClosed_compl).isOpen_compl
  refine notMem_boundarySet_of_halves g.proj g.proj_surjective hV (hO₁.inter hG₁) (hO₂.inter hG₂)
    (hG.mono inter_subset_right inter_subset_right)
    (fun x hx => by_contra fun h => hx ⟨x, h, rfl⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx y hy h
    rcases (g.proj_eq_iff x y).1 h with h | ⟨r, ⟨-, h⟩ | ⟨h, -⟩⟩
    exacts [h, (n₁ (h ▸ hy.1)).elim, (n₁ (h ▸ hx.1)).elim]
  · intro x hx y hy h
    rcases (g.proj_eq_iff x y).1 h with h | ⟨r, ⟨h, -⟩ | ⟨-, h⟩⟩
    exacts [h, (n₂ (h ▸ hx.1)).elim, (n₂ (h ▸ hy.1)).elim]
  · rintro x ⟨hx, hxV⟩
    constructor
    · intro hb
      obtain ⟨r, -, hr⟩ := (m₁ ⟨x, hb⟩).1 hx.1
      have he : g.proj (g.snd r).1 = g.proj x :=
        (g.proj_eq_iff _ _).2 (Or.inr ⟨r, Or.inr ⟨rfl, (congrArg Subtype.val hr).symm⟩⟩)
      refine ⟨_, ((by_contra fun h => hxV ⟨_, h, he⟩ : (g.snd r).1 ∈ U₁ ∪ U₂)).resolve_left n₁, he⟩
    · rintro ⟨y, hy, hyx⟩
      rcases (g.proj_eq_iff y x).1 hyx with h | ⟨r, ⟨h, -⟩ | ⟨-, h⟩⟩
      exacts [(Set.disjoint_left.1 hG hx.2 (h ▸ hy.2)).elim, (n₂ (h ▸ hy)).elim,
        h ▸ (g.fst r).2]
  · rintro x ⟨hx, hxV⟩
    constructor
    · intro hb
      obtain ⟨r, -, hr⟩ := (m₂ ⟨x, hb⟩).1 hx.1
      have he : g.proj (g.fst r).1 = g.proj x :=
        (g.proj_eq_iff _ _).2 (Or.inr ⟨r, Or.inl ⟨rfl, (congrArg Subtype.val hr).symm⟩⟩)
      refine ⟨_, ((by_contra fun h => hxV ⟨_, h, he⟩ : (g.fst r).1 ∈ U₁ ∪ U₂)).resolve_right n₂, he⟩
    · rintro ⟨y, hy, hyx⟩
      rcases (g.proj_eq_iff y x).1 hyx with h | ⟨r, ⟨-, h⟩ | ⟨h, -⟩⟩
      exacts [(Set.disjoint_left.1 hG (h ▸ hy.2) hx.2).elim, h ▸ (g.snd r).2,
        (n₁ (h ▸ hy)).elim]
  · rintro ⟨y, hy, hyp⟩
    rcases (g.proj_eq_iff _ _).1 hyp with h | ⟨r, ⟨-, h⟩ | ⟨h', h⟩⟩
    · exact hy (h ▸ Or.inl a₁)
    · exact n₁ (h ▸ a₁)
    · exact hy (h'.symm ▸ (g.fst_injective (Subtype.ext h) ▸ Or.inr a₂))

/-- A boundary point off both seam interiors stays a boundary point. -/
theorem proj_mem_boundarySet {x : X.boundary}
    (hx : x ∉ g.fst '' g.seam.rimᶜ ∪ g.snd '' g.seam.rimᶜ) :
    g.proj x.1 ∈ W.boundarySet := by
  let R : Set X.boundary := (range g.fst ∪ range g.snd)ᶜ
  have hfc : IsClosed (range g.fst) := (isCompact_range g.fst.continuous).isClosed
  have hsc : IsClosed (range g.snd) := (isCompact_range g.snd.continuous).isClosed
  have hfree : ∀ z ∈ R, g.proj z.1 ∈ W.boundarySet := by
    intro z hz
    let U : Set X := ((Subtype.val : X.boundary → X) '' (range g.fst ∪ range g.snd))ᶜ
    have hUo : IsOpen U :=
      ((X.isClosed_boundarySet.isClosedEmbedding_subtypeVal).isClosedMap _
        (hfc.union hsc)).isOpen_compl
    have single : ∀ a ∈ U, ∀ b, g.proj a = g.proj b → a = b := fun a ha b h => by
      rcases (g.proj_eq_iff a b).1 h with h | ⟨r, ⟨h, -⟩ | ⟨h, -⟩⟩
      exacts [h, (ha ⟨g.fst r, Or.inl (mem_range_self r), h.symm⟩).elim,
        (ha ⟨g.snd r, Or.inr (mem_range_self r), h.symm⟩).elim]
    have he : IsOpenEmbedding fun a : U => g.proj a.1 := by
      refine .of_continuous_injective_isOpenMap (g.proj.continuous.comp continuous_subtype_val)
        (fun a b h => Subtype.ext (single a.1 a.2 b.1 h)) fun S hS => ?_
      rw [← (g.proj.continuous.isClosedMap.isQuotientMap g.proj.continuous
        g.proj_surjective).isOpen_preimage]
      convert hUo.isOpenEmbedding_subtypeVal.isOpenMap S hS using 1
      ext b
      constructor
      · rintro ⟨a, ha, h⟩
        exact ⟨a, ha, single a.1 a.2 b h⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, ha, rfl⟩
    have hzU : z.1 ∈ U := fun ⟨y, hy, h⟩ => hz (Subtype.ext h ▸ hy)
    exact (TopManifold.mem_boundary_iff_of_isOpenEmbedding he ⟨z.1, hzU⟩).2
      ((TopManifold.mem_boundary_iff_of_isOpenEmbedding hUo.isOpenEmbedding_subtypeVal
        ⟨z.1, hzU⟩).1 z.2)
  have hmem : x ∈ closure R := by
    show x ∈ closure (range g.fst ∪ range g.snd)ᶜ
    rw [compl_union]
    by_cases hf : x ∈ range g.fst
    · obtain ⟨q, rfl⟩ := hf
      have hq : q ∈ g.seam.rim := by_contra fun h => hx (Or.inl (mem_image_of_mem _ h))
      rw [inter_comm]
      exact hsc.isOpen_compl.inter_closure
        ⟨fun h => Set.disjoint_left.1 g.disjoint_range (mem_range_self q) h,
          mem_closure_compl_range_of_mem_rim g.fst_injective hq⟩
    · by_cases hs : x ∈ range g.snd
      · obtain ⟨q, rfl⟩ := hs
        have hq : q ∈ g.seam.rim := by_contra fun h => hx (Or.inr (mem_image_of_mem _ h))
        exact hfc.isOpen_compl.inter_closure
          ⟨hf, mem_closure_compl_range_of_mem_rim g.snd_injective hq⟩
      · exact subset_closure ⟨hf, hs⟩
  exact closure_minimal (fun z hz => hfree z hz)
    (W.isClosed_boundarySet.preimage (g.proj.continuous.comp continuous_subtype_val)) hmem

/-- **The boundary of a glued manifold** is the image of the boundary off the two seam
interiors. -/
theorem boundarySet_gluing :
    W.boundarySet = (fun x : X.boundary => g.proj x.1) ''
      (g.fst '' g.seam.rimᶜ ∪ g.snd '' g.seam.rimᶜ)ᶜ := by
  refine Set.Subset.antisymm (fun w hw => ?_) ?_
  · obtain ⟨x, rfl⟩ := g.proj_surjective w
    have hx : x ∈ X.boundarySet := by_contra fun h => g.proj_notMem_boundary h hw
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    rintro (⟨p, hp, h⟩ | ⟨p, hp, h⟩)
    · exact proj_fst_notMem_boundarySet g hp (by rwa [h])
    · refine proj_fst_notMem_boundarySet g hp ?_
      rwa [(g.proj_eq_iff (g.fst p).1 x).2
        (Or.inr ⟨p, Or.inl ⟨rfl, (congrArg Subtype.val h).symm⟩⟩)]
  · rintro _ ⟨x, hx, rfl⟩
    exact proj_mem_boundarySet g hx

end QuantisationTheory.BlobBoundary

end
