/-
Two branched covers of the strip glued along their parts over a band.
-/
import Canon.Lemmas.RiemannSurface.StripCover
import Canon.Lemmas.RiemannSurface.GluedParameters
import Canon.Lemmas.RiemannSurface.DiscMapParameters
import Canon.Lemmas.Topology.GluedSpaceOpen
import Canon.Lemmas.FloerAnalysis.TRI.TriangleStrip

/-!
# Gluing two covers of the strip

Let two maps of compact surfaces to the strip have, over the band of heights of absolute value
less than `a`, homeomorphic parts over the strip.  Cut the first below `a` and the second above
`-a` and glue them along these parts: the result is a compact space over the closed disc that is
locally one of the two, so it has branched parameters and is a surface on which the common
projection is a map to the strip, with the lower punctures of the first and the upper ones of the
second.

## Main definitions

* `StripCover.lowerPart`, `StripCover.upperPart`: the parts below and above a height.
* `StripCover.IsStripGluing`: a surface glued from the two parts.

## Main results

* `StripCover.exists_stripGluing`: it exists.
-/

noncomputable section

open Complex Set Metric Filter Topology
open scoped Manifold ContDiff

namespace StripCover

open EuclideanHalfSpace DiscBranchedCover BorderedRiemannSurface

section Parts

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] {v : X → ℂ}
  {P Q : Set X}

/-- The part below a height, with the lower punctures. -/
def lowerPart (v : X → ℂ) (P Q : Set X) (a : ℝ) : Set X :=
  {r | r ∈ P ∨ r ∉ Q ∧ (v r).im < a}

/-- The part above a height, with the upper punctures. -/
def upperPart (v : X → ℂ) (P Q : Set X) (a : ℝ) : Set X :=
  {r | r ∈ Q ∨ r ∉ P ∧ a < (v r).im}

/-- The part below a height is open. -/
theorem IsStripMap.isOpen_lowerPart [T2Space X] (hv : IsStripMap v P Q) (a : ℝ) :
    IsOpen (lowerPart v P Q a) := by
  refine isOpen_iff_mem_nhds.2 fun r hr => ?_
  have hQ : ∀ {r}, r ∉ Q → ∀ᶠ p in 𝓝 r, p ∉ Q := fun h =>
    (hv.finite.subset subset_union_right).isClosed.isOpen_compl.mem_nhds h
  by_cases hrP : r ∈ P
  · filter_upwards [hQ (disjoint_left.1 hv.disjoint hrP),
      eventually_nhdsWithin_iff.1 ((hv.tendsto_bot r hrP).eventually_lt_atBot a)] with p hp hlt
    rcases eq_or_ne p r with rfl | hne
    · exact .inl hrP
    · exact .inr ⟨hp, hlt hne⟩
  · obtain ⟨hrQ, hlt⟩ := hr.resolve_left hrP
    filter_upwards [hQ hrQ, (continuous_im.continuousAt.comp (hv.continuousOn.continuousAt
      (hv.finite.isClosed.isOpen_compl.mem_nhds fun h => h.elim hrP hrQ))).eventually_lt
        continuousAt_const hlt] with p hp hlt using .inr ⟨hp, hlt⟩

/-- The part above a height is open. -/
theorem IsStripMap.isOpen_upperPart [T2Space X] (hv : IsStripMap v P Q) (a : ℝ) :
    IsOpen (upperPart v P Q a) := by
  refine isOpen_iff_mem_nhds.2 fun r hr => ?_
  have hP : ∀ {r}, r ∉ P → ∀ᶠ p in 𝓝 r, p ∉ P := fun h =>
    (hv.finite.subset subset_union_left).isClosed.isOpen_compl.mem_nhds h
  by_cases hrQ : r ∈ Q
  · filter_upwards [hP (disjoint_right.1 hv.disjoint hrQ),
      eventually_nhdsWithin_iff.1 ((hv.tendsto_top r hrQ).eventually_gt_atTop a)] with p hp hlt
    rcases eq_or_ne p r with rfl | hne
    · exact .inl hrQ
    · exact .inr ⟨hp, hlt hne⟩
  · obtain ⟨hrP, hlt⟩ := hr.resolve_left hrQ
    filter_upwards [hP hrP, continuousAt_const.eventually_lt
      (continuous_im.continuousAt.comp (hv.continuousOn.continuousAt
        (hv.finite.isClosed.isOpen_compl.mem_nhds fun h => h.elim hrP hrQ))) hlt] with p hp hlt
      using .inr ⟨hp, hlt⟩

end Parts

variable {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
  [ChartedSpace (EuclideanHalfSpace 2) X₁] [ChartedSpace (EuclideanHalfSpace 2) X₂]

/-- The surface `Y` with the projection `v` is glued by `g₁` and `g₂` from the part of the first
map below `a` and that of the second above `-a`, matched by `φ`. -/
structure IsStripGluing (d₁ : X₁ → ℂ) (P₁ Q₁ : Set X₁) (d₂ : X₂ → ℂ) (P₂ Q₂ : Set X₂) (a : ℝ)
    (φ : OpenPartialHomeomorph X₁ X₂) {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 2) Y] (g₁ : X₁ → Y) (g₂ : X₂ → Y) (v : Y → ℂ) : Prop where
  /-- It is a compact surface with boundary. -/
  source : CompactSpace Y ∧ BorderedRiemannSurface Y
  /-- The first part is an open piece. -/
  exists_lower : ∀ r ∈ lowerPart d₁ P₁ Q₁ a, ∃ Φ : OpenPartialHomeomorph X₁ Y,
    Φ.source = lowerPart d₁ P₁ Q₁ a ∧ ⇑Φ = g₁
  /-- The second part is an open piece. -/
  exists_upper : ∀ r ∈ upperPart d₂ P₂ Q₂ (-a), ∃ Φ : OpenPartialHomeomorph X₂ Y,
    Φ.source = upperPart d₂ P₂ Q₂ (-a) ∧ ⇑Φ = g₂
  /-- The closed halves cover it. -/
  cover : ∀ y, (∃ r ∈ lowerPart d₁ P₁ Q₁ a, r ∉ upperPart d₁ P₁ Q₁ 0 ∧ g₁ r = y) ∨
    ∃ r ∈ upperPart d₂ P₂ Q₂ (-a), r ∉ lowerPart d₂ P₂ Q₂ 0 ∧ g₂ r = y
  /-- The parts meet in the band. -/
  eq_iff : ∀ r ∈ lowerPart d₁ P₁ Q₁ a, ∀ r' ∈ upperPart d₂ P₂ Q₂ (-a),
    (g₁ r = g₂ r' ↔ r ∈ φ.source ∧ φ r = r')
  /-- The projection on the first part. -/
  proj_lower : ∀ r ∈ lowerPart d₁ P₁ Q₁ a, v (g₁ r) = d₁ r
  /-- The projection on the second part. -/
  proj_upper : ∀ r ∈ upperPart d₂ P₂ Q₂ (-a), r ∉ Q₂ → v (g₂ r) = d₂ r
  /-- It is a map to the strip. -/
  isStripMap : IsStripMap v (g₁ '' P₁) (g₂ '' Q₂)
  /-- The boundary of the first part. -/
  boundary_lower : ∀ r ∈ lowerPart d₁ P₁ Q₁ a,
    (g₁ r ∈ (𝓡∂ 2).boundary Y ↔ r ∈ (𝓡∂ 2).boundary X₁)
  /-- The boundary of the second part. -/
  boundary_upper : ∀ r ∈ upperPart d₂ P₂ Q₂ (-a),
    (g₂ r ∈ (𝓡∂ 2).boundary Y ↔ r ∈ (𝓡∂ 2).boundary X₂)

/-- The map of the strip to the disc, turned by a quarter, is inverse to `stripInv`. -/
theorem stripInv_neg_I_mul_toDisc {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) :
    HeegaardFloer.stripInv (-I * toDisc w) = w := by
  have h : -I * toDisc w = HeegaardFloer.stripMap w := by
    rw [toDisc, HeegaardFloer.stripMap, ← mul_div_assoc, mul_comm I (Real.pi : ℂ)]
  rw [h, FloerAnalysis.stripInv_stripMap hw]

/-- The boundary is where the completed map meets the circle. -/
theorem IsStripMap.mem_boundary_iff_norm_completion {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X] [CompactSpace X]
    {v : X → ℂ} {P Q : Set X} (hv : IsStripMap v P Q) (r : X) :
    r ∈ (𝓡∂ 2).boundary X ↔ ‖completion v P Q r‖ = 1 :=
  ⟨hv.isDiscMap.norm_boundary r,
    hv.isDiscMap.mem_boundary_of_norm_eq_one hv.isNowhereConstant⟩

variable [BorderedRiemannSurface X₁] [BorderedRiemannSurface X₂] [CompactSpace X₁]
  [CompactSpace X₂] {d₁ : X₁ → ℂ} {P₁ Q₁ : Set X₁} {d₂ : X₂ → ℂ} {P₂ Q₂ : Set X₂}

/-- **Gluing.**  Two maps to the strip with homeomorphic parts over a band about height zero glue
to one. -/
theorem exists_stripGluing (h₁ : IsStripMap d₁ P₁ Q₁) (h₂ : IsStripMap d₂ P₂ Q₂) {a : ℝ}
    (ha : 0 < a) (φ : OpenPartialHomeomorph X₁ X₂)
    (hs : φ.source = {r | r ∉ P₁ ∪ Q₁ ∧ |(d₁ r).im| < a})
    (ht : φ.target = {r | r ∉ P₂ ∪ Q₂ ∧ |(d₂ r).im| < a})
    (hφ : EqOn (d₂ ∘ φ) d₁ φ.source) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanHalfSpace 2) Y)
      (g₁ : X₁ → Y) (g₂ : X₂ → Y) (v : Y → ℂ),
      IsStripGluing d₁ P₁ Q₁ d₂ P₂ Q₂ a φ g₁ g₂ v := by
  classical
  set O₁ := lowerPart d₁ P₁ Q₁ a with hO₁
  set O₂ := upperPart d₂ P₂ Q₂ (-a) with hO₂
  have hO₁o : IsOpen O₁ := h₁.isOpen_lowerPart a
  have hO₂o : IsOpen O₂ := h₂.isOpen_upperPart (-a)
  have hsub₁ : ∀ r ∈ φ.source, r ∉ P₁ ∪ Q₁ ∧ |(d₁ r).im| < a := fun r hr => by rwa [hs] at hr
  have hsub₂ : ∀ r ∈ φ.target, r ∉ P₂ ∪ Q₂ ∧ |(d₂ r).im| < a := fun r hr => by rwa [ht] at hr
  have hin₁ : φ.source ⊆ O₁ := fun r hr =>
    .inr ⟨fun h => (hsub₁ r hr).1 (.inr h), (abs_lt.1 (hsub₁ r hr).2).2⟩
  have hin₂ : φ.target ⊆ O₂ := fun r hr =>
    .inr ⟨fun h => (hsub₂ r hr).1 (.inl h), (abs_lt.1 (hsub₂ r hr).2).1⟩
  let ia : φ.source → O₁ := fun y => ⟨y, hin₁ y.2⟩
  let ib : φ.source → O₂ := fun y => ⟨φ y, hin₂ (φ.map_source y.2)⟩
  have hia : IsOpenEmbedding ia :=
    IsOpenEmbedding.of_comp ia hO₁o.isOpenEmbedding_subtypeVal
      φ.open_source.isOpenEmbedding_subtypeVal
  have hib : IsOpenEmbedding ib := IsOpenEmbedding.of_comp ib hO₂o.isOpenEmbedding_subtypeVal
    φ.isOpenEmbedding_restrict
  set Y := GluedSpace ia ib
  have hl := GluedSpace.isOpenEmbedding_inl_of_isOpen hia hib
  have hr' := GluedSpace.isOpenEmbedding_inr_of_isOpen hia hib
  -- the completed projection and the projection
  set f₁ := completion d₁ P₁ Q₁ with hf₁
  set f₂ := completion d₂ P₂ Q₂ with hf₂
  have hseam : ∀ y : φ.source, d₁ (ia y : X₁) = d₂ (ib y : X₂) := fun y => (hφ y.2).symm
  let v : Y → ℂ := GluedSpace.desc (fun r => d₁ r) (fun r => d₂ r) hseam
  let f : Y → ℂ := GluedSpace.desc (fun r => f₁ r) (fun r => f₂ r) fun y => by
    simp only [hf₁, hf₂]
    rw [IsStripMap.completion_of_notMem (hsub₁ _ y.2).1,
      IsStripMap.completion_of_notMem (hsub₂ _ (φ.map_source y.2)).1]
    exact congrArg toDisc (hseam y)
  have hfc : Continuous f := by
    refine continuous_iff_isClosed.2 fun C hC => GluedSpace.isClosed_iff.2 ⟨?_, ?_⟩
    · exact hC.preimage (h₁.continuous_completion.comp continuous_subtype_val)
    · exact hC.preimage (h₂.continuous_completion.comp continuous_subtype_val)
  have hT2 : T2Space Y := by
    refine GluedSpace.t2Space_of_isOpen hia hib fun x hx z hz => ?_
    refine ⟨Subtype.val ⁻¹' lowerPart d₁ P₁ Q₁ 0, Subtype.val ⁻¹' upperPart d₂ P₂ Q₂ 0,
      (h₁.isOpen_lowerPart 0).preimage continuous_subtype_val,
      (h₂.isOpen_upperPart 0).preimage continuous_subtype_val, ?_, ?_, fun y hy hy' => ?_⟩
    · rcases x.2 with h | h
      · exact .inl h
      · by_cases hP : (x : X₁) ∈ P₁
        · exact .inl hP
        refine .inr ⟨h.1, ?_⟩
        by_contra hlt
        have hmem : (x : X₁) ∈ φ.source := by
          rw [hs]
          exact ⟨fun h' => h'.elim hP h.1, abs_lt.2 ⟨by linarith [not_lt.1 hlt], h.2⟩⟩
        exact hx ⟨⟨x, hmem⟩, Subtype.ext rfl⟩
    · rcases z.2 with h | h
      · exact .inl h
      · by_cases hQ : (z : X₂) ∈ Q₂
        · exact .inl hQ
        refine .inr ⟨h.1, ?_⟩
        by_contra hlt
        have hmem : (z : X₂) ∈ φ.target := by
          rw [ht]
          exact ⟨fun h' => h'.elim h.1 hQ, abs_lt.2 ⟨h.2, by linarith [not_lt.1 hlt]⟩⟩
        exact hz ⟨⟨φ.symm z, φ.map_target hmem⟩, Subtype.ext (φ.right_inv hmem)⟩
    · have h1 : (d₁ (y : X₁)).im < 0 :=
        (hy.resolve_left fun h => (hsub₁ _ y.2).1 (.inl h)).2
      have h2 : 0 < (d₂ (φ y)).im :=
        (hy'.resolve_left fun h => (hsub₂ _ (φ.map_source y.2)).1 (.inr h)).2
      have h3 : d₁ (y : X₁) = d₂ (φ y) := hseam y
      rw [h3] at h1
      linarith
  -- the closed halves
  set K₁ : Set X₁ := (upperPart d₁ P₁ Q₁ 0)ᶜ
  set K₂ : Set X₂ := (lowerPart d₂ P₂ Q₂ 0)ᶜ
  have hK₁ : K₁ ⊆ O₁ := fun r hr => by
    by_cases hP : r ∈ P₁
    · exact .inl hP
    · refine .inr ⟨fun h => hr (.inl h), ?_⟩
      by_contra hlt
      exact hr (.inr ⟨hP, by linarith [not_lt.1 hlt]⟩)
  have hK₂ : K₂ ⊆ O₂ := fun r hr => by
    by_cases hQ : r ∈ Q₂
    · exact .inl hQ
    · refine .inr ⟨fun h => hr (.inl h), ?_⟩
      by_contra hlt
      exact hr (.inr ⟨hQ, by linarith [not_lt.1 hlt]⟩)
  have hcov : ∀ y : Y, (∃ r : O₁, (r : X₁) ∈ K₁ ∧ GluedSpace.inl ia ib r = y) ∨
      ∃ r : O₂, (r : X₂) ∈ K₂ ∧ GluedSpace.inr ia ib r = y := by
    intro y
    rcases GluedSpace.exists_inl_or_inr y with ⟨x, rfl⟩ | ⟨z, rfl⟩
    · by_cases hx : (x : X₁) ∈ K₁
      · exact .inl ⟨x, hx, rfl⟩
      obtain hx' := not_not.1 hx
      have hQ : (x : X₁) ∉ Q₁ :=
        x.2.elim (fun h => disjoint_left.1 h₁.disjoint h) fun h => h.1
      obtain ⟨hP, hpos⟩ := hx'.resolve_left hQ
      have hlt : (d₁ (x : X₁)).im < a := (x.2.resolve_left hP).2
      have hmem : (x : X₁) ∈ φ.source := by
        rw [hs]
        exact ⟨fun h => h.elim hP hQ, abs_lt.2 ⟨by linarith, hlt⟩⟩
      refine .inr ⟨ib ⟨x, hmem⟩, fun h => ?_,
        (GluedSpace.inl_seam (a := ia) (b := ib) ⟨x, hmem⟩).symm⟩
      have h3 : (d₂ (φ x)).im < 0 :=
        (h.resolve_left fun h' => (hsub₂ _ (φ.map_source hmem)).1 (.inl h')).2
      rw [show d₂ (φ x) = d₁ x from hφ hmem] at h3
      linarith
    · by_cases hz : (z : X₂) ∈ K₂
      · exact .inr ⟨z, hz, rfl⟩
      obtain hz' := not_not.1 hz
      have hP : (z : X₂) ∉ P₂ :=
        z.2.elim (fun h => disjoint_right.1 h₂.disjoint h) fun h => h.1
      obtain ⟨hQ, hneg⟩ := hz'.resolve_left hP
      have hgt : -a < (d₂ (z : X₂)).im := (z.2.resolve_left hQ).2
      have hmem : (z : X₂) ∈ φ.target := by
        rw [ht]
        exact ⟨fun h => h.elim hP hQ, abs_lt.2 ⟨hgt, by linarith⟩⟩
      have hsrc := φ.map_target hmem
      have heq : ib ⟨φ.symm z, hsrc⟩ = z := Subtype.ext (φ.right_inv hmem)
      refine .inl ⟨ia ⟨φ.symm z, hsrc⟩, fun h => ?_, ?_⟩
      · have h3 : 0 < (d₁ (φ.symm z)).im :=
          (h.resolve_left fun h' => (hsub₁ _ hsrc).1 (.inr h')).2
        rw [← hφ hsrc, Function.comp_apply, φ.right_inv hmem] at h3
        linarith
      · rw [GluedSpace.inl_seam (a := ia) (b := ib), heq]
  have hcompact : CompactSpace Y := by
    have hc₁ : IsCompact (Subtype.val ⁻¹' K₁ : Set O₁) := by
      rw [IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
        inter_eq_right.2 hK₁]
      exact (h₁.isOpen_upperPart 0).isClosed_compl.isCompact
    have hc₂ : IsCompact (Subtype.val ⁻¹' K₂ : Set O₂) := by
      rw [IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
        inter_eq_right.2 hK₂]
      exact (h₂.isOpen_lowerPart 0).isClosed_compl.isCompact
    refine ⟨?_⟩
    rw [show (univ : Set Y) = GluedSpace.inl ia ib '' (Subtype.val ⁻¹' K₁) ∪
        GluedSpace.inr ia ib '' (Subtype.val ⁻¹' K₂) from
      (eq_univ_of_forall fun y => (hcov y).imp (fun ⟨r, h, e⟩ => ⟨r, h, e⟩)
        fun ⟨r, h, e⟩ => ⟨r, h, e⟩).symm]
    exact (hc₁.image GluedSpace.continuous_inl).union (hc₂.image GluedSpace.continuous_inr)
  -- the maps of the parts
  let g₁ : X₁ → Y := fun x =>
    if h : x ∈ O₁ then GluedSpace.inl ia ib ⟨x, h⟩
    else GluedSpace.inl ia ib ⟨(h₁.meets x).some, .inl (h₁.meets x).some_mem.2⟩
  let g₂ : X₂ → Y := fun x =>
    if h : x ∈ O₂ then GluedSpace.inr ia ib ⟨x, h⟩
    else GluedSpace.inr ia ib
      ⟨(Set.nonempty_of_ncard_ne_zero (s := Q₂) (by
          obtain ⟨d, hP, hQ, -⟩ := h₂.exists_degree
          rw [hQ, ← hP]
          exact fun h0 => ((h₂.meets x).mono inter_subset_right).ne_empty
            ((ncard_eq_zero (h₂.finite.subset subset_union_left)).1 h0))).some,
        .inl (Set.Nonempty.some_mem _)⟩
  have hg₁ : ∀ r : O₁, g₁ r = GluedSpace.inl ia ib r := fun r => dif_pos r.2
  have hg₂ : ∀ r : O₂, g₂ r = GluedSpace.inr ia ib r := fun r => dif_pos r.2
  have hg₁r : O₁.domRestrict g₁ = GluedSpace.inl ia ib := funext hg₁
  have hg₂r : O₂.domRestrict g₂ = GluedSpace.inr ia ib := funext hg₂
  have hg₁c : ContinuousOn g₁ O₁ :=
    continuousOn_iff_continuous_domRestrict.2 (hg₁r ▸ hl.continuous)
  have hg₂c : ContinuousOn g₂ O₂ :=
    continuousOn_iff_continuous_domRestrict.2 (hg₂r ▸ hr'.continuous)
  have hg₁i : InjOn g₁ O₁ := injOn_iff_injective.2 (hg₁r ▸ hl.injective)
  have hg₂i : InjOn g₂ O₂ := injOn_iff_injective.2 (hg₂r ▸ hr'.injective)
  have himg₁ : ∀ V ⊆ O₁, g₁ '' V = GluedSpace.inl ia ib '' (Subtype.val ⁻¹' V) := fun V hV => by
    ext y
    exact ⟨fun ⟨r, hr, e⟩ => ⟨⟨r, hV hr⟩, hr, (hg₁ ⟨r, hV hr⟩).symm.trans e⟩,
      fun ⟨r, hr, e⟩ => ⟨r, hr, (hg₁ r).trans e⟩⟩
  have himg₂ : ∀ V ⊆ O₂, g₂ '' V = GluedSpace.inr ia ib '' (Subtype.val ⁻¹' V) := fun V hV => by
    ext y
    exact ⟨fun ⟨r, hr, e⟩ => ⟨⟨r, hV hr⟩, hr, (hg₂ ⟨r, hV hr⟩).symm.trans e⟩,
      fun ⟨r, hr, e⟩ => ⟨r, hr, (hg₂ r).trans e⟩⟩
  -- the branched parameters
  have hn : ∀ y, ‖f y‖ ≤ 1 := fun y => by
    rcases GluedSpace.exists_inl_or_inr y with ⟨x, rfl⟩ | ⟨z, rfl⟩
    exacts [h₁.isDiscMap.norm_le _, h₂.isDiscMap.norm_le _]
  have hfg₁ : ∀ r ∈ O₁, f (g₁ r) = f₁ r := fun r hr => by
    rw [hg₁ ⟨r, hr⟩]; rfl
  have hfg₂ : ∀ r ∈ O₂, f (g₂ r) = f₂ r := fun r hr => by
    rw [hg₂ ⟨r, hr⟩]; rfl
  have hpar : HasBranchedParameters f := hasBranchedParameters_of_pieces hfc hn fun y => by
    rcases GluedSpace.exists_inl_or_inr y with ⟨x, rfl⟩ | ⟨z, rfl⟩
    · exact ⟨X₁, inferInstance, inferInstance, f₁, g₁, O₁,
        h₁.isDiscMap.hasBranchedParameters h₁.isNowhereConstant, hO₁o, ⟨x, x.2, hg₁ x⟩, hg₁c,
        hg₁i, fun V hV hVo => himg₁ V hV ▸ hl.isOpenMap _ (hVo.preimage continuous_subtype_val),
        hfg₁⟩
    · exact ⟨X₂, inferInstance, inferInstance, f₂, g₂, O₂,
        h₂.isDiscMap.hasBranchedParameters h₂.isNowhereConstant, hO₂o, ⟨z, z.2, hg₂ z⟩, hg₂c,
        hg₂i, fun V hV hVo => himg₂ V hV ▸ hr'.isOpenMap _ (hVo.preimage continuous_subtype_val),
        hfg₂⟩
  obtain ⟨C, hB, hdm, hnc, hbd⟩ := hpar.exists_borderedRiemannSurface
  have := hB
  have := hcompact
  refine ⟨Y, inferInstance, C, g₁, g₂, v, ?_⟩
  have hpart₁ : ∀ r ∈ O₁, ∃ Φ : OpenPartialHomeomorph X₁ Y, Φ.source = O₁ ∧ ⇑Φ = g₁ := fun r _ => by
    have : Nonempty X₁ := ⟨r⟩
    refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hg₁i.toPartialEquiv g₁ O₁) hg₁c ?_ hO₁o,
      rfl, rfl⟩
    show IsOpenMap (O₁.domRestrict g₁)
    rw [hg₁r]
    exact hl.isOpenMap
  have hpart₂ : ∀ r ∈ O₂, ∃ Φ : OpenPartialHomeomorph X₂ Y, Φ.source = O₂ ∧ ⇑Φ = g₂ := fun r _ => by
    have : Nonempty X₂ := ⟨r⟩
    refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hg₂i.toPartialEquiv g₂ O₂) hg₂c ?_ hO₂o,
      rfl, rfl⟩
    show IsOpenMap (O₂.domRestrict g₂)
    rw [hg₂r]
    exact hr'.isOpenMap
  have hend₁ : ∀ y, f y = 1 ↔ y ∈ g₁ '' P₁ := fun y => by
    refine ⟨fun he => ?_, ?_⟩
    · rcases GluedSpace.exists_inl_or_inr y with ⟨x, rfl⟩ | ⟨z, rfl⟩
      · exact ⟨x, h₁.completion_eq_one_iff.1 he, hg₁ x⟩
      · have hP := h₂.completion_eq_one_iff.1 (show f₂ z = 1 from he)
        exact absurd hP (z.2.elim (fun h => disjoint_right.1 h₂.disjoint h) fun h => h.1)
    · rintro ⟨r, hr, rfl⟩
      rw [hfg₁ r (.inl hr)]
      exact IsStripMap.completion_of_mem_bot hr
  have hend₂ : ∀ y, f y = -1 ↔ y ∈ g₂ '' Q₂ := fun y => by
    refine ⟨fun he => ?_, ?_⟩
    · rcases GluedSpace.exists_inl_or_inr y with ⟨x, rfl⟩ | ⟨z, rfl⟩
      · have hQ := h₁.completion_eq_neg_one_iff.1 (show f₁ x = -1 from he)
        exact absurd hQ (x.2.elim (fun h => disjoint_left.1 h₁.disjoint h) fun h => h.1)
      · exact ⟨z, h₂.completion_eq_neg_one_iff.1 he, hg₂ z⟩
    · rintro ⟨r, hr, rfl⟩
      rw [hfg₂ r (.inl hr)]
      exact h₂.completion_of_mem_top hr
  have hoff : ∀ y ∉ g₁ '' P₁ ∪ g₂ '' Q₂, (v y).re ∈ Icc (0 : ℝ) 1 ∧ f y = toDisc (v y) := by
    intro y hy
    rcases GluedSpace.exists_inl_or_inr y with ⟨x, rfl⟩ | ⟨z, rfl⟩
    · have hP : (x : X₁) ∉ P₁ ∪ Q₁ := by
        rintro (h | h)
        · exact hy (.inl ⟨x, h, hg₁ x⟩)
        · exact x.2.elim (fun h' => disjoint_left.1 h₁.disjoint h' h) fun h' => h'.1 h
      exact ⟨h₁.strip _ hP, IsStripMap.completion_of_notMem hP⟩
    · have hP : (z : X₂) ∉ P₂ ∪ Q₂ := by
        rintro (h | h)
        · exact z.2.elim (fun h' => disjoint_right.1 h₂.disjoint h' h) fun h' => h'.1 h
        · exact hy (.inr ⟨z, h, hg₂ z⟩)
      exact ⟨h₂.strip _ hP, IsStripMap.completion_of_notMem hP⟩
  have hfin : (g₁ '' P₁ ∪ g₂ '' Q₂).Finite :=
    ((h₁.finite.subset subset_union_left).image _).union
      ((h₂.finite.subset subset_union_right).image _)
  have hsubb : g₁ '' P₁ ∪ g₂ '' Q₂ ⊆ (𝓡∂ 2).boundary Y := by
    rintro y (h | h)
    · rw [hbd, (hend₁ y).2 h, norm_one]
    · rw [hbd, (hend₂ y).2 h, norm_neg, norm_one]
  have hline : ∀ y, y ∉ g₁ '' P₁ ∪ g₂ '' Q₂ → ‖f y‖ = 1 → (v y).re = 0 ∨ (v y).re = 1 := by
    intro y hy hn1
    rcases GluedSpace.exists_inl_or_inr y with ⟨x, rfl⟩ | ⟨z, rfl⟩
    · refine h₁.boundary _ ((h₁.mem_boundary_iff_norm_completion _).2 hn1) ?_
      rintro (h | h)
      · exact hy (.inl ⟨x, h, hg₁ x⟩)
      · exact x.2.elim (fun h' => disjoint_left.1 h₁.disjoint h' h) fun h' => h'.1 h
    · refine h₂.boundary _ ((h₂.mem_boundary_iff_norm_completion _).2 hn1) ?_
      rintro (h | h)
      · exact z.2.elim (fun h' => disjoint_right.1 h₂.disjoint h' h) fun h' => h'.1 h
      · exact hy (.inr ⟨z, h, hg₂ z⟩)
  refine ⟨⟨hcompact, hB⟩, hpart₁, hpart₂, fun y => ?_, fun r hr r' hr'' => ?_, fun r hr => ?_,
    fun r hr _ => ?_, ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rcases hcov y with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    exacts [.inl ⟨r, r.2, hr, hg₁ r⟩, .inr ⟨r, r.2, hr, hg₂ r⟩]
  · rw [hg₁ ⟨r, hr⟩, hg₂ ⟨r', hr''⟩, GluedSpace.inl_eq_inr_iff hia.injective hib.injective]
    exact ⟨fun ⟨y, e₁, e₂⟩ => by
        obtain rfl : r = y := congrArg Subtype.val e₁
        exact ⟨y.2, (congrArg Subtype.val e₂).symm⟩,
      fun ⟨h, e⟩ => ⟨⟨r, h⟩, rfl, Subtype.ext e.symm⟩⟩
  · rw [hg₁ ⟨r, hr⟩]; rfl
  · rw [hg₂ ⟨r, hr⟩]; rfl
  · refine ⟨hfin, hsubb, disjoint_left.2 fun y h h' => ?_, fun y hy => ?_, fun e he => ?_,
      fun y hy => (hoff y hy).1, fun y hb hy => hline y hy ((hbd y).1 hb), ?_, ?_, fun y => ?_⟩
    · exact absurd ((hend₁ y).2 h ▸ (hend₂ y).2 h') (by norm_num)
    · -- continuity, piece by piece
      refine ContinuousAt.continuousWithinAt ?_
      rcases GluedSpace.exists_inl_or_inr y with ⟨x, rfl⟩ | ⟨z, rfl⟩
      · have hP : (x : X₁) ∉ P₁ ∪ Q₁ := by
          rintro (h | h)
          · exact hy (.inl ⟨x, h, hg₁ x⟩)
          · exact x.2.elim (fun h' => disjoint_left.1 h₁.disjoint h' h) fun h' => h'.1 h
        refine hl.continuousAt_iff.1 ?_
        exact (h₁.continuousOn.continuousAt (h₁.finite.isClosed.isOpen_compl.mem_nhds hP)).comp
          continuous_subtype_val.continuousAt
      · have hP : (z : X₂) ∉ P₂ ∪ Q₂ := by
          rintro (h | h)
          · exact z.2.elim (fun h' => disjoint_right.1 h₂.disjoint h' h) fun h' => h'.1 h
          · exact hy (.inr ⟨z, h, hg₂ z⟩)
        refine hr'.continuousAt_iff.1 ?_
        exact (h₂.continuousOn.continuousAt (h₂.finite.isClosed.isOpen_compl.mem_nhds hP)).comp
          continuous_subtype_val.continuousAt
    · -- inside, the projection is the inverse of the map to the disc after the completion
      intro z hz
      have hin : ∀ {w : ℂ}, 0 < w.im → ofComplex w ∈ e.target →
          param e w ∉ g₁ '' P₁ ∪ g₂ '' Q₂ ∧ ‖f (param e w)‖ < 1 := fun {w} hw hwt => by
        have hnb : param e w ∉ (𝓡∂ 2).boundary Y := fun h => hw.ne' (by
          have h1 := (coord_im_eq_zero_iff he (param_mem_source e ⟨hw.le, hwt⟩)).2 h
          rwa [coord_param e ⟨hw.le, hwt⟩] at h1)
        exact ⟨fun h => hnb (hsubb h), (hn _).lt_of_ne fun h => hnb ((hbd _).2 h)⟩
      have heq : ∀ w ∈ {w : ℂ | 0 < w.im ∧ ofComplex w ∈ e.target},
          v (param e w) = HeegaardFloer.stripInv (-I * f (param e w)) := fun w hw => by
        obtain ⟨hre, hfw⟩ := hoff _ (hin hw.1 hw.2).1
        rw [hfw, stripInv_neg_I_mul_toDisc hre]
      refine DifferentiableWithinAt.congr ?_ heq (heq z hz)
      have h1 : DifferentiableAt ℂ HeegaardFloer.stripInv (-I * f (param e z)) :=
        HeegaardFloer.differentiableOn_stripInv.differentiableAt (isOpen_ball.mem_nhds (by
          rw [mem_ball_zero_iff, norm_mul, norm_neg, norm_I, one_mul]
          exact (hin hz.1 hz.2).2))
      exact h1.comp_differentiableWithinAt z ((hdm.holomorphic e he z hz).const_mul (-I))
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨Φ, hΦs, hΦg⟩ := hpart₁ p (.inl hp)
      have hps : p ∈ Φ.source := by rw [hΦs]; exact .inl hp
      have hev : ∀ᶠ y in 𝓝 (g₁ p), y ∈ Φ.target ∧ v y = d₁ (Φ.symm y) := by
        filter_upwards [Φ.open_target.mem_nhds (hΦg ▸ Φ.map_source hps)] with y hy
        refine ⟨hy, ?_⟩
        have hmem : Φ.symm y ∈ O₁ := hΦs.subset (Φ.map_target hy)
        conv_lhs => rw [← Φ.right_inv hy, hΦg, hg₁ ⟨_, hmem⟩]
        rfl
      have hsymm : Φ.symm (g₁ p) = p := by rw [← hΦg]; exact Φ.left_inv hps
      have htend : Tendsto Φ.symm (𝓝[≠] (g₁ p)) (𝓝[≠] p) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h := Φ.continuousAt_symm (hΦg ▸ Φ.map_source hps : g₁ p ∈ Φ.target)
          rw [ContinuousAt, hsymm] at h
          exact h.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin, hev.filter_mono nhdsWithin_le_nhds] with y hy hyt e'
          exact hy (by rw [← Φ.right_inv hyt.1, show Φ.symm y = p from e', hΦg]; rfl)
      refine ((h₁.tendsto_bot p hp).comp htend).congr' ?_
      filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with y hy
      simp only [Function.comp_apply, hy.2]
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨Φ, hΦs, hΦg⟩ := hpart₂ p (.inl hp)
      have hps : p ∈ Φ.source := by rw [hΦs]; exact .inl hp
      have hev : ∀ᶠ y in 𝓝 (g₂ p), y ∈ Φ.target ∧ v y = d₂ (Φ.symm y) := by
        filter_upwards [Φ.open_target.mem_nhds (hΦg ▸ Φ.map_source hps)] with y hy
        refine ⟨hy, ?_⟩
        have hmem : Φ.symm y ∈ O₂ := hΦs.subset (Φ.map_target hy)
        conv_lhs => rw [← Φ.right_inv hy, hΦg, hg₂ ⟨_, hmem⟩]
        rfl
      have hsymm : Φ.symm (g₂ p) = p := by rw [← hΦg]; exact Φ.left_inv hps
      have htend : Tendsto Φ.symm (𝓝[≠] (g₂ p)) (𝓝[≠] p) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h := Φ.continuousAt_symm (hΦg ▸ Φ.map_source hps : g₂ p ∈ Φ.target)
          rw [ContinuousAt, hsymm] at h
          exact h.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin, hev.filter_mono nhdsWithin_le_nhds] with y hy hyt e'
          exact hy (by rw [← Φ.right_inv hyt.1, show Φ.symm y = p from e', hΦg]; rfl)
      refine ((h₂.tendsto_top p hp).comp htend).congr' ?_
      filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with y hy
      simp only [Function.comp_apply, hy.2]
    · -- a component over no lower puncture would have degree zero
      have : LocallyConnectedSpace Y :=
        ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) Y
      set K := connectedComponent y with hK
      by_contra hne
      obtain ⟨d, hd⟩ := hdm.exists_degree_on hnc (C := K)
        ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
      have hnone : f ⁻¹' {(1 : ℂ)} ∩ K = ∅ := eq_empty_of_forall_notMem fun q hq =>
        hne ⟨q, hq.2, (hend₁ q).1 hq.1⟩
      have hd0 : (f ⁻¹' {(1 : ℂ)} ∩ K).ncard = d :=
        (hd 1 norm_one.le).2 fun q hqK hq => absurd (hend₁ q |>.1 hq) fun h => hne ⟨q, hqK, h⟩
      rw [hnone, ncard_empty] at hd0
      have hpos : 0 < (f ⁻¹' {f y} ∩ K).ncard := (ncard_pos
        ((hdm.finite_fibre hnc _).subset inter_subset_left)).2 ⟨y, rfl, mem_connectedComponent⟩
      have := (hd (f y) (hn y)).1
      omega
  · rw [hbd, hfg₁ r hr, h₁.mem_boundary_iff_norm_completion]
  · rw [hbd, hfg₂ r hr, h₂.mem_boundary_iff_norm_completion]

end StripCover
