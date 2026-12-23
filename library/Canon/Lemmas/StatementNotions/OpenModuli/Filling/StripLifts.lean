/-
The lifts of a cut system to the universal cover are a family of walls.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.BorderedCover
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.StripPoint
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Walls

/-!
# The lifts of strips

The strips of a system of disjoint arcs of an open part `S` of a compact surface `W` lift to the
universal cover of `W`. Without their ends, the lifts are a family of walls of the universal cover
of the complement of the free boundary `P`, and the cusps at their ends are given by the components
of the free boundary of the cover.

## Main definitions

* `StatementNotions.OpenModuli.IsCuspedCover`: the universal cover with the cusp of every point of its
  free boundary.
* `StatementNotions.OpenModuli.StripLift`: the lifts of the strips.

## Main results

* `StatementNotions.OpenModuli.IsCuspedCover.isWallFamily`.
-/

open Filter Topology Set FareySet Manifold
open scoped unitInterval ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

variable {S W E X G C ι : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace W] [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
  [MulAction G X] {P : Set W} {p : E → {x : W // x ∉ P}} {q : X → W} {e : E → X} {j : S → W}
  {cusp : C → Filter E} {k : X → C}

/-- The surface `S` is an open part of `W` that meets `P` in its boundary and has the same classes
of arcs, and the cusps of the cover `E` of the complement of `P` are the components of the part over
`P` of the universal cover `X` of `W`: the point `x` over `P` is in the component of the cusp
`k x`. -/
structure IsCuspedCover (p : E → {x : W // x ∉ P}) (q : X → W) (e : E → X) (j : S → W)
    (cusp : C → Filter E) (k : X → C) : Prop extends IsBorderedCover (G := G) p q e where
  isOpenEmbedding_surface : IsOpenEmbedding j
  mem_iff : ∀ x, j x ∈ P ↔ x ∈ (𝓡∂ 2).boundary S
  isPreconnected : IsPreconnected {v | (p v).1 ∈ range j}
  comap_le_iff : ∀ x, q x ∈ P → ∀ c, comap e (𝓝 x) ≤ cusp c ↔ k x = c
  eq_iff : ∀ x y, q x ∈ P → q y ∈ P → (k x = k y ↔ JoinedIn (q ⁻¹' P) x y)
  exists_eq : ∀ c, ∃ x, ∃ s ∈ (𝓡∂ 2).boundary S, q x = j s ∧ k x = c
  bijective_map : Function.Bijective (ArcClass.map (B := (𝓡∂ 2).boundary S) (B' := P)
    ⟨j, isOpenEmbedding_surface.continuous⟩ fun x hx => (mem_iff x).2 hx)

/-- The points of the universal cover over the complement of the arcs. -/
def offArcs (p : E → {x : W // x ∉ P}) (j : S → W) (κ : ι → Strip S) : Set E :=
  {v | (p v).1 ∈ j '' (⋃ i, range (κ i).arc.1)ᶜ}

/-- The lifts of the strips `κ i` to the universal cover `X`, in coordinates. -/
def StripLift (q : X → W) (j : S → W) (κ : ι → Strip S) (δ : I) : Type _ :=
  Σ i, {f : C(ℝ × ℝ, X) // ∀ z, q (f z) = j ((κ i).toFun (stripPoint δ z))}

namespace StripLift

variable {κ : ι → Strip S} {δ : I}

/-- The lift of a strip without its ends. -/
def toCover [Nonempty E] (e : E → X) (l : StripLift q j κ δ) (z : ℝ × ℝ) : E :=
  Function.invFun e (l.2.1 z)

/-- The middle arc of a strip in coordinates. -/
theorem arc_projIcc (i : ι) (t : ℝ) :
    (κ i).toFun (stripPoint δ (0, t)) = (κ i).arc.1 (projIcc 0 1 zero_le_one t) := by
  rw [stripPoint_zero]
  rfl

/-- The points of a thin strip off its middle arc are off all arcs. -/
theorem notMem_arcs (hδ : δ ≠ 0)
    (hκ : ∀ i i' z, (κ i).toFun (stripPoint δ z) ∈ range (κ i').arc.1 → i = i') (i : ι) {z : ℝ × ℝ}
    (hz : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (h0 : z.1 ≠ 0) :
    (κ i).toFun (stripPoint δ z) ∉ ⋃ i, range (κ i).arc.1 := by
  intro h
  obtain ⟨i', h⟩ := mem_iUnion.1 h
  obtain rfl := hκ i i' z h
  obtain ⟨t, ht⟩ := h
  rw [← projIcc_val zero_le_one t, ← arc_projIcc (δ := δ)] at ht
  have h1 := injOn_stripPoint hδ ⟨⟨by norm_num, by norm_num⟩, t.2⟩ hz ((κ i).injective ht)
  exact h0 (congrArg Prod.fst h1).symm

end StripLift

namespace IsCuspedCover

variable (h : IsCuspedCover (G := G) p q e j cusp k) {κ : ι → Strip S} {δ : I}

include h

/-- The points of a strip off its ends are not on the free boundary. -/
theorem strip_notMem (i : ι) {z : ℝ × ℝ} (hz : z ∈ stripSquare) :
    j ((κ i).toFun (stripPoint δ z)) ∉ P := by
  rw [h.mem_iff]
  intro hb
  have h1 := (κ i).isLocalDiffeomorph.preimage_boundary (by simp)
  have h2 := (stripPoint_mem_boundary_iff δ (Ioo_subset_Icc_self hz.2)).1 (h1.le hb)
  rcases h2 with h2 | h2
  · exact hz.2.1.ne' h2
  · exact hz.2.2.ne h2

theorem toCover_eq [Nonempty E] (l : StripLift q j κ δ) {z : ℝ × ℝ} (hz : z ∈ stripSquare) :
    e (l.toCover e z) = l.2.1 z := by
  have h1 : l.2.1 z ∈ range e := by
    rw [h.range_eq, mem_preimage, l.2.2]
    exact h.strip_notMem l.1 hz
  exact Function.invFun_eq h1

/-- Every strip has a lift through every point over it. -/
theorem exists_stripLift (i : ι) {z : ℝ × ℝ} {y : X}
    (hy : q y = j ((κ i).toFun (stripPoint δ z))) :
    ∃ l : StripLift q j κ δ, l.1 = i ∧ l.2.1 z = y := by
  let F : C(ℝ × ℝ, W) := ⟨fun z => j ((κ i).toFun (stripPoint δ z)),
    h.isOpenEmbedding_surface.continuous.comp
      ((κ i).isLocalDiffeomorph.contMDiff.continuous.comp (continuous_stripPoint δ))⟩
  obtain ⟨f, ⟨hf0, hf⟩, -⟩ :=
    h.isQuotientCoveringMap.isCoveringMap.existsUnique_continuousMap_lifts F z y hy
  exact ⟨⟨i, f, fun z => congrFun hf z⟩, rfl, hf0⟩

/-- The ends of the strips are on the free boundary. -/
theorem strip_mem (l : StripLift q j κ δ) (s : ℝ) {t : ℝ} (ht : t = 0 ∨ t = 1) :
    q (l.2.1 (s, t)) ∈ P := by
  rw [l.2.2, h.mem_iff]
  refine ((κ l.1).isLocalDiffeomorph.preimage_boundary (by simp)).ge ?_
  refine (stripPoint_mem_boundary_iff δ ?_).2 ht
  rcases ht with rfl | rfl <;> norm_num

/-- An end of a strip is in one component of the free boundary. -/
theorem cusp_strip (l : StripLift q j κ δ) (s : ℝ) {t : ℝ} (ht : t = 0 ∨ t = 1) :
    k (l.2.1 (s, t)) = k (l.2.1 (0, t)) := by
  rw [h.eq_iff _ _ (h.strip_mem l s ht) (h.strip_mem l 0 ht)]
  refine ⟨⟨⟨fun r => l.2.1 ((1 - r) * s, t), by fun_prop⟩, by simp, by simp⟩, fun r => ?_⟩
  exact h.strip_mem l _ ht

/-- The regions between the lifts of the arcs are over the complement of the arcs. -/
theorem diff_midLine_eq [Nonempty E] :
    {v | (p v).1 ∈ range j} \ ⋃ l : StripLift q j κ δ, midLine (l.toCover e) = offArcs p j κ := by
  have hpe : ∀ v, q (e v) = (p v).1 := h.proj_eq
  ext v
  constructor
  · rintro ⟨⟨s, hs⟩, hv⟩
    refine ⟨s, fun hsa => hv ?_, hs⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hsa
    obtain ⟨l, -, hl⟩ := h.exists_stripLift (κ := κ) (δ := δ) i (z := (0, (t : ℝ))) (y := e v) (by
      rw [hpe, ← hs, StripLift.arc_projIcc, projIcc_val])
    have ht : ((0, (t : ℝ)) : ℝ × ℝ) ∈ stripSquare := by
      refine ⟨by norm_num, lt_of_le_of_ne t.2.1 fun h0 => ?_, lt_of_le_of_ne t.2.2 fun h1 => ?_⟩
      · refine (p v).2 ?_
        rw [← hs, h.mem_iff, show t = 0 from Subtype.ext h0.symm]
        exact (κ i).arc.2.1
      · refine (p v).2 ?_
        rw [← hs, h.mem_iff, show t = 1 from Subtype.ext h1]
        exact (κ i).arc.2.2
    refine mem_iUnion.2 ⟨l, (0, t), ⟨ht, rfl⟩, h.isOpenEmbedding.injective ?_⟩
    rw [h.toCover_eq l ht, hl]
  · rintro ⟨s, hs, hsv⟩
    refine ⟨⟨s, hsv⟩, fun hv => hs ?_⟩
    obtain ⟨l, ⟨u, t⟩, ⟨hz, rfl : u = 0⟩, rfl⟩ := mem_iUnion.1 hv
    refine mem_iUnion.2 ⟨l.1, projIcc 0 1 zero_le_one t, ?_⟩
    rw [← StripLift.arc_projIcc (δ := δ)]
    refine h.isOpenEmbedding_surface.injective ?_
    rw [hsv, ← hpe, h.toCover_eq l hz, l.2.2]

/-- **The lifts of disjoint arcs are a family of walls.** -/
theorem isWallFamily [Nonempty E] [T2Space S] [Finite ι] (hp : Continuous p) (hδ : δ ≠ 0)
    (hκ : ∀ i i' z, (κ i).toFun (stripPoint δ z) ∈ range (κ i').arc.1 → i = i') :
    IsWallFamily cusp {v | (p v).1 ∈ range j} (fun l : StripLift q j κ δ => l.toCover e)
      (fun l => k (l.2.1 (0, 0))) fun l => k (l.2.1 (0, 1)) := by
  have hj := h.isOpenEmbedding_surface
  have hqc := h.isQuotientCoveringMap.isCoveringMap
  have hlim : ∀ (l : StripLift q j κ δ) (t : ℝ) (F : Filter ℝ), t = 0 ∨ t = 1 → F ≤ 𝓝 t →
      (∀ᶠ u in F, u ∈ Ioo (0 : ℝ) 1) →
      Tendsto (fun u => l.toCover e (0, u)) F (cusp (k (l.2.1 (0, t)))) := by
    intro l t F ht hF hF'
    refine Tendsto.mono_right ?_ ((h.comap_le_iff _ (h.strip_mem l 0 ht) _).2 rfl)
    refine tendsto_comap_iff.2 ?_
    refine Tendsto.congr' (f₁ := fun u => l.2.1 (0, u)) ?_
      (((l.2.1.continuous.comp (Continuous.prodMk_right 0)).tendsto t).mono_left hF)
    filter_upwards [hF'] with u hu
    exact (h.toCover_eq l ⟨by norm_num, hu⟩).symm
  have hsq : stripSquare ⊆ Icc (-1) 1 ×ˢ Icc 0 1 :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  refine ⟨h.isPreconnected, ?_, fun l => ?_, fun l z hz w hw hzw => ?_, fun l z hz => ?_,
    fun l m z hz hm => ?_, fun l => ?_, fun l => ?_⟩
  · rw [h.diff_midLine_eq]
    exact (hj.isOpenMap _ (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (κ i).arc.1.continuous).isClosed).isOpen_compl).preimage
        (continuous_subtype_val.comp hp)
  · rw [h.isOpenEmbedding.isInducing.continuousOn_iff]
    exact l.2.1.continuous.continuousOn.congr fun z hz => h.toCover_eq l hz
  · have h1 : l.2.1 z = l.2.1 w := by rw [← h.toCover_eq l hz, hzw, h.toCover_eq l hw]
    have h2 := congrArg q h1
    rw [l.2.2, l.2.2] at h2
    exact injOn_stripPoint hδ (hsq hz) (hsq hw) ((κ l.1).injective (hj.injective h2))
  · refine ⟨(κ l.1).toFun (stripPoint δ z), ?_⟩
    rw [← h.proj_eq, h.toCover_eq l hz, l.2.2]
  · obtain ⟨⟨u, t⟩, ⟨hw, rfl : u = 0⟩, hzw⟩ := hm
    have h1 : m.2.1 (0, t) = l.2.1 z := by rw [← h.toCover_eq m hw, hzw, h.toCover_eq l hz]
    have h2 := congrArg q h1
    rw [l.2.2, m.2.2] at h2
    have h3 := hj.injective h2
    obtain ⟨i, f, hf⟩ := l
    obtain ⟨i', f', hf'⟩ := m
    obtain rfl : i = i' := hκ i i' z ⟨projIcc 0 1 zero_le_one t, by
      rw [← StripLift.arc_projIcc (δ := δ)]
      exact h3⟩
    have h4 := injOn_stripPoint hδ (hsq hw) (hsq hz) ((κ i).injective h3)
    have h5 : (f' : ℝ × ℝ → X) = f := hqc.eq_of_comp_eq f'.continuous f.continuous
      (funext fun w => (hf' w).trans (hf w).symm) z (h4 ▸ h1)
    obtain rfl : f' = f := DFunLike.coe_injective h5
    rfl
  · exact hlim l 0 _ (Or.inl rfl) nhdsWithin_le_nhds (Ioo_mem_nhdsGT zero_lt_one)
  · exact hlim l 1 _ (Or.inr rfl) nhdsWithin_le_nhds (Ioo_mem_nhdsLT zero_lt_one)

end IsCuspedCover

end StatementNotions.OpenModuli
