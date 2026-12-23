import Canon.Lemmas.Links3.Proofs.Skein.Tangles.Strips
import Canon.Bridge.Proofs.Skein.Marked.SmoothingMove

/-!
# Ribbons along framed points

The points which are reached by following the vectors of a set of framed points for a short time
form a ribbon along them.  The ribbon along a stated tangle is a thickening of the tangle, the
ribbon along framed points in a column is upright, and short ribbons stay near the framed points.

## Main definitions and results

* `Published3.Links.Tangles.ribbon E r K`: the ribbon of half width `r` along the framed points `K`.
* `Published3.Links.Tangles.IsFlowOut.eventually_isThickening`: thin ribbons along a stated tangle
  are thickenings of it.
* `Published3.Links.Tangles.IsFlowOut.ribbon_columnPiece`: ribbons in a column are upright.
* `Published3.Links.Tangles.IsFlowOut.eventually_disjoint_ribbon`: thin ribbons stay away from
  closed sets.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.Tangles

open Canon.Skein Skein.KRel

/-- A map which is continuous on a rectangle keeps its transversals away from a closed set near the
middle points which are away from the set. -/
theorem eventually_forall_notMem {M : Type*} [TopologicalSpace M] {f : ℝ × ℝ → M} {D : Set ℝ}
    (hD : IsCompact D) (hf : ContinuousOn f (D ×ˢ Icc (-1) 1)) {U Q : Set M} (hU : IsOpen U)
    (hQ : IsClosed Q) (hQU : Q ⊆ U) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ D, f (t, 0) ∉ U → ∀ s ∈ Icc (-1 : ℝ) 1, |s| ≤ δ → f (t, s) ∉ Q := by
  set C : Set (ℝ × ℝ) := (D ×ˢ Icc (-1) 1) ∩ f ⁻¹' Q ∩
    ((D ×ˢ Icc (-1) 1) ∩ (fun p : ℝ × ℝ => f (p.1, 0)) ⁻¹' Uᶜ) with hC
  have hB : IsCompact (D ×ˢ Icc (-1 : ℝ) 1) := hD.prod isCompact_Icc
  have hf0 : ContinuousOn (fun p : ℝ × ℝ => f (p.1, 0)) (D ×ˢ Icc (-1) 1) :=
    hf.comp (continuous_fst.prodMk continuous_const).continuousOn
      fun p hp => ⟨hp.1, by norm_num, by norm_num⟩
  have hCc : IsCompact C := by
    refine hB.of_isClosed_subset ?_ fun p hp => hp.1.1
    exact (hf.preimage_isClosed_of_isClosed hB.isClosed hQ).inter
      (hf0.preimage_isClosed_of_isClosed hB.isClosed hU.isClosed_compl)
  have himg : IsClosed ((fun p : ℝ × ℝ => |p.2|) '' C) :=
    (hCc.image (continuous_abs.comp continuous_snd)).isClosed
  have h0 : (0 : ℝ) ∉ (fun p : ℝ × ℝ => |p.2|) '' C := by
    rintro ⟨⟨t, s⟩, ⟨⟨hp, hpQ⟩, -, hpU⟩, e⟩
    obtain rfl : s = 0 := abs_eq_zero.1 e
    exact hpU (hQU hpQ)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 himg.isOpen_compl 0 h0
  filter_upwards [Ioo_mem_nhdsGT hδ] with η hη t ht htU s hs hsη hmem
  refine hball (show |s| ∈ Metric.ball (0 : ℝ) δ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_abs]
    exact hsη.trans_lt hη.2) ⟨(t, s), ⟨⟨⟨ht, hs⟩, hmem⟩, ⟨ht, hs⟩, htU⟩, rfl⟩

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The ribbon along a set of framed points: their vectors are followed for at most the time
`r`. -/
def ribbon (E : TangentBundle (𝓡∂ 2) F → F) (r : ℝ) (K : Set (FramedPoint F)) : Set (F × ℝ) :=
  {y | ∃ p ∈ K, ∃ s ∈ Icc (-1 : ℝ) 1, follow E (scale (r * s) p) = y}

/-- The ends with a given sign of the ribbon along a set of framed points with signed ends. -/
def ribbonEnds (E : TangentBundle (𝓡∂ 2) F → F) (r : ℝ) (K : Set (FramedPoint F))
    (e : Set ((F × ℝ) × ℤˣ)) (l : ℤˣ) : Set (F × ℝ) :=
  ribbon E r {p ∈ K | (p.proj, l) ∈ e}

theorem ribbon_union (E : TangentBundle (𝓡∂ 2) F → F) (r : ℝ) (K K' : Set (FramedPoint F)) :
    ribbon E r (K ∪ K') = ribbon E r K ∪ ribbon E r K' := by
  ext y
  simp [ribbon, or_and_right, exists_or]

theorem ribbon_mono (E : TangentBundle (𝓡∂ 2) F → F) (r : ℝ) {K K' : Set (FramedPoint F)}
    (h : K ⊆ K') : ribbon E r K ⊆ ribbon E r K' :=
  fun _ ⟨p, hp, hy⟩ => ⟨p, h hp, hy⟩

variable [IsManifold (𝓡∂ 2) ∞ F] {w : F → ℝ} {E : TangentBundle (𝓡∂ 2) F → F}

/-- The vertical vectors are followed vertically. -/
theorem IsFlowOut.follow_vertical (hE : IsFlowOut w E) (x : F × ℝ) (k v : ℝ) :
    follow E (scale k (⟨x, ((0 : EuclideanSpace ℝ (Fin 2)), v)⟩ : FramedPoint F)) =
      (x.1, x.2 + k * v) :=
  Prod.ext (hE.zero _ (smul_zero k)) rfl

/-- The points at most `r` above or below the points of a set in space. -/
def upright (r : ℝ) (A : Set (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | ∃ p ∈ A, ∃ s ∈ Icc (-1 : ℝ) 1, p + (r * s) • vertical = q}

/-- **Ribbons in a column are upright.** -/
theorem IsFlowOut.ribbon_columnPiece (hE : IsFlowOut w E)
    (π : EuclideanSpace ℝ (Fin 2) → F) (c ρ r : ℝ) (A : Set (EuclideanSpace ℝ (Fin 3))) :
    ribbon E r (columnPiece (π ∘ planePoint) c ρ A) =
      column (π ∘ planePoint) c ρ '' upright r A := by
  have key : ∀ (p : EuclideanSpace ℝ (Fin 3)) (s : ℝ),
      follow E (scale (r * s) (⟨column (π ∘ planePoint) c ρ p,
        ((0 : EuclideanSpace ℝ (Fin 2)), ρ)⟩ : FramedPoint F)) =
        column (π ∘ planePoint) c ρ (p + (r * s) • vertical) := fun p s => by
    rw [hE.follow_vertical]
    refine Prod.ext (congrArg π ?_) ?_
    · ext i
      fin_cases i <;> simp [planePoint, vertical]
    · simp [column, vertical]
      ring
  ext y
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, s, hs, rfl⟩
    exact ⟨_, ⟨p, hp, s, hs, rfl⟩, (key p s).symm⟩
  · rintro ⟨_, ⟨p, hp, s, hs, rfl⟩, rfl⟩
    exact ⟨_, ⟨p, hp, rfl⟩, s, hs, key p s⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The points of the bands traced out by framed loops and arcs are those of the ribbon. -/
theorem bandSystemSet_strip_eq_ribbon (E : TangentBundle (𝓡∂ 2) F → F) (r : ℝ) {n m : ℕ}
    (loop : Fin n → ℝ → FramedPoint F) (arc : Fin m → ℝ → FramedPoint F) :
    Skein.bandSystemSet (fun i => strip E r (loop i)) (fun j => strip E r (arc j)) =
      ribbon E r ((⋃ i, range (loop i)) ∪ ⋃ j, arc j '' Icc 0 1) :=
  bandSystemSet_strip E r loop arc

/-- There is one framed point of a tangle over each point. -/
theorem eq_of_mem_support {α : Canon.Skein.StatedTangle F} {p q : FramedPoint F}
    (hp : p ∈ α.support) (hq : q ∈ α.support) (h : p.proj = q.proj) : p = q := by
  have hα := α.isTangleBand
  rcases hp with hp | hp <;> rcases hq with hq | hq <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hp <;>
    obtain ⟨j, hj⟩ := mem_iUnion.1 hq
  · obtain ⟨s, rfl⟩ := hi
    obtain ⟨t, rfl⟩ := hj
    obtain ⟨rfl, n, hn⟩ := hα.loops.injective i j s t h
    rw [hn]
    exact ((hα.loops.periodic i).int_mul n s).symm.trans (by simp)
  · obtain ⟨s, rfl⟩ := hi
    obtain ⟨t, ht, rfl⟩ := hj
    exact absurd h (hα.disjoint i j s t ht)
  · obtain ⟨s, hs, rfl⟩ := hi
    obtain ⟨t, rfl⟩ := hj
    exact absurd h.symm (hα.disjoint j i t s hs)
  · obtain ⟨s, hs, rfl⟩ := hi
    obtain ⟨t, ht, rfl⟩ := hj
    obtain ⟨rfl, rfl⟩ := hα.injective i j s hs t ht h
    rfl

/-- The signed ends of the bands traced out by the vectors of a stated tangle. -/
theorem bandEnds_strip (E : TangentBundle (𝓡∂ 2) F → F) (r : ℝ) (α : Canon.Skein.StatedTangle F) :
    (Skein.bandEnds (fun j => strip E r (α.arc j)) fun j b => α.state (j, b)) =
      ribbonEnds E r α.support α.statedEnds := by
  have hmem : ∀ j b, α.arc j (endTime b) ∈ α.support := fun j b =>
    .inr (mem_iUnion.2 ⟨j, _, by cases b <;> simp [endTime], rfl⟩)
  funext l
  ext y
  constructor
  · rintro ⟨j, s, hs, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨_, ⟨hmem j false, ⟨(j, false), rfl⟩⟩, s, hs, rfl⟩
    · exact ⟨_, ⟨hmem j true, ⟨(j, true), rfl⟩⟩, s, hs, rfl⟩
  · rintro ⟨p, ⟨hp, ⟨j, b⟩, e⟩, s, hs, rfl⟩
    obtain ⟨e1, rfl⟩ := Prod.ext_iff.1 e
    obtain rfl := eq_of_mem_support hp (hmem j b) e1.symm
    cases b
    · exact ⟨j, s, hs, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨j, s, hs, .inr ⟨rfl, rfl⟩⟩

variable [T2Space F]

/-- **Thin ribbons along a stated tangle are thickenings of it.** -/
theorem IsFlowOut.eventually_isThickening (hE : IsFlowOut w E) (α : Canon.Skein.StatedTangle F)
    (hα : ∀ p ∈ α.support, w p.proj.1 = 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ T : Skein.StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ,
      IsThickening α T ∧ T.1 = (ribbon E r α.support, ribbonEnds E r α.support α.statedEnds) := by
  obtain ⟨ε, hε, h⟩ := hE.exists_pos_isThickening α hα
  filter_upwards [Ioc_mem_nhdsGT hε] with r hr
  obtain ⟨hP, hT⟩ := h r hr.1 hr.2
  exact ⟨_, hT, Prod.ext (bandSystemSet_strip_eq_ribbon E r _ _) (bandEnds_strip E r α)⟩

/-- Framed loops and arcs trace out the bands of a tangle. -/
theorem IsFlowOut.eventually_isTangleParam (hE : IsFlowOut w E) {X : Set F} {n m : ℕ}
    {loop : Fin n → ℝ → FramedPoint F} {arc : Fin m → ℝ → FramedPoint F}
    (h : IsFramedTangle X loop arc) (hl : ∀ i t, w (loop i t).proj.1 = 1)
    (ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, w (arc j t).proj.1 = 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Skein.IsTangleParam (𝓡∂ 2) X (fun i => strip E r (loop i))
      fun j => strip E r (arc j) := by
  obtain ⟨ε, hε, h⟩ := hE.exists_pos_isAlong_strip h hl ha
  filter_upwards [Ioc_mem_nhdsGT hε] with r hr
  exact (h r hr.1 hr.2).1

/-- **Thin ribbons stay away from closed sets.** -/
theorem IsFlowOut.eventually_disjoint_ribbon (hE : IsFlowOut w E) (α : Canon.Skein.StatedTangle F)
    (hα : ∀ p ∈ α.support, w p.proj.1 = 1) {U Q : Set (F × ℝ)} (hU : IsOpen U) (hQ : IsClosed Q)
    (hQU : Q ⊆ U) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Disjoint (ribbon E r {p ∈ α.support | p.proj ∉ U}) Q := by
  obtain ⟨ε, hε, h⟩ := hE.exists_pos_isThickening α hα
  obtain ⟨hP, -⟩ := h ε hε le_rfl
  have h0 : ∀ p : FramedPoint F, follow E (scale (ε * 0) p) = p.proj := fun p => by
    rw [mul_zero, hE.follow_scale_zero]
  have hloop : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, strip E ε (α.loop i) (t, 0) ∉ U →
      ∀ s ∈ Icc (-1 : ℝ) 1, |s| ≤ δ → strip E ε (α.loop i) (t, s) ∉ Q :=
    eventually_all.2 fun i => eventually_forall_notMem isCompact_Icc
      (hP.1.1.1 i).continuous.continuousOn hU hQ hQU
  have harc : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, strip E ε (α.arc j) (t, 0) ∉ U →
      ∀ s ∈ Icc (-1 : ℝ) 1, |s| ≤ δ → strip E ε (α.arc j) (t, s) ∉ Q :=
    eventually_all.2 fun j => eventually_forall_notMem isCompact_Icc
      (hP.1.2.1 j).continuousOn hU hQ hQU
  obtain ⟨δ, hδ, h1, h2⟩ : ∃ δ > (0 : ℝ), (∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      strip E ε (α.loop i) (t, 0) ∉ U → ∀ s ∈ Icc (-1 : ℝ) 1, |s| ≤ δ →
        strip E ε (α.loop i) (t, s) ∉ Q) ∧ ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      strip E ε (α.arc j) (t, 0) ∉ U → ∀ s ∈ Icc (-1 : ℝ) 1, |s| ≤ δ →
        strip E ε (α.arc j) (t, s) ∉ Q := by
    obtain ⟨δ, h, h'⟩ := ((hloop.and harc).and self_mem_nhdsWithin).exists
    exact ⟨δ, h', h⟩
  have hm : 0 < ε * min δ 1 := mul_pos hε (lt_min hδ one_pos)
  filter_upwards [Ioc_mem_nhdsGT hm] with r hr
  rw [Set.disjoint_left]
  rintro y ⟨p, ⟨hp, hpU⟩, s, hs, rfl⟩
  have hrs : |r * s / ε| ≤ min δ 1 := by
    rw [abs_div, abs_mul, abs_of_pos hε, abs_of_pos hr.1, div_le_iff₀ hε]
    have := abs_le.2 hs
    nlinarith [hr.1, hr.2]
  have hrs' : r * s / ε ∈ Icc (-1 : ℝ) 1 := abs_le.1 (hrs.trans (min_le_right _ _))
  have e : ε * (r * s / ε) = r * s := by field_simp
  rcases hp with hp | hp
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    have hfr : α.loop i (Int.fract t) = α.loop i t := by
      have := (α.isTangleBand.loops.periodic i).sub_int_mul_eq (x := t) ⌊t⌋
      rwa [mul_one] at this
    have := h1 i (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
      (by
        show follow E (scale (ε * 0) _) ∉ U
        rw [h0, hfr]
        exact hpU) _ hrs' (hrs.trans (min_le_left _ _))
    rwa [strip, e, hfr] at this
  · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hp
    have := h2 j t ht (by
        show follow E (scale (ε * 0) _) ∉ U
        rw [h0]
        exact hpU) _ hrs' (hrs.trans (min_le_left _ _))
    rwa [strip, e] at this

end Published3.Links.Tangles
