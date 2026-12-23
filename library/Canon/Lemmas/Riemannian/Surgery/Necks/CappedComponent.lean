/-
Two separated caps in one connected set covered by necks and caps.
-/
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.Clopen

/-!
# Capped components

A space with a function `f`, thought of as the scalar curvature, and neck charts `S² × ℝ → X` on
each of which `f` is comparable to a scale, such that a middle slice which meets another chart
near its middle is a nearly constant graph there. Caps are compact connected sets bounded by
middle slices, with `f` comparable to the scale of the neck.

If a connected set on which `f` is large contains points of two caps, the caps around the first
missing the second, and necks, caps and components on which `f` varies little cover where `f` is
large, then `f` is large on the whole component: one cannot reach a second cap from a first one
through necks without closing the component up.

* `NecksCaps.IsNeckSystem`: the necks.
* `NecksCaps.connectedComponent_subset_of_two_caps`: the statement.

Route: the compact connected sets that contain the first point, miss the second cap and are
bounded by one middle slice have interiors that cover the connected set, since such a set grows
across any neck; a cap met on the way either swallows the set or closes the component.
-/

open Set Metric Topology

noncomputable section

namespace NecksCaps

private abbrev S2 : Set (EuclideanSpace ℝ (Fin 3)) := sphere 0 1

variable {X : Type*} [TopologicalSpace X] {J : Type*}

/-- Neck charts with scales: `f` is comparable to the scale on each chart, and a middle slice
through a point of height at most `7` of another chart is a graph there which differs from that
height by less than `1`. -/
structure IsNeckSystem (c : J → S2 × ℝ → X) (f : X → ℝ) (q : J → ℝ) : Prop where
  /-- The charts are open embeddings. -/
  isOpenEmbedding : ∀ j, IsOpenEmbedding (c j)
  /-- The function is comparable to the scale. -/
  scale : ∀ j p, q j / 2 ≤ f (c j p) ∧ f (c j p) ≤ 2 * q j
  /-- Middle slices near the middle are graphs. -/
  exists_graph : ∀ j k p, |p.2| ≤ 7 → c j p ∈ (range fun v => c k (v, 0)) →
    ∃ u : S2 → ℝ, Continuous u ∧ (∀ v, |u v - p.2| < 1) ∧
      (range fun v => c k (v, 0)) = range fun v => c j (v, u v)

/-- The component of a point of a closed set with empty frontier lies in the set. -/
theorem connectedComponent_subset_of_frontier_eq_empty {D : Set X} {x : X} (hx : x ∈ D)
    (h : frontier D = ∅) : connectedComponent x ⊆ D :=
  (isClopen_iff_frontier_eq_empty.2 h).connectedComponent_subset hx

/-- A preconnected set that misses the frontier of a set lies in its interior or outside it. -/
theorem subset_interior_or_disjoint {D S : Set X} (hS : IsPreconnected S)
    (hSD : Disjoint S (frontier D)) : S ⊆ interior D ∨ Disjoint S D := by
  have hsub : S ⊆ interior D ∪ (closure D)ᶜ := fun y hy => by
    by_contra h
    simp only [mem_union, mem_compl_iff, not_or, not_not] at h
    exact disjoint_left.1 hSD hy ⟨h.2, h.1⟩
  have hdis : Disjoint (interior D) (closure D)ᶜ :=
    disjoint_compl_right.mono_left (interior_subset.trans subset_closure)
  rcases isPreconnected_iff_subset_of_disjoint.1 hS _ _ isOpen_interior
    isClosed_closure.isOpen_compl hsub (by rw [hdis.inter_eq, inter_empty]) with h | h
  · exact Or.inl h
  · exact Or.inr (disjoint_left.2 fun y hy hyD => h hy (subset_closure hyD))

/-- If the boundary slice of a connected set lies inside a second one, then so does the set, or
the two fill up a component. -/
theorem subset_interior_or_component_subset_union {D K T S : Set X} {x : X} (hD : IsClosed D)
    (hDc : IsPreconnected D) (hx : x ∈ D) (hT : frontier D ⊆ T)
    (hS : frontier K ⊆ S) (hSc : IsPreconnected S) (hTS : Disjoint T S) (hTK : T ⊆ interior K) :
    D ⊆ interior K ∨ connectedComponent x ⊆ D ∪ K := by
  rcases eq_empty_or_nonempty (frontier D) with h0 | ⟨z, hz⟩
  · exact Or.inr ((connectedComponent_subset_of_frontier_eq_empty hx h0).trans subset_union_left)
  by_cases hDK : D ⊆ interior K
  · exact Or.inl hDK
  refine Or.inr (connectedComponent_subset_of_frontier_eq_empty (Or.inl hx) ?_)
  obtain ⟨y, hyD, hyK⟩ : (D ∩ frontier K).Nonempty := by
    by_contra h
    rcases subset_interior_or_disjoint hDc
      (disjoint_left.2 fun y hy hy' => h ⟨y, hy, hy'⟩) with h' | h'
    · exact hDK h'
    · exact disjoint_left.1 h' (hD.frontier_subset hz) (interior_subset (hTK (hT hz)))
  have hSD : S ⊆ interior D := by
    refine (subset_interior_or_disjoint hSc (hTS.symm.mono_right hT)).resolve_right fun h => ?_
    exact disjoint_left.1 h (hS hyK) hyD
  refine eq_empty_iff_forall_notMem.2 fun w hw => ?_
  rcases frontier_union_subset D K hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [closure_compl] at h2
    exact h2 (hTK (hT h1))
  · rw [closure_compl] at h1
    exact h1 (hSD (hS h2))

/-- The part of a product above a graph is preconnected. -/
theorem isPreconnected_above {u : S2 → ℝ} (hu : Continuous u) :
    IsPreconnected {p : S2 × ℝ | u p.1 < p.2} := by
  have : PreconnectedSpace S2 := Subtype.preconnectedSpace (isPreconnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
  have h : range (fun q : S2 × ℝ => (q.1, u q.1 + Real.exp q.2)) = {p | u p.1 < p.2} := by
    refine subset_antisymm ?_ fun p hp => ⟨(p.1, Real.log (p.2 - u p.1)), ?_⟩
    · rintro _ ⟨q, rfl⟩
      show u q.1 < u q.1 + _
      linarith [Real.exp_pos q.2]
    · show (p.1, u p.1 + Real.exp (Real.log (p.2 - u p.1))) = p
      rw [Real.exp_log (by simpa using hp)]
      exact Prod.ext rfl (by ring)
  exact h ▸ isPreconnected_range (by fun_prop)

/-- The part of a product below a graph is preconnected. -/
theorem isPreconnected_below {u : S2 → ℝ} (hu : Continuous u) :
    IsPreconnected {p : S2 × ℝ | p.2 < u p.1} := by
  have h : (fun p : S2 × ℝ => (p.1, -p.2)) '' {p | -u p.1 < p.2} = {p | p.2 < u p.1} := by
    ext ⟨v, t⟩
    simp only [mem_image, mem_ofPred_eq, Prod.mk.injEq, Prod.exists]
    exact ⟨fun ⟨a, b, hab, hv, ht⟩ => by subst hv; linarith,
      fun ht => ⟨v, -t, by linarith, rfl, by ring⟩⟩
  exact h ▸ (isPreconnected_above hu.neg).image _ (by fun_prop)

/-- A slice of a chart is preconnected. -/
theorem isPreconnected_slice {d : S2 × ℝ → X} (hd : Continuous d) :
    IsPreconnected (range fun v => d (v, 0)) := by
  have : PreconnectedSpace S2 := Subtype.preconnectedSpace (isPreconnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
  exact isPreconnected_range (hd.comp (continuous_id.prodMk continuous_const))

/-- A compact connected set bounded by a graph in a chart fills up a component or lies on one side
of the graph. -/
theorem component_subset_or_side {d : S2 × ℝ → X} (hd : IsOpenEmbedding d) {u : S2 → ℝ}
    (hu : Continuous u) {D : Set X} (hD : IsClosed D) (hDc : IsPreconnected D) {x : X}
    (hx : x ∈ interior D) (hfr : frontier D ⊆ range fun v => d (v, u v)) :
    connectedComponent x ⊆ D ∨
    (d '' {p | p.2 < u p.1} ⊆ interior D ∧ Disjoint (d '' {p | u p.1 < p.2}) D) ∨
    (d '' {p | u p.1 < p.2} ⊆ interior D ∧ Disjoint (d '' {p | p.2 < u p.1}) D) := by
  have hoff : ∀ S : Set (S2 × ℝ), IsPreconnected S → (∀ p ∈ S, p.2 ≠ u p.1) →
      d '' S ⊆ interior D ∨ Disjoint (d '' S) D := fun S hS hne => by
    refine subset_interior_or_disjoint (hS.image d hd.continuous.continuousOn)
      (disjoint_left.2 ?_)
    rintro _ ⟨p, hp, rfl⟩ hpf
    obtain ⟨v, hv⟩ := hfr hpf
    exact hne p hp (by rw [← hd.injective hv])
  rcases hoff _ (isPreconnected_below hu) (fun p hp => ne_of_lt hp) with hl | hl <;>
    rcases hoff _ (isPreconnected_above hu) (fun p hp => ne_of_gt hp) with hh | hh
  · -- both sides inside
    refine Or.inl (connectedComponent_subset_of_frontier_eq_empty (interior_subset hx) ?_)
    refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
    obtain ⟨v, rfl⟩ := hfr hz
    refine hz.2 (interior_maximal ?_ hd.isOpen_range (mem_range_self _))
    rintro _ ⟨⟨w, t⟩, rfl⟩
    rcases lt_trichotomy t (u w) with h | h | h
    · exact interior_subset (hl ⟨(w, t), h, rfl⟩)
    · subst h
      have hcl : (w, u w) ∈ closure {p : S2 × ℝ | p.2 < u p.1} := by
        refine mem_closure_of_tendsto (f := fun t : ℝ => (w, t)) (b := 𝓝[<] (u w)) ?_
          (eventually_nhdsWithin_of_forall fun t ht => ht)
        exact (tendsto_const_nhds (x := w)).prodMk_nhds
          ((Filter.tendsto_id).mono_left nhdsWithin_le_nhds)
      exact closure_minimal (hl.trans interior_subset) hD
        (image_closure_subset_closure_image hd.continuous ⟨_, hcl, rfl⟩)
    · exact interior_subset (hh ⟨(w, t), h, rfl⟩)
  · exact Or.inr (Or.inl ⟨hl, hh⟩)
  · exact Or.inr (Or.inr ⟨hh, hl⟩)
  · -- both sides outside
    refine Or.inl (connectedComponent_subset_of_frontier_eq_empty (interior_subset hx) ?_)
    refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
    have hon : ∀ p, d p ∈ D → p.2 = u p.1 := fun p hp => by
      rcases lt_trichotomy p.2 (u p.1) with h | h | h
      · exact (disjoint_left.1 hl ⟨p, h, rfl⟩ hp).elim
      · exact h
      · exact (disjoint_left.1 hh ⟨p, h, rfl⟩ hp).elim
    have hint : ∀ p, d p ∉ interior D := fun p hp => by
      have ho := (isOpen_interior (s := D)).preimage hd.continuous
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 ho p hp
      have h1 := hon p (interior_subset hp)
      have h2 := hon (p.1, p.2 + δ / 2) (interior_subset (hball (by
        rw [mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
        rw [abs_of_pos (by linarith)]
        linarith)))
      dsimp only at h2
      linarith
    have hclo : IsClosed (interior D) := by
      rw [← closure_subset_iff_isClosed]
      intro w hw
      by_contra hwi
      obtain ⟨v, rfl⟩ := hfr ⟨closure_mono interior_subset hw, hwi⟩
      obtain ⟨_, ⟨p, rfl⟩, hp⟩ := mem_closure_iff.1 hw _ hd.isOpen_range (mem_range_self _)
      exact hint p hp
    have hDi : D ⊆ interior D := hDc.subset_isClopen ⟨hclo, isOpen_interior⟩
      ⟨x, interior_subset hx, hx⟩
    exact hz.2 (hDi (hD.frontier_subset hz))

/-- The middle slice that bounds a compact connected set does not meet its interior, unless the
set fills up a component. -/
theorem notMem_interior_of_frontier_subset_graph {d : S2 × ℝ → X} (hd : IsOpenEmbedding d)
    {D : Set X} (hD : IsClosed D) (hDc : IsPreconnected D) {x : X} (hx : x ∈ interior D)
    (hfr : frontier D ⊆ range fun v => d (v, 0)) (hnot : ¬ connectedComponent x ⊆ D) (v : S2) :
    d (v, 0) ∉ interior D := fun hv => by
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.1 ((isOpen_interior (s := D)).preimage hd.continuous) (v, 0) hv
  have hmem : ∀ t : ℝ, |t| < δ → d (v, t) ∈ D := fun t ht => interior_subset (s := D) (hball (by
    rw [mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_eq_right (abs_nonneg _)]
    exact ht))
  rcases component_subset_or_side hd (u := fun _ => (0 : ℝ)) continuous_const hD hDc hx hfr with
    h | ⟨-, h⟩ | ⟨-, h⟩
  · exact hnot h
  · exact disjoint_left.1 h ⟨(v, δ / 2), show (0 : ℝ) < δ / 2 by linarith, rfl⟩
      (hmem _ (by rw [abs_of_pos (by linarith)]; linarith))
  · exact disjoint_left.1 h ⟨(v, -(δ / 2)), show -(δ / 2) < (0 : ℝ) by linarith, rfl⟩
      (hmem _ (by rw [abs_neg, abs_of_pos (by linarith)]; linarith))

variable [T2Space X]

/-- A set bounded by a graph grows up to a higher graph. -/
theorem exists_band {d : S2 × ℝ → X} (hd : IsOpenEmbedding d) {u w : S2 → ℝ} (hu : Continuous u)
    (hw : Continuous w) (huw : ∀ v, u v < w v) {D : Set X} (hD : IsCompact D)
    (hDc : IsPreconnected D) (hfr : frontier D ⊆ range fun v => d (v, u v))
    (hlow : d '' {p | p.2 < u p.1} ⊆ interior D) :
    ∃ D' : Set X, IsCompact D' ∧ IsPreconnected D' ∧ D ⊆ interior D' ∧
      d '' {p | p.2 < w p.1} ∩ d '' {p | u p.1 - 1 ≤ p.2} ⊆ interior D' ∧
      frontier D' ⊆ (range fun v => d (v, w v)) ∧
      D' ⊆ D ∪ d '' {p | u p.1 - 1 ≤ p.2 ∧ p.2 ≤ w p.1} := by
  have : PreconnectedSpace S2 := Subtype.preconnectedSpace (isPreconnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
  set B := d '' {p | u p.1 - 1 ≤ p.2 ∧ p.2 ≤ w p.1}
  have hP : range (fun q : S2 × Icc (0 : ℝ) 1 =>
      (q.1, u q.1 - 1 + q.2 * (w q.1 - (u q.1 - 1)))) =
      {p | u p.1 - 1 ≤ p.2 ∧ p.2 ≤ w p.1} := by
    refine subset_antisymm ?_ fun p hp => ?_
    · rintro _ ⟨⟨v, s, hs0, hs1⟩, rfl⟩
      have := huw v
      constructor <;> dsimp only <;> nlinarith
    · have hpos : 0 < w p.1 - (u p.1 - 1) := by linarith [huw p.1]
      refine ⟨(p.1, ⟨(p.2 - (u p.1 - 1)) / (w p.1 - (u p.1 - 1)), ?_, ?_⟩), ?_⟩
      · exact div_nonneg (by linarith [hp.1]) hpos.le
      · rw [div_le_one hpos]; linarith [hp.2]
      · exact Prod.ext rfl (by
          show u p.1 - 1 + _ / _ * _ = p.2
          rw [div_mul_cancel₀ _ hpos.ne']; ring)
  have hB : IsCompact B := by
    rw [show B = d '' _ from rfl, ← hP]
    exact (isCompact_range (by fun_prop)).image hd.continuous
  have hBc : IsPreconnected B := by
    rw [show B = d '' _ from rfl, ← hP]
    exact (isPreconnected_range (by fun_prop)).image d hd.continuous.continuousOn
  obtain ⟨v₀⟩ : Nonempty S2 := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hopen : d '' {p | p.2 < w p.1} ⊆ interior (D ∪ B) := by
    refine interior_maximal ?_ (hd.isOpenMap _ (isOpen_lt continuous_snd (hw.comp continuous_fst)))
    rintro _ ⟨p, hp, rfl⟩
    rcases lt_or_ge p.2 (u p.1 - 1) with h | h
    · exact Or.inl (interior_subset (hlow ⟨p, show p.2 < u p.1 by linarith, rfl⟩))
    · exact Or.inr ⟨p, ⟨h, le_of_lt hp⟩, rfl⟩
  have hDint : D ⊆ interior (D ∪ B) := by
    intro z hz
    by_cases hzi : z ∈ interior D
    · exact interior_mono subset_union_left hzi
    · obtain ⟨v, rfl⟩ := hfr ⟨subset_closure hz, hzi⟩
      exact hopen ⟨_, huw v, rfl⟩
  refine ⟨D ∪ B, hD.union hB, hDc.union' ⟨d (v₀, u v₀ - 1),
    interior_subset (hlow ⟨_, show u v₀ - 1 < u v₀ by linarith, rfl⟩),
    ⟨_, ⟨le_rfl, by linarith [huw v₀]⟩, rfl⟩⟩ hBc, hDint, inter_subset_left.trans hopen,
    fun z hz => ?_, subset_rfl⟩
  rcases (hD.union hB).isClosed.frontier_subset hz with h | ⟨p, ⟨-, hp⟩, rfl⟩
  · exact (hz.2 (hDint h)).elim
  · rcases hp.lt_or_eq with h | h
    · exact (hz.2 (hopen ⟨p, h, rfl⟩)).elim
    · exact ⟨p.1, congrArg d (Prod.ext rfl h.symm)⟩

variable {c : J → S2 × ℝ → X} {f : X → ℝ} {q : J → ℝ} {I : Type*} {body : I → Set X}
  {rim : I → J} {C Λ : ℝ}

/-- A compact connected set that contains `x` and misses `K₁`, bounded by a middle slice. -/
def IsCandidate (c : J → S2 × ℝ → X) (f : X → ℝ) (Λ : ℝ) (K₁ : Set X) (x : X) (D : Set X) :
    Prop :=
  IsCompact D ∧ IsPreconnected D ∧ x ∈ interior D ∧ D ⊆ {y | Λ < f y} ∧
    Disjoint D (interior K₁) ∧ ∃ j, frontier D ⊆ range fun v => c j (v, 0)

section Caps

variable (h : IsNeckSystem c f q) (hC : 1 ≤ C) (hΛ : 0 < Λ)
  (hbody : ∀ i, IsCompact (body i) ∧ IsPreconnected (body i) ∧
    frontier (body i) ⊆ (range fun v => c (rim i) (v, 0)) ∧
    ∀ w ∈ body i, q (rim i) / C ≤ f w ∧ f w ≤ C * q (rim i))
  (hcover : ∀ y, Λ < f y → (∃ j, y ∈ range fun v => c j (v, 0)) ∨
    (∃ i, y ∈ interior (body i)) ∨ ∀ z ∈ connectedComponent y, f y ≤ C * f z)
  {x z : X} {i₁ : I} (hz : z ∈ body i₁) (hsep : ∀ i, x ∈ body i → Disjoint (body i) (body i₁))

include hC hbody hcover hz hsep hΛ h in
/-- **A candidate grows across a neck**, or the component is high. -/
theorem exists_candidate_above {d : S2 × ℝ → X} (hd : IsOpenEmbedding d) {Q : ℝ}
    (hQ : 2 * C ^ 2 * Λ < Q) (hfd : ∀ p, Q / 2 ≤ f (d p) ∧ f (d p) ≤ 2 * Q)
    (hgd : ∀ k p, |p.2| ≤ 7 → d p ∈ (range fun v => c k (v, 0)) →
      ∃ u : S2 → ℝ, Continuous u ∧ (∀ v, |u v - p.2| < 1) ∧
        (range fun v => c k (v, 0)) = range fun v => d (v, u v))
    {D : Set X} (hD : IsCandidate c f Λ (body i₁) x D) (hz₁ : Λ < f z / C ^ 2) {u : S2 → ℝ}
    (hu : Continuous u) (hu2 : ∀ v, |u v| < 2) (hfr : frontier D ⊆ range fun v => d (v, u v))
    (hlow : d '' {p | p.2 < u p.1} ⊆ interior D) :
    connectedComponent x ⊆ {y | Λ < f y} ∨ ∃ D', IsCandidate c f Λ (body i₁) x D' ∧
      D ⊆ interior D' ∧ d '' (univ ×ˢ Icc (-2) 2) ⊆ interior D' := by
  obtain ⟨hDk, hDc, hxD, hDW, hDK, -⟩ := hD
  have hC0 : 0 < C := by linarith
  have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have hQΛ : 2 * Λ < Q := by
    have := mul_le_mul_of_nonneg_right hC2 hΛ.le
    linarith
  have hdW : range d ⊆ {y | Λ < f y} := by
    rintro _ ⟨p, rfl⟩
    show Λ < f (d p)
    linarith [(hfd p).1]
  obtain ⟨hK₁, hK₁c, hfr₁, hf₁⟩ := hbody i₁
  have hK₁W : body i₁ ⊆ {y | Λ < f y} := fun w hw => by
    show Λ < f w
    have a := (hf₁ z hz).2
    have b := (hf₁ w hw).1
    rw [div_le_iff₀ hC0] at b
    rw [lt_div_iff₀ (by positivity)] at hz₁
    by_contra hn
    push Not at hn
    have e1 := mul_le_mul_of_nonneg_left b hC0.le
    have e2 := mul_le_mul_of_nonneg_left hn (mul_pos hC0 hC0).le
    linarith
  obtain ⟨v₀⟩ : Nonempty S2 := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hslab : IsPreconnected (d '' univ ×ˢ Icc (-3 : ℝ) 6) := by
    have : PreconnectedSpace S2 := Subtype.preconnectedSpace (isPreconnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
    exact (isPreconnected_univ.prod isPreconnected_Icc).image d hd.continuous.continuousOn
  -- the second cap does not reach the slab, unless it closes the component
  by_cases hmeet : (d '' univ ×ˢ Icc (-3 : ℝ) 6 ∩ interior (body i₁)).Nonempty
  · refine Or.inl ?_
    obtain ⟨_, ⟨p, hp, rfl⟩, hp₁⟩ := hmeet
    have hlow' : d (v₀, -3) ∈ interior D :=
      hlow ⟨_, show (-3 : ℝ) < u v₀ by linarith [(abs_lt.1 (hu2 v₀)).1], rfl⟩
    obtain ⟨_, ⟨p', hp', rfl⟩, hp'₁⟩ :
        (d '' univ ×ˢ Icc (-3 : ℝ) 6 ∩ frontier (body i₁)).Nonempty := by
      by_contra hno
      rcases subset_interior_or_disjoint hslab (disjoint_left.2 fun y h1 h2 => hno ⟨y, h1, h2⟩)
        with h' | h'
      · exact disjoint_left.1 hDK (interior_subset hlow')
          (h' ⟨(v₀, -3), ⟨trivial, by norm_num⟩, rfl⟩)
      · exact disjoint_left.1 h' ⟨p, hp, rfl⟩ (interior_subset hp₁)
    obtain ⟨w, hw, hw1, hwS⟩ := hgd (rim i₁) p'
      (abs_le.2 ⟨by linarith [hp'.2.1], by linarith [hp'.2.2]⟩) (hfr₁ hp'₁)
    have hoff : ∀ S : Set (S2 × ℝ), IsPreconnected S → (∀ r ∈ S, r.2 ≠ w r.1) →
        d '' S ⊆ interior (body i₁) ∨ Disjoint (d '' S) (body i₁) := fun S hS hne => by
      refine subset_interior_or_disjoint (hS.image d hd.continuous.continuousOn)
        (disjoint_left.2 ?_)
      rintro _ ⟨r, hr, rfl⟩ hrf
      obtain ⟨v, hv⟩ := hwS.subset (hfr₁ hrf)
      exact hne r hr (by rw [← hd.injective hv])
    have hbelow : Disjoint (d '' {r | r.2 < w r.1}) (body i₁) := by
      refine (hoff _ (isPreconnected_below hw) fun r hr => ne_of_lt hr).resolve_left fun h' => ?_
      set t := min (u v₀) (w v₀) - 1
      exact disjoint_left.1 hDK
        (interior_subset (hlow ⟨(v₀, t), show t < u v₀ by
          linarith [min_le_left (u v₀) (w v₀)], rfl⟩))
        (h' ⟨(v₀, t), show t < w v₀ by linarith [min_le_right (u v₀) (w v₀)], rfl⟩)
    have habove : d '' {r | w r.1 < r.2} ⊆ interior (body i₁) := by
      refine (hoff _ (isPreconnected_above hw) fun r hr => ne_of_gt hr).resolve_right fun h' => ?_
      obtain ⟨δ, hδ, hball⟩ :=
        Metric.isOpen_iff.1 ((isOpen_interior (s := body i₁)).preimage hd.continuous) p hp₁
      rcases lt_trichotomy p.2 (w p.1) with h0 | h0 | h0
      · exact disjoint_left.1 hbelow ⟨p, h0, rfl⟩ (interior_subset hp₁)
      · refine disjoint_left.1 h' ⟨(p.1, p.2 + δ / 2), show w p.1 < p.2 + δ / 2 by linarith, rfl⟩
          (interior_subset (s := body i₁) (hball ?_))
        rw [mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _),
          abs_of_pos (by linarith)]
        linarith
      · exact disjoint_left.1 h' ⟨p, h0, rfl⟩ (interior_subset hp₁)
    have hw7 : ∀ v, w v < 15 / 2 := fun v => by linarith [(abs_lt.1 (hw1 v)).2, hp'.2.2]
    obtain ⟨D₁, hD₁, hD₁c, hDD₁, -, hfrD₁, hD₁sub⟩ := exists_band hd hu
      (continuous_const (y := (15 / 2 : ℝ))) (fun v => by linarith [(abs_lt.1 (hu2 v)).2])
      hDk hDc hfr hlow
    have hT : (range fun v => d (v, (15 / 2 : ℝ))) ⊆ interior (body i₁) := by
      rintro _ ⟨v, rfl⟩
      exact habove ⟨(v, 15 / 2), hw7 v, rfl⟩
    rcases subset_interior_or_component_subset_union hD₁.isClosed hD₁c
      (interior_subset (hDD₁ (interior_subset hxD))) hfrD₁ hfr₁
      (isPreconnected_slice (h.isOpenEmbedding _).continuous)
      (disjoint_left.2 fun y hy hy' => by
        obtain ⟨v, rfl⟩ := hy
        obtain ⟨v', hv'⟩ := hwS.subset hy'
        obtain ⟨rfl, h2⟩ := Prod.mk.inj (hd.injective hv')
        linarith [hw7 v']) hT with h' | h'
    · exact (disjoint_left.1 hDK (interior_subset hxD)
        (h' (interior_subset (hDD₁ (interior_subset hxD))))).elim
    · exact h'.trans (union_subset (hD₁sub.trans (union_subset hDW ((image_subset_range _ _).trans
        hdW))) hK₁W)
  -- a new boundary slice
  have hband : ∀ w : S2 → ℝ, (∀ v, w v < 6) →
      Disjoint (d '' {r | u r.1 - 1 ≤ r.2 ∧ r.2 ≤ w r.1}) (interior (body i₁)) := fun w hw => by
    refine disjoint_left.2 ?_
    rintro _ ⟨r, ⟨h1, h2⟩, rfl⟩ hr
    exact hmeet ⟨_, ⟨r, ⟨trivial, by linarith [(abs_lt.1 (hu2 r.1)).1],
      by linarith [hw r.1]⟩, rfl⟩, hr⟩
  have hgrow : ∀ w : S2 → ℝ, Continuous w → (∀ v, 5 / 2 < w v) → (∀ v, w v < 6) →
      ∃ D', IsCompact D' ∧ IsPreconnected D' ∧ D ⊆ interior D' ∧
        d '' univ ×ˢ Icc (-2) 2 ⊆ interior D' ∧ frontier D' ⊆ (range fun v => d (v, w v)) ∧
        D' ⊆ {y | Λ < f y} ∧ Disjoint D' (interior (body i₁)) := fun w hw hw5 hw6 => by
    obtain ⟨D', h1, h2, h3, h4, h5, h6⟩ := exists_band hd hu hw
      (fun v => by linarith [(abs_lt.1 (hu2 v)).2, hw5 v]) hDk hDc hfr hlow
    refine ⟨D', h1, h2, h3, ?_, h5,
      h6.trans (union_subset hDW ((image_subset_range _ _).trans hdW)),
      (disjoint_union_left.2 ⟨hDK, hband w hw6⟩).mono_left h6⟩
    rintro _ ⟨r, ⟨-, hr1, hr2⟩, rfl⟩
    rcases lt_or_ge r.2 (u r.1 - 1) with h0 | h0
    · exact h3 (interior_subset (hlow ⟨r, show r.2 < u r.1 by linarith, rfl⟩))
    · exact h4 ⟨⟨r, show r.2 < w r.1 by linarith [hw5 r.1], rfl⟩, r, h0, rfl⟩
  set p := d (v₀, 4)
  have hpΛ : Λ < f p := hdW (mem_range_self _)
  have hnext : ∀ k (r : S2 × ℝ), r.2 ∈ Icc (7 / 2 : ℝ) (9 / 2) →
      d r ∈ (range fun v => c k (v, 0)) →
      ∃ D', IsCandidate c f Λ (body i₁) x D' ∧
        D ⊆ interior D' ∧ d '' (univ ×ˢ Icc (-2) 2) ⊆ interior D' := by
    rintro k r ⟨hr1, hr2⟩ hrk
    obtain ⟨w, hw, hw1, hwS⟩ := hgd k r (abs_le.2 ⟨by linarith, by linarith⟩) hrk
    obtain ⟨D', h1, h2, h3, h4, h5, h6, h7⟩ := hgrow w hw
      (fun v => by linarith [(abs_lt.1 (hw1 v)).1]) (fun v => by linarith [(abs_lt.1 (hw1 v)).2])
    exact ⟨D', ⟨h1, h2, h3 (interior_subset hxD), h6, h7, k, hwS.symm ▸ h5⟩, h3, h4⟩
  rcases hcover p hpΛ with ⟨k, hk⟩ | ⟨i, hi⟩ | hpos
  · exact Or.inr (hnext k (v₀, 4) ⟨by norm_num, by norm_num⟩ hk)
  · obtain ⟨hKk, hKc, hKfr, hKf⟩ := hbody i
    by_cases hrim : (d '' univ ×ˢ Icc (7 / 2 : ℝ) (9 / 2) ∩ frontier (body i)).Nonempty
    · obtain ⟨_, ⟨r, hr, rfl⟩, hr'⟩ := hrim
      exact Or.inr (hnext (rim i) r hr.2 (hKfr hr'))
    have hin : d '' univ ×ˢ Icc (7 / 2 : ℝ) (9 / 2) ⊆ interior (body i) := by
      have : PreconnectedSpace S2 := Subtype.preconnectedSpace (isPreconnected_sphere
        (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
      refine (subset_interior_or_disjoint ((isPreconnected_univ.prod isPreconnected_Icc).image d
        hd.continuous.continuousOn) (disjoint_left.2 fun y h1 h2 => hrim ⟨y, h1, h2⟩)).resolve_right
        fun h' => ?_
      exact disjoint_left.1 h' ⟨(v₀, 4), ⟨trivial, by norm_num⟩, rfl⟩ (interior_subset hi)
    by_cases hS : Disjoint (range fun v => d (v, (4 : ℝ))) (range fun v => c (rim i) (v, 0))
    · obtain ⟨D', h1, h2, h3, h4, h5, h6, -⟩ := hgrow (fun _ => 4) continuous_const
        (fun _ => by norm_num) (fun _ => by norm_num)
      have hKW : body i ⊆ {y | Λ < f y} := fun w hw => by
        show Λ < f w
        have a := (hKf p (interior_subset hi)).2
        have b := (hKf w hw).1
        have e : Q / 2 ≤ f p := (hfd (v₀, 4)).1
        rw [div_le_iff₀ hC0] at b
        by_contra hn
        push Not at hn
        have e1 := mul_le_mul_of_nonneg_left b hC0.le
        have e2 := mul_le_mul_of_nonneg_left hn (mul_pos hC0 hC0).le
        linarith
      rcases subset_interior_or_component_subset_union h1.isClosed h2
        (interior_subset (h3 (interior_subset hxD))) h5 hKfr
        (isPreconnected_slice (h.isOpenEmbedding _).continuous) hS (by
          rintro _ ⟨v, rfl⟩
          exact hin ⟨(v, 4), ⟨trivial, by norm_num⟩, rfl⟩) with h' | h'
      · refine Or.inr ⟨body i, ⟨hKk, hKc, h' (interior_subset (h3 (interior_subset hxD))), hKW,
          ?_, rim i, hKfr⟩, (h3.trans interior_subset).trans h', h4.trans
            (interior_subset.trans h')⟩
        exact (hsep _
          (interior_subset (h' (interior_subset (h3 (interior_subset hxD)))))).mono_right
            interior_subset
      · exact Or.inl (h'.trans (union_subset h6 hKW))
    · obtain ⟨_, ⟨v, rfl⟩, hv⟩ := not_disjoint_iff.1 hS
      exact Or.inr (hnext (rim i) (v, 4) ⟨by norm_num, by norm_num⟩ hv)
  · refine Or.inl fun y hy => ?_
    have hxp : connectedComponent x = connectedComponent p := by
      refine connectedComponent_eq ?_
      obtain ⟨D', -, h2, h3, -, -, -, -⟩ := hgrow (fun _ => 5) continuous_const
        (fun _ => by norm_num) (fun _ => by norm_num)
      have : PreconnectedSpace S2 := Subtype.preconnectedSpace (isPreconnected_sphere
        (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
      have hr : IsPreconnected (range d) := isPreconnected_range hd.continuous
      exact (hDc.union' ⟨_, interior_subset (hlow ⟨(v₀, u v₀ - 1),
        show u v₀ - 1 < u v₀ by linarith, rfl⟩), mem_range_self _⟩ hr).subset_connectedComponent
          (Or.inl (interior_subset hxD)) (Or.inr (mem_range_self _))
    have b := hpos y (hxp ▸ hy)
    have e : Q / 2 ≤ f p := (hfd (v₀, 4)).1
    show Λ < f y
    by_contra hn
    push Not at hn
    have e2 := mul_le_mul_of_nonneg_left hn hC0.le
    have e3 := mul_le_mul_of_nonneg_right (show C ≤ C ^ 2 by nlinarith) hΛ.le
    linarith

include hC hbody hcover hz hsep hΛ h in
/-- A candidate bounded by a graph near the middle of a chart grows over that middle, or the
component is high. -/
theorem exists_candidate_over {k : J} (hQ : 2 * C ^ 2 * Λ < q k) {D : Set X}
    (hD : IsCandidate c f Λ (body i₁) x D) (hz₁ : Λ < f z / C ^ 2) {u : S2 → ℝ}
    (hu : Continuous u) (hu2 : ∀ v, |u v| < 2) (hfr : frontier D ⊆ range fun v => c k (v, u v)) :
    connectedComponent x ⊆ {y | Λ < f y} ∨ ∃ D', IsCandidate c f Λ (body i₁) x D' ∧
      D ⊆ interior D' ∧ c k '' (univ ×ˢ Icc (-2) 2) ⊆ interior D' := by
  rcases component_subset_or_side (h.isOpenEmbedding k) hu hD.1.isClosed hD.2.1 hD.2.2.1 hfr with
    h' | ⟨hlow, -⟩ | ⟨hlow, -⟩
  · exact Or.inl (h'.trans hD.2.2.2.1)
  · exact exists_candidate_above h hC hΛ hbody hcover hz hsep (h.isOpenEmbedding k) hQ (h.scale k)
      (fun k' p hp => h.exists_graph k k' p hp) hD hz₁ hu hu2 hfr hlow
  · -- turn the chart round
    set d : S2 × ℝ → X := fun p => c k (p.1, -p.2) with hd
    have hflip : ∀ g : S2 → ℝ, (range fun v => d (v, -g v)) = range fun v => c k (v, g v) :=
      fun g => by simp [hd]
    have himg : ∀ s : Set (S2 × ℝ), d '' s = c k '' ((fun p : S2 × ℝ => (p.1, -p.2)) '' s) :=
      fun s => by rw [image_image]
    have e1 : (fun p : S2 × ℝ => (p.1, -p.2)) '' {p | p.2 < -u p.1} = {p | u p.1 < p.2} := by
      ext ⟨v, t⟩
      simp only [mem_image, mem_ofPred_eq, Prod.mk.injEq, Prod.exists]
      exact ⟨fun ⟨a, b, hb, ha, ht⟩ => by subst ha; linarith,
        fun ht => ⟨v, -t, by linarith, rfl, neg_neg t⟩⟩
    have e3 : (fun p : S2 × ℝ => (p.1, -p.2)) '' (univ ×ˢ Icc (-2) 2) = univ ×ˢ Icc (-2) 2 := by
      ext ⟨v, t⟩
      simp only [mem_image, mem_prod, mem_univ, true_and, mem_Icc, Prod.mk.injEq, Prod.exists]
      exact ⟨fun ⟨a, b, hb, ha, ht⟩ => ⟨by linarith [hb.2], by linarith [hb.1]⟩,
        fun ht => ⟨v, -t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl, neg_neg t⟩⟩
    have := exists_candidate_above h hC hΛ hbody hcover hz hsep
      ((h.isOpenEmbedding k).comp
        (IsOpenEmbedding.id.prodMap (Homeomorph.neg ℝ).isOpenEmbedding)) hQ
      (fun p => h.scale k _)
      (fun k' p hp hpk => by
        obtain ⟨g, hg, hg1, hgS⟩ := h.exists_graph k k' (p.1, -p.2) (by simpa using hp) hpk
        refine ⟨fun v => -g v, hg.neg, fun v => ?_, hgS.trans (hflip g).symm⟩
        rw [← abs_neg]
        exact (le_of_eq (by ring_nf)).trans_lt (hg1 v))
      hD hz₁ (u := fun v => -u v) hu.neg (fun v => by rw [abs_neg]; exact hu2 v)
      ((hflip u).symm ▸ hfr) (le_of_eq (himg _ |>.trans (congrArg (c k '' ·) e1)) |>.trans hlow)
    rw [image_comp] at this
    exact (show ((Prod.map id ⇑(Homeomorph.neg ℝ)) '' univ ×ˢ Icc (-2) 2 :
      Set (S2 × ℝ)) = univ ×ˢ Icc (-2) 2 from e3) ▸ this

include hC hbody hcover hz hsep hΛ h in
/-- **Two caps close a component.** If a preconnected set on which `f` exceeds `4 C³ Λ` contains
a point `x` of a cap and a point of the interior of a second cap, which the caps around `x` miss,
then `f` exceeds `Λ` on the component of `x`. -/
theorem connectedComponent_subset_of_two_caps {i₀ : I} {U : Set X} (hU : IsPreconnected U)
    (hUf : ∀ y ∈ U, 4 * C ^ 3 * Λ < f y) (hx₀ : x ∈ interior (body i₀)) (hxU : x ∈ U)
    (hzU : z ∈ U) (hzi : z ∈ interior (body i₁)) :
    connectedComponent x ⊆ {y | Λ < f y} := by
  by_contra hP
  have hC0 : 0 < C := by linarith
  have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have hbig : ∀ {a : ℝ}, 4 * C ^ 3 * Λ < a → 2 * C ^ 2 * Λ < a / C ∧ Λ < a / C ^ 2 ∧
      2 * C ^ 2 * Λ < a / 2 := fun {a} ha => by
    rw [lt_div_iff₀ hC0, lt_div_iff₀ (by positivity), lt_div_iff₀ two_pos]
    have e1 : C ^ 2 * Λ ≤ C ^ 3 * Λ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC (by norm_num)) hΛ.le
    have e2 : 0 ≤ C ^ 2 * Λ := by positivity
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have hz₁ := (hbig (hUf z hzU)).2.1
  have hCap : ∀ i {y}, y ∈ body i → y ∈ U →
      2 * C ^ 2 * Λ < q (rim i) ∧ body i ⊆ {y | Λ < f y} := fun i y hy hyU => by
    have a := ((hbody i).2.2.2 y hy).2
    have hq : f y / C ≤ q (rim i) := by rw [div_le_iff₀ hC0]; linarith
    refine ⟨(hbig (hUf y hyU)).1.trans_le hq, fun w hw => ?_⟩
    show Λ < f w
    have b := ((hbody i).2.2.2 w hw).1
    refine lt_of_lt_of_le (hbig (hUf y hyU)).2.1 (le_trans ?_ b)
    rw [pow_two, ← div_div]
    exact div_le_div_of_nonneg_right hq hC0.le
  set V := ⋃₀ (interior '' {D | IsCandidate c f Λ (body i₁) x D}) with hV
  have hVo : IsOpen V := isOpen_sUnion fun _ ⟨D, _, hD⟩ => hD ▸ isOpen_interior
  have hxV : x ∈ V := by
    refine ⟨_, ⟨body i₀, ⟨(hbody i₀).1, (hbody i₀).2.1, hx₀, (hCap i₀ (interior_subset hx₀) hxU).2,
      (hsep _ (interior_subset hx₀)).mono_right interior_subset,
      rim i₀, (hbody i₀).2.2.1⟩, rfl⟩, hx₀⟩
  have hclosure : ∀ y ∈ U, y ∈ closure V → y ∈ V := by
    intro y hyU hy
    by_contra hyV
    have hnear : ∀ O : Set X, IsOpen O → y ∈ O →
        ∃ D, IsCandidate c f Λ (body i₁) x D ∧ (O ∩ interior D).Nonempty := fun O hO hyO => by
      obtain ⟨w, hwO, _, ⟨D, hD, rfl⟩, hwD⟩ := mem_closure_iff.1 hy O hO hyO
      exact ⟨D, hD, w, hwO, hwD⟩
    have hbad : ∀ D, IsCandidate c f Λ (body i₁) x D → y ∉ interior D := fun D hD hyD =>
      hyV ⟨_, ⟨D, hD, rfl⟩, hyD⟩
    have hfy : Λ < f y := by
      have : C ^ 2 * Λ ≤ C ^ 3 * Λ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC (by norm_num)) hΛ.le
      have := mul_le_mul_of_nonneg_right hC2 hΛ.le
      linarith [hUf y hyU]
    rcases hcover y hfy with ⟨k, v₁, rfl⟩ | ⟨i, hi⟩ | hpos
    · -- the middle of a neck
      have hk := h.isOpenEmbedding k
      obtain ⟨D, hD, w, ⟨r, hr, rfl⟩, hwD⟩ := hnear (c k '' univ ×ˢ Ioo (-1) 1)
        (hk.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)) ⟨(v₁, 0), ⟨trivial, by norm_num⟩, rfl⟩
      obtain ⟨j, hj⟩ := hD.2.2.2.2.2
      obtain ⟨_, ⟨r', hr', rfl⟩, hr'D⟩ : (c k '' univ ×ˢ Ioo (-1) 1 ∩ frontier D).Nonempty := by
        have : PreconnectedSpace S2 := Subtype.preconnectedSpace (isPreconnected_sphere
          (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
        by_contra hno
        rcases subset_interior_or_disjoint ((isPreconnected_univ.prod isPreconnected_Ioo).image
          (c k) hk.continuous.continuousOn) (disjoint_left.2 fun a h1 h2 => hno ⟨a, h1, h2⟩)
          with h' | h'
        · exact hbad D hD (h' ⟨(v₁, 0), ⟨trivial, by norm_num⟩, rfl⟩)
        · exact disjoint_left.1 h' ⟨r, hr, rfl⟩ (interior_subset hwD)
      obtain ⟨u, hu, hu1, huS⟩ := h.exists_graph k j r'
        (abs_le.2 ⟨by linarith [hr'.2.1], by linarith [hr'.2.2]⟩) (hj hr'D)
      have hQ : 2 * C ^ 2 * Λ < q k := by
        linarith [(hbig (hUf _ hyU)).2.2, (h.scale k (v₁, 0)).2]
      rcases exists_candidate_over h hC hΛ hbody hcover hz hsep hQ hD hz₁ hu
        (fun v => abs_lt.2 ⟨by linarith [(abs_lt.1 (hu1 v)).1, hr'.2.1],
          by linarith [(abs_lt.1 (hu1 v)).2, hr'.2.2]⟩) (huS ▸ hj) with h' | ⟨D', hD', -, hcov⟩
      · exact hP h'
      · exact hbad D' hD' (hcov ⟨(v₁, 0), ⟨trivial, by norm_num⟩, rfl⟩)
    · -- a cap
      obtain ⟨hKk, hKc, hKfr, -⟩ := hbody i
      obtain ⟨hQ, hKW⟩ := hCap i (interior_subset hi) hyU
      obtain ⟨D₀, hD₀, w, hwi, hwD₀⟩ := hnear _ isOpen_interior hi
      obtain ⟨D, hD, hwD, j, hj, hdis⟩ : ∃ D, IsCandidate c f Λ (body i₁) x D ∧
          w ∈ interior D ∧ ∃ j, frontier D ⊆ (range fun v => c j (v, 0)) ∧
            Disjoint (range fun v => c j (v, 0)) (range fun v => c (rim i) (v, 0)) := by
        obtain ⟨j, hj⟩ := hD₀.2.2.2.2.2
        by_cases hmeet : Disjoint (range fun v => c j (v, 0)) (range fun v => c (rim i) (v, 0))
        · exact ⟨D₀, hD₀, hwD₀, j, hj, hmeet⟩
        obtain ⟨_, hvj, v, rfl⟩ := not_disjoint_iff.1 hmeet
        obtain ⟨u, hu, hu1, huS⟩ := h.exists_graph (rim i) j (v, 0) (by norm_num) hvj
        rcases exists_candidate_over h hC hΛ hbody hcover hz hsep hQ hD₀ hz₁ hu
          (fun a => by
            have := hu1 a
            rw [sub_zero] at this
            linarith) (huS ▸ hj) with h' | ⟨D', hD', hDD', hcov⟩
        · exact (hP h').elim
        obtain ⟨j', hj'⟩ := hD'.2.2.2.2.2
        refine ⟨D', hD', hDD' (interior_subset hwD₀), j', hj', disjoint_left.2 ?_⟩
        rintro _ hb ⟨a, rfl⟩
        obtain ⟨b, hb⟩ := hb
        refine notMem_interior_of_frontier_subset_graph (h.isOpenEmbedding j') hD'.1.isClosed
          hD'.2.1 hD'.2.2.1 hj' (fun h' => hP (h'.trans hD'.2.2.2.1)) b ?_
        rw [show c j' (b, 0) = c (rim i) (a, 0) from hb]
        exact hcov ⟨(a, 0), ⟨trivial, by norm_num⟩, rfl⟩
      have hSpre := isPreconnected_slice (h.isOpenEmbedding j).continuous
      rcases subset_interior_or_disjoint hSpre (hdis.mono_right hKfr) with h' | h'
      · rcases subset_interior_or_component_subset_union hD.1.isClosed hD.2.1
          (interior_subset hD.2.2.1) hj hKfr
          (isPreconnected_slice (h.isOpenEmbedding _).continuous) hdis h' with h'' | h''
        · exact hbad _ ⟨hKk, hKc, h'' (interior_subset hD.2.2.1), hKW,
            (hsep _
              (interior_subset (h'' (interior_subset hD.2.2.1)))).mono_right interior_subset,
            rim i, hKfr⟩ hi
        · exact hP (h''.trans (union_subset hD.2.2.2.1 hKW))
      · rcases subset_interior_or_disjoint hKc (h'.symm.mono_right hj) with h'' | h''
        · exact hbad D hD (h'' (interior_subset hi))
        · exact disjoint_left.1 h'' (interior_subset hwi) (interior_subset hwD)
    · refine hP fun a ha => ?_
      have hxy : y ∈ connectedComponent x := by
        refine isClosed_connectedComponent.closure_subset_iff.2 ?_ hy
        rintro w ⟨_, ⟨D, hD, rfl⟩, hwD⟩
        exact hD.2.1.subset_connectedComponent (interior_subset hD.2.2.1) (interior_subset hwD)
      have := hpos a (connectedComponent_eq hxy ▸ ha)
      show Λ < f a
      by_contra hn
      push Not at hn
      have e2 := mul_le_mul_of_nonneg_left hn hC0.le
      have e3 : C * Λ ≤ C ^ 3 * Λ :=
        mul_le_mul_of_nonneg_right (by nlinarith) hΛ.le
      have : 0 ≤ C ^ 3 * Λ := by positivity
      linarith [hUf y hyU]
  have hUV : U ⊆ V := by
    refine hU.subset_left_of_subset_union hVo isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure)
      (fun y hy => (em (y ∈ closure V)).imp (hclosure y hy) id) ⟨x, hxU, hxV⟩
  obtain ⟨_, ⟨D, hD, rfl⟩, hzD⟩ := hUV hzU
  exact disjoint_left.1 hD.2.2.2.2.1 (interior_subset hzD) hzi

end Caps

end NecksCaps

end
