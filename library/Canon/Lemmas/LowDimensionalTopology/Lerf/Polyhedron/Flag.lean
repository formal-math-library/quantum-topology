/-
Flags of a polyhedral surface.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.Centre

/-!
# Flags of a polyhedral surface

A flag is a vertex, an edge from it and a facet through the edge. Its triangle has for corners
the vertex and the centres of the edge and of the facet, and a point lies in flag triangles with
one set of weights only.

## Main definitions

* `LowDimensionalTopology.Polyhedron.IsFlag`, `LowDimensionalTopology.Polyhedron.flagTriangles`

## Main results

* `LowDimensionalTopology.Polyhedron.IsPolyhedron.flag_coord_eq`
-/

open Set Metric Topology Hyperbolic Hyperbolic.UpperHalfSpace
open scoped RealInnerProductSpace

noncomputable section

namespace LowDimensionalTopology.Polyhedron

variable {A : Set E3}

/-- The vertices of the facet of a covector. -/
def facetVertices (A : Set E3) (a : E3) : Set UpperHalfSpace :=
  {x | IsVertex A (klein x) ∧ a ∈ active A (klein x)}

/-- The centre of the vertices of a facet. -/
def facetCentre (A : Set E3) (a : E3) : UpperHalfSpace :=
  open Classical in
  if hf : (facetVertices A a).Finite then centre hf.toFinset else basePoint

/-- Two vertices that bound an edge. -/
def IsEdge (A : Set E3) (v w : UpperHalfSpace) : Prop :=
  v ≠ w ∧ IsVertex A (klein v) ∧ IsVertex A (klein w) ∧
    ∃ e, IsEdgePoint A e ∧ klein v ∈ face A e ∧ klein w ∈ face A e

/-- A vertex, an edge from it and a facet through the edge. -/
def IsFlag (A : Set E3) (v w : UpperHalfSpace) (a : E3) : Prop :=
  IsEdge A v w ∧ a ∈ active A (klein v) ∧ a ∈ active A (klein w) ∧
    ∃ c ∈ body A, active A c = {a}

/-- The triangles of the flags. -/
def flagTriangles (A : Set E3) : Set (Finset UpperHalfSpace) :=
  open Classical in
  {t | ∃ v w a, IsFlag A v w a ∧ t = {v, centre {v, w}, facetCentre A a}}

namespace IsPolyhedron

variable (h : IsPolyhedron A)
include h

open scoped Classical

/-- An edge consists of the points between its two vertices, all with the covectors of both. -/
theorem isEdge_spec {v w : UpperHalfSpace} (he : IsEdge A v w) :
    face A (klein (centre {v, w})) = segment ℝ (klein v) (klein w) ∧
    IsEdgePoint A (klein (centre {v, w})) ∧
    active A (klein (centre {v, w})) = active A (klein v) ∩ active A (klein w) := by
  obtain ⟨hvw, hv, hw, e, he, hve, hwe⟩ := he
  obtain ⟨v', w', hv', hw', hne, hface, hact⟩ := h.exists_edge_endpoints he
  have hends : ∀ x, IsVertex A x → x ∈ face A e → x = v' ∨ x = w' := fun x hx hxe => by
    rw [hface] at hxe
    obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hxe
    rcases hα.eq_or_lt with rfl | hα
    · rw [zero_add] at hab
      simp [hab]
    rcases hβ.eq_or_lt with rfl | hβ
    · rw [add_zero] at hab
      simp [hab]
    exact absurd ⟨he.1, fun y hy => hx.2 y (hact α β hα hβ hab ▸ hy)⟩ he.2.1
  have hkvw : klein v ≠ klein w := klein_injective.ne hvw
  have hsub : segment ℝ (klein v) (klein w) = face A e ∧
      ∀ α β : ℝ, 0 < α → 0 < β → α + β = 1 →
        active A (α • klein v + β • klein w) = active A e := by
    rcases hends _ hv hve with h1 | h1 <;> rcases hends _ hw hwe with h2 | h2
    · exact absurd (h1.trans h2.symm) hkvw
    · rw [h1, h2]; exact ⟨hface.symm, hact⟩
    · rw [h1, h2, segment_symm]
      exact ⟨hface.symm, fun α β hα hβ hab => by
        rw [add_comm, hact β α hβ hα (add_comm α β ▸ hab)]⟩
    · exact absurd (h1.trans h2.symm) hkvw
  have hne2 : ({v, w} : Finset UpperHalfSpace).Nonempty := Finset.insert_nonempty _ _
  have hint : active A (klein v) ∩ active A (klein w) = active A e := by
    refine subset_antisymm ?_ fun b hb => ⟨hve.2 hb, hwe.2 hb⟩
    rw [← hsub.2 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)]
    exact subset_active_combo _ _ (by norm_num)
  have hc : active A (klein (centre {v, w})) = active A (klein v) ∩ active A (klein w) := by
    rw [active_klein_centre hne2 (by simp [hv.1.1, hw.1.1])]
    ext b
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      mem_ofPred_eq, mem_inter_iff, active]
    tauto
  have hseg : klein (centre {v, w}) ∈ segment ℝ (klein v) (klein w) := by
    rw [klein_centre hne2, Finset.centerMass_pair (hne := hvw)]
    have h1 := toHyperboloid_zero_pos v
    have h2 := toHyperboloid_zero_pos w
    exact ⟨_, _, by positivity, by positivity, by field_simp, rfl⟩
  have hbody : klein (centre {v, w}) ∈ body A :=
    (convex_body A).segment_subset hv.1.1 hw.1.1 hseg
  refine ⟨?_, ?_, hc⟩
  · rw [hsub.1, face, face, hc, hint]
  · rw [hint] at hc
    refine ⟨⟨hbody, hc ▸ he.1.2⟩, fun hvm => he.2.1 ⟨he.1, hc ▸ hvm.2⟩, fun hfm => he.2.2 ?_⟩
    exact ⟨he.1.1, hc ▸ hfm.2⟩

/-- A facet has finitely many vertices. -/
theorem finite_facetVertices {a : E3} (ha : ∃ c ∈ body A, active A c = {a}) :
    (facetVertices A a).Finite := by
  obtain ⟨c, hc, hca⟩ := ha
  refine ((h.finite_vertices (h.isCompact_face ⟨hc, a, hca.symm ▸ mem_singleton a⟩)
    fun x hx => hx.1).preimage klein_injective.injOn).subset fun x hx => ⟨⟨hx.1.1.1, ?_⟩, hx.1⟩
  exact hca ▸ singleton_subset_iff.2 hx.2

/-- The vertices of a facet are finite, not empty, and only the covector of the facet is tight at
all of them. -/
theorem facet_spec {a c : E3} (hc : c ∈ body A) (hca : active A c = {a}) :
    klein (facetCentre A a) ∈ body A ∧ active A (klein (facetCentre A a)) = {a} := by
  have hac : a ∈ active A c := hca.symm ▸ mem_singleton a
  have hfin := h.finite_facetVertices ⟨c, hc, hca⟩
  rw [facetCentre, dif_pos hfin]
  set s := hfin.toFinset with hs
  have hmem : ∀ x ∈ s, IsVertex A (klein x) ∧ a ∈ active A (klein x) := fun x hx =>
    hfin.mem_toFinset.1 hx
  obtain ⟨y, hy, hy0⟩ := exists_inner_eq_zero a
  -- the ends of an edge through a point where a ray leaves the facet
  have hexit : ∀ y : E3, ⟪a, y⟫ = 0 → y ≠ 0 → ∃ t > (0 : ℝ), c + t • y ∈ body A ∧
      s.Nonempty ∧ ∀ b ∈ A, (∀ x ∈ s, ⟪b, klein x⟫ = 1) → ⟪b, c + t • y⟫ = 1 := by
    intro y hy hy0
    obtain ⟨t, ht, hbody, hta, htne, -⟩ := h.exists_exit hc hca hy hy0
    obtain ⟨e, he, hae, hqe⟩ := h.exists_isEdgePoint_of_mem_facet hc hca hbody hta htne
    obtain ⟨v, w, hv, hw, -, hface, -⟩ := h.exists_edge_endpoints he
    have hends : ∀ x, IsVertex A x → x ∈ face A e → ∃ x' ∈ s, klein x' = x := fun x hx hxe => by
      obtain ⟨x', rfl⟩ := exists_klein_eq hx.1.1.1
      exact ⟨x', hfin.mem_toFinset.2 ⟨hx, hxe.2 hae⟩, rfl⟩
    obtain ⟨v', hv', rfl⟩ := hends v hv (hface ▸ left_mem_segment ℝ v w)
    obtain ⟨w', hw', rfl⟩ := hends w hw (hface ▸ right_mem_segment ℝ _ w)
    refine ⟨t, ht, hbody, ⟨v', hv'⟩, fun b hb hball => ?_⟩
    rw [hface] at hqe
    obtain ⟨α, β, -, -, hab, hq⟩ := hqe
    rw [← hq, inner_add_right, real_inner_smul_right, real_inner_smul_right, hball v' hv',
      hball w' hw', mul_one, mul_one, hab]
  obtain ⟨t, ht, -, hne, htb⟩ := hexit y hy hy0
  obtain ⟨t', ht', -, -, htb'⟩ :=
    hexit (-y) (by rw [inner_neg_right, hy, neg_zero]) (neg_ne_zero.2 hy0)
  refine ⟨?_, ?_⟩
  · rw [klein_centre hne]
    exact (convex_body A).centerMass_mem (fun x _ => (toHyperboloid_zero_pos x).le)
      (Finset.sum_pos (fun x _ => toHyperboloid_zero_pos x) hne) fun x hx => (hmem x hx).1.1.1
  rw [active_klein_centre hne fun x hx => (hmem x hx).1.1.1]
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨hac.1, fun x hx => (hmem x hx).2.2⟩, ?_⟩
  rintro b ⟨hb, hball⟩
  have h1 := htb b hb hball
  have h2 := htb' b hb hball
  rw [inner_add_right, real_inner_smul_right] at h1
  rw [inner_add_right, real_inner_smul_right, inner_neg_right] at h2
  have hby : ⟪b, y⟫ = 0 := by nlinarith
  have hbc : b ∈ active A c := ⟨hb, by rw [hby, mul_zero, add_zero] at h1; exact h1⟩
  rwa [hca, mem_singleton_iff] at hbc

/-- An edge has no vertices besides its two ends. -/
theorem eq_or_eq_of_mem_face {v w x : UpperHalfSpace} (he : IsEdge A v w)
    (hx : IsVertex A (klein x))
    (hxm : klein x ∈ face A (klein (centre {v, w}))) : x = v ∨ x = w := by
  obtain ⟨hface, hm, hint⟩ := h.isEdge_spec he
  have hxm' := hxm.2
  rw [hface] at hxm
  obtain ⟨α, β, hα, hβ, hab, hk⟩ := hxm
  rcases hα.eq_or_lt with rfl | hα
  · rw [zero_add] at hab
    exact Or.inr (klein_injective (by simpa [hab] using hk.symm))
  rcases hβ.eq_or_lt with rfl | hβ
  · rw [add_zero] at hab
    exact Or.inl (klein_injective (by simpa [hab] using hk.symm))
  have hsub : active A (klein x) ⊆ active A (klein (centre {v, w})) := by
    rw [hint, ← hk]
    exact active_combo_subset he.2.1.1.1 he.2.2.1.1.1 hα hβ hab
  exact absurd ⟨hm.1, fun y hy => hx.2 y fun b hb => hy b (hsub hb)⟩ hm.2.1

/-- The corners of a flag: their covectors and their common covector. -/
theorem isFlag_spec {v w : UpperHalfSpace} {a : E3} (hf : IsFlag A v w a) :
    IsVertex A (klein v) ∧ IsEdgePoint A (klein (centre {v, w})) ∧
    klein (facetCentre A a) ∈ body A ∧ active A (klein (facetCentre A a)) = {a} ∧
    a ∈ active A (klein (centre {v, w})) ∧
    active A (klein (centre {v, w})) ⊆ active A (klein v) := by
  obtain ⟨he, hav, haw, c, hc, hca⟩ := hf
  obtain ⟨-, h2, h3⟩ := h.isEdge_spec he
  obtain ⟨h4, h5⟩ := h.facet_spec hc hca
  exact ⟨he.2.1, h2, h4, h5, h3 ▸ ⟨hav, haw⟩, h3 ▸ inter_subset_left⟩

/-- The point of given weights in the triangle of a flag. -/
theorem active_combo_flag {v w : UpperHalfSpace} {a : E3} (hf : IsFlag A v w a)
    {α β γ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ = 1) :
    let p := α • klein v + β • klein (centre {v, w}) + γ • klein (facetCentre A a)
    p ∈ body A ∧ a ∈ active A p ∧ (0 < γ → active A p = {a}) ∧
      (γ = 0 → 0 < β → active A p = active A (klein (centre {v, w}))) := by
  intro p
  obtain ⟨hv, hm, hcb, hca, ham, hmv⟩ := h.isFlag_spec hf
  set k := klein (centre {v, w})
  set c := klein (facetCentre A a)
  have hac : a ∈ active A c := hca.symm ▸ mem_singleton a
  have hedge : ∀ α β : ℝ, 0 ≤ α → 0 < β → α + β = 1 →
      α • klein v + β • k ∈ body A ∧ active A (α • klein v + β • k) = active A k := by
    intro α β hα hβ hab
    refine ⟨convex_body A hv.1.1 hm.1.1 hα hβ.le hab, ?_⟩
    rcases hα.eq_or_lt with rfl | hα
    · rw [zero_add] at hab; simp [hab]
    exact subset_antisymm ((active_combo_subset hv.1.1 hm.1.1 hα hβ hab).trans inter_subset_right)
      ((subset_inter hmv subset_rfl).trans (subset_active_combo α β hab))
  have hpa : a ∈ active A p := ⟨hac.1, by
    have e2 : ⟪a, k⟫ = 1 := ham.2
    have e3 : ⟪a, c⟫ = 1 := hac.2
    simp only [k, c] at e2 e3
    simp only [p, inner_add_right, real_inner_smul_right, (hmv ham).2, e2, e3]
    linarith⟩
  have hbody : p ∈ body A := by
    rcases hγ.eq_or_lt with rfl | hγ'
    · simpa [p] using convex_body A hv.1.1 hm.1.1 hα hβ (by linarith)
    rcases eq_or_lt_of_le (show γ ≤ 1 by linarith) with rfl | hγ1
    · have h1 : α = 0 := by linarith
      have h2 : β = 0 := by linarith
      simpa [p, h1, h2] using hcb
    have h1g : (0 : ℝ) < 1 - γ := by linarith
    have := convex_body A (convex_body A hv.1.1 hm.1.1 (div_nonneg hα h1g.le)
      (div_nonneg hβ h1g.le) (by rw [← add_div, div_eq_one_iff_eq h1g.ne']; linarith)) hcb
      h1g.le hγ'.le (sub_add_cancel _ _)
    rwa [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h1g.ne', mul_div_cancel₀ _ h1g.ne']
      at this
  refine ⟨hbody, hpa, fun hγ' => ?_, fun hγ0 hβ' => ?_⟩
  · refine subset_antisymm (fun b hb => ?_) (singleton_subset_iff.2 hpa)
    rw [← hca]
    refine ⟨hb.1, le_antisymm (hcb.2 b hb.1) ?_⟩
    have h1 := hb.2
    simp only [p, inner_add_right, real_inner_smul_right] at h1
    by_contra hlt
    nlinarith [mul_le_mul_of_nonneg_left (hv.1.1.2 b hb.1) hα,
      mul_le_mul_of_nonneg_left (hm.1.1.2 b hb.1) hβ, mul_pos hγ' (sub_pos.2 (not_le.1 hlt))]
  · subst hγ0
    simpa [p] using (hedge α β hα hβ' (by linarith)).2

/-- Points of the edge of a flag are not inside a facet. -/
theorem active_edge_combo_ne_singleton {v w : UpperHalfSpace} {a : E3} (hf : IsFlag A v w a)
    {α β : ℝ}
    (hab : α + β = 1) (b : E3) :
    active A (α • klein v + β • klein (centre {v, w})) ≠ {b} := by
  intro hb
  obtain ⟨hv, hm, -, -, -, hmv⟩ := h.isFlag_spec hf
  have hsub : active A (klein (centre {v, w})) ⊆ {b} :=
    hb ▸ ((subset_inter hmv subset_rfl).trans (subset_active_combo α β hab))
  exact hm.2.2 ⟨hm.1.1, b, (hm.1.2.subset_singleton_iff).1 hsub⟩

/-- Points of two flag triangles agree in the weight of the facet centre, the facet, and the point
of the edge that they lie above. -/
theorem flag_facet_coord_eq {v w v' w' : UpperHalfSpace} {a a' : E3} (hf : IsFlag A v w a)
    (hf' : IsFlag A v' w' a') {α β γ α' β' γ' : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hsum : α + β + γ = 1) (hα' : 0 ≤ α') (hβ' : 0 ≤ β') (hγ' : 0 ≤ γ')
    (hsum' : α' + β' + γ' = 1)
    (he : α • klein v + β • klein (centre {v, w}) + γ • klein (facetCentre A a) =
      α' • klein v' + β' • klein (centre {v', w'}) + γ' • klein (facetCentre A a')) :
    γ = γ' ∧ (0 < γ → facetCentre A a = facetCentre A a') ∧
      (γ < 1 → (α / (1 - γ)) • klein v + (β / (1 - γ)) • klein (centre {v, w}) =
        (α' / (1 - γ')) • klein v' + (β' / (1 - γ')) • klein (centre {v', w'})) := by
  obtain ⟨hv, hm, hcb, hca, ham, hmv⟩ := h.isFlag_spec hf
  obtain ⟨-, -, hpa, -⟩ := h.active_combo_flag hf hα hβ hγ hsum
  obtain ⟨-, -, hpa', -⟩ := h.active_combo_flag hf' hα' hβ' hγ' hsum'
  rw [he] at hpa
  have hz : ∀ {v w : UpperHalfSpace} {a : E3}, IsFlag A v w a → ∀ {α β γ : ℝ},
      α + β + γ = 1 → γ = 0 → ∀ b,
      active A (α • klein v + β • klein (centre {v, w}) + γ • klein (facetCentre A a)) ≠ {b} := by
    intro v w a hf α β γ hab hγ0 b
    subst hγ0
    simpa using h.active_edge_combo_ne_singleton hf (α := α) (β := β) (by linarith) b
  rcases hγ.eq_or_lt with hg | hg
  · rcases hγ'.eq_or_lt with hg' | hg'
    · subst hg; subst hg'
      exact ⟨rfl, fun hlt => absurd hlt (lt_irrefl _), fun _ => by simpa using he⟩
    · exact absurd (hpa' hg') (he ▸ hz hf hsum hg.symm a')
  rcases hγ'.eq_or_lt with hg' | hg'
  · exact absurd (hpa hg) (hz hf' hsum' hg'.symm a)
  obtain rfl : a = a' := Set.singleton_injective ((hpa hg).symm.trans (hpa' hg'))
  set c := klein (facetCentre A a)
  have hq : ∀ {v w : UpperHalfSpace}, IsFlag A v w a → ∀ {α β γ : ℝ}, 0 ≤ α → 0 ≤ β →
      α + β + γ = 1 →
      γ < 1 → ∀ q, q = (α / (1 - γ)) • klein v + (β / (1 - γ)) • klein (centre {v, w}) →
      q ∈ body A ∧ active A q ≠ {a} ∧ ⟪a, q⟫ = 1 ∧
      α • klein v + β • klein (centre {v, w}) + γ • c = c + (1 - γ) • (q - c) := by
    intro v w hf α β γ hα hβ hab hg1 q hq
    obtain ⟨hv, hm, -, -, ham, hmv⟩ := h.isFlag_spec hf
    have h1g : (0 : ℝ) < 1 - γ := by linarith
    have hab' : α / (1 - γ) + β / (1 - γ) = 1 := by
      rw [← add_div, div_eq_one_iff_eq h1g.ne']; linarith
    refine ⟨hq ▸ convex_body A hv.1.1 hm.1.1 (div_nonneg hα h1g.le) (div_nonneg hβ h1g.le) hab',
      hq ▸ h.active_edge_combo_ne_singleton hf hab' a,
      hq ▸ (subset_active_combo _ _ hab' ⟨hmv ham, ham⟩).2, ?_⟩
    have e1 : (1 - γ) • q = α • klein v + β • klein (centre {v, w}) := by
      rw [hq, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h1g.ne',
        mul_div_cancel₀ _ h1g.ne']
    rw [← e1]
    module
  rcases (show γ ≤ 1 by linarith).eq_or_lt with hg1 | hg1
  · rcases (show γ' ≤ 1 by linarith).eq_or_lt with hg1' | hg1'
    · exact ⟨hg1.trans hg1'.symm, fun _ => rfl, fun hlt => absurd hg1 hlt.ne⟩
    · obtain ⟨-, hne, -, hpq⟩ := hq hf' hα' hβ' hsum' hg1' _ rfl
      rw [← he, hg1, show α = 0 by linarith, show β = 0 by linarith] at hpq
      simp only [zero_smul, zero_add, one_smul, left_eq_add, smul_eq_zero, sub_eq_zero] at hpq
      exact absurd ((hpq.resolve_left (sub_ne_zero.1 (by linarith : (0 : ℝ) < 1 - γ').ne')) ▸ hca)
        hne
  obtain ⟨hqb, hqne, hqa, hpq⟩ := hq hf hα hβ hsum hg1 _ rfl
  rcases (show γ' ≤ 1 by linarith).eq_or_lt with hg1' | hg1'
  · rw [he, hg1', show α' = 0 by linarith, show β' = 0 by linarith] at hpq
    simp only [zero_smul, zero_add, one_smul, left_eq_add, smul_eq_zero, sub_eq_zero] at hpq
    exact absurd ((hpq.resolve_left (sub_ne_zero.1 (by linarith : (0 : ℝ) < 1 - γ).ne')) ▸ hca)
      hqne
  obtain ⟨hqb', hqne', -, hpq'⟩ := hq hf' hα' hβ' hsum' hg1' _ rfl
  set q := (α / (1 - γ)) • klein v + (β / (1 - γ)) • klein (centre {v, w})
  set q' := (α' / (1 - γ')) • klein v' + (β' / (1 - γ')) • klein (centre {v', w'})
  have hprop : q' - c = ((1 - γ) / (1 - γ')) • (q - c) := by
    have h3 : (1 - γ') • (q' - c) = (1 - γ) • (q - c) :=
      (add_right_injective c (hpq.symm.trans (he.trans hpq'))).symm
    rw [div_eq_inv_mul, mul_smul, ← h3, smul_smul,
      inv_mul_cancel₀ (by linarith : (0 : ℝ) < 1 - γ').ne', one_smul]
  have hy0 : q - c ≠ 0 := fun e => hqne (by rw [sub_eq_zero.1 e]; exact hca)
  obtain ⟨τ, hτ0, -, -, -, huniq⟩ := h.exists_exit hcb hca (y := q - c) (by
    rw [inner_sub_right, hqa, (hca.symm ▸ mem_singleton a : a ∈ active A c).2, sub_self]) hy0
  have hat : ∀ r : ℝ, 0 ≤ r → ∀ x, x = c + r • (q - c) → x ∈ body A → active A x ≠ {a} →
      r = τ := fun r hr x hx hxb hxne => by
    obtain ⟨hle, hlt⟩ := huniq r hr (hx ▸ hxb)
    exact hle.eq_of_not_lt fun hl => hxne (hx ▸ hlt hl)
  have h1 := hat 1 zero_le_one q (by rw [one_smul, add_sub_cancel]) hqb hqne
  have h2 := hat ((1 - γ) / (1 - γ')) (div_nonneg (by linarith) (by linarith)) q'
    (by rw [← hprop, add_sub_cancel]) hqb' hqne'
  rw [← h1] at h2
  rw [h2, one_smul, sub_left_inj] at hprop
  rw [div_eq_one_iff_eq (by linarith : (0 : ℝ) < 1 - γ').ne'] at h2
  exact ⟨by linarith, fun _ => rfl, fun _ => hprop.symm⟩

/-- **Barycentric coordinates are unique.** -/
theorem flag_coord_eq {v w v' w' : UpperHalfSpace} {a a' : E3} (hf : IsFlag A v w a)
    (hf' : IsFlag A v' w' a')
    {α β γ α' β' γ' : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ = 1)
    (hα' : 0 ≤ α') (hβ' : 0 ≤ β') (hγ' : 0 ≤ γ') (hsum' : α' + β' + γ' = 1)
    (he : α • klein v + β • klein (centre {v, w}) + γ • klein (facetCentre A a) =
      α' • klein v' + β' • klein (centre {v', w'}) + γ' • klein (facetCentre A a')) :
    (γ = γ' ∧ (0 < γ → facetCentre A a = facetCentre A a')) ∧
      (β = β' ∧ (0 < β → centre {v, w} = centre {v', w'})) ∧ (α = α' ∧ (0 < α → v = v')) := by
  obtain ⟨rfl, hcc, hqq⟩ := h.flag_facet_coord_eq hf hf' hα hβ hγ hsum hα' hβ' hγ' hsum' he
  refine ⟨⟨rfl, hcc⟩, ?_⟩
  rcases (show γ ≤ 1 by linarith).eq_or_lt with hg1 | hg1
  · exact ⟨⟨by linarith, fun hb => absurd hb (by linarith)⟩, by linarith,
      fun ha => absurd ha (by linarith)⟩
  have h1g : (0 : ℝ) < 1 - γ := by linarith
  -- the edge level
  have he2 : α • klein v + β • klein (centre {v, w}) =
      α' • klein v' + β' • klein (centre {v', w'}) := by
    have h := congrArg ((1 - γ) • ·) (hqq hg1)
    simpa only [smul_add, smul_smul, mul_div_cancel₀ _ h1g.ne'] using h
  set S := 1 - γ
  have hab : α / S + β / S = 1 := by rw [← add_div, div_eq_one_iff_eq h1g.ne']; linarith
  have hab' : α' / S + β' / S = 1 := by rw [← add_div, div_eq_one_iff_eq h1g.ne']; linarith
  have hvert : ∀ {v w : UpperHalfSpace} {a : E3}, IsFlag A v w a → ∀ {α β : ℝ}, 0 ≤ α → 0 < β →
      α + β = 1 →
      active A (α • klein v + β • klein (centre {v, w})) = active A (klein (centre {v, w})) := by
    intro v w a hf α β hα hβ hab
    simpa using (h.active_combo_flag hf hα hβ.le le_rfl (by linarith)).2.2.2 rfl hβ
  have hnv : ∀ {v w v' w' : UpperHalfSpace} {a a' : E3}, IsFlag A v w a → IsFlag A v' w' a' →
      ∀ {α β α' : ℝ},
      0 ≤ α → 0 < β → α + β = 1 → α' = 1 →
      α • klein v + β • klein (centre {v, w}) ≠ α' • klein v' := by
    intro v w v' w' a a' hf hf' α β α' hα hβ hab hα' he
    obtain ⟨-, hm, -⟩ := h.isFlag_spec hf
    refine hm.2.1 ⟨hm.1, fun y hy => (h.isFlag_spec hf').1.2 y fun b hb => hy b ?_⟩
    rw [← hvert hf hα hβ hab, he, hα', one_smul]
    exact hb
  have hq := congrArg (S⁻¹ • ·) he2
  simp only [smul_add, smul_smul, inv_mul_eq_div] at hq
  rcases hβ.eq_or_lt with hb | hb
  · rcases hβ'.eq_or_lt with hb' | hb'
    · subst hb; subst hb'
      refine ⟨⟨rfl, fun hlt => absurd hlt (lt_irrefl _)⟩, by linarith, fun _ => klein_injective ?_⟩
      have hα1 : α / S = 1 := by simpa using hab
      have hα1' : α' / S = 1 := by simpa using hab'
      simpa [hα1, hα1'] using hq
    · refine absurd hq.symm ?_
      subst hb
      rw [zero_div, zero_smul, add_zero]
      exact hnv hf' hf (div_nonneg hα' h1g.le) (div_pos hb' h1g) hab' (by simpa using hab)
  rcases hβ'.eq_or_lt with hb' | hb'
  · refine absurd hq ?_
    subst hb'
    rw [zero_div, zero_smul, add_zero]
    exact hnv hf hf' (div_nonneg hα h1g.le) (div_pos hb h1g) hab (by simpa using hab')
  have hactive : active A (klein (centre {v, w})) = active A (klein (centre {v', w'})) := by
    rw [← hvert hf (div_nonneg hα h1g.le) (div_pos hb h1g) hab, hq,
      hvert hf' (div_nonneg hα' h1g.le) (div_pos hb' h1g) hab']
  have hm := (h.isFlag_spec hf).2.1
  have hEdge' : klein v' ∈ face A (klein (centre {v, w})) ∧
      klein w' ∈ face A (klein (centre {v, w})) := by
    rw [face, hactive, ← face, (h.isEdge_spec hf'.1).1]
    exact ⟨left_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩
  have hpair := hf'.1.1
  rcases h.eq_or_eq_of_mem_face hf.1 hf'.1.2.1 hEdge'.1 with hv1 | hv1
  · have hw1 : w' = w :=
      (h.eq_or_eq_of_mem_face hf.1 hf'.1.2.2.1 hEdge'.2).resolve_left
        fun e => hpair (hv1.trans e.symm)
    subst hv1; subst hw1
    have hkm : klein v' - klein (centre {v', w'}) ≠ 0 :=
      sub_ne_zero.2 fun e => hm.2.1 (e ▸ hf.1.2.1)
    have hz : (α / S - α' / S) • (klein v' - klein (centre {v', w'})) = 0 := by
      linear_combination (norm := module) hq - (hab - hab') • klein (centre {v', w'})
    have hαα : α = α' := by
      have h1 := (smul_eq_zero.1 hz).resolve_right hkm
      rw [← sub_div, div_eq_zero_iff] at h1
      linarith [h1.resolve_right h1g.ne']
    exact ⟨⟨by linarith, fun _ => rfl⟩, hαα, fun _ => rfl⟩
  · have hw1 : w' = v :=
      (h.eq_or_eq_of_mem_face hf.1 hf'.1.2.2.1 hEdge'.2).resolve_right
        fun e => hpair (hv1.trans e.symm)
    subst hv1; subst hw1
    obtain ⟨μ, hμ0, hμ1, hμ⟩ := exists_klein_centre_pair (Ne.symm hpair)
    rw [Finset.pair_comm v' w', hμ] at hq
    have hz : (α / S + β / S * μ - β' / S * μ) • (klein w' - klein v') = 0 := by
      linear_combination (norm := module) hq - (hab - hab') • klein v'
    have h1 := (smul_eq_zero.1 hz).resolve_right (sub_ne_zero.2 (klein_injective.ne hpair.symm))
    have h2 : (α + β * μ - β' * μ) / S = 0 := by rw [← h1]; ring
    have h3 := ((div_eq_zero_iff).1 h2).resolve_right h1g.ne'
    have hα0 : α = 0 := by nlinarith [mul_nonneg hα' hμ0.le, mul_nonneg hα (sub_nonneg.2 hμ1.le)]
    have hα0' : α' = 0 := by nlinarith
    exact ⟨⟨by linarith, fun _ => by rw [Finset.pair_comm]⟩, hα0.trans hα0'.symm,
      fun ha => absurd ha (by linarith)⟩

/-- A combination of the corners of a flag is a weighted sum over its triangle. -/
theorem sum_flag {v w : UpperHalfSpace} {a : E3} (hf : IsFlag A v w a) {M : Type*} [AddCommMonoid M]
    (f : UpperHalfSpace → M) :
    ∑ x ∈ ({v, centre {v, w}, facetCentre A a} : Finset UpperHalfSpace), f x =
      f v + (f (centre {v, w}) + f (facetCentre A a)) ∧
    v ≠ centre {v, w} ∧ v ≠ facetCentre A a ∧ centre {v, w} ≠ facetCentre A a := by
  obtain ⟨hv, hm, hcb, hca, -⟩ := h.isFlag_spec hf
  have h1 : v ≠ centre {v, w} := fun e => hm.2.1 (e ▸ hv)
  have hcf : IsFacetPoint A (klein (facetCentre A a)) := ⟨hcb, a, hca⟩
  have h2 : centre {v, w} ≠ facetCentre A a := fun e => hm.2.2 (e ▸ hcf)
  have h3 : v ≠ facetCentre A a := fun e => by
    obtain ⟨b, -⟩ := hv.1.2
    have hb : active A (klein v) = {a} := by rw [e, hca]
    obtain ⟨y, hy, hy0⟩ := exists_inner_eq_zero a
    exact hy0 (hv.2 y fun b hb' => by
      rw [hb, mem_singleton_iff] at hb'
      rw [hb', hy])
  refine ⟨?_, h1, h3, h2⟩
  rw [Finset.sum_insert (by simp [h1, h3]), Finset.sum_pair h2]

/-- The normalised point of a nonzero vector of the cone of a flag lies on the boundary, and the
covector of the flag is largest there. -/
theorem exists_point_of_flag {v w : UpperHalfSpace} {a : E3} (hf : IsFlag A v w a) {u : E3}
    (hu : u ≠ 0)
    {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (he : u = α • klein v + (β • klein (centre {v, w}) + γ • klein (facetCentre A a))) :
    0 < α + β + γ ∧ (α + β + γ)⁻¹ • u ∈ boundary A ∧ ∀ b ∈ A, ⟪b, u⟫ ≤ ⟪a, u⟫ := by
  have hW : 0 < α + β + γ := by
    refine lt_of_le_of_ne (by positivity) fun hW => hu ?_
    rw [he, show α = 0 by linarith, show β = 0 by linarith, show γ = 0 by linarith]
    simp
  set W := α + β + γ
  obtain ⟨hb, ha, -⟩ := h.active_combo_flag hf (div_nonneg hα hW.le) (div_nonneg hβ hW.le)
    (div_nonneg hγ hW.le) (by rw [← add_div, ← add_div, div_self hW.ne'])
  have hp : (α / W) • klein v + (β / W) • klein (centre {v, w}) +
      (γ / W) • klein (facetCentre A a) = W⁻¹ • u := by
    rw [he]; module
  rw [hp] at hb ha
  refine ⟨hW, ⟨hb, a, ha⟩, fun b hbA => ?_⟩
  have h1 := hb.2 b hbA
  have h2 := ha.2
  rw [real_inner_smul_right] at h1 h2
  exact le_of_mul_le_mul_left (h1.trans h2.ge) (inv_pos.2 hW)

end IsPolyhedron

end LowDimensionalTopology.Polyhedron
