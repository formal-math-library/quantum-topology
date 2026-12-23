import Canon.Other.Proofs.Lemmas.Manifold.PL.Arrangement
import Canon.Other.Proofs.Lemmas.Manifold.PL.LinkSurface

/-!
# The common zeros of two generic maps on a polyhedral 3-manifold

Let two maps be affine on the faces of a complex, their values at the two ends of any edge being
linearly independent pairs. The common zeros avoid the edges, meet each triangle in at most one
point and each tetrahedron in a segment. In a fine enough subdivision of a 3-manifold they are
made of edges, two at each inner vertex and one at each vertex on the boundary.
-/

open Set Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Geometry.SimplicialComplex ℝ E} {h k : E → ℝ}

/-- The pairs of values `(h, k)` at the vertices are non-zero, and independent at the two ends of
each edge. -/
structure HasIndependentValues (K : Geometry.SimplicialComplex ℝ E) (h k : E → ℝ) : Prop where
  ne_zero : ∀ s ∈ K.faces, ∀ a ∈ s, h a ≠ 0
  ne : ∀ s ∈ K.faces, ∀ a ∈ s, ∀ b ∈ s, a ≠ b → h a * k b ≠ h b * k a

/-- The common zeros of the two maps with given vertex values. -/
def doubleLocus (K : Geometry.SimplicialComplex ℝ E) (h k : E → ℝ) : Set E :=
  {x ∈ K.space | vertexMap K h x = 0 ∧ vertexMap K k x = 0}

/-- Weights on a face which give both maps the value zero. -/
def IsRelation (h k : E → ℝ) (q : Finset E) (η : E → ℝ) : Prop :=
  ∑ a ∈ q, η a * h a = 0 ∧ ∑ a ∈ q, η a * k a = 0

variable {q : Finset E} {η μ ν : E → ℝ} {x y : E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Combinations of relations are relations. -/
theorem IsRelation.combine (hη : IsRelation h k q η) (hμ : IsRelation h k q μ) (c d : ℝ) :
    IsRelation h k q fun a ↦ c * η a + d * μ a := by
  constructor <;>
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hη.1, hη.2, hμ.1,
      hμ.2, mul_zero, add_zero]

/-- The coordinates of a common zero in a face are a relation. -/
theorem isRelation_bary (hq : q ∈ K.faces) (hxq : x ∈ convexHull ℝ (q : Set E))
    (hx : x ∈ doubleLocus K h k) : IsRelation h k q fun a ↦ bary K a x := by
  have h1 := hx.2.1
  have h2 := hx.2.2
  rw [vertexMap_eq_sum hq hxq] at h1 h2
  exact ⟨h1, h2⟩

namespace HasIndependentValues

variable (hP : HasIndependentValues K h k)

include hP

/-- A relation supported on two vertices vanishes there. -/
theorem eq_zero_of_two (hq : q ∈ K.faces) {a b : E} (ha : a ∈ q) (hb : b ∈ q) (hab : a ≠ b)
    (hη : IsRelation h k q η) (hsupp : ∀ c ∈ q, c ≠ a → c ≠ b → η c = 0) :
    η a = 0 ∧ η b = 0 := by
  classical
  have key : ∀ f : E → ℝ, ∑ c ∈ q, η c * f c = η a * f a + η b * f b := fun f ↦ by
    rw [← Finset.sum_pair hab (f := fun c ↦ η c * f c)]
    refine (Finset.sum_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb))
      fun c hc hc' ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc'
    rw [hsupp c hc hc'.1 hc'.2, zero_mul]
  have h1 := hη.1
  have h2 := hη.2
  rw [key] at h1 h2
  have hD := sub_ne_zero.2 (hP.ne q hq a ha b hb hab)
  constructor
  · refine (mul_eq_zero.1 (show η a * (h a * k b - h b * k a) = 0 from ?_)).resolve_right hD
    linear_combination k b * h1 - h b * h2
  · refine (mul_eq_zero.1 (show η b * (h a * k b - h b * k a) = 0 from ?_)).resolve_right hD
    linear_combination h a * h2 - k a * h1

/-- On three vertices which carry a relation of total one, a relation of total zero vanishes. -/
theorem eq_zero_of_three (hq : q ∈ K.faces) {a b d : E} (ha : a ∈ q) (hb : b ∈ q)
    (hab : a ≠ b) (hν : IsRelation h k q ν) (hν₁ : ∑ c ∈ q, ν c = 1) (hμ : IsRelation h k q μ)
    (hμ₀ : ∑ c ∈ q, μ c = 0)
    (hνs : ∀ c ∈ q, c ≠ a → c ≠ b → c ≠ d → ν c = 0)
    (hμs : ∀ c ∈ q, c ≠ a → c ≠ b → c ≠ d → μ c = 0) : ∀ c ∈ q, μ c = 0 := by
  classical
  have hz : ∀ c ∈ q, c ≠ a → c ≠ b → μ d * ν c + -ν d * μ c = 0 := fun c hc h1 h2 ↦ by
    by_cases h3 : c = d
    · rw [h3]; ring
    · rw [hνs c hc h1 h2 h3, hμs c hc h1 h2 h3]; ring
  obtain ⟨za, zb⟩ := hP.eq_zero_of_two hq ha hb hab (hν.combine hμ (μ d) (-ν d)) hz
  have hall : ∀ c ∈ q, μ d * ν c + -ν d * μ c = 0 := fun c hc ↦ by
    by_cases h1 : c = a
    · exact h1 ▸ za
    by_cases h2 : c = b
    · exact h2 ▸ zb
    exact hz c hc h1 h2
  have hd0 : μ d = 0 := by
    have := Finset.sum_eq_zero hall
    simpa [Finset.sum_add_distrib, ← Finset.mul_sum, hν₁, hμ₀] using this
  obtain ⟨ma, mb⟩ := hP.eq_zero_of_two hq ha hb hab hμ fun c hc h1 h2 ↦ by
    by_cases h3 : c = d
    · exact h3 ▸ hd0
    · exact hμs c hc h1 h2 h3
  intro c hc
  by_cases h1 : c = a
  · exact h1 ▸ ma
  by_cases h2 : c = b
  · exact h2 ▸ mb
  by_cases h3 : c = d
  · exact h3 ▸ hd0
  exact hμs c hc h1 h2 h3

/-- A common zero lies in an open face with at least three vertices. -/
theorem three_le_card (hq : q ∈ K.faces) (hxq : x ∈ openFace q) (hx : x ∈ doubleLocus K h k) :
    3 ≤ q.card := by
  classical
  have hW := isRelation_bary hq (openFace_subset_convexHull q hxq) hx
  have hne := (K.nonempty_of_mem_faces hq).card_pos
  by_contra hlt
  rcases (show q.card = 1 ∨ q.card = 2 by omega) with h' | h'
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h'
    have h1 := hW.1
    simp only [Finset.sum_singleton, mul_eq_zero] at h1
    exact h1.elim ((bary_pos_iff hq hxq a).2 (by simp)).ne' (hP.ne_zero _ hq a (by simp))
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h'
    refine ((bary_pos_iff hq hxq a).2 (by simp)).ne' (hP.eq_zero_of_two hq (a := a) (b := b)
      (by simp) (by simp) hab hW fun c hc h1 h2 ↦ ?_).1
    simp [h1, h2] at hc

/-- A triangle has no second common zero besides one inside it. -/
theorem eq_of_card_three (hq : q ∈ K.faces) (h3 : q.card = 3) (hxq : x ∈ openFace q)
    (hx : x ∈ doubleLocus K h k) (hyq : y ∈ convexHull ℝ (q : Set E))
    (hy : y ∈ doubleLocus K h k) : y = x := by
  classical
  obtain ⟨a, b, d, hab, -, -, rfl⟩ := Finset.card_eq_three.1 h3
  have hxh := openFace_subset_convexHull _ hxq
  have hW := isRelation_bary hq hxh hx
  have hμ := (isRelation_bary hq hyq hy).combine hW 1 (-1)
  have hzero := hP.eq_zero_of_three hq (a := a) (b := b) (d := d) (by simp) (by simp) hab
    hW (bary_spec hq hxh).2.2.1 hμ (by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (bary_spec hq hxh).2.2.1,
        (bary_spec hq hyq).2.2.1]
      ring)
    (fun c hc h1 h2 h3 ↦ by simp [h1, h2, h3] at hc)
    (fun c hc h1 h2 h3 ↦ by simp [h1, h2, h3] at hc)
  rw [← (bary_spec hq hyq).2.2.2, ← (bary_spec hq hxh).2.2.2]
  exact Finset.sum_congr rfl fun c hc ↦ by rw [show bary K c y = bary K c x by linarith [hzero c hc]]

/-- In a tetrahedron with a common zero the relations of total zero are multiples of any
non-vanishing one. -/
theorem exists_eq_mul (hq : q ∈ K.faces) (h4 : q.card = 4) (hν : IsRelation h k q ν)
    (hν₁ : ∑ c ∈ q, ν c = 1) (hη : IsRelation h k q η) (hη₀ : ∑ c ∈ q, η c = 0) {c : E}
    (hc : c ∈ q) (hηc : η c ≠ 0) (hμ : IsRelation h k q μ) (hμ₀ : ∑ c ∈ q, μ c = 0) :
    ∀ a ∈ q, μ a = μ c / η c * η a := by
  classical
  obtain ⟨a, b, d, hab, -, -, he⟩ := Finset.card_eq_three.1
    (show (q.erase c).card = 3 by rw [Finset.card_erase_of_mem hc, h4])
  have hmem : ∀ {z}, z = a ∨ z = b ∨ z = d → z ∈ q := fun {z} hz ↦ by
    refine Finset.mem_of_mem_erase (a := c) ?_
    rw [he]
    simpa using hz
  have hsupp : ∀ {θ : E → ℝ}, θ c = 0 → ∀ z ∈ q, z ≠ a → z ≠ b → z ≠ d → θ z = 0 := by
    intro θ hθ z hz h1 h2 h3
    have : z ∉ q.erase c := by rw [he]; simp [h1, h2, h3]
    rw [show z = c from by_contra fun h' ↦ this (Finset.mem_erase.2 ⟨h', hz⟩), hθ]
  have key := hP.eq_zero_of_three hq (hmem (.inl rfl)) (hmem (.inr (.inl rfl)))
    hab (hν.combine hη 1 (-(ν c / η c)))
    (by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hν₁, hη₀])
    (hμ.combine hη 1 (-(μ c / η c)))
    (by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hμ₀, hη₀])
    (hsupp (by field_simp; ring)) (hsupp (by field_simp; ring))
  intro z hz
  linarith [key z hz]

/-- A tetrahedron with a common zero has a relation of total zero which does not vanish, and is one
at a vertex off the zero. -/
theorem exists_relation (hq : q ∈ K.faces) (h4 : q.card = 4) (hν : IsRelation h k q ν)
    (hν₁ : ∑ c ∈ q, ν c = 1) {c : E} (hc : c ∈ q) (hνne : ∀ z ∈ q, z ≠ c → ν z ≠ 0) :
    ∃ η, IsRelation h k q η ∧ ∑ z ∈ q, η z = 0 ∧ (∃ z ∈ q, η z ≠ 0) ∧ (ν c = 0 → η c = 1) := by
  classical
  obtain ⟨a, b, d, hab, had, hbd, he⟩ := Finset.card_eq_three.1
    (show (q.erase c).card = 3 by rw [Finset.card_erase_of_mem hc, h4])
  have hmem : ∀ {z}, z = a ∨ z = b ∨ z = d → z ∈ q ∧ z ≠ c := fun {z} hz ↦ by
    have : z ∈ q.erase c := by rw [he]; simpa using hz
    exact ⟨Finset.mem_of_mem_erase this, Finset.ne_of_mem_erase this⟩
  obtain ⟨⟨ha, hac⟩, hb, hbc⟩ := And.intro (hmem (.inl rfl)) (hmem (.inr (.inl rfl)))
  obtain ⟨hd, hdc⟩ := hmem (.inr (.inr rfl))
  set D := h a * k b - h b * k a
  have hD : D ≠ 0 := sub_ne_zero.2 (hP.ne q hq a ha b hb hab)
  let η₀ : E → ℝ := fun z ↦ if z = c then 1 else if z = a then (h b * k c - h c * k b) / D
    else if z = b then (h c * k a - h a * k c) / D else 0
  have hrel : IsRelation h k q η₀ := by
    have key : ∀ f : E → ℝ, ∑ z ∈ q, η₀ z * f z =
        f c + ((h b * k c - h c * k b) / D * f a + (h c * k a - h a * k c) / D * f b) := fun f ↦ by
      rw [← Finset.add_sum_erase q _ hc, he, Finset.sum_insert (by simp [hab, had]),
        Finset.sum_insert (by simp [hbd]), Finset.sum_singleton]
      simp [η₀, hac, hbc, hdc, hab.symm, had.symm, hbd.symm]
    constructor <;> rw [key] <;> field_simp <;> simp only [D] <;> ring
  refine ⟨fun z ↦ 1 * η₀ z + -(∑ w ∈ q, η₀ w) * ν z, hrel.combine hν _ _, ?_, ?_,
    fun h0 ↦ by simp [η₀, h0]⟩
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hν₁]
  · by_contra! hall
    have hd0 : η₀ d = 0 := by simp [η₀, hdc, had.symm, hbd.symm]
    have h1 := hall d hd
    rw [hd0, mul_zero, zero_add, mul_eq_zero] at h1
    have h2 := hall c hc
    rw [h1.resolve_right (hνne d hd hdc)] at h2
    simp [η₀] at h2

end HasIndependentValues

section Manifold

variable [FiniteDimensional ℝ E] {K₂ : Geometry.SimplicialComplex ℝ E} {s : Finset E} {v : E}
  (hP : HasIndependentValues K h k) (hK : K.faces.Finite) (hX : IsPLManifoldSet 3 K.space)
  (hsub : IsSubdivision K₂ K)

include hP hK hX hsub

/-- A face of a subdivision on which both maps vanish is a vertex or an edge, and an edge has its
open part inside a tetrahedron. -/
theorem card_le_two_of_subset_doubleLocus (hs : s ∈ K₂.faces)
    (hsC : convexHull ℝ (s : Set E) ⊆ doubleLocus K h k) :
    s.card ≤ 2 ∧ (s.card = 2 →
      ∃ q ∈ K.faces, q.card = 4 ∧ (s : Set E) ⊆ convexHull ℝ (q : Set E) ∧
        openFace s ⊆ openFace q) := by
  classical
  have hcarrier : ∀ t : Finset E, t ⊆ s → 2 ≤ t.card → ∃ q ∈ K.faces, q.card = 4 ∧
      (t : Set E) ⊆ convexHull ℝ (q : Set E) ∧ openFace t ⊆ openFace q := by
    intro t hts ht
    have htK := K₂.down_closed hs hts (Finset.card_pos.1 (by omega))
    obtain ⟨q, hq, htq⟩ := hsub.exists_openFace_subset htK
    have hsubq : (t : Set E) ⊆ convexHull ℝ (q : Set E) := fun z hz ↦ by
      by_contra hzq
      obtain ⟨y, hy, hyV⟩ := exists_mem_openFace_inter (subset_convexHull ℝ (t : Set E) hz)
        (q.finite_toSet.isClosed_convexHull ℝ).isOpen_compl hzq
      exact hyV (openFace_subset_convexHull q (htq hy))
    obtain ⟨x, hx⟩ := openFace_nonempty (Finset.card_pos.1 (by omega : 0 < t.card))
    have hxC := hsC (convexHull_mono (Finset.coe_subset.2 hts) (openFace_subset_convexHull t hx))
    obtain ⟨U, φ, hφ, hxU⟩ := hX x hxC.1
    refine ⟨q, hq, ?_, hsubq, htq⟩
    have h3 := hP.three_le_card hq (htq hx) hxC
    have h4 := card_le hK hφ (htq hx) hxU hq subset_rfl
    by_contra hne
    have huniq : ∀ z ∈ t, z = x := fun z hz ↦
      hP.eq_of_card_three hq (by omega) (htq hx) hxC (hsubq hz)
        (hsC (subset_convexHull ℝ _ (hts hz)))
    have hle : t.card ≤ 1 := Finset.card_le_one.2 fun z hz w hw ↦ by rw [huniq z hz, huniq w hw]
    omega
  refine ⟨?_, fun h2 ↦ hcarrier s subset_rfl h2.ge⟩
  by_contra hlt
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (show 3 ≤ s.card by omega)
  obtain ⟨q, hq, h4, htq, -⟩ := hcarrier t hts (by omega)
  obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := Finset.card_eq_three.1 htc
  have hz : ∀ z ∈ ({a, b, d} : Finset E), z ∈ convexHull ℝ (q : Set E) ∧
      z ∈ doubleLocus K h k := fun z hz ↦
    ⟨htq hz, hsC (subset_convexHull ℝ _ (hts hz))⟩
  obtain ⟨⟨haq, haC⟩, ⟨hbq, hbC⟩, hdq, hdC⟩ := And.intro (hz a (by simp))
    (And.intro (hz b (by simp)) (hz d (by simp)))
  have hsum := fun {z : E} (hz : z ∈ convexHull ℝ (q : Set E)) ↦ (bary_spec hq hz).2.2
  have hrel : ∀ {z}, z ∈ convexHull ℝ (q : Set E) → z ∈ doubleLocus K h k →
      IsRelation h k q (fun c ↦ 1 * bary K c z + -1 * bary K c a) ∧
        ∑ c ∈ q, (1 * bary K c z + -1 * bary K c a) = 0 ∧
        ∑ c ∈ q, (1 * bary K c z + -1 * bary K c a) • c = z - a := fun hzq hzC ↦
    ⟨(isRelation_bary hq hzq hzC).combine (isRelation_bary hq haq haC) _ _,
      by simp [Finset.sum_add_distrib, Finset.sum_neg_distrib, (hsum hzq).1, (hsum haq).1],
      by simp [add_smul, Finset.sum_add_distrib, Finset.sum_neg_distrib, (hsum hzq).2,
        (hsum haq).2, sub_eq_add_neg]⟩
  obtain ⟨hb₁, hb₂, hb₃⟩ := hrel hbq hbC
  obtain ⟨hd₁, hd₂, hd₃⟩ := hrel hdq hdC
  obtain ⟨c, hc, hcne⟩ : ∃ c ∈ q, 1 * bary K c b + -1 * bary K c a ≠ 0 := by
    by_contra! hall
    rw [Finset.sum_eq_zero fun c hc ↦ by rw [hall c hc, zero_smul], eq_comm, sub_eq_zero] at hb₃
    exact hab hb₃.symm
  have hmul := hP.exists_eq_mul hq h4 (isRelation_bary hq haq haC) (hsum haq).1 hb₁ hb₂ hc hcne
    hd₁ hd₂
  rw [Finset.sum_congr rfl fun z hz ↦ by rw [hmul z hz, mul_smul], ← Finset.smul_sum, hb₃] at hd₃
  set r := (1 * bary K c d + -1 * bary K c a) / (1 * bary K c b + -1 * bary K c a)
  have hind := K₂.indep (K₂.down_closed hs hts (by simp))
  have hw := hind.eq_zero_of_sum_eq_zero_subtype
    (w := fun z ↦ if z = d then 1 else if z = b then -r else r - 1)
    (by rw [Finset.sum_insert (by simp [hab, had]), Finset.sum_insert (by simp [hbd]),
      Finset.sum_singleton]; simp [hab, had, hbd])
    (by
      rw [Finset.sum_insert (by simp [hab, had]), Finset.sum_insert (by simp [hbd]),
        Finset.sum_singleton]
      simp only [if_neg hab, if_neg had, if_neg hbd, if_pos, neg_smul, sub_smul, one_smul]
      rw [smul_sub] at hd₃
      have : d = r • b - r • a + a := by rw [hd₃]; abel
      nth_rewrite 1 [this]
      abel) d (by simp)
  simp at hw

/-- In a subdivision in which the common zeros are a union of faces, the number of their edges at a
vertex is one on the boundary and two inside. -/
theorem card_curve_edges (hK₂ : K₂.faces.Finite)
    (hclosed : ∀ s ∈ K₂.faces, (openFace s ∩ doubleLocus K h k).Nonempty →
      convexHull ℝ (s : Set E) ⊆ doubleLocus K h k)
    (hv : {v} ∈ K₂.faces) (hvC : v ∈ doubleLocus K h k) {S : Finset (Finset E)}
    (hS : ∀ e, e ∈ S ↔ e ∈ K₂.faces ∧ e.card = 2 ∧ v ∈ e ∧
      convexHull ℝ (e : Set E) ⊆ doubleLocus K h k) :
    (v ∈ plBoundary 3 K.space → S.card = 1) ∧ (v ∉ plBoundary 3 K.space → S.card = 2) := by
  classical
  obtain ⟨f, hf, hvf⟩ := exists_face_mem_openFace K hvC.1
  obtain ⟨U, φ, hφ, hvU⟩ := hX v hvC.1
  have hf3 := hP.three_le_card hf hvf hvC
  -- the other end of an edge of zeros
  have hother : ∀ e ∈ S, ∃ w, w ≠ v ∧ e = {v, w} ∧ ∃ q ∈ K.faces, q.card = 4 ∧ f ⊆ q ∧
      w ∈ convexHull ℝ (q : Set E) ∧ openFace e ⊆ openFace q ∧ w ∈ doubleLocus K h k := by
    intro e he
    obtain ⟨heK, hec, hve, heC⟩ := (hS e).1 he
    obtain ⟨w, hw⟩ := Finset.card_eq_one.1
      (show (e.erase v).card = 1 by rw [Finset.card_erase_of_mem hve, hec])
    have he' : e = {v, w} := by rw [← Finset.insert_erase hve, hw]
    have hwv : w ≠ v := Finset.ne_of_mem_erase (hw ▸ Finset.mem_singleton_self w : w ∈ e.erase v)
    have hwe : w ∈ e := Finset.mem_of_mem_erase (hw ▸ Finset.mem_singleton_self w : w ∈ e.erase v)
    obtain ⟨q, hq, h4, heq, hopen⟩ :=
      (card_le_two_of_subset_doubleLocus hP hK hX hsub heK heC).2 hec
    exact ⟨w, hwv, he', q, hq, h4, face_subset_of_mem hf hq hvf (heq hve), heq hwe, hopen,
      heC (subset_convexHull ℝ _ hwe)⟩
  have hν : ∀ {q}, q ∈ K.faces → f ⊆ q → v ∈ convexHull ℝ (q : Set E) ∧
      IsRelation h k q (fun a ↦ bary K a v) ∧ ∑ a ∈ q, bary K a v = 1 := fun {q} hq hfq ↦ by
    have hvq := convexHull_mono (Finset.coe_subset.2 hfq) (openFace_subset_convexHull f hvf)
    exact ⟨hvq, isRelation_bary hq hvq hvC, (bary_spec hq hvq).2.2.1⟩
  -- in each admissible direction there is exactly one edge
  let side : Finset E → E → ℝ → Finset E → Prop := fun q c σ e ↦
    ∃ w ∈ e, w ∈ convexHull ℝ (q : Set E) ∧ 0 < (bary K c w - bary K c v) * σ
  have hside : ∀ q ∈ K.faces, q.card = 4 → f ⊆ q → ∀ η, IsRelation h k q η → ∑ a ∈ q, η a = 0 →
      (∀ a ∈ q, bary K a v = 0 → 0 < η a) → ∀ c ∈ q, η c ≠ 0 →
      ∃! e, e ∈ S ∧ side q c (η c) e := by
    intro q hq h4 hfq η hη hη₀ hadm c hc hηc
    obtain ⟨hvq, hvr, hv1⟩ := hν hq hfq
    set dir := ∑ a ∈ q, η a • a
    have hdiff : ∀ {w}, w ∈ convexHull ℝ (q : Set E) → w ∈ doubleLocus K h k →
        w - v = ((bary K c w - bary K c v) / η c) • dir := fun {w} hwq hwC ↦ by
      have hmul := hP.exists_eq_mul hq h4 hvr hv1 hη hη₀ hc hηc
        ((isRelation_bary hq hwq hwC).combine hvr 1 (-1))
        (by simp [Finset.sum_add_distrib, (bary_spec hq hwq).2.2.1, hv1])
      conv_lhs => rw [← (bary_spec hq hwq).2.2.2, ← (bary_spec hq hvq).2.2.2]
      rw [← Finset.sum_sub_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [← sub_smul, smul_smul]
      congr 1
      have := hmul a ha
      simp only [one_mul, neg_mul, ← sub_eq_add_neg] at this
      exact this
    -- existence along the ray
    obtain ⟨V, hV, hvV, hVs⟩ :=
      exists_star_nhds hK₂ hv (show v ∈ openFace ({v} : Finset E) by rw [openFace_singleton]; rfl)
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (v + ε • dir ∈ V) ∧ ∀ a ∈ q, 0 ≤ bary K a v + ε * η a := by
      refine (eventually_nhdsWithin_of_eventually_nhds
        (((continuous_const.add (continuous_id.smul continuous_const)).tendsto (0 : ℝ)).eventually
          (hV.mem_nhds (show v + (0 : ℝ) • dir ∈ V by simpa using hvV)))).and ?_
      rw [Finset.eventually_all]
      intro a ha
      rcases ((bary_spec hq hvq).1 a).eq_or_lt with h0 | h0
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact add_nonneg h0.le (mul_pos hε (hadm a ha h0.symm)).le
      · refine eventually_nhdsWithin_of_eventually_nhds
          ((((continuous_const.add (continuous_id.mul continuous_const)).tendsto (0 : ℝ)
            ).eventually_const_lt ?_).mono fun ε hε ↦ hε.le)
        simpa using h0
    obtain ⟨ε, hε, hyV, hw0⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ))).and hev).exists
    set y := v + ε • dir with hy
    have hy_eq : ∑ a ∈ q, (bary K a v + ε * η a) • a = y := by
      simp only [hy, dir, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
        (bary_spec hq hvq).2.2.2]
    have hw1 : ∑ a ∈ q, (bary K a v + ε * η a) = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hη₀, hv1, mul_zero, add_zero]
    have hyq : y ∈ convexHull ℝ (q : Set E) := Finset.mem_convexHull'.2 ⟨_, hw0, hw1, hy_eq⟩
    have hyC : y ∈ doubleLocus K h k := by
      refine ⟨K.convexHull_subset_space hq hyq, ?_, ?_⟩ <;>
        rw [vertexMap_eq_sum hq hyq, Finset.sum_congr rfl fun a ha ↦ by
          rw [← hy_eq, bary_eq hq hw0 hw1, if_pos ha]] <;>
        simp [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hvr.1, hvr.2, hη.1,
          hη.2]
    obtain ⟨r, hr, hvr', hyr⟩ := hVs y ⟨hsub.space_eq ▸ hyC.1, hyV⟩
    have hrC := hclosed r hr ⟨y, hyr, hyC⟩
    have hdir : dir ≠ 0 := fun h0 ↦ by
      have := (K.indep hq).eq_zero_of_sum_eq_zero_subtype hη₀ h0 c hc
      exact hηc this
    have hyv : y ≠ v := fun h0 ↦ hdir (by simpa [hy, (Set.mem_Ioi.1 hε).ne'] using h0)
    have hr2 : r.card = 2 := by
      have h1 := (card_le_two_of_subset_doubleLocus hP hK hX hsub hr hrC).1
      by_contra hne
      have : r = {v} := (Finset.eq_of_subset_of_card_le hvr' (by simp; omega)).symm
      rw [this, openFace_singleton] at hyr
      exact hyv hyr
    have hrS : r ∈ S := (hS r).2 ⟨hr, hr2, Finset.singleton_subset_iff.1 hvr', hrC⟩
    obtain ⟨w, hwv, hrvw, q', hq', -, -, hwq', hopen', hwC⟩ := hother r hrS
    have hwq : w ∈ convexHull ℝ (q : Set E) :=
      convexHull_mono (Finset.coe_subset.2 (face_subset_of_mem hq' hq (hopen' hyr) hyq)) hwq'
    obtain ⟨l, hl, hl1, hly⟩ := id hyr
    rw [hrvw, Finset.sum_pair hwv.symm] at hl1 hly
    have hlw : 0 < l w := hl w (by simp [hrvw])
    have hcoord : ε = l w * ((bary K c w - bary K c v) / η c) := by
      have hzero : (ε - l w * ((bary K c w - bary K c v) / η c)) • dir = 0 := by
        rw [sub_smul, mul_smul, ← hdiff hwq hwC]
        have : ε • dir = y - v := by rw [hy]; abel
        rw [this, ← hly, show l v = 1 - l w by linarith, sub_smul, one_smul, smul_sub]
        abel
      exact sub_eq_zero.1 ((smul_eq_zero.1 hzero).resolve_right hdir)
    have hpos : 0 < (bary K c w - bary K c v) * η c := by
      have h1 : 0 < (bary K c w - bary K c v) / η c :=
        pos_of_mul_pos_right (hcoord ▸ hε) hlw.le
      have h2 := mul_pos h1 (mul_self_pos.2 hηc)
      field_simp at h2
      linarith
    refine ⟨r, ⟨hrS, w, by simp [hrvw], hwq, hpos⟩, ?_⟩
    rintro e ⟨he, w', hw'e, hw'q, hpos'⟩
    obtain ⟨w'', hw''v, he', -, -, -, -, -, -, hw''C⟩ := hother e he
    obtain rfl : w' = w'' := by
      rw [he', Finset.mem_insert, Finset.mem_singleton] at hw'e
      refine hw'e.resolve_left fun h0 ↦ ?_
      simp [h0] at hpos'
    -- two edges on one ray overlap
    have key : ∀ {a : E}, 0 < (bary K c a - bary K c v) * η c →
        0 < (bary K c a - bary K c v) / η c := fun {a} ha ↦ by
      have := div_pos ha (mul_self_pos.2 hηc)
      field_simp at this ⊢
      linarith
    set t := (bary K c w - bary K c v) / η c
    set t' := (bary K c w' - bary K c v) / η c
    have ht : 0 < t := key hpos
    have ht' : 0 < t' := key hpos'
    set m := min t t' / 2 with hm
    have hm0 : 0 < m := by positivity
    have hseg : ∀ {a : E} {s : ℝ}, a ≠ v → a - v = s • dir → m < s →
        v + m • dir ∈ openFace ({v, a} : Finset E) := fun {a s} hav ha hms ↦ by
      have hs : 0 < s := hm0.trans hms
      refine ⟨fun z ↦ if z = a then m / s else 1 - m / s, fun z _ ↦ ?_, ?_, ?_⟩
      · have : m / s < 1 := (div_lt_one hs).2 hms
        have := div_pos hm0 hs
        dsimp only
        split_ifs <;> linarith
      · rw [Finset.sum_pair hav.symm]; simp [hav.symm]
      · rw [Finset.sum_pair hav.symm]
        simp only [if_neg hav.symm, if_pos]
        have : m • dir = (m / s) • (a - v) := by rw [ha, smul_smul, div_mul_cancel₀ _ hs.ne']
        rw [this, sub_smul, one_smul, smul_sub]
        abel
    rw [he', hrvw]
    refine face_eq_of_mem_openFace (he' ▸ ((hS e).1 he).1) (hrvw ▸ hr)
      (hseg hw''v (hdiff hw'q hw''C) ?_) (hseg hwv (hdiff hwq hwC) ?_) <;>
      · rw [hm]; linarith [min_le_left t t', min_le_right t t']
  -- the two kinds of carriers
  have hbd := mem_plBoundary_iff_exists_face hK hφ hf hvf hvU
  rcases (show f.card = 3 ∨ f.card = 4 by
    have := card_le hK hφ hvf hvU hf subset_rfl; omega) with hc3 | hc4
  · -- on a triangle: one edge into each tetrahedron at it
    have hunique : ∀ w₀ ∉ f, insert w₀ f ∈ K.faces →
        ∃! e, e ∈ S ∧ ∃ w ∈ e, w ∈ convexHull ℝ ((insert w₀ f : Finset E) : Set E) ∧
          0 < bary K w₀ w := by
      intro w₀ hw₀ hq
      set q := insert w₀ f with hq'
      have h4 : q.card = 4 := by rw [hq', Finset.card_insert_of_notMem hw₀, hc3]
      obtain ⟨hvq, hvr, hv1⟩ := hν hq (Finset.subset_insert _ _)
      have hb0 : bary K w₀ v = 0 := (bary_spec hf (openFace_subset_convexHull f hvf)).2.1 w₀ hw₀
      obtain ⟨η, hη, hη₀, -, hη1⟩ := hP.exists_relation hq h4 hvr hv1 (Finset.mem_insert_self w₀ f)
        fun z hz hzw ↦ ((bary_pos_iff hf hvf z).2 ((Finset.mem_insert.1 hz).resolve_left hzw)).ne'
      have hηw := hη1 hb0
      have := hside q hq h4 (Finset.subset_insert _ _) η hη hη₀ (fun a ha h0 ↦ ?_) w₀
        (Finset.mem_insert_self _ _) (by simp [hηw])
      · simpa only [side, hb0, hηw, sub_zero, mul_one] using this
      · rcases Finset.mem_insert.1 ha with rfl | ha
        · simp [hηw]
        · exact absurd h0 ((bary_pos_iff hf hvf a).2 ha).ne'
    have hcover : ∀ e ∈ S, ∃ w₀ ∉ f, insert w₀ f ∈ K.faces ∧ ∃ w ∈ e,
        w ∈ convexHull ℝ ((insert w₀ f : Finset E) : Set E) ∧ 0 < bary K w₀ w := by
      intro e he
      obtain ⟨w, hwv, he', q, hq, h4, hfq, hwq, -, hwC⟩ := hother e he
      obtain ⟨w₀, hw₀q, hw₀⟩ := Finset.not_subset.1
        (fun hqf ↦ by have := Finset.card_le_card hqf; omega : ¬ q ⊆ f)
      have hins : insert w₀ f = q := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hw₀q hfq) (by rw [Finset.card_insert_of_notMem hw₀]; omega)
      refine ⟨w₀, hw₀, hins ▸ hq, w, by simp [he'], hins ▸ hwq,
        ((bary_spec hq hwq).1 w₀).lt_of_ne' fun h0 ↦ hwv ?_⟩
      refine hP.eq_of_card_three hf hc3 hvf hvC ?_ hwC
      have hsum := (bary_spec hq hwq).2.2
      rw [← hins, Finset.sum_insert hw₀, Finset.sum_insert hw₀, h0, zero_smul, zero_add,
        zero_add] at hsum
      exact Finset.mem_convexHull'.2
        ⟨_, fun z _ ↦ (bary_spec hq hwq).1 z, hsum.1, hsum.2⟩
    rcases exists_one_or_two_cofaces hK hφ hvf hvU hf subset_rfl hc3 with
      ⟨w₀, hw₀, hw₀f, hu⟩ | ⟨w₁, w₂, h₁, h₂, hne, hf₁, hf₂, hu⟩
    · refine ⟨fun _ ↦ ?_, fun hn ↦ absurd (hbd.2 ⟨f, hf, subset_rfl, hc3, w₀, hw₀, hw₀f, hu⟩) hn⟩
      obtain ⟨e, he, huniq⟩ := hunique w₀ hw₀ hw₀f
      refine Finset.card_eq_one.2 ⟨e, Finset.eq_singleton_iff_unique_mem.2 ⟨he.1, fun e' he' ↦ ?_⟩⟩
      obtain ⟨w', hw', hw'f, hrest⟩ := hcover e' he'
      obtain rfl := hu w' hw' hw'f
      exact huniq e' ⟨he', hrest⟩
    · refine ⟨fun hb ↦ ?_, fun _ ↦ ?_⟩
      · obtain ⟨t, ht, hft, htc, w, hw, hwt, huw⟩ := hbd.1 hb
        obtain rfl : f = t := Finset.eq_of_subset_of_card_le hft (by omega)
        exact absurd ((huw w₁ h₁ hf₁).trans (huw w₂ h₂ hf₂).symm) hne
      · obtain ⟨e₁, he₁, hu₁⟩ := hunique w₁ h₁ hf₁
        obtain ⟨e₂, he₂, hu₂⟩ := hunique w₂ h₂ hf₂
        refine Finset.card_eq_two.2 ⟨e₁, e₂, fun h12 ↦ ?_, ?_⟩
        · -- an edge into both tetrahedra would end in their common triangle
          obtain ⟨a, ha, haq, hapos⟩ := he₁.2
          obtain ⟨b, hb, hbq, hbpos⟩ := he₂.2
          obtain ⟨w, -, hew, -⟩ := hother e₁ he₁.1
          have hav : ∀ {c : E} {w₀ : E}, w₀ ∉ f → c ∈ e₁ → 0 < bary K w₀ c → c = w := by
            intro c w₀ hw₀ hc hpos
            rw [hew, Finset.mem_insert, Finset.mem_singleton] at hc
            refine hc.resolve_left fun h0 ↦ ?_
            rw [h0, (bary_spec hf (openFace_subset_convexHull f hvf)).2.1 w₀ hw₀] at hpos
            exact lt_irrefl _ hpos
          obtain rfl := hav h₁ ha hapos
          obtain rfl := hav h₂ (h12 ▸ hb) hbpos
          have hw2 : w₂ ∈ insert w₁ f := by
            by_contra hnot
            rw [(bary_spec hf₁ haq).2.1 w₂ hnot] at hbpos
            exact lt_irrefl _ hbpos
          exact hne ((Finset.mem_insert.1 hw2).resolve_right h₂).symm
        · refine Finset.Subset.antisymm (fun e' he' ↦ ?_)
            (Finset.insert_subset he₁.1 (Finset.singleton_subset_iff.2 he₂.1))
          obtain ⟨w', hw', hw'f, hrest⟩ := hcover e' he'
          rcases hu w' hw' hw'f with rfl | rfl
          · simp [hu₁ e' ⟨he', hrest⟩]
          · simp [hu₂ e' ⟨he', hrest⟩]
  · -- inside a tetrahedron: one edge each way
    obtain ⟨hvq, hvr, hv1⟩ := hν hf subset_rfl
    have hWne : ∀ z ∈ f, bary K z v ≠ 0 := fun z hz ↦ ((bary_pos_iff hf hvf z).2 hz).ne'
    obtain ⟨c₀, hc₀⟩ := K.nonempty_of_mem_faces hf
    obtain ⟨η, hη, hη₀, ⟨c, hc, hηc⟩, -⟩ :=
      hP.exists_relation hf hc4 hvr hv1 hc₀ fun z hz _ ↦ hWne z hz
    obtain ⟨e₁, ⟨he₁, hs₁⟩, hu₁⟩ := hside f hf hc4 subset_rfl η hη hη₀
      (fun a ha h0 ↦ absurd h0 (hWne a ha)) c hc hηc
    have hneg : IsRelation h k f (fun a ↦ -η a) := by
      simpa using hη.combine hη (-1) 0
    obtain ⟨e₂, ⟨he₂, hs₂⟩, hu₂⟩ := hside f hf hc4 subset_rfl (fun a ↦ -η a) hneg
      (by simp [hη₀]) (fun a ha h0 ↦ absurd h0 (hWne a ha)) c hc (neg_ne_zero.2 hηc)
    refine ⟨fun hb ↦ ?_, fun _ ↦ ?_⟩
    · exact absurd ((hφ.mem_plBoundary_iff ⟨hvC.1, hvU⟩).1 hb)
        (pos_of_mem_openFace_of_card hφ hf hc4 hvf hvU).ne'
    refine Finset.card_eq_two.2 ⟨e₁, e₂, fun h12 ↦ ?_, ?_⟩
    · obtain ⟨a, ha, -, hapos⟩ := hs₁
      obtain ⟨b, hb, -, hbpos⟩ := hs₂
      obtain ⟨w, -, hew, -⟩ := hother e₁ he₁
      have hav : ∀ {z : E} {σ : ℝ}, z ∈ e₁ → 0 < (bary K c z - bary K c v) * σ → z = w := by
        intro z σ hz hpos
        rw [hew, Finset.mem_insert, Finset.mem_singleton] at hz
        exact hz.resolve_left fun h0 ↦ by simp [h0] at hpos
      obtain rfl := hav ha hapos
      obtain rfl := hav (h12 ▸ hb) hbpos
      linarith
    · refine Finset.Subset.antisymm (fun e he ↦ ?_)
        (Finset.insert_subset he₁ (Finset.singleton_subset_iff.2 he₂))
      obtain ⟨w, hwv, he', q, hq, h4, hfq, hwq, -, hwC⟩ := hother e he
      obtain rfl : f = q := Finset.eq_of_subset_of_card_le hfq (by omega)
      have hne : bary K c w - bary K c v ≠ 0 := fun h0 ↦ hwv ?_
      · rcases lt_or_gt_of_ne (mul_ne_zero hne hηc) with hlt | hgt
        · simp [hu₂ e ⟨he, w, by simp [he'], hwq, by linarith⟩]
        · simp [hu₁ e ⟨he, w, by simp [he'], hwq, hgt⟩]
      · have hmul := hP.exists_eq_mul hf hc4 hvr hv1 hη hη₀ hc hηc
          ((isRelation_bary hf hwq hwC).combine hvr 1 (-1))
          (by simp [Finset.sum_add_distrib, (bary_spec hf hwq).2.2.1, hv1])
        rw [← (bary_spec hf hwq).2.2.2, ← (bary_spec hf hvq).2.2.2]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have hz : 1 * bary K c w + -1 * bary K c v = 0 := by linarith
        have := hmul a ha
        simp only [hz, zero_div, zero_mul] at this
        rw [show bary K a w = bary K a v by linarith]

end Manifold

end Canon
