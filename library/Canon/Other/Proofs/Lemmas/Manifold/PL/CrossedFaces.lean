import Canon.Other.Proofs.Lemmas.Manifold.PL.Face
import Canon.Other.Proofs.Lemmas.Topology.ClosedTilePotential
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Convex.Contractible

/-!
# The cells of the zero set of a vertex map

A map that is affine on the faces of a complex and zero at no vertex crosses the faces with
vertices of both signs, each in a convex cell. An open and compact part of the zero set is a union
of cells, and when it is simply connected every cocycle mod 2 on its cells is a coboundary.

## Main definitions

* `Canon.IsCrossed`: a face with vertices of both signs.
* `Canon.zeroCell`: the zeros in a closed face.
* `Canon.zeroPoint`: a zero in an open face.
* `Canon.IsZeroPiece`: an open and compact part of the zero set.
* `Canon.IsZeroPiece.faces`: the crossed faces with cells in such a part.

## Main results

* `Canon.IsZeroPiece.exists_potential`: a cocycle on the cells is a coboundary.
-/

open Set Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Geometry.SimplicialComplex ℝ E} {h : E → ℝ} {s t σ τ : Finset E} {x : E}

/-- A face is crossed when `h` takes both signs at its vertices. -/
def IsCrossed (h : E → ℝ) (s : Finset E) : Prop :=
  (∃ u ∈ s, 0 < h u) ∧ ∃ w ∈ s, h w < 0

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A face around a crossed one is crossed. -/
theorem IsCrossed.mono (hs : IsCrossed h s) (hst : s ⊆ t) : IsCrossed h t :=
  ⟨hs.1.imp fun _ hu ↦ ⟨hst hu.1, hu.2⟩, hs.2.imp fun _ hw ↦ ⟨hst hw.1, hw.2⟩⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A crossed face has two vertices or more. -/
theorem IsCrossed.two_le_card (hs : IsCrossed h s) : 2 ≤ s.card := by
  obtain ⟨⟨u, hu, hu'⟩, w, hw, hw'⟩ := hs
  exact Finset.one_lt_card.2 ⟨u, hu, w, hw, fun e ↦ (hw'.trans (e ▸ hu')).false⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A crossed face contains a crossed edge. -/
theorem IsCrossed.exists_edge (hs : IsCrossed h s) : ∃ a ⊆ s, a.card = 2 ∧ IsCrossed h a := by
  classical
  obtain ⟨⟨u, hu, hu'⟩, w, hw, hw'⟩ := hs
  exact ⟨{u, w}, by simp [Finset.insert_subset_iff, hu, hw],
    Finset.card_pair fun e ↦ (hw'.trans (e ▸ hu')).false,
    ⟨u, by simp, hu'⟩, ⟨w, by simp, hw'⟩⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Two crossed edges of a crossed triangle and no more. -/
theorem IsCrossed.exists_pair [DecidableEq E] (hs : IsCrossed h s) (hne : ∀ v, h v ≠ 0)
    (hs₃ : s.card = 3) :
    ∃ a b, a ≠ b ∧ a ⊆ s ∧ b ⊆ s ∧ a.card = 2 ∧ b.card = 2 ∧ IsCrossed h a ∧ IsCrossed h b ∧
      ∀ e ⊆ s, e.card = 2 → IsCrossed h e → e = a ∨ e = b := by
  obtain ⟨⟨u, hu, hu'⟩, w, hw, hw'⟩ := hs
  have huw : u ≠ w := fun e ↦ (hw'.trans (e ▸ hu')).false
  obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (show (s \ {u, w}).card = 1 by
    rw [Finset.card_sdiff_of_subset (by simp [Finset.insert_subset_iff, hu, hw]), hs₃,
      Finset.card_pair huw])
  have hzs : z ∈ s ∧ z ≠ u ∧ z ≠ w := by
    simpa using Finset.mem_sdiff.1 (hz.symm.subset (Finset.mem_singleton_self z))
  have hall : ∀ v ∈ s, v = u ∨ v = w ∨ v = z := fun v hv ↦ by
    by_contra! hv'
    exact hv'.2.2 (Finset.mem_singleton.1 (hz ▸ Finset.mem_sdiff.2 ⟨hv, by simp [hv'.1, hv'.2.1]⟩))
  have key : ∀ e ⊆ s, e.card = 2 → IsCrossed h e →
      ∃ p ∈ e, ∃ q ∈ e, 0 < h p ∧ h q < 0 ∧ e = {p, q} := by
    rintro e - he ⟨⟨p, hp, hp'⟩, q, hq, hq'⟩
    exact ⟨p, hp, q, hq, hp', hq', (Finset.eq_of_subset_of_card_le
      (by simp [Finset.insert_subset_iff, hp, hq])
      (by rw [he, Finset.card_pair (show p ≠ q from fun e ↦ (hq'.trans (e ▸ hp')).false)])).symm⟩
  have hwu : IsCrossed h ({u, w} : Finset E) := ⟨⟨u, by simp, hu'⟩, ⟨w, by simp, hw'⟩⟩
  rcases lt_or_gt_of_ne (hne z) with hz' | hz'
  · refine ⟨{u, w}, {u, z}, fun e ↦ ?_, by simp [Finset.insert_subset_iff, hu, hw],
      by simp [Finset.insert_subset_iff, hu, hzs.1], Finset.card_pair huw,
      Finset.card_pair hzs.2.1.symm, hwu, ⟨⟨u, by simp, hu'⟩, ⟨z, by simp, hz'⟩⟩,
      fun e he he₂ hec ↦ ?_⟩
    · have : z ∈ ({u, w} : Finset E) := e ▸ by simp
      simp [hzs.2.1, hzs.2.2] at this
    · obtain ⟨p, hp, q, hq, hp', hq', rfl⟩ := key e he he₂ hec
      rcases hall p (he hp) with rfl | rfl | rfl
      · rcases hall q (he hq) with rfl | rfl | rfl
        exacts [absurd hu' hq'.not_gt, .inl rfl, .inr rfl]
      exacts [absurd hw' hp'.not_gt, absurd hz' hp'.not_gt]
  · refine ⟨{u, w}, {z, w}, fun e ↦ ?_, by simp [Finset.insert_subset_iff, hu, hw],
      by simp [Finset.insert_subset_iff, hzs.1, hw], Finset.card_pair huw,
      Finset.card_pair hzs.2.2, hwu, ⟨⟨z, by simp, hz'⟩, ⟨w, by simp, hw'⟩⟩,
      fun e he he₂ hec ↦ ?_⟩
    · have : z ∈ ({u, w} : Finset E) := e ▸ by simp
      simp [hzs.2.1, hzs.2.2] at this
    · obtain ⟨p, hp, q, hq, hp', hq', rfl⟩ := key e he he₂ hec
      rcases hall q (he hq) with rfl | rfl | rfl
      · exact absurd hu' hq'.not_gt
      · rcases hall p (he hp) with rfl | rfl | rfl
        exacts [.inl rfl, absurd hw' hp'.not_gt, .inr rfl]
      · exact absurd hz' hq'.not_gt

variable (K h) in
/-- The zeros of the vertex map in a closed face. -/
def zeroCell (s : Finset E) : Set E :=
  convexHull ℝ (s : Set E) ∩ {x | vertexMap K h x = 0}

/-- The cell of a face grows with the face. -/
theorem zeroCell_mono (hst : s ⊆ t) : zeroCell K h s ⊆ zeroCell K h t :=
  inter_subset_inter_left _ (convexHull_mono (Finset.coe_subset.2 hst))

/-- A zero in an open face makes the face crossed. -/
theorem isCrossed_of_mem_openFace (hne : ∀ v, h v ≠ 0) (hs : s ∈ K.faces) (hx : x ∈ openFace s)
    (h₀ : vertexMap K h x = 0) : IsCrossed h s := by
  rw [vertexMap_eq_sum hs (openFace_subset_convexHull s hx)] at h₀
  simp only [smul_eq_mul] at h₀
  have hpos := fun v (hv : v ∈ s) ↦ (bary_pos_iff hs hx v).2 hv
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
  constructor <;> by_contra! hcon
  all_goals
    refine hne v ((mul_eq_zero.1 ?_).resolve_left (hpos v hv).ne')
  · exact (Finset.sum_eq_zero_iff_of_nonpos fun u hu ↦
      mul_nonpos_of_nonneg_of_nonpos (hpos u hu).le (hcon u hu)).1 h₀ v hv
  · exact (Finset.sum_eq_zero_iff_of_nonneg fun u hu ↦
      mul_nonneg (hpos u hu).le (hcon u hu)).1 h₀ v hv

/-- A crossed face has a zero in its open face. -/
theorem IsCrossed.exists_mem_openFace (hc : IsCrossed h s) (hs : s ∈ K.faces) :
    ∃ x ∈ openFace s, vertexMap K h x = 0 := by
  classical
  -- weights that are one somewhere, positive everywhere and of weighted sum zero
  obtain ⟨u, hu, hu'⟩ := hc.1
  obtain ⟨w, hw, hw'⟩ := hc.2
  set S := ∑ v ∈ s, h v
  let d : E → ℝ := fun v ↦
    1 + (if v = u then max 0 (-S) / h u else 0) + (if v = w then max 0 S / (-h w) else 0)
  have hd : ∀ v ∈ s, 0 < d v := fun v _ ↦ by
    have h₁ : 0 ≤ max 0 (-S) / h u := div_nonneg (le_max_left _ _) hu'.le
    have h₂ : 0 ≤ max 0 S / (-h w) := div_nonneg (le_max_left _ _) (by linarith)
    simp only [d]
    split_ifs <;> linarith
  have hsum : ∑ v ∈ s, d v * h v = 0 := by
    simp only [d, add_mul, one_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', hu, hw, if_true]
    rw [div_mul_cancel₀ _ hu'.ne', div_neg, neg_mul, div_mul_cancel₀ _ hw'.ne]
    rcases le_total 0 S with hS | hS
    · simp [max_eq_right hS, max_eq_left (neg_nonpos.2 hS), S]
    · simp [max_eq_left hS, max_eq_right (neg_nonneg.2 hS), S]
  have hD : 0 < ∑ v ∈ s, d v := Finset.sum_pos hd ⟨u, hu⟩
  have hw₁ : ∑ v ∈ s, d v / ∑ v ∈ s, d v = 1 := by rw [← Finset.sum_div, div_self hD.ne']
  have hw₀ : ∀ v ∈ s, 0 < d v / ∑ v ∈ s, d v := fun v hv ↦ div_pos (hd v hv) hD
  refine ⟨∑ v ∈ s, (d v / ∑ v ∈ s, d v) • v, ⟨_, hw₀, hw₁, rfl⟩, ?_⟩
  rw [vertexMap_eq_sum hs (openFace_subset_convexHull _ ⟨_, hw₀, hw₁, rfl⟩)]
  calc ∑ v ∈ s, bary K v (∑ v ∈ s, (d v / ∑ v ∈ s, d v) • v) • h v
      = ∑ v ∈ s, d v * h v / ∑ v ∈ s, d v := Finset.sum_congr rfl fun v hv ↦ by
        rw [bary_eq_of_pos hs hw₀ hw₁, if_pos hv, smul_eq_mul, div_mul_eq_mul_div]
    _ = 0 := by rw [← Finset.sum_div, hsum, zero_div]

open scoped Classical in
variable (K h) in
/-- A zero in the open simplex of a crossed face. -/
noncomputable def zeroPoint (s : Finset E) : E :=
  if hx : ∃ x ∈ openFace s, vertexMap K h x = 0 then hx.choose else 0

/-- The chosen zero of a crossed face is in its open simplex and in its cell. -/
theorem IsCrossed.zeroPoint_mem (hc : IsCrossed h s) (hs : s ∈ K.faces) :
    zeroPoint K h s ∈ openFace s ∧ zeroPoint K h s ∈ zeroCell K h s := by
  have hex := hc.exists_mem_openFace hs
  simp only [zeroPoint, dif_pos hex]
  obtain ⟨h₁, h₂⟩ := hex.choose_spec
  exact ⟨h₁, openFace_subset_convexHull s h₁, h₂⟩

/-- The zero of a crossed edge is unique. -/
theorem eq_of_mem_zeroCell (hs : s ∈ K.faces) (hs₂ : s.card = 2) (hc : IsCrossed h s) {y : E}
    (hx : x ∈ zeroCell K h s) (hy : y ∈ zeroCell K h s) : x = y := by
  classical
  obtain ⟨⟨u, hu, hu'⟩, w, hw, hw'⟩ := hc
  have huw : u ≠ w := fun e ↦ (hw'.trans (e ▸ hu')).false
  obtain rfl : s = {u, w} := (Finset.eq_of_subset_of_card_le
    (by simp [Finset.insert_subset_iff, hu, hw]) (by rw [hs₂, Finset.card_pair huw])).symm
  have key : ∀ {z : E}, z ∈ zeroCell K h {u, w} →
      bary K u z = -h w / (h u - h w) ∧ bary K w z = h u / (h u - h w) := by
    rintro z ⟨hz, hz₀⟩
    obtain ⟨-, -, hsum, -⟩ := bary_spec hs hz
    rw [mem_ofPred_eq, vertexMap_eq_sum hs hz, Finset.sum_pair huw] at hz₀
    rw [Finset.sum_pair huw] at hsum
    simp only [smul_eq_mul] at hz₀
    have hd : h u - h w ≠ 0 := by linarith
    constructor <;> rw [eq_div_iff hd]
    · linear_combination hz₀ - h w * hsum
    · linear_combination h u * hsum - hz₀
  rw [← (bary_spec hs hx.1).2.2.2, ← (bary_spec hs hy.1).2.2.2, Finset.sum_pair huw,
    Finset.sum_pair huw, (key hx).1, (key hx).2, (key hy).1, (key hy).2]

variable [FiniteDimensional ℝ E]

/-- A cell is convex. -/
theorem convex_zeroCell (hs : s ∈ K.faces) : Convex ℝ (zeroCell K h s) := by
  obtain ⟨g, hg⟩ := exists_affine_interpolation (K.indep hs) h
  have : zeroCell K h s = convexHull ℝ (s : Set E) ∩ g ⁻¹' {0} := by
    ext x
    exact and_congr_right fun hx ↦ by
      rw [mem_ofPred_eq, vertexMap_eq_affine hs hx hg, mem_preimage, mem_singleton_iff]
  rw [this]
  exact (convex_convexHull ℝ _).inter (Convex.affine_preimage g.toAffineMap (convex_singleton 0))

/-- A cell is closed. -/
theorem isClosed_zeroCell (hK : K.faces.Finite) (hs : s ∈ K.faces) :
    IsClosed (zeroCell K h s) :=
  ((isPiecewiseAffineOn_vertexMap hK h).1.mono
    (K.convexHull_subset_space hs)).preimage_isClosed_of_isClosed
      (s.finite_toSet.isClosed_convexHull ℝ) isClosed_singleton

/-- An open and compact part of the zero set of a vertex map which is zero at no vertex. -/
structure IsZeroPiece (K : Geometry.SimplicialComplex ℝ E) (h : E → ℝ) (D : Set E) : Prop where
  finite : K.faces.Finite
  ne_zero : ∀ v, h v ≠ 0
  isCompact : IsCompact D
  exists_isOpen : ∃ U, IsOpen U ∧ D = U ∩ {x | x ∈ K.space ∧ vertexMap K h x = 0}

namespace IsZeroPiece

variable {D : Set E} (P : IsZeroPiece K h D)

omit [FiniteDimensional ℝ E] in
/-- A point of the part lies in the space and is a zero. -/
theorem mem_space (P : IsZeroPiece K h D) (hx : x ∈ D) :
    x ∈ K.space ∧ vertexMap K h x = 0 := by
  obtain ⟨U, -, rfl⟩ := P.exists_isOpen
  exact hx.2

open scoped Classical in
/-- The crossed faces whose cells lie in the part. -/
noncomputable def faces (P : IsZeroPiece K h D) : Finset (Finset E) :=
  P.finite.toFinset.filter fun s ↦ IsCrossed h s ∧ zeroCell K h s ⊆ D

omit [FiniteDimensional ℝ E] in
/-- Membership in the faces of the part. -/
theorem mem_faces : s ∈ P.faces ↔ s ∈ K.faces ∧ IsCrossed h s ∧ zeroCell K h s ⊆ D := by
  simp [faces]

/-- A cell that meets the part lies in it. -/
theorem zeroCell_subset (P : IsZeroPiece K h D) (hs : s ∈ K.faces) (hx : x ∈ zeroCell K h s)
    (hxD : x ∈ D) : zeroCell K h s ⊆ D := by
  obtain ⟨U, hU, hD⟩ := P.exists_isOpen
  have hZ : zeroCell K h s ⊆ {x | x ∈ K.space ∧ vertexMap K h x = 0} := fun y hy ↦
    ⟨K.convexHull_subset_space hs hy.1, hy.2⟩
  refine fun y hy ↦ by_contra fun hyD ↦ ?_
  obtain ⟨z, hz, hzU, hzD⟩ := (convex_zeroCell hs).isPreconnected U Dᶜ hU
    P.isCompact.isClosed.isOpen_compl (fun z hz ↦ by
      by_cases hzD : z ∈ D
      · exact .inl (hD.subset hzD).1
      · exact .inr hzD)
    ⟨x, hx, (hD.subset hxD).1⟩ ⟨y, hy, hyD⟩
  exact hzD (hD.superset ⟨hzU, hZ hz⟩)

/-- Crossed faces one in the other are in the part together. -/
theorem mem_faces_iff_of_subset (hs : s ∈ K.faces) (hc : IsCrossed h s) (ht : t ∈ K.faces)
    (hst : s ⊆ t) : s ∈ P.faces ↔ t ∈ P.faces := by
  simp only [P.mem_faces, hs, hc, ht, hc.mono hst, true_and]
  refine ⟨fun h' ↦ ?_, fun h' ↦ (zeroCell_mono hst).trans h'⟩
  obtain ⟨x, hx, hx₀⟩ := hc.exists_mem_openFace hs
  have hxs : x ∈ zeroCell K h s := ⟨openFace_subset_convexHull s hx, hx₀⟩
  exact P.zeroCell_subset ht (zeroCell_mono hst hxs) (h' hxs)

/-- Each point of the part lies in the open face of one of its faces. -/
theorem exists_mem_faces (hx : x ∈ D) : ∃ s ∈ P.faces, x ∈ openFace s := by
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K (P.mem_space hx).1
  exact ⟨s, P.mem_faces.2 ⟨hs, isCrossed_of_mem_openFace P.ne_zero hs hxs (P.mem_space hx).2,
    P.zeroCell_subset hs ⟨openFace_subset_convexHull s hxs, (P.mem_space hx).2⟩ hx⟩, hxs⟩

/-- An edge in a face of the part that is crossed is a face of the part. -/
theorem mem_faces_of_subset (ht : t ∈ P.faces) (hst : s ⊆ t) (hc : IsCrossed h s) :
    s ∈ P.faces :=
  (P.mem_faces_iff_of_subset
    (K.down_closed (P.mem_faces.1 ht).1 hst (Finset.card_pos.1 (by have := hc.two_le_card; omega)))
    hc (P.mem_faces.1 ht).1 hst).2 ht

open scoped Classical in
/-- A cocycle on the cells of a simply connected part is a coboundary: a value on the triangles
adding up to zero on each tetrahedron is the sum of values on their crossed edges. -/
theorem exists_potential [DecidableEq E] [SimplyConnectedSpace D] [LocallyPathConnectedSpace D]
    (φ : Finset E → ZMod 2)
    (hφ : ∀ t ∈ P.faces, t.card = 4 →
      ∑ v ∈ t, (if IsCrossed h (t.erase v) then φ (t.erase v) else 0) = 0) :
    ∃ f : Finset E → ZMod 2, ∀ τ ∈ P.faces, τ.card = 3 →
      φ τ = ∑ a ∈ τ.powersetCard 2 with IsCrossed h a, f a := by
  let Φ : Finset E → ZMod 2 := fun s ↦ if s.card = 3 ∧ IsCrossed h s then φ s else 0
  have four : ∀ σ ∈ P.faces, ∀ a ∈ σ, ∀ b ∈ σ, ∀ c ∈ σ, ∀ d ∈ σ,
      Φ {b, c, d} + Φ {a, c, d} + Φ {a, b, d} + Φ {a, b, c} = 0 := by
    intro σ hσ a ha b hb c hc d hd
    have hz : ∀ p q : E, Φ {p, q} = 0 := fun p q ↦ if_neg fun h ↦ by
      have := Finset.card_le_two (a := p) (b := q); omega
    have hsub : ({a, b, c, d} : Finset E) ⊆ σ := by
      simp [Finset.insert_subset_iff, ha, hb, hc, hd]
    have two : ∀ p : ZMod 2, p + p = 0 := fun p ↦ CharTwo.add_self_eq_zero p
    by_cases hab : a = b
    · subst hab; simp [hz, two]
    by_cases hac : a = c
    · subst hac
      simp [hz, Finset.insert_comm b a, Finset.pair_comm b a, two]
    by_cases had : a = d
    · subst had
      simp [hz, show ({b, c, a} : Finset E) = {a, b, c} by ext; simp; tauto, two]
    by_cases hbc : b = c
    · subst hbc; simp [hz, two]
    by_cases hbd : b = d
    · subst hbd
      simp [hz, Finset.pair_comm, two]
    by_cases hcd : c = d
    · subst hcd; simp [hz, two]
    have hcard : ({a, b, c, d} : Finset E).card = 4 := by simp [hab, hac, had, hbc, hbd, hcd]
    have e : ∀ p q r : E, ∀ s : Finset E, s = {p, q, r} → s.card = 3 →
        Φ {p, q, r} = if IsCrossed h s then φ s else 0 := by
      rintro p q r s rfl hs
      simp [Φ, hs]
    by_cases hcr : IsCrossed h ({a, b, c, d} : Finset E)
    · have hσ' : ({a, b, c, d} : Finset E) ∈ P.faces := P.mem_faces_of_subset hσ hsub hcr
      have h4 := hφ _ hσ' hcard
      rw [Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
        Finset.sum_pair hcd] at h4
      rw [e b c d (({a, b, c, d} : Finset E).erase a) (by simp [hab, hac, had]) (by
          simp [hab, hac, had, hbc, hbd, hcd]),
        e a c d (({a, b, c, d} : Finset E).erase b) (by
          ext v; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; grind)
          (by rw [Finset.card_erase_of_mem (by simp), hcard]),
        e a b d (({a, b, c, d} : Finset E).erase c) (by
          ext v; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; grind)
          (by rw [Finset.card_erase_of_mem (by simp), hcard]),
        e a b c (({a, b, c, d} : Finset E).erase d) (by
          ext v; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; grind)
          (by rw [Finset.card_erase_of_mem (by simp), hcard])]
      refine Eq.trans ?_ h4
      ring
    · have hzero : ∀ s ⊆ ({a, b, c, d} : Finset E), Φ s = 0 := fun s hs ↦
        if_neg fun hh ↦ hcr (hh.2.mono hs)
      rw [hzero _ (by simp), hzero _ (by simp [Finset.insert_subset_iff]),
        hzero _ (by simp [Finset.insert_subset_iff]), hzero _ (by simp [Finset.insert_subset_iff])]
      rfl
  -- the ends of a crossed edge and the change between two
  let pos : Finset E → E := fun a ↦ if he : ∃ u ∈ a, 0 < h u then he.choose else 0
  let neg : Finset E → E := fun a ↦ if he : ∃ w ∈ a, h w < 0 then he.choose else 0
  have hpos : ∀ {a}, IsCrossed h a → pos a ∈ a ∧ 0 < h (pos a) := fun {a} ha ↦ by
    simp only [pos, dif_pos ha.1]; exact ha.1.choose_spec
  have hneg : ∀ {a}, IsCrossed h a → neg a ∈ a ∧ h (neg a) < 0 := fun {a} ha ↦ by
    simp only [neg, dif_pos ha.2]; exact ha.2.choose_spec
  let Q : Finset E → Finset E → ZMod 2 := fun a b ↦
    Φ {pos a, neg a, neg b} + Φ {pos a, pos b, neg b}
  have hQ : ∀ σ : P.faces, ∀ a b d, (a ⊆ σ.1 ∧ IsCrossed h a) → (b ⊆ σ.1 ∧ IsCrossed h b) →
      (d ⊆ σ.1 ∧ IsCrossed h d) → Q a b + Q b d = Q a d := by
    rintro ⟨σ, hσ⟩ a b d ⟨haσ, ha⟩ ⟨hbσ, hb⟩ ⟨hdσ, hd⟩
    simp only at haσ hbσ hdσ
    have hnc : ∀ p q r : E, ((0 < h p ∧ 0 < h q ∧ 0 < h r) ∨ (h p < 0 ∧ h q < 0 ∧ h r < 0)) →
        Φ {p, q, r} = 0 := fun p q r hh ↦ if_neg fun hc ↦ by
      obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := hc.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hh with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
      · rcases hy with rfl | rfl | rfl <;> linarith
      · rcases hx with rfl | rfl | rfl <;> linarith
    obtain ⟨hu, hu'⟩ := hpos ha; obtain ⟨hv, hv'⟩ := hpos hb; obtain ⟨hx, hx'⟩ := hpos hd
    obtain ⟨hp, hp'⟩ := hneg ha; obtain ⟨hq, hq'⟩ := hneg hb; obtain ⟨hr, hr'⟩ := hneg hd
    -- change the negative end, then the positive one
    have h₁ := four σ hσ _ (haσ hu) _ (haσ hp) _ (hbσ hq) _ (hdσ hr)
    have h₂ := four σ hσ _ (haσ hu) _ (hbσ hv) _ (hbσ hq) _ (hdσ hr)
    have h₃ := four σ hσ _ (haσ hu) _ (hbσ hv) _ (hdσ hx) _ (hdσ hr)
    rw [hnc _ _ _ (.inr ⟨hp', hq', hr'⟩)] at h₁
    rw [hnc (pos a) (pos b) (pos d) (.inl ⟨hu', hv', hx'⟩)] at h₃
    simp only [Q]
    revert h₁ h₂ h₃
    generalize Φ {pos a, neg a, neg b} = i₁, Φ {pos a, neg b, neg d} = i₂,
      Φ {pos a, neg a, neg d} = i₃, Φ {pos b, neg b, neg d} = i₄, Φ {pos a, pos b, neg d} = i₅,
      Φ {pos a, pos b, neg b} = i₆, Φ {pos b, pos d, neg d} = i₇, Φ {pos a, pos d, neg d} = i₈
    revert i₁ i₂ i₃ i₄ i₅ i₆ i₇ i₈
    decide
  -- the cells as tiles
  have hm : ∀ σ : P.faces, ∃ a, a ⊆ σ.1 ∧ IsCrossed h a := fun σ ↦
    (P.mem_faces.1 σ.2).2.1.exists_edge.imp fun _ ha ↦ ⟨ha.1, ha.2.2⟩
  choose m hm using hm
  have hn : ∀ x : D, ∃ s, s ∈ P.faces ∧ (x : E) ∈ openFace s := fun x ↦
    P.exists_mem_faces x.2
  choose c hc hxc using hn
  have hn' : ∀ (σ : P.faces) (x : D), (x : E) ∈ zeroCell K h σ.1 →
      m ⟨c x, hc x⟩ ⊆ σ.1 ∧ IsCrossed h (m ⟨c x, hc x⟩) := fun σ x hx ↦
    ⟨(hm _).1.trans (face_subset_of_mem (P.mem_faces.1 (hc x)).1 (P.mem_faces.1 σ.2).1 (hxc x)
      hx.1), (hm _).2⟩
  obtain ⟨f, hf⟩ := exists_potential_of_closed_tiles
    (A := fun σ : P.faces ↦ ((↑) : D → E) ⁻¹' zeroCell K h σ.1)
    (fun σ ↦ (isClosed_zeroCell P.finite (P.mem_faces.1 σ.2).1).preimage continuous_subtype_val)
    (fun x ↦ ⟨⟨c x, hc x⟩, openFace_subset_convexHull _ (hxc x), (P.mem_space x.2).2⟩)
    (fun σ ↦ IsInducing.subtypeVal.isPreconnected_image.1 <| by
      rw [image_preimage_eq_inter_range, Subtype.range_coe,
        inter_eq_left.2 (P.mem_faces.1 σ.2).2.2]
      exact (convex_zeroCell (P.mem_faces.1 σ.2).1).isPreconnected)
    (fun a σ ↦ a ⊆ σ.1 ∧ IsCrossed h a) hm hn' hQ
  refine ⟨fun a ↦ if ha : a ∈ P.faces then f ⟨a, ha⟩ else 0, fun τ hτ hτ₃ ↦ ?_⟩
  obtain ⟨hτK, hτc, hτD⟩ := P.mem_faces.1 hτ
  obtain ⟨a, b, hab, haτ, hbτ, ha₂, hb₂, hac, hbc, hall⟩ := hτc.exists_pair P.ne_zero hτ₃
  have hset : (τ.powersetCard 2).filter (IsCrossed h) = {a, b} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun he ↦ hall e he.1.1 he.1.2 he.2,
      by rintro (rfl | rfl) <;> exact ⟨⟨‹_›, ‹_›⟩, ‹_›⟩⟩
  rw [hset, Finset.sum_pair hab]
  have ha := P.mem_faces_of_subset hτ haτ hac
  have hb := P.mem_faces_of_subset hτ hbτ hbc
  simp only [dif_pos ha, dif_pos hb]
  -- the potentials of the two edges against that of the triangle
  have key : ∀ e, e ⊆ τ → e.card = 2 → ∀ he : e ∈ P.faces,
      f ⟨e, he⟩ + f ⟨τ, hτ⟩ = Q e e + Q (m ⟨τ, hτ⟩) e := by
    intro e heτ he₂ he
    obtain ⟨heK, hec, heD⟩ := P.mem_faces.1 he
    obtain ⟨x, hx, hx₀⟩ := hec.exists_mem_openFace heK
    have hxe : x ∈ zeroCell K h e := ⟨openFace_subset_convexHull e hx, hx₀⟩
    have hfe := hf ⟨x, heD hxe⟩ ⟨e, he⟩ ⟨τ, hτ⟩ hxe (zeroCell_mono heτ hxe)
    have hsingle : ∀ e' ⊆ e, IsCrossed h e' → e' = e := fun e' hsub hc' ↦
      Finset.eq_of_subset_of_card_le hsub (he₂ ▸ hc'.two_le_card)
    have hce : c ⟨x, heD hxe⟩ = e :=
      face_eq_of_mem_openFace (P.mem_faces.1 (hc _)).1 heK (hxc _) hx
    have hme : m ⟨c ⟨x, heD hxe⟩, hc _⟩ = e :=
      hsingle _ ((hm _).1.trans hce.subset) (hm _).2
    have hme' : m ⟨e, he⟩ = e := hsingle _ (hm _).1 (hm _).2
    rwa [hme, hme'] at hfe
  have hQe : ∀ e, e ⊆ τ → IsCrossed h e → Q e e = 0 := fun e heτ hec ↦ by
    simpa using hQ ⟨τ, hτ⟩ e e e ⟨heτ, hec⟩ ⟨heτ, hec⟩ ⟨heτ, hec⟩
  have h₁ := key a haτ ha₂ ha
  have h₂ := key b hbτ hb₂ hb
  rw [hQe a haτ hac, zero_add] at h₁
  rw [hQe b hbτ hbc, zero_add] at h₂
  have h₃ := hQ ⟨τ, hτ⟩ _ _ _ (hm ⟨τ, hτ⟩) ⟨haτ, hac⟩ ⟨hbτ, hbc⟩
  have hφQ : φ τ = Q a b := by
    obtain ⟨hu, hu'⟩ := hpos hac; obtain ⟨hv, hv'⟩ := hpos hbc
    obtain ⟨hp, hp'⟩ := hneg hac; obtain ⟨hq, hq'⟩ := hneg hbc
    have hpair : ∀ {e}, e.card = 2 → pos e ∈ e → neg e ∈ e → pos e ≠ neg e → e = {pos e, neg e} :=
      fun {e} he h₁ h₂ hne ↦ (Finset.eq_of_subset_of_card_le
        (by simp [Finset.insert_subset_iff, h₁, h₂]) (by rw [he, Finset.card_pair hne])).symm
    have hune : ∀ {x y : E}, 0 < h x → h y < 0 → x ≠ y := fun hx hy e ↦ (hy.trans (e ▸ hx)).false
    have ha' := hpair ha₂ hu hp (hune hu' hp')
    have hb' := hpair hb₂ hv hq (hune hv' hq')
    have hz : ∀ x y : E, Φ {x, y} = 0 := fun x y ↦ if_neg fun h ↦ by
      have := Finset.card_le_two (a := x) (b := y); omega
    have hτ' : ∀ x y z : E, x ∈ τ → y ∈ τ → z ∈ τ → x ≠ y → x ≠ z → y ≠ z →
        Φ {x, y, z} = φ τ := fun x y z hx hy hz hxy hxz hyz ↦ by
      have e : ({x, y, z} : Finset E) = τ := Finset.eq_of_subset_of_card_le
        (by simp [Finset.insert_subset_iff, hx, hy, hz]) (by rw [hτ₃]; simp [hxy, hxz, hyz])
      simp [Φ, e, hτ₃, hτc]
    simp only [Q]
    by_cases huv : pos a = pos b
    · have hpq : neg a ≠ neg b := fun e ↦ hab (by rw [ha', hb', huv, e])
      rw [hτ' _ _ _ (haτ hu) (haτ hp) (hbτ hq) (hune hu' hp') (hune hu' hq') hpq, huv]
      simp [hz]
    · by_cases hpq : neg a = neg b
      · rw [hτ' _ _ _ (haτ hu) (hbτ hv) (hbτ hq) huv (hune hu' hq') (hune hv' hq'), ← hpq]
        simp [hz]
      · exfalso
        have h4 : ({pos a, pos b, neg a, neg b} : Finset E).card = 4 := by
          simp [huv, hune hu' hp', hune hu' hq', hune hv' hp', hune hv' hq', hpq]
        have := Finset.card_le_card (show ({pos a, pos b, neg a, neg b} : Finset E) ⊆ τ by
          simp [Finset.insert_subset_iff, haτ hu, haτ hp, hbτ hv, hbτ hq])
        omega
  rw [hφQ]
  revert h₁ h₂ h₃
  generalize f ⟨a, ha⟩ = x, f ⟨b, hb⟩ = y, f ⟨τ, hτ⟩ = z, Q (m ⟨τ, hτ⟩) a = p,
    Q (m ⟨τ, hτ⟩) b = q, Q a b = r
  revert x y z p q r
  decide

end IsZeroPiece

end Canon
