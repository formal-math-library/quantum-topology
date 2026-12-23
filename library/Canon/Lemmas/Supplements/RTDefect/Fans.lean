/-
Labelled spheres with vertices in space that triangulate the round sphere.
-/
import Canon.Lemmas.Supplements.RTDefect.RadialTriangulation
import Canon.Lemmas.Supplements.RTDefect.Realisable
import Canon.Lemmas.FurtherNotions.RTDefect.SphereCycles
import Canon.Lemmas.Triangulation.CompleteFan

/-!
# Labelled spheres and fans

A labelled sphere triangulates the round sphere if its vertices have positions in space for which
the cones on the triangles are positively oriented and do not overlap.

## Main definitions

* `Supplements.IsSphereFan S p`: the positions `p` of the vertices of `S` have this property.

## Main results

* `Supplements.IsSphereFan.isRealisable`: such a sphere triangulates the round sphere.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect FurtherNotions.RTDefect

universe u

namespace Supplements

/-- The vertices of the surface `S` have positions `p` in space such that the cones on its triangles
are positive and each two of them lie on different sides of a plane. -/
structure IsSphereFan {L : Fin 4 → Type u} (S : StratifiedComplex L 1) (p : ℕ → Fin 3 → ℝ) :
    Prop where
  det_pos : ∀ a b c, IsTri S 1 a b c → 0 < (Matrix.of ![p a, p b, p c]).det
  exists_separation : ∀ s ∈ facesOf S 3, ∀ t ∈ facesOf S 3, s ≠ t →
    ∃ g : (Fin 3 → ℝ) →ₗ[ℝ] ℝ, g ≠ 0 ∧ (∀ x ∈ s, 0 ≤ g (p x)) ∧ ∀ x ∈ t, g (p x) ≤ 0

variable {L : Fin 4 → Type u} {S : StratifiedComplex L 1} {p : ℕ → Fin 3 → ℝ}

/-- Every triangle has a positive order of its vertices. -/
theorem exists_isTri {s : Finset ℕ} (hs : s ∈ facesOf S 3) :
    ∃ a b c, s = {a, b, c} ∧ IsTri S 1 a b c := by
  obtain ⟨hf, hc⟩ := mem_facesOf.1 hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 hc
  have h : IsTri S _ a b c := ⟨by simp [hab, hac, hbc], hf, rfl⟩
  rcases Int.units_eq_one_or (S.orient {a, b, c} * shuffleSign {a} {b} * shuffleSign {a, b} {c})
    with h1 | h1
  · exact ⟨a, b, c, rfl, h1 ▸ h⟩
  · exact ⟨a, c, b, by rw [pair_comm c], by simpa using (h1 ▸ h).swap⟩

/-- The sign of a triangle is that of the determinant of its vertices. -/
theorem IsSphereFan.pos_mul_det (h : IsSphereFan S p) {δ : ℤˣ} {a b c : ℕ} (ht : IsTri S δ a b c) :
    0 < (δ : ℤ) * (Matrix.of ![p a, p b, p c]).det := by
  rcases Int.units_eq_one_or δ with rfl | rfl
  · simpa using h.det_pos a b c ht
  · have h1 := h.det_pos a c b (by simpa using ht.swap)
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val] at h1 ⊢
    push_cast
    linarith

/-- The positions of the vertices of a triangle are linearly independent, and a linear function
that vanishes at them is zero. -/
theorem IsSphereFan.linearIndepOn (h : IsSphereFan S p) {s : Finset ℕ} (hs : s ∈ facesOf S 3) :
    LinearIndepOn ℝ p s ∧ ∀ g : (Fin 3 → ℝ) →ₗ[ℝ] ℝ, (∀ x ∈ s, g (p x) = 0) → g = 0 := by
  obtain ⟨a, b, c, rfl, ht⟩ := exists_isTri hs
  have h1 : LinearIndependent ℝ ![p a, p b, p c] :=
    Matrix.linearIndependent_rows_of_det_ne_zero (h.det_pos a b c ht).ne'
  have hp : ![p a, p b, p c] = p ∘ ![a, b, c] := funext fun i => by fin_cases i <;> rfl
  constructor
  · have hn := ht.1
    have hr : Set.range ![a, b, c] = (({a, b, c} : Finset ℕ) : Set ℕ) := by
      ext x
      simp [or_comm, or_left_comm]
    rw [← hr]
    refine (linearIndepOn_range_iff ?_ p).2 (hp ▸ h1)
    simpa using List.nodup_ofFn.1 (by simpa using hn : (List.ofFn ![a, b, c]).Nodup)
  · intro g hg
    refine LinearMap.ext_on_range (h1.span_eq_top_of_card_eq_finrank (by simp)) fun i => ?_
    rw [hp]
    exact hg _ (by fin_cases i <;> simp)

/-- The orientation of a triangle is the sign of the increasing order of its vertices. -/
theorem isTri_of_lt {a b c : ℕ} (hab : a < b) (hbc : b < c) (h : {a, b, c} ∈ S.faces) :
    IsTri S (S.orient {a, b, c}) a b c := by
  refine ⟨by simp [hab.ne, hbc.ne, (hab.trans hbc).ne], h, ?_⟩
  have h1 : shuffleSign {a} {b} = 1 := by simp [shuffleSign, filter_singleton, hab.not_gt]
  have h2 : shuffleSign {a, b} {c} = 1 := by
    rw [shuffleSign, filter_false_of_mem, card_empty, pow_zero]
    simp [hbc.le, (hab.trans hbc).le]
  rw [h1, h2, mul_one, mul_one]

variable {D : DefectTQFT.DefectData.{u} 3} {S : StratifiedComplex D.Label 1}
  (hS : IsDefectSphere D.adjacency (i := 0) S)

include hS

/-- Every simplex of a decorated sphere lies in a triangle. -/
theorem exists_facesOf_three {s : Finset ℕ} (hs : s ∈ S.faces) : ∃ t ∈ facesOf S 3, s ⊆ t := by
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces hs
  obtain ⟨C⟩ := nonempty_cyclicOrder hS (mem_vertices_of_mem hs hv)
  rcases (s.erase v).eq_empty_or_nonempty with he | he
  · refine ⟨_, triangle_mem_facesOf C 0, ?_⟩
    rw [← insert_erase hv, he]
    simp
  · have hl : s.erase v ∈ (S.link v).faces := mem_faces_link.2
      ⟨notMem_erase v s, he, by rwa [insert_erase hv]⟩
    obtain ⟨j, -, h⟩ := (C.isSome_label _).1 (mem_faces.1 hl)
    refine ⟨_, triangle_mem_facesOf C j, ?_⟩
    rw [← insert_erase hv]
    refine insert_subset_insert _ ?_
    rcases h with h | h <;> rw [h]
    simp

/-- A decorated sphere has triangles. -/
theorem facesOf_three_nonempty : (facesOf S 3).Nonempty := by
  by_contra h
  have hc := card_facesOf hS
  rw [not_nonempty_iff_eq_empty.1 h, card_empty] at hc
  obtain ⟨s, hs⟩ := card_pos.1 (show 0 < (facesOf S 1).card by omega)
  obtain ⟨t, ht, -⟩ := exists_facesOf_three hS (mem_facesOf.1 hs).1
  exact h ⟨t, ht⟩

/-- An edge of a decorated sphere lies in two triangles. -/
theorem exists_ne_of_erase_subset {s : Finset ℕ} (hs : s ∈ facesOf S 3) {x : ℕ} (hx : x ∈ s) :
    ∃ t ∈ facesOf S 3, t ≠ s ∧ s.erase x ⊆ t := by
  obtain ⟨hf, hc⟩ := mem_facesOf.1 hs
  obtain ⟨b, c, hbc, he⟩ := card_eq_two.1 ((card_erase_of_mem hx).trans (by rw [hc]))
  have hf' : {b, c} ∈ S.faces :=
    S.isSome_of_subset hf (he ▸ erase_subset x s) (insert_nonempty _ _)
  obtain ⟨C⟩ := nonempty_cyclicOrder hS (mem_vertices_of_mem hf' (mem_insert_self b _))
  obtain ⟨i, rfl⟩ := exists_vertex_eq C (u := c)
    (mem_faces_link.2 ⟨by simpa using hbc, by simp, hf'⟩)
  have h2 := sum_triangles C i fun _ => 1
  rw [sum_const, smul_eq_mul, mul_one] at h2
  obtain ⟨t, ht, hne⟩ := exists_mem_ne (one_lt_two.trans_eq h2.symm) s
  rw [mem_filter] at ht
  exact ⟨t, ht.1, hne, he ▸ ht.2⟩

/-- A decorated sphere with a fan triangulates the round sphere. -/
theorem IsSphereFan.isRealisable (h : IsSphereFan S p) : IsRealisable S := by
  classical
  obtain ⟨N, v, hvi, hv⟩ : ∃ (N : ℕ) (v : Fin N → ℕ), v.Injective ∧ univ.image v = S.vertexFinset :=
    ⟨_, _, (S.vertexFinset.orderEmbOfFin rfl).injective, image_orderEmbOfFin_univ _ rfl⟩
  have himage {t : Finset ℕ} (ht : t ∈ S.faces) : ∃ s : Finset (Fin N), s.image v = t := by
    obtain ⟨s, -, hs⟩ := subset_image_iff.1 ((subset_vertexFinset ht).trans_eq hv.symm)
    exact ⟨s, hs⟩
  let K : AbstractSimplicialComplex (Fin N) :=
    { faces := {s | s.image v ∈ S.faces}
      isRelLowerSet_faces := fun s hs => ⟨image_nonempty.1 (nonempty_of_mem_faces hs),
        fun t hts ht => S.isSome_of_subset hs (image_subset_image hts) (ht.image v)⟩
      singleton_mem := fun i => by
        rw [Set.mem_ofPred_eq, image_singleton]
        exact mem_vertexFinset.1 (hv ▸ mem_image_of_mem v (mem_univ i)) }
  let a (i : Fin N) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (p (v i))
  let Δ : Finset (Finset (Fin N)) := univ.filter fun s => s.image v ∈ facesOf S 3
  have hΔ {s : Finset (Fin N)} : s ∈ Δ ↔ s.image v ∈ facesOf S 3 := by simp [Δ]
  have hΔK {s : Finset (Fin N)} (hs : s ∈ Δ) : s ∈ K.faces := (mem_facesOf.1 (hΔ.1 hs)).1
  have hind (s : Finset (Fin N)) (hs : s ∈ K.faces) (z : Fin N → ℝ) (hz : ∀ i ∉ s, z i = 0)
      (h0 : ∑ i, z i • a i = 0) : z = 0 := by
    obtain ⟨t, ht, hst⟩ := exists_facesOf_three hS hs
    have h1 := linearIndepOn_finset_iff.1 (((h.linearIndepOn ht).1.mono
      (coe_image (f := v) (s := s) ▸ coe_subset.2 hst)).comp_of_image hvi.injOn) z (by
        rw [sum_subset (subset_univ s) fun i _ hi => by rw [hz i hi, zero_smul]]
        simpa [a] using congrArg WithLp.ofLp h0)
    funext i
    by_cases hi : i ∈ s
    exacts [h1 i hi, hz i hi]
  -- the cones on the triangles form a complete fan
  have hfan := Fan.injOn_and_surjOn_of_ridges a Δ ?_ (fun σ hσ => ?_) (fun σ hσ => hind σ (hΔK hσ))
    (fun σ hσ τ hτ y z hy hy0 hz hz0 hyz => ?_) (fun σ hσ i hi => ?_)
  · obtain ⟨e, he⟩ := exists_radialHomeomorph (K := K) (S := Δ) (fun s hs => by
        obtain ⟨t, ht, hst⟩ := exists_facesOf_three hS hs
        obtain ⟨t, rfl⟩ := himage (mem_facesOf.1 ht).1
        exact ⟨t, hΔ.2 ht, (image_subset_image_iff hvi).1 hst⟩)
      (fun s => hΔK) hfan.1 hfan.2
    refine ⟨BordismB.StereoSphere.extended, .ofHomeomorph K e, v, isOfClass_radial he hind, hvi,
      fun s => Iff.rfl, fun t ht => ?_, fun s hs hs' => hasSimplexSign_radial he hs' ?_⟩
    · obtain ⟨s, rfl⟩ := himage ht
      simp
    · have hf : univ.image (v ∘ s) = {v (s 0), v (s 1), v (s 2)} := by
        ext x
        simp [Fin.exists_fin_succ, eq_comm]
      have ht := isTri_of_lt (S := S) (a := v (s 0)) (b := v (s 1)) (c := v (s 2))
        (hs (by decide : (0 : Fin 3) < 1)) (hs (by decide : (1 : Fin 3) < 2))
        (hf ▸ image_image (f := s) (g := v) ▸ hs')
      rw [hf]
      convert h.pos_mul_det ht using 2
      rw [Module.Basis.det_apply, ← Matrix.det_transpose]
      congr 1
      ext i j
      fin_cases i <;> simp [Module.Basis.toMatrix_apply, a]
  · obtain ⟨t, ht⟩ := facesOf_three_nonempty hS
    obtain ⟨t, rfl⟩ := himage (mem_facesOf.1 ht).1
    exact ⟨t, hΔ.2 ht⟩
  · rw [← card_image_of_injective σ hvi, (mem_facesOf.1 (hΔ.1 hσ)).2]
    simp
  · by_contra hne
    obtain ⟨g, hg0, hgσ, hgτ⟩ := h.exists_separation _ (hΔ.1 hσ) _ (hΔ.1 hτ)
      fun h => hne (image_injective hvi h)
    have hg (z : Fin N → ℝ) : g (∑ i, z i • a i).ofLp = ∑ i, z i * g (p (v i)) := by simp [a]
    have hy1 (i) : 0 ≤ y i * g (p (v i)) := by
      by_cases hi : i ∈ σ
      · exact mul_nonneg (hy i hi).le (hgσ _ (mem_image_of_mem v hi))
      · rw [hy0 i hi, zero_mul]
    have hz1 (i) : z i * g (p (v i)) ≤ 0 := by
      by_cases hi : i ∈ τ
      · exact mul_nonpos_of_nonneg_of_nonpos (hz i hi).le (hgτ _ (mem_image_of_mem v hi))
      · rw [hz0 i hi, zero_mul]
    have h0 : ∑ i, y i * g (p (v i)) = 0 := by
      refine le_antisymm ?_ (sum_nonneg fun i _ => hy1 i)
      rw [← hg, hyz, hg]
      exact sum_nonpos fun i _ => hz1 i
    refine hg0 ((h.linearIndepOn (hΔ.1 hσ)).2 g fun x hx => ?_)
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    exact (mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun i _ => hy1 i).1 h0 i
      (mem_univ i))).resolve_left (hy i hi).ne'
  · obtain ⟨t, ht, hne, hst⟩ := exists_ne_of_erase_subset hS (hΔ.1 hσ) (mem_image_of_mem v hi)
    obtain ⟨t, rfl⟩ := himage (mem_facesOf.1 ht).1
    rw [← image_erase hvi, image_subset_image_iff hvi] at hst
    exact ⟨t, hΔ.2 ht, fun h => hne (by rw [h]), hst⟩

end Supplements
