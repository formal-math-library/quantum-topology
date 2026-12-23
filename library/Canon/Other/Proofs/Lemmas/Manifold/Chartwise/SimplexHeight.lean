import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.NestedWeight
import Canon.Other.Proofs.Lemmas.Manifold.PL.LinkSurface
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.EdgeStar

/-!
# Coordinates of the first subdivision

In a finite complex in which every face lies in a tetrahedron the nested weights of the
barycentric coordinates are the barycentric coordinates of a point in the first subdivision: they
are supported on nested faces, sum to one and weight the centres of the faces to the point, and
every such combination of the centres occurs.

## Main results

* `Canon.sum_faceWeight`, `Canon.sum_faceWeight_smul_faceCentre`
* `Canon.faceWeight_combination`
-/

noncomputable section

open Finset Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite) {s t r : Finset E} {x : E}

/-- The coordinate of a face in the first subdivision. -/
def faceWeight (s : Finset E) (x : E) : ℝ :=
  nestedWeight (hK.toFinset.biUnion id) (bary K · x) s

/-- The barycentre of the vertices of a face. -/
def faceCentre (s : Finset E) : E :=
  (s.card : ℝ)⁻¹ • ∑ v ∈ s, v

theorem subset_vertices (hs : s ∈ K.faces) : s ⊆ hK.toFinset.biUnion id :=
  subset_biUnion_of_mem id (hK.mem_toFinset.2 hs)

theorem faceWeight_nonneg : 0 ≤ faceWeight hK s x :=
  nestedWeight_nonneg

/-- A face has positive weight only at points with positive coordinates on it. -/
theorem bary_pos_of_faceWeight_pos (h : 0 < faceWeight hK s x) {v : E} (hv : v ∈ s) :
    0 < bary K v x :=
  ((nestedWeight_pos_iff.1 h).2 v hv).1

/-- Two faces of positive weight are nested. -/
theorem subset_or_subset_of_faceWeight_pos (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (hs' : 0 < faceWeight hK s x) (ht' : 0 < faceWeight hK t x) : s ⊆ t ∨ t ⊆ s :=
  subset_or_subset_of_nestedWeight_pos (subset_vertices hK hs) (subset_vertices hK ht) hs' ht'

/-- The weight of a face is continuous on the space. -/
theorem continuous_faceWeight [FiniteDimensional ℝ E] (s : Finset E) :
    Continuous fun y : K.space ↦ faceWeight hK s y :=
  continuous_nestedWeight fun v ↦ continuous_bary hK v

/-- A face of positive weight lies in every face that contains the point. -/
theorem subset_of_faceWeight_pos (ht : t ∈ K.faces) (hx : x ∈ convexHull ℝ (t : Set E))
    (h : 0 < faceWeight hK s x) : s ⊆ t := fun v hv ↦ by
  by_contra hvt
  exact (bary_pos_of_faceWeight_pos hK h hv).ne' ((bary_spec ht hx).2.1 v hvt)

section Flag

variable {p : Fin 4 → E} (hp : Function.Injective p) (hpK : univ.image p ∈ K.faces)

include hp in
theorem faceCentre_listPrefix (j : Fin 4) :
    faceCentre (listPrefix p j) = ((j + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ Iic j, p i := by
  rw [faceCentre, card_listPrefix hp, listPrefix, sum_image fun _ _ _ _ h ↦ hp h]

include hpK in
theorem listPrefix_mem_faces (j : Fin 4) : listPrefix p j ∈ K.faces :=
  K.down_closed hpK listPrefix_subset ⟨_, self_mem_listPrefix⟩

include hp hpK in
/-- In a tetrahedron with ordered vertices the weights are those of the initial segments, given
by the drops of the coordinates. -/
theorem faceWeight_of_ordered (hx : x ∈ convexHull ℝ (univ.image p : Set E))
    (hb : Antitone ((bary K · x) ∘ p)) :
    (∀ j : Fin 4, faceWeight hK (listPrefix p j) x =
        ![bary K (p 0) x - bary K (p 1) x, 2 * (bary K (p 1) x - bary K (p 2) x),
          3 * (bary K (p 2) x - bary K (p 3) x), 4 * bary K (p 3) x] j) ∧
      ∀ s ∈ K.faces, (∀ j, s ≠ listPrefix p j) → faceWeight hK s x = 0 := by
  have hV : ∀ i, p i ∈ hK.toFinset.biUnion id := fun i ↦
    subset_vertices hK hpK (mem_image_of_mem p (mem_univ i))
  obtain ⟨h0, hoff, -, -⟩ := bary_spec hpK hx
  refine ⟨fun j ↦ ?_, fun s hs hne ↦ ?_⟩
  · rw [faceWeight, nestedWeight_prefix hp hV hb (fun i ↦ h0 _) (fun v _ ↦ hoff v) j]
    fin_cases j <;> simp [Fin.snoc] <;> rfl
  by_contra h
  obtain ⟨j, hj⟩ := exists_prefix_of_nestedWeight_pos hp hV hb (fun v _ ↦ hoff v)
    (subset_vertices hK hs) (lt_of_le_of_ne' (faceWeight_nonneg hK) h)
  exact hne j hj

include hp hpK in
/-- There only the initial segments count in a sum over faces. -/
theorem sum_faceWeight_ordered {G : Type*} [AddCommGroup G] [Module ℝ G]
    (hx : x ∈ convexHull ℝ (univ.image p : Set E)) (hb : Antitone ((bary K · x) ∘ p))
    (F : Finset E → G) :
    ∑ s ∈ hK.toFinset, faceWeight hK s x • F s =
      ∑ j, faceWeight hK (listPrefix p j) x • F (listPrefix p j) := by
  rw [← sum_image (g := listPrefix p) (f := fun s ↦ faceWeight hK s x • F s)
    fun i _ k _ h ↦ listPrefix_injective hp h]
  refine (sum_subset (fun s hs ↦ ?_) fun s hs hs' ↦ ?_).symm
  · obtain ⟨j, -, rfl⟩ := mem_image.1 hs
    exact hK.mem_toFinset.2 (listPrefix_mem_faces hpK j)
  · rw [(faceWeight_of_ordered hK hp hpK hx hb).2 s (hK.mem_toFinset.1 hs) fun j h ↦
      hs' (mem_image.2 ⟨j, mem_univ j, h.symm⟩), zero_smul]

include hp hpK in
/-- Non-negative weights of total one on the initial segments are the coordinates of the point
that they give. -/
theorem faceWeight_ordered_combination {l : Fin 4 → ℝ} (hl : ∀ j, 0 ≤ l j) (hl1 : ∑ j, l j = 1) :
    ∑ j, l j • faceCentre (listPrefix p j) ∈ convexHull ℝ (univ.image p : Set E) ∧
      (∀ j, faceWeight hK (listPrefix p j) (∑ j, l j • faceCentre (listPrefix p j)) = l j) ∧
      ∀ s ∈ K.faces, (∀ j, s ≠ listPrefix p j) →
        faceWeight hK s (∑ j, l j • faceCentre (listPrefix p j)) = 0 := by
  set c : Fin 4 → ℝ :=
    ![l 0 + l 1 / 2 + l 2 / 3 + l 3 / 4, l 1 / 2 + l 2 / 3 + l 3 / 4, l 2 / 3 + l 3 / 4, l 3 / 4]
    with hc
  obtain ⟨w, hw⟩ : ∃ w : E → ℝ, ∀ i, w (p i) = c i :=
    ⟨Function.extend p c 0, fun i ↦ hp.extend_apply _ _ i⟩
  set y := ∑ j, l j • faceCentre (listPrefix p j) with hy
  have h0 := hl 0; have h1 := hl 1; have h2 := hl 2; have h3 := hl 3
  rw [Fin.sum_univ_four] at hl1
  have hI : Iic (0 : Fin 4) = {0} ∧ Iic (1 : Fin 4) = {0, 1} ∧ Iic (2 : Fin 4) = {0, 1, 2} ∧
      Iic (3 : Fin 4) = {0, 1, 2, 3} := by decide
  have hyw : y = ∑ v ∈ univ.image p, w v • v := by
    rw [sum_image fun _ _ _ _ h ↦ hp h]
    simp [y, Fin.sum_univ_four, faceCentre_listPrefix hp, hI, hw, hc, sum_insert, smul_add,
      smul_smul]
    module
  have hw0 : ∀ v ∈ univ.image p, 0 ≤ w v := fun v hv ↦ by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hv
    fin_cases i <;> simp [hw, hc] <;> positivity
  have hw1 : ∑ v ∈ univ.image p, w v = 1 := by
    rw [sum_image fun _ _ _ _ h ↦ hp h]
    simp [Fin.sum_univ_four, hw, hc]
    linarith
  have hb : ∀ i, bary K (p i) y = c i := fun i ↦ by
    rw [hyw, bary_eq hpK hw0 hw1, if_pos (mem_image_of_mem p (mem_univ i)), hw]
  have hyp : y ∈ convexHull ℝ (univ.image p : Set E) := by
    rw [hyw]
    exact Finset.mem_convexHull'.2 ⟨w, hw0, hw1, rfl⟩
  have hanti : Antitone ((bary K · y) ∘ p) := Fin.antitone_iff_succ_le.2 fun i ↦ by
    fin_cases i <;> simp [hb, hc] <;> linarith
  obtain ⟨hj, hs⟩ := faceWeight_of_ordered hK hp hpK hyp hanti
  refine ⟨hyp, fun j ↦ ?_, hs⟩
  rw [hj]
  fin_cases j <;> simp [hb, hc] <;> ring

end Flag

variable (hpure : ∀ r ∈ K.faces, ∃ q ∈ topFaces hK 3, r ⊆ q)
include hpure

/-- Every point lies in a tetrahedron whose vertices are ordered by its coordinates. -/
theorem exists_ordered_of_mem_space (hx : x ∈ K.space) :
    ∃ p : Fin 4 → E, Function.Injective p ∧ univ.image p ∈ K.faces ∧
      x ∈ convexHull ℝ (univ.image p : Set E) ∧ Antitone ((bary K · x) ∘ p) := by
  obtain ⟨u, hu, hxu⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
  obtain ⟨q, hq, huq⟩ := hpure u hu
  obtain ⟨hq, hqc⟩ := (mem_topFaces hK).1 hq
  obtain ⟨p, hp, rfl, hb⟩ := exists_sorted hqc (bary K · x)
  exact ⟨p, hp, hq, convexHull_mono (by simpa using coe_subset.2 huq) hxu, hb⟩

/-- The weights of the faces sum to one. -/
theorem sum_faceWeight (hx : x ∈ K.space) : ∑ s ∈ hK.toFinset, faceWeight hK s x = 1 := by
  obtain ⟨p, hp, hpK, hxp, hb⟩ := exists_ordered_of_mem_space hK hpure hx
  have := sum_faceWeight_ordered hK hp hpK hxp hb fun _ ↦ (1 : ℝ)
  simp only [smul_eq_mul, mul_one] at this
  have hsum := (bary_spec hpK hxp).2.2.1
  rw [sum_image fun _ _ _ _ h ↦ hp h] at hsum
  rw [this, Fin.sum_univ_four]
  simp [Fin.sum_univ_four, (faceWeight_of_ordered hK hp hpK hxp hb).1] at hsum ⊢
  linarith

/-- A point is the mean of the centres of the faces by their weights. -/
theorem sum_faceWeight_smul_faceCentre (hx : x ∈ K.space) :
    ∑ s ∈ hK.toFinset, faceWeight hK s x • faceCentre s = x := by
  obtain ⟨p, hp, hpK, hxp, hb⟩ := exists_ordered_of_mem_space hK hpure hx
  rw [sum_faceWeight_ordered hK hp hpK hxp hb]
  conv_rhs => rw [← (bary_spec hpK hxp).2.2.2, sum_image fun _ _ _ _ h ↦ hp h]
  have hI : Iic (0 : Fin 4) = {0} ∧ Iic (1 : Fin 4) = {0, 1} ∧ Iic (2 : Fin 4) = {0, 1, 2} ∧
      Iic (3 : Fin 4) = {0, 1, 2, 3} := by decide
  simp [Fin.sum_univ_four, (faceWeight_of_ordered hK hp hpK hxp hb).1,
    faceCentre_listPrefix hp, hI, sum_insert, smul_add, smul_smul]
  module

/-- Non-negative weights of total one on nested faces are the weights of the point which they
give, and that point lies in every face which contains them all. -/
theorem faceWeight_combination {l : Finset E → ℝ} (hl : ∀ s ∈ K.faces, 0 ≤ l s)
    (hl1 : ∑ s ∈ hK.toFinset, l s = 1)
    (hchain : ∀ s ∈ K.faces, ∀ t ∈ K.faces, 0 < l s → 0 < l t → s ⊆ t ∨ t ⊆ s) :
    ∑ s ∈ hK.toFinset, l s • faceCentre s ∈ K.space ∧
      ∀ r ∈ K.faces, faceWeight hK r (∑ s ∈ hK.toFinset, l s • faceCentre s) = l r := by
  set C := hK.toFinset.filter (0 < l ·) with hC
  have hCmem : ∀ {s}, s ∈ C ↔ s ∈ K.faces ∧ 0 < l s := by simp [hC]
  have hzero : ∀ s ∈ hK.toFinset, s ∉ C → l s = 0 := fun s hs hs' ↦
    le_antisymm (not_lt.1 fun h ↦ hs' (mem_filter.2 ⟨hs, h⟩)) (hl s (hK.mem_toFinset.1 hs))
  obtain ⟨top, htop, hmax⟩ := C.exists_max_image Finset.card <| by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    simp [sum_eq_zero fun s hs ↦ hzero s hs (by simp [h])] at hl1
  obtain ⟨q, hq, htopq⟩ := hpure top (hCmem.1 htop).1
  obtain ⟨hq, hqc⟩ := (mem_topFaces hK).1 hq
  have hsub : ∀ s ∈ C, s ⊆ top := fun s hs ↦
    (hchain s (hCmem.1 hs).1 top (hCmem.1 htop).1 (hCmem.1 hs).2 (hCmem.1 htop).2).elim id
      fun h ↦ (eq_of_subset_of_card_le h (hmax s hs)).ge
  -- order the vertices of a tetrahedron by the number of these faces which hold them
  obtain ⟨p, hp, rfl, hf⟩ := exists_sorted hqc fun v ↦ (C.filter (v ∈ ·)).card
  have hpre : ∀ s ∈ C, ∃ j, s = listPrefix p j := fun s hs ↦ by
    refine exists_prefix_eq hp ((hsub s hs).trans htopq)
      (K.nonempty_of_mem_faces (hCmem.1 hs).1) hf fun v hv u hu ↦ card_lt_card ?_
    refine ssubset_iff_of_subset (fun r hr ↦ ?_) |>.2
      ⟨s, mem_filter.2 ⟨hs, hv⟩, fun h ↦ (mem_sdiff.1 hu).2 (mem_filter.1 h).2⟩
    obtain ⟨hr, hur⟩ := mem_filter.1 hr
    refine mem_filter.2 ⟨hr, ?_⟩
    rcases hchain s (hCmem.1 hs).1 r (hCmem.1 hr).1 (hCmem.1 hs).2 (hCmem.1 hr).2 with h | h
    · exact h hv
    · exact absurd (h hur) (mem_sdiff.1 hu).2
  have himg : univ.image (listPrefix p) ⊆ hK.toFinset := fun s hs ↦ by
    obtain ⟨j, -, rfl⟩ := mem_image.1 hs
    exact hK.mem_toFinset.2 (listPrefix_mem_faces hq j)
  have hout : ∀ s ∈ hK.toFinset, s ∉ univ.image (listPrefix p) → l s = 0 := fun s hs hs' ↦
    hzero s hs fun h ↦ by
      obtain ⟨j, rfl⟩ := hpre s h
      exact hs' (mem_image_of_mem _ (mem_univ j))
  have hinj : Set.InjOn (listPrefix p) (univ : Finset (Fin 4)) :=
    fun i _ k _ h ↦ listPrefix_injective hp h
  have h1 : ∑ j, l (listPrefix p j) = 1 := by
    rw [← sum_image hinj, sum_subset himg hout, hl1]
  obtain ⟨hmem, hval, hoff⟩ := faceWeight_ordered_combination hK hp hq
    (fun j ↦ hl _ (listPrefix_mem_faces hq j)) h1
  rw [← sum_subset himg fun s hs hs' ↦ by rw [hout s hs hs', zero_smul], sum_image hinj]
  refine ⟨K.convexHull_subset_space hq hmem, fun r hr ↦ ?_⟩
  by_cases hj : ∃ j, r = listPrefix p j
  · obtain ⟨j, rfl⟩ := hj
    exact hval j
  · rw [hoff r hr fun j h ↦ hj ⟨j, h⟩]
    exact (hzero r (hK.mem_toFinset.2 hr) fun h ↦ hj (hpre r h)).symm

end Canon
