/-
Labels of points seen from the pieces of a cut simply connected space.
-/
import Canon.Lemmas.Manifold3.CutAlongSides
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Labels seen from the pieces

Let `E` be simply connected and cut along a product neighbourhood `b`, and let `Z` be a closed set
off the neighbourhood, as the boundary of a manifold is.  A point is labelled by its cell: itself
if it is off `Z` and the closed bands, and otherwise its component of these.  Seen from a piece
`W`, a point beyond an end of `W` is labelled by the closure of its side, and a point of `W` by
its cell in `Z`.  Bands, parts of `Z` and the other pieces have one label each, the labels are
natural under homeomorphisms, and at most one piece gives four given points four different
labels.  A homeomorphism that fixes a label other than a point fixes a component of the set cut
along or of `Z`.

## Main definitions

* `Manifold3.CutSides.cell`, `Manifold3.CutSides.sideLabel`

## Main results

* `Manifold3.CutSides.subsingleton_pieces_injective_sideLabel`: one piece for four points.
* `Manifold3.CutSides.image_sideLabel`: naturality.
* `Manifold3.CutSides.sideLabel_cases`, `Manifold3.CutSides.cell_cases`: the kinds of labels.
-/

open Set Filter Topology Function

universe u v

namespace Manifold3.CutSides

section Cell

variable {E : Type*} [TopologicalSpace E]

/-- The cell of a point for a set `A`: the component of the point in `A`, or the point alone. -/
def cell (A : Set E) (x : E) : Set E :=
  insert x (connectedComponentIn A x)

/-- Off the set the cell is the point. -/
theorem cell_of_notMem {A : Set E} {x : E} (hx : x ∉ A) : cell A x = {x} := by
  simp [cell, connectedComponentIn_eq_empty hx]

/-- On the set the cell is the component. -/
theorem cell_of_mem {A : Set E} {x : E} (hx : x ∈ A) : cell A x = connectedComponentIn A x :=
  insert_eq_of_mem (mem_connectedComponentIn hx)

/-- The cell is constant on a connected part of the set. -/
theorem cell_eq_of_isPreconnected {A K : Set E} (hK : IsPreconnected K) (hKA : K ⊆ A) {x y : E}
    (hx : x ∈ K) (hy : y ∈ K) : cell A x = cell A y := by
  rw [cell_of_mem (hKA hx), cell_of_mem (hKA hy)]
  exact connectedComponentIn_eq (hK.subset_connectedComponentIn hx hKA hy)

/-- Cells are natural under homeomorphisms. -/
theorem image_cell {E' : Type*} [TopologicalSpace E'] (g : E ≃ₜ E') (A : Set E) (x : E) :
    g '' cell A x = cell (g '' A) (g x) := by
  by_cases hx : x ∈ A
  · rw [cell_of_mem hx, cell_of_mem (mem_image_of_mem g hx), g.image_connectedComponentIn hx]
  · rw [cell_of_notMem hx, cell_of_notMem fun h => hx (g.injective.mem_set_image.1 h),
      image_singleton]

end Cell

open scoped Classical in
/-- The label of a point seen from the piece `W`: beyond an end of `W` the closure of its side,
on `W` its cell for the part of `Z` in `W`. -/
noncomputable def sideLabel {E : Type*} [TopologicalSpace E] (Z W : Set E) (x : E) : Set E :=
  if h : ∃ z, z ∉ W ∧ x ∈ closure (connectedComponentIn Wᶜ z) then
    closure (connectedComponentIn Wᶜ h.choose)
  else cell (Z ∩ W) x

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B] {b : B × ℝ → E}
  (hb : IsOpenEmbedding b) (hcl : IsClosed (b '' {q | q.2 ∈ Icc (-1 : ℝ) 1}))
  {N : Set E} (hN : N = (b '' {q | q.2 ∈ Ioo (-1 : ℝ) 1})ᶜ) {Z : Set E}
  (hZb : Disjoint Z (range b))

omit [TopologicalSpace E] [TopologicalSpace B] in
include hN hZb in
/-- The set `Z` is in what is left. -/
theorem subset_of_disjoint_range : Z ⊆ N := fun v hv => by
  rw [hN]
  rintro ⟨q, -, rfl⟩
  exact disjoint_left.1 hZb hv ⟨q, rfl⟩

include hb hcl hZb in
/-- The component of a point of a band among `Z` and the bands is the band. -/
theorem connectedComponentIn_band [LocallyPathConnectedSpace E] (s : B) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    connectedComponentIn (Z ∪ b '' {q | q.2 ∈ Icc (-1 : ℝ) 1}) (b (s, t)) =
      b '' (connectedComponent s ×ˢ Icc (-1 : ℝ) 1) := by
  have hB := locallyPathConnectedSpace_base hb
  set A := Z ∪ b '' {q | q.2 ∈ Icc (-1 : ℝ) 1} with hA
  set K := b '' (connectedComponent s ×ˢ Icc (-1 : ℝ) 1)
  have hKA : K ⊆ A := fun v ⟨q, hq, hqv⟩ => Or.inr ⟨q, hq.2, hqv⟩
  have hmem : b (s, t) ∈ K := ⟨(s, t), ⟨mem_connectedComponent, ht⟩, rfl⟩
  refine Subset.antisymm (fun v hv => ?_)
    ((isPreconnected_band hb.continuous s isPreconnected_Icc).subset_connectedComponentIn hmem hKA)
  set U := b '' (connectedComponent s ×ˢ (univ : Set ℝ))
  have hU : IsOpen U := hb.isOpenMap _ (isOpen_connectedComponent.prod isOpen_univ)
  have hKc : IsClosed K := isClosed_image_band hb hcl
    (isClosed_connectedComponent.prod isClosed_Icc) fun q hq => hq.2
  have hUA : ∀ v ∈ A, v ∈ U → v ∈ K := by
    rintro v (hv | ⟨q, hq, rfl⟩) ⟨q', hq', hqv⟩
    · exact absurd ⟨q', hqv⟩ (disjoint_left.1 hZb hv)
    · exact ⟨q, ⟨(hb.injective hqv) ▸ hq'.1, hq⟩, rfl⟩
  by_contra hvK
  obtain ⟨u, huC, huU, huK⟩ := isPreconnected_connectedComponentIn U Kᶜ hU hKc.isOpen_compl
    (fun u hu => by
      by_cases huK : u ∈ K
      · exact Or.inl (image_mono (prod_mono_right (subset_univ _)) huK)
      · exact Or.inr huK)
    ⟨b (s, t), mem_connectedComponentIn (hKA hmem),
      image_mono (prod_mono_right (subset_univ _)) hmem⟩ ⟨v, hv, hvK⟩
  exact huK (hUA u (connectedComponentIn_subset _ _ huC) huU)

omit [TopologicalSpace B] in
include hcl hZb in
/-- The component of a point of `Z` among `Z` and the bands is its component in `Z`. -/
theorem connectedComponentIn_union_of_mem (hZ : IsClosed Z) {x : E} (hx : x ∈ Z) :
    connectedComponentIn (Z ∪ b '' {q | q.2 ∈ Icc (-1 : ℝ) 1}) x = connectedComponentIn Z x := by
  refine Subset.antisymm ?_ (connectedComponentIn_mono x subset_union_left)
  have hd : Disjoint Z (b '' {q | q.2 ∈ Icc (-1 : ℝ) 1}) :=
    hZb.mono_right (image_subset_range _ _)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn Z _
    hZ hcl (connectedComponentIn_subset _ _) (by rw [hd.inter_eq, inter_empty]) with h | h
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (Or.inl hx)) h
  · exact absurd (h (mem_connectedComponentIn (Or.inl hx))) (disjoint_left.1 hd hx)

include hb hcl hZb in
/-- **The kinds of cells**: a point, a band, or a component of `Z`. -/
theorem cell_cases [LocallyPathConnectedSpace E] (hZ : IsClosed Z) (x : E) :
    cell (Z ∪ b '' {q | q.2 ∈ Icc (-1 : ℝ) 1}) x = {x} ∨
      (∃ s, cell (Z ∪ b '' {q | q.2 ∈ Icc (-1 : ℝ) 1}) x =
        b '' (connectedComponent s ×ˢ Icc (-1 : ℝ) 1)) ∨
      (x ∈ Z ∧ cell (Z ∪ b '' {q | q.2 ∈ Icc (-1 : ℝ) 1}) x = connectedComponentIn Z x) := by
  by_cases hxZ : x ∈ Z
  · refine Or.inr (Or.inr ⟨hxZ, ?_⟩)
    rw [cell_of_mem (mem_union_left _ hxZ), connectedComponentIn_union_of_mem hcl hZb hZ hxZ]
  by_cases hxb : x ∈ b '' {q | q.2 ∈ Icc (-1 : ℝ) 1}
  · obtain ⟨⟨s, t⟩, ht, rfl⟩ := hxb
    refine Or.inr (Or.inl ⟨s, ?_⟩)
    rw [cell_of_mem (mem_union_right Z (mem_image_of_mem b ht)), connectedComponentIn_band hb hcl hZb s ht]
  · exact Or.inl (cell_of_notMem fun h => h.elim hxZ hxb)

variable [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]

include hb hcl hN in
/-- On the closure of a side the label is this closure. -/
theorem sideLabel_eq_closure {w : E} (hw : w ∈ N) (Z : Set E) {x z : E}
    (hz : z ∉ connectedComponentIn N w)
    (hx : x ∈ closure (connectedComponentIn (connectedComponentIn N w)ᶜ z)) :
    sideLabel Z (connectedComponentIn N w) x =
      closure (connectedComponentIn (connectedComponentIn N w)ᶜ z) := by
  have h : ∃ z, z ∉ connectedComponentIn N w ∧
      x ∈ closure (connectedComponentIn (connectedComponentIn N w)ᶜ z) := ⟨z, hz, hx⟩
  rw [sideLabel, dif_pos h]
  by_contra hne
  exact disjoint_left.1 (disjoint_closure hb hcl hN hw h.choose_spec.1 hz
    fun he => hne (congrArg closure he)) h.choose_spec.2 hx

include hb hcl hN in
/-- The label is constant on a connected set off the piece. -/
theorem sideLabel_eq_of_isPreconnected_compl {w : E} (hw : w ∈ N) (Z : Set E) {K : Set E}
    (hK : IsPreconnected K) (hKW : Disjoint K (connectedComponentIn N w)) {x y : E}
    (hx : x ∈ K) (hy : y ∈ K) :
    sideLabel Z (connectedComponentIn N w) x = sideLabel Z (connectedComponentIn N w) y := by
  have hsub := hK.subset_connectedComponentIn hx hKW.subset_compl_right
  have hxW : x ∉ connectedComponentIn N w := disjoint_left.1 hKW hx
  rw [sideLabel_eq_closure hb hcl hN hw Z hxW (subset_closure (hsub hx)),
    sideLabel_eq_closure hb hcl hN hw Z hxW (subset_closure (hsub hy))]

include hb hcl hN in
/-- Each band has one label. -/
theorem sideLabel_band {w : E} (hw : w ∈ N) (Z : Set E) {s x : B} {t : ℝ}
    (hx : x ∈ connectedComponent s) (ht : t ∈ Icc (-1 : ℝ) 1) :
    sideLabel Z (connectedComponentIn N w) (b (x, t)) =
      closure (connectedComponentIn (connectedComponentIn N w)ᶜ (b (s, 0))) :=
  sideLabel_eq_closure hb hcl hN hw Z (middle_notMem hb hN w s)
    (band_subset_closure hb hN w s ⟨(x, t), ⟨hx, ht⟩, rfl⟩)

include hb hcl hN in
/-- A point of the piece off the bands is on no closure of a side. -/
theorem notMem_closure_side {w : E} (hw : w ∈ N) {x : E} (hxW : x ∈ connectedComponentIn N w)
    (hxb : x ∉ b '' {q | q.2 ∈ Icc (-1 : ℝ) 1}) :
    ¬ ∃ z, z ∉ connectedComponentIn N w ∧
      x ∈ closure (connectedComponentIn (connectedComponentIn N w)ᶜ z) := by
  rintro ⟨z, hz, hxz⟩
  obtain ⟨s, σ, hσ, -, -, hc⟩ := exists_end hb hcl hN hw hz
  rcases hc ▸ hxz with h | ⟨q, hq, rfl⟩
  · exact connectedComponentIn_subset _ _ h hxW
  · exact hxb ⟨q, by rcases hσ with rfl | rfl <;> simp [show q.2 = _ from hq.2], rfl⟩

include hb hcl hN hZb in
/-- On `Z` in the piece the label is the component of `Z`. -/
theorem sideLabel_of_mem_inter {w : E} (hw : w ∈ N) {x : E} (hxW : x ∈ connectedComponentIn N w)
    (hxZ : x ∈ Z) : sideLabel Z (connectedComponentIn N w) x = connectedComponentIn Z x := by
  rw [sideLabel, dif_neg (notMem_closure_side hb hcl hN hw hxW
    fun h => disjoint_left.1 hZb hxZ (image_subset_range _ _ h)), cell_of_mem (mem_inter hxZ hxW)]
  refine Subset.antisymm (connectedComponentIn_mono x inter_subset_left)
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hxZ) (subset_inter (connectedComponentIn_subset _ _) ?_))
  rw [connectedComponentIn_eq hxW]
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hxZ)
    ((connectedComponentIn_subset _ _).trans (subset_of_disjoint_range hN hZb))

include hb hcl hN hZb in
/-- Each connected part of `Z` has one label. -/
theorem sideLabel_eq_of_isPreconnected_subset {w : E} (hw : w ∈ N) {K : Set E}
    (hK : IsPreconnected K) (hKZ : K ⊆ Z) {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    sideLabel Z (connectedComponentIn N w) x = sideLabel Z (connectedComponentIn N w) y := by
  have hsub := hK.subset_connectedComponentIn hx (hKZ.trans (subset_of_disjoint_range hN hZb))
  by_cases hxW : x ∈ connectedComponentIn N w
  · have hyW : y ∈ connectedComponentIn N w := connectedComponentIn_eq hxW ▸ hsub hy
    rw [sideLabel_of_mem_inter hb hcl hN hZb hw hxW (hKZ hx),
      sideLabel_of_mem_inter hb hcl hN hZb hw hyW (hKZ hy)]
    exact connectedComponentIn_eq (hK.subset_connectedComponentIn hx hKZ hy)
  · refine sideLabel_eq_of_isPreconnected_compl hb hcl hN hw Z hK
      (disjoint_left.2 fun v hv hvW => hxW ?_) hx hy
    rw [connectedComponentIn_eq hvW, ← connectedComponentIn_eq (hsub hv)]
    exact mem_connectedComponentIn (connectedComponentIn_subset _ _ (hsub hx))

include hb hcl hN hZb in
/-- **The kinds of labels**: a point, a side with its end, or a component of `Z`. -/
theorem sideLabel_cases {w : E} (hw : w ∈ N) (x : E) :
    sideLabel Z (connectedComponentIn N w) x = {x} ∨
      (∃ s σ, (σ = 1 ∨ σ = -1) ∧ b (s, σ) ∈ connectedComponentIn N w ∧
        sideLabel Z (connectedComponentIn N w) x ∩ connectedComponentIn N w =
          b '' (connectedComponent s ×ˢ {σ})) ∨
      (x ∈ Z ∧ sideLabel Z (connectedComponentIn N w) x = connectedComponentIn Z x) := by
  by_cases h : ∃ z, z ∉ connectedComponentIn N w ∧
      x ∈ closure (connectedComponentIn (connectedComponentIn N w)ᶜ z)
  · obtain ⟨z, hz, hxz⟩ := h
    obtain ⟨s, σ, hσ, hs, -, hc⟩ := exists_end hb hcl hN hw hz
    refine Or.inr (Or.inl ⟨s, σ, hσ, hs, ?_⟩)
    rw [sideLabel_eq_closure hb hcl hN hw Z hz hxz, hc, union_inter_distrib_right,
      inter_eq_left.2 (end_subset hb hN hσ hs)]
    exact union_eq_right.2 fun v hv => absurd hv.2 (connectedComponentIn_subset _ _ hv.1)
  · by_cases hxW : x ∈ connectedComponentIn N w
    · by_cases hxZ : x ∈ Z
      · exact Or.inr (Or.inr ⟨hxZ, sideLabel_of_mem_inter hb hcl hN hZb hw hxW hxZ⟩)
      · left
        rw [sideLabel, dif_neg h, cell_of_notMem fun h' => hxZ h'.1]
    · exact absurd ⟨x, hxW, subset_closure (mem_connectedComponentIn hxW)⟩ h

include hb hcl hN in
/-- A point lies in its label. -/
theorem mem_sideLabel {w : E} (hw : w ∈ N) (Z : Set E) (x : E) :
    x ∈ sideLabel Z (connectedComponentIn N w) x := by
  by_cases h : ∃ z, z ∉ connectedComponentIn N w ∧
      x ∈ closure (connectedComponentIn (connectedComponentIn N w)ᶜ z)
  · obtain ⟨z, hz, hxz⟩ := h
    rwa [sideLabel_eq_closure hb hcl hN hw Z hz hxz]
  · rw [sideLabel, dif_neg h]
    exact mem_insert x _

include hb hcl hN in
/-- **At most one piece gives four points four labels.** -/
theorem subsingleton_pieces_injective_sideLabel (Z : Set E) (x : Fin 4 → E) :
    {W : Set E | (∃ w ∈ N, W = connectedComponentIn N w) ∧
      Injective fun i => sideLabel Z W (x i)}.Subsingleton := by
  rintro _ ⟨⟨w, hw, rfl⟩, hi⟩ _ ⟨⟨w', hw', rfl⟩, hi'⟩
  by_contra hne
  have hd : Disjoint (connectedComponentIn N w) (connectedComponentIn N w') :=
    disjoint_left.2 fun v hv hv' =>
      hne ((connectedComponentIn_eq hv).trans (connectedComponentIn_eq hv').symm)
  obtain ⟨i, j, hij, ⟨hi₁, hj₁⟩ | ⟨hi₁, hj₁⟩⟩ := exists_two_same_side (isClosed_piece hb hN w)
    isPreconnected_connectedComponentIn isPreconnected_connectedComponentIn hd
    (mem_connectedComponentIn hw) (mem_connectedComponentIn hw') x
  · have hz := disjoint_right.1 hd (mem_connectedComponentIn hw')
    exact hij (hi (((sideLabel_eq_closure hb hcl hN hw Z hz (subset_closure hi₁)).trans
      (sideLabel_eq_closure hb hcl hN hw Z hz (subset_closure hj₁)).symm)))
  · have hz := disjoint_left.1 hd (mem_connectedComponentIn hw)
    exact hij (hi' (((sideLabel_eq_closure hb hcl hN hw' Z hz (subset_closure hi₁)).trans
      (sideLabel_eq_closure hb hcl hN hw' Z hz (subset_closure hj₁)).symm)))

include hb hcl hN in
/-- **Naturality of the labels.** -/
theorem image_sideLabel (g : E ≃ₜ E) (hgN : g '' N = N) (hgZ : g '' Z = Z) {w : E} (hw : w ∈ N)
    (x : E) :
    g '' sideLabel Z (connectedComponentIn N w) x =
      sideLabel Z (connectedComponentIn N (g w)) (g x) := by
  have hgw : g w ∈ N := hgN ▸ mem_image_of_mem g hw
  have hgW : g '' connectedComponentIn N w = connectedComponentIn N (g w) := by
    rw [g.image_connectedComponentIn hw, hgN]
  have hgΩ : ∀ z, z ∉ connectedComponentIn N w →
      g '' closure (connectedComponentIn (connectedComponentIn N w)ᶜ z) =
        closure (connectedComponentIn (connectedComponentIn N (g w))ᶜ (g z)) := fun z hz => by
    rw [g.image_closure, g.image_connectedComponentIn (mem_compl hz),
      image_compl_eq g.bijective, hgW]
  by_cases h : ∃ z, z ∉ connectedComponentIn N w ∧
      x ∈ closure (connectedComponentIn (connectedComponentIn N w)ᶜ z)
  · obtain ⟨z, hz, hxz⟩ := h
    rw [sideLabel_eq_closure hb hcl hN hw Z hz hxz, hgΩ z hz, sideLabel_eq_closure hb hcl hN hgw Z
      (hgW ▸ fun h => hz (g.injective.mem_set_image.1 h)) (hgΩ z hz ▸ mem_image_of_mem g hxz)]
  · have h' : ¬ ∃ z, z ∉ connectedComponentIn N (g w) ∧
        g x ∈ closure (connectedComponentIn (connectedComponentIn N (g w))ᶜ z) := by
      rintro ⟨z, hz, hxz⟩
      obtain ⟨z, rfl⟩ := g.surjective z
      have hz' : z ∉ connectedComponentIn N w := fun hm => hz (hgW ▸ mem_image_of_mem g hm)
      rw [← hgΩ z hz', g.injective.mem_set_image] at hxz
      exact h ⟨z, hz', hxz⟩
    rw [sideLabel, dif_neg h, sideLabel, dif_neg h', image_cell, image_inter g.injective, hgZ, hgW]

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
include hb in
/-- A map that commutes with the neighbourhood and fixes a level of it over a set fixes the
set. -/
theorem image_eq_of_image_level (g : E → E) (gB : B → B)
    (hg : ∀ s t, g (b (s, t)) = b (gB s, t)) {A : Set B} {J : Set ℝ} (hJ : J.Nonempty)
    (h : g '' (b '' (A ×ˢ J)) = b '' (A ×ˢ J)) : gB '' A = A := by
  obtain ⟨t, ht⟩ := hJ
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨q, hq, hqe⟩ := h.subset ⟨_, ⟨(x, t), ⟨hx, ht⟩, rfl⟩, rfl⟩
    rw [hg] at hqe
    have hq1 : q.1 = gB x := congrArg Prod.fst (hb.injective hqe)
    exact hq1 ▸ hq.1
  · obtain ⟨_, ⟨⟨y, t'⟩, hy, rfl⟩, hye⟩ := h.superset ⟨(x, t), ⟨hx, ht⟩, rfl⟩
    rw [hg] at hye
    exact ⟨y, hy.1, congrArg Prod.fst (hb.injective hye)⟩

end Manifold3.CutSides
