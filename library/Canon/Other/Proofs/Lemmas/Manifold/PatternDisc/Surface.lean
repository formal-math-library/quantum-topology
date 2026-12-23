import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Surface
import Canon.Other.Proofs.Lemmas.Manifold.PatternDisc.Embedded

/-!
# The surface of a pattern is a disc

The edges of the surface are the arcs, each in one triangle for every tetrahedron at its
triangle, and the diagonals, each in two. So the surface of a connected acyclic pattern is
connected, has no first homology mod 2, and is bounded by the arcs of the boundary triangles.

## Main results

* `Canon.TetraComplex.Pattern.IsReduced.mem_boundary_disc`
* `Canon.TetraComplex.Pattern.IsReduced.isConnected_disc`
* `Canon.TetraComplex.Pattern.IsReduced.isAcyclic_disc`
-/

namespace Canon.TetraComplex.Pattern

open TriangleSurface

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern} {s : Finset V}
  {C : Finset (Finset V × ℤ)} {x y : Finset V × ℤ}

/-- Two points of a curve on meeting edges are the ends of an arc. -/
theorem IsReduced.arc_of_meet (hR : P.IsReduced) (hs : s ∈ K.tets) (hC : C ∈ P.curvesIn s)
    (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) (hmeet : ¬ Disjoint x.1 y.1) :
    P.IsIncidence (x.1 ∪ y.1) x ∧ x.1 ∪ y.1 ⊆ s ∧ y = P.partner (x.1 ∪ y.1) x := by
  obtain ⟨hmem, huniq, -, -⟩ := hR.curve_edges hs hC
  obtain ⟨hxP, hxs⟩ := hmem x hx
  obtain ⟨hyP, hys⟩ := hmem y hy
  have hne : x.1 ≠ y.1 := fun h => hxy (huniq x hx y hy h)
  obtain ⟨v, hvx, hvy⟩ := Finset.not_disjoint_iff.1 hmeet
  have h1 : 1 ≤ (x.1 ∩ y.1).card := Finset.card_pos.2 ⟨v, Finset.mem_inter.2 ⟨hvx, hvy⟩⟩
  have hcard := Finset.card_union_add_card_inter x.1 y.1
  have h2x := P.card_fst hxP
  have h2y := P.card_fst hyP
  have h2 : (x.1 ∩ y.1).card ≤ 1 := by
    by_contra hcon
    exact hne ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)))
  have hs2 : x.1 ∪ y.1 ⊆ s := Finset.union_subset hxs hys
  have hF : x.1 ∪ y.1 ∈ K.triangles := K.mem_triangles.2 ⟨s, hs, hs2, by omega⟩
  exact ⟨⟨hF, hxP, Finset.subset_union_left⟩, hs2,
    hR.eq_partner hs hC hF hs2 hx hy hxy Finset.subset_union_left Finset.subset_union_right⟩

/-- The two edges of an arc of a reduced pattern are the sides of its triangle. -/
theorem IsReduced.union_partner (hR : P.IsReduced) {F : Finset V} (hi : P.IsIncidence F x) :
    x.1 ∪ (P.partner F x).1 = F ∧ ¬ Disjoint x.1 (P.partner F x).1 := by
  obtain ⟨s, hs, hFs, h3⟩ := K.mem_triangles.1 hi.1
  let x' : P.ptsIn s := ⟨x, Finset.mem_filter.2 ⟨hi.2.1, hi.2.2.trans hFs⟩⟩
  have hne : x.1 ≠ (P.partner F x).1 := fun h => hi.partner_ne.symm <|
    (hR.curve_edges hs ((mem_curvesIn hs).2 ⟨x', rfl⟩)).2.1 x (self_mem_curve hs x') _
      ((isClosedIn_curve hs x').partner_mem x (self_mem_curve hs x') F
        (Finset.mem_filter.2 ⟨hi.1, hi.2.2⟩) hFs) h
  have h2 := P.card_fst hi.2.1
  have h2' := P.card_fst hi.partner.2.1
  have hsub : x.1 ∪ (P.partner F x).1 ⊆ F := Finset.union_subset hi.2.2 hi.partner.2.2
  have h3' : 3 ≤ (x.1 ∪ (P.partner F x).1).card := by
    by_contra hcon
    exact hne ((Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)).trans
      (Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)).symm)
  refine ⟨Finset.eq_of_subset_of_card_le hsub (by omega), fun hd => ?_⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd] at this
  omega

/-- The triangle at an arc in each tetrahedron. -/
theorem IsReduced.exists_cell_arc (hR : P.IsReduced) {F : Finset V} (hi : P.IsIncidence F x)
    (hs : s ∈ K.tets) (hFs : F ⊆ s) :
    ∃ C ∈ P.curvesIn s, x ∈ C ∧ P.partner F x ∈ C ∧
      ∃ t, {t ∈ cells s C | x ∈ t ∧ P.partner F x ∈ t} = {t} := by
  let x' : P.ptsIn s := ⟨x, Finset.mem_filter.2 ⟨hi.2.1, hi.2.2.trans hFs⟩⟩
  have hC : P.curve hs x' ∈ P.curvesIn s := (mem_curvesIn hs).2 ⟨x', rfl⟩
  have hx : x ∈ P.curve hs x' := self_mem_curve hs x'
  have hy := (isClosedIn_curve hs x').partner_mem x hx F
    (Finset.mem_filter.2 ⟨hi.1, hi.2.2⟩) hFs
  exact ⟨_, hC, hx, hy, Finset.card_eq_one.1 ((hR.isTriangulation_cells hs hC).pairs.1 x hx _ hy
    hi.partner_ne.symm (hR.union_partner hi).2)⟩

/-- A sum over the triangles at an arc runs over the tetrahedra at its triangle. -/
theorem IsReduced.sum_arc (hR : P.IsReduced) {M : Type*} [AddCommMonoid M] {F : Finset V}
    (hi : P.IsIncidence F x) (g : Finset (Finset V × ℤ) → M) (h : Finset V → M)
    (hg : ∀ s ∈ K.tetsAt F, ∀ C ∈ P.curvesIn s, x ∈ C → ∀ t ∈ cells s C, g t = h s) :
    ∑ t ∈ P.disc with x ∈ t ∧ P.partner F x ∈ t, g t = ∑ s ∈ K.tetsAt F, h s := by
  classical
  have key : ∀ s ∈ K.tets, ∀ C ∈ P.curvesIn s, ∀ t ∈ cells s C, x ∈ t → P.partner F x ∈ t →
      F ⊆ s ∧ x ∈ C := fun s hs C hC t ht hxt hyt => by
    have hsub := ((hR.isTriangulation_cells hs hC).basic.1 t ht).1
    refine ⟨?_, hsub hxt⟩
    rw [← (hR.union_partner hi).1]
    exact Finset.union_subset ((hR.curve_edges hs hC).1 x (hsub hxt)).2
      ((hR.curve_edges hs hC).1 _ (hsub hyt)).2
  refine Finset.sum_bij (fun t _ => t.biUnion Prod.fst) (fun t ht => ?_) (fun t ht t' ht' e => ?_)
    (fun s hs => ?_) (fun t ht => ?_)
  all_goals try
    obtain ⟨ht, hxt, hyt⟩ := Finset.mem_filter.1 ht
    obtain ⟨s, hs, C, hC, htc⟩ := mem_disc.1 ht
    obtain ⟨hFs, hxC⟩ := key s hs C hC t htc hxt hyt
    have hts : t.biUnion Prod.fst = s := by
      obtain ⟨hsub, -, hcov⟩ := (hR.isTriangulation_cells hs hC).basic.1 t htc
      refine subset_antisymm (Finset.biUnion_subset.2 fun y hy =>
        ((hR.curve_edges hs hC).1 y (hsub hy)).2) fun v hv => ?_
      obtain ⟨y, hy, hvy⟩ := hcov v hv
      exact Finset.mem_biUnion.2 ⟨y, hy, hvy⟩
  · exact hts ▸ Finset.mem_filter.2 ⟨hs, hFs⟩
  · obtain ⟨ht', hxt', hyt'⟩ := Finset.mem_filter.1 ht'
    obtain ⟨s', hs', C', hC', htc'⟩ := mem_disc.1 ht'
    obtain ⟨hFs', hxC'⟩ := key s' hs' C' hC' t' htc' hxt' hyt'
    have hts' : t'.biUnion Prod.fst = s' := by
      obtain ⟨hsub, -, hcov⟩ := (hR.isTriangulation_cells hs' hC').basic.1 t' htc'
      refine subset_antisymm (Finset.biUnion_subset.2 fun y hy =>
        ((hR.curve_edges hs' hC').1 y (hsub hy)).2) fun v hv => ?_
      obtain ⟨y, hy, hvy⟩ := hcov v hv
      exact Finset.mem_biUnion.2 ⟨y, hy, hvy⟩
    obtain rfl : s = s' := hts.symm.trans (e.trans hts')
    obtain rfl : C = C' := curve_unique hs hC hC' hxC hxC'
    obtain ⟨C₁, hC₁, hx₁, -, t₁, ht₁⟩ := hR.exists_cell_arc hi hs hFs
    obtain rfl : C₁ = C := curve_unique hs hC₁ hC hx₁ hxC
    have h₁ : t ∈ ({t₁} : Finset _) := ht₁ ▸ Finset.mem_filter.2 ⟨htc, hxt, hyt⟩
    have h₂ : t' ∈ ({t₁} : Finset _) := ht₁ ▸ Finset.mem_filter.2 ⟨htc', hxt', hyt'⟩
    rw [Finset.mem_singleton.1 h₁, Finset.mem_singleton.1 h₂]
  · obtain ⟨hs, hFs⟩ := Finset.mem_filter.1 hs
    obtain ⟨C, hC, hxC, -, t, ht⟩ := hR.exists_cell_arc hi hs hFs
    obtain ⟨htc, hxt, hyt⟩ := Finset.mem_filter.1 (ht ▸ Finset.mem_singleton_self t)
    refine ⟨t, Finset.mem_filter.2 ⟨mem_disc.2 ⟨s, hs, C, hC, htc⟩, hxt, hyt⟩, ?_⟩
    obtain ⟨hsub, -, hcov⟩ := (hR.isTriangulation_cells hs hC).basic.1 t htc
    refine subset_antisymm (Finset.biUnion_subset.2 fun y hy =>
      ((hR.curve_edges hs hC).1 y (hsub hy)).2) fun v hv => ?_
    obtain ⟨y, hy, hvy⟩ := hcov v hv
    exact Finset.mem_biUnion.2 ⟨y, hy, hvy⟩
  · exact hts ▸ hg s (Finset.mem_filter.2 ⟨hs, hFs⟩) C hC hxC t htc

/-- The triangles at a diagonal are triangles of its curve. -/
theorem IsReduced.filter_diagonal (hR : P.IsReduced) (hs : s ∈ K.tets) (hC : C ∈ P.curvesIn s)
    (hx : x ∈ C) (hy : y ∈ C) (hd : Disjoint x.1 y.1) :
    {t ∈ P.disc | x ∈ t ∧ y ∈ t} = {t ∈ cells s C | x ∈ t ∧ y ∈ t} := by
  ext t
  simp only [Finset.mem_filter]
  refine ⟨fun ⟨ht, hxt, hyt⟩ => ?_,
    fun ⟨ht, h⟩ => ⟨mem_disc.2 ⟨s, hs, C, hC, ht⟩, h⟩⟩
  obtain ⟨s', hs', C', hC', htc⟩ := mem_disc.1 ht
  have hsub := ((hR.isTriangulation_cells hs' hC').basic.1 t htc).1
  obtain ⟨hmem, -⟩ := hR.curve_edges hs hC
  have h4 : x.1 ∪ y.1 = s := Finset.eq_of_subset_of_card_le
    (Finset.union_subset (hmem x hx).2 (hmem y hy).2) (by
      rw [Finset.card_union_of_disjoint hd, P.card_fst (hmem x hx).1, P.card_fst (hmem y hy).1,
        K.card_of_mem s hs])
  obtain rfl : s = s' := Finset.eq_of_subset_of_card_le
    (h4 ▸ Finset.union_subset ((hR.curve_edges hs' hC').1 x (hsub hxt)).2
      ((hR.curve_edges hs' hC').1 y (hsub hyt)).2)
    (by rw [K.card_of_mem s hs, K.card_of_mem s' hs'])
  obtain rfl : C' = C := curve_unique hs hC' hC (hsub hxt) hx
  exact ⟨htc, hxt, hyt⟩

/-- An edge of the surface is an arc or a diagonal. -/
theorem IsReduced.edge_cases (hR : P.IsReduced) {e : Finset (Finset V × ℤ)}
    (he : e ∈ TriangleSurface.edges P.disc) :
    (∃ F x, P.IsIncidence F x ∧ e = {x, P.partner F x}) ∨
      ∃ s ∈ K.tets, ∃ C ∈ P.curvesIn s, ∃ x ∈ C, ∃ y ∈ C, Disjoint x.1 y.1 ∧ e = {x, y} := by
  obtain ⟨he2, t, ht, het⟩ := TriangleSurface.mem_edges.1 he
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 he2
  obtain ⟨s, hs, C, hC, htc⟩ := mem_disc.1 ht
  have hsub := ((hR.isTriangulation_cells hs hC).basic.1 t htc).1
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at het
  by_cases hd : Disjoint x.1 y.1
  · exact Or.inr ⟨s, hs, C, hC, x, hsub het.1, y, hsub het.2, hd, rfl⟩
  · obtain ⟨hi, -, hy⟩ := hR.arc_of_meet hs hC (hsub het.1) (hsub het.2) hxy hd
    exact Or.inl ⟨_, x, hi, congrArg (fun z => ({x, z} : Finset _)) hy⟩

/-- An arc is an edge of the surface. -/
theorem IsReduced.arc_mem_edges (hR : P.IsReduced) {F : Finset V} (hi : P.IsIncidence F x) :
    ({x, P.partner F x} : Finset _) ∈ TriangleSurface.edges P.disc := by
  obtain ⟨s, hs, hFs, -⟩ := K.mem_triangles.1 hi.1
  obtain ⟨C, hC, -, -, t, ht⟩ := hR.exists_cell_arc hi hs hFs
  obtain ⟨htc, hxt, hyt⟩ := Finset.mem_filter.1 (ht ▸ Finset.mem_singleton_self t)
  exact TriangleSurface.mem_edges.2 ⟨Finset.card_pair hi.partner_ne.symm, t,
    mem_disc.2 ⟨s, hs, C, hC, htc⟩, by simp [Finset.insert_subset_iff, hxt, hyt]⟩

/-- The triangles on a pair. -/
theorem filter_pair {T : Finset (Finset (Finset V × ℤ))} :
    T.filter (({x, y} : Finset (Finset V × ℤ)) ⊆ ·) = {t ∈ T | x ∈ t ∧ y ∈ t} :=
  Finset.filter_congr fun t _ => by simp [Finset.insert_subset_iff]

/-- An arc lies in as many triangles as there are tetrahedra at its triangle. -/
theorem IsReduced.degree_arc (hR : P.IsReduced) {F : Finset V} (hi : P.IsIncidence F x) :
    degree P.disc {x, P.partner F x} = (K.tetsAt F).card := by
  rw [degree, filter_pair, Finset.card_eq_sum_ones,
    hR.sum_arc hi (fun _ => 1) (fun _ => 1) (by simp), Finset.card_eq_sum_ones]

/-- Every edge is in at most two triangles. -/
theorem IsReduced.degree_disc_le (hR : P.IsReduced) (hK : K.IsPseudoManifold)
    {e : Finset (Finset V × ℤ)} (he : e ∈ TriangleSurface.edges P.disc) : degree P.disc e ≤ 2 := by
  rcases hR.edge_cases he with ⟨F, x, hi, rfl⟩ | ⟨s, hs, C, hC, x, hx, y, hy, hd, rfl⟩
  · rw [hR.degree_arc hi]
    exact hK.card_tetsAt_le F hi.1
  · rw [degree, filter_pair, hR.filter_diagonal hs hC hx hy hd]
    exact (Finset.card_filter_le _ _).trans (hR.isTriangulation_cells hs hC).basic.2.2

/-- The boundary edges are the arcs in the boundary triangles. -/
theorem IsReduced.mem_boundary_disc (hR : P.IsReduced) {e : Finset (Finset V × ℤ)} :
    e ∈ TriangleSurface.boundary P.disc ↔
      ∃ F x, P.IsIncidence F x ∧ K.IsBoundaryTriangle F ∧ e = {x, P.partner F x} := by
  rw [TriangleSurface.boundary, Finset.mem_filter]
  constructor
  · rintro ⟨he, h1⟩
    rcases hR.edge_cases he with ⟨F, x, hi, rfl⟩ | ⟨s, hs, C, hC, x, hx, y, hy, hd, rfl⟩
    · exact ⟨F, x, hi, ⟨hi.1, (hR.degree_arc hi).symm.trans h1⟩, rfl⟩
    · rw [degree, filter_pair, hR.filter_diagonal hs hC hx hy hd] at h1
      have := (hR.isTriangulation_cells hs hC).pairs.2.1 x hx y hy hd
      simp [h1] at this
  · rintro ⟨F, x, hi, hF, rfl⟩
    exact ⟨hR.arc_mem_edges hi, (hR.degree_arc hi).trans hF.2⟩

/-- The surface of a connected reduced pattern is connected. -/
theorem IsReduced.isConnected_disc (hR : P.IsReduced) (hK : K.IsPseudoManifold)
    (hc : P.IsConnected) : TriangleSurface.IsConnected P.disc := by
  classical
  let Reach := Relation.ReflTransGen (Adj P.disc fun _ => True)
  have hsymm : ∀ {t t'}, Reach t t' → Reach t' t := fun {t t'} h => by
    induction h with
    | refl => exact .refl
    | tail _ h ih =>
      obtain ⟨ha, hb, e, he, hP, hea, heb⟩ := h
      exact Relation.ReflTransGen.head ⟨hb, ha, e, he, hP, heb, hea⟩ ih
  have same : ∀ {s C}, s ∈ K.tets → C ∈ P.curvesIn s → ∀ t ∈ cells s C, ∀ t' ∈ cells s C,
      Reach t t' := fun {s C} hs hC t ht t' ht' => by
    obtain ⟨e, he, he2⟩ := Finset.exists_subset_card_eq
      ((hR.isTriangulation_cells hs hC).pairs.2.2.1 t ht t' ht')
    have htd : t ∈ P.disc := mem_disc.2 ⟨s, hs, C, hC, ht⟩
    exact .single ⟨htd, mem_disc.2 ⟨s, hs, C, hC, ht'⟩, e, TriangleSurface.mem_edges.2
      ⟨he2, t, htd, fun v hv => (Finset.mem_inter.1 (he hv)).1⟩, trivial,
      fun v hv => (Finset.mem_inter.1 (he hv)).1, fun v hv => (Finset.mem_inter.1 (he hv)).2⟩
  -- the triangles at a point are reachable from each other, by connectedness of the star
  have point : ∀ x ∈ P.pts, ∀ t ∈ P.disc, ∀ t' ∈ P.disc, x ∈ t → x ∈ t' → Reach t t' := by
    intro x hx t ht t' ht' hxt hxt'
    obtain ⟨s, hs, C, hC, htc⟩ := mem_disc.1 ht
    obtain ⟨s', hs', C', hC', htc'⟩ := mem_disc.1 ht'
    have hxC := ((hR.isTriangulation_cells hs hC).basic.1 t htc).1 hxt
    have hxC' := ((hR.isTriangulation_cells hs' hC').basic.1 t' htc').1 hxt'
    let d : Finset V → ZMod 2 := fun σ =>
      if ∃ C₁ ∈ P.curvesIn σ, x ∈ C₁ ∧ ∃ t₁ ∈ cells σ C₁, Reach t t₁ then 1 else 0
    have hd : ∀ F ∈ K.trianglesAt x.1, ∀ a ∈ K.tetsAt F, ∀ b ∈ K.tetsAt F, d a = d b := by
      intro F hF a ha b hb
      have hi := isIncidence_of_mem_trianglesAt hx hF
      suffices h : ∀ a ∈ K.tetsAt F, ∀ b ∈ K.tetsAt F,
          (∃ C₁ ∈ P.curvesIn a, x ∈ C₁ ∧ ∃ t₁ ∈ cells a C₁, Reach t t₁) →
          ∃ C₁ ∈ P.curvesIn b, x ∈ C₁ ∧ ∃ t₁ ∈ cells b C₁, Reach t t₁ from
        if_congr ⟨h a ha b hb, h b hb a ha⟩ rfl rfl
      rintro a ha b hb ⟨C₁, hC₁, hx₁, t₁, ht₁, hreach⟩
      obtain ⟨ha, hFa⟩ := Finset.mem_filter.1 ha
      obtain ⟨hb, hFb⟩ := Finset.mem_filter.1 hb
      obtain ⟨Ca, hCa, hxa, -, ta, hta⟩ := hR.exists_cell_arc hi ha hFa
      obtain ⟨Cb, hCb, hxb, -, tb, htb⟩ := hR.exists_cell_arc hi hb hFb
      obtain ⟨hta, hta'⟩ := Finset.mem_filter.1 (hta ▸ Finset.mem_singleton_self ta)
      obtain ⟨htb, htb'⟩ := Finset.mem_filter.1 (htb ▸ Finset.mem_singleton_self tb)
      obtain rfl : Ca = C₁ := curve_unique ha hCa hC₁ hxa hx₁
      refine ⟨Cb, hCb, hxb, tb, htb, (hreach.trans (same ha hCa t₁ ht₁ ta hta)).tail ?_⟩
      exact ⟨mem_disc.2 ⟨a, ha, Ca, hCa, hta⟩, mem_disc.2 ⟨b, hb, Cb, hCb, htb⟩, _,
        hR.arc_mem_edges hi, trivial, by simp [Finset.insert_subset_iff, hta'],
        by simp [Finset.insert_subset_iff, htb']⟩
    have hxs := ((hR.curve_edges hs hC).1 x hxC).2
    have hxs' := ((hR.curve_edges hs' hC').1 x hxC').2
    have hds : d s = d s' := hK.star_connected x.1 (P.mem_edges x hx) d hd s
      (Finset.mem_filter.2 ⟨hs, hxs⟩) s' (Finset.mem_filter.2 ⟨hs', hxs'⟩)
    simp only [d] at hds
    rw [if_pos ⟨C, hC, hxC, t, htc, .refl⟩] at hds
    obtain ⟨C₁, hC₁, hx₁, t₁, ht₁, hr⟩ :
        ∃ C₁ ∈ P.curvesIn s', x ∈ C₁ ∧ ∃ t₁ ∈ cells s' C₁, Reach t t₁ :=
      by_contra fun h => by simp [if_neg h] at hds
    obtain rfl : C₁ = C' := curve_unique hs' hC₁ hC' hx₁ hxC'
    exact hr.trans (same hs' hC₁ t₁ ht₁ t' htc')
  have through : ∀ x ∈ P.pts, ∃ t ∈ P.disc, x ∈ t := fun x hx => by
    obtain ⟨s, hs, hes, -⟩ := K.mem_edges.1 (P.mem_edges x hx)
    have hxs : x ∈ P.ptsIn s := Finset.mem_filter.2 ⟨hx, hes⟩
    obtain ⟨t, ht, hxt⟩ := (hR.isTriangulation_cells hs
      ((mem_curvesIn hs).2 ⟨⟨x, hxs⟩, rfl⟩)).basic.2.1 x (self_mem_curve hs ⟨x, hxs⟩)
    exact ⟨t, mem_disc.2 ⟨s, hs, _, (mem_curvesIn hs).2 ⟨⟨x, hxs⟩, rfl⟩, ht⟩, hxt⟩
  obtain ⟨x₀, hx₀⟩ := hc.1
  refine ⟨(through x₀ hx₀).imp fun t h => h.1, fun t₀ ht₀ t ht => ?_⟩
  have anyPt : ∀ t ∈ P.disc, ∃ x ∈ P.pts, x ∈ t := fun t ht => by
    obtain ⟨s, hs, C, hC, htc⟩ := mem_disc.1 ht
    obtain ⟨hsub, h3, -⟩ := (hR.isTriangulation_cells hs hC).basic.1 t htc
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < t.card)
    exact ⟨x, ((hR.curve_edges hs hC).1 x (hsub hx)).1, hx⟩
  let f : Finset V × ℤ → ZMod 2 := fun x =>
    if ∃ t ∈ P.disc, x ∈ t ∧ Reach t₀ t then 1 else 0
  have hf : ∀ F x, P.IsIncidence F x → f (P.partner F x) = f x := by
    intro F x hi
    obtain ⟨s, hs, hFs, -⟩ := K.mem_triangles.1 hi.1
    obtain ⟨C, hC, -, -, ta, hta⟩ := hR.exists_cell_arc hi hs hFs
    obtain ⟨hta, hxa, hya⟩ := Finset.mem_filter.1 (hta ▸ Finset.mem_singleton_self ta)
    have hd : ta ∈ P.disc := mem_disc.2 ⟨s, hs, C, hC, hta⟩
    refine if_congr ⟨?_, ?_⟩ rfl rfl <;> rintro ⟨t₁, ht₁, hm, hr⟩
    · exact ⟨ta, hd, hxa, hr.trans (point _ hi.partner.2.1 t₁ ht₁ ta hd hm hya)⟩
    · exact ⟨ta, hd, hya, hr.trans (point _ hi.2.1 t₁ ht₁ ta hd hm hxa)⟩
  obtain ⟨x, hx, hxt⟩ := anyPt t₀ ht₀
  obtain ⟨y, hy, hyt⟩ := anyPt t ht
  have h := hc.2 f hf x hx y hy
  simp only [f] at h
  rw [if_pos ⟨t₀, ht₀, hxt, .refl⟩] at h
  obtain ⟨t₁, ht₁, hm, hr⟩ : ∃ t₁ ∈ P.disc, y ∈ t₁ ∧ Reach t₀ t₁ :=
    by_contra fun hn => by simp [if_neg hn] at h
  exact hr.trans (point y hy t₁ ht₁ t ht hm hyt)

/-- A region is constant on each triangle. -/
theorem IsReduced.region_eq (hR : P.IsReduced) {X : Finset V → Finset V × ℤ → ZMod 2}
    (hX : X ∈ P.regions) (hs : s ∈ K.tets) (hC : C ∈ P.curvesIn s) {t : Finset (Finset V × ℤ)}
    (ht : t ∈ cells s C) (hx : x ∈ t) (hy : y ∈ t) : X s x = X s y := by
  have hsub := ((hR.isTriangulation_cells hs hC).basic.1 t ht).1
  have step : ∀ a ∈ t, ∀ b ∈ t, ¬ Disjoint a.1 b.1 → X s a = X s b := fun a ha b hb hd => by
    by_cases hab : a = b
    · rw [hab]
    obtain ⟨hi, hFs, hb'⟩ := hR.arc_of_meet hs hC (hsub ha) (hsub hb) hab hd
    conv_rhs => rw [hb']
    exact (hX.2 s _ a hs hi hFs).symm
  by_cases hxy : x = y
  · rw [hxy]
  rcases (hR.isTriangulation_cells hs hC).pairs.2.2.2 t ht x hx y hy hxy with h |
    ⟨z, hz, -, -, h1, h2⟩
  · exact step x hx y hy h
  · exact (step x hx z hz h1).trans (step z hz y hy h2)

/-- The surface of an acyclic reduced pattern has no first homology mod 2. -/
theorem IsReduced.isAcyclic_disc (hR : P.IsReduced) (hP : P.IsAcyclic) :
    TriangleSurface.IsAcyclic P.disc := by
  classical
  intro c hc
  -- first clear the diagonals
  let D := {e ∈ TriangleSurface.edges P.disc | ∀ a ∈ e, ∀ b ∈ e, a ≠ b → Disjoint a.1 b.1}
  let pick : Finset (Finset V × ℤ) → Finset (Finset V × ℤ) := fun e =>
    if h : ∃ t ∈ P.disc, e ⊆ t then h.choose else ∅
  let R₁ : Finset (Finset V × ℤ) → ZMod 2 := fun t => ∑ e ∈ D with pick e = t, c e
  have hpick : ∀ e ∈ D, pick e ∈ P.disc ∧ e ⊆ pick e := fun e he => by
    have h : ∃ t ∈ P.disc, e ⊆ t :=
      (TriangleSurface.mem_edges.1 (Finset.mem_filter.1 he).1).2
    simp only [pick, dif_pos h]
    exact h.choose_spec
  have hdiag : ∀ e ∈ D, coboundary P.disc R₁ e = c e := by
    intro e he
    simp only [coboundary, R₁]
    rw [Finset.sum_fiberwise_eq_sum_filter, Finset.sum_eq_single e]
    · intro e' hfib hne
      exfalso
      obtain ⟨he'D, hmem⟩ := Finset.mem_filter.1 hfib
      obtain ⟨hd, hsub⟩ := hpick e' he'D
      have hsube := (Finset.mem_filter.1 hmem).2
      obtain ⟨s, hs, C, hC, htc⟩ := mem_disc.1 hd
      obtain ⟨he, hdis⟩ := Finset.mem_filter.1 he
      obtain ⟨he', hdis'⟩ := Finset.mem_filter.1 he'D
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (TriangleSurface.mem_edges.1 he).1
      obtain ⟨a', b', hab', rfl⟩ := Finset.card_eq_two.1 (TriangleSurface.mem_edges.1 he').1
      have h3 := ((hR.isTriangulation_cells hs hC).basic.1 _ htc).2.1
      have hj := (hR.isTriangulation_cells hs hC).pairs.2.2.2 _ htc
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub hsube
      have d1 := hdis a (by simp) b (by simp) hab
      have d2 := hdis' a' (by simp) b' (by simp) hab'
      rcases hj a hsube.1 b hsube.2 hab with h | ⟨z, hz, hza, hzb, m1, m2⟩
      · exact h d1
      have hz' : pick {a', b'} = {a, z, b} := (Finset.eq_of_subset_of_card_le
        (by simp [Finset.insert_subset_iff, hsube, hz]) (by
          rw [h3, Finset.card_eq_three.2 ⟨a, z, b, hza.symm, hab, hzb, rfl⟩])).symm
      rw [hz'] at hsub
      simp only [Finset.mem_insert, Finset.mem_singleton] at hsub
      obtain ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ := hsub
      all_goals first
        | exact hab' rfl
        | exact hne rfl
        | exact hne (Finset.pair_comm _ _)
        | exact m1 d2
        | exact m1 d2.symm
        | exact m2 d2
        | exact m2 d2.symm
    · intro h
      exfalso
      exact h (Finset.mem_filter.2 ⟨he, Finset.mem_filter.2 (hpick e he)⟩)
  let c' : Finset (Finset V × ℤ) → ZMod 2 := fun e => c e + coboundary P.disc R₁ e
  have hc'D : ∀ e ∈ D, c' e = 0 := fun e he => by
    simp [c', hdiag e he, CharTwo.add_self_eq_zero]
  have h3 : ∀ t ∈ P.disc, t.card = 3 := hR.isEmbedded_disc_place.card_eq
  have hc' : ∀ v, edgeSum (TriangleSurface.edges P.disc) c' v = 0 := fun v => by
    have h1 := hc v
    have h2 := edgeSum_coboundary h3 R₁ v
    simp only [edgeSum, c', Finset.sum_add_distrib] at h1 h2 ⊢
    rw [h1, h2, add_zero]
  -- what remains is a cycle of arcs
  let z : Finset V → Finset V × ℤ → ZMod 2 := fun F x =>
    if P.IsIncidence F x then c' {x, P.partner F x} else 0
  have hz : z ∈ P.cycles := by
    refine Submodule.mem_inf.2 ⟨⟨fun F x h => if_neg h, fun F x h => ?_⟩,
      LinearMap.mem_ker.2 (funext fun x => ?_)⟩
    · simp [z, h, h.partner, h.partner_partner, Finset.pair_comm]
    show ∑ F ∈ K.trianglesAt x.1, z F x = 0
    by_cases hx : x ∈ P.pts
    · rw [← hc' x]
      simp only [edgeSum]
      symm
      refine (Finset.sum_subset (Finset.filter_subset
        (fun e => e ∉ D)
          {e ∈ TriangleSurface.edges P.disc | x ∈ e}) fun e he hne => ?_).symm.trans ?_
      · exact hc'D e (by
          by_contra h
          exact hne (Finset.mem_filter.2 ⟨he, h⟩))
      refine (Finset.sum_bij (fun F _ => ({x, P.partner F x} : Finset (Finset V × ℤ)))
        (fun F hF => ?_) (fun F hF G hG e => ?_) (fun e he => ?_) (fun F hF => ?_)).symm
      · have hi := isIncidence_of_mem_trianglesAt hx hF
        refine Finset.mem_filter.2
          ⟨Finset.mem_filter.2 ⟨hR.arc_mem_edges hi, by simp⟩, fun h => ?_⟩
        exact (hR.union_partner hi).2 ((Finset.mem_filter.1 h).2 x (by simp) _ (by simp)
          hi.partner_ne.symm)
      · have hiF := isIncidence_of_mem_trianglesAt hx hF
        have hiG := isIncidence_of_mem_trianglesAt hx hG
        have hp : P.partner F x = P.partner G x := by
          have : P.partner F x ∈ ({x, P.partner G x} : Finset _) := e ▸ by simp
          simpa [hiF.partner_ne] using this
        rw [← (hR.union_partner hiF).1, ← (hR.union_partner hiG).1, hp]
      · obtain ⟨he, hnD⟩ := Finset.mem_filter.1 he
        obtain ⟨he, hxe⟩ := Finset.mem_filter.1 he
        rcases hR.edge_cases he with ⟨F, a, hi, rfl⟩ | ⟨s, -, C, -, a, -, b, -, hd, rfl⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
          rcases hxe with rfl | rfl
          · exact ⟨F, Finset.mem_filter.2 ⟨hi.1, hi.2.2⟩, rfl⟩
          · exact ⟨F, Finset.mem_filter.2 ⟨hi.1, hi.partner.2.2⟩,
              by rw [hi.partner_partner, Finset.pair_comm]⟩
        · refine absurd (Finset.mem_filter.2 ⟨he, fun p hp q hq hpq => ?_⟩) hnD
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
          exacts [absurd rfl hpq, hd, hd.symm, absurd rfl hpq]
      · exact if_pos (isIncidence_of_mem_trianglesAt hx hF)
    · exact Finset.sum_eq_zero fun F _ => if_neg fun h => hx h.2.1
  obtain ⟨X, hX, hXz⟩ := P.exists_region hP hz
  let R₂ : Finset (Finset V × ℤ) → ZMod 2 := fun t =>
    if h : t.Nonempty then X (t.biUnion Prod.fst) h.choose else 0
  have hR₂ : ∀ {s C}, s ∈ K.tets → C ∈ P.curvesIn s → ∀ t ∈ cells s C, ∀ a ∈ t,
      R₂ t = X s a := fun {s C} hs hC t ht a ha => by
    obtain ⟨hsub, -, hcov⟩ := (hR.isTriangulation_cells hs hC).basic.1 t ht
    have hts : t.biUnion Prod.fst = s := subset_antisymm (Finset.biUnion_subset.2 fun y hy =>
      ((hR.curve_edges hs hC).1 y (hsub hy)).2) fun v hv =>
        let ⟨y, hy, hvy⟩ := hcov v hv; Finset.mem_biUnion.2 ⟨y, hy, hvy⟩
    have hne : t.Nonempty := ⟨a, ha⟩
    simp only [R₂, dif_pos hne, hts]
    exact hR.region_eq hX hs hC ht hne.choose_spec ha
  refine ⟨fun t => R₁ t + R₂ t, fun e he => ?_⟩
  suffices h : coboundary P.disc R₂ e = c' e by
    calc coboundary P.disc (fun t => R₁ t + R₂ t) e
        = coboundary P.disc R₁ e + coboundary P.disc R₂ e := by
          simp [coboundary, Finset.sum_add_distrib]
      _ = c e := by
          rw [h]
          simp only [c']
          rw [← add_assoc, add_comm (coboundary P.disc R₁ e) (c e), add_assoc,
            CharTwo.add_self_eq_zero, add_zero]
  rcases hR.edge_cases he with ⟨F, x, hi, rfl⟩ | ⟨s, hs, C, hC, x, hx, y, hy, hd, rfl⟩
  · have h1 : z F x = c' {x, P.partner F x} := if_pos hi
    rw [← h1, ← hXz, frontier_apply hi, coboundary, filter_pair]
    refine Eq.trans ?_ (hR.sum_arc hi
      (fun t => if x ∈ t then R₂ t else X (t.biUnion Prod.fst) x) (fun s => X s x)
      fun s hs C hC hxC t ht => ?_)
    · exact Finset.sum_congr rfl fun t ht => (if_pos (Finset.mem_filter.1 ht).2.1).symm
    · split_ifs with hxt
      · exact hR₂ (Finset.mem_filter.1 hs).1 hC t ht x hxt
      · obtain ⟨hsub, -, hcov⟩ :=
          (hR.isTriangulation_cells (Finset.mem_filter.1 hs).1 hC).basic.1 t ht
        congr 1
        exact subset_antisymm (Finset.biUnion_subset.2 fun y hy =>
          ((hR.curve_edges (Finset.mem_filter.1 hs).1 hC).1 y (hsub hy)).2) fun v hv =>
            let ⟨y, hy, hvy⟩ := hcov v hv; Finset.mem_biUnion.2 ⟨y, hy, hvy⟩
  · rw [hc'D _ (Finset.mem_filter.2 ⟨he, fun p hp q hq hpq => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      exacts [absurd rfl hpq, hd, hd.symm, absurd rfl hpq]⟩), coboundary, filter_pair,
      hR.filter_diagonal hs hC hx hy hd,
      Finset.sum_congr rfl fun t ht => hR₂ hs hC t (Finset.mem_filter.1 ht).1 x
        (Finset.mem_filter.1 ht).2.1, Finset.sum_const, nsmul_eq_mul,
      (hR.isTriangulation_cells hs hC).pairs.2.1 x hx y hy hd, zero_mul]

end Canon.TetraComplex.Pattern
