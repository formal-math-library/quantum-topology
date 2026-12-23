/-
The Euler characteristic of the interior of a glued space of ideal triangles.
-/
import Canon.Lemmas.Surface.EulerType
import Canon.Lemmas.Surface.IdealRealization.EulerCharacteristic

/-!
# The interior of a glued space of ideal triangles

Let `side : F → Fin 3 → E` label the sides of finitely many ideal triangles, no label being used
three times, so that the glued space `Surface.IdealRealization side` is a surface whose boundary
is the union of the sides glued to no other side.  The interior of this surface is covered by
the interiors of the faces and by the neighbourhoods of the edges that are not boundary edges;
these are two families of disjoint contractible open sets, and the part covered twice has one
contractible piece for every side that is not a boundary side.  So the interior has the same
Euler characteristic as the glued space itself: the number of edges minus twice the number of
faces.

## Main results

* `Surface.IdealRealization.eulerCharacteristic_interior`: `χ(interior) = |E| - 2 |F|`.
* `Surface.IdealRealization.two_mul_add_card_of_isOfType_interior`: if the interior is a surface
  of genus `g` with `p` punctures, then `2 g + p + |E| = 2 |F| + 2`.
-/

open Topology Set AlgebraicTopology
open scoped Manifold

namespace Surface

namespace IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-- A side is a boundary side exactly when its label is the label of one side only. -/
theorem existsUnique_side_eq_iff {f : F} {k : Fin 3} :
    (∃! p : F × Fin 3, side p.1 p.2 = side f k) ↔ IsBoundarySide side f k := by
  constructor
  · rintro ⟨p₀, -, huniq⟩ p hp
    rw [huniq p hp, huniq (f, k) rfl]
  · exact fun hb => ⟨(f, k), rfl, hb⟩

/-- The boundary sides correspond to the labels that are the label of one side only. -/
theorem card_isBoundarySide_eq_card_existsUnique :
    Nat.card {p : F × Fin 3 // IsBoundarySide side p.1 p.2} =
      Nat.card {e : E // ∃! p : F × Fin 3, side p.1 p.2 = e} := by
  refine Nat.card_congr (Equiv.ofBijective
    (fun p => ⟨side p.1.1 p.1.2, existsUnique_side_eq_iff.2 p.2⟩) ⟨?_, ?_⟩)
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ h
    exact Subtype.ext (hq p (congrArg Subtype.val h))
  · rintro ⟨e, p, rfl, huniq⟩
    exact ⟨⟨p, existsUnique_side_eq_iff.1 ⟨p, rfl, huniq⟩⟩, rfl⟩

/-- The interior of a face consists of interior points of the glued space. -/
theorem faceNhd_subset_interior [Fact (SideLeTwo side)] (f : F) :
    faceNhd side f ⊆ (𝓡∂ 2).interior (IdealRealization side) := by
  rintro _ ⟨x, rfl, hpos⟩
  change (𝓡∂ 2).IsInteriorPoint (mk side f x)
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro hb
  obtain ⟨j, hj, -⟩ := (mk_mem_boundary_iff f x).1 hb
  exact (hpos (j + 2)).ne' hj

/-- The neighbourhood of an edge that is not a boundary edge consists of interior points of the
glued space. -/
theorem edgeNhd_subset_interior [Fact (SideLeTwo side)] {e : E}
    (he : ¬ ∃! p : F × Fin 3, side p.1 p.2 = e) :
    edgeNhd side e ⊆ (𝓡∂ 2).interior (IdealRealization side) := by
  rintro _ ⟨g, x, j, rfl, hj, rfl⟩
  change (𝓡∂ 2).IsInteriorPoint (mk side g x)
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro hb
  obtain ⟨k, hk, hbk⟩ := (mk_mem_boundary_iff g x).1 hb
  obtain rfl : k = j := (nearSide_of_side x.2 hk).unique hj
  exact he (existsUnique_side_eq_iff.2 hbk)

/-- **The Euler characteristic of the interior** of a glued space of finitely many ideal
triangles is the number of edges minus twice the number of faces, as for the glued space
itself. -/
theorem eulerCharacteristic_interior [Finite F] [Finite E] (side : F → Fin 3 → E)
    [hs : Fact (SideLeTwo side)] (hsurj : ∀ e, ∃ f k, side f k = e) :
    eulerCharacteristic ((𝓡∂ 2).interior (IdealRealization side)) =
      (Nat.card E : ℤ) - 2 * Nat.card F := by
  classical
  have hs' := hs.out
  have hcF : ∀ f, ContractibleSpace (faceNhd side f) := contractibleSpace_faceNhd hs'
  have hcE : ∀ e, ContractibleSpace (edgeNhd side e) := fun e => by
    obtain ⟨f, k, rfl⟩ := hsurj e
    exact contractibleSpace_edgeNhd hs' f k
  have hcS : ∀ p, ContractibleSpace (sideNhd side p) := contractibleSpace_sideNhd hs'
  have hside : ∀ p, sideNhd side p ⊆ (𝓡∂ 2).interior (IdealRealization side) := by
    rintro p _ ⟨x, rfl, hpos, -⟩
    exact faceNhd_subset_interior p.1 ⟨x, rfl, hpos⟩
  -- a contractible subset of the interior is contractible as a subset of that subspace
  have hpre : ∀ {A : Set (IdealRealization side)}, A ⊆ (𝓡∂ 2).interior (IdealRealization side) →
      ContractibleSpace A → ContractibleSpace
        (Subtype.val ⁻¹' A : Set ((𝓡∂ 2).interior (IdealRealization side))) :=
    fun hA _ => (Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange
      (by rw [Subtype.range_coe]; exact hA)).contractibleSpace
  have : ∀ f, ContractibleSpace
      (Subtype.val ⁻¹' faceNhd side f : Set ((𝓡∂ 2).interior (IdealRealization side))) :=
    fun f => hpre (faceNhd_subset_interior f) (hcF f)
  have : ∀ e : {e : E // ¬ ∃! p : F × Fin 3, side p.1 p.2 = e}, ContractibleSpace
      (Subtype.val ⁻¹' edgeNhd side e.1 : Set ((𝓡∂ 2).interior (IdealRealization side))) :=
    fun e => hpre (edgeNhd_subset_interior e.2) (hcE e.1)
  have : ∀ p : {p : F × Fin 3 // ¬ IsBoundarySide side p.1 p.2}, ContractibleSpace
      (Subtype.val ⁻¹' sideNhd side p.1 : Set ((𝓡∂ 2).interior (IdealRealization side))) :=
    fun p => hpre (hside p.1) (hcS p.1)
  -- the interiors of the faces and the neighbourhoods of the inner edges cover the interior
  have hcover : (⋃ f, (Subtype.val ⁻¹' faceNhd side f :
        Set ((𝓡∂ 2).interior (IdealRealization side)))) ∪
      ⋃ e : {e : E // ¬ ∃! p : F × Fin 3, side p.1 p.2 = e},
        Subtype.val ⁻¹' edgeNhd side e.1 = univ := by
    refine eq_univ_of_forall fun z => ?_
    have hz : z.1 ∈ (⋃ f, faceNhd side f) ∪ ⋃ e, edgeNhd side e := by
      rw [iUnion_faceNhd_union_iUnion_edgeNhd hs']
      exact mem_univ _
    rcases hz with h | h
    · obtain ⟨f, hf⟩ := mem_iUnion.1 h
      exact Or.inl (mem_iUnion.2 ⟨f, hf⟩)
    · obtain ⟨e, he⟩ := mem_iUnion.1 h
      by_cases hb : ∃! p : F × Fin 3, side p.1 p.2 = e
      · -- a point near a boundary side that is not on it lies in the interior of the face
        obtain ⟨g, x, hgx⟩ := exists_rep z.1
        rw [← hgx] at he
        obtain ⟨j, hj, rfl⟩ := (mk_mem_edgeNhd_iff hs').1 he
        have hbj : IsBoundarySide side g j := existsUnique_side_eq_iff.1 hb
        have hpos : ∀ i, 0 < (x : Fin 3 → ℝ) i := by
          by_contra hneg
          push Not at hneg
          obtain ⟨i, hi⟩ := hneg
          have hi0 : (x : Fin 3 → ℝ) i = 0 := le_antisymm hi (idealTriangle_nonneg x.2 i)
          obtain ⟨k, hk⟩ := exists_side_of_eq_zero hi0
          obtain rfl : k = j := (nearSide_of_side x.2 hk).unique hj
          have hbd : mk side g x ∈ (𝓡∂ 2).boundary (IdealRealization side) :=
            (mk_mem_boundary_iff g x).2 ⟨k, hk, hbj⟩
          have hint : (𝓡∂ 2).IsInteriorPoint (mk side g x) := hgx ▸ z.2
          exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hint hbd
        exact Or.inl (mem_iUnion.2 ⟨g, x, hgx, hpos⟩)
      · exact Or.inr (mem_iUnion.2 ⟨⟨e, hb⟩, he⟩)
  -- they meet in the pieces near the inner sides
  have hinter : (⋃ f, (Subtype.val ⁻¹' faceNhd side f :
        Set ((𝓡∂ 2).interior (IdealRealization side)))) ∩
      ⋃ e : {e : E // ¬ ∃! p : F × Fin 3, side p.1 p.2 = e},
        Subtype.val ⁻¹' edgeNhd side e.1 =
      ⋃ p : {p : F × Fin 3 // ¬ IsBoundarySide side p.1 p.2},
        Subtype.val ⁻¹' sideNhd side p.1 := by
    ext z
    simp only [mem_inter_iff, mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨⟨f, x, hx, hpos⟩, ⟨e, he⟩, hze⟩
      rw [← hx] at hze
      obtain ⟨j, hj, hje⟩ := (mk_mem_edgeNhd_iff hs').1 hze
      have hje' : side f j = e := hje
      exact ⟨⟨(f, j), fun hb => he (hje' ▸ existsUnique_side_eq_iff.2 hb)⟩, x, hx, hpos, hj⟩
    · rintro ⟨⟨p, hp⟩, x, hx, hpos, hj⟩
      exact ⟨⟨p.1, x, hx, hpos⟩, ⟨side p.1 p.2, fun hb => hp (existsUnique_side_eq_iff.1 hb)⟩,
        p.1, x, p.2, hx, hj, rfl⟩
  rw [eulerCharacteristic_eq_of_homeomorph_of_contractible_cover
    (Homeomorph.refl ((𝓡∂ 2).interior (IdealRealization side)))
    (fun f : F => (Subtype.val ⁻¹' faceNhd side f :
      Set ((𝓡∂ 2).interior (IdealRealization side))))
    (fun e : {e : E // ¬ ∃! p : F × Fin 3, side p.1 p.2 = e} =>
      Subtype.val ⁻¹' edgeNhd side e.1)
    (fun p : {p : F × Fin 3 // ¬ IsBoundarySide side p.1 p.2} =>
      Subtype.val ⁻¹' sideNhd side p.1)
    (fun f => (isOpen_faceNhd hs' f).preimage continuous_subtype_val)
    (fun e => (isOpen_edgeNhd hs' e.1).preimage continuous_subtype_val)
    (fun p => (isOpen_sideNhd hs' p.1).preimage continuous_subtype_val)
    (fun _ _ _ h h' => faceNhd_disjoint hs' h h')
    (fun _ _ _ h h' => Subtype.ext (edgeNhd_disjoint hs' h h'))
    (fun _ _ _ h h' => Subtype.ext (sideNhd_disjoint hs' h h')) hcover hinter]
  -- the count: the boundary sides are as many as the boundary labels
  have h1 : Nat.card E = Nat.card {e : E // ∃! p : F × Fin 3, side p.1 p.2 = e} +
      Nat.card {e : E // ¬ ∃! p : F × Fin 3, side p.1 p.2 = e} :=
    (Nat.card_congr
      (Equiv.sumCompl fun e => ∃! p : F × Fin 3, side p.1 p.2 = e).symm).trans Nat.card_sum
  have h2 : Nat.card (F × Fin 3) =
      Nat.card {p : F × Fin 3 // IsBoundarySide side p.1 p.2} +
        Nat.card {p : F × Fin 3 // ¬ IsBoundarySide side p.1 p.2} :=
    (Nat.card_congr
      (Equiv.sumCompl fun p : F × Fin 3 => IsBoundarySide side p.1 p.2).symm).trans Nat.card_sum
  rw [Nat.card_prod, Nat.card_fin] at h2
  have h3 := card_isBoundarySide_eq_card_existsUnique (side := side)
  omega

/-- If the interior of a glued space of finitely many ideal triangles is an orientable surface of
genus `g` without boundary and with `p` punctures, then `2 g + p + |E| = 2 |F| + 2`. -/
theorem two_mul_add_card_of_isOfType_interior [Finite F] [Finite E] [Fact (SideLeTwo side)]
    (hsurj : ∀ e, ∃ f k, side f k = e) {g p : ℕ}
    (h : IsOfType ((𝓡∂ 2).interior (IdealRealization side)) g 0 p) :
    2 * g + p + Nat.card E = 2 * Nat.card F + 2 := by
  have h1 := h.eulerCharacteristic_eq_of_punctured
  rw [eulerCharacteristic_interior side hsurj] at h1
  omega

end IdealRealization

end Surface
