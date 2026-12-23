import Canon.Lemmas.QuantumTrace.FareyHiatt.FlipHom
import Canon.Lemmas.Skein.HiattFlip
import Canon.Lemmas.FareySet.FlipSurface
import Canon.Lemmas.FareySet.SurfaceLiftCorners
import Canon.Lemmas.FareySet.SurfaceQuotient
import Canon.Lemmas.QuantumTorus.DilogRatioProduct
import Canon.QuantumTrace.HiattChange

/-!
# Hiatt's coordinate changes of a surface, read on a Farey model

The coordinate changes of Hiatt between the square root fraction algebras of the ideal
triangulations of a surface are compositions of the coordinate changes of diagonal exchanges and
of re-indexings along a sequence of triangulations (`Skein.IsHiattChange`). This file shows that
the composition does not depend on the sequence, as soon as the ideal triangulations met along
the sequences are represented on a Farey set: by ideal triangulations `L lam` on a Farey set,
such that diagonal exchanges go to diagonal exchanges and isotopies with re-indexing go to
re-indexings, the triangulation `L lam` of the first triangulation of the sequence being a lift
of its table of sides through a map of corners.

Nothing is asked of the orientation of the faces of the triangulations: `L lam` may be read on
the edges of `lam` alone. The link with the tables of sides is carried along a sequence by the
maps of corners: the diagonal exchange of a lift of a table is a lift of the exchanged table
(`FareySet.IdealTriangulation.IsLiftOfSide.of_isFlip`), and a re-indexing of a lift is a lift of
the re-indexed table (`FareySet.IdealTriangulation.IsLiftOfSide.reindex`).

The square root fraction algebra of `lam` is then identified with the skew field of fractions of
the quantum torus of the balanced weights of `L lam`
(`FareySet.IdealTriangulation.toBalancedFraction`), the coordinate changes of the steps of a
sequence become Hiatt's coordinate changes `hiattFlipHom` and `hiattReindexHom` on the Farey set,
and these compose to the unique family of
`FareySet.IdealTriangulation.existsUnique_algEquiv_balancedFractionField`.

## Main definitions

* `FareySet.IdealTriangulation.IsLiftOfSide`: an ideal triangulation on a Farey set is a lift of
  a table of sides, with any type of faces, through a map of corners.
* `FareySet.IdealTriangulation.toBalancedFraction`: the identification of the square root
  fraction algebras of a triangulation on a Farey set and of a table of sides with the same edge
  form and the same balanced weights.

## Main results

* `FareySet.IdealTriangulation.cornerCount_eq_ncard_of_side_corner_map`,
  `FareySet.IdealTriangulation.balancedExponents_eq_of_corner_map`: a lift of a table of sides
  through a map of corners has the corner numbers and the balanced weights of the table.
* `FareySet.IdealTriangulation.edgeForm_eq_of_cornerCount`,
  `FareySet.IdealTriangulation.flipMap_eq_flipExponent_of_cornerCount`: the edge form and the
  lattice map of a diagonal exchange are those of a table of sides with the same corner numbers.
* `FareySet.IdealTriangulation.toBalancedFraction_hiattFlipHom`,
  `FareySet.IdealTriangulation.toBalancedFraction_hiattReindexHom`: the coordinate changes of a
  diagonal exchange and of a re-indexing of the surface are those of the Farey set.
* `Skein.IsHiattChange.isLiftOfSide`: the lifts follow the sequences.
* `Skein.IsHiattChange.apply_toBalancedFraction`: a coordinate change of Hiatt is the member of
  the family of coordinate changes of the Farey set.
* `Skein.IsHiattChange.eq_of_fareyModel`: there is at most one coordinate change of Hiatt between
  two ideal triangulations.
-/

namespace Surface

variable {F F' E : Type*} [DecidableEq F] [DecidableEq F']

/-- The diagonal exchange of a table of sides does not depend on the order of the two faces of
the square. -/
theorem flipSide_swap (side : F → Fin 3 → E) {f₁ f₂ : F} (k₁ k₂ : Fin 3) (hf : f₁ ≠ f₂) :
    flipSide side f₂ k₂ f₁ k₁ = flipSide side f₁ k₁ f₂ k₂ := by
  funext f k
  unfold flipSide
  rw [if_neg hf, if_neg hf.symm]
  split_ifs <;> simp_all

/-- The diagonal exchange of a table of sides commutes with a re-indexing of the faces. -/
theorem flipSide_comp_equiv (side : F → Fin 3 → E) (e : F ≃ F') (f₁ : F) (k₁ : Fin 3) (f₂ : F)
    (k₂ : Fin 3) :
    flipSide (fun g => side (e.symm g)) (e f₁) k₁ (e f₂) k₂ =
      fun g => flipSide side f₁ k₁ f₂ k₂ (e.symm g) := by
  funext g k
  obtain ⟨f, rfl⟩ := e.surjective g
  unfold flipSide
  simp only [e.injective.eq_iff, Equiv.symm_apply_apply]

end Surface

namespace FareySet

namespace IdealTriangulation

open Skein Skein.QuantumTorus

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {F : Type*} [Fintype F]

section CornerMap

omit [Fintype F] in
/-- The balanced weights of the surface under a lift. Let the ideal triangulation `T` on a Farey
set be the lift of a table of sides through a map `π` of the corners of the lifted faces onto
the corners of the triangles of the table: the first side of a lifted corner is a lift of the
edge on which the corresponding side of the triangle lies, and the next corner of a lifted face
goes to the next corner of the triangle. Then the balanced weights of `T` are the balanced
weights of the table. -/
theorem balancedExponents_eq_of_corner_map (T : IdealTriangulation G p cusp ι)
    (side : F → Fin 3 → ι) (π : C × C × C → F × Fin 3)
    (h1 : ∀ v x y : C, IsCorner T.label v x y →
      T.label s(v, x) = some (side (π (v, x, y)).1 (π (v, x, y)).2))
    (h2 : ∀ v x y : C, IsCorner T.label v x y →
      π (x, y, v) = ((π (v, x, y)).1, (π (v, x, y)).2 + 1))
    (h3 : ∀ c : F × Fin 3, ∃ v x y : C, IsCorner T.label v x y ∧ π (v, x, y) = c) :
    T.balancedExponents = Surface.balancedExponents side := by
  have hlab : ∀ v x y : C, IsCorner T.label v x y →
      T.label s(v, x) = some (side (π (v, x, y)).1 (π (v, x, y)).2) ∧
      T.label s(x, y) = some (side (π (v, x, y)).1 ((π (v, x, y)).2 + 1)) ∧
      T.label s(y, v) = some (side (π (v, x, y)).1 ((π (v, x, y)).2 + 2)) := by
    intro v x y hc
    refine ⟨h1 v x y hc, ?_, ?_⟩
    · have h := h1 x y v hc.rotate
      rwa [h2 v x y hc] at h
    · have h := h1 y v x hc.rotate.rotate
      rwa [h2 x y v hc.rotate, h2 v x y hc, Surface.fin_three_add_one_add_one] at h
  ext k
  constructor
  · intro hk f
    obtain ⟨v, x, y, hc, hπ⟩ := h3 (f, 0)
    obtain ⟨l1, l2, l3⟩ := hlab v x y hc
    rw [hπ] at l1 l2 l3
    exact hk v x y _ _ _ hc.1 l1 l2 l3
  · intro hk v x y a b c hs ha hb hc'
    have hc : IsCorner T.label v x y :=
      ⟨hs, by rw [ha]; rfl, by rw [hb]; rfl, by rw [hc']; rfl⟩
    obtain ⟨l1, l2, l3⟩ := hlab v x y hc
    rw [Option.some.inj (ha.symm.trans l1), Option.some.inj (hb.symm.trans l2),
      Option.some.inj (hc'.symm.trans l3)]
    exact (Surface.even_sum_sides_iff k (side (π (v, x, y)).1) (π (v, x, y)).2).mp (hk _)

omit [Fintype F] in
/-- The corner numbers of the surface under a lift, for a table of sides with any type of
faces. Let the ideal triangulation `T` on a Farey set be the lift of a table of sides through a
map `π` of the corners of the lifted faces onto the corners of the triangles of the table, two
corners having the same image exactly when an element of the group maps one to the other. Then
the number of corners of `T` between the edges `i` and `j` is the number of corners `(f, k)` of
the triangles with the side `k` of `f` on the edge `i` and the side `k + 2` on the edge `j`. -/
theorem cornerCount_eq_ncard_of_side_corner_map (T : IdealTriangulation G p cusp ι)
    (side : F → Fin 3 → ι) (π : C × C × C → F × Fin 3)
    (h1 : ∀ v x y : C, IsCorner T.label v x y →
      T.label s(v, x) = some (side (π (v, x, y)).1 (π (v, x, y)).2))
    (h2 : ∀ v x y : C, IsCorner T.label v x y →
      π (x, y, v) = ((π (v, x, y)).1, (π (v, x, y)).2 + 1))
    (h3 : ∀ c : F × Fin 3, ∃ v x y : C, IsCorner T.label v x y ∧ π (v, x, y) = c)
    (h4 : ∀ v x y v' x' y' : C, IsCorner T.label v x y → IsCorner T.label v' x' y' →
      (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y')))
    (i j : ι) :
    T.cornerCount i j = {c : F × Fin 3 | side c.1 c.2 = i ∧ side c.1 (c.2 + 2) = j}.ncard := by
  -- the label of the side that ends a corner
  have hlast : ∀ v x y : C, IsCorner T.label v x y →
      T.label s(v, y) = some (side (π (v, x, y)).1 ((π (v, x, y)).2 + 2)) := by
    intro v x y hc
    have h := h1 y v x hc.rotate.rotate
    rwa [h2 x y v hc.rotate, h2 v x y hc, Surface.fin_three_add_one_add_one, Sym2.eq_swap] at h
  have hcor : ∀ q : C × C × C, q ∈ T.cornerSet i j → IsCorner T.label q.1 q.2.1 q.2.2 := by
    rintro ⟨v, x, y⟩ ⟨hs, hi, hj, he⟩
    exact ⟨hs, by rw [hi]; rfl, he, by rw [Sym2.eq_swap, hj]; rfl⟩
  have hmem : ∀ q : C × C × C, q ∈ T.cornerSet i j ↔ IsCorner T.label q.1 q.2.1 q.2.2 ∧
      side (π q).1 (π q).2 = i ∧ side (π q).1 ((π q).2 + 2) = j := by
    rintro ⟨v, x, y⟩
    constructor
    · intro hq
      have hc := hcor _ hq
      obtain ⟨-, hi, hj, -⟩ := hq
      exact ⟨hc, Option.some_injective _ ((h1 v x y hc).symm.trans hi),
        Option.some_injective _ ((hlast v x y hc).symm.trans hj)⟩
    · rintro ⟨hc, hi, hj⟩
      exact ⟨hc.1, by rw [h1 v x y hc, hi], by rw [hlast v x y hc, hj], hc.2.2.1⟩
  unfold cornerCount
  refine Set.ncard_congr (fun _ hq => π hq.choose) ?_ ?_ ?_
  · intro q hq
    exact ((hmem _).mp hq.choose_spec.1).2
  · intro q q' hq hq' he
    obtain ⟨hp, hpq⟩ := hq.choose_spec
    obtain ⟨hp', hpq'⟩ := hq'.choose_spec
    obtain ⟨g, hg⟩ := (h4 _ _ _ _ _ _ (hcor _ hp) (hcor _ hp')).mp he
    rw [← hpq, ← hpq']
    exact (Quotient.sound (s := MulAction.orbitRel G (C × C × C)) ⟨g, hg⟩).symm
  · rintro c ⟨hci, hcj⟩
    obtain ⟨v, x, y, hc, rfl⟩ := h3 c
    have hp : (v, x, y) ∈ T.cornerSet i j := (hmem _).mpr ⟨hc, hci, hcj⟩
    have hq : Quotient.mk (MulAction.orbitRel G (C × C × C)) (v, x, y) ∈
        (fun q : C × C × C => Quotient.mk (MulAction.orbitRel G (C × C × C)) q) ''
          T.cornerSet i j := ⟨_, hp, rfl⟩
    refine ⟨_, hq, ?_⟩
    obtain ⟨hp', hpq'⟩ := hq.choose_spec
    obtain ⟨g, hg⟩ := Quotient.exact hpq'
    exact ((h4 _ _ _ _ _ _ hc (hcor _ hp')).mpr ⟨g, hg⟩).symm

omit [Fintype F] in
/-- The ideal triangulation `T` on a Farey set is a *lift of the table of sides* `side`: there
is a map `π` from the corners of the lifted faces onto the corners of the triangles of the
table such that the first side of a lifted corner is a lift of the edge on which the
corresponding side of the triangle lies, the next corner of a lifted face goes to the next
corner of the triangle, and two corners have the same image exactly when an element of the
group maps one to the other. -/
def IsLiftOfSide (T : IdealTriangulation G p cusp ι) (side : F → Fin 3 → ι) : Prop :=
  ∃ π : C × C × C → F × Fin 3,
    (∀ v x y : C, IsCorner T.label v x y →
      T.label s(v, x) = some (side (π (v, x, y)).1 (π (v, x, y)).2)) ∧
    (∀ v x y : C, IsCorner T.label v x y →
      π (x, y, v) = ((π (v, x, y)).1, (π (v, x, y)).2 + 1)) ∧
    (∀ c : F × Fin 3, ∃ v x y : C, IsCorner T.label v x y ∧ π (v, x, y) = c) ∧
    ∀ v x y v' x' y' : C, IsCorner T.label v x y → IsCorner T.label v' x' y' →
      (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y'))

omit [Fintype F] in
/-- A lift of a table of sides has the corner numbers of the table. -/
theorem IsLiftOfSide.cornerCount_eq {T : IdealTriangulation G p cusp ι} {side : F → Fin 3 → ι}
    (h : T.IsLiftOfSide side) (i j : ι) :
    T.cornerCount i j = {c : F × Fin 3 | side c.1 c.2 = i ∧ side c.1 (c.2 + 2) = j}.ncard := by
  obtain ⟨π, h1, h2, h3, h4⟩ := h
  exact T.cornerCount_eq_ncard_of_side_corner_map side π h1 h2 h3 h4 i j

omit [Fintype F] in
/-- A lift of a table of sides has the balanced weights of the table. -/
theorem IsLiftOfSide.balancedExponents_eq {T : IdealTriangulation G p cusp ι}
    {side : F → Fin 3 → ι} (h : T.IsLiftOfSide side) :
    T.balancedExponents = Surface.balancedExponents side := by
  obtain ⟨π, h1, h2, h3, -⟩ := h
  exact T.balancedExponents_eq_of_corner_map side π h1 h2 h3

omit [Fintype F] in
/-- Re-indexing a lift of a table of sides gives a lift of the table with the edges re-indexed,
the faces re-indexed and their sides numbered from another side. -/
theorem IsLiftOfSide.reindex {T : IdealTriangulation G p cusp ι} {side side' : F → Fin 3 → ι}
    (h : T.IsLiftOfSide side) (σ : ι ≃ ι) (τ : F ≃ F) (r : F → Fin 3)
    (hside : ∀ f k, side' (τ f) (k + r f) = σ (side f k)) :
    (T.reindex σ.symm).IsLiftOfSide side' := by
  obtain ⟨π, h1, h2, h3, h4⟩ := h
  have hcor : ∀ v x y : C, IsCorner (T.reindex σ.symm).label v x y ↔ IsCorner T.label v x y :=
    fun v x y => by
      change (_ ∧ ((T.label _).map _).isSome ∧ ((T.label _).map _).isSome ∧
        ((T.label _).map _).isSome) ↔ _
      simp only [Option.isSome_map]
      rfl
  refine ⟨fun q => (τ (π q).1, (π q).2 + r (π q).1), ?_, ?_, ?_, ?_⟩
  · intro v x y hc
    change (T.label s(v, x)).map σ.symm.symm = _
    rw [h1 v x y ((hcor v x y).mp hc), Option.map_some, hside]
    rfl
  · intro v x y hc
    simp only [h2 v x y ((hcor v x y).mp hc)]
    rw [add_right_comm]
  · rintro ⟨f', k'⟩
    obtain ⟨v, x, y, hc, hπ⟩ := h3 (τ.symm f', k' - r (τ.symm f'))
    refine ⟨v, x, y, (hcor v x y).mpr hc, ?_⟩
    simp only [hπ, Equiv.apply_symm_apply, sub_add_cancel]
  · intro v x y v' x' y' hc hc'
    rw [← h4 v x y v' x' y' ((hcor v x y).mp hc) ((hcor v' x' y').mp hc')]
    constructor
    · intro he
      have e1 : (π (v, x, y)).1 = (π (v', x', y')).1 := τ.injective (Prod.mk.inj he).1
      have e2 := (Prod.mk.inj he).2
      simp only [e1] at e2
      exact Prod.ext e1 (add_right_cancel e2)
    · intro he
      simp only [he]

omit [Fintype F] in
/-- **A diagonal exchange of a lift is a lift of the diagonal exchange.** Let `T` be a lift of
a table of sides in which every edge is a side, at most twice, and let the edge `i` be the side
`k₁` of the face `f₁` and the side `k₂` of another face `f₂`. If `T'` is obtained from `T` by
the diagonal exchange in `i`, then `T'` is a lift of the table of the diagonal exchange in the
square of `f₁` and `f₂`. -/
theorem IsLiftOfSide.of_isFlip [Finite F] [DecidableEq F] {T T' : IdealTriangulation G p cusp ι}
    {side : F → Fin 3 → ι} (h : T.IsLiftOfSide side) (hsurj : ∀ i : ι, ∃ f k, side f k = i)
    (hle : Surface.SideLeTwo side) {f₁ f₂ : F} {k₁ k₂ : Fin 3} (hf : f₁ ≠ f₂)
    (h₁₂ : side f₁ k₁ = side f₂ k₂) (hF : T.IsFlip T' (side f₁ k₁)) :
    T'.IsLiftOfSide (Surface.flipSide side f₁ k₁ f₂ k₂) := by
  classical
  have := Fintype.ofFinite F
  obtain ⟨π, h1, h2, h3, h4⟩ := h
  obtain ⟨e⟩ : Nonempty (F ≃ Fin (Fintype.card F)) := ⟨Fintype.equivFin F⟩
  have hsurj₀ : ∀ i : ι, ∃ g k, side (e.symm g) k = i := fun i => by
    obtain ⟨f, k, hfk⟩ := hsurj i
    exact ⟨e f, k, by rw [Equiv.symm_apply_apply, hfk]⟩
  have hle₀ : Surface.SideLeTwo fun g => side (e.symm g) := by
    intro a b c hab hbc
    have key : ∀ u w : Fin (Fintype.card F) × Fin 3,
        ((e.symm u.1, u.2) : F × Fin 3) = (e.symm w.1, w.2) → u = w := fun u w huw =>
      Prod.ext (e.symm.injective (Prod.mk.inj huw).1) (Prod.mk.inj huw).2
    exact (hle (e.symm a.1, a.2) (e.symm b.1, b.2) (e.symm c.1, c.2) hab hbc).imp (key a b)
      (Or.imp (key b c) (key a c))
  obtain ⟨T₀', π', g₁, g₂, j₁, j₂, hg, hgi, hex, c1, c2, c3, c4⟩ := hF.exists_corner_map
    (Surface.IdealTriangulation.ofSide (fun g => side (e.symm g)) hsurj₀ hle₀)
    (fun q => (e (π q).1, (π q).2))
    (fun v x y hc => by
      rw [h1 v x y hc]
      change _ = some (side (e.symm (e _)) _)
      rw [Equiv.symm_apply_apply])
    (fun v x y hc => by simp only [h2 v x y hc])
    (fun q => by
      obtain ⟨v, x, y, hc, hπ⟩ := h3 (e.symm q.1, q.2)
      exact ⟨v, x, y, hc, by simp only [hπ, Equiv.apply_symm_apply]⟩)
    (fun v x y v' x' y' hc hc' => by
      rw [← h4 v x y v' x' y' hc hc']
      constructor
      · intro he
        exact Prod.ext (e.injective (Prod.mk.inj he).1) (Prod.mk.inj he).2
      · intro he
        simp only [he])
  have hgi' : side (e.symm g₁) j₁ = side f₁ k₁ := hgi
  have hgi₂ : side (e.symm g₂) j₂ = side f₁ k₁ := hex.2.1.symm.trans hgi
  have hside' : T₀'.side = fun g => Surface.flipSide side f₁ k₁ f₂ k₂ (e.symm g) := by
    have hs : T₀'.side = Surface.flipSide (fun g => side (e.symm g)) g₁ j₁ g₂ j₂ := hex.2.2.1
    have hplace : ∀ (g : Fin (Fintype.card F)) (j : Fin 3), side (e.symm g) j = side f₁ k₁ →
        (g = e f₁ ∧ j = k₁) ∨ (g = e f₂ ∧ j = k₂) := by
      intro g j hgj
      rcases hle (e.symm g, j) (f₁, k₁) (f₂, k₂) hgj h₁₂ with h | h | h
      · exact Or.inl ⟨(Equiv.symm_apply_eq e).mp (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
      · exact absurd (Prod.mk.inj h).1 hf
      · exact Or.inr ⟨(Equiv.symm_apply_eq e).mp (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
    rcases hplace g₁ j₁ hgi' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hplace g₂ j₂ hgi₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hg
    · rw [hs, Surface.flipSide_comp_equiv]
    · rw [hs, Surface.flipSide_comp_equiv, Surface.flipSide_swap side _ _ hf]
    · exact absurd rfl hg
  refine ⟨fun q => (e.symm (π' q).1, (π' q).2), ?_, ?_, ?_, ?_⟩
  · intro v x y hc
    rw [c1 v x y hc, hside']
  · intro v x y hc
    simp only [c2 v x y hc]
  · intro q
    obtain ⟨v, x, y, hc, hπ⟩ := c3 (e q.1, q.2)
    exact ⟨v, x, y, hc, by simp only [hπ, Equiv.symm_apply_apply]⟩
  · intro v x y v' x' y' hc hc'
    rw [← c4 v x y v' x' y' hc hc']
    constructor
    · intro he
      exact Prod.ext (e.symm.injective (Prod.mk.inj he).1) (Prod.mk.inj he).2
    · intro he
      simp only [he]

end CornerMap

section Lattice

variable [Fintype ι] [DecidableEq ι] (T : IdealTriangulation G p cusp ι) (side : F → Fin 3 → ι)

omit [DecidableEq ι] in
/-- If the corner numbers of a triangulation `T` on a Farey set count the corners of a table of
sides, the edge form of `T` is the edge form of the table. -/
theorem edgeForm_eq_of_cornerCount
    (hcc : ∀ i j, T.cornerCount i j =
      {c : F × Fin 3 | side c.1 c.2 = i ∧ side c.1 (c.2 + 2) = j}.ncard) :
    T.edgeForm = Surface.edgeForm side := by
  classical
  have hs : ∀ (i : ι) (a : ℤ), (Pi.single i a : ι → ℤ) = a • Pi.single i 1 := by
    intro i a
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  refine AddMonoidHom.functions_ext _ _ _ fun i a =>
    AddMonoidHom.functions_ext _ _ _ fun j b => ?_
  rw [hs i a, hs j b, map_zsmul, map_zsmul, map_zsmul, map_zsmul, AddMonoidHom.smul_apply,
    AddMonoidHom.smul_apply, T.edgeForm_single_single, adjacency, hcc, hcc,
    Surface.edgeForm_single_eq_ncard_sub]

omit [Fintype F] in
/-- If the corner numbers of a triangulation `T` on a Farey set count the corners of a table of
sides, and the edge `i = side f₁ k₁ = side f₂ k₂` is a side at these two places only, the lattice
map of the diagonal exchange of `T` in `i` is the exponent map of the diagonal exchange of the
table in the square of the faces `f₁` and `f₂`. -/
theorem flipMap_eq_flipExponent_of_cornerCount [Finite F]
    (hcc : ∀ i j, T.cornerCount i j =
      {c : F × Fin 3 | side c.1 c.2 = i ∧ side c.1 (c.2 + 2) = j}.ncard)
    {f₁ f₂ : F} {k₁ k₂ : Fin 3} (hf : f₁ ≠ f₂) (h₁₂ : side f₁ k₁ = side f₂ k₂)
    (hi : ∀ f k, side f k = side f₁ k₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂)) (x : ι → ℤ) :
    T.flipMap (side f₁ k₁) x = Surface.flipExponent side f₁ k₁ f₂ k₂ x := by
  classical
  have := Fintype.ofFinite F
  have key : ∀ h : ι, ((T.cornerCount (side f₁ k₁) h : ℕ) : ℤ) =
      ∑ c : F × Fin 3,
        if side c.1 c.2 = side f₁ k₁ ∧ side c.1 (c.2 + 2) = h then (1 : ℤ) else 0 := by
    intro h
    rw [hcc, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.natCast_card_filter]
  have hsum : ∑ h, ((T.cornerCount (side f₁ k₁) h : ℕ) : ℤ) * x h =
      x (side f₁ (k₁ + 2)) + x (side f₂ (k₂ + 2)) := by
    have h1 : ∑ h, ((T.cornerCount (side f₁ k₁) h : ℕ) : ℤ) * x h =
        ∑ c : F × Fin 3, if side c.1 c.2 = side f₁ k₁ then x (side c.1 (c.2 + 2)) else 0 := by
      simp only [key, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : side c.1 c.2 = side f₁ k₁
      · simp [hc]
      · simp [hc]
    rw [h1, Finset.sum_eq_add (f₁, k₁) (f₂, k₂) (fun h => hf (congrArg Prod.fst h))]
    · rw [if_pos rfl, if_pos h₁₂.symm]
    · rintro ⟨f, k⟩ - ⟨n1, n2⟩
      refine if_neg fun hc => ?_
      rcases hi f k hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact n1 rfl
      · exact n2 rfl
    · intro h
      exact absurd (Finset.mem_univ _) h
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [T.flipMap_apply, hsum, Surface.flipExponent_eq_add_smul]

variable {T side}

omit [DecidableEq ι] in
/-- A lift of a table of sides has the edge form of the table. -/
theorem IsLiftOfSide.edgeForm_eq (h : T.IsLiftOfSide side) :
    T.edgeForm = Surface.edgeForm side :=
  T.edgeForm_eq_of_cornerCount side h.cornerCount_eq

end Lattice

section Algebra

variable [Fintype ι] {R : Type*} [CommRing R] [IsDomain R] (ω : Rˣ)
  (T : IdealTriangulation G p cusp ι) (side : F → Fin 3 → ι)

/-- When a triangulation `T` on a Farey set and a table of sides have the same edge form and the
same balanced weights, the identity of the balanced weights carries the restricted edge form of
`T` to that of the table. -/
theorem balancedForm_addSubgroupCongr (hform : T.edgeForm = Surface.edgeForm side)
    (hbal : T.balancedExponents = Surface.balancedExponents side) (a b : T.balancedExponents) :
    ChekhovFock.balancedForm side (AddEquiv.addSubgroupCongr hbal a)
      (AddEquiv.addSubgroupCongr hbal b) = T.balancedForm a b :=
  (DFunLike.congr_fun (DFunLike.congr_fun hform (a : ι → ℤ)) (b : ι → ℤ)).symm

/-- The identification of the square root fraction algebra of a triangulation `T` on a Farey
set, the skew field of fractions of the quantum torus of its balanced weights, with the square
root fraction algebra of a table of sides that has the same edge form and the same balanced
weights: the generator of a balanced weight goes to the image of the monomial with that
exponent. -/
noncomputable def toBalancedFraction (hform : T.edgeForm = Surface.edgeForm side)
    (hbal : T.balancedExponents = Surface.balancedExponents side) :
    FractionField R ω T.balancedForm ≃ₐ[R] ChekhovFock.balancedFraction ω side :=
  (FractionField.monomialEquiv (AddEquiv.addSubgroupCongr hbal)
    (T.balancedForm_addSubgroupCongr side hform hbal)).trans
    (ChekhovFock.balancedFractionEquiv ω side)

/-- The identification with the square root fraction algebra of a table of sides sends the
generator of a balanced weight to the image of the monomial with that exponent. -/
theorem coe_toBalancedFraction_e (hform : T.edgeForm = Surface.edgeForm side)
    (hbal : T.balancedExponents = Surface.balancedExponents side) (x : T.balancedExponents) :
    (toBalancedFraction ω T side hform hbal
        (toFractionField ω T.balancedForm (e ω T.balancedForm x)) :
      FractionField R ω (Surface.edgeForm side)) =
      toFractionField ω (Surface.edgeForm side) (ChekhovFock.monomial ω side (x : ι → ℤ)) := by
  rw [toBalancedFraction, AlgEquiv.trans_apply, FractionField.monomialEquiv_e,
    ChekhovFock.coe_balancedFractionEquiv_e]
  rfl

/-- The identification with the square root fraction algebra of a table of sides, as a
homomorphism into the skew field of fractions of the Chekhov–Fock algebra of the table. -/
noncomputable def toFractionFieldHom (hform : T.edgeForm = Surface.edgeForm side)
    (hbal : T.balancedExponents = Surface.balancedExponents side) :
    FractionField R ω T.balancedForm →ₐ[R] FractionField R ω (Surface.edgeForm side) :=
  (ChekhovFock.balancedFraction ω side).val.comp
    (toBalancedFraction ω T side hform hbal : FractionField R ω T.balancedForm →ₐ[R]
      ChekhovFock.balancedFraction ω side)

/-- The homomorphism into the skew field of fractions of the Chekhov–Fock algebra is the
identification with the square root fraction algebra followed by the inclusion. -/
theorem toFractionFieldHom_apply (hform : T.edgeForm = Surface.edgeForm side)
    (hbal : T.balancedExponents = Surface.balancedExponents side)
    (y : FractionField R ω T.balancedForm) :
    toFractionFieldHom ω T side hform hbal y =
      (toBalancedFraction ω T side hform hbal y : FractionField R ω (Surface.edgeForm side)) :=
  rfl

/-- The homomorphism into the skew field of fractions of the Chekhov–Fock algebra sends the
generator of a balanced weight to the image of the monomial with that exponent. -/
theorem toFractionFieldHom_e (hform : T.edgeForm = Surface.edgeForm side)
    (hbal : T.balancedExponents = Surface.balancedExponents side) (x : T.balancedExponents) :
    toFractionFieldHom ω T side hform hbal
        (toFractionField ω T.balancedForm (e ω T.balancedForm x)) =
      toFractionField ω (Surface.edgeForm side) (ChekhovFock.monomial ω side (x : ι → ℤ)) :=
  coe_toBalancedFraction_e ω T side hform hbal x

variable {T side} [DecidableEq ι] [DecidableEq F] [IsFareyAction G C]
  {T' : IdealTriangulation G p cusp ι} {side' : F → Fin 3 → ι}

/-- **Hiatt's coordinate change of a diagonal exchange, read on a Farey model.** Let the
triangulations `T`, `T'` on a Farey set have the edge forms and the balanced weights of the
tables of sides `side`, `side'`, let `T'` be obtained from `T` by the diagonal exchange in the
edge `i = side f₁ k₁`, which is a side at two places only, and let the lattice map of the
exchange be the exponent map of the exchange of the table. Then an isomorphism `θ` with the
values of Hiatt's coordinate change for the tables corresponds, through the identifications of
the square root fraction algebras, to Hiatt's coordinate change of the exchange of `T`. -/
theorem toBalancedFraction_hiattFlipHom (hform : T.edgeForm = Surface.edgeForm side)
    (hbal : T.balancedExponents = Surface.balancedExponents side)
    (hform' : T'.edgeForm = Surface.edgeForm side')
    (hbal' : T'.balancedExponents = Surface.balancedExponents side') {f₁ f₂ : F}
    {k₁ k₂ : Fin 3}
    (hi : ∀ f k, side f k = side f₁ k₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂))
    (hM : ∀ x, T.flipMap (side f₁ k₁) x = Surface.flipExponent side f₁ k₁ f₂ k₂ x)
    (hF : T.IsFlip T' (side f₁ k₁))
    {θ : ChekhovFock.balancedFraction ω side' ≃ₐ[R] ChekhovFock.balancedFraction ω side}
    (hθ : ChekhovFock.IsHiattFlip ω side side' f₁ k₁ f₂ k₂ θ)
    (y : FractionField R ω T'.balancedForm) :
    θ (toBalancedFraction ω T' side' hform' hbal' y) =
      toBalancedFraction ω T side hform hbal (hiattFlipHom ω hF y) := by
  obtain ⟨hf, h₁₂, -, hval⟩ := hθ
  obtain ⟨ha, hb, hc, hd, -⟩ := Surface.side_ne_diag_of_only side f₁ k₁ f₂ k₂ hf hi
  have key : (θ : ChekhovFock.balancedFraction ω side' →ₐ[R]
        ChekhovFock.balancedFraction ω side).comp
      (toBalancedFraction ω T' side' hform' hbal' : FractionField R ω T'.balancedForm →ₐ[R]
        ChekhovFock.balancedFraction ω side') =
      (toBalancedFraction ω T side hform hbal : FractionField R ω T.balancedForm →ₐ[R]
        ChekhovFock.balancedFraction ω side).comp (hiattFlipHom ω hF) := by
    refine FractionField.algHom_ext_e fun x => Subtype.ext ?_
    have hx : (x : ι → ℤ) ∈ Surface.balancedExponents side' := hbal' ▸ x.2
    have h1 := hval _ hx _ (coe_toBalancedFraction_e ω T' side' hform' hbal' x)
    have h2 : ((toBalancedFraction ω T side hform hbal
        (hiattFlipHom ω hF (toFractionField ω T'.balancedForm (e ω T'.balancedForm x))) :
          ChekhovFock.balancedFraction ω side) : FractionField R ω (Surface.edgeForm side)) =
        dilogRatio (ω ^ 4)
            (toFractionField ω (Surface.edgeForm side)
              (ChekhovFock.monomial ω side (2 • Pi.single (side f₁ k₁) 1)))
            (hF.flipShift (hF.balancedFlipMap x)) *
          toFractionField ω (Surface.edgeForm side)
            (ChekhovFock.monomial ω side (T.flipMap (side f₁ k₁) (x : ι → ℤ))) := by
      rw [← toFractionFieldHom_apply, hiattFlipHom_toFractionField_e, map_mul,
        DilogTwist.map_ratio, toFractionFieldHom_e, toFractionFieldHom_e]
      rfl
    have h3 : hF.flipShift (hF.balancedFlipMap x) =
        ((x : ι → ℤ) (side f₁ (k₁ + 1)) - (x : ι → ℤ) (side f₁ (k₁ + 2)) +
          (x : ι → ℤ) (side f₂ (k₂ + 1)) - (x : ι → ℤ) (side f₂ (k₂ + 2))) / 2 := by
      change T.edgeForm (T.flipMap (side f₁ k₁) (x : ι → ℤ)) (Pi.single (side f₁ k₁) 1) / 2 = _
      rw [hform, hM, Surface.edgeForm_single_diag side f₁ k₁ f₂ k₂ hf h₁₂ hi,
        Surface.flipExponent_apply_of_ne _ _ _ _ _ _ ha,
        Surface.flipExponent_apply_of_ne _ _ _ _ _ _ hb,
        Surface.flipExponent_apply_of_ne _ _ _ _ _ _ hc,
        Surface.flipExponent_apply_of_ne _ _ _ _ _ _ hd]
    change (θ (toBalancedFraction ω T' side' hform' hbal'
      (toFractionField ω T'.balancedForm (e ω T'.balancedForm x))) :
        FractionField R ω (Surface.edgeForm side)) = _
    rw [h1]
    refine Eq.trans ?_ h2.symm
    rw [h3, hM, Surface.flipExponent_apply]
    exact congrArg (· * _) (dilogRatio_eq_prod _ _ _).symm
  exact DFunLike.congr_fun key y

omit [DecidableEq ι] [DecidableEq F] [IsFareyAction G C] in
/-- **Hiatt's coordinate change of a re-indexing, read on a Farey model.** Let the
triangulations `T`, `T'` on a Farey set have the edge forms and the balanced weights of the
tables of sides `side`, `side'`, and let `T'` be the re-indexing of `T` by the permutation `α`.
Then an isomorphism `θ` that sends the monomial of `side'` with a balanced exponent `k` to the
monomial of `side` with exponent `k ∘ α.symm` corresponds, through the identifications of the
square root fraction algebras, to Hiatt's coordinate change of the re-indexing of `T`. -/
theorem toBalancedFraction_hiattReindexHom (hform : T.edgeForm = Surface.edgeForm side)
    (hbal : T.balancedExponents = Surface.balancedExponents side)
    (hform' : T'.edgeForm = Surface.edgeForm side')
    (hbal' : T'.balancedExponents = Surface.balancedExponents side') (α : Equiv.Perm ι)
    (h : T' = T.reindex α)
    {θ : ChekhovFock.balancedFraction ω side' ≃ₐ[R] ChekhovFock.balancedFraction ω side}
    (hθ : ∀ k ∈ Surface.balancedExponents side', ∀ x : ChekhovFock.balancedFraction ω side',
      (x : FractionField R ω (Surface.edgeForm side')) =
          toFractionField ω (Surface.edgeForm side') (ChekhovFock.monomial ω side' k) →
        (θ x : FractionField R ω (Surface.edgeForm side)) =
          toFractionField ω (Surface.edgeForm side) (ChekhovFock.monomial ω side (k ∘ α.symm)))
    (y : FractionField R ω T'.balancedForm) :
    θ (toBalancedFraction ω T' side' hform' hbal' y) =
      toBalancedFraction ω T side hform hbal (hiattReindexHom ω T T' α h y) := by
  have key : (θ : ChekhovFock.balancedFraction ω side' →ₐ[R]
        ChekhovFock.balancedFraction ω side).comp
      (toBalancedFraction ω T' side' hform' hbal' : FractionField R ω T'.balancedForm →ₐ[R]
        ChekhovFock.balancedFraction ω side') =
      (toBalancedFraction ω T side hform hbal : FractionField R ω T.balancedForm →ₐ[R]
        ChekhovFock.balancedFraction ω side).comp (hiattReindexHom ω T T' α h) := by
    refine FractionField.algHom_ext_e fun x => Subtype.ext ?_
    have hx : (x : ι → ℤ) ∈ Surface.balancedExponents side' := hbal' ▸ x.2
    have h1 := hθ _ hx _ (coe_toBalancedFraction_e ω T' side' hform' hbal' x)
    have h2 : ((toBalancedFraction ω T side hform hbal
        (hiattReindexHom ω T T' α h (toFractionField ω T'.balancedForm (e ω T'.balancedForm x))) :
          ChekhovFock.balancedFraction ω side) : FractionField R ω (Surface.edgeForm side)) =
        toFractionField ω (Surface.edgeForm side)
          (ChekhovFock.monomial ω side ((x : ι → ℤ) ∘ α.symm)) := by
      rw [isMonomial_hiattReindexHom ω T T' α h x, coe_toBalancedFraction_e]
      rfl
    exact h1.trans h2.symm
  exact DFunLike.congr_fun key y

end Algebra

end IdealTriangulation

end FareySet

namespace Skein

open QuantumTorus FareySet FareySet.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] [DecidableEq F]
  [DecidableEq E] {R : Type*} [CommRing R] [IsDomain R] {ω : Rˣ}
  {S' : Type*} [TopologicalSpace S'] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E' : Type*} [TopologicalSpace E'] [MulAction G E'] [SimplyConnectedSpace E']
  {p : E' → S'} {cusp : C → Filter E'}

/-- **A Farey model follows the sequences of Hiatt's coordinate changes.** Let `L` send the
ideal triangulations of a space `S` in a class `D`, with faces and edges indexed by `F` and `E`,
to ideal triangulations on a Farey set, in such a way that a diagonal exchange of two different
faces stays in the class and goes to a diagonal exchange, and an isotopy with a re-indexing
stays in the class and goes to a re-indexing. If `lam` is in the class and `L lam` is a lift of
the table of sides of `lam`, then every ideal triangulation `lam'` joined to `lam` by a
coordinate change of Hiatt is in the class, and `L lam'` is a lift of the table of sides of
`lam'`. -/
theorem IsHiattChange.isLiftOfSide (D : Surface.IdealTriangulation S F E → Prop)
    (L : Surface.IdealTriangulation S F E → FareySet.IdealTriangulation G p cusp E)
    (hflip : ∀ (lam lam' : Surface.IdealTriangulation S F E) (f₁ : F) (k₁ : Fin 3) (f₂ : F)
      (k₂ : Fin 3), D lam → f₁ ≠ f₂ → lam.IsDiagonalExchange lam' f₁ k₁ f₂ k₂ →
        D lam' ∧ (L lam).IsFlip (L lam') (lam.side f₁ k₁))
    (hiso : ∀ (lam lam' : Surface.IdealTriangulation S F E) (σ : E ≃ E) (τ : F ≃ F)
      (r : F → Fin 3), D lam → lam.IsIsotopic lam' σ →
        (∀ f k, lam'.side (τ f) (k + r f) = σ (lam.side f k)) →
        D lam' ∧ L lam' = (L lam).reindex σ.symm)
    {lam lam' : Surface.IdealTriangulation S F E}
    {θ : ChekhovFock.balancedFraction ω lam'.side ≃ₐ[R] ChekhovFock.balancedFraction ω lam.side}
    (h : IsHiattChange ω lam lam' θ) (hD : D lam) (hl : (L lam).IsLiftOfSide lam.side) :
    D lam' ∧ (L lam').IsLiftOfSide lam'.side := by
  induction h with
  | exchange T T' f₁ k₁ f₂ k₂ θ hex hθ =>
    obtain ⟨hD', hF⟩ := hflip T T' f₁ k₁ f₂ k₂ hD hθ.1 hex
    refine ⟨hD', ?_⟩
    rw [hθ.2.2.1]
    exact hl.of_isFlip T.side_surjective T.side_le_two hθ.1 hθ.2.1 hF
  | reindex T T' σ τ r θ hiso' hside _ =>
    obtain ⟨hD', hL⟩ := hiso T T' σ τ r hD hiso' hside
    exact ⟨hD', hL ▸ hl.reindex σ τ r hside⟩
  | trans T T' T'' θ θ' _ _ ih ih' =>
    obtain ⟨hD', hl'⟩ := ih hD hl
    exact ih' hD' hl'

variable [IsFareyAction G C]

/-- **Hiatt's coordinate changes of a surface, read on a Farey model.** Let `L` send the ideal
triangulations of a space `S` in a class `D` to ideal triangulations on a Farey set, diagonal
exchanges of two different faces going to diagonal exchanges and isotopies with re-indexing to
re-indexings, as in `Skein.IsHiattChange.isLiftOfSide`, and let `L lam` be a lift of the table
of sides of `lam`. Let `Φ` be a family of isomorphisms between the square root fraction algebras
of the triangulations on the Farey set that is compatible with composition and is Hiatt's
coordinate change on the diagonal exchanges and on the re-indexings. Then every coordinate
change of Hiatt `θ` from `lam'` to `lam` corresponds to `Φ (L lam) (L lam')` through the
identifications of the square root fraction algebras. -/
theorem IsHiattChange.apply_toBalancedFraction [Fintype E]
    (D : Surface.IdealTriangulation S F E → Prop)
    (L : Surface.IdealTriangulation S F E → FareySet.IdealTriangulation G p cusp E)
    (hflip : ∀ (lam lam' : Surface.IdealTriangulation S F E) (f₁ : F) (k₁ : Fin 3) (f₂ : F)
      (k₂ : Fin 3), D lam → f₁ ≠ f₂ → lam.IsDiagonalExchange lam' f₁ k₁ f₂ k₂ →
        D lam' ∧ (L lam).IsFlip (L lam') (lam.side f₁ k₁))
    (hiso : ∀ (lam lam' : Surface.IdealTriangulation S F E) (σ : E ≃ E) (τ : F ≃ F)
      (r : F → Fin 3), D lam → lam.IsIsotopic lam' σ →
        (∀ f k, lam'.side (τ f) (k + r f) = σ (lam.side f k)) →
        D lam' ∧ L lam' = (L lam).reindex σ.symm)
    (Φ : ∀ T T' : FareySet.IdealTriangulation G p cusp E,
      FractionField R ω T'.balancedForm ≃ₐ[R] FractionField R ω T.balancedForm)
    (hΦ₁ : ∀ (T T' T'' : FareySet.IdealTriangulation G p cusp E)
      (x : FractionField R ω T''.balancedForm), Φ T T' (Φ T' T'' x) = Φ T T'' x)
    (hΦ₂ : ∀ (T T' : FareySet.IdealTriangulation G p cusp E) (i : E) (h : T.IsFlip T' i)
      (x : FractionField R ω T'.balancedForm), Φ T T' x = hiattFlipHom ω h x)
    (hΦ₃ : ∀ (T T' : FareySet.IdealTriangulation G p cusp E) (α : Equiv.Perm E)
      (h : T' = T.reindex α) (x : FractionField R ω T'.balancedForm),
      Φ T T' x = hiattReindexHom ω T T' α h x)
    {lam lam' : Surface.IdealTriangulation S F E}
    {θ : ChekhovFock.balancedFraction ω lam'.side ≃ₐ[R] ChekhovFock.balancedFraction ω lam.side}
    (h : IsHiattChange ω lam lam' θ) (hD : D lam) (hl : (L lam).IsLiftOfSide lam.side)
    (hl' : (L lam').IsLiftOfSide lam'.side) (y : FractionField R ω (L lam').balancedForm) :
    θ (toBalancedFraction ω (L lam') lam'.side hl'.edgeForm_eq hl'.balancedExponents_eq y) =
      toBalancedFraction ω (L lam) lam.side hl.edgeForm_eq hl.balancedExponents_eq
        (Φ (L lam) (L lam') y) := by
  induction h with
  | exchange T T' f₁ k₁ f₂ k₂ θ hex hθ =>
    have hf : f₁ ≠ f₂ := hθ.1
    have h₁₂ : T.side f₁ k₁ = T.side f₂ k₂ := hθ.2.1
    have hi : ∀ f k, T.side f k = T.side f₁ k₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂) := by
      intro f k hfk
      rcases T.side_le_two (f, k) (f₁, k₁) (f₂, k₂) hfk h₁₂ with h | h | h
      · exact Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      · exact absurd (congrArg Prod.fst h) hf
      · exact Or.inr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    have hF := (hflip T T' f₁ k₁ f₂ k₂ hD hf hex).2
    rw [hΦ₂ _ _ _ hF]
    exact toBalancedFraction_hiattFlipHom ω _ _ _ _ hi
      ((L T).flipMap_eq_flipExponent_of_cornerCount T.side hl.cornerCount_eq hf h₁₂ hi) hF hθ y
  | reindex T T' σ τ r θ hiso' hside hθ =>
    have hL := (hiso T T' σ τ r hD hiso' hside).2
    rw [hΦ₃ _ _ σ.symm hL]
    exact toBalancedFraction_hiattReindexHom ω _ _ _ _ σ.symm hL hθ y
  | trans T T' T'' θ θ' h₁ _ ih ih' =>
    obtain ⟨hD', hlm⟩ := h₁.isLiftOfSide D L hflip hiso hD hl
    rw [AlgEquiv.trans_apply, ih' hD' hlm hl', ih hD hl hlm, hΦ₁]

/-- **Chain independence of Hiatt's coordinate changes, on a Farey model.** Let `L` send the
ideal triangulations of a space `S` in a class `D`, with faces and edges indexed by `F` and `E`,
to ideal triangulations on a Farey set, in such a way that a diagonal exchange of two different
faces stays in the class and goes to a diagonal exchange, and an isotopy with a re-indexing
stays in the class and goes to a re-indexing. Let `lam` be in the class, with `L lam` a lift of
the table of sides of `lam`. Then there is at most one coordinate change of Hiatt from an ideal
triangulation `lam'` of `S` to `lam`: the composition of the coordinate changes along a sequence
of diagonal exchanges and re-indexings depends only on the two ends of the sequence. -/
theorem IsHiattChange.eq_of_fareyModel (D : Surface.IdealTriangulation S F E → Prop)
    (L : Surface.IdealTriangulation S F E → FareySet.IdealTriangulation G p cusp E)
    (hflip : ∀ (lam lam' : Surface.IdealTriangulation S F E) (f₁ : F) (k₁ : Fin 3) (f₂ : F)
      (k₂ : Fin 3), D lam → f₁ ≠ f₂ → lam.IsDiagonalExchange lam' f₁ k₁ f₂ k₂ →
        D lam' ∧ (L lam).IsFlip (L lam') (lam.side f₁ k₁))
    (hiso : ∀ (lam lam' : Surface.IdealTriangulation S F E) (σ : E ≃ E) (τ : F ≃ F)
      (r : F → Fin 3), D lam → lam.IsIsotopic lam' σ →
        (∀ f k, lam'.side (τ f) (k + r f) = σ (lam.side f k)) →
        D lam' ∧ L lam' = (L lam).reindex σ.symm)
    {lam lam' : Surface.IdealTriangulation S F E} (hD : D lam)
    (hl : (L lam).IsLiftOfSide lam.side)
    {θ θ' : ChekhovFock.balancedFraction ω lam'.side ≃ₐ[R]
      ChekhovFock.balancedFraction ω lam.side}
    (h : IsHiattChange ω lam lam' θ) (h' : IsHiattChange ω lam lam' θ') : θ = θ' := by
  have : Finite E := Finite.of_surjective (fun c : F × Fin 3 => lam.side c.1 c.2) fun e => by
    obtain ⟨f, k, hfk⟩ := lam.side_surjective e
    exact ⟨(f, k), hfk⟩
  let _ : Fintype E := Fintype.ofFinite E
  obtain ⟨Φ, ⟨hΦ₁, hΦ₂, hΦ₃⟩, -⟩ := existsUnique_algEquiv_balancedFractionField (G := G)
    (p := p) (cusp := cusp) (ι := E) (R := R) ω
  have hl' := (h.isLiftOfSide D L hflip hiso hD hl).2
  refine AlgEquiv.ext fun z => ?_
  obtain ⟨y, rfl⟩ := (toBalancedFraction ω (L lam') lam'.side hl'.edgeForm_eq
    hl'.balancedExponents_eq).surjective z
  rw [h.apply_toBalancedFraction D L hflip hiso Φ hΦ₁ hΦ₂ hΦ₃ hD hl hl',
    h'.apply_toBalancedFraction D L hflip hiso Φ hΦ₁ hΦ₂ hΦ₃ hD hl hl']

end Skein
