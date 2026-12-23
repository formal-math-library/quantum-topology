import Canon.Other.Proofs.Lemmas.Knot.Flyping.Realisation.Faces
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Realisation.RouteSteps

/-!
# The edges of the surfaces of a layout

Each edge of the surfaces over a layout is a vertical segment at a crossing, lies over a drawn
side, or is inside one face and in two triangles. The drawn sides are the steps of the routes
from the over slots; each lies in one triangle of the white and one of the black face beside it.

## Main definitions

* `Canon.UnorientedDiagram.Layout.sideEdge`: the edge over a side of the lattice.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.edge_trichotomy`: the three kinds of edges.
* `Canon.UnorientedDiagram.Layout.IsValid.filter_axisEdge`,
  `Canon.UnorientedDiagram.Layout.IsValid.filter_sideEdge_region`: the triangles of one face at a
  vertical segment and at a drawn side.
-/

noncomputable section

namespace Canon.UnorientedDiagram.Layout

open Finset TriangleSurface Canon.Flyping

variable {D : UnorientedDiagram} (P : D.Layout)

/-- The edge over a side of the lattice. -/
def sideEdge (v : ℤ × ℤ) (d : Fin 4) : Finset (Spot D) :=
  {P.spotAt v d, P.spotAt (v + axisVector d) (d + 2)}

/-- The four unit vectors differ. -/
theorem axisVector_injective : Function.Injective axisVector := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [axisVector] at h ⊢

variable {P}

/-- A side seen from its other end has the same edge. -/
theorem sideEdge_add (v : ℤ × ℤ) (d : Fin 4) :
    P.sideEdge (v + axisVector d) (d + 2) = P.sideEdge v d := by
  rw [sideEdge, sideEdge, axisVector_add_two, add_neg_cancel_right,
    show d + 2 + 2 = d by omega, Finset.pair_comm]

/-- The edge over a side determines the side up to its direction. -/
theorem eq_or_eq_of_sideEdge_eq {v w : ℤ × ℤ} {d e : Fin 4}
    (h : P.sideEdge v d = P.sideEdge w e) :
    (w = v ∧ e = d) ∨ (w = v + axisVector d ∧ e = d + 2) := by
  have hz : axisVector d ≠ 0 := by fin_cases d <;> simp [axisVector, Prod.ext_iff]
  have g := congrArg (Finset.image P.spotFoot) h
  simp only [sideEdge, image_insert, image_singleton, spotFoot_spotAt] at g
  have hw : w ∈ ({v, v + axisVector d} : Finset (ℤ × ℤ)) := g ▸ by simp
  have hw' : w + axisVector e ∈ ({v, v + axisVector d} : Finset (ℤ × ℤ)) := g ▸ by simp
  have hne : w + axisVector e ≠ w := fun q => by
    fin_cases e <;> simp [axisVector, Prod.ext_iff] at q
  simp only [mem_insert, mem_singleton] at hw hw'
  rcases hw with rfl | rfl <;> rcases hw' with q | q
  · exact absurd q hne
  · exact .inl ⟨rfl, axisVector_injective (add_left_cancel q)⟩
  · refine .inr ⟨rfl, axisVector_injective ?_⟩
    rw [axisVector_add_two, eq_neg_iff_add_eq_zero, ← sub_eq_zero.2 q]
    abel
  · exact absurd q hne

/-- The triangle on a side, by the near end of the side. -/
theorem sideTriangle_squareAt (v : ℤ × ℤ) (d : Fin 4) :
    P.sideTriangle (squareAt v d, d) = insert (hub D (squareAt v d)) (P.sideEdge v d) := by
  simp [sideTriangle, sideEdge, cornerPoint_squareAt, cornerPoint_add_one]

/-- The other square at a side of a cell has a cell on that side too. -/
theorem mem_cells_back {v : ℤ × ℤ} {d : Fin 4} (h : (squareAt v d, d) ∈ cells D) :
    (squareAt v (d - 1), d + 2) ∈ cells D := by
  rw [mem_cells, cornerPoint_squareAt] at h
  rw [mem_cells, ← (squareAt_add v d).2, cornerPoint_squareAt,
    show d + 2 - 1 = d + 1 by omega, (squareAt_add v d).1, (squareAt_add v d).2]
  exact h.symm

/-- The two squares at a side differ. -/
theorem squareAt_sub_one_ne (v : ℤ × ℤ) (d : Fin 4) : squareAt v (d - 1) ≠ squareAt v d := by
  fin_cases d <;> simp [squareAt, Prod.ext_iff]

/-- The triangle of a cell is one over the region of its square. -/
theorem sideTriangle_mem {a : (ℤ × ℤ) × Fin 4} (ha : a ∈ cells D) :
    P.sideTriangle a ∈ P.regionTriangles a.1 := by
  classical
  exact mem_union_left _ (mem_image_of_mem _ (mem_filter.2 ⟨ha, .refl _⟩))

/-- A vertical triangle is one over the region of its quadrant. -/
theorem wallTriangle_mem (k : Fin D.numCrossings × Fin 4) :
    P.wallTriangle k ∈ P.regionTriangles (squareAt (P.crossingPoint k.1) k.2) := by
  classical
  exact mem_union_right _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, .refl _⟩))

/-- The triangles at a vertical segment are the vertical ones at its crossing. -/
theorem eq_wallTriangle {t : Finset (Spot D)} (ht : t ∈ P.triangles) {c : Fin D.numCrossings}
    (h : {.over c, .under c} ⊆ t) : ∃ q, t = P.wallTriangle (c, q) := by
  obtain ⟨ho, hu⟩ := insert_subset_iff.1 h
  rw [singleton_subset_iff] at hu
  rcases mem_union.1 ht with ht | ht
  · obtain ⟨a, -, rfl⟩ := mem_image.1 ht
    simp only [sideTriangle, mem_insert, mem_singleton] at ho hu
    have key : ∀ y : Spot D, ¬y.IsHub → P.spotFoot y = P.crossingPoint c →
        (y = hub D a.1 ∨ y = P.spotAt (cornerPoint a.1 a.2) a.2 ∨
          y = P.spotAt (cornerPoint a.1 (a.2 + 1)) (a.2 + 2)) →
        y = P.spotAt (cornerPoint a.1 a.2) a.2 ∧ cornerPoint a.1 a.2 = P.crossingPoint c ∨
          y = P.spotAt (cornerPoint a.1 (a.2 + 1)) (a.2 + 2) ∧
            cornerPoint a.1 (a.2 + 1) = P.crossingPoint c := by
      rintro y hy hf (rfl | rfl | rfl)
      · exact absurd (isHub_hub _) hy
      · exact .inl ⟨rfl, by rwa [spotFoot_spotAt] at hf⟩
      · exact .inr ⟨rfl, by rwa [spotFoot_spotAt] at hf⟩
    rcases key _ id rfl ho with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;>
      rcases key _ id rfl hu with ⟨g3, g4⟩ | ⟨g3, g4⟩
    · exact absurd (g1.trans g3.symm) (by simp)
    · exact absurd (cornerPoint_injective _ (g2.trans g4.symm)) (by omega)
    · exact absurd (cornerPoint_injective _ (g2.trans g4.symm)) (by omega)
    · exact absurd (g1.trans g3.symm) (by simp)
  · obtain ⟨k, -, rfl⟩ := mem_image.1 ht
    simp only [wallTriangle, mem_insert, mem_singleton, reduceCtorEq, or_false,
      Spot.over.injEq] at ho
    rcases ho with g | g
    · exact (Eq.mpr (congrArg Spot.IsHub g) (isHub_hub _) :).elim
    · exact ⟨k.2, by rw [g]⟩

/-- The triangles at the edge over a side are those of the two cells there. -/
theorem eq_or_eq_sideTriangle {t : Finset (Spot D)} (ht : t ∈ P.triangles) {v : ℤ × ℤ}
    {d : Fin 4} (h : P.sideEdge v d ⊆ t) :
    t = P.sideTriangle (squareAt v d, d) ∨ t = P.sideTriangle (squareAt v (d - 1), d + 2) := by
  have hne : v ≠ v + axisVector d := fun q => by
    fin_cases d <;> simp [axisVector, Prod.ext_iff] at q
  have feet : ∀ {A B : ℤ × ℤ}, (∀ y ∈ t, ¬y.IsHub → P.spotFoot y = A ∨ P.spotFoot y = B) →
      (v = A ∨ v = B) ∧ (v + axisVector d = A ∨ v + axisVector d = B) := fun hA => by
    have h1 := hA _ (h (by simp [sideEdge] :
      P.spotAt v d ∈ P.sideEdge v d)) (not_isHub_spotAt _ _)
    have h2 := hA _ (h (by simp [sideEdge] :
      P.spotAt (v + axisVector d) (d + 2) ∈ P.sideEdge v d)) (not_isHub_spotAt _ _)
    rw [spotFoot_spotAt] at h1 h2
    exact ⟨h1, h2⟩
  rcases mem_union.1 ht with ht | ht
  · obtain ⟨⟨s, j⟩, -, rfl⟩ := mem_image.1 ht
    obtain ⟨h1, h2⟩ := feet (A := cornerPoint s j) (B := cornerPoint s j + axisVector j)
      fun y hy hh => by
        simp only [sideTriangle, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        exacts [absurd (isHub_hub _) hh, .inl (spotFoot_spotAt _ _),
          .inr (by rw [spotFoot_spotAt, cornerPoint_add_one])]
    have hs := squareAt_cornerPoint s j
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1] at h2
      obtain rfl : d = j := axisVector_injective (add_left_cancel h2)
      exact .inl (by rw [h1, hs])
    · obtain rfl : j = d + 2 := axisVector_injective (by
        rw [axisVector_add_two, eq_neg_iff_add_eq_zero, ← sub_eq_zero.2 h2, h1]
        abel)
      refine .inr (congrArg _ (Prod.ext ?_ rfl))
      rw [← h2] at hs
      rw [← hs, (squareAt_add v d).2]
    · exact absurd (h1.trans h2.symm) hne
  · obtain ⟨k, -, rfl⟩ := mem_image.1 ht
    obtain ⟨h1 | h1, h2 | h2⟩ := feet (A := P.crossingPoint k.1) (B := P.crossingPoint k.1)
      fun y hy hh => by
        simp only [wallTriangle, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        exacts [absurd (isHub_hub _) hh, .inl rfl, .inl rfl]
    all_goals exact absurd (h1.trans h2.symm) hne

/-- The cells on the two sides of a side are two triangles. -/
theorem sideTriangle_ne_back {v : ℤ × ℤ} {d : Fin 4} (h : (squareAt v d, d) ∈ cells D) :
    P.sideTriangle (squareAt v d, d) ≠ P.sideTriangle (squareAt v (d - 1), d + 2) := by
  intro e
  have hm : hub D (squareAt v d) ∈ P.sideTriangle (squareAt v (d - 1), d + 2) :=
    e ▸ by simp [sideTriangle]
  simp only [sideTriangle, mem_insert, mem_singleton] at hm
  rcases hm with g | g | g
  · have hne := squareAt_sub_one_ne v d
    rw [mem_cells, cornerPoint_squareAt] at h
    rcases h with hb | hb
    exacts [hne (hub_eq_hub hb g.symm), hne.symm (hub_eq_hub hb g)]
  all_goals exact not_isHub_spotAt _ _ (Eq.mp (congrArg Spot.IsHub g) (isHub_hub _))

/-- **The triangles at the edge over a side.** -/
theorem filter_sideEdge {v : ℤ × ℤ} {d : Fin 4} (h : (squareAt v d, d) ∈ cells D) :
    P.triangles.filter (P.sideEdge v d ⊆ ·) =
      {P.sideTriangle (squareAt v d, d), P.sideTriangle (squareAt v (d - 1), d + 2)} := by
  ext t
  simp only [mem_filter, mem_insert, mem_singleton]
  refine ⟨fun ⟨ht, hs⟩ => eq_or_eq_sideTriangle ht hs, ?_⟩
  rintro (rfl | rfl)
  · exact ⟨regionTriangles_subset _ (sideTriangle_mem h),
      by rw [sideTriangle_squareAt]; exact subset_insert _ _⟩
  · refine ⟨regionTriangles_subset _ (sideTriangle_mem (mem_cells_back h)), ?_⟩
    rw [← (squareAt_add v d).2, sideTriangle_squareAt, sideEdge_add]
    exact subset_insert _ _

namespace IsValid

variable (hP : P.IsValid)
include hP

/-- The squares at a drawn side are in the box. -/
theorem squareAt_mem_box {v : ℤ × ℤ} {d : Fin 4} (h : P.IsSide v d) (q : Fin 4) :
    squareAt v q ∈ box D := by
  have := hP.isSide_bounds h
  fin_cases q <;> simp [box, boxEnd, squareAt] <;> omega

/-- The places of the vertices differ. -/
theorem spotPoint_injective : Function.Injective P.spotPoint := by
  have half : ∀ a b : ℤ, (a : ℝ) ≠ b + 2⁻¹ := fun a b e => by
    have : ((2 * a : ℤ) : ℝ) = (2 * b + 1 : ℤ) := by push_cast; linarith
    have := Int.cast_inj.1 this
    omega
  have hR : (4 : ℝ) ≤ boxEnd D := by
    exact_mod_cast (show (4 : ℤ) ≤ boxEnd D by unfold boxEnd; omega)
  have hcp : ∀ c c', toPlane (P.crossingPoint c) = toPlane (P.crossingPoint c') → c = c' :=
    fun c c' e => hP.crossingPoint_injective <| by
      simpa [toPlane, Prod.ext_iff] using e
  rintro (v | s | _ | c | c) (v' | s' | _ | c' | c') e <;>
    simp only [spotPoint, spacePoint_inj] at e <;> obtain ⟨e1, e2⟩ := e <;>
    first
    | rfl
    | exact congrArg _ (hcp _ _ e1)
    | (exfalso; linarith)
    | (simp [toPlane, Prod.ext_iff] at e1 ⊢
       first
       | exact e1
       | exact absurd e1.1 (half _ _)
       | exact absurd e1.1.symm (half _ _))

/-- The vertical triangles at a crossing differ. -/
theorem wallTriangle_injective : Function.Injective P.wallTriangle := by
  rintro ⟨c, q⟩ ⟨c', q'⟩ e
  have hq := hP.squareAt_crossingPoint_mem c q
  have hq' := hP.squareAt_crossingPoint_mem c' q'
  have h1 : Spot.over c ∈ P.wallTriangle (c', q') := e ▸ by simp [wallTriangle]
  have h2 : hub D (squareAt (P.crossingPoint c) q) ∈ P.wallTriangle (c', q') :=
    e ▸ by simp [wallTriangle]
  simp only [wallTriangle, mem_insert, mem_singleton, hub_of_mem hq, hub_of_mem hq',
    reduceCtorEq, false_or, or_false, Spot.over.injEq, Spot.centre.injEq] at h1 h2
  subst h1
  refine Prod.ext rfl (cornerPoint_injective (squareAt (P.crossingPoint c) q) ?_)
  rw [cornerPoint_squareAt, h2, cornerPoint_squareAt]

/-- A vertical segment lies in four triangles. -/
theorem card_filter_axisEdge (c : Fin D.numCrossings) :
    (P.triangles.filter ({.over c, .under c} ⊆ ·)).card = 4 := by
  rw [show P.triangles.filter ({.over c, .under c} ⊆ ·) =
    univ.image fun q => P.wallTriangle (c, q) from ?_,
    card_image_of_injective _ fun a b g => (Prod.ext_iff.1 (hP.wallTriangle_injective g)).2]
  · rfl
  ext t
  simp only [mem_filter, mem_image, mem_univ, true_and]
  refine ⟨fun ⟨ht, hs⟩ => (eq_wallTriangle ht hs).imp fun _ g => g.symm, ?_⟩
  rintro ⟨q, rfl⟩
  exact ⟨regionTriangles_subset _ (wallTriangle_mem _), by simp [wallTriangle]⟩

/-- The regions on the two sides of a step are those of the two corners at the slot. -/
theorem sameRegion_routeStep (x : Fin D.numCrossings × Fin 4) : ∀ i < P.routeLength x,
    P.SameRegion (squareAt (P.routePoint x i) (P.routeStep x i)) (P.sectorSquare x) ∧
      P.SameRegion (squareAt (P.routePoint x i) (P.routeStep x i - 1))
        (P.sectorSquare (x.1, x.2 - 1))
  | 0, _ => by
    rw [routePoint_zero, hP.routeStep_zero]
    refine ⟨.refl _, ?_⟩
    simp only [sectorSquare, armDirection]
    rw [show x.2 - P.first x.1 + 2 - 1 = x.2 - 1 - P.first x.1 + 2 by omega]
    exact .refl _
  | i + 1, hi => by
    have hi' : i < P.routeLength x := by omega
    obtain ⟨hc, hne⟩ := hP.routePoint_ne (show 0 < i + 1 by omega) hi
    obtain ⟨h1, h2⟩ := sameRegion_routeStep x i hi'
    have he := hP.isSide_routeStep hi
    rw [Nat.add_sub_cancel] at hne
    rw [routePoint_succ hi'] at hc he ⊢
    have hd := (isSide_add _ _).2 (hP.isSide_routeStep hi')
    have hex := fun k => hP.eq_or_eq_of_isSide (k := k) hc hne.symm hd he
    constructor
    · have g := sameRegion_turn (P := P) hne.symm hex
      rw [show P.routeStep x i + 2 - 1 = P.routeStep x i + 1 by omega, (squareAt_add _ _).1] at g
      exact g.symm.trans h1
    · have g := sameRegion_turn (P := P) hne fun k hk => (hex k hk).symm
      rw [(squareAt_add _ _).2] at g
      exact g.trans h2

/-- A step of a route is the edge over its side. -/
theorem routeEdge_eq {x : Fin D.numCrossings × Fin 4} {i : ℕ} (hi : i < P.routeLength x) :
    ({P.routeSpot x i, P.routeSpot x (i + 1)} : Finset (Spot D)) =
      P.sideEdge (P.routePoint x i) (P.routeStep x i) := by
  rw [(hP.routeSpot_eq_spotAt hi).1, (hP.routeSpot_eq_spotAt hi).2, routePoint_succ hi, sideEdge]

variable (h : D.IsAlternating)
include h

/-- A route from an upper end never returns to a vertex. -/
theorem routeSpot_injOn (k : Fin D.numCrossings × Bool) :
    Set.InjOn (P.routeSpot (Frame.overSlot k)) (Set.Iic (P.routeLength (Frame.overSlot k))) := by
  intro i hi j hj e
  simp only [Set.mem_Iic] at hi hj
  set x := Frame.overSlot k with hx
  have h1 : (x.2 : ℕ) % 2 = 1 := by rw [hx, Frame.overSlot]; cases k.2 <;> simp
  have h2 : ¬(((D.edge x).2 : ℕ) % 2 = 1) := fun g => h x (h1.trans g.symm)
  simp only [routeSpot, endSpot, h1, h2, if_true, if_false] at e
  by_cases i0 : i = 0 <;> by_cases j0 : j = 0 <;>
    simp only [i0, j0, if_true, if_false] at e <;> try omega
  all_goals (repeat' split_ifs at e) <;> try omega
  rename_i gi gj
  rcases hP.eq_or_eq_edge_of_routePoint gi gj (Spot.point.inj e) with g | g | g
  exacts [g.2, absurd g.1 i0, absurd g.symm (D.edge_ne x)]

/-- The steps of two routes from upper ends lie over different sides. -/
theorem eq_of_routeEdge_eq {k l : Fin D.numCrossings × Bool} {i j : ℕ}
    (hi : i < P.routeLength (Frame.overSlot k)) (hj : j < P.routeLength (Frame.overSlot l))
    (e : P.sideEdge (P.routePoint (Frame.overSlot k) i) (P.routeStep (Frame.overSlot k) i) =
      P.sideEdge (P.routePoint (Frame.overSlot l) j) (P.routeStep (Frame.overSlot l) j)) :
    k = l := by
  rcases eq_or_eq_of_sideEdge_eq e with ⟨g1, g2⟩ | ⟨g1, g2⟩
  · have := (hP.eq_of_routeStep hi hj g1.symm g2.symm).1
    obtain ⟨c, b⟩ := k
    obtain ⟨c', b'⟩ := l
    revert this
    cases b <;> cases b' <;> simp [Frame.overSlot]
  · set x := Frame.overSlot k with hx
    set y := Frame.overSlot l with hy
    rw [← routePoint_succ hi] at g1
    have := (hP.eq_of_routeStep (x := D.edge x) (i := P.routeLength x - 1 - i)
      (by rw [hP.routeLength_edge]; omega) hj
      (by rw [hP.routePoint_edge x (by omega), g1]; congr 1; omega)
      (by rw [hP.routeStep_edge x (by omega), g2]; congr 2; omega)).1
    exfalso
    apply h x
    rw [this, hx, hy, Frame.overSlot, Frame.overSlot]
    cases k.2 <;> cases l.2 <;> simp

/-- Every drawn side is a step of the route from an upper end. -/
theorem exists_overSlot_routeEdge {v : ℤ × ℤ} {d : Fin 4} (hs : P.IsSide v d) :
    ∃ k, ∃ i < P.routeLength (Frame.overSlot k),
      ({P.routeSpot (Frame.overSlot k) i, P.routeSpot (Frame.overSlot k) (i + 1)} :
        Finset (Spot D)) = P.sideEdge v d := by
  have odd : ∀ x : Fin D.numCrossings × Fin 4, (x.2 : ℕ) % 2 = 1 →
      x = Frame.overSlot (x.1, decide (x.2 = 3)) := fun x hx => by
    obtain ⟨c, s⟩ := x
    fin_cases s <;> simp [Frame.overSlot] at hx ⊢
  obtain ⟨x, i, hi, rfl, rfl⟩ := hP.exists_routeStep_eq hs
  rcases Nat.mod_two_eq_zero_or_one (x.2 : ℕ) with hx | hx
  · have hx' := h x
    refine ⟨((D.edge x).1, decide ((D.edge x).2 = 3)), P.routeLength x - 1 - i, ?_, ?_⟩
    · rw [← odd (D.edge x) (by omega), hP.routeLength_edge]
      omega
    · rw [← odd (D.edge x) (by omega), hP.routeEdge_eq (by rw [hP.routeLength_edge]; omega),
        hP.routePoint_edge x (by omega), hP.routeStep_edge x (by omega),
        show P.routeLength x - (P.routeLength x - 1 - i) = i + 1 by omega,
        show P.routeLength x - 1 - (P.routeLength x - 1 - i) = i by omega, routePoint_succ hi,
        sideEdge_add]
  · refine ⟨(x.1, decide (x.2 = 3)), i, ?_, ?_⟩ <;> rw [← odd x hx]
    exacts [hi, hP.routeEdge_eq hi]

variable (hsph : (Frame.ofDiagram h).IsSpherical)
include hsph

/-- **The triangle of a face at a drawn side.** -/
theorem filter_sideEdge_region {v : ℤ × ℤ} {d : Fin 4} (hs : P.IsSide v d) :
    (P.regionTriangles (squareAt v d)).filter (P.sideEdge v d ⊆ ·) =
      {P.sideTriangle (squareAt v d, d)} := by
  have hc : (squareAt v d, d) ∈ cells D := mem_cells.2 (.inl (hP.squareAt_mem_box hs d))
  ext t
  simp only [mem_filter, mem_singleton]
  refine ⟨fun ⟨ht, hsub⟩ => ?_, ?_⟩
  · rcases eq_or_eq_sideTriangle (regionTriangles_subset _ ht) hsub with rfl | rfl
    · rfl
    · exact absurd (hP.sameRegion_of_mem_mem ht (sideTriangle_mem (mem_cells_back hc)))
        (hP.not_sameRegion_of_isSide h hsph hs)
  · rintro rfl
    have hm := sideTriangle_mem (P := P) hc
    exact ⟨hm, by rw [sideTriangle_squareAt]; exact subset_insert _ _⟩

variable (hred : (Frame.ofDiagram h).IsReduced)
include hred

/-- **The triangle of a face at a vertical segment.** -/
theorem filter_axisEdge (c : Fin D.numCrossings) (s : Fin 4) :
    (P.regionTriangles (P.sectorSquare (c, s))).filter ({.over c, .under c} ⊆ ·) =
      {P.wallTriangle (c, P.armDirection (c, s))} := by
  ext t
  simp only [mem_filter, mem_singleton]
  refine ⟨fun ⟨ht, hsub⟩ => ?_, ?_⟩
  · obtain ⟨q, rfl⟩ := eq_wallTriangle (regionTriangles_subset _ ht) hsub
    have hq : q = P.armDirection (c, q + P.first c + 2) := by
      simp only [armDirection]
      omega
    have := hP.sameRegion_of_mem_mem (wallTriangle_mem (c, q)) ht
    dsimp only at this
    rw [hq, show squareAt (P.crossingPoint c) (P.armDirection (c, q + P.first c + 2)) =
      P.sectorSquare (c, q + P.first c + 2) from rfl] at this
    rw [← hP.eq_of_sameRegion_sectorSquare h hsph hred this, ← hq]
  · rintro rfl
    have hm := wallTriangle_mem (P := P) (c, P.armDirection (c, s))
    exact ⟨hm, by simp [wallTriangle]⟩

/-- **The edges.** An edge is a vertical segment or lies over a drawn side or inside one face. -/
theorem edge_trichotomy {e : Finset (Spot D)} (he : e ∈ edges P.triangles) :
    (∃ c, e = {.over c, .under c}) ∨ (∃ v d, P.IsSide v d ∧ e = P.sideEdge v d) ∨
      ∃ u, (P.triangles.filter (e ⊆ ·)).card = 2 ∧
        ∀ t ∈ P.triangles, e ⊆ t → t ∈ P.regionTriangles u := by
  classical
  have himg : P.triangles = P.cutTriangles.image (Finset.image Prod.fst) := by
    simp only [triangles, cutTriangles, image_union, image_image]
    congr 1 <;> refine image_congr fun a _ => ?_ <;>
      simp [cutTriangle, cutWall, sideTriangle, wallTriangle, cutHub, firstCorner, secondCorner,
        cutCorner]
  obtain ⟨he2, t, ht, het⟩ := mem_edges.1 he
  have hc3 := card_triangles ht
  rw [himg] at ht
  obtain ⟨t', ht', rfl⟩ := mem_image.1 ht
  obtain ⟨f, hf, rfl⟩ := subset_image_iff.1 het
  have hinj : Set.InjOn Prod.fst (t' : Set (Spot D × Fin 4)) :=
    card_image_iff.1 (hc3.trans (card_cutTriangle ht').symm)
  have hfE : f ∈ edges P.cutTriangles :=
    mem_edges.2 ⟨(card_image_of_injOn (hinj.mono hf)).symm.trans he2, t', ht', hf⟩
  -- at a middle vertex all triangles lie over one region
  have hubCase : ∀ a ∈ cells D, ∀ g ⊆ P.cutTriangle a, g.card = 2 → cutHub D a.1 ∈ g →
      degree P.cutTriangles g = 2 → (P.triangles.filter (g.image Prod.fst ⊆ ·)).card = 2 ∧
        ∀ t ∈ P.triangles, g.image Prod.fst ⊆ t → t ∈ P.regionTriangles a.1 := by
    intro a ha g hg hg2 hhub hdeg
    have hall : ∀ t ∈ P.triangles, g.image Prod.fst ⊆ t → t ∈ P.regionTriangles a.1 := by
      intro t ht hgt
      obtain ⟨u, hu⟩ : ∃ u, t ∈ P.regionTriangles u := by
        rcases mem_union.1 ht with ht | ht
        · obtain ⟨b, hb, rfl⟩ := mem_image.1 ht
          exact ⟨_, sideTriangle_mem hb⟩
        · obtain ⟨k, -, rfl⟩ := mem_image.1 ht
          exact ⟨_, wallTriangle_mem k⟩
      obtain ⟨w, -, hwu, huniq⟩ := exists_hub_mem hu
      rwa [regionTriangles_congr ((hP.sameRegion_of_hub_eq
        (huniq (hub D a.1) (hgt (mem_image.2 ⟨_, hhub, rfl⟩)) (isHub_hub _))).trans hwu)]
    refine ⟨?_, hall⟩
    rw [show P.triangles.filter (g.image Prod.fst ⊆ ·) =
      (P.regionTriangles a.1).filter (g.image Prod.fst ⊆ ·) from
      Finset.ext fun t => by
        simp only [mem_filter]
        exact ⟨fun g => ⟨hall t g.1 g.2, g.2⟩, fun g => ⟨regionTriangles_subset _ g.1, g.2⟩⟩]
    have hge : g ∈ edges (P.cutRegion a.1) :=
      mem_edges.2 ⟨hg2, _, mem_cutRegion.2 (.inl ⟨a, ha, .refl _, rfl⟩), hg⟩
    rw [regionTriangles_eq_image, ← degree,
      degree_image (hP.fst_injOn_cutRegion h hsph hred a.1) hge]
    rw [← hP.piece_cutLabel] at hge ⊢
    rw [degree_piece (fun t ht => hP.cutLabel_eq_of_mem ht) hge, hdeg]
  rcases hP.edge_cases hfE with ⟨a, ha, g | g | g⟩ | ⟨k, g⟩
  · obtain ⟨u, hu⟩ := hubCase a ha f (by rw [g]; simp [cutTriangle, insert_subset_iff])
      (mem_edges.1 hfE).1 (by rw [g]; simp) (by rw [g]; exact (hP.degree_hubEdge ha).1)
    exact .inr (.inr ⟨a.1, u, hu⟩)
  · obtain ⟨u, hu⟩ := hubCase a ha f (by rw [g]; simp [cutTriangle, insert_subset_iff])
      (mem_edges.1 hfE).1 (by rw [g]; simp) (by rw [g]; exact (hP.degree_hubEdge ha).2)
    exact .inr (.inr ⟨a.1, u, hu⟩)
  · set v := cornerPoint a.1 a.2 with hv
    have hfv : f.image Prod.fst = P.sideEdge v a.2 := by
      simp [g, firstCorner, secondCorner, cutCorner, sideEdge, hv, cornerPoint_add_one]
    by_cases hs : P.IsSide v a.2
    · exact .inr (.inl ⟨v, a.2, hs, hfv⟩)
    refine .inr (.inr ⟨a.1, ?_⟩)
    have hsq : squareAt v a.2 = a.1 := squareAt_cornerPoint _ _
    have hc : (squareAt v a.2, a.2) ∈ cells D := by rw [hsq]; exact ha
    rw [hfv, filter_sideEdge hc, card_pair (sideTriangle_ne_back hc)]
    refine ⟨rfl, fun t ht hts => ?_⟩
    rcases eq_or_eq_sideTriangle ht hts with rfl | rfl
    · rw [hsq]
      exact sideTriangle_mem ha
    · rw [← hsq, regionTriangles_congr (.rel _ _ ⟨v, a.2, hs, rfl, rfl⟩ :
        P.SameRegion (squareAt v a.2) (squareAt v (a.2 - 1)))]
      have hm := sideTriangle_mem (P := P) (mem_cells_back hc)
      exact hm
  · exact .inl ⟨k.1, by simp [g]⟩

end IsValid

end Canon.UnorientedDiagram.Layout
