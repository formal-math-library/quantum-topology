/-
The chains at the edges and at the loops, with the gluing Jacobian as their boundaries.
-/
import Canon.Lemmas.SpineCalculus.OneLoop.CuspChains
import Canon.Lemmas.SpineCalculus.OneLoop.GluingJacobian
import Canon.Lemmas.SpineCalculus.OneLoop.VertexLift
import Canon.Lemmas.ThreeDIndex.NormalVector

/-!
# Chains at edges and loops

The axis of an edge, expanded in the frames of the faces around it, gives a chain on the dual
cells of the cusps.  Its boundary is the combination of Lagrange's relations of the tetrahedra
around the edge with the coefficients of the gluing Jacobian.  The same holds along a cusp loop up
to points on its cusp that add up to its translation, and the chains of the edge ends at one cusp
add up to the chain of the translations across the sides at the cusp.

## Main results

* `SpineCalculus.OneLoop.VertexLift.cornerBoundary_edgeChain`: the edge rows of the Jacobian.
* `SpineCalculus.OneLoop.VertexLift.cornerBoundary_axisLoopChain`: the rows of the loops.
* `SpineCalculus.OneLoop.VertexLift.sum_edgeChain_cusp`: the sum over the ends at a cusp.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.OneLoop

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The crossings out of the triangles at the vertices of a tetrahedron through one side, with
coefficients. -/
def crossChain (t : T.Tet) (b : Fin 4) (c : Fin 4 → ℂ) : FaceCorner T → ℂ :=
  ∑ a, c a • crossOut T ℂ t b a

open Classical in
/-- Coefficients at the four triangles of one tetrahedron, as a chain of points. -/
def place (t : T.Tet) (c : Fin 4 → ℂ) : T.Tet × Fin 4 → ℂ :=
  ∑ a, c a • Pi.single (t, a) 1

/-- The value of coefficients placed at a tetrahedron. -/
theorem place_apply [DecidableEq T.Tet] (t : T.Tet) (c : Fin 4 → ℂ) (x : T.Tet × Fin 4) :
    place t c x = if x.1 = t then c x.2 else 0 := by
  obtain ⟨u, i⟩ := x
  by_cases h : u = t
  · subst h
    simp [place, Finset.sum_apply, Pi.single_apply]
  · simp [place, Finset.sum_apply, h]

/-- Placing is additive. -/
theorem place_sub (t : T.Tet) (c d : Fin 4 → ℂ) : place t (c - d) = place t c - place t d := by
  simp [place, sub_smul, Finset.sum_sub_distrib]

/-- Placing commutes with multiples. -/
theorem place_smul (t : T.Tet) (r : ℂ) (c : Fin 4 → ℂ) : place t (r • c) = r • place t c := by
  simp [place, Finset.smul_sum, mul_smul]

/-- Placing one coefficient. -/
theorem place_single [DecidableEq T.Tet] (t : T.Tet) (a : Fin 4) (r : ℂ) :
    place t (Pi.single a r) = r • Pi.single (t, a) 1 := by
  funext x
  obtain ⟨u, i⟩ := x
  by_cases h : u = t
  · subst h
    simp [place_apply, Pi.single_apply]
  · simp [place_apply, h]

/-- The boundary of the crossings through a side. -/
theorem cornerBoundary_crossChain (t : T.Tet) (b : Fin 4) {c : Fin 4 → ℂ} (hc : c b = 0) :
    cornerBoundary T ℂ (crossChain t b c) =
      place (T.neighbourSide t b).1 (c ∘ (T.gluingPerm t b).symm) - place t c := by
  classical
  rw [crossChain, map_sum, place, place]
  conv_rhs => arg 1; rw [← Equiv.sum_comp (T.gluingPerm t b)]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rcases eq_or_ne a b with rfl | ha
  · simp [hc]
  · simp [cornerBoundary_crossOut ha, smul_sub]

/-- Crossing back through the glued side. -/
theorem crossChain_neighbourSide (t : T.Tet) (b : Fin 4) (c : Fin 4 → ℂ) :
    crossChain (T.neighbourSide t b).1 (T.neighbourSide t b).2 (c ∘ (T.gluingPerm t b).symm) =
      -crossChain t b c := by
  rw [crossChain, crossChain, ← Equiv.sum_comp (T.gluingPerm t b), ← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp [crossOut_neighbourSide]

/-- The permutation of the next wedge, on the first three vertices and the last. -/
theorem nextWedge_apply (h : T.IsOrientedIdeal) (s : T.Wedge) :
    (nextWedge h s).2.1 0 = T.gluingPerm s.1 (s.2.1 2) (s.2.1 0) ∧
      (nextWedge h s).2.1 1 = T.gluingPerm s.1 (s.2.1 2) (s.2.1 1) ∧
      (nextWedge h s).2.1 2 = T.gluingPerm s.1 (s.2.1 2) (s.2.1 3) ∧
      (nextWedge h s).2.1 3 = T.gluingPerm s.1 (s.2.1 2) (s.2.1 2) := by
  simp [nextWedge, Perm.mul_apply, show swap (2 : Fin 4) 3 0 = 0 by decide,
    show swap (2 : Fin 4) 3 1 = 1 by decide, show swap (2 : Fin 4) 3 2 = 3 by decide,
    show swap (2 : Fin 4) 3 3 = 2 by decide]

/-- The reversed wedge, vertex by vertex. -/
theorem Wedge.reverse_apply (s : T.Wedge) :
    (Wedge.reverse T s).2.1 0 = s.2.1 1 ∧ (Wedge.reverse T s).2.1 1 = s.2.1 0 ∧
      (Wedge.reverse T s).2.1 2 = s.2.1 3 ∧ (Wedge.reverse T s).2.1 3 = s.2.1 2 := by
  simp [Wedge.reverse, Perm.mul_apply, show swap (2 : Fin 4) 3 0 = 0 by decide,
    show swap (2 : Fin 4) 3 1 = 1 by decide, show swap (2 : Fin 4) 3 2 = 3 by decide,
    show swap (2 : Fin 4) 3 3 = 2 by decide, show swap (0 : Fin 4) 1 0 = 1 by decide,
    show swap (0 : Fin 4) 1 1 = 0 by decide, show swap (0 : Fin 4) 1 2 = 2 by decide,
    show swap (0 : Fin 4) 1 3 = 3 by decide]

/-- The vertex of the reversed wedge is the other end. -/
theorem vertexAt_corner_reverse (s : T.Wedge) :
    T.vertexAt (Wedge.corner T (Wedge.reverse T s)) =
      CuspVertex.opposite T (T.vertexAt (Wedge.corner T s)) := by
  refine congrArg T.vertexAt (Subtype.ext ?_)
  obtain ⟨h0, h1, -, -⟩ := Wedge.reverse_apply s
  simp only [Wedge.corner, h0, h1]
  rfl

open Classical in
/-- The wedges at a vertex run once over the edges of the tetrahedra on its edge. -/
theorem sum_wedge_edge {A : Type*} [AddCommMonoid A] (h : T.IsOrientedIdeal) (v : T.CuspVertex)
    (F : T.Tet → TetEdge → A) :
    ∑ s : T.Wedge with T.vertexAt (Wedge.corner T s) = v, F s.1 (leadingEdge s.2.1) =
      ∑ x : T.Tet × TetEdge with T.edge x.1 x.2 = CuspVertex.edge T v, F x.1 x.2 := by
  refine Finset.sum_bij (fun s _ => (s.1, leadingEdge s.2.1)) (fun s hs => ?_)
    (fun s hs s' hs' he => ?_)
    (fun x hx => ?_) (fun s _ => rfl)
  · simp only [mem_filter, mem_univ, true_and] at hs ⊢
    rw [← hs, CuspVertex.edge_vertexAt]
    rfl
  · simp only [mem_filter, mem_univ, true_and] at hs hs'
    simp only [Prod.mk.injEq, leadingEdge, Subtype.mk.injEq] at he
    obtain ⟨ht, he⟩ := he
    have key : ∀ a b c d : Fin 4, a ≠ b → c ≠ d → ({a, b} : Finset (Fin 4)) = {c, d} →
        a = c ∧ b = d ∨ a = d ∧ b = c := by decide +kernel
    rcases key _ _ _ _ (s.2.1.injective.ne (by decide)) (s'.2.1.injective.ne (by decide)) he with
      ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact Prod.ext ht (Subtype.ext (eq_of_sign_eq_one _ _ s.2.2 s'.2.2 h0 h1))
    · have hr : s = Wedge.reverse T s' := by
        refine Prod.ext ht (Subtype.ext
          (eq_of_sign_eq_one _ _ s.2.2 (Wedge.reverse T s').2.2 ?_ ?_))
        · rw [(Wedge.reverse_apply s').1]; exact h0
        · rw [(Wedge.reverse_apply s').2.1]; exact h1
      rw [hr, vertexAt_corner_reverse, hs'] at hs
      exact absurd hs (CuspVertex.opposite_ne h v)
  · simp only [mem_filter, mem_univ, true_and] at hx
    obtain ⟨t, ⟨p, hp⟩⟩ := x
    obtain ⟨a, c, hac, rfl⟩ := card_eq_two.1 hp
    obtain ⟨s, hs⟩ := (Wedge.corner_bijective T).2 ⟨(t, a, c), hac⟩
    have e : T.vertexAt (Wedge.corner T s) = T.vertexAt ⟨(t, a, c), hac⟩ := congrArg _ hs
    have he : CuspVertex.edge T v = CuspVertex.edge T (T.vertexAt (Wedge.corner T s)) := by
      rw [e]; exact hx.symm
    simp only [Wedge.corner, Subtype.mk.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, h0, h1⟩ := hs
    rcases CuspVertex.eq_or_opposite he with hv | hv
    · exact ⟨s, by simp [hv], Prod.ext rfl (Subtype.ext (by simp [leadingEdge, h0, h1]))⟩
    · refine ⟨Wedge.reverse T s, ?_, Prod.ext rfl (Subtype.ext ?_)⟩
      · simp only [mem_filter, mem_univ, true_and, vertexAt_corner_reverse, hv]
        obtain ⟨⟨⟨u, i, j⟩, hij⟩, rfl⟩ := Quot.mk_surjective v
        rfl
      · simp [leadingEdge, Wedge.reverse_apply, h0, h1, pair_comm c a]

namespace VertexLift

variable (V : VertexLift T)

/-- The coefficient vanishes at the fourth vertex. -/
theorem axisCoeff_apply_of_ne (t : T.Tet) {a b d i : Fin 4} (ha : i ≠ a) (hb : i ≠ b)
    (hd : i ≠ d) : V.axisCoeff t a b d i = 0 := by
  simp [axisCoeff, Pi.single_eq_of_ne ha, Pi.single_eq_of_ne hb, Pi.single_eq_of_ne hd]

/-- Exchanging the ends of the edge changes the sign of the coefficients. -/
theorem axisCoeff_swap (t : T.Tet) (a b d : Fin 4) :
    V.axisCoeff t b a d = -V.axisCoeff t a b d := by
  simp only [axisCoeff, sideVec_swap (V.vec t d) (V.vec t a) (V.vec t b), Pi.single_neg]
  abel

/-- The other edge at the same vertex of the face: only the coefficient at that vertex changes. -/
theorem axisCoeff_swap_last (t : T.Tet) (a b d : Fin 4) :
    V.axisCoeff t a d b = V.axisCoeff t a b d -
      (2 : ℂ) • Pi.single a (sideVec (V.vec t a) (V.vec t b) (V.vec t d)) := by
  simp only [axisCoeff, sideVec_swap (V.vec t a) (V.vec t b) (V.vec t d), Pi.single_neg, two_smul]
  abel

/-- Lagrange's relation of a tetrahedron, scaled so that the first pair has the coefficient of
its product. -/
def relation (t : T.Tet) : Fin 4 → ℂ :=
  V.pairProd t 0 • lagrangeCoeff (V.vec t)

/-- The scaled relation is a relation between the null vectors. -/
theorem sum_relation_smul_nullVec (t : T.Tet) :
    ∑ a, V.relation t a • nullVec (V.vec t a) = 0 := by
  simp only [relation, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
    sum_lagrangeCoeff_smul_nullVec _ (V.brk_ne_zero t), smul_zero]

variable {V} {z : T.Tet → ℂ}

/-- A pair product is the first times the shape ratio. -/
theorem pairProd_eq_mul_shapeRatio (hV : V.HasShape z) (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1) (t : T.Tet)
    (j : Fin 3) : V.pairProd t j = V.pairProd t 0 * shapeRatio (z t) j := by
  have h1 : (1 : ℂ) - z t ≠ 0 := sub_ne_zero.2 (hz t).2.symm
  rw [shapeRatio, ← mul_div_assoc, ← hV t j, mul_div_cancel_right₀ _ h1]

/-- The difference of the coefficients in the two frames at an edge is a multiple of the
relation by the shape ratio of the edge. -/
theorem place_axisCoeff_sub (hV : V.HasShape z) (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1) (t : T.Tet)
    (π : Perm (Fin 4)) :
    place t (V.axisCoeff t (π 0) (π 1) (π 3)) - place t (V.axisCoeff t (π 0) (π 1) (π 2)) =
      (((Perm.sign π : ℤ) : ℂ) * shapeRatio (z t) (leadingEdge π).parameterIndex) •
        place t (V.relation t) := by
  rw [← place_sub, axisCoeff_sub_axisCoeff, pairProd_eq_mul_shapeRatio hV hz, ← place_smul,
    relation, smul_smul]
  congr 2
  ring

variable (V)

open Classical in
/-- The chain of an edge at one of its ends: the expansions of its axis in the frames of the
faces around it. -/
def edgeChain (v : T.CuspVertex) : FaceCorner T → ℂ :=
  -∑ s : T.Wedge with T.vertexAt (Wedge.corner T s) = v,
    crossChain s.1 (s.2.1 2) (V.axisCoeff s.1 (s.2.1 0) (s.2.1 1) (s.2.1 3))

variable {V}

open Classical in
/-- **The edge rows of the Jacobian**: the boundary of the chain of an edge. -/
theorem cornerBoundary_edgeChain (h : T.IsOrientedIdeal) (hV : V.HasShape z)
    (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1) (v : T.CuspVertex) :
    cornerBoundary T ℂ (V.edgeChain v) =
      ∑ t, (∑ j, (T.edgeCount (CuspVertex.edge T v) t j : ℂ) * shapeRatio (z t) j) •
        place t (V.relation t) := by
  have hb (s : T.Wedge) :
      cornerBoundary T ℂ
          (crossChain s.1 (s.2.1 2) (V.axisCoeff s.1 (s.2.1 0) (s.2.1 1) (s.2.1 3))) =
        place (nextWedge h s).1 (V.axisCoeff (nextWedge h s).1 ((nextWedge h s).2.1 0)
            ((nextWedge h s).2.1 1) ((nextWedge h s).2.1 2)) -
          place s.1 (V.axisCoeff s.1 (s.2.1 0) (s.2.1 1) (s.2.1 3)) := by
    obtain ⟨e0, e1, e2, -⟩ := nextWedge_apply h s
    have d := fun i j (hij : i ≠ j) => s.2.1.injective.ne hij
    rw [cornerBoundary_crossChain _ _ (V.axisCoeff_apply_of_ne _ (d 2 0 (by decide))
      (d 2 1 (by decide)) (d 2 3 (by decide))), e0, e1, e2,
      show (nextWedge h s).1 = (T.neighbourSide s.1 (s.2.1 2)).1 from rfl,
      V.axisCoeff_neighbour (d 0 2 (by decide)) (d 1 2 (by decide)) (d 3 2 (by decide))]
  rw [edgeChain, map_neg, map_sum]
  simp only [hb, sum_sub_distrib]
  rw [sum_nextWedge h v fun s => place s.1 (V.axisCoeff s.1 (s.2.1 0) (s.2.1 1) (s.2.1 2)),
    neg_sub, ← sum_sub_distrib]
  simp only [place_axisCoeff_sub hV hz]
  have hone : ∀ s : T.Wedge, ((Perm.sign s.2.1 : ℤ) : ℂ) = 1 := fun s => by simp [s.2.2]
  simp only [hone, one_mul]
  rw [sum_wedge_edge h v fun t p => shapeRatio (z t) p.parameterIndex • place t (V.relation t),
    Finset.sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => ?_
  dsimp only
  rw [← Finset.sum_filter, ← Finset.sum_smul]
  congr 1
  rw [← Finset.sum_fiberwise' _ TetEdge.parameterIndex fun j => shapeRatio (z t) j]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul, GluedTetrahedra.edgeCount, Finset.filter_filter]

/-- Both ends of an edge give one chain. -/
theorem edgeChain_opposite (h : T.IsOrientedIdeal) (v : T.CuspVertex) :
    V.edgeChain (CuspVertex.opposite T v) = V.edgeChain v := by
  classical
  have hinv : ∀ w : T.CuspVertex, CuspVertex.opposite T (CuspVertex.opposite T w) = w := by
    intro w
    obtain ⟨⟨⟨u, i, j⟩, hij⟩, rfl⟩ := Quot.mk_surjective w
    rfl
  refine congrArg Neg.neg (Finset.sum_bij' (fun s _ => Wedge.reverse T (nextWedge h s))
    (fun s _ => Wedge.reverse T (nextWedge h s)) (fun s hs => ?_) (fun s hs => ?_)
    (fun s _ => ?_) (fun s _ => ?_) fun s _ => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hs ⊢
    rw [vertexAt_corner_reverse, vertexAt_corner_nextWedge, hs, hinv]
  · simp only [mem_filter, mem_univ, true_and] at hs ⊢
    rw [vertexAt_corner_reverse, vertexAt_corner_nextWedge, hs]
  · rw [nextWedge_reverse_nextWedge, Wedge.reverse_reverse]
  · rw [nextWedge_reverse_nextWedge, Wedge.reverse_reverse]
  · set u := nextWedge h s with hu
    obtain ⟨e0, e1, e2, e3⟩ := nextWedge_apply h s
    obtain ⟨r0, r1, r2, r3⟩ := Wedge.reverse_apply u
    have d := fun i j (hij : i ≠ j) => s.2.1.injective.ne hij
    rw [r0, r1, r2, r3, hu, e0, e1, e2, e3, show (Wedge.reverse T (nextWedge h s)).1 =
        (T.neighbourSide s.1 (s.2.1 2)).1 from rfl, T.gluingPerm_apply_self,
      V.axisCoeff_swap _ (T.gluingPerm s.1 (s.2.1 2) (s.2.1 0)),
      V.axisCoeff_neighbour (d 0 2 (by decide)) (d 1 2 (by decide)) (d 3 2 (by decide))]
    have hneg : ∀ (t : T.Tet) (b : Fin 4) (c : Fin 4 → ℂ),
        crossChain t b (-c) = -crossChain t b c := fun t b c => by simp [crossChain]
    rw [hneg, crossChain_neighbourSide, neg_neg]

variable (V)

/-- The translation across the side of a wedge opposite to its third vertex, on the cusp of its
first, as a chain. -/
def translationTerm (s : T.Wedge) : FaceCorner T → ℂ :=
  sideVec (V.vec s.1 (s.2.1 0)) (V.vec s.1 (s.2.1 1)) (V.vec s.1 (s.2.1 3)) •
    crossOut T ℂ s.1 (s.2.1 2) (s.2.1 0)

open Classical in
/-- The chain of translations across the sides at a cusp, each side read from both triangles. -/
def translationChain (k : T.Cusp) : FaceCorner T → ℂ :=
  ∑ s : T.Wedge with T.cuspAt s.1 (s.2.1 0) = k, V.translationTerm s

variable {V}

open Classical in
/-- **The ends at one cusp**: their edge chains add up to minus the chain of translations. -/
theorem sum_edgeChain_cusp (h : T.IsOrientedIdeal) (k : T.Cusp) :
    ∑ v : T.CuspVertex with CuspVertex.cusp T v = k, V.edgeChain v = -V.translationChain k := by
  let n : T.Tet → Fin 4 → ℂ := fun t a => if T.cuspAt t a = k then 1 else 0
  have hpart : ∑ v : T.CuspVertex with CuspVertex.cusp T v = k, V.edgeChain v =
      -∑ s : T.Wedge, n s.1 (s.2.1 0) •
        crossChain s.1 (s.2.1 2) (V.axisCoeff s.1 (s.2.1 0) (s.2.1 1) (s.2.1 3)) := by
    simp only [edgeChain, sum_neg_distrib]
    rw [Finset.sum_filter]
    conv_rhs => rw [← Finset.sum_fiberwise univ fun s : T.Wedge => T.vertexAt (Wedge.corner T s)]
    refine congrArg Neg.neg (sum_congr rfl fun v _ => ?_)
    have hn : ∀ s : T.Wedge, T.vertexAt (Wedge.corner T s) = v →
        n s.1 (s.2.1 0) = if CuspVertex.cusp T v = k then 1 else 0 := fun s hs => by
      subst hs; rfl
    split_ifs with hv
    · exact sum_congr rfl fun s hs => by rw [hn s (mem_filter.1 hs).2, if_pos hv, one_smul]
    · exact (sum_eq_zero fun s hs => by rw [hn s (mem_filter.1 hs).2, if_neg hv, zero_smul]).symm
  -- rotate the three wedges at one side, then exchange the two sides of each pair
  let ρ : Perm (Fin 4) := swap 0 1 * swap 1 3
  have hρ : Perm.sign ρ = 1 ∧ ρ 0 = 1 ∧ ρ 1 = 3 ∧ ρ 2 = 2 ∧ ρ 3 = 0 ∧ ρ * ρ * ρ = 1 := by decide
  obtain ⟨hρs, hρ0, hρ1, hρ2, hρ3, hρ'⟩ := hρ
  let σ : Perm T.Wedge :=
    { toFun := fun s => (s.1, ⟨s.2.1 * ρ, by rw [Perm.sign_mul, s.2.2, hρs, one_mul]⟩)
      invFun := fun s => (s.1, ⟨s.2.1 * ρ * ρ, by
        rw [Perm.sign_mul, Perm.sign_mul, s.2.2, hρs, one_mul, one_mul]⟩)
      left_inv := fun s => Prod.ext rfl (Subtype.ext (by
        simp [mul_assoc, hρ']))
      right_inv := fun s => Prod.ext rfl (Subtype.ext (by
        simp [mul_assoc, hρ'])) }
  have hterm (s : T.Wedge) : n s.1 (s.2.1 0) •
      crossChain s.1 (s.2.1 2) (V.axisCoeff s.1 (s.2.1 0) (s.2.1 1) (s.2.1 3)) =
      n s.1 (s.2.1 0) • V.translationTerm s + n s.1 ((σ s).2.1 3) • V.translationTerm (σ s) -
        n s.1 ((σ (σ s)).2.1 1) • V.translationTerm (σ (σ s)) := by
    have a0 := V.axisCoeff_apply_of_ne s.1 (i := s.2.1 2)
      (s.2.1.injective.ne (by decide : (2 : Fin 4) ≠ 0))
      (s.2.1.injective.ne (by decide : (2 : Fin 4) ≠ 1))
      (s.2.1.injective.ne (by decide : (2 : Fin 4) ≠ 3))
    have hsw := sideVec_swap (V.vec s.1 (s.2.1 1)) (V.vec s.1 (s.2.1 3)) (V.vec s.1 (s.2.1 0))
    rw [crossChain, ← Equiv.sum_comp s.2.1, Fin.sum_univ_four, a0]
    simp [translationTerm, σ, Perm.mul_apply, hρ0, hρ1, hρ2, hρ3, axisCoeff, smul_add,
      s.2.1.injective.eq_iff, hsw, sub_eq_add_neg]
  have hσ : ∀ F : T.Wedge → FaceCorner T → ℂ, ∑ s, F (σ s) = ∑ s, F s := fun F =>
    Equiv.sum_comp σ F
  rw [hpart]
  simp only [hterm, sum_add_distrib, sum_sub_distrib]
  rw [show ∑ s, n s.1 ((σ s).2.1 3) • V.translationTerm (σ s) =
      ∑ s, n s.1 (s.2.1 3) • V.translationTerm s from
        hσ fun s => n s.1 (s.2.1 3) • V.translationTerm s,
    show ∑ s, n s.1 ((σ (σ s)).2.1 1) • V.translationTerm (σ (σ s)) =
      ∑ s, n s.1 (s.2.1 1) • V.translationTerm s from
        (hσ fun s => n s.1 ((σ s).2.1 1) • V.translationTerm (σ s)).trans
          (hσ fun s => n s.1 (s.2.1 1) • V.translationTerm s)]
  let τ : T.Wedge → T.Wedge := fun s => ((T.neighbourSide s.1 (s.2.1 2)).1,
    ⟨T.gluingPerm s.1 (s.2.1 2) * s.2.1 * swap 1 3, by
      rw [Perm.sign_mul, Perm.sign_mul, s.2.2, h.sign_gluingPerm, Perm.sign_swap (by decide)]
      rfl⟩)
  have sw : swap (1 : Fin 4) 3 0 = 0 ∧ swap (1 : Fin 4) 3 1 = 3 ∧ swap (1 : Fin 4) 3 2 = 2 ∧
      swap (1 : Fin 4) 3 3 = 1 := by decide
  have hτ : Function.Involutive τ := fun s => by
    have e2 : (τ s).2.1 2 = (T.neighbourSide s.1 (s.2.1 2)).2 := by
      simp [τ, Perm.mul_apply, sw, T.gluingPerm_apply_self]
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show (T.neighbourSide (τ s).1 ((τ s).2.1 2)).1 = s.1
      rw [e2]; exact congrArg Prod.fst (T.neighbourSide_neighbourSide _ _)
    · show T.gluingPerm (τ s).1 ((τ s).2.1 2) * (τ s).2.1 * swap 1 3 = s.2.1
      rw [e2, show (τ s).1 = (T.neighbourSide s.1 (s.2.1 2)).1 from rfl,
        T.gluingPerm_neighbourSide, ← Perm.inv_def]
      simp only [τ, mul_assoc, inv_mul_cancel_left]
      rw [show swap (1 : Fin 4) 3 * swap 1 3 = 1 by decide, mul_one]
  have d (s : T.Wedge) := fun i j (hij : i ≠ j) => s.2.1.injective.ne hij
  have hG (s : T.Wedge) : V.translationTerm (τ s) = V.translationTerm s := by
    simp only [translationTerm, τ, Perm.mul_apply, sw]
    rw [V.sideVec_neighbour (d s 0 2 (by decide)) (d s 3 2 (by decide)) (d s 1 2 (by decide)),
      T.gluingPerm_apply_self, crossOut_neighbourSide, sideVec_swap, neg_smul, smul_neg, neg_neg]
  have hn (s : T.Wedge) : n (τ s).1 ((τ s).2.1 3) = n s.1 (s.2.1 1) := by
    simp only [τ, Perm.mul_apply, sw, n, T.cuspAt_neighbourSide (d s 1 2 (by decide))]
  have hswap : ∑ s, n s.1 (s.2.1 1) • V.translationTerm s =
      ∑ s, n s.1 (s.2.1 3) • V.translationTerm s := by
    conv_rhs => rw [← Equiv.sum_comp (Function.Involutive.toPerm τ hτ)]
    exact sum_congr rfl fun s _ => by simp only [Function.Involutive.coe_toPerm, hG, hn]
  rw [hswap, add_sub_cancel_right, translationChain, Finset.sum_filter]
  exact congrArg Neg.neg (sum_congr rfl fun s _ => by simp [n])

variable (V)

/-- The translation along a cusp loop: the sum of the sides opposite to its corners. -/
def translation (L : T.CuspLoop) : ℂ :=
  ∑ i, sideVec (V.vec (L.step i).1 ((L.step i).2 0)) (V.vec (L.step i).1 ((L.step i).2 3))
    (V.vec (L.step i).1 ((L.step i).2 2))

/-- The chain of a cusp loop with the axes of its corners. -/
def axisLoopChain (L : T.CuspLoop) : FaceCorner T → ℂ :=
  ∑ i, crossChain (L.step i).1 ((L.step i).2 3)
    (V.axisCoeff (L.step i).1 ((L.step i).2 0) ((L.step i).2 1) ((L.step i).2 2))

variable {V}

open Classical in
/-- **The row of a loop**: the boundary of its chain is minus its row of the Jacobian up to
points on the steps that add up to its translation. -/
theorem cornerBoundary_axisLoopChain (hV : V.HasShape z) (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1)
    (L : T.CuspLoop) :
    ∃ w : Fin (L.n + 1) → ℂ, ∑ i, w i = V.translation L ∧
      cornerBoundary T ℂ (V.axisLoopChain L) =
        (∑ i, w i • Pi.single ((L.step i).1, (L.step i).2 0) 1) -
          ∑ t, (∑ j, (L.cornerCount t j : ℂ) * shapeRatio (z t) j) • place t (V.relation t) := by
  let ex (i : Fin (L.n + 1)) (k : Fin 4) :=
    sideVec (V.vec (L.step i).1 ((L.step i).2 0)) (V.vec (L.step i).1 ((L.step i).2 1))
      (V.vec (L.step i).1 ((L.step i).2 k))
  refine ⟨fun i => ex (i - 1) 2 - ex i 3, ?_, ?_⟩
  · rw [sum_sub_distrib, show ∑ i, ex (i - 1) 2 = ∑ i, ex i 2 from
      Equiv.sum_comp (Equiv.subRight (1 : Fin (L.n + 1))) fun i => ex i 2, translation,
      ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hb := fun j k (hjk : j ≠ k) =>
      V.brk_ne_zero (L.step i).1 _ _ ((L.step i).2.injective.ne hjk)
    simp only [ex]
    rw [← sideVec_add (hb 0 1 (by decide)) (hb 0 3 (by decide)) (hb 0 2 (by decide))]
    simp
  · let P (i : Fin (L.n + 1)) (k : Fin 4) :=
      place (L.step i).1 (V.axisCoeff (L.step i).1 ((L.step i).2 0) ((L.step i).2 1)
        ((L.step i).2 k))
    have hb (i : Fin (L.n + 1)) :
        cornerBoundary T ℂ (crossChain (L.step i).1 ((L.step i).2 3)
          (V.axisCoeff (L.step i).1 ((L.step i).2 0) ((L.step i).2 1) ((L.step i).2 2))) =
        P (i + 1) 3 + (ex i 2 - ex (i + 1) 3) •
          Pi.single ((L.step (i + 1)).1, (L.step (i + 1)).2 0) 1 - P i 2 := by
      set t := (L.step i).1
      set π := (L.step i).2
      set t' := (L.step (i + 1)).1 with ht'
      set π' := (L.step (i + 1)).2
      set g := T.gluingPerm t (π 3) with hg
      obtain ⟨htet, hin⟩ := Prod.ext_iff.1 (L.tet_step_succ i)
      simp only at htet hin
      have h0 : π' 0 = g (π 0) := L.vertex_step_succ i
      have h2 : π' 2 = g (π 3) := hin.trans (T.gluingPerm_apply_self _ _).symm
      have d := fun j k (hjk : j ≠ k) => π.injective.ne hjk
      rw [cornerBoundary_crossChain _ _ (V.axisCoeff_apply_of_ne _ (d 3 0 (by decide))
        (d 3 1 (by decide)) (d 3 2 (by decide))),
        ← V.axisCoeff_neighbour (d 0 3 (by decide)) (d 1 3 (by decide)) (d 2 3 (by decide)),
        ← htet]
      congr 1
      have hcases : g (π 1) = π' 1 ∧ g (π 2) = π' 3 ∨ g (π 1) = π' 3 ∧ g (π 2) = π' 1 := by
        have key : ∀ (p q : Perm (Fin 4)), q 0 = p 0 → q 2 = p 3 →
            p 1 = q 1 ∧ p 2 = q 3 ∨ p 1 = q 3 ∧ p 2 = q 1 := by decide +kernel
        exact key (g * π) π' h0 h2
      have hex : ex i 2 =
          sideVec (V.vec t' (g (π 0))) (V.vec t' (g (π 1))) (V.vec t' (g (π 2))) := by
        rw [ht', htet, V.sideVec_neighbour (d 0 3 (by decide)) (d 1 3 (by decide))
          (d 2 3 (by decide))]
      rw [← place_single, hex]
      simp only [P, ex]
      rw [h0]
      rcases hcases with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
      · rw [sub_self, Pi.single_zero]
        simp [place, t', g, π']
      · rw [V.axisCoeff_swap_last, sideVec_swap (V.vec t' (g (π 0))) (V.vec t' (π' 1)), ← neg_add',
          ← two_mul, Pi.single_neg, ← smul_eq_mul, Pi.single_smul, place_sub, sub_eq_add_neg]
        congr 1
        simp [place, t', g, π']
    rw [axisLoopChain, map_sum]
    simp only [hb, sum_sub_distrib, sum_add_distrib]
    rw [show ∑ i, P (i + 1) 3 = ∑ i, P i 3 from
        Equiv.sum_comp (Equiv.addRight (1 : Fin (L.n + 1))) fun i => P i 3,
      show ∑ i, (ex i 2 - ex (i + 1) 3) •
          (Pi.single ((L.step (i + 1)).1, (L.step (i + 1)).2 0) (1 : ℂ) : T.Tet × Fin 4 → ℂ) =
        ∑ i, (ex (i - 1) 2 - ex i 3) • Pi.single ((L.step i).1, (L.step i).2 0) 1 from by
        conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin (L.n + 1)))]
        simp only [Equiv.coe_addRight, add_sub_cancel_right],
      add_sub_right_comm, ← sum_sub_distrib]
    simp only [P, place_axisCoeff_sub hV hz]
    rw [add_comm, sub_eq_add_neg, add_right_inj, ← sum_neg_distrib]
    simp only [← neg_smul]
    rw [← Finset.sum_fiberwise univ (fun i => (L.step i).1)]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_congr rfl (fun i hi => by rw [(mem_filter.1 hi).2]), ← Finset.sum_smul,
      ← sum_neg_distrib]
    congr 1
    rw [← Finset.sum_fiberwise _ fun i => (leadingEdge (L.step i).2).parameterIndex]
    refine sum_congr rfl fun j _ => ?_
    rw [GluedTetrahedra.CuspLoop.cornerCount, Int.cast_sum, ← neg_mul, ← sum_neg_distrib,
      Finset.filter_filter, Finset.sum_filter, Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rw [hi.2]; push_cast; ring
    · simp

end VertexLift

end SpineCalculus.OneLoop

end
