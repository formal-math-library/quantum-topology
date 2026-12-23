/-
Determinants of the bases of the spine complex.
-/
import Canon.Lemmas.SpineCalculus.OneLoop.FrameDeterminants
import Canon.Lemmas.SpineCalculus.OneLoop.Spine

/-!
# Determinants of bases

The null vectors of the ends and the axes of the edges, those of the corners of the faces, and
Lagrange's relations with lifts of the coordinates at the tetrahedra are bases of the chains in
the three degrees.  Up to sign their determinants are products of brackets, and the squared
brackets of the edges turn into the pair products of the tetrahedra by a flattening.

## Main results

* `SpineCalculus.OneLoop.VertexLift.frameDet_faceVec_sq`: the basis of the faces.
* `SpineCalculus.OneLoop.VertexLift.frameDet_edgeFrames`: the basis of the edges.
* `SpineCalculus.OneLoop.VertexLift.frameDet_relations`: the basis of the points.
* `SpineCalculus.OneLoop.VertexLift.prod_edgeBracket_sq`: the brackets of the edges by a flattening.
-/

noncomputable section

open Finset Equiv Matrix TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.OneLoop

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The listing of the three coordinates of a face by the corners of its first side. -/
def cornerListing : T.Face × Fin 3 ≃ FaceCorner T :=
  Equiv.ofBijective
    (fun q => ⟨(q.1, swap 3 (T.side (q.1, false)).2 q.2.castSucc), fun e =>
      (Fin.castSucc_ne_last q.2) ((swap 3 (T.side (q.1, false)).2).injective
        (e.trans (swap_apply_left 3 (T.side (q.1, false)).2).symm))⟩)
    ⟨fun q q' e => by
      obtain ⟨f, j⟩ := q
      obtain ⟨f', j'⟩ := q'
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, e⟩ := e
      exact Prod.ext rfl (Fin.castSucc_injective 3 ((swap 3 (T.side (f, false)).2).injective e)),
    fun x => by
      obtain ⟨⟨f, a⟩, ha⟩ := x
      have h3 : swap 3 (T.side (f, false)).2 a ≠ Fin.last 3 := fun e => ha
        ((swap 3 (T.side (f, false)).2).injective (e.trans (swap_apply_right _ _).symm))
      refine ⟨(f, (swap 3 (T.side (f, false)).2 a).castPred h3), Subtype.ext (Prod.ext rfl ?_)⟩
      simp⟩

/-- The corner at a coordinate of a face. -/
theorem coe_cornerListing (f : T.Face) (j : Fin 3) :
    (cornerListing (f, j) : FaceCorner T).1 = (f, swap 3 (T.side (f, false)).2 j.castSucc) :=
  rfl

/-- The ends of the edges count as their incidences. -/
theorem sum_cuspIncidence_smul (h : T.IsOrientedIdeal) (k : T.Cusp) {A : Type*} [AddCommGroup A]
    [Module ℂ A] (F : T.Edge → A) :
    ∑ e, (T.cuspIncidence k e : ℂ) • F e =
      open Classical in
        ∑ v : T.CuspVertex with CuspVertex.cusp T v = k, F (CuspVertex.edge T v) := by
  classical
  rw [sum_filter, ← Finset.sum_fiberwise univ (CuspVertex.edge T)]
  refine sum_congr rfl fun e _ => ?_
  obtain ⟨v, rfl⟩ := CuspVertex.edge_surjective e
  rw [CuspVertex.filter_edge, sum_pair (CuspVertex.opposite_ne h v).symm, CuspVertex.edge_opposite]
  obtain ⟨⟨⟨t, a, b⟩, hab⟩, rfl⟩ := Quot.mk_surjective v
  have hinc : T.cuspIncidence k (CuspVertex.edge T (T.vertexAt ⟨(t, a, b), hab⟩)) =
      (({a, b} : Finset (Fin 4)).filter fun i => T.cuspAt t i = k).card := rfl
  change (T.cuspIncidence k (CuspVertex.edge T (T.vertexAt ⟨(t, a, b), hab⟩)) : ℂ) • _ =
    (if T.cuspAt t a = k then _ else 0) + if T.cuspAt t b = k then _ else 0
  rw [hinc, card_filter, sum_pair hab]
  split_ifs <;> simp [two_smul]

namespace VertexLift

variable (V : VertexLift T)

/-- The product of the three pair products of a tetrahedron. -/
def pairTriple (t : T.Tet) : ℂ :=
  ∏ j, V.pairProd t j

/-- The brackets around a face of a tetrahedron by the coefficient of the opposite vertex. -/
theorem brk_triangle (t : T.Tet) (π : Perm (Fin 4)) :
    brk (V.vec t (π 0)) (V.vec t (π 1)) * brk (V.vec t (π 1)) (V.vec t (π 2)) *
        brk (V.vec t (π 2)) (V.vec t (π 0)) =
      -(((Perm.sign π : ℤ) : ℂ) * (V.pairTriple t * lagrangeCoeff (V.vec t) (π 3))) := by
  have h (i j : Fin 4) (hij : i ≠ j) := V.brk_ne_zero t (π i) (π j) (π.injective.ne hij)
  have h01 := h 0 1 (by decide)
  have h30 := h 3 0 (by decide)
  have h31 := h 3 1 (by decide)
  have h32 := h 3 2 (by decide)
  let σ₁ : Perm (Fin 4) := swap 2 3
  let σ₂ : Perm (Fin 4) := swap 0 1 * swap 1 2 * swap 2 3
  let σ₃ : Perm (Fin 4) := swap 0 2 * swap 2 3 * swap 1 3
  have hj : ∀ π : Perm (Fin 4),
      (leadingEdge (π * σ₁)).parameterIndex ≠ (leadingEdge (π * σ₂)).parameterIndex ∧
      (leadingEdge (π * σ₁)).parameterIndex ≠ (leadingEdge (π * σ₃)).parameterIndex ∧
      (leadingEdge (π * σ₂)).parameterIndex ≠ (leadingEdge (π * σ₃)).parameterIndex := by
    decide +kernel
  obtain ⟨a1, a2, a3⟩ := hj π
  have p1 := V.brk_mul_brk t (π * σ₁)
  have p2 := V.brk_mul_brk t (π * σ₂)
  have p3 := V.brk_mul_brk t (π * σ₃)
  have hsum : V.pairTriple t = V.pairProd t (leadingEdge (π * σ₁)).parameterIndex *
      V.pairProd t (leadingEdge (π * σ₂)).parameterIndex *
      V.pairProd t (leadingEdge (π * σ₃)).parameterIndex := by
    rw [pairTriple, show (univ : Finset (Fin 3)) = {(leadingEdge (π * σ₁)).parameterIndex,
        (leadingEdge (π * σ₂)).parameterIndex, (leadingEdge (π * σ₃)).parameterIndex} from
      (Finset.eq_univ_of_card _ (card_eq_three.2 ⟨_, _, _, a1, a2, a3, rfl⟩)).symm,
      prod_insert (by simp [a1, a2]), prod_insert (by simp [a3]), prod_singleton, mul_assoc]
  have hσ : ∀ σ ∈ ({σ₁, σ₂, σ₃} : Finset (Perm (Fin 4))), Perm.sign σ = -1 := by decide +kernel
  simp only [Perm.sign_mul, hσ σ₁ (by simp), hσ σ₂ (by simp), hσ σ₃ (by simp),
    Perm.mul_apply] at p1 p2 p3
  simp only [show σ₁ 0 = 0 by decide, show σ₁ 1 = 1 by decide, show σ₁ 2 = 3 by decide,
    show σ₁ 3 = 2 by decide, show σ₂ 0 = 1 by decide, show σ₂ 1 = 2 by decide,
    show σ₂ 2 = 3 by decide, show σ₂ 3 = 0 by decide, show σ₃ 0 = 2 by decide,
    show σ₃ 1 = 0 by decide, show σ₃ 2 = 3 by decide, show σ₃ 3 = 1 by decide] at p1 p2 p3
  have hs : ((Perm.sign π : ℤ) : ℂ) * ((Perm.sign π : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Perm.sign π) with e | e <;> simp [e]
  rw [hsum, lagrangeCoeff_perm, lagrangeCoeff,
    show (univ : Finset (Fin 4)).erase 3 = {0, 1, 2} by decide, prod_insert (by decide),
    prod_insert (by decide), prod_singleton]
  simp only [Function.comp_apply]
  push_cast at p1 p2 p3
  field_simp
  linear_combination
    (brk (V.vec t (π 1)) (V.vec t (π 2)) * brk (V.vec t (π 3)) (V.vec t (π 0)) *
      (brk (V.vec t (π 2)) (V.vec t (π 0)) * brk (V.vec t (π 3)) (V.vec t (π 1)))) * p1 +
    (-((Perm.sign π : ℤ) : ℂ) * V.pairProd t (leadingEdge (π * σ₁)).parameterIndex *
      (brk (V.vec t (π 2)) (V.vec t (π 0)) * brk (V.vec t (π 3)) (V.vec t (π 1)))) * p2 +
    (((Perm.sign π : ℤ) : ℂ) ^ 2 * V.pairProd t (leadingEdge (π * σ₁)).parameterIndex *
      V.pairProd t (leadingEdge (π * σ₂)).parameterIndex) * p3 +
    (-((Perm.sign π : ℤ) : ℂ) * V.pairProd t (leadingEdge (π * σ₁)).parameterIndex *
      V.pairProd t (leadingEdge (π * σ₂)).parameterIndex *
      V.pairProd t (leadingEdge (π * σ₃)).parameterIndex) * hs

/-- On glued sides the products with the coefficients are opposite. -/
theorem pairTriple_mul_lagrangeCoeff_neighbour (h : T.IsOrientedIdeal) (t : T.Tet) (b : Fin 4) :
    V.pairTriple (T.neighbourSide t b).1 *
        lagrangeCoeff (V.vec (T.neighbourSide t b).1) (T.neighbourSide t b).2 =
      -(V.pairTriple t * lagrangeCoeff (V.vec t) b) := by
  set π : Perm (Fin 4) := swap 3 b
  set g := T.gluingPerm t b with hg
  have h1 := V.brk_triangle t π
  have h2 := V.brk_triangle (T.neighbourSide t b).1 (g * π)
  have hne : ∀ i : Fin 4, i ≠ 3 → π i ≠ b := fun i hi e =>
    hi (π.injective (e.trans (swap_apply_left 3 b).symm))
  simp only [Perm.mul_apply] at h2
  rw [show π 3 = b from swap_apply_left 3 b] at h1 h2
  rw [hg, Perm.sign_mul, h.sign_gluingPerm, T.gluingPerm_apply_self] at h2
  have e : ∀ i j : Fin 4, i ≠ 3 → j ≠ 3 →
      brk (V.vec (T.neighbourSide t b).1 (T.gluingPerm t b (π i)))
          (V.vec (T.neighbourSide t b).1 (T.gluingPerm t b (π j))) =
        brk (V.vec t (π i)) (V.vec t (π j)) ∨
      brk (V.vec (T.neighbourSide t b).1 (T.gluingPerm t b (π i)))
          (V.vec (T.neighbourSide t b).1 (T.gluingPerm t b (π j))) =
        -brk (V.vec t (π i)) (V.vec t (π j)) := fun i j hi hj => by
    rcases V.sideMat_vec (t := t) (hne i hi) with e | e <;>
      rcases V.sideMat_vec (t := t) (hne j hj) with e' | e' <;> simp [e, e', brk_mulVec]
  have hT : brk (V.vec (T.neighbourSide t b).1 (T.gluingPerm t b (π 0)))
          (V.vec (T.neighbourSide t b).1 (T.gluingPerm t b (π 1))) *
        brk (V.vec (T.neighbourSide t b).1 (T.gluingPerm t b (π 1)))
          (V.vec (T.neighbourSide t b).1 (T.gluingPerm t b (π 2))) *
        brk (V.vec (T.neighbourSide t b).1 (T.gluingPerm t b (π 2)))
          (V.vec (T.neighbourSide t b).1 (T.gluingPerm t b (π 0))) =
      brk (V.vec t (π 0)) (V.vec t (π 1)) * brk (V.vec t (π 1)) (V.vec t (π 2)) *
        brk (V.vec t (π 2)) (V.vec t (π 0)) := by
    rcases V.sideMat_vec (t := t) (hne 0 (by decide)) with e | e <;>
      rcases V.sideMat_vec (t := t) (hne 1 (by decide)) with e' | e' <;>
      rcases V.sideMat_vec (t := t) (hne 2 (by decide)) with e'' | e'' <;>
      simp [e, e', e'', brk_mulVec]
  rw [hT, h1] at h2
  have hs : ((Perm.sign π : ℤ) : ℂ) ≠ 0 := by
    rcases Int.units_eq_one_or (Perm.sign π) with e | e <;> simp [e]
  refine mul_left_cancel₀ hs ?_
  push_cast at h2
  linear_combination -h2

open Classical in
/-- **The basis of the faces**: the null vectors of the corners. -/
theorem frameDet_faceVec_sq (h : T.IsOrientedIdeal) (σ : T.Face × Fin 3 ≃ FaceCorner T) :
    frameDet σ (fun x => V.faceVec (Pi.single x 1)) ^ 2 = ∏ t, V.pairTriple t ^ 2 := by
  let p : T.Tet × Fin 4 → ℂ := fun x => V.pairTriple x.1 * lagrangeCoeff (V.vec x.1) x.2
  let B : T.Face → Matrix (Fin 3) (Fin 3) ℂ := fun f => Matrix.of fun i j =>
    nullVec (V.vec (T.side (f, false)).1 (swap 3 (T.side (f, false)).2 j.castSucc)) i
  have hB : ∀ f, (B f).det ^ 2 = -(p (T.side (f, false)) * p (T.side (f, true))) := fun f => by
    set t := (T.side (f, false)).1
    set π := swap 3 (T.side (f, false)).2
    have hBdet : (B f).det = ((Perm.sign π : ℤ) : ℂ) * p (T.side (f, false)) := by
      rw [show B f = (Matrix.of ![nullVec (V.vec t (π 0)), nullVec (V.vec t (π 1)),
          nullVec (V.vec t (π 2))])ᵀ by ext i j; fin_cases j <;> rfl,
        det_transpose, det_nullVec, V.brk_triangle, neg_neg,
        show π 3 = (T.side (f, false)).2 from swap_apply_left _ _]
    have hp := V.pairTriple_mul_lagrangeCoeff_neighbour h t (T.side (f, false)).2
    rw [T.neighbourSide_side_false] at hp
    rw [hBdet, mul_pow, show p (T.side (f, true)) = -p (T.side (f, false)) from hp,
      neg_mul_eq_mul_neg,
      neg_neg, sq (p _)]
    rcases Int.units_eq_one_or (Perm.sign π) with e | e <;> simp [e]
  have heven : (-1 : ℂ) ^ Fintype.card T.Face = 1 := by
    have hc : Fintype.card T.Face * 2 = Fintype.card T.Tet * 4 := by
      simpa using Fintype.card_congr T.side
    rw [show Fintype.card T.Face = 2 * Fintype.card T.Tet by omega, pow_mul]
    simp
  rw [← frameDet_sq_congr σ cornerListing, frameDet_blocks cornerListing _ B fun f j y => ?_,
    ← prod_pow, prod_congr rfl fun f _ => hB f, prod_neg, card_univ, heven, one_mul]
  · rw [← Fintype.prod_congr (fun f => ∏ i, p (T.side (f, i))) _ fun f => by
      simp [mul_comm], ← Fintype.prod_prod_type' fun f i => p (T.side (f, i)),
      T.side.prod_comp p, Fintype.prod_prod_type]
    refine prod_congr rfl fun t _ => ?_
    simp only [p, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    have h01 := V.brk_ne_zero t 0 1 (by decide)
    have h02 := V.brk_ne_zero t 0 2 (by decide)
    have h31 := V.brk_ne_zero t 3 1 (by decide)
    have h03 := V.brk_ne_zero t 0 3 (by decide)
    have h12 := V.brk_ne_zero t 1 2 (by decide)
    have h23 := V.brk_ne_zero t 2 3 (by decide)
    simp only [Fin.prod_univ_four, lagrangeCoeff, pairTriple, Fin.prod_univ_three, pairProd,
      show (univ : Finset (Fin 4)).erase 0 = {1, 2, 3} by decide,
      show (univ : Finset (Fin 4)).erase 1 = {0, 2, 3} by decide,
      show (univ : Finset (Fin 4)).erase 2 = {0, 1, 3} by decide,
      show (univ : Finset (Fin 4)).erase 3 = {0, 1, 2} by decide]
    simp [brk_swap (V.vec t 1) (V.vec t 0), brk_swap (V.vec t 2) (V.vec t 0),
      brk_swap (V.vec t 3) (V.vec t 0), brk_swap (V.vec t 2) (V.vec t 1),
      brk_swap (V.vec t 3) (V.vec t 2), brk_swap (V.vec t 1) (V.vec t 3)]
    field_simp
  · obtain ⟨g, i⟩ := y
    simp only [faceVec, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    by_cases hg : g = f
    · subst hg
      rw [Fintype.sum_eq_single (swap 3 (T.side (g, false)).2 j.castSucc) fun a ha => ?_]
      · have hne := coe_cornerListing g j ▸ (cornerListing (g, j)).2
        simp only at hne
        simp [B, hne, Pi.single_apply, Subtype.ext_iff, coe_cornerListing]
      · simp [Subtype.ext_iff, coe_cornerListing, ha]
    · rw [if_neg hg]
      refine sum_eq_zero fun a _ => ?_
      simp [Subtype.ext_iff, coe_cornerListing, hg]

/-- The bracket of an edge at its base wedge. -/
def edgeBracket (e : T.Edge) : ℂ :=
  brk (V.vec (baseWedge e).1 ((baseWedge e).2.1 0)) (V.vec (baseWedge e).1 ((baseWedge e).2.1 1))

/-- The brackets of the edges do not vanish. -/
theorem edgeBracket_ne_zero (e : T.Edge) : V.edgeBracket e ≠ 0 :=
  V.brk_ne_zero _ _ _ ((baseWedge e).2.1.injective.ne (by decide))

open Classical in
/-- The vector on the edges with an axis at one of them. -/
def axisChain (e : T.Edge) : T.Edge × Fin 3 → ℂ := fun p =>
  if p.1 = e then axisVec (V.vec (baseWedge e).1 ((baseWedge e).2.1 0))
    (V.vec (baseWedge e).1 ((baseWedge e).2.1 1)) p.2 else 0

open Classical in
/-- The basis of the ends and the axes. -/
def edgeFrames (E : T.Tet ≃ T.Edge) : T.CuspVertex ⊕ T.Tet → T.Edge × Fin 3 → ℂ :=
  Sum.elim (fun v => V.vertexVec (Pi.single v 1)) fun t => V.axisChain (E t)

/-- The listing of the coordinates of the edges by the ends and the axes. -/
def frameListing (h : T.IsOrientedIdeal) (E : T.Tet ≃ T.Edge) :
    T.Edge × Fin 3 ≃ T.CuspVertex ⊕ T.Tet :=
  Equiv.ofBijective
    (fun q => ![Sum.inl (edgeVertex q.1), Sum.inl (CuspVertex.opposite T (edgeVertex q.1)),
      Sum.inr (E.symm q.1)] q.2)
    ⟨fun q q' e => by
      obtain ⟨d, i⟩ := q
      obtain ⟨d', i'⟩ := q'
      have hd : d = d' := by
        fin_cases i <;> fin_cases i' <;> simp at e <;>
          first
          | exact e
          | simpa [CuspVertex.edge_opposite, edge_edgeVertex] using congrArg (CuspVertex.edge T) e
      subst hd
      fin_cases i <;> fin_cases i' <;>
        simp [(CuspVertex.opposite_ne h _), (CuspVertex.opposite_ne h _).symm] at e ⊢,
    fun x => by
      rcases x with v | t
      · rcases CuspVertex.eq_or_opposite (edge_edgeVertex (CuspVertex.edge T v)) with hv | hv
        · exact ⟨(CuspVertex.edge T v, 0), by simp [← hv]⟩
        · exact ⟨(CuspVertex.edge T v, 1), by simp [← hv]⟩
      · exact ⟨(E t, 2), by simp⟩⟩

/-- The vector at a coordinate of an edge. -/
theorem frameListing_apply (h : T.IsOrientedIdeal) (E : T.Tet ≃ T.Edge) (q : T.Edge × Fin 3) :
    frameListing h E q = ![Sum.inl (edgeVertex q.1),
      Sum.inl (CuspVertex.opposite T (edgeVertex q.1)), Sum.inr (E.symm q.1)] q.2 :=
  rfl

open Classical in
/-- **The basis of the edges**: the null vectors of the ends and the axes. -/
theorem frameDet_edgeFrames (h : T.IsOrientedIdeal) (E : T.Tet ≃ T.Edge) :
    frameDet (frameListing h E) (V.edgeFrames E) = ∏ e, V.edgeBracket e ^ 2 := by
  classical
  let B : T.Edge → Matrix (Fin 3) (Fin 3) ℂ := fun e => (Matrix.of
    ![nullVec (V.vec (baseWedge e).1 ((baseWedge e).2.1 0)),
      -nullVec (V.vec (baseWedge e).1 ((baseWedge e).2.1 1)),
      axisVec (V.vec (baseWedge e).1 ((baseWedge e).2.1 0))
        (V.vec (baseWedge e).1 ((baseWedge e).2.1 1))])ᵀ
  rw [frameDet_blocks (frameListing h E) _ B fun e j y => ?_]
  · refine prod_congr rfl fun e _ => ?_
    rw [det_transpose,
      show Matrix.of ![nullVec (V.vec (baseWedge e).1 ((baseWedge e).2.1 0)),
          -nullVec (V.vec (baseWedge e).1 ((baseWedge e).2.1 1)),
          axisVec (V.vec (baseWedge e).1 ((baseWedge e).2.1 0))
            (V.vec (baseWedge e).1 ((baseWedge e).2.1 1))] =
        (Matrix.of ![nullVec (V.vec (baseWedge e).1 ((baseWedge e).2.1 0)),
          nullVec (V.vec (baseWedge e).1 ((baseWedge e).2.1 1)),
          axisVec (V.vec (baseWedge e).1 ((baseWedge e).2.1 0))
            (V.vec (baseWedge e).1 ((baseWedge e).2.1 1))]).updateRow 1
          ((-1 : ℂ) • nullVec (V.vec (baseWedge e).1 ((baseWedge e).2.1 1))) by
        ext i j; fin_cases i <;> simp [updateRow_apply],
      det_updateRow_smul, show (Matrix.of ![nullVec (V.vec (baseWedge e).1 ((baseWedge e).2.1 0)),
          nullVec (V.vec (baseWedge e).1 ((baseWedge e).2.1 1)),
          axisVec (V.vec (baseWedge e).1 ((baseWedge e).2.1 0))
            (V.vec (baseWedge e).1 ((baseWedge e).2.1 1))]).updateRow 1
          (nullVec (V.vec (baseWedge e).1 ((baseWedge e).2.1 1))) =
        Matrix.of ![nullVec (V.vec (baseWedge e).1 ((baseWedge e).2.1 0)),
          nullVec (V.vec (baseWedge e).1 ((baseWedge e).2.1 1)),
          axisVec (V.vec (baseWedge e).1 ((baseWedge e).2.1 0))
            (V.vec (baseWedge e).1 ((baseWedge e).2.1 1))] by
        ext i j; fin_cases i <;> simp [updateRow_apply],
      det_nullVec_axisVec _ _ (V.edgeBracket_ne_zero e)]
    simp [edgeBracket]
  · obtain ⟨d, i⟩ := y
    have hne : ∀ v, CuspVertex.edge T v ≠ d →
        edgeVertex d ≠ v ∧ CuspVertex.opposite T (edgeVertex d) ≠ v := fun v hv =>
      ⟨fun e => hv (by rw [← e, edge_edgeVertex]),
        fun e => hv (by rw [← e, CuspVertex.edge_opposite, edge_edgeVertex])⟩
    by_cases hd : d = e
    · subst hd
      fin_cases j <;> simp [frameListing_apply, edgeFrames, vertexVec, axisChain, B,
        Pi.single_apply,
        CuspVertex.opposite_ne h (edgeVertex d), (CuspVertex.opposite_ne h (edgeVertex d)).symm]
    · have h1 := hne (edgeVertex e) (by rw [edge_edgeVertex]; exact Ne.symm hd)
      have h2 := hne (CuspVertex.opposite T (edgeVertex e))
        (by rw [CuspVertex.edge_opposite, edge_edgeVertex]; exact Ne.symm hd)
      fin_cases j <;> simp [frameListing_apply, edgeFrames, vertexVec, axisChain, B,
        Pi.single_apply,
        hd, h1.1, h1.2, h2.1, h2.2]

/-- The coefficients of a coordinate vector in the null vectors of the last three vertices. -/
def lift (t : T.Tet) (j : Fin 3) : Fin 4 → ℂ :=
  Fin.cons 0 fun i => (Matrix.of fun a b : Fin 3 => nullVec (V.vec t b.succ) a)⁻¹ i j

/-- The determinant of the null vectors of the last three vertices. -/
theorem det_lastThree (t : T.Tet) :
    (Matrix.of fun a b : Fin 3 => nullVec (V.vec t b.succ) a).det =
      -(brk (V.vec t 1) (V.vec t 2) * brk (V.vec t 2) (V.vec t 3) *
        brk (V.vec t 3) (V.vec t 1)) := by
  rw [show (Matrix.of fun a b : Fin 3 => nullVec (V.vec t b.succ) a) = (Matrix.of
      ![nullVec (V.vec t 1), nullVec (V.vec t 2), nullVec (V.vec t 3)])ᵀ by
    ext i j; fin_cases j <;> rfl, det_transpose, det_nullVec]

/-- The lift of a coordinate vector gives it. -/
theorem sum_lift_smul_nullVec (t : T.Tet) (j : Fin 3) :
    ∑ a, V.lift t j a • nullVec (V.vec t a) = Pi.single j 1 := by
  have hN : IsUnit (Matrix.of fun a b : Fin 3 => nullVec (V.vec t b.succ) a).det := by
    rw [det_lastThree, isUnit_iff_ne_zero, neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero (V.brk_ne_zero t _ _ (by decide))
      (V.brk_ne_zero t _ _ (by decide))) (V.brk_ne_zero t _ _ (by decide))
  funext i
  have := congrFun (congrFun (Matrix.mul_nonsing_inv _ hN) i) j
  rw [mul_apply] at this
  simp only [of_apply] at this
  rw [Finset.sum_apply, Fin.sum_univ_succ]
  simp [lift, Pi.single_apply, ← one_apply, ← this, mul_comm]

open Classical in
/-- The basis of the relations and the lifts. -/
def pointBasis : T.Tet ⊕ T.Tet × Fin 3 → T.Tet × Fin 4 → ℂ :=
  Sum.elim (fun t => place t (V.relation t)) fun q => place q.1 (V.lift q.1 q.2)

open Classical in
/-- **The basis of the points**: the relations and the lifts. -/
theorem frameDet_relations (σ : T.Tet × Fin 4 ≃ T.Tet ⊕ T.Tet × Fin 3) :
    frameDet σ V.pointBasis ^ 2 = ∏ t, ((V.pairProd t 1 * V.pairProd t 2) ^ 2)⁻¹ := by
  classical
  let σ₀ : T.Tet × Fin 4 ≃ T.Tet ⊕ T.Tet × Fin 3 :=
    { toFun := fun q => Fin.cases (Sum.inl q.1) (fun j => Sum.inr (q.1, j)) q.2
      invFun := Sum.elim (fun t => (t, 0)) fun q => (q.1, q.2.succ)
      left_inv := fun q => by
        obtain ⟨t, a⟩ := q
        cases a using Fin.cases <;> simp
      right_inv := fun x => by rcases x with t | q <;> simp }
  let B : T.Tet → Matrix (Fin 4) (Fin 4) ℂ := fun t =>
    Matrix.of fun a b => Fin.cases (V.relation t a) (fun j => V.lift t j a) b
  rw [← frameDet_sq_congr σ σ₀, frameDet_blocks σ₀ _ B fun t b y => ?_, ← prod_pow]
  · refine prod_congr rfl fun t _ => ?_
    have hdet : (B t).det = V.relation t 0 *
        ((Matrix.of fun a b : Fin 3 => nullVec (V.vec t b.succ) a)⁻¹).det := by
      rw [det_succ_row_zero, Fin.sum_univ_succ]
      simp [B, lift, submatrix]
      exact Or.inl (by rw [← Ring.inverse_eq_inv', ← det_nonsing_inv]; rfl)
    have h01 := V.brk_ne_zero t 0 1 (by decide)
    have h02 := V.brk_ne_zero t 0 2 (by decide)
    have h31 := V.brk_ne_zero t 3 1 (by decide)
    have h03 := V.brk_ne_zero t 0 3 (by decide)
    have h12 := V.brk_ne_zero t 1 2 (by decide)
    have h23 := V.brk_ne_zero t 2 3 (by decide)
    rw [hdet, det_nonsing_inv, det_lastThree, Ring.inverse_eq_inv']
    simp [relation, lagrangeCoeff, pairProd,
      show (univ : Finset (Fin 4)).erase 0 = {1, 2, 3} by decide]
    field_simp
  · obtain ⟨u, a⟩ := y
    by_cases hu : u = t
    · subst hu
      cases b using Fin.cases <;> simp [σ₀, B, pointBasis, place_apply]
    · cases b using Fin.cases <;> simp [σ₀, pointBasis, place_apply, hu]

/-- **The brackets of the edges by a flattening**. -/
theorem prod_edgeBracket_sq (f : T.Tet → Fin 3 → ℤ)
    (hf : ∀ e, ∑ t, ∑ j, (T.edgeCount e t j : ℤ) * f t j = 2) :
    (∏ e, V.edgeBracket e ^ 2) ^ 2 = ∏ t, ∏ j, (V.pairProd t j ^ 2) ^ f t j := by
  classical
  obtain ⟨c, hc⟩ := T.exists_edgeLift (fun t a b => brk (V.vec t a) (V.vec t b) ^ 2)
    (fun t a b _ => by simp only [brk_swap (V.vec t a) (V.vec t b), neg_sq]) fun g a b _ ha hb => by
      rcases V.mat_vec g a ha with e | e <;> rcases V.mat_vec g b hb with e' | e' <;>
        rw [← brk_mulVec (V.vec (T.side (g, false)).1 a) (V.vec (T.side (g, false)).1 b) (V.mat g),
          e, e'] <;> simp
  have hbase : ∀ e, c e = V.edgeBracket e ^ 2 := fun e => by
    set s := baseWedge e
    have hs : s.2.1 0 ≠ s.2.1 1 := s.2.1.injective.ne (by decide)
    have he : e = T.joinEdge s.1 (s.2.1 0) (s.2.1 1) := by
      conv_lhs => rw [← edge_edgeVertex e]
      rw [edgeVertex, CuspVertex.edge_vertexAt]
      exact congrArg (T.edge _)
        (Subtype.ext (by simp [Wedge.corner, TetEdge.join, TetEdge.mk', hs, s]))
    rw [congrArg c he, hc _ _ _ hs]
    rfl
  have hc0 : ∀ e, c e ≠ 0 := fun e => by
    rw [hbase]
    exact pow_ne_zero 2 (V.edgeBracket_ne_zero e)
  calc (∏ e, V.edgeBracket e ^ 2) ^ 2
      = ∏ e, c e ^ ∑ t, ∑ j, (T.edgeCount e t j : ℤ) * f t j := by
        rw [← prod_pow]
        exact prod_congr rfl fun e _ => by rw [hf, zpow_two, hbase, sq]
    _ = _ := by
      rw [prod_zpow_edgeSum T c hc0]
      refine prod_congr rfl fun t _ => prod_congr rfl fun j _ => ?_
      congr 1
      let p : Fin 3 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3)]
      let q : Fin 3 → Fin 4 × Fin 4 := ![(2, 3), (3, 1), (1, 2)]
      have key : ∀ j, ({s | s.parameterIndex = j} : Finset TetEdge) =
          {TetEdge.join (p j).1 (p j).2, TetEdge.join (q j).1 (q j).2} ∧
          TetEdge.join (p j).1 (p j).2 ≠ TetEdge.join (q j).1 (q j).2 ∧
          (p j).1 ≠ (p j).2 ∧ (q j).1 ≠ (q j).2 := by decide +kernel
      obtain ⟨k1, k2, k3, k4⟩ := key j
      rw [k1, prod_pair k2]
      change c (T.joinEdge t _ _) * c (T.joinEdge t _ _) = _
      rw [hc t _ _ k3, hc t _ _ k4, ← mul_pow]
      fin_cases j <;> simp [p, q, pairProd]

end VertexLift

end SpineCalculus.OneLoop

end
