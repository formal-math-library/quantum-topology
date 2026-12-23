/-
Edge weights corrected by corner weights.
-/
import Canon.Lemmas.ThreeDIndex.CuspKernel
import Canon.Lemmas.ThreeDIndex.Gluing
import Canon.ThreeDIndex.NormalMulticurve

/-!
# Edge weights corrected by corner weights

Values `k` at the edges and `w` at the corners give every edge `{a, b}` of a tetrahedron the value
`k + w a b + w b a`.  When the sums on the three pairs of opposite edges agree, the defect
`e a b + e a c - e b c` depends only on the vertex `a`, and, if the side differences of `w` are
opposite on glued sides, `2 w a c` minus the defect at `a` descends to the vertices of the cusp
triangulation.
-/

noncomputable section

open Finset Equiv

namespace SpineCalculus

open TuraevViro TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {A : Type*} [AddCommGroup A]

/-- The value at the edge `{a, b}` of a tetrahedron of weights at edges and corners. -/
def cornerEdgeWeight (k : T.Edge → A) (w : T.Tet → Fin 4 → Fin 4 → A) (t : T.Tet) (a b : Fin 4) :
    A :=
  k (T.joinEdge t a b) + (w t a b + w t b a)

/-- The sum of values at the edges `{a, b}` over the pair of opposite edges with parameter `j`. -/
def oppositeSum (e : T.Tet → Fin 4 → Fin 4 → A) (t : T.Tet) (j : Fin 3) : A :=
  e t 0 (![1, 2, 3] j) + e t (![2, 1, 1] j) (![3, 3, 2] j)

/-- The defect of edge values at a vertex of a tetrahedron. -/
def vertexDefect (e : T.Tet → Fin 4 → Fin 4 → A) (t : T.Tet) : Fin 4 → A :=
  ![e t 0 1 + e t 0 2 - e t 1 2, e t 0 1 + e t 1 2 - e t 0 2, e t 0 2 + e t 1 2 - e t 0 1,
    e t 0 3 + e t 1 3 - e t 0 1]

/-- The value at an edge does not depend on the order of its ends. -/
theorem cornerEdgeWeight_comm (k : T.Edge → A) (w : T.Tet → Fin 4 → Fin 4 → A) (t : T.Tet)
    (a b : Fin 4) : cornerEdgeWeight k w t a b = cornerEdgeWeight k w t b a := by
  simp only [cornerEdgeWeight, joinEdge, TetEdge.join_comm a b, add_comm (w t a b)]

/-- With equal opposite sums the defect can be read off from any two other vertices. -/
theorem vertexDefect_eq {e : T.Tet → Fin 4 → Fin 4 → A} (hs : ∀ t a b, e t a b = e t b a)
    {t : T.Tet} (he : ∀ j, oppositeSum e t j = oppositeSum e t 1) {a b c : Fin 4} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : vertexDefect e t a = e t a b + e t a c - e t b c := by
  have h0 : e t 0 1 + e t 2 3 = e t 0 2 + e t 1 3 := he 0
  have h2 : e t 0 3 + e t 1 2 = e t 0 2 + e t 1 3 := he 2
  have e23 : e t 2 3 = e t 0 2 + e t 1 3 - e t 0 1 := eq_sub_of_add_eq' h0
  have e12 : e t 1 2 = e t 0 2 + e t 1 3 - e t 0 3 := eq_sub_of_add_eq' h2
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first
    | exact absurd rfl hab
    | exact absurd rfl hac
    | exact absurd rfl hbc
    | (simp only [vertexDefect, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hs t 1 0, hs t 2 0,
          hs t 3 0, hs t 2 1, hs t 3 1, hs t 3 2, e23, e12]
       try abel)

/-- Twice the value at an edge is the sum of the defects at its ends. -/
theorem vertexDefect_add {e : T.Tet → Fin 4 → Fin 4 → A} (hs : ∀ t a b, e t a b = e t b a)
    {t : T.Tet} (he : ∀ j, oppositeSum e t j = oppositeSum e t 1) {a b : Fin 4} (hab : a ≠ b) :
    2 • e t a b = vertexDefect e t a + vertexDefect e t b := by
  obtain ⟨c, hac, hbc⟩ := (by decide : ∀ a b : Fin 4, ∃ c, a ≠ c ∧ b ≠ c) a b
  rw [vertexDefect_eq hs he hab hac hbc, vertexDefect_eq hs he hab.symm hbc hac, hs t b a]
  abel

/-- **The corrected defect descends to the vertices of the cusp triangulation.** -/
theorem two_nsmul_sub_vertexDefect_glue (w : T.Tet → Fin 4 → Fin 4 → A)
    (hw : ∀ (f : T.Face) (π : Perm (Fin 4)), Perm.sign π = 1 → π 1 = (T.side (f, false)).2 →
      w (T.side (f, true)).1 (T.perm f (π 0)) (T.perm f (π 3)) -
          w (T.side (f, true)).1 (T.perm f (π 0)) (T.perm f (π 2)) =
        -(w (T.side (f, false)).1 (π 0) (π 2) - w (T.side (f, false)).1 (π 0) (π 3)))
    (k : T.Edge → A)
    (hk : ∀ t j, oppositeSum (cornerEdgeWeight k w) t j = oppositeSum (cornerEdgeWeight k w) t 1)
    (f : T.Face) {a c : Fin 4} (hac : a ≠ c) (ha : a ≠ (T.side (f, false)).2)
    (hc : c ≠ (T.side (f, false)).2) :
    2 • w (T.side (f, true)).1 (T.perm f a) (T.perm f c) -
        vertexDefect (cornerEdgeWeight k w) (T.side (f, true)).1 (T.perm f a) =
      2 • w (T.side (f, false)).1 a c -
        vertexDefect (cornerEdgeWeight k w) (T.side (f, false)).1 a := by
  obtain ⟨π, hπ, rfl, hb⟩ := exists_even_ordering a _ ha
  have hn : ∀ i, i ≠ 1 → π i ≠ (T.side (f, false)).2 := fun i hi => hb ▸ π.injective.ne hi
  have r1 := hw f π hπ hb
  have r2 := hw f (π * (swap 0 2 * swap 2 3))
    (by rw [Perm.sign_mul, Perm.sign_mul, hπ, Perm.sign_swap (by decide),
      Perm.sign_swap (by decide)]; rfl) (by rw [← hb]; rfl)
  have r3 := hw f (π * (swap 2 3 * swap 0 2))
    (by rw [Perm.sign_mul, Perm.sign_mul, hπ, Perm.sign_swap (by decide),
      Perm.sign_swap (by decide)]; rfl) (by rw [← hb]; rfl)
  simp only [Perm.mul_apply,
    show (swap (0 : Fin 4) 2) ((swap (2 : Fin 4) 3) 0) = 2 by decide,
    show (swap (0 : Fin 4) 2) ((swap (2 : Fin 4) 3) 2) = 3 by decide,
    show (swap (0 : Fin 4) 2) ((swap (2 : Fin 4) 3) 3) = 0 by decide,
    show (swap (2 : Fin 4) 3) ((swap (0 : Fin 4) 2) 0) = 3 by decide,
    show (swap (2 : Fin 4) 3) ((swap (0 : Fin 4) 2) 2) = 0 by decide,
    show (swap (2 : Fin 4) 3) ((swap (0 : Fin 4) 2) 3) = 2 by decide] at r2 r3
  have i := (T.perm f).injective
  have h02 : π 0 ≠ π 2 := π.injective.ne (by decide)
  have h03 : π 0 ≠ π 3 := π.injective.ne (by decide)
  have h23 : π 2 ≠ π 3 := π.injective.ne (by decide)
  have hs := cornerEdgeWeight_comm k w
  rw [vertexDefect_eq hs (hk _) h02 h03 h23,
    vertexDefect_eq hs (hk _) (i.ne h02) (i.ne h03) (i.ne h23)]
  simp only [cornerEdgeWeight, T.joinEdge_glue f h02 ha (hn 2 (by decide)),
    T.joinEdge_glue f h03 ha (hn 3 (by decide)),
    T.joinEdge_glue f h23 (hn 2 (by decide)) (hn 3 (by decide))]
  rw [sub_eq_iff_eq_add] at r1 r2 r3
  obtain rfl | rfl : c = π 2 ∨ c = π 3 := by
    obtain ⟨i, rfl⟩ := π.surjective c
    rw [← hb] at hc
    fin_cases i <;> simp_all
  · simp only [r1, r2, r3]
    abel
  · simp only [r1, r2, r3]
    abel

/-- Twice the side differences of `w` are differences of a function on cusp vertices. -/
theorem exists_cuspVertex_lift (w : T.Tet → Fin 4 → Fin 4 → A)
    (hw : ∀ (f : T.Face) (π : Perm (Fin 4)), Perm.sign π = 1 → π 1 = (T.side (f, false)).2 →
      w (T.side (f, true)).1 (T.perm f (π 0)) (T.perm f (π 3)) -
          w (T.side (f, true)).1 (T.perm f (π 0)) (T.perm f (π 2)) =
        -(w (T.side (f, false)).1 (π 0) (π 2) - w (T.side (f, false)).1 (π 0) (π 3)))
    (k : T.Edge → A)
    (hk : ∀ t j, oppositeSum (cornerEdgeWeight k w) t j =
      oppositeSum (cornerEdgeWeight k w) t 1) :
    ∃ v : T.CuspVertex → A, ∀ t a c (h : a ≠ c),
      v (T.vertexAt ⟨(t, a, c), h⟩) = 2 • w t a c - vertexDefect (cornerEdgeWeight k w) t a := by
  refine ⟨Quot.lift (fun x : T.Corner => 2 • w x.1.1 x.1.2.1 x.1.2.2 -
    vertexDefect (cornerEdgeWeight k w) x.1.1 x.1.2.1) ?_, fun t a c h => rfl⟩
  rintro ⟨⟨t, a, c⟩, hx⟩ ⟨y, hy'⟩ ⟨f, rfl, ha, hc, rfl⟩
  exact (two_nsmul_sub_vertexDefect_glue w hw k hk f hx ha hc).symm

/-- If twice every corner weight vanishes and all vertices form one class, twice every edge weight
is one constant. -/
theorem exists_two_nsmul_eq (hcusp : ∃ x, ∀ y, Relation.EqvGen T.VertexStep x y)
    (w : T.Tet → Fin 4 → Fin 4 → A) (hw2 : ∀ t a b, 2 • w t a b = 0)
    (hw : ∀ (f : T.Face) (π : Perm (Fin 4)), Perm.sign π = 1 → π 1 = (T.side (f, false)).2 →
      w (T.side (f, true)).1 (T.perm f (π 0)) (T.perm f (π 3)) -
          w (T.side (f, true)).1 (T.perm f (π 0)) (T.perm f (π 2)) =
        -(w (T.side (f, false)).1 (π 0) (π 2) - w (T.side (f, false)).1 (π 0) (π 3)))
    (k : T.Edge → A)
    (hk : ∀ t j, oppositeSum (cornerEdgeWeight k w) t j =
      oppositeSum (cornerEdgeWeight k w) t 1) :
    ∃ d : A, ∀ e, 2 • k e = 2 • d := by
  set D : T.Tet × Fin 4 → A := fun x => vertexDefect (cornerEdgeWeight k w) x.1 x.2
  have hstep : ∀ x y, T.VertexStep x y → D x = D y := by
    rintro ⟨t, a⟩ _ ⟨f, rfl, ha, rfl⟩
    obtain ⟨c, hac, hco⟩ :=
      (by decide : ∀ a o : Fin 4, a ≠ o → ∃ c, a ≠ c ∧ c ≠ o) a _ ha
    have := two_nsmul_sub_vertexDefect_glue w hw k hk f hac ha hco
    rw [hw2, hw2, zero_sub, zero_sub, neg_inj] at this
    exact this.symm
  obtain ⟨x, hx⟩ := hcusp
  have hconst : ∀ y, D y = D x := fun y => by
    simpa [Quot.lift] using
      (congrArg (Quot.lift D hstep) (Quot.eqvGen_sound (hx y))).symm
  refine ⟨D x, fun e => ?_⟩
  obtain ⟨t, a, b, hab, rfl⟩ := T.exists_joinEdge e
  have h := vertexDefect_add (cornerEdgeWeight_comm k w) (hk t) hab
  rw [cornerEdgeWeight, nsmul_add, nsmul_add, hw2, hw2, add_zero, add_zero] at h
  rw [h, two_nsmul]
  exact congrArg₂ (· + ·) (hconst (t, a)) (hconst (t, b))

end SpineCalculus

end
