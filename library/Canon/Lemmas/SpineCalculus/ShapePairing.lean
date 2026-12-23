/-
The symplectic pairing of the rows of edges and cusp curves of an ideal triangulation.
-/
import Canon.Lemmas.SpineCalculus.Peripheral.CycleLaws
import Canon.Lemmas.ThreeDIndex.CuspKernel
import Canon.Lemmas.ThreeDIndex.EssentialRep
import Canon.ThreeDIndex.NormalMulticurve

/-!
# The symplectic pairing of edge rows and turning rows

The rows `(x, x', x'')` of an ideal triangulation carry the pairing
`ω(x, y) = ∑ (x - x') (y'' - y') - (x'' - x') (y - y')` of Neumann and Zagier, which is
`A Bᵀ - B Aᵀ` on rows.  Against the turning row of corner weights it is the sum, over the sides of
the truncation triangles, of the entry at the opposite corner times the flux through the side.
So it reduces to one vanishing: a cycle of fluxes pairs to zero with a function of the sides that
is a weight of the triangles plus one agreeing on glued sides.  The rows of edges and the
difference between the turning row of a cycle and its corner weights are of that form.

## Main results

* `SpineCalculus.shapePairing_turningRow`: the pairing against a turning row.
* `SpineCalculus.shapePairing_edgeCount_turningRow`, `SpineCalculus.shapePairing_edgeCount`: edge
  rows pair to zero with cycles on the cusps and with each other.
* `SpineCalculus.shapePairing_turningRow_turningRow`: the pairing of two cycles on the cusps.
* `SpineCalculus.turningRow_loopWeight`, `SpineCalculus.sideFlux_loopWeight`: the row and the flux
  of a normal loop from its corner weights.

## See more

* W. D. Neumann, *Combinatorics of triangulations and the Chern–Simons invariant*, Theorem 4.1.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus

/-- The pairing of two rows of entries at the three pairs of opposite edges of each tetrahedron,
`∑ (x 0 - x 1) (y 2 - y 1) - (x 2 - x 1) (y 0 - y 1)`. -/
def shapePairing {ι : Type*} [Fintype ι] (x y : ι → Fin 3 → ℤ) : ℤ :=
  ∑ t, ((x t 0 - x t 1) * (y t 2 - y t 1) - (x t 2 - x t 1) * (y t 0 - y t 1))

/-- The pairing is antisymmetric. -/
theorem shapePairing_swap {ι : Type*} [Fintype ι] (x y : ι → Fin 3 → ℤ) :
    shapePairing y x = -shapePairing x y := by
  rw [shapePairing, shapePairing, ← sum_neg_distrib]
  exact sum_congr rfl fun t _ => by ring

/-- A row pairs to zero with itself. -/
theorem shapePairing_self {ι : Type*} [Fintype ι] (x : ι → Fin 3 → ℤ) :
    shapePairing x x = 0 := by
  rw [shapePairing]
  exact sum_eq_zero fun t _ => by ring

/-- The vertex joined to `a` by the edge of type `j`. -/
def typePartner (j : Fin 3) (a : Fin 4) : Fin 4 :=
  ![![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] j a

/-- The type of the edge from a vertex to its partner. -/
theorem parameterIndex_join_typePartner : ∀ j a,
    (TetEdge.join a (typePartner j a)).parameterIndex = j := by
  decide

/-- A sum over the vertices is the term at one of them and those at its three partners. -/
theorem sum_eq_add_typePartner {R : Type*} [AddCommGroup R] (F : Fin 4 → R) (a : Fin 4) :
    ∑ b, F b = F a + (F (typePartner 0 a) + F (typePartner 1 a) + F (typePartner 2 a)) := by
  have key : ∀ a, ∃ π : Perm (Fin 4), π 0 = a ∧ π 1 = typePartner 0 a ∧ π 2 = typePartner 1 a ∧
      π 3 = typePartner 2 a := by decide +kernel
  obtain ⟨π, h0, h1, h2, h3⟩ := key a
  rw [← Equiv.sum_comp π F, Fin.sum_univ_four, h0, h1, h2, h3]
  abel

/-- A vertex is not its own partner. -/
theorem ne_typePartner : ∀ j a, a ≠ typePartner j a := by
  decide

/-- The leading vertices of an ordering are partners for the type of their edge. -/
theorem typePartner_leadingEdge : ∀ π : Perm (Fin 4),
    typePartner (leadingEdge π).parameterIndex (π 0) = π 1 := by
  decide +kernel

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The turning row of corner weights: their sum over the four corners of each type in a
tetrahedron. -/
def turningRow (w : T.Tet → Fin 4 → Fin 4 → ℤ) (t : T.Tet) (j : Fin 3) : ℤ :=
  ∑ a, w t a (typePartner j a)

/-- The flux on the side opposite to the corner of a given type. -/
theorem sideFlux_typePartner (w : T.Tet → Fin 4 → Fin 4 → ℤ) (t : T.Tet) (j : Fin 3)
    (a : Fin 4) :
    T.sideFlux w t a (typePartner j a) =
      w t a (typePartner (j + 1) a) - w t a (typePartner (j + 2) a) := by
  have key : ∀ j : Fin 3, ∀ a, ∃ π : Perm (Fin 4), Perm.sign π = 1 ∧ π 0 = a ∧
      π 1 = typePartner j a ∧ π 2 = typePartner (j + 1) a ∧ π 3 = typePartner (j + 2) a := by
    decide +kernel
  obtain ⟨π, hπ, h0, h1, h2, h3⟩ := key j a
  rw [← h2, ← h3, ← h1, ← h0]
  exact sideFlux_eq w t π hπ

/-- No flux is recorded on the diagonal. -/
theorem sideFlux_self (w : T.Tet → Fin 4 → Fin 4 → ℤ) (t : T.Tet) (a : Fin 4) :
    T.sideFlux w t a a = 0 := by
  refine sum_eq_zero fun π hπ => ?_
  simp only [mem_filter, mem_univ, true_and] at hπ
  exact absurd (π.injective (hπ.2.1.trans hπ.2.2.symm)) (by decide)

/-- The pairing against a turning row is minus the sum, over the sides of the truncation
triangles, of the entry at the opposite corner times the flux through the side. -/
theorem shapePairing_turningRow (x : T.Tet → Fin 3 → ℤ) (w : T.Tet → Fin 4 → Fin 4 → ℤ) :
    shapePairing x (turningRow w) =
      -∑ t, ∑ a, ∑ b, x t (TetEdge.join a b).parameterIndex * T.sideFlux w t a b := by
  rw [shapePairing, ← sum_neg_distrib]
  refine sum_congr rfl fun t _ => ?_
  simp only [turningRow, ← sum_sub_distrib, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_add_typePartner _ a]
  simp only [parameterIndex_join_typePartner, sideFlux_typePartner, sideFlux_self,
    show (0 : Fin 3) + 1 = 1 by decide, show (0 : Fin 3) + 2 = 2 by decide,
    show (1 : Fin 3) + 1 = 2 by decide, show (1 : Fin 3) + 2 = 0 by decide,
    show (2 : Fin 3) + 1 = 0 by decide, show (2 : Fin 3) + 2 = 1 by decide]
  ring

/-- A function of the sides agreeing on glued sides pairs to zero with fluxes that are opposite on
glued sides. -/
theorem sum_glued_mul_eq_zero {g φ : T.Tet → Fin 4 → Fin 4 → ℤ} (hφ : φ ∈ T.peripheralCycles)
    (hg : ∀ f a, a ≠ (T.side (f, false)).2 →
      g (T.side (f, true)).1 (T.perm f a) (T.side (f, true)).2 =
        g (T.side (f, false)).1 a (T.side (f, false)).2) :
    ∑ t, ∑ a, ∑ b, g t a b * φ t a b = 0 := by
  calc ∑ t, ∑ a, ∑ b, g t a b * φ t a b
      = ∑ y : T.Tet × Fin 4, ∑ a, g y.1 a y.2 * φ y.1 a y.2 := by
        rw [Fintype.sum_prod_type]
        exact sum_congr rfl fun t _ => sum_comm
    _ = 0 := by
        rw [← Equiv.sum_comp T.side, Fintype.sum_prod_type]
        refine sum_eq_zero fun f _ => ?_
        rw [Fintype.sum_bool, ← Equiv.sum_comp (T.perm f), ← sum_add_distrib]
        refine sum_eq_zero fun a _ => ?_
        by_cases ha : a = (T.side (f, false)).2
        · rw [ha, T.perm_apex, peripheralCycle_self hφ, peripheralCycle_self hφ]; ring
        · rw [hg f a ha, peripheralCycle_glue hφ f ha]; ring

/-- A cycle of fluxes pairs to zero with a weight of the triangles plus a function of the sides
that agrees on glued sides. -/
theorem sum_mul_eq_zero_of_forall_eq_add {X φ g : T.Tet → Fin 4 → Fin 4 → ℤ}
    {f : T.Tet → Fin 4 → ℤ} (hφ : φ ∈ T.peripheralCycles)
    (hX : ∀ t a b, a ≠ b → X t a b = f t a + g t a b)
    (hg : ∀ F a, a ≠ (T.side (F, false)).2 →
      g (T.side (F, true)).1 (T.perm F a) (T.side (F, true)).2 =
        g (T.side (F, false)).1 a (T.side (F, false)).2) :
    ∑ t, ∑ a, ∑ b, X t a b * φ t a b = 0 := by
  have h : ∀ t a b, X t a b * φ t a b = f t a * φ t a b + g t a b * φ t a b := fun t a b => by
    by_cases hab : a = b
    · rw [← hab, peripheralCycle_self hφ]; ring
    · rw [hX t a b hab]; ring
  simp only [h, sum_add_distrib, sum_glued_mul_eq_zero hφ hg, add_zero, ← mul_sum,
    peripheralCycle_sum hφ, mul_zero, sum_const_zero]

/-- The value of edge weights on the pair of a given type, from the first two vertices and the
last two of any ordering. -/
theorem pairWeight_leading (k : T.Edge → ℤ) (t : T.Tet) (π : Perm (Fin 4)) :
    T.pairWeight k t (TetEdge.join (π 0) (π 1)).parameterIndex =
      k (T.joinEdge t (π 0) (π 1)) + k (T.joinEdge t (π 2) (π 3)) := by
  have key : ∀ π : Perm (Fin 4), let j := (TetEdge.join (π 0) (π 1)).parameterIndex
      (TetEdge.join 0 (![1, 2, 3] j) = TetEdge.join (π 0) (π 1) ∧
        TetEdge.join (![2, 1, 1] j) (![3, 3, 2] j) = TetEdge.join (π 2) (π 3)) ∨
      (TetEdge.join 0 (![1, 2, 3] j) = TetEdge.join (π 2) (π 3) ∧
        TetEdge.join (![2, 1, 1] j) (![3, 3, 2] j) = TetEdge.join (π 0) (π 1)) := by
    decide +kernel
  rcases key π with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [pairWeight, joinEdge, h1, h2]
  ring

/-- Weighted edge rows pair to zero with the cycles on the cusps. -/
theorem shapePairing_pairWeight_turningRow
    (k : T.Edge → ℤ) {w : T.Tet → Fin 4 → Fin 4 → ℤ}
    (hw : T.sideFlux w ∈ T.peripheralCycles) :
    shapePairing (T.pairWeight k) (turningRow w) = 0 := by
  let S : T.Tet → Fin 4 → ℤ := fun t a => ∑ b, k (T.joinEdge t a b) - k (T.joinEdge t a a)
  rw [shapePairing_turningRow, neg_eq_zero]
  refine sum_mul_eq_zero_of_forall_eq_add hw
    (g := fun t a b => T.pairWeight k t (TetEdge.join a b).parameterIndex - S t a) (f := S)
    (fun t a b _ => by ring) fun f a ha => ?_
  obtain ⟨π, -, rfl, hb⟩ := exists_even_ordering a _ ha
  have hb' : (T.perm f * π) 1 = (T.side (f, true)).2 := by simp [hb, T.perm_apex]
  have hg : ∀ (t : T.Tet) (σ : Perm (Fin 4)),
      T.pairWeight k t (TetEdge.join (σ 0) (σ 1)).parameterIndex - S t (σ 0) =
        k (T.joinEdge t (σ 2) (σ 3)) - k (T.joinEdge t (σ 0) (σ 2)) -
          k (T.joinEdge t (σ 0) (σ 3)) := fun t σ => by
    simp only [S]
    rw [pairWeight_leading k t σ, ← Equiv.sum_comp σ fun b => k (T.joinEdge t (σ 0) b),
      Fin.sum_univ_four]
    ring
  have e (i j : Fin 4) (hij : i ≠ j) (hi : i ≠ 1) (hj : j ≠ 1) :
      T.joinEdge (T.side (f, true)).1 ((T.perm f * π) i) ((T.perm f * π) j) =
        T.joinEdge (T.side (f, false)).1 (π i) (π j) :=
    T.joinEdge_glue f (π.injective.ne hij) (hb ▸ π.injective.ne hi) (hb ▸ π.injective.ne hj)
  simp only [← hb, ← hb']
  rw [show T.perm f (π 0) = (T.perm f * π) 0 from rfl, hg, hg, e 2 3 (by decide) (by decide)
    (by decide), e 0 2 (by decide) (by decide) (by decide), e 0 3 (by decide) (by decide)
    (by decide)]

/-- The row of an edge is that of its indicator. -/
theorem edgeCount_eq_pairWeight [DecidableEq T.Edge] (e : T.Edge) :
    (fun t j => (T.edgeCount e t j : ℤ)) = T.pairWeight (Pi.single e 1) := by
  funext t j
  rw [← T.sum_mul_edgeCount]
  simp [Pi.single_apply]

/-- **Edge rows pair to zero with cycles on the cusps.** -/
theorem shapePairing_edgeCount_turningRow (e : T.Edge)
    {w : T.Tet → Fin 4 → Fin 4 → ℤ} (hw : T.sideFlux w ∈ T.peripheralCycles) :
    shapePairing (fun t j => (T.edgeCount e t j : ℤ)) (turningRow w) = 0 := by
  classical
  rw [edgeCount_eq_pairWeight]
  exact shapePairing_pairWeight_turningRow _ hw

/-- **Edge rows pair to zero with each other.**  Twice an edge row is the turning row of a vertex
weight. -/
theorem shapePairing_edgeCount (hO : T.IsOrientedIdeal) (e e' : T.Edge) :
    shapePairing (fun t j => (T.edgeCount e t j : ℤ))
      (fun t j => (T.edgeCount e' t j : ℤ)) = 0 := by
  classical
  rw [edgeCount_eq_pairWeight, edgeCount_eq_pairWeight]
  set l : T.Edge → ℤ := Pi.single e' 1
  let u : T.CuspVertex → ℤ := Quot.lift (fun x => l (T.joinEdge x.1.1 x.1.2.1 x.1.2.2)) (by
    rintro x y ⟨f, h1, h2, h3, h4⟩
    simp only [h4, h1]
    rw [T.joinEdge_glue f x.2 h2 h3])
  have hrow : turningRow (T.vertexWeight u) = fun t j => 2 * T.pairWeight l t j := by
    funext t j
    have hw : ∀ a, T.vertexWeight u t a (typePartner j a) =
        l (T.joinEdge t a (typePartner j a)) := fun a => by
      rw [vertexWeight, dif_pos (ne_typePartner j a)]
      rfl
    have key : ∀ j : Fin 3, ∃ π : Perm (Fin 4), (TetEdge.join (π 0) (π 1)).parameterIndex = j ∧
        typePartner j (π 0) = π 1 ∧ typePartner j (π 1) = π 0 ∧ typePartner j (π 2) = π 3 ∧
        typePartner j (π 3) = π 2 := by decide +kernel
    obtain ⟨π, rfl, h0, h1, h2, h3⟩ := key j
    simp only [turningRow, hw]
    rw [← Equiv.sum_comp π, Fin.sum_univ_four, h0, h1, h2, h3, pairWeight_leading]
    simp only [joinEdge, TetEdge.join_comm (π 1) (π 0), TetEdge.join_comm (π 3) (π 2)]
    ring
  have h := shapePairing_pairWeight_turningRow (Pi.single e 1)
    (peripheralBoundaries_le hO ⟨u, rfl⟩)
  rw [hrow, shapePairing] at h
  rw [shapePairing]
  refine (mul_eq_zero.1 ?_).resolve_left (two_ne_zero (α := ℤ))
  refine Eq.trans ?_ h
  rw [mul_sum]
  exact sum_congr rfl fun t _ => by ring

/-- **The pairing of two cycles on the cusps**: minus the corner weights of one times the fluxes of
the other, summed over the sides of the truncation triangles. -/
theorem shapePairing_turningRow_turningRow (hO : ∀ f, Perm.sign (T.perm f) = -1)
    {v w : T.Tet → Fin 4 → Fin 4 → ℤ} (hv : T.sideFlux v ∈ T.peripheralCycles)
    (hw : T.sideFlux w ∈ T.peripheralCycles) :
    shapePairing (turningRow v) (turningRow w) =
      -∑ t, ∑ a, ∑ b, v t a b * T.sideFlux w t a b := by
  let g : T.Tet → Fin 4 → Fin 4 → ℤ := fun t a b =>
    T.sideFlux (fun t _ c => T.sideFlux v t c b) t a b
  rw [shapePairing_turningRow, neg_inj, ← sub_eq_zero]
  simp only [← sum_sub_distrib, ← sub_mul]
  refine sum_mul_eq_zero_of_forall_eq_add hw (g := g) (f := fun t a => ∑ c, v t c a - v t a a)
    (fun t a b hab => ?_) fun f a ha => ?_
  · obtain ⟨j, rfl⟩ : ∃ j, b = typePartner j a := by revert a b; decide
    rw [parameterIndex_join_typePartner]
    have i1 : ∀ (j : Fin 3) a, typePartner (j + 1) (typePartner j a) = typePartner (j + 2) a ∧
        typePartner (j + 2) (typePartner (j + 1) a) = typePartner j a ∧
        typePartner j (typePartner (j + 1) a) = typePartner (j + 2) a ∧
        typePartner (j + 1) (typePartner (j + 2) a) = typePartner j a ∧
        typePartner j (typePartner (j + 2) a) = typePartner (j + 1) a ∧
        typePartner j (typePartner j a) = a ∧
        typePartner (j + 1) (typePartner (j + 1) a) = a ∧
        typePartner (j + 2) (typePartner (j + 2) a) = a := by decide
    obtain ⟨-, c1, c2, d1, d2, s0, s1, s2⟩ := i1 j a
    have hs : ∀ F : Fin 4 → ℤ, ∑ b, F b =
        F a + F (typePartner j a) + F (typePartner (j + 1) a) + F (typePartner (j + 2) a) :=
      fun F => by
        rw [sum_eq_add_typePartner F a]
        fin_cases j <;> simp <;> ring
    have hj : ∀ j : Fin 3,
        j + 2 + 1 = j ∧ j + 2 + 2 = j + 1 ∧ j + 1 + 1 = j + 2 ∧ j + 1 + 2 = j := by decide
    obtain ⟨j1, j2, j3, j4⟩ := hj j
    have gc : T.sideFlux v t (typePartner (j + 1) a) (typePartner j a) =
        v t (typePartner (j + 1) a) (typePartner (j + 2) a) - v t (typePartner (j + 1) a) a := by
      have := sideFlux_typePartner v t (j + 2) (typePartner (j + 1) a)
      rw [c1, j1, j2, c2, s1] at this
      exact this
    have gd : T.sideFlux v t (typePartner (j + 2) a) (typePartner j a) =
        v t (typePartner (j + 2) a) a - v t (typePartner (j + 2) a) (typePartner (j + 1) a) := by
      have := sideFlux_typePartner v t (j + 1) (typePartner (j + 2) a)
      rw [d1, j3, j4, s2, d2] at this
      exact this
    simp only [g, sideFlux_typePartner, turningRow, hs, gc, gd, c2, d2, s0]
    ring
  · obtain ⟨π, hπ, rfl, hb⟩ := exists_even_ordering a _ ha
    set π' := T.perm f * π * Equiv.swap 2 3 with hπ'
    have h' : Perm.sign π' = 1 := by
      rw [hπ', Perm.sign_mul, Perm.sign_mul, hπ, hO f, Perm.sign_swap (by decide)]
      rfl
    have h0 : π' 0 = T.perm f (π 0) := by simp [hπ', swap_apply_of_ne_of_ne]
    have h1 : π' 1 = (T.side (f, true)).2 := by
      simp [hπ', swap_apply_of_ne_of_ne, hb, T.perm_apex]
    have h2 : π' 2 = T.perm f (π 3) := by simp [hπ']
    have h3 : π' 3 = T.perm f (π 2) := by simp [hπ']
    show g _ _ _ = g _ _ _
    simp only [g]
    rw [← h0, ← h1, ← hb, sideFlux_eq _ _ _ h', sideFlux_eq _ _ _ hπ, h2, h3, h1, hb,
      peripheralCycle_glue hv f (hb ▸ π.injective.ne (by decide)),
      peripheralCycle_glue hv f (hb ▸ π.injective.ne (by decide))]
    ring

open Classical in
/-- The corner weights of a normal loop: at each corner the number of steps that cut it off, with
the signs of `CuspLoop.cornerCount`. -/
def loopWeight (L : T.CuspLoop) (t : T.Tet) (a c : Fin 4) : ℤ :=
  ∑ i, if (L.step i).1 = t ∧ (L.step i).2 0 = a ∧ (L.step i).2 1 = c
    then -(Perm.sign (L.step i).2 : ℤ) else 0

open Classical in
/-- The corner counts of a normal loop are the turning row of its corner weights. -/
theorem turningRow_loopWeight (L : T.CuspLoop) :
    turningRow (loopWeight L) = L.cornerCount := by
  funext t j
  simp only [turningRow, loopWeight, CuspLoop.cornerCount]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have key : (L.step i).2 1 = typePartner j ((L.step i).2 0) ↔
      (leadingEdge (L.step i).2).parameterIndex = j := by
    generalize (L.step i).2 = π
    revert π j
    decide +kernel
  rw [sum_eq_single ((L.step i).2 0) (fun a _ ha => if_neg fun h => ha h.2.1.symm) (by simp)]
  exact if_congr (by simp [key]) rfl rfl

open Classical in
/-- The flux of the corner weights of a normal loop: at each side the steps entering there less
those leaving there. -/
theorem sideFlux_loopWeight (L : T.CuspLoop) (t : T.Tet) (a b : Fin 4) :
    T.sideFlux (loopWeight L) t a b =
      ∑ i, ((if ((L.step i).1, (L.step i).2 0, (L.step i).2 2) = (t, a, b) then (1 : ℤ) else 0) -
        if ((L.step i).1, (L.step i).2 0, (L.step i).2 3) = (t, a, b) then (1 : ℤ) else 0) := by
  simp only [sideFlux, loopWeight, ← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  generalize L.step i = x
  obtain ⟨s, σ⟩ := x
  by_cases h : s = t ∧ σ 0 = a
  · obtain ⟨rfl, rfl⟩ := h
    simp only [Prod.mk.injEq, true_and]
    revert σ b
    decide +kernel
  · rw [if_neg fun e => h ⟨(Prod.mk.injEq _ _ _ _ ▸ e).1, (Prod.ext_iff.1 (Prod.ext_iff.1 e).2).1⟩,
      if_neg fun e => h ⟨(Prod.ext_iff.1 e).1, (Prod.ext_iff.1 (Prod.ext_iff.1 e).2).1⟩, sub_zero]
    refine sum_eq_zero fun π _ => ?_
    rw [if_neg fun e => h ⟨e.1, e.2.1⟩, if_neg fun e => h ⟨e.1, e.2.1⟩, sub_zero]

end SpineCalculus

end
