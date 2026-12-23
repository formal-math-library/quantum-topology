/-
Combinatorial flattenings of ideal triangulations with any number of torus cusps.
-/
import Canon.Lemmas.SpineCalculus.CuspDuality
import Canon.Lemmas.SpineCalculus.NeumannZagier.EdgeRowRank
import Canon.Lemmas.SpineCalculus.OneCusped
import Canon.Lemmas.ThreeDIndex.PeripheralRank
import Canon.Lemmas.TuraevViro.EdgeClasses
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Flattenings with any number of cusps

The conditions on a flattening, less those of a first choice with sum one in each tetrahedron,
form a vector of integers, and a flattening exists exactly if it vanishes in the cokernel of the
linear conditions.  In this abelian group every edge and every loop gives an element, and in each
tetrahedron the combinations of these by the three rows agree.  Pairing with the turning rows of
cycles dual to the loops shows that the elements of the loops have order at most two.  Then twice
the element of an edge is a sum of elements of the cusps at its ends, the sum around a face differs
from the elements of its three cusps by that of the loops through it, and counting edges along the
tetrahedra and along the faces makes the vector vanish, as every cusp is a torus.

## Main results

* `SpineCalculus.two_nsmul_sum_eq`: the vector vanishes in every such abelian group.
* `SpineCalculus.exists_isCombinatorialFlattening`: the resulting existence theorem.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

open Classical in
/-- The number of times a loop on the cusps passes through the side of `t` opposite to `b`, in
either direction. -/
def sideCrossings (L : T.CuspLoop) (t : T.Tet) (b : Fin 4) : ℤ :=
  ∑ i, ((if (L.step i).1 = t ∧ (L.step i).2 2 = b then 1 else 0) +
    if (L.step i).1 = t ∧ (L.step i).2 3 = b then 1 else 0)

/-- A step and the sides through which it enters and leaves, against the corner that it cuts off:
the parities agree. -/
theorem two_dvd_crossings_sub : ∀ (π : Perm (Fin 4)) (a c d : Fin 4), a ≠ c → a ≠ d → c ≠ d →
    (2 : ℤ) ∣ ((if π 2 = c then (1 : ℤ) else 0) + (if π 3 = c then 1 else 0) +
      ((if π 2 = d then (1 : ℤ) else 0) + if π 3 = d then 1 else 0)) -
      ((if (leadingEdge π).parameterIndex = (TetEdge.join a c).parameterIndex
          then -(Perm.sign π : ℤ) else 0) +
        if (leadingEdge π).parameterIndex = (TetEdge.join a d).parameterIndex
          then -(Perm.sign π : ℤ) else 0) := by
  decide +kernel

open Classical in
/-- The crossings of two sides of a tetrahedron have the parity of the corner numbers of the two
types that go from a vertex of the common edge to the apices. -/
theorem two_dvd_sideCrossings_sub (L : T.CuspLoop) (t : T.Tet) {a c d : Fin 4} (hac : a ≠ c)
    (had : a ≠ d) (hcd : c ≠ d) :
    2 ∣ sideCrossings L t c + sideCrossings L t d -
      (L.cornerCount t (TetEdge.join a c).parameterIndex +
        L.cornerCount t (TetEdge.join a d).parameterIndex) := by
  simp only [sideCrossings, CuspLoop.cornerCount, ← sum_add_distrib, ← sum_sub_distrib]
  refine dvd_sum fun i _ => ?_
  by_cases ht : (L.step i).1 = t
  · simpa [ht] using two_dvd_crossings_sub (L.step i).2 a c d hac had hcd
  · simp [ht]

open Classical in
/-- The crossings into a side are the crossings out of its neighbour, so glued sides have the
same crossings. -/
theorem sideCrossings_side (L : T.CuspLoop) (f : T.Face) :
    sideCrossings L (T.side (f, true)).1 (T.side (f, true)).2 =
      sideCrossings L (T.side (f, false)).1 (T.side (f, false)).2 := by
  let out (x : T.Tet × Fin 4) : ℤ := ∑ i, if ((L.step i).1, (L.step i).2 3) = x then 1 else 0
  have hin (x : T.Tet × Fin 4) :
      (∑ i, if ((L.step i).1, (L.step i).2 2) = x then (1 : ℤ) else 0) =
        out (T.neighbourSide x.1 x.2) := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin (L.n + 1)))]
    refine sum_congr rfl fun i _ => if_congr ?_ rfl rfl
    rw [Equiv.coe_addRight, L.tet_step_succ]
    constructor
    · intro h; rw [← h, neighbourSide_neighbourSide]
    · intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only at h1 h2
      rw [h1, h2, neighbourSide_neighbourSide]
  have key (x : T.Tet × Fin 4) :
      sideCrossings L x.1 x.2 = out (T.neighbourSide x.1 x.2) + out x := by
    rw [← hin, sideCrossings, sum_add_distrib]
    exact congrArg₂ (· + ·) (sum_congr rfl fun i _ => if_congr (by simp [Prod.ext_iff]) rfl rfl)
      (sum_congr rfl fun i _ => if_congr (by simp [Prod.ext_iff]) rfl rfl)
  rw [key, key, neighbourSide_side_true, neighbourSide_side_false]
  ring

open Classical in
/-- A loop crosses as many faces as it has steps. -/
theorem sum_sideCrossings (L : T.CuspLoop) :
    ∑ f, sideCrossings L (T.side (f, false)).1 (T.side (f, false)).2 = (L.n : ℤ) + 1 := by
  have h : ∑ x : T.Tet × Fin 4, sideCrossings L x.1 x.2 = 2 * ((L.n : ℤ) + 1) := by
    simp only [sideCrossings]
    rw [sum_comm]
    have hi (π : Perm (Fin 4)) (u : T.Tet) :
        ∑ x : T.Tet × Fin 4, ((if u = x.1 ∧ π 2 = x.2 then (1 : ℤ) else 0) +
          if u = x.1 ∧ π 3 = x.2 then 1 else 0) = 2 := by
      simp [sum_add_distrib, Fintype.sum_prod_type, ite_and]
    simp only [hi, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [← Equiv.sum_comp T.side, Fintype.sum_prod_type] at h
  simp only [Fintype.sum_bool, sideCrossings_side, ← two_mul, ← mul_sum] at h
  omega

open Classical in
/-- The corners cut off in a tetrahedron are as many as the steps there, modulo two. -/
theorem two_dvd_sum_cornerCount_sub (L : T.CuspLoop) :
    2 ∣ ∑ t, ∑ j, L.cornerCount t j - ((L.n : ℤ) + 1) := by
  have h : ∑ t, ∑ j, L.cornerCount t j = ∑ i, -(Perm.sign (L.step i).2 : ℤ) := by
    simp only [CuspLoop.cornerCount]
    rw [sum_congr rfl fun t _ => sum_comm, sum_comm]
    simp [ite_and]
  have h1 : ((L.n : ℤ) + 1) = ∑ _i : Fin (L.n + 1), (1 : ℤ) := by simp
  rw [h, h1, ← sum_sub_distrib]
  refine dvd_sum fun i _ => ?_
  rcases Int.units_eq_one_or (Perm.sign (L.step i).2) with e | e <;> simp [e]

variable {A : Type*} [AddCommGroup A]

/-- Multiples of an element of order at most two depend on the parity of the factor alone. -/
theorem zsmul_congr_of_two_dvd {a : A} (ha : (2 : ℕ) • a = 0) {m n : ℤ} (h : 2 ∣ m - n) :
    m • a = n • a := by
  obtain ⟨r, hr⟩ := h
  have h2 : (2 : ℤ) • a = 0 := by rw [← ha]; exact natCast_zsmul a 2
  rw [show m = n + r * 2 by linarith, add_zsmul, mul_zsmul, h2, zsmul_zero, add_zero]

open Classical in
/-- The combination of edge weights by the incidence numbers of a type is the sum over the two
edges of this type. -/
theorem sum_edgeCount_zsmul (k : T.Edge → A) (t : T.Tet) (j : Fin 3) :
    ∑ e, (T.edgeCount e t j : ℤ) • k e =
      k (T.joinEdge t 0 (![1, 2, 3] j)) + k (T.joinEdge t (![2, 1, 1] j) (![3, 3, 2] j)) := by
  have h : ∀ e, (T.edgeCount e t j : ℤ) • k e =
      ∑ s ∈ ({s | s.parameterIndex = j} : Finset TetEdge),
        if T.edge t s = e then k (T.edge t s) else 0 := fun e => by
    rw [edgeCount, natCast_zsmul, ← sum_filter, filter_filter,
      sum_congr rfl (g := fun _ => k e) fun s hs => by rw [(mem_filter.1 hs).2.2], sum_const]
    congr 2
    exact filter_congr fun s _ => and_comm
  rw [sum_congr rfl fun e _ => h e, sum_comm]
  simp only [sum_ite_eq, mem_univ, if_true]
  rw [TetEdge.filter_parameterIndex, sum_pair]
  · rfl
  · exact (by decide : ∀ j : Fin 3,
      TetEdge.join 0 (![1, 2, 3] j) ≠ TetEdge.join (![2, 1, 1] j) (![3, 3, 2] j)) j

/-- A choice of four different vertices up to the orderings of the last three. -/
theorem perm_fix_zero_cases : ∀ σ : Perm (Fin 4), σ 0 = 0 → σ ∈ ({1, swap 2 3, swap 1 2,
    swap 1 2 * swap 2 3, swap 2 3 * swap 1 2, swap 1 2 * swap 2 3 * swap 1 2} :
      Finset (Perm (Fin 4))) := by
  decide +kernel

/-- The two edges of the type of the edge between two vertices. -/
theorem sum_edgeCount_zsmul_join (k : T.Edge → A) (t : T.Tet) (π : Perm (Fin 4)) :
    ∑ e, (T.edgeCount e t (TetEdge.join (π 0) (π 1)).parameterIndex : ℤ) • k e =
      k (T.joinEdge t (π 0) (π 1)) + k (T.joinEdge t (π 2) (π 3)) := by
  have h : ∀ π : Perm (Fin 4),
      (TetEdge.join 0 (![1, 2, 3] (TetEdge.join (π 0) (π 1)).parameterIndex) =
          TetEdge.join (π 0) (π 1) ∧
        TetEdge.join (![2, 1, 1] (TetEdge.join (π 0) (π 1)).parameterIndex)
            (![3, 3, 2] (TetEdge.join (π 0) (π 1)).parameterIndex) =
          TetEdge.join (π 2) (π 3)) ∨
      (TetEdge.join 0 (![1, 2, 3] (TetEdge.join (π 0) (π 1)).parameterIndex) =
          TetEdge.join (π 2) (π 3) ∧
        TetEdge.join (![2, 1, 1] (TetEdge.join (π 0) (π 1)).parameterIndex)
            (![3, 3, 2] (TetEdge.join (π 0) (π 1)).parameterIndex) =
          TetEdge.join (π 0) (π 1)) := by
    decide +kernel
  rw [sum_edgeCount_zsmul]
  simp only [joinEdge]
  rcases h π with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  exact add_comm _ _

open Classical in
/-- **The obstruction to an integral flattening vanishes.**  If the rows of the edge weights `k`
and the weights `a` of order at most two of the loops have one value `S t` at the three types in
each tetrahedron of a triangulation with torus cusps, then twice the sum of `k` is the sum of
`S`. -/
theorem two_nsmul_sum_eq {ι : Type*} [Fintype ι] (hT : T.IsTorusCusped) (L : ι → T.CuspLoop)
    (k : T.Edge → A) (a : ι → A) (ha : ∀ i, (2 : ℕ) • a i = 0) (S : T.Tet → A)
    (hS : ∀ t j, ∑ e, (T.edgeCount e t j : ℤ) • k e + ∑ i, (L i).cornerCount t j • a i = S t) :
    (2 : ℕ) • ∑ e, k e = ∑ t, S t := by
  let x (t : T.Tet) (j : Fin 3) : A := ∑ i, (L i).cornerCount t j • a i
  let p (t : T.Tet) (b : Fin 4) : A := ∑ i, sideCrossings (L i) t b • a i
  let K (t : T.Tet) (u v : Fin 4) : A := k (T.joinEdge t u v)
  have hK (t : T.Tet) (u v : Fin 4) : K t u v = K t v u := by
    simp only [K, joinEdge, TetEdge.join_comm u v]
  have hp2 (t : T.Tet) (b : Fin 4) : p t b + p t b = 0 := by
    rw [← two_nsmul, smul_sum]
    exact sum_eq_zero fun i _ => by rw [smul_comm, ha, smul_zero]
  have hx2' (t : T.Tet) (j : Fin 3) : x t j + x t j = 0 := by
    rw [← two_nsmul, smul_sum]
    exact sum_eq_zero fun i _ => by rw [smul_comm, ha, smul_zero]
  have hpx (t : T.Tet) (u c d : Fin 4) (huc : u ≠ c) (hud : u ≠ d) (hcd : c ≠ d) :
      p t c + p t d =
        x t (TetEdge.join u c).parameterIndex + x t (TetEdge.join u d).parameterIndex := by
    simp only [p, x, ← sum_add_distrib, ← add_zsmul]
    exact sum_congr rfl fun i _ =>
      zsmul_congr_of_two_dvd (ha i) (two_dvd_sideCrossings_sub (L i) t huc hud hcd)
  have hpair (t : T.Tet) (π : Perm (Fin 4)) : K t (π 0) (π 1) + K t (π 2) (π 3) +
      x t (TetEdge.join (π 0) (π 1)).parameterIndex = S t := by
    rw [← hS t (TetEdge.join (π 0) (π 1)).parameterIndex, sum_edgeCount_zsmul_join]
  -- the value at the first vertex, in the face opposite to the second
  let W (t : T.Tet) (π : Perm (Fin 4)) : A :=
    K t (π 0) (π 2) + K t (π 0) (π 3) - K t (π 2) (π 3) - p t (π 1)
  have hW23 (t : T.Tet) (π : Perm (Fin 4)) : W t (π * swap 2 3) = W t π := by
    simp only [W, Perm.mul_apply, swap_apply_left, swap_apply_right,
      show swap (2 : Fin 4) 3 0 = 0 by decide, show swap (2 : Fin 4) 3 1 = 1 by decide,
      hK t (π 3) (π 2)]
    abel
  have hW12 (t : T.Tet) (π : Perm (Fin 4)) : W t (π * swap 1 2) = W t π := by
    have e1 := hpair t π
    have e2 := hpair t (π * swap 1 2)
    have e3 := hpx t (π 0) (π 1) (π 2) (π.injective.ne (by decide)) (π.injective.ne (by decide))
      (π.injective.ne (by decide))
    have e4 := hp2 t (π 2)
    have e5 := hx2' t (TetEdge.join (π 0) (π 2)).parameterIndex
    simp only [W, Perm.mul_apply, swap_apply_left, swap_apply_right,
      show swap (1 : Fin 4) 2 0 = 0 by decide, show swap (1 : Fin 4) 2 3 = 3 by decide] at e2 ⊢
    linear_combination (norm := abel) e1 - e2 + e3 - e4 + e5
  have hW0 (t : T.Tet) (π π' : Perm (Fin 4)) (h : π 0 = π' 0) : W t π' = W t π := by
    obtain ⟨σ, rfl⟩ : ∃ σ, π' = π * σ := ⟨π⁻¹ * π', (mul_inv_cancel_left _ _).symm⟩
    have hσ : σ 0 = 0 := π.injective (by simpa using h.symm)
    have := perm_fix_zero_cases σ hσ
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [mul_one, ← mul_assoc, hW12, hW23]
  let w (y : T.Tet × Fin 4) : A := W y.1 (swap 0 y.2)
  have hw (t : T.Tet) (π : Perm (Fin 4)) : W t π = w (t, π 0) :=
    (hW0 t π (swap 0 (π 0)) (swap_apply_left _ _).symm).symm
  -- it is carried across the faces
  have hstep : ∀ y z, T.VertexStep y z → w y = w z := by
    rintro ⟨t, u⟩ z ⟨f, ht, hu, rfl⟩
    obtain rfl : t = (T.side (f, false)).1 := ht
    obtain ⟨π, hπ0, hπ1⟩ : ∃ π : Perm (Fin 4), π 0 = u ∧ π 1 = (T.side (f, false)).2 := by
      have hex : ∀ u b : Fin 4, u ≠ b → ∃ π : Perm (Fin 4), π 0 = u ∧ π 1 = b := by
        decide +kernel
      exact hex _ _ hu
    have hne : ∀ i, i ≠ 1 → π i ≠ (T.side (f, false)).2 := fun i hi => hπ1 ▸ π.injective.ne hi
    have hglue (i l : Fin 4) (hi : i ≠ 1) (hl : l ≠ 1) (hil : i ≠ l) :
        K (T.side (f, true)).1 ((T.perm f * π) i) ((T.perm f * π) l) =
          K (T.side (f, false)).1 (π i) (π l) := by
      simp only [K, Perm.mul_apply]
      rw [T.joinEdge_glue f (π.injective.ne hil) (hne i hi) (hne l hl)]
    have h1 : W (T.side (f, true)).1 (T.perm f * π) = W (T.side (f, false)).1 π := by
      simp only [W]
      rw [hglue 0 2 (by decide) (by decide) (by decide),
        hglue 0 3 (by decide) (by decide) (by decide),
        hglue 2 3 (by decide) (by decide) (by decide)]
      congr 1
      simp only [p, Perm.mul_apply, hπ1, T.perm_apex, sideCrossings_side]
    rw [hw, hw] at h1
    rw [Perm.mul_apply, hπ0] at h1
    exact h1.symm
  -- so it is a function of the cusps
  let C : T.Cusp → A := Quot.lift w hstep
  have hW (t : T.Tet) (π : Perm (Fin 4)) : W t π = C (T.cuspAt t (π 0)) := hw t π
  let V : A := ∑ h, #{v : T.CuspVertex | CuspVertex.cusp T v = h} • C h
  -- twice an edge weight is the sum at the two ends
  have hk2 (t : T.Tet) (π : Perm (Fin 4)) : K t (π 0) (π 2) + K t (π 0) (π 2) =
      C (T.cuspAt t (π 0)) + C (T.cuspAt t (π 2)) := by
    have e1 := hW t π
    have e2 := hW t (π * swap 0 2)
    have e3 := hp2 t (π 1)
    simp only [W, Perm.mul_apply, swap_apply_left, swap_apply_right,
      show swap (0 : Fin 4) 2 1 = 1 by decide, show swap (0 : Fin 4) 2 3 = 3 by decide] at e1 e2
    rw [hK t (π 2) (π 0), hK t (π 2) (π 3)] at e2
    rw [hK t (π 3) (π 2)] at *
    linear_combination (norm := abel) e1 + e2 + e3
  -- twice the sum of the edge weights
  have hedges : (2 : ℕ) • ∑ e, k e = V := by
    have hV : V = ∑ v : T.CuspVertex, C (CuspVertex.cusp T v) := by
      rw [← sum_fiberwise univ (CuspVertex.cusp T)]
      exact sum_congr rfl fun h _ => by
        rw [sum_congr rfl fun v hv => by rw [(mem_filter.1 hv).2], sum_const]
    rw [hV, ← sum_fiberwise univ (CuspVertex.edge T), smul_sum]
    refine sum_congr rfl fun e _ => ?_
    obtain ⟨v, rfl⟩ := CuspVertex.edge_surjective e
    rw [CuspVertex.filter_edge, sum_pair (CuspVertex.opposite_ne hT.1 v).symm]
    obtain ⟨⟨⟨t, u, c⟩, huc⟩, rfl⟩ := Quot.mk_surjective v
    obtain ⟨π, rfl, rfl⟩ : ∃ π : Perm (Fin 4), π 0 = u ∧ π 2 = c := by
      have hex : ∀ u v : Fin 4, u ≠ v → ∃ π : Perm (Fin 4), π 0 = u ∧ π 2 = v := by decide +kernel
      exact hex _ _ huc
    have he : CuspVertex.edge T (Quot.mk _ ⟨(t, π 0, π 2), huc⟩) = T.joinEdge t (π 0) (π 2) :=
      congrArg (T.edge t) (Subtype.ext (by simp [TetEdge.join, TetEdge.mk', huc]))
    rw [two_nsmul, he]
    exact hk2 t π
  -- the sum around a face
  let P (t : T.Tet) (b : Fin 4) : A :=
    ∑ u : Fin 4 with u ≠ b, C (T.cuspAt t u)
  have hface (t : T.Tet) (b : Fin 4) :
      ((T.sideEdgeClasses (t, b)).map k).sum = P t b + p t b := by
    obtain ⟨π, rfl, hs, hu⟩ : ∃ π : Perm (Fin 4), π 1 = b ∧ (sideEdges b).val =
        ({TetEdge.join (π 0) (π 2), TetEdge.join (π 0) (π 3), TetEdge.join (π 2) (π 3)} :
          Multiset TetEdge) ∧
        ({u | u ≠ b} : Finset (Fin 4)) = {π 0, π 2, π 3} := by
      revert b; decide +kernel
    have e1 := hW t π
    obtain ⟨σ, h0, h2⟩ : ∃ σ : Perm (Fin 4), σ 0 = π 2 ∧ σ 2 = π 3 := by
      have hex : ∀ u v : Fin 4, u ≠ v → ∃ σ : Perm (Fin 4), σ 0 = u ∧ σ 2 = v := by decide +kernel
      exact hex _ _ (π.injective.ne (by decide))
    have e2 := hk2 t σ
    rw [h0, h2] at e2
    simp only [W, K] at e1 e2
    simp only [P, hu]
    rw [sum_insert (by simp [π.injective.eq_iff]), sum_pair (π.injective.ne (by decide)),
      sideEdgeClasses, hs]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, ← joinEdge.eq_1]
    linear_combination (norm := abel) e1 + e2
  have hP : ∑ f, P (T.side (f, false)).1 (T.side (f, false)).2 = (3 : ℕ) • V := by
    simp only [P, V, smul_sum, smul_smul, sum_filter]
    rw [← Fintype.sum_prod_type (fun x : T.Face × Fin 4 => if x.2 ≠ (T.side (x.1, false)).2
      then C (T.cuspAt (T.side (x.1, false)).1 x.2) else 0),
      ← sum_fiberwise univ fun x : T.Face × Fin 4 => T.cuspAt (T.side (x.1, false)).1 x.2]
    refine sum_congr rfl fun h _ => ?_
    rw [← sum_filter, filter_filter,
      sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2.1], sum_const]
    have h1 := two_mul_card_cuspSide (T := T) h
    rw [Fintype.card_subtype, Fintype.card_subtype, ← hT.2 h] at h1
    have h2 : #{x : T.Face × Fin 4 | x.2 ≠ (T.side (x.1, false)).2 ∧
        T.cuspAt (T.side (x.1, false)).1 x.2 = h} = 3 * #{v | CuspVertex.cusp T v = h} := by
      omega
    exact congrArg (· • C h) ((congrArg card (filter_congr fun x _ => and_comm)).trans h2)
  have hface_sum : ∑ t, ∑ s, k (T.edge t s) =
      ∑ f, (P (T.side (f, false)).1 (T.side (f, false)).2 +
        p (T.side (f, false)).1 (T.side (f, false)).2) := by
    simp only [← hface]
    exact congrArg Multiplicative.toAdd
      (T.prod_tetEdge_eq_prod_face (M := Multiplicative A) fun e => Multiplicative.ofAdd (k e))
  have hsix (t : T.Tet) : ∑ s, k (T.edge t s) = ∑ j, ∑ e, (T.edgeCount e t j : ℤ) • k e := by
    rw [Fin.sum_univ_three, sum_edgeCount_zsmul, sum_edgeCount_zsmul, sum_edgeCount_zsmul,
      show (univ : Finset TetEdge) = {TetEdge.join 0 1, TetEdge.join 2 3, TetEdge.join 0 2,
        TetEdge.join 1 3, TetEdge.join 0 3, TetEdge.join 1 2} by decide]
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_singleton]
    simp [joinEdge, add_assoc]
  have hloops : ∑ f, p (T.side (f, false)).1 (T.side (f, false)).2 = ∑ t, ∑ j, x t j := by
    simp only [p, x]
    conv_rhs => enter [2, t]; rw [sum_comm]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp only [← sum_smul]
    rw [sum_sideCrossings]
    exact (zsmul_congr_of_two_dvd (ha i) (two_dvd_sum_cornerCount_sub (L i))).symm
  have hx2 : (2 : ℕ) • ∑ t, ∑ j, x t j = 0 := by
    simp only [smul_sum, x]
    exact sum_eq_zero fun t _ => sum_eq_zero fun j _ => sum_eq_zero fun i _ => by
      rw [smul_comm, ha, smul_zero]
  have hthree : (3 : ℕ) • ∑ t, S t = (3 : ℕ) • V := by
    calc (3 : ℕ) • ∑ t, S t
        = ∑ t, ∑ j, (∑ e, (T.edgeCount e t j : ℤ) • k e + x t j) := by
          simp only [smul_sum]
          refine sum_congr rfl fun t _ => ?_
          rw [sum_congr rfl fun j _ => hS t j, sum_const, card_univ, Fintype.card_fin]
      _ = ∑ t, ∑ s, k (T.edge t s) + ∑ t, ∑ j, x t j := by
          simp only [sum_add_distrib, hsix]
      _ = (3 : ℕ) • V + (2 : ℕ) • ∑ t, ∑ j, x t j := by
          rw [hface_sum, sum_add_distrib, hloops, hP, two_nsmul, add_assoc]
      _ = _ := by rw [hx2, add_zero]
  have htwo (t : T.Tet) : (2 : ℕ) • S t = ∑ u, C (T.cuspAt t u) := by
    obtain ⟨π, h0, h2⟩ : ∃ π : Perm (Fin 4), π 0 = 0 ∧ π 2 = 1 := ⟨swap 1 2, by decide, by decide⟩
    obtain ⟨σ, g0, g2⟩ : ∃ σ : Perm (Fin 4), σ 0 = 2 ∧ σ 2 = 3 :=
      ⟨swap 0 2 * swap 2 3, by decide, by decide⟩
    have e1 := hk2 t π
    have e2 := hk2 t σ
    rw [h0, h2] at e1
    rw [g0, g2] at e2
    have e3 := hx2' t 0
    rw [← hS t 0, sum_edgeCount_zsmul, two_nsmul, Fin.sum_univ_four]
    simp only [K] at e1 e2
    simp only [x, Matrix.cons_val_zero] at e3 ⊢
    linear_combination (norm := abel) e1 + e2 + e3
  have htwo' : (2 : ℕ) • ∑ t, S t = (2 : ℕ) • V := by
    simp only [smul_sum, V, smul_smul, htwo]
    rw [← Fintype.sum_prod_type (fun y : T.Tet × Fin 4 => C (T.cuspAt y.1 y.2)),
      ← sum_fiberwise univ fun y : T.Tet × Fin 4 => T.cuspAt y.1 y.2]
    refine sum_congr rfl fun h _ => ?_
    rw [sum_congr rfl fun y hy => by rw [(mem_filter.1 hy).2], sum_const, hT.2 h]
  rw [hedges]
  rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, add_nsmul, one_nsmul, one_nsmul, htwo'] at hthree
  exact (add_left_cancel hthree).symm

open Classical in
/-- The coefficients of the integer at the type `j` of the tetrahedron `t` in the conditions of a
flattening at the edges and at the loops. -/
def flatteningColumn {ι : Type*} (T : GluedTetrahedra M) (L : ι → T.CuspLoop) (t : T.Tet)
    (j : Fin 3) : T.Edge ⊕ ι → ℤ :=
  Sum.elim (fun e => (T.edgeCount e t j : ℤ)) fun i => (L i).cornerCount t j

open Classical in
/-- **Existence of flattenings from the orders of the loop weights.**  If in every abelian group a
system of weights with equal rows gives each loop a weight of order at most two, there are
integers with sum one in each tetrahedron, two around each edge and zero along each loop. -/
theorem exists_flattening_of_two_nsmul_eq_zero {ι : Type} [Fintype ι] (hT : T.IsTorusCusped)
    (L : ι → T.CuspLoop)
    (hL : ∀ (A : Type) [AddCommGroup A] (k : T.Edge → A) (a : ι → A),
      (∀ t j, ∑ e, (T.edgeCount e t j : ℤ) • k e + ∑ i, (L i).cornerCount t j • a i =
        ∑ e, (T.edgeCount e t 0 : ℤ) • k e + ∑ i, (L i).cornerCount t 0 • a i) →
      ∀ i, (2 : ℕ) • a i = 0) :
    ∃ f : T.Tet → Fin 3 → ℤ, (∀ t, ∑ j, f t j = 1) ∧
      (∀ e, ∑ t, ∑ j, (T.edgeCount e t j : ℤ) * f t j = 2) ∧
      ∀ i, ∑ t, ∑ j, (L i).cornerCount t j * f t j = 0 := by
  let H : AddSubgroup (T.Edge ⊕ ι → ℤ) :=
    AddSubgroup.closure
      {y | ∃ t j, y = flatteningColumn T L t j - flatteningColumn T L t 0}
  let q : (T.Edge ⊕ ι → ℤ) →+ (T.Edge ⊕ ι → ℤ) ⧸ H := QuotientAddGroup.mk' H
  let k (e : T.Edge) : (T.Edge ⊕ ι → ℤ) ⧸ H := q (Pi.single (Sum.inl e) 1)
  let a (i : ι) : (T.Edge ⊕ ι → ℤ) ⧸ H := q (Pi.single (Sum.inr i) 1)
  have hq (y : T.Edge ⊕ ι → ℤ) : q y = ∑ e, y (Sum.inl e) • k e + ∑ i, y (Sum.inr i) • a i := by
    have hy : y = ∑ s, y s • (Pi.single s 1 : T.Edge ⊕ ι → ℤ) := by
      funext s
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hy]
    rw [map_sum, Fintype.sum_sum_type]
    simp only [map_zsmul, k, a]
  have hrow (t : T.Tet) (j : Fin 3) :
      q (flatteningColumn T L t j) = q (flatteningColumn T L t 0) := by
    rw [← sub_eq_zero, ← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨t, j, rfl⟩)
  have hrows (t : T.Tet) (j : Fin 3) :
      ∑ e, (T.edgeCount e t j : ℤ) • k e + ∑ i, (L i).cornerCount t j • a i =
        q (flatteningColumn T L t 0) := by
    rw [← hrow t j, hq]
    rfl
  have hsum := two_nsmul_sum_eq hT L k a
    (hL _ k a fun t j => (hrows t j).trans (hrows t 0).symm) _ hrows
  let v : T.Edge ⊕ ι → ℤ := Sum.elim (fun _ => 2) 0 - ∑ t, flatteningColumn T L t 0
  have hv : v ∈ H := by
    refine (QuotientAddGroup.eq_zero_iff v).1 ?_
    show q v = 0
    rw [map_sub, map_sum, hq, sub_eq_zero, ← hsum, ← Finset.sum_nsmul]
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_zsmul, sum_const_zero, add_zero]
    exact sum_congr rfl fun e _ => natCast_zsmul (k e) 2
  have hmem : ∀ y ∈ H, ∃ x : T.Tet → Fin 3 → ℤ, (∀ t, ∑ j, x t j = 0) ∧
      ∀ s, ∑ t, ∑ j, flatteningColumn T L t j s * x t j = y s := by
    intro y hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨t₀, j₀, rfl⟩ := hy
      refine ⟨fun t j => if t = t₀ then (if j = j₀ then 1 else 0) - (if j = 0 then 1 else 0)
        else 0, fun t => ?_, fun s => ?_⟩
      · by_cases h : t = t₀ <;> simp [h, sum_sub_distrib]
      · rw [sum_eq_single t₀ (fun t _ ht => by simp [ht]) (by simp)]
        simp [mul_sub, sum_sub_distrib]
    | zero => exact ⟨0, by simp, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨x₁, h₁, e₁⟩ := hy
      obtain ⟨x₂, h₂, e₂⟩ := hz
      exact ⟨x₁ + x₂, by simp [sum_add_distrib, h₁, h₂],
        by simp [mul_add, sum_add_distrib, e₁, e₂]⟩
    | neg y _ hy =>
      obtain ⟨x₁, h₁, e₁⟩ := hy
      exact ⟨-x₁, by simp [h₁], by simp [e₁]⟩
  obtain ⟨x, hx0, hx⟩ := hmem v hv
  refine ⟨fun t j => (if j = 0 then 1 else 0) + x t j, fun t => by simp [sum_add_distrib, hx0],
    fun e => ?_, fun i => ?_⟩
  · have := hx (Sum.inl e)
    simp only [v, flatteningColumn, Pi.sub_apply, Finset.sum_apply, Sum.elim_inl] at this
    simp [mul_add, sum_add_distrib, this]
  · have := hx (Sum.inr i)
    simp only [v, flatteningColumn, Pi.sub_apply, Finset.sum_apply, Sum.elim_inr,
      Pi.zero_apply] at this
    simp [mul_add, sum_add_distrib, this]

/-- Loops whose classes have a dual family of functionals get weights of order at most two in
every system of weights with equal rows. -/
theorem two_nsmul_eq_zero_of_dual {ι : Type} [Fintype ι] [DecidableEq ι] (hO : T.IsOrientedIdeal)
    (L : ι → T.CuspLoop)
    (hdual : ∀ i, ∃ φ : T.PeripheralHomology →+ ℤ,
      ∀ j, φ (loopClass (L j)) = if i = j then 1 else 0)
    (k : T.Edge → A) (a : ι → A)
    (hrow : ∀ t j, ∑ e, (T.edgeCount e t j : ℤ) • k e + ∑ i, (L i).cornerCount t j • a i =
      ∑ e, (T.edgeCount e t 0 : ℤ) • k e + ∑ i, (L i).cornerCount t 0 • a i)
    (i : ι) : (2 : ℕ) • a i = 0 := by
  obtain ⟨φ, hφ⟩ := hdual i
  obtain ⟨w, hw, hpair⟩ := exists_weight_sum_mul_eq_two_mul hO φ
  set y := turningRow w with hy
  -- the vector whose scalar product with a row is the pairing with `y`
  let r (t : T.Tet) : Fin 3 → ℤ :=
    ![y t 2 - y t 1, y t 0 - y t 2, y t 1 - y t 0]
  have hr : ∀ x : T.Tet → Fin 3 → ℤ, ∑ t, ∑ j, r t j * x t j = shapePairing x y := fun x => by
    refine sum_congr rfl fun t _ => ?_
    simp [r, Fin.sum_univ_three]
    ring
  have hval : ∀ j, shapePairing (L j).cornerCount y = if i = j then -2 else 0 := fun j => by
    rw [← turningRow_loopWeight, hy,
      shapePairing_turningRow_turningRow hO.2 (NeumannZagier.sideFlux_loopWeight_mem _) hw,
      sum_mul_sideFlux_comm hO, neg_neg]
    have h := hpair ⟨loopFlux (L j), loopFlux_mem_peripheralCycles _⟩
    rw [show (QuotientAddGroup.mk (⟨loopFlux (L j), loopFlux_mem_peripheralCycles _⟩ :
      T.peripheralCycles) : T.PeripheralHomology) = loopClass (L j) from rfl, hφ] at h
    simp only [NeumannZagier.sideFlux_loopWeight_eq_neg, Pi.neg_apply, mul_neg, sum_neg_distrib]
    rw [← show (-(2 * if i = j then 1 else 0) : ℤ) = if i = j then -2 else 0 by split_ifs <;> rfl,
      ← h]
    simp only [mul_comm]
  have h0 : ∑ t, ∑ j, r t j • (∑ e, (T.edgeCount e t j : ℤ) • k e +
      ∑ i, (L i).cornerCount t j • a i) = 0 := by
    refine sum_eq_zero fun t _ => ?_
    rw [sum_congr rfl fun j _ => by rw [hrow t j], ← sum_smul, show ∑ j, r t j = 0 by
      simp [r, Fin.sum_univ_three], zero_smul]
  have hswap : ∀ {κ : Type _} [Fintype κ] (c : κ → T.Tet → Fin 3 → ℤ) (b : κ → A),
      ∑ t, ∑ j, r t j • ∑ m, c m t j • b m = ∑ m, shapePairing (c m) y • b m := by
    intro κ _ c b
    simp only [← hr, sum_smul, smul_sum, smul_smul]
    rw [sum_congr rfl fun t _ => sum_comm, sum_comm]
  simp only [smul_add, sum_add_distrib] at h0
  rw [hswap (fun e t j => (T.edgeCount e t j : ℤ)) k,
    hswap (fun m t j => (L m).cornerCount t j) a,
    sum_eq_zero fun e _ => by rw [hy, shapePairing_edgeCount_turningRow e hw, zero_smul],
    zero_add, sum_eq_single i (fun j _ hj => by rw [hval, if_neg hj.symm, zero_smul]) (by simp),
    hval, if_pos rfl, neg_smul, neg_eq_zero] at h0
  exact (natCast_zsmul (a i) 2).symm.trans h0

open Classical in
/-- **Flattenings exist with any number of cusps**: for loops whose peripheral classes have a dual
family of functionals there are integers with sum one in each tetrahedron, two around each edge
and zero along each of the loops. -/
theorem exists_isCombinatorialFlattening {ι : Type} [Fintype ι] (hT : T.IsTorusCusped)
    (L : ι → T.CuspLoop)
    (hdual : ∀ i, ∃ φ : T.PeripheralHomology →+ ℤ,
      ∀ j, φ (loopClass (L j)) = if i = j then 1 else 0) :
    ∃ f, ∀ i, T.IsCombinatorialFlattening (L i) f := by
  obtain ⟨f, h1, h2, h3⟩ := exists_flattening_of_two_nsmul_eq_zero hT L
    fun A _ k a hrow i => two_nsmul_eq_zero_of_dual hT.1 L hdual k a hrow i
  exact ⟨f, fun i => isCombinatorialFlattening_of_sums hT.1 h1 h2 (h3 i)⟩

end SpineCalculus

end
