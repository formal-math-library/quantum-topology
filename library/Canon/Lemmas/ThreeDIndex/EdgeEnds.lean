/-
The two ends of an edge of an oriented ideal triangulation.
-/
import Canon.Lemmas.ThreeDIndex.Gluing
import Canon.ThreeDIndex.CuspTriangulation
import Canon.ThreeDIndex.NormalMulticurve
import Canon.TuraevViro.IdealTriangulation
import Canon.Lemmas.ThreeDIndex.Summand
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The ends of edges

A wedge of a tetrahedron at an edge is an even ordering of its vertices, the edge running from the
first to the second.  Passing to the next wedge is a permutation, conjugated to its inverse by
reversal, and a wedge is never carried to its reverse: no edge is glued to itself backwards.  So
the vertices of the cusp triangulations double cover the edges, and with torus cusps there are as
many edges as tetrahedra and every vertex link has Euler characteristic zero.
-/

noncomputable section

open Finset Equiv

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- A wedge: a tetrahedron and an even ordering of its vertices. -/
abbrev Wedge : Type :=
  T.Tet × {π : Perm (Fin 4) // Perm.sign π = 1}

/-- The corner at the start of the edge of a wedge. -/
def Wedge.corner (s : T.Wedge) : T.Corner :=
  ⟨(s.1, s.2.1 0, s.2.1 1), s.2.1.injective.ne (by decide : (0 : Fin 4) ≠ 1)⟩

/-- The same wedge with the edge reversed. -/
def Wedge.reverse (s : T.Wedge) : T.Wedge :=
  (s.1, ⟨s.2.1 * (swap 0 1 * swap 2 3), by
    rw [Perm.sign_mul, Perm.sign_mul, s.2.2, Perm.sign_swap (by decide),
      Perm.sign_swap (by decide)]
    rfl⟩)

/-- Every corner has exactly one wedge. -/
theorem Wedge.corner_bijective : Function.Bijective (Wedge.corner T) := by
  constructor
  · rintro ⟨t, π, hπ⟩ ⟨t', π', hπ'⟩ h
    simp only [Wedge.corner, Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, h0, h1⟩ := h
    obtain rfl := eq_of_sign_eq_one π π' hπ hπ' h0 h1
    rfl
  · rintro ⟨⟨t, a, c⟩, hac⟩
    obtain ⟨π, hπ, h0, h1⟩ := exists_even_ordering a c hac
    exact ⟨(t, ⟨π, hπ⟩), Subtype.ext (by simp [Wedge.corner, h0, h1])⟩

/-- Reversing a wedge twice gives it back. -/
theorem Wedge.reverse_reverse (s : T.Wedge) : Wedge.reverse T (Wedge.reverse T s) = s := by
  refine Prod.ext rfl (Subtype.ext ?_)
  simp only [Wedge.reverse]
  rw [mul_assoc, show (swap (0 : Fin 4) 1 * swap 2 3) * (swap 0 1 * swap 2 3) = 1 by decide,
    mul_one]

/-- No wedge is its own reverse. -/
theorem Wedge.reverse_ne (s : T.Wedge) : Wedge.reverse T s ≠ s := by
  intro h
  have := congrArg (fun x : T.Wedge => x.2.1 0) h
  simp only [Wedge.reverse, Perm.mul_apply,
    show swap (2 : Fin 4) 3 0 = 0 by decide, show swap (0 : Fin 4) 1 0 = 1 by decide] at this
  exact absurd (s.2.1.injective this) (by decide)

variable {T} (h : T.IsOrientedIdeal)
include h

/-- The wedge beyond the side opposite to the third vertex. -/
def nextWedge (s : T.Wedge) : T.Wedge :=
  ((T.neighbourSide s.1 (s.2.1 2)).1,
    ⟨T.gluingPerm s.1 (s.2.1 2) * s.2.1 * swap 2 3, by
      rw [Perm.sign_mul, Perm.sign_mul, s.2.2, h.sign_gluingPerm, Perm.sign_swap (by decide)]
      rfl⟩)

/-- The entered side is opposite to the fourth vertex. -/
theorem nextWedge_three (s : T.Wedge) :
    ((nextWedge h s).1, (nextWedge h s).2.1 3) = T.neighbourSide s.1 (s.2.1 2) := by
  refine Prod.ext rfl ?_
  simp [nextWedge, Perm.mul_apply, show swap (2 : Fin 4) 3 3 = 2 by decide,
    gluingPerm_apply_self]

/-- Reversal conjugates the next wedge to the previous one. -/
theorem nextWedge_reverse_nextWedge (s : T.Wedge) :
    nextWedge h (Wedge.reverse T (nextWedge h s)) = Wedge.reverse T s := by
  set u := nextWedge h s with hu
  have h2 : ((Wedge.reverse T u).1, (Wedge.reverse T u).2.1 2) = T.neighbourSide s.1 (s.2.1 2) := by
    rw [← nextWedge_three h s]
    simp [Wedge.reverse, Perm.mul_apply, ← hu, show swap (2 : Fin 4) 3 2 = 3 by decide,
      show swap (0 : Fin 4) 1 3 = 3 by decide]
  have e1 := congrArg Prod.fst h2
  have e2 := congrArg Prod.snd h2
  simp only at e1 e2
  refine Prod.ext ?_ (Subtype.ext ?_)
  · show (T.neighbourSide (Wedge.reverse T u).1 ((Wedge.reverse T u).2.1 2)).1 = s.1
    rw [e1, e2, neighbourSide_neighbourSide]
  · show T.gluingPerm (Wedge.reverse T u).1 ((Wedge.reverse T u).2.1 2) *
      (Wedge.reverse T u).2.1 * swap 2 3 = (Wedge.reverse T s).2.1
    rw [e1, e2, gluingPerm_neighbourSide]
    simp only [Wedge.reverse, hu, nextWedge]
    rw [← Perm.inv_def]
    simp only [mul_assoc, inv_mul_cancel_left]
    congr 1
    decide

/-- The permutation of passing to the next wedge. -/
def nextWedgePerm : Perm T.Wedge where
  toFun := nextWedge h
  invFun s := Wedge.reverse T (nextWedge h (Wedge.reverse T s))
  left_inv s :=
    (congrArg (Wedge.reverse T) (nextWedge_reverse_nextWedge h s)).trans (Wedge.reverse_reverse T s)
  right_inv s :=
    (nextWedge_reverse_nextWedge h (Wedge.reverse T s)).trans (Wedge.reverse_reverse T s)

/-- The next wedge is never the reverse. -/
theorem nextWedge_ne_reverse (s : T.Wedge) : nextWedge h s ≠ Wedge.reverse T s := by
  intro he
  refine T.neighbourSide_ne s.1 (s.2.1 2) ?_
  rw [← nextWedge_three h s, he]
  simp [Wedge.reverse, Perm.mul_apply, show swap (2 : Fin 4) 3 3 = 2 by decide,
    show swap (0 : Fin 4) 1 2 = 2 by decide]

/-- Reversal turns powers of the next wedge into inverse powers. -/
theorem reverse_nextWedgePerm_zpow (n : ℤ) (s : T.Wedge) :
    Wedge.reverse T ((nextWedgePerm h ^ n) s) = (nextWedgePerm h ^ (-n)) (Wedge.reverse T s) := by
  let R : Perm T.Wedge :=
    (Function.Involutive.toPerm (Wedge.reverse T) (Wedge.reverse_reverse T))
  have hR : R * R = 1 := Equiv.ext (Wedge.reverse_reverse T)
  have hc : R * nextWedgePerm h * R = (nextWedgePerm h)⁻¹ := by
    refine eq_inv_of_mul_eq_one_right (Equiv.ext fun x => ?_)
    exact (nextWedgePerm h).apply_symm_apply x
  have hn : R * nextWedgePerm h ^ n * R = nextWedgePerm h ^ (-n) := by
    rw [zpow_neg, ← inv_zpow, ← hc]
    have hi : R⁻¹ = R := inv_eq_of_mul_eq_one_right hR
    nth_rw 2 4 [← hi]
    rw [conj_zpow, hi]
  rw [← hn]
  show Wedge.reverse T _ =
    Wedge.reverse T ((nextWedgePerm h ^ n) (Wedge.reverse T (Wedge.reverse T s)))
  rw [Wedge.reverse_reverse]

/-- A wedge is never carried to its reverse. -/
theorem not_sameCycle_reverse (s : T.Wedge) :
    ¬(nextWedgePerm h).SameCycle s (Wedge.reverse T s) := by
  rintro ⟨n, hn⟩
  rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · refine Wedge.reverse_ne T ((nextWedgePerm h ^ m) s) ?_
    rw [reverse_nextWedgePerm_zpow, ← hn, ← Perm.mul_apply, ← zpow_add, neg_add_cancel_left]
  · refine nextWedge_ne_reverse h ((nextWedgePerm h ^ m) s) ?_
    rw [reverse_nextWedgePerm_zpow, ← hn, ← Perm.mul_apply, ← zpow_add,
      show -m + (2 * m + 1) = 1 + m by ring, zpow_add, Perm.mul_apply, zpow_one]
    rfl

/-- A step of corners is a step of wedges, one way or the other. -/
theorem sameCycle_of_cornerStep {s s' : T.Wedge}
    (hs : T.CornerStep (Wedge.corner T s) (Wedge.corner T s')) :
    (nextWedgePerm h).SameCycle s s' := by
  obtain ⟨f, ht, ha, hc, hy⟩ := hs
  simp only [Wedge.corner, Prod.mk.injEq] at ht ha hc hy
  obtain ⟨ht', h0, h1⟩ := hy
  set b := (T.side (f, false)).2
  have hnb : T.neighbourSide s.1 b = T.side (f, true) := by rw [ht, neighbourSide_side_false]
  have hg : T.gluingPerm s.1 b = T.perm f := by rw [ht, gluingPerm_side_false]
  have hb : s.2.1 2 = b ∨ s.2.1 3 = b := by
    obtain ⟨i, hi⟩ := s.2.1.surjective b
    fin_cases i <;> simp_all
  have hperm : s'.2.1 = T.perm f * s.2.1 * swap 2 3 := by
    refine eq_of_sign_eq_one _ _ s'.2.2 ?_ ?_ ?_
    · rw [Perm.sign_mul, Perm.sign_mul, s.2.2, h.2, Perm.sign_swap (by decide)]; rfl
    · simp [h0, Perm.mul_apply, show swap (2 : Fin 4) 3 0 = 0 by decide]
    · simp [h1, Perm.mul_apply, show swap (2 : Fin 4) 3 1 = 1 by decide]
  rcases hb with hb | hb
  · refine ⟨1, ?_⟩
    rw [zpow_one]
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show (T.neighbourSide s.1 (s.2.1 2)).1 = s'.1
      rw [hb, hnb, ht']
    · show T.gluingPerm s.1 (s.2.1 2) * s.2.1 * swap 2 3 = s'.2.1
      rw [hb, hg, hperm]
  · refine Perm.SameCycle.symm ⟨1, ?_⟩
    have h2 : s'.2.1 2 = (T.side (f, true)).2 := by
      rw [hperm]
      simp [Perm.mul_apply, show swap (2 : Fin 4) 3 2 = 3 by decide, hb, b, T.perm_apex]
    rw [zpow_one]
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show (T.neighbourSide s'.1 (s'.2.1 2)).1 = s.1
      rw [h2, ht', neighbourSide_side_true, ht]
    · show T.gluingPerm s'.1 (s'.2.1 2) * s'.2.1 * swap 2 3 = s.2.1
      rw [h2, ht', gluingPerm_side_true, hperm, ← Perm.inv_def]
      simp only [mul_assoc, inv_mul_cancel_left]
      rw [show swap (2 : Fin 4) 3 * swap 2 3 = 1 by decide, mul_one]

/-- Wedges at one vertex of the cusp triangulation are carried to each other. -/
theorem sameCycle_of_vertexAt_eq {s s' : T.Wedge}
    (hs : T.vertexAt (Wedge.corner T s) = T.vertexAt (Wedge.corner T s')) :
    (nextWedgePerm h).SameCycle s s' := by
  let w : T.Corner → T.Wedge := fun x => (Equiv.ofBijective _ (Wedge.corner_bijective T)).symm x
  have hw : ∀ x, Wedge.corner T (w x) = x := fun x =>
    (Equiv.ofBijective _ (Wedge.corner_bijective T)).apply_symm_apply x
  have hw' : ∀ r, w (Wedge.corner T r) = r := fun r =>
    (Equiv.ofBijective _ (Wedge.corner_bijective T)).symm_apply_apply r
  suffices ∀ x y, Relation.EqvGen T.CornerStep x y → (nextWedgePerm h).SameCycle (w x) (w y) by
    simpa only [hw'] using this _ _ (Quot.eqvGen_exact hs)
  intro x y hxy
  induction hxy with
  | rel x y hxy => exact sameCycle_of_cornerStep h (by rwa [hw, hw])
  | refl => exact Perm.SameCycle.refl _ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

omit h

variable (T) in
/-- The edge of a vertex of the cusp triangulation. -/
def CuspVertex.edge (v : T.CuspVertex) : T.Edge :=
  Quot.lift (fun x : T.Corner => T.edge x.1.1 ⟨{x.1.2.1, x.1.2.2}, card_pair x.2⟩)
    (fun x y ⟨f, ht, ha, hc, hy⟩ => by
      refine Quot.sound ⟨f, ht, ?_, ?_, ?_⟩
      · simp [Ne.symm ha, Ne.symm hc]
      · simp [hy]
      · simp [hy, image_insert, image_singleton]) v

variable (T) in
/-- The other end of the edge at a vertex of the cusp triangulation. -/
def CuspVertex.opposite (v : T.CuspVertex) : T.CuspVertex :=
  Quot.map (fun x : T.Corner => (⟨(x.1.1, x.1.2.2, x.1.2.1), x.2.symm⟩ : T.Corner))
    (fun x y ⟨f, ht, ha, hc, hy⟩ => ⟨f, ht, hc, ha, by simp [hy]⟩) v

include h in
/-- The two ends of an edge are distinct vertices. -/
theorem CuspVertex.opposite_ne (v : T.CuspVertex) : CuspVertex.opposite T v ≠ v := by
  obtain ⟨x, rfl⟩ := Quot.mk_surjective v
  obtain ⟨s, rfl⟩ := (Wedge.corner_bijective T).2 x
  intro he
  refine not_sameCycle_reverse h s (sameCycle_of_vertexAt_eq h (Eq.trans he.symm ?_))
  refine congrArg T.vertexAt (Subtype.ext ?_)
  simp [Wedge.corner, Wedge.reverse, Perm.mul_apply, show swap (2 : Fin 4) 3 0 = 0 by decide,
    show swap (2 : Fin 4) 3 1 = 1 by decide, show swap (0 : Fin 4) 1 0 = 1 by decide,
    show swap (0 : Fin 4) 1 1 = 0 by decide]

/-- The corner at an edge of a tetrahedron gives its edge. -/
theorem CuspVertex.edge_vertexAt (x : T.Corner) :
    CuspVertex.edge T (T.vertexAt x) =
      T.edge x.1.1 ⟨{x.1.2.1, x.1.2.2}, card_pair x.2⟩ := rfl

/-- The opposite vertex has the same edge. -/
theorem CuspVertex.edge_opposite (v : T.CuspVertex) :
    CuspVertex.edge T (CuspVertex.opposite T v) = CuspVertex.edge T v := by
  obtain ⟨x, rfl⟩ := Quot.mk_surjective v
  exact congrArg (T.edge x.1.1) (Subtype.ext (pair_comm _ _))

/-- Every edge has an end. -/
theorem CuspVertex.edge_surjective : Function.Surjective (CuspVertex.edge T) := by
  intro e
  obtain ⟨⟨t, s⟩, rfl⟩ := Quot.mk_surjective e
  obtain ⟨a, c, hac, hs⟩ := card_eq_two.1 s.2
  exact ⟨T.vertexAt ⟨(t, a, c), hac⟩, congrArg (T.edge t) (Subtype.ext hs.symm)⟩

/-- Vertices with one edge are equal or opposite. -/
theorem CuspVertex.eq_or_opposite {v w : T.CuspVertex}
    (he : CuspVertex.edge T v = CuspVertex.edge T w) :
    w = v ∨ w = CuspVertex.opposite T v := by
  obtain ⟨x, rfl⟩ := Quot.mk_surjective v
  obtain ⟨y, rfl⟩ := Quot.mk_surjective w
  let P (z : T.Tet × TetEdge) : Prop := ∀ u : T.Corner, u.1.1 = z.1 → {u.1.2.1, u.1.2.2} = z.2.1 →
    T.vertexAt u = Quot.mk _ x ∨ T.vertexAt u = CuspVertex.opposite T (Quot.mk _ x)
  have hP : ∀ z z', T.EdgeStep z z' → (P z ↔ P z') := by
    rintro ⟨t, s⟩ ⟨t', s'⟩ ⟨f, ht, hb, ht', hs'⟩
    constructor <;> rintro hz ⟨⟨r, a, c⟩, hac⟩ hr hu <;> simp only at hr hu ht ht' hs' hb
    · obtain ⟨a, rfl⟩ := (T.perm f).surjective a
      obtain ⟨c, rfl⟩ := (T.perm f).surjective c
      have hs : s.1 = {a, c} := by
        refine (Finset.image_injective (T.perm f).injective) ?_
        rw [← hs', ← hu, image_insert, image_singleton]
      have hmem : a ∈ s.1 ∧ c ∈ s.1 := by simp [hs]
      have he : T.vertexAt ⟨(t, a, c), fun e => hac (congrArg (T.perm f) e)⟩ =
          T.vertexAt ⟨(r, T.perm f a, T.perm f c), hac⟩ :=
        Quot.sound ⟨f, ht, fun e => hb (e ▸ hmem.1), fun e => hb (e ▸ hmem.2),
          by rw [hr, ht']⟩
      rw [← he]
      exact hz ⟨(t, a, c), _⟩ rfl hs.symm
    · have hmem : a ∈ s.1 ∧ c ∈ s.1 := by simp [← hu]
      have he : T.vertexAt ⟨(r, a, c), hac⟩ =
          T.vertexAt ⟨(t', T.perm f a, T.perm f c), (T.perm f).injective.ne hac⟩ :=
        Quot.sound ⟨f, hr.trans ht, fun e => hb (e ▸ hmem.1), fun e => hb (e ▸ hmem.2),
          by rw [ht']⟩
      rw [he]
      exact hz ⟨(t', T.perm f a, T.perm f c), _⟩ rfl (by simp [hs', ← hu])
  have hx : P (x.1.1, ⟨{x.1.2.1, x.1.2.2}, card_pair x.2⟩) := by
    rintro ⟨⟨r, a, c⟩, hac⟩ rfl hu
    obtain ⟨⟨t, a', c'⟩, hac'⟩ := x
    simp only at hu
    have ha : a = a' ∨ a = c' := by
      have : a ∈ ({a', c'} : Finset (Fin 4)) := hu ▸ mem_insert_self _ _
      simpa using this
    have hc : c = a' ∨ c = c' := by
      have : c ∈ ({a', c'} : Finset (Fin 4)) := hu ▸ mem_insert_of_mem (mem_singleton_self _)
      simpa using this
    rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
    · exact absurd rfl hac
    rotate_left 2
    · exact absurd rfl hac
    · exact Or.inl rfl
    · exact Or.inr rfl
  exact (eqvGen_iff_of_step hP (Quot.eqvGen_exact he)).1 hx y rfl rfl

open Classical in
/-- The ends of an edge. -/
theorem CuspVertex.filter_edge (v : T.CuspVertex) :
    ({w | CuspVertex.edge T w = CuspVertex.edge T v} : Finset T.CuspVertex) =
      {v, CuspVertex.opposite T v} := by
  ext w
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  refine ⟨fun hw => CuspVertex.eq_or_opposite hw.symm, ?_⟩
  rintro (rfl | rfl)
  · rfl
  · exact CuspVertex.edge_opposite v

include h in
/-- There are twice as many vertices of the cusp triangulations as edges. -/
theorem card_cuspVertex : Fintype.card T.CuspVertex = 2 * Fintype.card T.Edge := by
  classical
  rw [← Finset.card_univ, card_eq_sum_card_fiberwise (f := CuspVertex.edge T) (t := univ)
    (fun _ _ => mem_univ _), ← card_univ, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun e _ => ?_
  obtain ⟨v, rfl⟩ := CuspVertex.edge_surjective e
  rw [CuspVertex.filter_edge, card_pair (CuspVertex.opposite_ne h v).symm]

/-- With torus cusps there are as many edges as tetrahedra. -/
theorem IsTorusCusped.card_edge_eq_card_tet (hT : T.IsTorusCusped) :
    Fintype.card T.Edge = Fintype.card T.Tet := by
  classical
  have h1 := card_cuspVertex hT.1
  have h2 : 2 * Fintype.card T.CuspVertex = Fintype.card (T.Tet × Fin 4) := by
    rw [← card_univ, ← card_univ,
      card_eq_sum_card_fiberwise (f := CuspVertex.cusp T) (t := univ) (fun _ _ => mem_univ _),
      card_eq_sum_card_fiberwise (f := fun x : T.Tet × Fin 4 => T.cuspAt x.1 x.2) (t := univ)
        (fun _ _ => mem_univ _), mul_sum]
    exact sum_congr rfl fun c _ => hT.2 c
  rw [h1, Fintype.card_prod, Fintype.card_fin] at h2
  omega

/-- With torus cusps every vertex link has Euler characteristic zero. -/
theorem IsTorusCusped.hasFlatLinks (hT : T.IsTorusCusped) : T.HasFlatLinks := by
  classical
  intro (c : T.Cusp) v z hv hz
  have hvi (t : T.Tet) (a : Fin 4) : v t a = if T.cuspAt t a = c then 1 else 0 := by
    split_ifs with hc
    · exact (hv t a).1 hc
    · exact (hv t a).2 hc
  have hz' : ∀ e, z e = ∑ w with CuspVertex.edge T w = e,
      if CuspVertex.cusp T w = c then (1 : ℤ) else 0 := by
    intro e
    obtain ⟨w, rfl⟩ := CuspVertex.edge_surjective e
    obtain ⟨⟨⟨t, a, b⟩, hab⟩, rfl⟩ := Quot.mk_surjective w
    change z (CuspVertex.edge T (T.vertexAt ⟨(t, a, b), hab⟩)) =
      ∑ w with CuspVertex.edge T w = CuspVertex.edge T (T.vertexAt ⟨(t, a, b), hab⟩), _
    rw [CuspVertex.filter_edge, sum_pair (CuspVertex.opposite_ne hT.1 _).symm]
    refine (hz t ⟨{a, b}, card_pair hab⟩).trans ?_
    simp only [discsAtEdge, Pi.zero_apply, sum_const_zero, sub_zero, add_zero, sum_pair hab, hvi]
    rfl
  have hsum : ∑ e, z e = #{w : T.CuspVertex | CuspVertex.cusp T w = c} := by
    rw [← sum_boole, ← sum_fiberwise univ (CuspVertex.edge T)]
    exact sum_congr rfl fun e _ => hz' e
  have htri : ∑ t, ∑ a, v t a = #{x : T.Tet × Fin 4 | T.cuspAt x.1 x.2 = c} := by
    simp only [hvi, ← sum_boole, Fintype.sum_prod_type]
  simp only [eulerTwice, Pi.zero_apply, sum_const_zero, mul_zero, add_zero, htri, hsum]
  have := hT.2 c
  omega

/-- An oriented ideal triangulation glues no edge to itself with its ends exchanged. -/
theorem IsOrientedIdeal.not_hasReversedEdge (h : T.IsOrientedIdeal) : ¬T.HasReversedEdge := by
  rintro ⟨t, b, c, hbc, hrel⟩
  have key : ∀ x y : T.Tet × Fin 4 × Fin 4, Relation.EqvGen T.DirectedEdgeStep x y →
      (x.2.1 ≠ x.2.2 ↔ y.2.1 ≠ y.2.2) ∧ ∀ (hx : x.2.1 ≠ x.2.2) (hy : y.2.1 ≠ y.2.2),
        T.vertexAt ⟨x, hx⟩ = T.vertexAt ⟨y, hy⟩ := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      obtain ⟨f, ht, hb, hc, hy⟩ := hxy
      exact ⟨by simp [hy], fun hx hy' => Quot.sound ⟨f, ht, hb, hc, hy⟩⟩
    | refl => exact ⟨Iff.rfl, fun _ _ => rfl⟩
    | symm x y _ ih => exact ⟨ih.1.symm, fun hx hy => (ih.2 hy hx).symm⟩
    | trans x y z _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hx hz => (ih.2 hx (ih.1.1 hx)).trans (ih'.2 _ hz)⟩
  exact CuspVertex.opposite_ne h (T.vertexAt ⟨(t, b, c), hbc⟩)
    ((key _ _ hrel).2 hbc hbc.symm).symm

end TuraevViro.GluedTetrahedra

end
