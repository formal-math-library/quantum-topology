/-
Loops in spheres made of triangles bound sets of triangles.
-/
import Canon.Lemmas.Topology.TriangleGluing.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi

/-!
# Loops bound

In a sphere made of triangles a side whose two ends are one vertex separates: some set of
triangles has exactly that edge as its boundary.  The proof counts dimensions over `ZMod 2`, so
no topology is needed.
-/

open Equiv Finset Module

namespace ClosedTriangleGluing

variable {α : Type} (L : ClosedTriangleGluing α)

/-- Two sides make one edge when they are equal or glued. -/
def edgeSetoid : Setoid (α × Fin 3) where
  r s t := t = s ∨ t = L.partner s
  iseqv := ⟨fun _ => Or.inl rfl, fun {s t} h => by
      rcases h with rfl | rfl
      exacts [Or.inl rfl, Or.inr (L.partner_partner s).symm],
    fun {s t u} h h' => by
      rcases h with rfl | rfl <;> rcases h' with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inl (L.partner_partner s)]⟩

/-- The edges of a gluing. -/
abbrev Edge : Type :=
  Quotient L.edgeSetoid

/-- The edge of a side. -/
def edgeOf (s : α × Fin 3) : L.Edge :=
  Quotient.mk _ s

instance [Finite α] : Finite L.Edge :=
  Finite.of_surjective L.edgeOf fun e => Quotient.exists_rep e

/-- Two sides with one edge are equal or glued. -/
theorem edgeOf_eq_iff {s t : α × Fin 3} : L.edgeOf s = L.edgeOf t ↔ t = s ∨ t = L.partner s :=
  Quotient.eq

/-- A glued side has the same edge. -/
theorem edgeOf_partner (s : α × Fin 3) : L.edgeOf (L.partner s) = L.edgeOf s :=
  (L.edgeOf_eq_iff.2 (Or.inr rfl)).symm

/-- Sides are edges with a choice of one of their two sides. -/
noncomputable def sideEquiv : L.Edge × Bool ≃ α × Fin 3 :=
  Equiv.ofBijective (fun p => cond p.2 (L.partner p.1.out) p.1.out)
    ⟨fun p q h => by
      obtain ⟨e, b⟩ := p
      obtain ⟨e', b'⟩ := q
      have k : ∀ (e : L.Edge) (b : Bool), L.edgeOf (cond b (L.partner e.out) e.out) = e :=
        fun e b => by cases b <;> [skip; rw [cond_true, L.edgeOf_partner]] <;> exact Quotient.out_eq e
      have he : e = e' := (k e b).symm.trans ((congrArg L.edgeOf h).trans (k e' b'))
      subst he
      cases b <;> cases b' <;> simp only [cond_true, cond_false] at h <;>
        first | rfl | exact absurd h (L.partner_ne _) | exact absurd h.symm (L.partner_ne _),
    fun s => by
      rcases Quotient.eq.1 (Quotient.out_eq (L.edgeOf s)) with h | h
      · exact ⟨(L.edgeOf s, false), h.symm⟩
      · exact ⟨(L.edgeOf s, true), h.symm⟩⟩

variable [DecidableEq L.Vertex]

/-- The two ends of a side, added up over `ZMod 2`. -/
def sideEnds (s : α × Fin 3) : L.Vertex → ZMod 2 :=
  Pi.single (L.vertexAt (s.1, s.2 + 1)) 1 + Pi.single (L.vertexAt (s.1, s.2 + 2)) 1

/-- Glued sides have the same ends. -/
theorem sideEnds_partner (s : α × Fin 3) : L.sideEnds (L.partner s) = L.sideEnds s := by
  obtain ⟨t, a⟩ := s
  have n1 : a ≠ a + 1 := by revert a; decide
  have n2 : a ≠ a + 2 := by revert a; decide
  have e1 := L.vertexAt_map (t := t) n1
  have e2 := L.vertexAt_map (t := t) n2
  simp only [sideEnds]
  rw [← e1, ← e2]
  have key : ∀ (σ : Perm (Fin 3)) (a x : Fin 3), σ a = x →
      (σ (a + 1) = x + 1 ∧ σ (a + 2) = x + 2) ∨ (σ (a + 1) = x + 2 ∧ σ (a + 2) = x + 1) := by
    decide
  rcases key _ _ _ (L.map_self (t, a)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, add_comm]

/-- The ends of an edge. -/
def edgeEnds : L.Edge → L.Vertex → ZMod 2 :=
  Quotient.lift L.sideEnds fun s t h => by
    rcases h with rfl | rfl
    exacts [rfl, (L.sideEnds_partner s).symm]

/-- The boundary of a chain of triangles. -/
def boundaryTwo : (α → ZMod 2) →ₗ[ZMod 2] (L.Edge → ZMod 2) where
  toFun u := Quotient.lift (fun s => u s.1 + u (L.partner s).1) fun s t h => by
    rcases h with rfl | rfl
    exacts [rfl, by rw [L.partner_partner, add_comm]]
  map_add' u v := funext fun e => Quotient.inductionOn e fun s => by
    simp only [Quotient.lift_mk, Pi.add_apply]
    abel
  map_smul' r u := funext fun e => Quotient.inductionOn e fun s => by
    simp [mul_add]

/-- The boundary of a chain of edges. -/
noncomputable def boundaryOne [Fintype L.Edge] : (L.Edge → ZMod 2) →ₗ[ZMod 2] (L.Vertex → ZMod 2) :=
  Fintype.linearCombination (ZMod 2) L.edgeEnds

/-- The boundary of a boundary vanishes. -/
theorem boundaryOne_boundaryTwo [Fintype α] [Fintype L.Edge] (u : α → ZMod 2) :
    L.boundaryOne (L.boundaryTwo u) = 0 := by
  have h1 : L.boundaryOne (L.boundaryTwo u) = ∑ s : α × Fin 3, u s.1 • L.sideEnds s := by
    rw [← Equiv.sum_comp L.sideEquiv, Fintype.sum_prod_type, boundaryOne,
      Fintype.linearCombination_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    have he : L.edgeOf e.out = e := Quotient.out_eq e
    have e1 : L.boundaryTwo u e = u e.out.1 + u (L.partner e.out).1 :=
      (congrArg (L.boundaryTwo u) he).symm
    have e2 : L.edgeEnds e = L.sideEnds e.out := (congrArg L.edgeEnds he).symm
    have hF : ∀ b, L.sideEquiv (e, b) = cond b (L.partner e.out) e.out := fun _ => rfl
    rw [e1, e2, Fintype.sum_bool, hF, hF, cond_true, cond_false, L.sideEnds_partner, add_smul,
      add_comm]
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [← Finset.smul_sum]
  rw [Fin.sum_univ_three]
  convert smul_zero (u t) using 2
  funext v
  simp only [sideEnds, Pi.add_apply, Pi.zero_apply, zero_add,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl]
  generalize (Pi.single (L.vertexAt (t, 0)) 1 : L.Vertex → ZMod 2) v = a
  generalize (Pi.single (L.vertexAt (t, 1)) 1 : L.Vertex → ZMod 2) v = b
  generalize (Pi.single (L.vertexAt (t, 2)) 1 : L.Vertex → ZMod 2) v = c
  have key : ∀ a b c : ZMod 2, b + c + (c + a) + (a + b) = 0 := by decide
  exact key a b c

omit [DecidableEq L.Vertex] in
/-- Any two corners are joined by steps inside triangles and across sides. -/
theorem IsSphere.vertexAt_connected (hL : L.IsSphere) {R : L.Vertex → L.Vertex → Prop}
    (hR : Equivalence R) (h : ∀ t b b', R (L.vertexAt (t, b)) (L.vertexAt (t, b')))
    (v w : L.Vertex) : R v w := by
  obtain ⟨⟨t, b⟩, rfl⟩ := L.exists_vertexAt v
  obtain ⟨⟨t', b'⟩, rfl⟩ := L.exists_vertexAt w
  refine hR.trans ?_ (h t' 0 b')
  refine hR.trans (h t b 0) ?_
  clear b b'
  induction hL.connected t t' with
  | refl => exact hR.refl _
  | @tail x y _ hxy ih =>
    refine hR.trans ih ?_
    obtain ⟨a, rfl⟩ := hxy
    refine hR.trans (h x 0 (a + 1)) ?_
    rw [← L.vertexAt_map (t := x) (a := a) (b := a + 1) (by revert a; decide)]
    exact h _ _ _

/-- A side with equal ends separates a sphere: it is the boundary of a set of triangles. -/
theorem IsSphere.exists_bounded_set [Finite α] (hL : L.IsSphere) {s : α × Fin 3}
    (hs : L.vertexAt (s.1, s.2 + 1) = L.vertexAt (s.1, s.2 + 2)) :
    ∃ S : Set α, ∀ f : α × Fin 3,
      ¬(f.1 ∈ S ↔ (L.partner f).1 ∈ S) ↔ f = s ∨ f = L.partner s := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite L.Edge
  have := Fintype.ofFinite L.Vertex
  have hE : 2 * Fintype.card L.Edge = 3 * Fintype.card α := by
    have := Fintype.card_congr L.sideEquiv
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at this
    omega
  have hV : 2 * Fintype.card L.Vertex = Fintype.card α + 4 := by
    simpa [Nat.card_eq_fintype_card] using hL.euler
  have hker2 : LinearMap.ker L.boundaryTwo ≤ Submodule.span (ZMod 2) {fun _ => (1 : ZMod 2)} := by
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have hconst : ∀ t t', u t = u t' := fun t t' => by
      induction hL.connected t t' with
      | refl => rfl
      | @tail x y _ hxy ih =>
        obtain ⟨a, rfl⟩ := hxy
        exact ih.trans (CharTwo.add_eq_zero.1 (congrFun hu (L.edgeOf (x, a))))
    refine Submodule.mem_span_singleton.2 ⟨u s.1, funext fun t => ?_⟩
    simp [hconst t s.1]
  have hrange1 : ∀ v w : L.Vertex,
      (Pi.single v 1 + Pi.single w 1 : L.Vertex → ZMod 2) ∈ LinearMap.range L.boundaryOne := by
    refine IsSphere.vertexAt_connected L hL ⟨fun v => ?_, fun {v w} h => ?_, fun {u v w} h h' => ?_⟩
      fun t b b' => ?_
    · convert Submodule.zero_mem _ using 1
      exact funext fun _ => CharTwo.add_self_eq_zero _
    · rwa [add_comm]
    · convert Submodule.add_mem _ h h' using 1
      exact funext fun _ => by
        simp only [Pi.add_apply]
        rw [add_assoc, ← add_assoc (Pi.single (M := fun _ => ZMod 2) v 1 _),
          CharTwo.add_self_eq_zero, zero_add]
    · by_cases hb : b = b'
      · subst hb
        convert Submodule.zero_mem _ using 1
        exact funext fun _ => CharTwo.add_self_eq_zero _
      · obtain ⟨a, ha⟩ : ∃ a : Fin 3, (b = a + 1 ∧ b' = a + 2) ∨ (b = a + 2 ∧ b' = a + 1) := by
          revert b b'; decide
        refine ⟨Pi.single (L.edgeOf (t, a)) 1, ?_⟩
        simp only [boundaryOne, Fintype.linearCombination_apply_single, one_smul, edgeEnds,
          edgeOf, Quotient.lift_mk, sideEnds]
        rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [rfl, add_comm _ _]
  obtain ⟨v0⟩ : Nonempty L.Vertex := ⟨L.vertexAt s⟩
  have htop : LinearMap.range L.boundaryOne ⊔
      Submodule.span (ZMod 2) {(Pi.single v0 1 : L.Vertex → ZMod 2)} = ⊤ := by
    refine eq_top_iff.2 fun g _ => ?_
    rw [pi_eq_sum_univ g]
    refine Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ ?_
    have h := Submodule.add_mem_sup (hrange1 v v0)
      (Submodule.mem_span_singleton_self (R := ZMod 2) (Pi.single v0 1 : L.Vertex → ZMod 2))
    convert h using 1
    funext w
    have : (Pi.single v0 1 : L.Vertex → ZMod 2) w + (Pi.single v0 1 : L.Vertex → ZMod 2) w = 0 :=
      CharTwo.add_self_eq_zero _
    simp only [Pi.add_apply, add_assoc, this, add_zero]
    simp [Pi.single_apply, eq_comm]
  have hr1 : Fintype.card L.Vertex ≤ finrank (ZMod 2) (LinearMap.range L.boundaryOne) + 1 := by
    have := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range L.boundaryOne)
      (Submodule.span (ZMod 2) {(Pi.single v0 1 : L.Vertex → ZMod 2)})
    rw [htop, finrank_top, finrank_pi] at this
    exact this.trans (Nat.add_le_add_left ((finrank_span_le_card _).trans (by simp)) _)
  have hk2 : finrank (ZMod 2) (LinearMap.ker L.boundaryTwo) ≤ 1 :=
    (Submodule.finrank_mono hker2).trans ((finrank_span_le_card _).trans (by simp))
  have r1 := LinearMap.finrank_range_add_finrank_ker L.boundaryOne
  have r2 := LinearMap.finrank_range_add_finrank_ker L.boundaryTwo
  rw [finrank_pi] at r1 r2
  have hle : LinearMap.range L.boundaryTwo ≤ LinearMap.ker L.boundaryOne := by
    rintro _ ⟨u, rfl⟩
    exact LinearMap.mem_ker.2 (L.boundaryOne_boundaryTwo u)
  have heq : LinearMap.range L.boundaryTwo = LinearMap.ker L.boundaryOne :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  have hcycle : (Pi.single (L.edgeOf s) 1 : L.Edge → ZMod 2) ∈ LinearMap.ker L.boundaryOne := by
    rw [LinearMap.mem_ker, boundaryOne, Fintype.linearCombination_apply_single, one_smul]
    simp only [edgeEnds, edgeOf, Quotient.lift_mk, sideEnds, hs]
    exact funext fun _ => CharTwo.add_self_eq_zero _
  obtain ⟨u, hu⟩ := heq.ge hcycle
  refine ⟨{t | u t = 1}, fun f => ?_⟩
  have h := congrFun hu (L.edgeOf f)
  simp only [Pi.single_apply, edgeOf_eq_iff] at h
  have h2 : ∀ x y : ZMod 2, ¬(x = 1 ↔ y = 1) ↔ x + y = 1 := by decide
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, h2]
  change L.boundaryTwo u (L.edgeOf f) = 1 ↔ _
  have hiff : (f = s ∨ f = L.partner s) ↔ L.edgeOf f = L.edgeOf s := by
    rw [eq_comm (a := L.edgeOf f), L.edgeOf_eq_iff]
  rw [hiff, congrFun hu (L.edgeOf f), Pi.single_apply]
  split_ifs with h3 <;> simp [h3]

end ClosedTriangleGluing
