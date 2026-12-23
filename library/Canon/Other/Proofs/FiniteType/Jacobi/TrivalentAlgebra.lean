import Canon.Other.Proofs.FiniteType.Jacobi.DisjointUnion
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Degree
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Union
import Canon.Other.Proofs.Lemmas.FiniteType.Trivalent.Weight
import Canon.Other.Proofs.Lemmas.FiniteType.Vogel.Insertion
import Mathlib.Algebra.Algebra.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The algebra of trivalent graphs

Disjoint union makes the space of all trivalent graphs modulo AS and IHX a commutative algebra.
Its quotient by the graphs of degree greater than `n` is the algebra in which the invariants
`Ω_n` of three-manifolds live.
-/

noncomputable section

namespace Canon.FiniteType

open JacobiDiagram LeggedGraph

variable {R : Type} [CommRing R]

namespace TrivalentSpace

/-- Any two renamings of no legs agree. -/
theorem mapLegsCls_congr {A : Type} [Fintype A] (e f : A ≃ Empty) (u : LeggedSpace R A) :
    mapLegsCls R e u = mapLegsCls R f u := by
  rw [show e = f from Equiv.ext fun a => (e a).elim]

/-- Disjoint union of trivalent graphs is commutative. -/
theorem disjointUnion_comm (x y : TrivalentSpace R) : disjointUnion x y = disjointUnion y x := by
  refine (ofLegged_ofTrivalent _).symm.trans ?_
  rw [ofTrivalent_disjointUnion, unionCls_comm, mapLegsCls_trans,
    mapLegsCls_congr _ (Equiv.sumEmpty Empty Empty), ← ofTrivalent_disjointUnion,
    ofLegged_ofTrivalent]

/-- Disjoint union of trivalent graphs is associative. -/
theorem disjointUnion_assoc (x y z : TrivalentSpace R) :
    disjointUnion (disjointUnion x y) z = disjointUnion x (disjointUnion y z) := by
  have hr : ∀ (a : LeggedSpace R Empty) (u : LeggedSpace R (Empty ⊕ Empty)),
      unionCls R a (mapLegsCls R (Equiv.sumEmpty Empty Empty) u) = mapLegsCls R
        ((Equiv.refl _).sumCongr (Equiv.sumEmpty Empty Empty)) (unionCls R a u) := fun a u => by
    rw [← unionCls_mapLegsCls, mapLegsCls_refl]
  have hl : ∀ (a : LeggedSpace R Empty) (u : LeggedSpace R (Empty ⊕ Empty)),
      unionCls R (mapLegsCls R (Equiv.sumEmpty Empty Empty) u) a = mapLegsCls R
        ((Equiv.sumEmpty Empty Empty).sumCongr (Equiv.refl _)) (unionCls R u a) :=
    fun a u => unionCls_mapLegsCls_left _ u a
  refine (ofLegged_ofTrivalent _).symm.trans ?_
  rw [ofTrivalent_disjointUnion, ofTrivalent_disjointUnion, hl, mapLegsCls_trans,
    show disjointUnion x (disjointUnion y z) =
      ofLegged (ofTrivalent (disjointUnion x (disjointUnion y z))) from
      (ofLegged_ofTrivalent _).symm, ofTrivalent_disjointUnion, ofTrivalent_disjointUnion, hr,
    mapLegsCls_trans, unionCls_assoc, mapLegsCls_trans]
  exact congrArg _ (mapLegsCls_congr _ _ _)

/-- The class of the empty graph. -/
def emptyGraphClass : TrivalentSpace R := ofLegged (cls R emptyLegged)

/-- The empty graph is the unit. -/
theorem disjointUnion_emptyGraphClass (x : TrivalentSpace R) :
    disjointUnion x emptyGraphClass = x := by
  refine (ofLegged_ofTrivalent _).symm.trans ?_
  rw [ofTrivalent_disjointUnion, emptyGraphClass, ofTrivalent_ofLegged, unionCls_empty,
    ofLegged_ofTrivalent]

/-- Trivalent graphs form a ring under disjoint union. -/
instance instCommRing : CommRing (TrivalentSpace R) :=
  { (inferInstance : AddCommGroup (TrivalentSpace R)) with
    mul := fun a b => disjointUnion a b
    one := emptyGraphClass
    mul_assoc := disjointUnion_assoc
    one_mul := fun a => (disjointUnion_comm _ _).trans (disjointUnion_emptyGraphClass a)
    mul_one := disjointUnion_emptyGraphClass
    mul_comm := disjointUnion_comm
    left_distrib := fun a => map_add (disjointUnion a)
    right_distrib := fun a b c => LinearMap.map_add₂ disjointUnion a b c
    zero_mul := fun a => LinearMap.map_zero₂ disjointUnion a
    mul_zero := fun a => map_zero (disjointUnion a) }

/-- Trivalent graphs form an algebra over the coefficients. -/
instance instAlgebra : Algebra R (TrivalentSpace R) :=
  Algebra.ofModule (fun r a b => LinearMap.map_smul₂ disjointUnion r a b)
    fun r a b => map_smul (disjointUnion a) r b

/-- The product is disjoint union. -/
theorem mul_def (a b : TrivalentSpace R) : a * b = disjointUnion a b := rfl

/-- The product of the classes of two legged graphs without legs. -/
theorem ofLegged_cls_mul {V W : Type} [Fintype V] [Fintype W] (P : LeggedGraph V Empty)
    (Q : LeggedGraph W Empty) :
    ofLegged (cls R P) * ofLegged (cls R Q) =
      ofLegged (cls R ((P.union Q).mapLegs (Equiv.sumEmpty Empty Empty))) := by
  refine (ofLegged_ofTrivalent _).symm.trans ?_
  rw [mul_def, ofTrivalent_disjointUnion, ofTrivalent_ofLegged, ofTrivalent_ofLegged,
    unionCls_cls, mapLegsCls_cls]

variable (R) in
/-- The linear projection to the graphs of degree `k`: a graph of degree `k` is kept, the others
go to zero.

-/
def degreeProj (k : ℕ) : TrivalentSpace R →ₗ[R] TrivalentSpace R :=
  JacobiModule.lift (fun D => if D.1.degree = k then JacobiModule.mk D.1 D.2 else 0)
    fun r hr => by
      obtain ⟨d, hd⟩ := exists_degree_eq_of_mem_jacobiRelations hr
      have hsupp : ∀ D ∈ r.support, D.1.degree = d := fun D hD => hd _ (by
        rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply Subtype.val_injective]
        exact Finsupp.mem_support_iff.1 hD)
      have hmk : Finsupp.linearCombination R (fun D =>
          (JacobiModule.mk D.1 D.2 : TrivalentSpace R)) = JacobiModule.ofCombination :=
        Finsupp.lhom_ext fun D c => by
          rw [Finsupp.linearCombination_single, JacobiModule.mk, ← map_smul,
            Finsupp.smul_single', mul_one]
      rw [Finsupp.linearCombination_apply]
      by_cases hk : d = k
      · rw [← JacobiModule.ofCombination_eq_zero hr, ← hmk, Finsupp.linearCombination_apply]
        exact Finsupp.sum_congr fun D hD => by rw [if_pos ((hsupp D hD).trans hk)]
      · exact Finset.sum_eq_zero fun D hD => by
          show r D • (if D.1.degree = k then JacobiModule.mk D.1 D.2 else 0) = 0
          rw [if_neg ((hsupp D hD).trans_ne hk), smul_zero]

/-- The projection to one degree, on a graph. -/
theorem degreeProj_mk (k : ℕ) (D : JacobiDiagram (Skeleton.circles 0) Empty) :
    degreeProj R k (JacobiModule.mk D trivial) =
      if D.degree = k then JacobiModule.mk D trivial else 0 :=
  JacobiModule.lift_mk _ _ _ _

/-- A trivalent graph has half as many degrees as vertices. -/
theorem degree_toDiagram {V : Type} [Fintype V] (G : LeggedGraph V Empty) :
    G.toDiagram.degree = Fintype.card V / 2 := by
  simp [JacobiDiagram.degree]

/-- A graph without legs has an even number of vertices. -/
theorem two_mul_degree_toDiagram {V : Type} [Fintype V] (G : LeggedGraph V Empty) :
    2 * (Fintype.card V / 2) = Fintype.card V := by
  simpa [JacobiDiagram.degree] using G.toDiagram.two_mul_degree

/-- A product with a graph of degree `d` has no part of degree below `d`. -/
theorem degreeProj_mul_eq_zero {k : ℕ} (x : TrivalentSpace R)
    {D : JacobiDiagram (Skeleton.circles 0) Empty} (hk : k < D.degree) :
    degreeProj R k (x * JacobiModule.mk D trivial) = 0 := by
  refine LinearMap.congr_fun (f := (degreeProj R k).comp
    (disjointUnion.flip (JacobiModule.mk D trivial : TrivalentSpace R))) (g := 0)
    (JacobiModule.linearMap_ext fun E hE => ?_) x
  have hb : ∀ F : JacobiDiagram (Skeleton.circles 0) Empty, Function.Bijective F.colour :=
    fun F => ⟨fun i => (F.colour i).elim, fun x => x.elim⟩
  have hcls : ∀ F : JacobiDiagram (Skeleton.circles 0) Empty,
      (JacobiModule.mk F trivial : TrivalentSpace R) =
        ofLegged (cls R (LeggedGraph.ofDiagram F (hb F))) := fun F => by
    rw [cls_ofDiagram, ofLegged, weaken_mk]
  rw [LinearMap.comp_apply, LinearMap.flip_apply, ← mul_def, LinearMap.zero_apply,
    show (JacobiModule.mk E hE : TrivalentSpace R) = JacobiModule.mk E trivial from rfl,
    hcls E, hcls D, ofLegged_cls_mul, cls, ofLegged, weaken_mk, degreeProj_mk, if_neg]
  have hD : D.degree = D.numVertices / 2 := by
    have h0 : D.numLegs = 0 := Fin.equiv_iff_eq.1
      ⟨(Equiv.ofBijective _ (hb D)).trans (Equiv.equivOfIsEmpty _ _)⟩
    simp [JacobiDiagram.degree, h0]
  have h2 := two_mul_degree_toDiagram (LeggedGraph.ofDiagram D (hb D))
  rw [degree_toDiagram, Fintype.card_sum]
  simp only [Fintype.card_fin] at h2 ⊢
  omega

end TrivalentSpace

variable (R) in
/-- The ideal `D_{>n}` of trivalent graphs generated by the graphs of degree greater than `n`.

-/
def degreeGTIdeal (n : ℕ) : Ideal (TrivalentSpace R) :=
  Ideal.span {x | ∃ D : JacobiDiagram (Skeleton.circles 0) Empty, n < D.degree ∧
    JacobiModule.mk D trivial = x}

variable (R) in
/-- The algebra `A(∅)/D_{>n}`: trivalent graphs modulo AS and IHX and modulo the graphs of degree
greater than `n`, with disjoint union as product.

-/
abbrev TruncatedTrivalentAlgebra (n : ℕ) : Type :=
  TrivalentSpace R ⧸ degreeGTIdeal R n

/-- The ideal of high degrees has no part of low degree. -/
theorem degreeProj_eq_zero_of_mem {n k : ℕ} (hk : k ≤ n) {x : TrivalentSpace R}
    (hx : x ∈ degreeGTIdeal R n) : TrivalentSpace.degreeProj R k x = 0 := by
  suffices ∀ y : TrivalentSpace R, TrivalentSpace.degreeProj R k (y * x) = 0 by
    simpa using this 1
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨D, hD, rfl⟩ := h
    exact fun y => TrivalentSpace.degreeProj_mul_eq_zero y (hk.trans_lt hD)
  | zero => simp
  | add x x' _ _ h h' => intro y; rw [mul_add, map_add, h, h', add_zero]
  | smul z x _ h => intro y; rw [smul_eq_mul, ← mul_assoc, h]

variable (R) in
/-- The part of degree `k ≤ n` of an element of the algebra truncated above degree `n`, as a
combination of trivalent graphs of that degree.


-/
def TruncatedTrivalentAlgebra.component (n k : ℕ) :
    TruncatedTrivalentAlgebra R n →ₗ[R] TrivalentSpace R :=
  ((degreeGTIdeal R n).restrictScalars R).liftQ
    (if k ≤ n then TrivalentSpace.degreeProj R k else 0) fun x hx => by
      split_ifs with hk
      · exact LinearMap.mem_ker.2 (degreeProj_eq_zero_of_mem hk hx)
      · simp

end Canon.FiniteType
