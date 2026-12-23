import Canon.Other.Proofs.Lemmas.Manifold.Torsion.EdgeDifferential
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Spider

/-!
# Spiders glued along edges

A spider is glued along a family of oriented edges when the arc of each of these edges runs along
that of its tail and then along the first half of the edge. Round a closed sequence of glued edges
the classes at the heads multiply to the class of the loop that the edges form.

## Main definitions

* `Canon.EulerSpider.IsGlued`: the arc of an edge is that of an end followed by the half edge.

## Main results

* `Canon.EulerSpider.exists_arc_mem`
* `Canon.EulerSpider.exists_isGlued`
* `Canon.EulerSpider.homologyClassHom_prod_endClass`
-/

noncomputable section

open CategoryTheory Metric Set Topology

namespace Canon.EulerSpider

variable {X : Type} [TopologicalSpace X] [CWComplex (univ : Set X)]
  [RelCWComplex.Finite (univ : Set X)] {x : X}

/-- The arcs of a spider can be chosen in a path-connected set that holds the base point, for
every cell with its centre there. -/
theorem exists_arc_mem (s : EulerSpider X x) {U : Set X} (hU : IsPathConnected U) (hx : x ∈ U) :
    ∃ s' : EulerSpider X x, ∀ a : Σ n, Cell X n, cellCenter a.1 a.2 ∈ U →
      ∃ γ : Path x (cellCenter a.1 a.2),
        Path.Homotopic.Quotient.mk γ = s'.arc a ∧ ∀ t, γ t ∈ U := by
  classical
  refine ⟨⟨fun a => if h : cellCenter a.1 a.2 ∈ U then
    Path.Homotopic.Quotient.mk (hU.joinedIn x hx _ h).somePath else s.arc a, s.sum_neg_one_pow⟩,
    fun a ha => ⟨(hU.joinedIn x hx _ ha).somePath, ?_, (hU.joinedIn x hx _ ha).somePath_mem⟩⟩
  show _ = dite _ _ _
  rw [dif_pos ha]

/-- The arc of the edge `e` is the arc of its end followed by the half edge from there. -/
def IsGlued (s : EulerSpider X x) {e : Cell X 1} {u : ℤˣ} {v : Cell X 0}
    (h : cellMap 1 e (cubeEnd u) = cellCenter 0 v) : Prop :=
  s.arc ⟨1, e⟩ = (s.arc ⟨0, v⟩).trans
    (Path.Homotopic.Quotient.mk ((halfEdge e u).cast h.symm rfl))

/-- Any spider can be glued along a family of edges by changing the arcs of these edges only. -/
theorem exists_isGlued (s : EulerSpider X x) {ι : Type*} {edge : ι → Cell X 1}
    (hedge : Function.Injective edge) (u : ι → ℤˣ) (tail : ι → Cell X 0)
    (ht : ∀ j, cellMap 1 (edge j) (cubeEnd (u j)) = cellCenter 0 (tail j)) :
    ∃ s' : EulerSpider X x, (∀ a : Σ n, Cell X n, (∀ j, a ≠ ⟨1, edge j⟩) → s'.arc a = s.arc a) ∧
      ∀ j, s'.IsGlued (ht j) := by
  classical
  let glue : ∀ j, Path.Homotopic.Quotient x (cellCenter 1 (edge j)) := fun j =>
    (s.arc ⟨0, tail j⟩).trans
      (Path.Homotopic.Quotient.mk ((halfEdge (edge j) (u j)).cast (ht j).symm rfl))
  let arc : ∀ a : Σ n, Cell X n, Path.Homotopic.Quotient x (cellCenter a.1 a.2) := fun a =>
    if h : ∃ j, (⟨1, edge j⟩ : Σ n, Cell X n) = a then
      cast (congrArg (fun b : Σ n, Cell X n => Path.Homotopic.Quotient x (cellCenter b.1 b.2))
        h.choose_spec) (glue h.choose)
    else s.arc a
  have hoff : ∀ a : Σ n, Cell X n, (∀ j, a ≠ ⟨1, edge j⟩) → arc a = s.arc a := fun a ha =>
    dif_neg fun ⟨j, hj⟩ => ha j hj.symm
  have hon : ∀ j, arc ⟨1, edge j⟩ = glue j := fun j => by
    have h : ∃ i, (⟨1, edge i⟩ : Σ n, Cell X n) = ⟨1, edge j⟩ := ⟨j, rfl⟩
    have key : ∀ i (hi : (⟨1, edge i⟩ : Σ n, Cell X n) = ⟨1, edge j⟩),
        cast (congrArg (fun b : Σ n, Cell X n => Path.Homotopic.Quotient x (cellCenter b.1 b.2))
          hi) (glue i) = glue j := fun i hi => by
      obtain rfl : i = j := hedge (eq_of_heq (Sigma.mk.inj_iff.mp hi).2)
      rfl
    simp only [arc, dif_pos h]
    exact key _ h.choose_spec
  refine ⟨⟨arc, s.sum_neg_one_pow⟩, hoff, fun j => ?_⟩
  show arc ⟨1, edge j⟩ = (arc ⟨0, tail j⟩).trans _
  rw [hon, hoff ⟨0, tail j⟩ fun i hi => Nat.zero_ne_one (Sigma.mk.inj_iff.mp hi).1]

theorem endClass_of_isGlued {s : EulerSpider X x} {e : Cell X 1} {u : ℤˣ} {v : Cell X 0}
    {h : cellMap 1 e (cubeEnd u) = cellCenter 0 v} (hg : s.IsGlued h) : s.endClass h = 1 :=
  s.endClass_eq_one h hg

omit [CWComplex (univ : Set X)] [RelCWComplex.Finite (univ : Set X)] in
theorem homologyClassHom_hurewiczHom_fromPath (γ : Path.Homotopic.Quotient x x) :
    EulerChain.homologyClassHom
        (hurewiczHom x (Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath γ)))) =
      Hurewicz.quotientClass γ :=
  (homologyClassHom_hurewiczHom _).trans (Hurewicz.toOpcycles_abelianizedClass x _)

/-- Round a closed sequence of glued edges the classes at the heads multiply to the sum of the
edges, each taken from its tail to its head. -/
theorem homologyClassHom_prod_endClass (s : EulerSpider X x) {ι : Type*} [Fintype ι]
    {edge : ι → Cell X 1} (u : ι → ℤˣ) (head tail : ι → Cell X 0) (σ : Equiv.Perm ι)
    (hσ : ∀ j, tail (σ j) = head j)
    (hh : ∀ j, cellMap 1 (edge j) (cubeEnd (u j)) = cellCenter 0 (head j))
    (ht : ∀ j, cellMap 1 (edge j) (cubeEnd (-u j)) = cellCenter 0 (tail j))
    (hg : ∀ j, s.IsGlued (ht j)) :
    EulerChain.homologyClassHom (hurewiczHom x (Additive.ofMul (∏ j, s.endClass (hh j)))) =
      ∑ j, (Hurewicz.quotientClass
          (Path.Homotopic.Quotient.mk ((halfEdge (edge j) (-u j)).cast (ht j).symm rfl)) -
        Hurewicz.quotientClass
          (Path.Homotopic.Quotient.mk ((halfEdge (edge j) (u j)).cast (hh j).symm rfl))) := by
  rw [ofMul_prod, map_sum, map_sum]
  have hterm : ∀ j, EulerChain.homologyClassHom
      (hurewiczHom x (Additive.ofMul (s.endClass (hh j)))) =
      Hurewicz.quotientClass (s.arc ⟨0, tail j⟩) - Hurewicz.quotientClass (s.arc ⟨0, head j⟩) +
        (Hurewicz.quotientClass
            (Path.Homotopic.Quotient.mk ((halfEdge (edge j) (-u j)).cast (ht j).symm rfl)) -
          Hurewicz.quotientClass
            (Path.Homotopic.Quotient.mk ((halfEdge (edge j) (u j)).cast (hh j).symm rfl))) :=
    fun j => by
      rw [endClass, homologyClassHom_hurewiczHom_fromPath, hg j]
      simp only [Hurewicz.quotientClass_trans, Hurewicz.quotientClass_symm]
      abel
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Equiv.sum_comp σ fun j => Hurewicz.quotientClass (s.arc ⟨0, tail j⟩)]
  rw [add_eq_right, sub_eq_zero]
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (fun v => Hurewicz.quotientClass (s.arc ⟨0, v⟩)) (hσ j)

end Canon.EulerSpider

end
