import Canon.Lemmas.Skein.GraphResolution.EdgeHomotopy
import Canon.Lemmas.Skein.GraphUnion

/-!
# Graphs whose vertices lie at a base point

A graph in a path connected space has the class of a graph all of whose vertices are mapped to a
base point, with a loop at the base point on every edge and on every loop component. The class
depends only on the elements of the fundamental group of these loops, and it does not change when
the element at an edge is multiplied by elements attached to its two ends or the element of a loop
component is conjugated.

## Main definitions

* `Skein.SikoraGraph.atBase`: the map of a graph given by loops at a point.
* `Skein.GraphRep.atBase`: the graph in the space.

## Main results

* `Skein.GraphRep.mk_atBase_eq`: the class depends only on the elements of the fundamental group,
  up to their change by elements at the vertices.
* `Skein.GraphRep.exists_mk_eq_atBase`: every class is of this kind.
-/

universe u

open unitInterval FundamentalGroup

noncomputable section

namespace Skein

section Paths

variable {X : Type u} [TopologicalSpace X] {x₀ x : X}

/-- Loops with the same class in the fundamental group are homotopic. -/
theorem homotopic_of_concatMk_eq {p q : Path x₀ x₀} (h : Concat.mk p = Concat.mk q) :
    p.Homotopic q :=
  Path.Homotopic.Quotient.eq.1 (MulOpposite.op_injective h)

/-- A loop that represents an element of the fundamental group. -/
def loopRep (g : Concat X x₀) : Path x₀ x₀ :=
  Quotient.out (s := Path.Homotopic.setoid x₀ x₀) (FundamentalGroup.toPath g.unop)

/-- The class of the chosen representative of an element is the element. -/
theorem concatMk_loopRep (g : Concat X x₀) : Concat.mk (loopRep g) = g :=
  MulOpposite.unop_injective (Quotient.out_eq _)

/-- A loop conjugated by a path is homotopic to the loop through closed curves. -/
theorem LoopHomotopic.conj (c : Path x₀ x) (q : Path x x) :
    LoopHomotopic (c.trans (q.trans c.symm)).toContinuousMap q.toContinuousMap := by
  let A : Path (SikoraGraph.shrinkWhisker c.toContinuousMap 0) (ContinuousMap.const I x) :=
    ⟨SikoraGraph.shrinkWhisker c.toContinuousMap, rfl, ContinuousMap.ext fun s ↦
      (congrArg c (max_eq_left (unitInterval.le_one' (t := s)))).trans c.target⟩
  let Q : Path (ContinuousMap.const I x) (ContinuousMap.const I x) :=
    ⟨⟨fun u ↦ ContinuousMap.const I (q u), ContinuousMap.continuous_const'.comp q.continuous⟩,
      congrArg (ContinuousMap.const I) q.source, congrArg (ContinuousMap.const I) q.target⟩
  let Γ := A.trans (Q.trans A.symm)
  let P : C(I, C(I, X)) :=
    ContinuousMap.curry ⟨fun su : I × I ↦ Γ su.2 su.1,
      (ContinuousMap.uncurry Γ.toContinuousMap).continuous.comp continuous_swap⟩
  have hend : ∀ s, P s 0 = P s 1 := fun s ↦
    (congrArg (fun k : C(I, X) ↦ k s) Γ.source).trans
      (congrArg (fun k : C(I, X) ↦ k s) Γ.target).symm
  have h0 : P 0 = (c.trans (q.trans c.symm)).toContinuousMap := ContinuousMap.ext fun u ↦ by
    have hA : ∀ r, A r 0 = c r := fun r ↦
      congrArg c (max_eq_left (unitInterval.nonneg' (t := r)))
    exact apply_trans_trans (fun k : C(I, X) ↦ k 0) (A := c) (E := q) (Z := c.symm) hA
      (fun r ↦ rfl) (fun r ↦ hA (σ r)) u
  have h1 : P 1 = ((Path.refl x).trans (q.trans (Path.refl x))).toContinuousMap :=
    ContinuousMap.ext fun u ↦ by
      have hA : ∀ r, A r 1 = x := fun r ↦
        (congrArg c (max_eq_right (unitInterval.le_one' (t := r)))).trans c.target
      exact apply_trans_trans (fun k : C(I, X) ↦ k 1) (A := Path.refl x) (E := q)
        (Z := Path.refl x) hA (fun r ↦ rfl) (fun r ↦ hA (σ r)) u
  refine LoopHomotopic.trans ⟨⟨P, h0, h1⟩, hend⟩ (LoopHomotopic.of_homotopic ?_)
  rw [← Path.Homotopic.Quotient.eq]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]

end Paths

namespace SikoraGraph

variable {X : Type u} [TopologicalSpace X] {x₀ : X}

/-- The map of a graph that sends every vertex to `x₀`, every edge `e` along the loop `p e` and
every loop component `l` along the loop `q l`. -/
def atBase (D : SikoraGraph) (p : D.E → Path x₀ x₀) (q : D.L → Path x₀ x₀) :
    C(D.Realization, X) :=
  liftCells (D := D)
    ⟨Sum.elim (fun _ ↦ x₀) (Sum.elim (fun a ↦ p a.1 a.2) fun a ↦ q a.1 a.2),
      continuous_of_discreteTopology.sumElim (Continuous.sumElim
        (continuous_prod_of_discrete_left.2 fun e ↦ (p e).continuous)
        (continuous_prod_of_discrete_left.2 fun l ↦ (q l).continuous))⟩
    fun _ _ h ↦ by
      cases h with
      | src e => exact (p e).source
      | tgt e => exact (p e).target
      | loop l => exact (q l).source.trans (q l).target.symm

end SikoraGraph

open SikoraGraph

variable {X : Type u} [TopologicalSpace X] {x₀ : X} {n : ℕ}

namespace GraphRep

/-- The graph in `X` with underlying graph `D`, every vertex at `x₀`, and the given loops on the
edges and on the loop components. -/
abbrev atBase (D : SikoraGraph) (hD : D.IsGn n) (p : D.E → Path x₀ x₀) (q : D.L → Path x₀ x₀) :
    GraphRep X n :=
  ⟨D, hD, D.atBase p q⟩

/-- **The class of a graph at the base point depends only on its elements of the fundamental
group**, up to their change by elements `h v` at the vertices and up to conjugation on the loop
components. -/
theorem mk_atBase_eq {D D' : SikoraGraph} {hD : D.IsGn n} {hD' : D'.IsGn n}
    (φ : Iso D' D) {p : D.E → Path x₀ x₀} {q : D.L → Path x₀ x₀} {p' : D'.E → Path x₀ x₀}
    {q' : D'.L → Path x₀ x₀} (h : D'.V → Concat X x₀) (c : D'.L → Concat X x₀)
    (hp : ∀ e, Concat.mk (p' e) = h (D'.src e) * Concat.mk (p (φ.E e)) * (h (D'.tgt e))⁻¹)
    (hq : ∀ l, Concat.mk (q' l) = c l * Concat.mk (q (φ.L l)) * (c l)⁻¹) :
    (Quot.mk _ (atBase D' hD' p' q') : GraphIn X n) = Quot.mk _ (atBase D hD p q) := by
  refine mk_eq_of_slide φ (fun v ↦ (loopRep (h v)).toContinuousMap)
    (fun v ↦ (loopRep (h v)).source.symm) (fun v ↦ (loopRep (h v)).target) (fun e ↦ ?_) fun l ↦ ?_
  · refine ⟨x₀, x₀, p' e, (loopRep (h (D'.src e))).trans ((p (φ.E e)).trans
      (loopRep (h (D'.tgt e))).symm), homotopic_of_concatMk_eq ?_, fun u ↦ rfl, fun u ↦ ?_⟩
    · rw [hp e, ← Concat.mk_mul_mk, ← Concat.mk_mul_mk, ← Concat.inv_mk, concatMk_loopRep,
        concatMk_loopRep, mul_assoc]
    · exact trans_congr_apply (fun _ ↦ rfl)
        (trans_congr_apply (fun _ ↦ rfl) (symm_congr_apply fun _ ↦ rfl)) u
  · refine ⟨(q' l).toContinuousMap, (q (φ.L l)).toContinuousMap, ?_, fun u ↦ rfl, fun u ↦ rfl⟩
    refine LoopHomotopic.trans (LoopHomotopic.of_homotopic
      (q' := (loopRep (c l)).trans ((q (φ.L l)).trans (loopRep (c l)).symm))
      (homotopic_of_concatMk_eq ?_)) (LoopHomotopic.conj _ _)
    rw [hq l, ← Concat.mk_mul_mk, ← Concat.mk_mul_mk, ← Concat.inv_mk, concatMk_loopRep,
      mul_assoc]

/-- The class of a graph does not change when its vertices are moved along paths to the base
point: it is the class of the graph with the loops along the edges and round the loop
components that these paths give. -/
theorem mk_eq_atBase (f : GraphRep X n) (a : ∀ v, Path x₀ (f.map (f.graph.vertex v)))
    (b : ∀ l, Path x₀ (f.map (f.graph.cellPoint (.inr l) 0))) :
    (Quot.mk _ f : GraphIn X n) = Quot.mk _ (atBase f.graph f.isGn
      (fun e ↦ (a (f.graph.src e)).trans (((edgePath f.map e).cast rfl rfl).trans
        (a (f.graph.tgt e)).symm))
      fun l ↦ (b l).trans ((⟨⟨fun t ↦ f.map (f.graph.cellPoint (.inr l) t),
        f.map.continuous.comp (continuous_cellPoint _)⟩, rfl,
        (congrArg f.map (Quot.sound (Glue.loop l))).symm⟩ :
          Path (f.map (f.graph.cellPoint (.inr l) 0)) _).trans (b l).symm)) := by
  refine Eq.symm ?_
  refine mk_eq_of_slide (SikoraGraph.Iso.refl f.graph) (fun v ↦ (a v).toContinuousMap)
    (fun v ↦ (a v).source.symm) (fun v ↦ (a v).target) (fun e ↦ ?_) fun l ↦ ?_
  · let P : Path x₀ x₀ := (a (f.graph.src e)).trans (((edgePath f.map e).cast rfl rfl).trans
      (a (f.graph.tgt e)).symm)
    refine ⟨x₀, x₀, P, P, Path.Homotopic.refl _, fun u ↦ rfl, fun u ↦ ?_⟩
    exact trans_congr_apply (fun _ ↦ rfl)
      (trans_congr_apply (fun _ ↦ rfl) (symm_congr_apply fun _ ↦ rfl)) u
  · let q : Path (f.map (f.graph.cellPoint (.inr l) 0)) (f.map (f.graph.cellPoint (.inr l) 0)) :=
      ⟨⟨fun t ↦ f.map (f.graph.cellPoint (.inr l) t),
        f.map.continuous.comp (continuous_cellPoint _)⟩, rfl,
        (congrArg f.map (Quot.sound (Glue.loop l))).symm⟩
    exact ⟨((b l).trans (q.trans (b l).symm)).toContinuousMap, q.toContinuousMap,
      LoopHomotopic.conj (b l) q, fun u ↦ rfl, fun u ↦ rfl⟩

/-- In a path connected space every graph has the class of a graph at the base point. -/
theorem exists_mk_eq_atBase [PathConnectedSpace X] (f : GraphRep X n) :
    ∃ (p : f.graph.E → Path x₀ x₀) (q : f.graph.L → Path x₀ x₀),
      (Quot.mk _ f : GraphIn X n) = Quot.mk _ (atBase f.graph f.isGn p q) :=
  ⟨_, _, mk_eq_atBase f (fun _ ↦ PathConnectedSpace.somePath _ _)
    fun _ ↦ PathConnectedSpace.somePath _ _⟩

/-- The class of `L_g` is the class of a circle along any loop that represents `g`. -/
theorem loopGraph_eq (n : ℕ) (p : Path x₀ x₀) :
    loopGraph n (Concat.mk p) = Quot.mk _ (GraphRep.loop p) :=
  loop_eq_of_homotopic (homotopic_of_concatMk_eq (concatMk_loopRep (Concat.mk p)))

end GraphRep

end Skein
