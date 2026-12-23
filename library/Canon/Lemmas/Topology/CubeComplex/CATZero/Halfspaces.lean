/-
The halfspace system of a CAT(0) cube complex.
-/
import Canon.Lemmas.CubeComplex.SquareGraph.Halfspaces
import Canon.Lemmas.Topology.CubeComplex.CATZero.Cocycle
import Canon.Lemmas.Topology.CubeComplex.CATZero.SquareGraph
import Canon.Lemmas.Topology.CubeComplex.Labelling.Hyperplanes
import Canon.Topology.CATZeroCubeComplex

/-!
# The vertices of a CAT(0) cube complex form a median graph

In a CAT(0) cube complex every hyperplane is two-sided and separates the vertices into two sides;
two vertices are separated by finitely many hyperplanes; the steps of this halfspace system are
the edges; two hyperplanes with edges at one vertex cross exactly when these are adjacent, and
pairwise crossing hyperplanes at one vertex span a cube.

## Main results

* `CubeComplex.IsCATZero.halfspaceSystem`
* `CubeComplex.IsCATZero.step_iff`, `IsCATZero.crosses_iff_adjacent`
* `CubeComplex.IsCATZero.eq_of_hyperplaneOf_eq`, `IsCATZero.hyperplanesTwoSided`
-/

noncomputable section

universe u

namespace CubeComplex

variable {X : Type u} [TopologicalSpace X] {K : CubeComplex X}

/-- An edge path can be followed backwards. -/
theorem squareGraph_isPath_reverse (hK : K.IsNonpositivelyCurved) {v w : K.cell 0}
    {p : List K.End} (h : (squareGraph hK).IsPath v p w) :
    ∃ q, (squareGraph hK).IsPath w q v := by
  induction h with
  | nil v => exact ⟨[], SquareGraph.IsPath.nil v⟩
  | @cons a p w _ ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨q ++ [(squareGraph hK).rev a], hq.append ?_⟩
    have := SquareGraph.IsPath.cons (a := (squareGraph hK).rev a)
      (SquareGraph.IsPath.nil ((squareGraph hK).target ((squareGraph hK).rev a)))
    rwa [(squareGraph hK).target_rev] at this

/-- The vertices of a connected complex are joined by edge paths. -/
theorem exists_squareGraph_isPath (hK : K.IsNonpositivelyCurved) [PreconnectedSpace X]
    (v w : K.cell 0) : ∃ p, (squareGraph hK).IsPath v p w := by
  let S := squareGraph hK
  let R : X → Prop := fun x => ∃ u, K.vertexPoint u = x ∧ ∃ p, S.IsPath v p u
  have hcorner : ∀ {n : ℕ} (e : K.cell n) (c d : Fin n → Bool),
      R (K.map e (corner c)) → R (K.map e (corner d)) := by
    intro n e c d hc
    have key : ∀ s : Finset (Fin n), ∀ d : Fin n → Bool, (∀ i, d i ≠ c i → i ∈ s) →
        R (K.map e (corner d)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro d hd
        obtain rfl : d = c := funext fun i => not_not.1 (mt (hd i) (Finset.notMem_empty i))
        exact hc
      | @insert a s ha ih =>
        intro d hd
        by_cases hda : d a = c a
        · exact ih d fun i hi => (Finset.mem_insert.1 (hd i hi)).resolve_left
            fun e => hi (e ▸ hda)
        · obtain ⟨u, hu, p, hp⟩ := ih (Function.update d a (c a)) fun i hi => by
            rcases eq_or_ne i a with rfl | hia
            · simp at hi
            · rw [Function.update_of_ne hia] at hi
              exact (Finset.mem_insert.1 (hd i hi)).resolve_left hia
          set d' := Function.update d a (c a)
          have hstart : K.originVertex (K.side e d' a) = u := by
            rw [← K.vertexPoint_injective.eq_iff, vertexPoint_originVertex, origin_side, hu]
          refine ⟨S.target (K.side e d' a), ?_, p ++ [K.side e d' a],
            hp.append (hstart ▸ SquareGraph.IsPath.cons (SquareGraph.IsPath.nil _))⟩
          change K.vertexPoint (K.originVertex (K.side e d' a).reverse) = _
          rw [vertexPoint_originVertex, origin_reverse_side]
          congr 2
          funext i
          rcases eq_or_ne i a with rfl | hia
          · cases hc : c i <;> cases hd' : d i <;> simp_all [d']
          · simp [d', Function.update_of_ne hia]
    exact key Finset.univ d fun i _ => Finset.mem_univ i
  let U : Set X := {x | ∃ (n : ℕ) (e : K.cell n) (z : Cube n), IsInterior z ∧ K.map e z = x ∧
    R (K.map e (corner fun _ => false))}
  have hU : ∀ {n : ℕ} (e : K.cell n) (z : Cube n),
      K.map e z ∈ U ↔ R (K.map e (corner fun _ => false)) := by
    intro n e z
    obtain ⟨m, φ, e', w', hw', hφw, hφ⟩ := K.exists_rep e z
    have h₀ : K.map e' (corner fun _ => false) =
        K.map e (corner (φ.applyCorner fun _ => false)) := by rw [← hφ, Subcube.apply_corner]
    constructor
    · rintro ⟨k, e₁, z₁, hz₁, he, hr⟩
      have hm := K.eq_of_interior_eq hw' hz₁ (by rw [← hφ, hφw, he])
      simp only [Sigma.mk.injEq] at hm
      obtain ⟨rfl, hm⟩ := hm
      simp only [heq_eq_eq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact hcorner e _ _ (h₀ ▸ hr)
    · intro hr
      exact ⟨m, e', w', hw', by rw [← hφ, hφw], h₀ ▸ hcorner e _ _ hr⟩
  have hclopen : IsClopen U := by
    refine ⟨K.isClosed_of_preimage _ fun n e => ?_,
      isClosed_compl_iff.1 (K.isClosed_of_preimage _ fun n e => ?_)⟩
    all_goals by_cases hr : R (K.map e (corner fun _ => false))
    all_goals simp [Set.preimage, hU, hr]
  have hv : K.vertexPoint v ∈ U :=
    ⟨0, v, fun i => i.elim0, fun i => i.elim0, rfl, v, by
      rw [vertexPoint]; congr 1; funext i; exact i.elim0, [], SquareGraph.IsPath.nil v⟩
  have hw : K.vertexPoint w ∈ U := by
    rw [hclopen.eq_univ ⟨_, hv⟩]
    trivial
  obtain ⟨u, hu, p, hp⟩ := (hU w _).1 hw
  obtain rfl : u = w := K.vertexPoint_injective (hu.trans (by
    rw [vertexPoint]; congr 1; funext i; exact i.elim0))
  exact ⟨p, hp⟩

/-- Opposite sides in the square graph are the opposite sides of the complex. -/
theorem squareGraph_parallel_iff (hK : K.IsNonpositivelyCurved) {a b : K.End} :
    (squareGraph hK).Parallel a b ↔ K.Parallel a b := by
  constructor
  · intro h
    refine Relation.EqvGen.mono (fun a b hab => ?_) _ _ h
    obtain ⟨x, hxa, rfl⟩ := hab
    obtain ⟨e, c, j, i, hji, rfl, rfl⟩ := Adjacent.exists_sides hxa
    change K.IsOpposite _ (K.slide _ _)
    rw [slide_side hK e c hji]
    exact ⟨e, c, i, j, hji.symm, K.isEdgeAt_side _ _ _, K.isEdgeAt_side _ _ _⟩
  · intro h
    refine Relation.EqvGen.mono (fun a b hab => ?_) _ _ h
    obtain ⟨e, c, i, j, hij, ha, hb⟩ := hab
    obtain rfl := ha.eq_side
    obtain rfl := hb.eq_side
    exact ⟨K.side e c j, Labelling.adjacent_side hK e c hij.symm,
      (slide_side hK e c hij.symm).symm⟩

namespace IsCATZero

variable (hK : K.IsCATZero)

include hK

/-- The square graph of a CAT(0) complex is simply connected. -/
theorem squareGraph_isSimplyConnected : (squareGraph hK.2).IsSimplyConnected := by
  have := hK.1
  refine ⟨exists_squareGraph_isPath hK.2, fun G _ lab hrev hsq => ?_⟩
  let Λ : K.Cocycle G :=
    { lab := lab
      lab_reverse := hrev
      lab_square := fun {n} e c {i j} hij => by
        have h := hsq _ _ (Labelling.adjacent_side hK.2 e c hij)
        change lab _ * lab (K.slide _ _) = lab _ * lab (K.slide _ _) at h
        rwa [slide_side hK.2 e c hij, slide_side hK.2 e c hij.symm] at h }
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := discreteTopology_bot G
  obtain ⟨δ, hδ⟩ := Λ.exists_potential
  refine ⟨fun v => δ (K.vertexPoint v), fun a => ?_⟩
  change δ (K.vertexPoint (K.originVertex a.reverse)) = δ (K.vertexPoint (K.originVertex a)) * _
  rw [vertexPoint_originVertex, vertexPoint_originVertex]
  exact hδ a

/-- The square graph of a CAT(0) complex is developed. -/
theorem squareGraph_isDeveloped : (squareGraph hK.2).IsDeveloped :=
  hK.squareGraph_isSimplyConnected.isDeveloped

omit hK in
/-- The hyperplanes of the square graph are those of the complex. -/
def hyperplaneEquiv (hK : K.IsNonpositivelyCurved) :
    K.Hyperplane ≃ (squareGraph hK).Hyperplane :=
  Quotient.congrRight fun a b => by
    change (K.Parallel a b ∨ K.Parallel a b.reverse) ↔
      ((squareGraph hK).Parallel a b ∨ (squareGraph hK).Parallel a ((squareGraph hK).rev b))
    rw [squareGraph_parallel_iff, squareGraph_parallel_iff]
    rfl

omit hK in
/-- The equivalence of hyperplanes respects the hyperplane of an end. -/
theorem hyperplaneEquiv_hyperplaneOf (hK : K.IsNonpositivelyCurved) (a : K.End) :
    hyperplaneEquiv hK (hyperplaneOf a) = (squareGraph hK).hyperplane a :=
  rfl

/-- **The halfspace system of a CAT(0) cube complex**: on which side of each hyperplane each
vertex lies. -/
def halfspaceSystem : HalfspaceSystem (K.cell 0) K.Hyperplane :=
  let S := hK.squareGraph_isDeveloped.halfspaceSystem
  let e := hyperplaneEquiv hK.2
  { side := fun P => S.side (e P)
    ext_side := fun v w h => S.ext_side v w fun q => by simpa using h (e.symm q)
    finite_separating := fun v w =>
      (S.finite_separating v w).preimage e.injective.injOn
    exists_step := fun v w hvw => by
      obtain ⟨x, p, hp, hx⟩ := S.exists_step v w hvw
      exact ⟨x, e.symm p, by simpa using hp, fun q => (hx (e q)).trans e.eq_symm_apply.symm⟩
    exists_square := fun u v w p q hp hq hpq => by
      obtain ⟨x, hx⟩ := S.exists_square u v w (e p) (e q)
        (fun r => by simpa [Equiv.symm_apply_eq] using hp (e.symm r))
        (fun r => by simpa [Equiv.symm_apply_eq] using hq (e.symm r)) hpq
      exact ⟨x, fun r => (hx (e r)).trans e.apply_eq_iff_eq⟩ }

/-- A step of the halfspace system read in the square graph. -/
theorem step_iff_squareGraph {v w : K.cell 0} {P : K.Hyperplane} :
    hK.halfspaceSystem.Step v P w ↔
      hK.squareGraph_isDeveloped.halfspaceSystem.Step v (hyperplaneEquiv hK.2 P) w := by
  constructor
  · intro h r
    simpa [Equiv.symm_apply_eq, halfspaceSystem] using h ((hyperplaneEquiv hK.2).symm r)
  · intro h r
    exact (h (hyperplaneEquiv hK.2 r)).trans (hyperplaneEquiv hK.2).apply_eq_iff_eq

/-- The steps are the edges. -/
theorem step_iff {v w : K.cell 0} {P : K.Hyperplane} :
    hK.halfspaceSystem.Step v P w ↔
      ∃ a : K.End, K.originVertex a = v ∧ K.originVertex a.reverse = w ∧ hyperplaneOf a = P := by
  rw [hK.step_iff_squareGraph, hK.squareGraph_isDeveloped.step_iff]
  refine exists_congr fun a => and_congr Iff.rfl (and_congr Iff.rfl ?_)
  rw [← hyperplaneEquiv_hyperplaneOf]
  exact (hyperplaneEquiv hK.2).apply_eq_iff_eq

/-- Ends at one vertex dual to one hyperplane are equal. -/
theorem eq_of_hyperplaneOf_eq {a b : K.End} (ho : a.origin = b.origin)
    (h : hyperplaneOf a = hyperplaneOf b) : a = b :=
  hK.squareGraph_isDeveloped.eq_of_origin_eq (K.originVertex_eq_iff.2 ho)
    (congrArg (hyperplaneEquiv hK.2) h)

/-- In a CAT(0) cube complex every hyperplane is two-sided. -/
theorem hyperplanesTwoSided : K.HyperplanesTwoSided := fun a ha =>
  hK.squareGraph_isDeveloped.not_parallel_rev a ((squareGraph_parallel_iff hK.2).2 ha)

/-- The hyperplanes of two ends at one vertex cross exactly when the ends are adjacent. -/
theorem crosses_iff_adjacent {a b : K.End} (ho : a.origin = b.origin) :
    hK.halfspaceSystem.Crosses (hyperplaneOf a) (hyperplaneOf b) ↔ K.Adjacent a b :=
  hK.squareGraph_isDeveloped.crosses_iff_adj (K.originVertex_eq_iff.2 ho)

/-- Ends at one vertex whose hyperplanes cross pairwise span a cube. -/
theorem exists_cube_of_crosses {s : Finset K.End} (hs : s.Nonempty)
    (ho : ∀ a ∈ s, ∀ b ∈ s, a.origin = b.origin)
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
      hK.halfspaceSystem.Crosses (hyperplaneOf a) (hyperplaneOf b)) :
    ∃ (n : ℕ) (e : K.cell n) (c : Fin n → Bool), K.endsAt e c = s :=
  hK.2.2.2 s hs fun a ha b hb hne => (hK.crosses_iff_adjacent (ho a ha b hb)).1 (h a ha b hb hne)

end IsCATZero

end CubeComplex
