/-
Cubical actions on the halfspace system of a CAT(0) cube complex.
-/
import Canon.Lemmas.Topology.CubeComplex.CATZero.Halfspaces
import Canon.Lemmas.Topology.CubeComplex.SpecialOfHalfspaces

/-!
# Cubical actions on the vertices and hyperplanes

A cubical action permutes the vertices and the hyperplanes and respects the steps of the halfspace
system. If it is proper and cocompact, the system is locally finite with finitely many orbits of
vertices and finite vertex stabilisers, so the separability criterion applies.

## Main results

* `CubeComplex.IsCubicalAction.vertexAction`, `IsCubicalAction.hyperplaneAction`,
  `IsCubicalAction.smul_step`
* `CubeComplex.IsCATZero.exists_special_quotient_of_isSeparable`
-/

noncomputable section

universe u v

open MulAction

namespace CubeComplex

variable {X : Type u} [TopologicalSpace X] {K : CubeComplex X} {G : Type v} [Group G]
  [MulAction G X]

/-- A vertex is the centre of its cube. -/
theorem vertexPoint_eq_cubeCentre (v : K.cell 0) : K.vertexPoint v = K.cubeCentre ⟨0, v⟩ :=
  congrArg (K.map v) (funext fun i => i.elim0)

namespace IsCubicalAction

variable (h : K.IsCubicalAction G)

include h

/-- A group element carries vertices to vertices. -/
theorem exists_vertexPoint_eq_smul (g : G) (v : K.cell 0) :
    ∃ w, K.vertexPoint w = g • K.vertexPoint v := by
  obtain ⟨w, σ, hw⟩ := h g 0 v
  exact ⟨w, ((hw _).trans (congrArg (K.map w) (funext fun i => i.elim0))).symm⟩

/-- The vertex to which a group element carries a vertex. -/
def smulVertex (g : G) (v : K.cell 0) : K.cell 0 :=
  (h.exists_vertexPoint_eq_smul g v).choose

/-- The point of the image of a vertex. -/
theorem vertexPoint_smulVertex (g : G) (v : K.cell 0) :
    K.vertexPoint (h.smulVertex g v) = g • K.vertexPoint v :=
  (h.exists_vertexPoint_eq_smul g v).choose_spec

/-- The action on the vertices. -/
@[reducible]
def vertexAction : MulAction G (K.cell 0) where
  smul := h.smulVertex
  one_smul v := K.vertexPoint_injective ((h.vertexPoint_smulVertex 1 v).trans (one_smul G _))
  mul_smul g g' v := K.vertexPoint_injective <| by
    change K.vertexPoint (h.smulVertex (g * g') v) =
      K.vertexPoint (h.smulVertex g (h.smulVertex g' v))
    rw [h.vertexPoint_smulVertex, h.vertexPoint_smulVertex, h.vertexPoint_smulVertex, mul_smul]

/-- The image of a hyperplane. -/
def smulHyperplane (g : G) : K.Hyperplane → K.Hyperplane :=
  Quotient.map (h g).mapEnd fun _ _ hab => (h g).mapEnd_sameHyperplane hab

/-- The action on the hyperplanes. -/
@[reducible]
def hyperplaneAction : MulAction G K.Hyperplane where
  smul := h.smulHyperplane
  one_smul P := Quotient.inductionOn P fun a =>
    congrArg hyperplaneOf ((h 1).mapEnd_eq fun t => one_smul G _)
  mul_smul g g' P := Quotient.inductionOn P fun a =>
    congrArg hyperplaneOf ((h (g * g')).mapEnd_eq fun t => by
      rw [← (h g).map_turn, ← (h g').map_turn, mul_smul])

/-- The start of the image of an end. -/
theorem originVertex_mapEnd (g : G) (a : K.End) :
    K.originVertex ((h g).mapEnd a) = h.smulVertex g (K.originVertex a) :=
  K.vertexPoint_injective <| by
    rw [vertexPoint_originVertex, (h g).origin_mapEnd, h.vertexPoint_smulVertex,
      vertexPoint_originVertex]

/-- The action respects the steps. -/
theorem smul_step (hK : K.IsCATZero) (g : G) {v w : K.cell 0} {P : K.Hyperplane}
    (hs : hK.halfspaceSystem.Step v P w) :
    hK.halfspaceSystem.Step (h.smulVertex g v) (h.smulHyperplane g P) (h.smulVertex g w) := by
  obtain ⟨a, rfl, rfl, rfl⟩ := hK.step_iff.1 hs
  refine hK.step_iff.2 ⟨(h g).mapEnd a, h.originVertex_mapEnd g a, ?_, rfl⟩
  rw [← (h g).mapEnd_reverse]
  exact h.originVertex_mapEnd g a.reverse

/-- A vertex has a finite stabiliser. -/
theorem finite_stabilizer_vertex [ProperlyDiscontinuousSMul G X] (v : K.cell 0) :
    {g : G | h.smulVertex g v = v}.Finite :=
  (h.properlyDiscontinuousSMul_iff.1 inferInstance (K.vertexPoint v)).subset fun g hg => by
    change g • K.vertexPoint v = K.vertexPoint v
    rw [← h.vertexPoint_smulVertex, show h.smulVertex g v = v from hg]

variable [CompactSpace (orbitRel.Quotient G X)]

/-- There are finitely many orbits of vertices. -/
theorem exists_finite_vertices :
    ∃ s : Set (K.cell 0), s.Finite ∧ ∀ v, ∃ w ∈ s, ∃ g : G, h.smulVertex g w = v := by
  obtain ⟨s, hs, hall⟩ := h.compactSpace_iff.1 inferInstance
  refine ⟨{w | (⟨0, w⟩ : Σ n, K.cell n) ∈ s}, hs.preimage sigma_mk_injective.injOn, fun v => ?_⟩
  obtain ⟨⟨n, w⟩, hw, g, hg⟩ := hall ⟨0, v⟩
  obtain ⟨e', σ, hσ⟩ := h g n w
  have hc : g • K.cubeCentre ⟨n, w⟩ = K.cubeCentre ⟨n, e'⟩ := by simp [cubeCentre, hσ]
  obtain rfl : n = 0 := congrArg Sigma.fst (K.cubeCentre_injective (hc.symm.trans hg))
  refine ⟨w, hw, g, K.vertexPoint_injective ?_⟩
  rwa [h.vertexPoint_smulVertex, vertexPoint_eq_cubeCentre, vertexPoint_eq_cubeCentre]

/-- The vertices have finitely many orbits. -/
theorem finite_orbits_vertices :
    letI := h.vertexAction
    Finite (orbitRel.Quotient G (K.cell 0)) := by
  let := h.vertexAction
  obtain ⟨s, hs, hall⟩ := h.exists_finite_vertices
  have := hs.to_subtype
  refine Finite.of_surjective (fun w : s => (Quotient.mk'' w.1 : orbitRel.Quotient G (K.cell 0)))
    fun q => ?_
  obtain ⟨v, rfl⟩ := Quotient.mk''_surjective q
  obtain ⟨w, hw, g, hg⟩ := hall v
  exact ⟨⟨w, hw⟩, Quotient.sound' ⟨g⁻¹, inv_smul_eq_iff.2 hg.symm⟩⟩

/-- A vertex has finitely many hyperplanes next to it. -/
theorem finite_next [ProperlyDiscontinuousSMul G X] (hK : K.IsCATZero) (v : K.cell 0) :
    {P | ∃ w, hK.halfspaceSystem.Step v P w}.Finite := by
  have hfin := h.finite_cells_meeting (C := {K.vertexPoint v}) isCompact_singleton
  have hedges : {a : K.End | a.origin = K.vertexPoint v}.Finite := by
    refine ((hfin.preimage (f := fun e : K.cell 1 => (⟨1, e⟩ : Σ n, K.cell n))
      sigma_mk_injective.injOn).prod (Set.finite_univ (α := Bool))).subset fun a ha => ?_
    exact ⟨⟨_, ⟨_, ha⟩, rfl⟩, trivial⟩
  refine (hedges.image hyperplaneOf).subset ?_
  rintro P ⟨w, hw⟩
  obtain ⟨a, rfl, -, rfl⟩ := hK.step_iff.1 hw
  exact ⟨a, (K.vertexPoint_originVertex a).symm, rfl⟩

end IsCubicalAction

/-- Parallel ends start on the same side of their hyperplane. -/
theorem IsCATZero.side_eq_of_parallel (hK : K.IsCATZero) {a b : K.End} (hab : K.Parallel a b) :
    hK.halfspaceSystem.side (hyperplaneOf a) (K.originVertex a) =
      hK.halfspaceSystem.side (hyperplaneOf a) (K.originVertex b) := by
  by_contra hne
  have hd := hK.squareGraph_isDeveloped
  refine (hd.side_ne_iff a _ _).1 hne (iff_of_false (hd.not_down_origin a) fun hb => ?_)
  exact hd.not_down_origin b
    ((SquareGraph.IsDeveloped.down_iff_of_parallel _ ((squareGraph_parallel_iff hK.2).2 hab)).1 hb)

/-- **Separability makes a cubulated group virtually special.** For a proper cocompact cubical
action on a CAT(0) cube complex of a residually finite group in which the stabilisers of
hyperplanes, of their sides and the products of two crossing ones are separable, a subgroup of
finite index acts freely with special quotient. -/
theorem IsCATZero.exists_special_quotient_of_isSeparable (hK : K.IsCATZero)
    (h : K.IsCubicalAction G) [ProperlyDiscontinuousSMul G X]
    [CompactSpace (orbitRel.Quotient G X)] [Group.ResiduallyFinite G]
    (hsep : letI := h.hyperplaneAction; ∀ p : K.Hyperplane, (stabilizer G p).IsSeparable)
    (hsides : ∀ (p : K.Hyperplane) (A : Subgroup G),
      (∀ g, g ∈ A ↔ h.smulHyperplane g p = p ∧ ∀ v, hK.halfspaceSystem.side p (h.smulVertex g v) =
        hK.halfspaceSystem.side p v) → A.IsSeparable)
    (hdouble : letI := h.hyperplaneAction; ∀ p q : K.Hyperplane, hK.halfspaceSystem.Crosses p q →
      ∀ x, (∀ a ∈ stabilizer G q, ∀ b ∈ stabilizer G p, a * b ≠ x) →
        ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧
          ∀ a ∈ stabilizer G q, ∀ b ∈ stabilizer G p, ∀ n ∈ N, a * b * n ≠ x) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ IsCancelSMul H X ∧
      ∃ L : CubeComplex (orbitRel.Quotient H X), K.IsQuotientComplex H L ∧ L.IsSpecial := by
  let := h.vertexAction
  let := h.hyperplaneAction
  have := h.finite_orbits_vertices
  obtain ⟨N, -, hN⟩ := h.exists_finiteIndex_isSpecial_quotient hK.2 hK.halfspaceSystem
    K.vertexPoint K.vertexPoint_injective h.vertexPoint_smulVertex
    (fun e => ⟨e, vertexPoint_eq_cubeCentre e⟩) K.originVertex K.vertexPoint_originVertex
    hyperplaneOf (fun _ _ => rfl) (fun a => hK.step_iff.2 ⟨a, rfl, rfl, rfl⟩)
    (fun a b hab => ⟨hyperplaneOf_eq_iff.2 (Or.inl hab), hK.side_eq_of_parallel hab⟩)
    (fun a b ho => hK.eq_of_hyperplaneOf_eq ho)
    (fun a b hab => (hK.crosses_iff_adjacent hab.origin_eq).2 hab)
    (fun a b ho => (hK.crosses_iff_adjacent ho).1) (fun g _ _ _ => h.smul_step hK g)
    (h.finite_next hK) h.finite_stabilizer_vertex hsep hsides hdouble
  exact ⟨N, hN⟩

end CubeComplex
