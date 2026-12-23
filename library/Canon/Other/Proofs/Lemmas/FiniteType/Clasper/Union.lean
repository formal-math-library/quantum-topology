import Canon.Other.Proofs.FiniteType.Clasper.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The union of two disjoint claspers

Two graph claspers with disjoint regular neighbourhoods form one graph clasper, whose components
are those of the two.

## Main definitions

* `Canon.GraphClasper.union`: the union.
-/

noncomputable section

open Set Topology Module
open scoped Manifold ContDiff

namespace Canon.GraphClasper

open Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J 1 M]
  {o : ManifoldOrientation J M}

variable (G G' : GraphClasper o)

/-- The kinds of the constituents of two claspers side by side. -/
def unionKind : Fin (G.numConstituents + G'.numConstituents) → Constituent :=
  Sum.elim G.kind G'.kind ∘ finSumFinEquiv.symm

/-- The ends of two claspers side by side. -/
def unionEnds :
    (Σ v, Fin (G.unionKind G' v).numEnds) ≃ Fin (G.numEdges + G'.numEdges) × Bool :=
  (finSumFinEquiv.symm.sigmaCongrLeft
      (β := fun s => Fin (Sum.elim G.kind G'.kind s).numEnds)).trans
    ((Equiv.sumSigmaDistrib fun s => Fin (Sum.elim G.kind G'.kind s).numEnds).trans
      (((G.endEquiv).sumCongr G'.endEquiv).trans
        ((Equiv.sumProdDistrib _ _ _).symm.trans (finSumFinEquiv.prodCongr (Equiv.refl _)))))

variable {G G'}

theorem unionEnds_apply (s : Fin G.numConstituents ⊕ Fin G'.numConstituents)
    (x : Fin (G.unionKind G' (finSumFinEquiv s)).numEnds) :
    ∃ y : Fin (Sum.elim G.kind G'.kind s).numEnds, (y : ℕ) = x ∧
      G.unionEnds G' ⟨finSumFinEquiv s, x⟩ = Sum.elim
        (fun i : Fin G.numEdges × Bool => (finSumFinEquiv (.inl i.1), i.2))
        (fun i : Fin G'.numEdges × Bool => (finSumFinEquiv (.inr i.1), i.2))
        (Sum.map G.endEquiv G'.endEquiv
          ((Equiv.sumSigmaDistrib fun s => Fin (Sum.elim G.kind G'.kind s).numEnds) ⟨s, y⟩)) := by
  have h : G.unionKind G' (finSumFinEquiv s) = Sum.elim G.kind G'.kind s := by
    simp [unionKind]
  refine ⟨Fin.cast (congrArg Constituent.numEnds h) x, rfl, ?_⟩
  have e : finSumFinEquiv.symm.sigmaCongrLeft
      (β := fun s => Fin (Sum.elim G.kind G'.kind s).numEnds) ⟨finSumFinEquiv s, x⟩ =
        ⟨s, Fin.cast (congrArg Constituent.numEnds h) x⟩ :=
    Sigma.ext (finSumFinEquiv.symm_apply_apply s)
      ((Fin.heq_ext_iff (congrArg Constituent.numEnds h)).2 rfl)
  refine (congrArg ((Equiv.sumSigmaDistrib fun s => Fin (Sum.elim G.kind G'.kind s).numEnds).trans
    (((G.endEquiv).sumCongr G'.endEquiv).trans
      ((Equiv.sumProdDistrib _ _ _).symm.trans (finSumFinEquiv.prodCongr (Equiv.refl _)))))
    e).trans ?_
  rcases s with v | v
  · rfl
  · rfl

theorem unionKind_left (v : Fin G.numConstituents) :
    G.unionKind G' (finSumFinEquiv (.inl v)) = G.kind v := by simp [unionKind]

theorem unionKind_right (v : Fin G'.numConstituents) :
    G.unionKind G' (finSumFinEquiv (.inr v)) = G'.kind v := by simp [unionKind]

theorem unionEnds_left (v : Fin G.numConstituents)
    (x : Fin (G.unionKind G' (finSumFinEquiv (.inl v))).numEnds) :
    G.unionEnds G' ⟨_, x⟩ =
      (finSumFinEquiv (.inl (G.endEquiv ⟨v, Fin.cast (by rw [unionKind_left]) x⟩).1),
        (G.endEquiv ⟨v, Fin.cast (by rw [unionKind_left]) x⟩).2) := by
  obtain ⟨y, hy, e⟩ := unionEnds_apply (G := G) (G' := G') (.inl v) x
  obtain rfl : y = Fin.cast (by rw [unionKind_left]; rfl) x := Fin.ext hy
  exact e

theorem unionEnds_right (v : Fin G'.numConstituents)
    (x : Fin (G.unionKind G' (finSumFinEquiv (.inr v))).numEnds) :
    G.unionEnds G' ⟨_, x⟩ =
      (finSumFinEquiv (.inr (G'.endEquiv ⟨v, Fin.cast (by rw [unionKind_right]) x⟩).1),
        (G'.endEquiv ⟨v, Fin.cast (by rw [unionKind_right]) x⟩).2) := by
  obtain ⟨y, hy, e⟩ := unionEnds_apply (G := G) (G' := G') (.inr v) x
  obtain rfl : y = Fin.cast (by rw [unionKind_right]; rfl) x := Fin.ext hy
  exact e

theorem turn_cast {k k' : Constituent} (h : k = k') (x : Fin k.numEnds) :
    k.turn x = k'.turn (Fin.cast (congrArg Constituent.numEnds h) x) := by
  subst h; rfl

/-- The union of two claspers with disjoint regular neighbourhoods. -/
def union (G G' : GraphClasper o) (h : Disjoint G.region G'.region) : GraphClasper o where
  numConstituents := G.numConstituents + G'.numConstituents
  numEdges := G.numEdges + G'.numEdges
  kind := G.unionKind G'
  endEquiv := G.unionEnds G'
  constituentChart v := Sum.elim G.constituentChart G'.constituentChart (finSumFinEquiv.symm v)
  edgeChart e := Sum.elim G.edgeChart G'.edgeChart (finSumFinEquiv.symm e)
  constituentChart_isPositiveEmbeddingOn v := by
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective v
    rcases s with v | v
    · rw [unionKind_left, Equiv.symm_apply_apply]; exact G.constituentChart_isPositiveEmbeddingOn v
    · rw [unionKind_right, Equiv.symm_apply_apply]
      exact G'.constituentChart_isPositiveEmbeddingOn v
  edgeChart_isPositiveEmbeddingOn e := by
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective e
    rw [Equiv.symm_apply_apply]
    rcases s with e | e
    exacts [G.edgeChart_isPositiveEmbeddingOn e, G'.edgeChart_isPositiveEmbeddingOn e]
  constituents_disjoint v w hvw := by
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective v
    obtain ⟨t, rfl⟩ := finSumFinEquiv.surjective w
    have hst : s ≠ t := fun e => hvw (e ▸ rfl)
    rcases s with v | v <;> rcases t with w | w <;>
      simp only [unionKind_left, unionKind_right, Equiv.symm_apply_apply, Sum.elim_inl,
        Sum.elim_inr]
    · exact G.constituents_disjoint fun e => hst (e ▸ rfl)
    · exact h.mono (fun x hx => .inl (mem_iUnion.2 ⟨v, hx⟩)) fun x hx =>
        .inl (mem_iUnion.2 ⟨w, hx⟩)
    · exact (h.mono (fun x hx => .inl (mem_iUnion.2 ⟨w, hx⟩)) fun x hx =>
        .inl (mem_iUnion.2 ⟨v, hx⟩)).symm
    · exact G'.constituents_disjoint fun e => hst (e ▸ rfl)
  edges_disjoint e f hef := by
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective e
    obtain ⟨t, rfl⟩ := finSumFinEquiv.surjective f
    have hst : s ≠ t := fun e => hef (e ▸ rfl)
    rcases s with e | e <;> rcases t with f | f <;>
      simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    · exact G.edges_disjoint fun x => hst (x ▸ rfl)
    · exact h.mono (fun x hx => .inr (mem_iUnion.2 ⟨e, hx⟩)) fun x hx =>
        .inr (mem_iUnion.2 ⟨f, hx⟩)
    · exact (h.mono (fun x hx => .inr (mem_iUnion.2 ⟨f, hx⟩)) fun x hx =>
        .inr (mem_iUnion.2 ⟨e, hx⟩)).symm
    · exact G'.edges_disjoint fun x => hst (x ▸ rfl)
  joined := by
    rintro ⟨v, x⟩
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective v
    rcases s with v | v
    · obtain ⟨c, hc⟩ := G.joined ⟨v, Fin.cast (by rw [unionKind_left]) x⟩
      refine ⟨c, fun p hp => ?_⟩
      rw [unionEnds_left]
      simp only [Equiv.symm_apply_apply, Sum.elim_inl, turn_cast (unionKind_left v)]
      exact hc p hp
    · obtain ⟨c, hc⟩ := G'.joined ⟨v, Fin.cast (by rw [unionKind_right]) x⟩
      refine ⟨c, fun p hp => ?_⟩
      rw [unionEnds_right]
      simp only [Equiv.symm_apply_apply, Sum.elim_inr, turn_cast (unionKind_right v)]
      exact hc p hp
  inter_subset v e := by
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective v
    obtain ⟨t, rfl⟩ := finSumFinEquiv.surjective e
    rintro p ⟨hp, hpe⟩
    rcases s with v | v <;> rcases t with e | e <;>
      simp only [unionKind_left, unionKind_right, Equiv.symm_apply_apply, Sum.elim_inl,
        Sum.elim_inr] at hp hpe
    · obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 (G.inter_subset v e ⟨hp, hpe⟩)
      refine mem_iUnion₂.2 ⟨Fin.cast (by rw [unionKind_left]) j, ?_, ?_⟩
      · rw [unionEnds_left]; exact congrArg (fun a => finSumFinEquiv (Sum.inl a)) hj
      · simp only [Equiv.symm_apply_apply, Sum.elim_inl, turn_cast (unionKind_left v)]
        exact hm
    · exact absurd (.inr (mem_iUnion.2 ⟨e, hpe⟩))
        (disjoint_left.1 h (.inl (mem_iUnion.2 ⟨v, hp⟩)))
    · exact absurd (.inl (mem_iUnion.2 ⟨v, hp⟩))
        (disjoint_left.1 h (.inr (mem_iUnion.2 ⟨e, hpe⟩)))
    · obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 (G'.inter_subset v e ⟨hp, hpe⟩)
      refine mem_iUnion₂.2 ⟨Fin.cast (by rw [unionKind_right]) j, ?_, ?_⟩
      · rw [unionEnds_right]; exact congrArg (fun a => finSumFinEquiv (Sum.inr a)) hj
      · simp only [Equiv.symm_apply_apply, Sum.elim_inr, turn_cast (unionKind_right v)]
        exact hm

/-- In a union, what is joined to a constituent of the first clasper comes from it. -/
theorem exists_of_inSameComponent_union (h : Disjoint G.region G'.region)
    {v : Fin G.numConstituents} {w : Fin (G.numConstituents + G'.numConstituents)}
    (hw : (G.union G' h).InSameComponent (finSumFinEquiv (.inl v)) w) :
    ∃ w', w = finSumFinEquiv (.inl w') := by
  induction hw with
  | refl => exact ⟨v, rfl⟩
  | tail _ hadj ih =>
    obtain ⟨w', rfl⟩ := ih
    obtain ⟨i, j, e⟩ := hadj
    rename_i c _
    obtain ⟨t, rfl⟩ := finSumFinEquiv.surjective c
    rcases t with u | u
    · exact ⟨u, rfl⟩
    · replace e := (congrArg Prod.fst (unionEnds_left (G' := G') w' i)).symm.trans
        (e.trans (congrArg Prod.fst (unionEnds_right (G := G) u j)))
      exact absurd (finSumFinEquiv.injective e) Sum.inl_ne_inr

/-- In a union, what is joined to a constituent of the second clasper comes from it. -/
theorem exists_of_inSameComponent_union_right (h : Disjoint G.region G'.region)
    {v : Fin G'.numConstituents} {w : Fin (G.numConstituents + G'.numConstituents)}
    (hw : (G.union G' h).InSameComponent (finSumFinEquiv (.inr v)) w) :
    ∃ w', w = finSumFinEquiv (.inr w') := by
  induction hw with
  | refl => exact ⟨v, rfl⟩
  | tail _ hadj ih =>
    obtain ⟨w', rfl⟩ := ih
    obtain ⟨i, j, e⟩ := hadj
    rename_i c _
    obtain ⟨t, rfl⟩ := finSumFinEquiv.surjective c
    rcases t with u | u
    · replace e := (congrArg Prod.fst (unionEnds_right (G := G) w' i)).symm.trans
        (e.trans (congrArg Prod.fst (unionEnds_left (G' := G') u j)))
      exact absurd (finSumFinEquiv.injective e) Sum.inr_ne_inl
    · exact ⟨u, rfl⟩

end Canon.GraphClasper
