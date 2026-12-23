/-
The faces of a graph with one marked edge.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.GraphFaces
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Laplacian

/-!
# Graphs with a marked edge

One edge of a graph carries a form `λ` in place of the propagator, of one degree less, smooth on
the two-point space.  Under Stokes' formula the variation of the graph along `d λ` on that edge
splits into a part tending to exact variations and the faces of the strata with both ends of the
edge among the collapsing points.

## Main definitions

* `QuantisationTheory.BVBFV.markedFactors`: the factors of a graph with `λ` on one edge.
* `QuantisationTheory.BVBFV.markStrata`: the strata with both ends of the edge among their points.
* `QuantisationTheory.BVBFV.markedFaceValue`: the face of a stratum with the mark.

## Main results

* `QuantisationTheory.BVBFV.isRegular_markedFactors`
* `QuantisationTheory.BVBFV.sum_degree_markedFactors`
* `QuantisationTheory.BVBFV.configurationPoint_boundaryCollapse_ne`,
  `QuantisationTheory.BVBFV.configurationPoint_interiorCollapse_ne`: elsewhere the ends stay apart.

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n : ℕ}

/-- The points of a stratum. -/
def stratumMembers {k m : ℕ} : Stratum k m → Finset (Fin k ⊕ Fin m)
  | Sum.inl T => T.1.1.disjSum T.1.2
  | Sum.inr T => T.1.disjSum ∅

/-- The propagator replaced by a form of another degree. -/
def markFactor {P : PolarisedManifold n} {k m q : ℕ} (lam : P.PairForm q) :
    PointFactor n k m P.M P.N → PointFactor n k m P.M P.N
  | .edge p p' => .pair p p' q lam
  | j => j

section Graph

variable {P : PolarisedManifold n} {q : ℕ} (lam : P.PairForm q) {ι : Type}
  {V : Interaction n P.M ι} {G : GaugeData n P.M P.N} {k : ℕ} {τ : Fin k → V.Monomial}
  {l : List (G.variables ι).Point}
  (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
  (i : Fin (graphSlots V G τ l Γ).length)

/-- The factors of a graph with `λ` on the edge at the slot `i`. -/
def markedFactors : List (PointFactor n k (boundaryCount G l) P.M P.N) :=
  (graphPointFactors Γ).set i (markFactor lam (slotPointFactor Γ ((graphSlots V G τ l Γ).get i)))

open Classical in
/-- The strata with both ends of the edge at the slot `i` among their points. -/
def markStrata : Finset (Stratum k (boundaryCount G l)) :=
  Finset.univ.filter fun T => ∃ g g', (graphSlots V G τ l Γ).get i = Sum.inr g ∧
    Γ g = Sum.inl g' ∧ g.vertex ∈ stratumMembers T ∧ g'.vertex ∈ stratumMembers T

/-- The face of a stratum of the graph with `λ` on the edge at the slot `i`, with the sign of the
graph and that of the factors before the edge. -/
def markedFaceValue (T : Stratum k (boundaryCount G l)) : ℂ :=
  (((graphSign Γ : ℤˣ) : ℤ) : ℂ) *
    (-1) ^ slotDegreeSum Γ ((graphSlots V G τ l Γ).take i) *
    stratumFace G (markedFactors lam Γ i) T fun _ => 1

variable {lam Γ i} {g g' : HalfEdge V G τ l}

/-- The factor at a slot of an edge. -/
theorem slotPointFactor_edge (hg : Γ g = Sum.inl g') :
    slotPointFactor Γ (Sum.inr g) = PointFactor.edge g.vertex g'.vertex := by
  simp [slotPointFactor, insertionPointFactor, hg]

/-- The factors with the mark, for a known edge. -/
theorem markedFactors_eq (hi : (graphSlots V G τ l Γ).get i = Sum.inr g) (hg : Γ g = Sum.inl g') :
    markedFactors lam Γ i =
      (graphPointFactors Γ).set i (PointFactor.pair g.vertex g'.vertex q lam) := by
  rw [markedFactors, hi, slotPointFactor_edge hg]
  rfl

/-- A stratum contains the mark exactly when it contains both ends. -/
theorem mem_markStrata_iff (hi : (graphSlots V G τ l Γ).get i = Sum.inr g)
    (hg : Γ g = Sum.inl g') (T : Stratum k (boundaryCount G l)) :
    T ∈ markStrata Γ i ↔ g.vertex ∈ stratumMembers T ∧ g'.vertex ∈ stratumMembers T := by
  classical
  simp only [markStrata, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, a', ha, ha', h⟩
    obtain rfl : a = g := Sum.inr.inj (ha.symm.trans hi)
    obtain rfl : a' = g' := Sum.inl.inj (ha'.symm.trans hg)
    exact h
  · exact fun h => ⟨g, g', hi, hg, h⟩

/-- The factors with the mark are regular. -/
theorem isRegular_markedFactors (hG : IsStokesGaugeData P G) (hΓ : IsGraph V G τ l Γ)
    (hi : i ∈ edgeSlotSet Γ) (hlam : IsSmoothOnTwoPoints P lam) :
    ∀ j ∈ markedFactors lam Γ i, j.IsRegular := by
  classical
  obtain ⟨g, g', hget, hg⟩ := (Finset.mem_filter.1 hi).2
  rw [markedFactors_eq hget hg]
  intro j hj
  rcases List.mem_or_eq_of_mem_set hj with h | rfl
  · exact isRegular_graphPointFactors hG hΓ j h
  · exact ⟨(hΓ.1 g g' hg).2.vertex_ne, hlam⟩

/-- The degree of the factors with the mark. -/
theorem sum_degree_markedFactors (hi : i ∈ edgeSlotSet Γ) :
    ((markedFactors lam Γ i).map PointFactor.degree).sum + n =
      slotDegreeSum Γ (graphSlots V G τ l Γ) + q := by
  classical
  obtain ⟨g, g', hget, hg⟩ := (Finset.mem_filter.1 hi).2
  rw [markedFactors_eq hget hg, ← sum_degree_graphPointFactors]
  have hlen : i.1 < (graphPointFactors Γ).length := by simp [graphPointFactors]
  have hget' : (graphPointFactors Γ)[i.1] = PointFactor.edge g.vertex g'.vertex := by
    simp only [graphPointFactors, List.getElem_map]
    rw [← slotPointFactor_edge hg, ← hget]
    rfl
  conv_rhs => rw [← List.take_append_drop i.1 (graphPointFactors Γ),
    List.drop_eq_getElem_cons hlen, hget']
  rw [List.set_eq_take_append_cons_drop, if_pos hlen]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, PointFactor.degree]
  omega

end Graph

/-- Away from the points of a boundary stratum different labels stay apart at the collapse. -/
theorem configurationPoint_boundaryCollapse_ne {P : PolarisedManifold n} {k m : ℕ}
    (T : BoundaryStratum k m) {x' : Fin (T.1.1ᶜ).card → P.M} {y' : Fin ((T.1.2ᶜ).card + 1) → P.N}
    (hinj : Injective (configurationPoint P.incl x' y')) {p p' : Fin k ⊕ Fin m} (hne : p ≠ p')
    (h : ¬(p ∈ stratumMembers (Sum.inl T) ∧ p' ∈ stratumMembers (Sum.inl T))) :
    configurationPoint P.incl (boundaryCollapse P T.bulk T.side x' y').1
        (boundaryCollapse P T.bulk T.side x' y').2 p ≠
      configurationPoint P.incl (boundaryCollapse P T.bulk T.side x' y').1
        (boundaryCollapse P T.bulk T.side x' y').2 p' := by
  set z := boundaryCollapse P T.bulk T.side x' y' with hz
  -- the outer label of a point
  have key : ∀ a : Fin k ⊕ Fin m, ∃ b : Fin (T.1.1ᶜ).card ⊕ Fin ((T.1.2ᶜ).card + 1),
      configurationPoint P.incl z.1 z.2 a = configurationPoint P.incl x' y' b ∧
        (a ∈ stratumMembers (Sum.inl T) → b = Sum.inr 0) ∧
        (a ∉ stratumMembers (Sum.inl T) → b ≠ Sum.inr 0 ∧
          a = Sum.elim (fun i => Sum.inl (T.bulk (Sum.inr i)))
            (Fin.cases a fun i => Sum.inr (T.side (Sum.inr i))) b) := by
    rintro (v | c)
    · obtain ⟨i | i, rfl⟩ := T.bulk.surjective v
      · refine ⟨Sum.inr 0, by simp [hz, boundaryCollapse, configurationPoint], fun _ => rfl,
          fun hn => absurd (Finset.inl_mem_disjSum.2 (T.bulk_inl_mem i)) hn⟩
      · exact ⟨Sum.inl i, by simp [hz, boundaryCollapse, configurationPoint],
          fun hm => absurd (Finset.inl_mem_disjSum.1 hm) (T.bulk_inr_notMem i),
          fun _ => ⟨Sum.inl_ne_inr, rfl⟩⟩
    · obtain ⟨i | i, rfl⟩ := T.side.surjective c
      · refine ⟨Sum.inr 0, by simp [hz, boundaryCollapse, configurationPoint], fun _ => rfl,
          fun hn => absurd (Finset.inr_mem_disjSum.2 (T.side_inl_mem i)) hn⟩
      · exact ⟨Sum.inr i.succ, by simp [hz, boundaryCollapse, configurationPoint, Fin.tail],
          fun hm => absurd (Finset.inr_mem_disjSum.1 hm) (T.side_inr_notMem i),
          fun _ => ⟨fun e => Fin.succ_ne_zero _ (Sum.inr.inj e), by simp⟩⟩
  obtain ⟨b, hb, hbm, hbo⟩ := key p
  obtain ⟨b', hb', hbm', hbo'⟩ := key p'
  rw [hb, hb']
  intro he
  obtain rfl := hinj he
  by_cases hp : p ∈ stratumMembers (Sum.inl T)
  · exact (hbo' fun hp' => h ⟨hp, hp'⟩).1 (hbm hp)
  by_cases hp' : p' ∈ stratumMembers (Sum.inl T)
  · exact (hbo hp).1 (hbm' hp')
  obtain ⟨hb0, e⟩ := hbo hp
  obtain ⟨-, e'⟩ := hbo' hp'
  rcases b with b | b
  · exact hne (e.trans e'.symm)
  · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 fun e0 => hb0 (congrArg Sum.inr e0)
    exact hne (e.trans (by simpa using e'.symm))

/-- Away from the points of an interior stratum different labels stay apart at the collapse. -/
theorem configurationPoint_interiorCollapse_ne {P : PolarisedManifold n} {k m : ℕ}
    (T : InteriorStratum k) {x' : Fin ((T.1ᶜ).card + 1) → P.M} {y : Fin m → P.N}
    (hinj : Injective (configurationPoint P.incl x' y)) {p p' : Fin k ⊕ Fin m} (hne : p ≠ p')
    (h : ¬(p ∈ stratumMembers (Sum.inr T) ∧ p' ∈ stratumMembers (Sum.inr T))) :
    configurationPoint P.incl (interiorCollapse P T.points x' y).1
        (interiorCollapse P T.points x' y).2 p ≠
      configurationPoint P.incl (interiorCollapse P T.points x' y).1
        (interiorCollapse P T.points x' y).2 p' := by
  set z := interiorCollapse P T.points x' y with hz
  have key : ∀ a : Fin k ⊕ Fin m, ∃ b : Fin ((T.1ᶜ).card + 1) ⊕ Fin m,
      configurationPoint P.incl z.1 z.2 a = configurationPoint P.incl x' y b ∧
        (a ∈ stratumMembers (Sum.inr T) → b = Sum.inl 0) ∧
        (a ∉ stratumMembers (Sum.inr T) → b ≠ Sum.inl 0 ∧
          a = Sum.elim (Fin.cases a fun i => Sum.inl (T.points (Sum.inr i))) Sum.inr b) := by
    rintro (v | c)
    · obtain ⟨i | i, rfl⟩ := T.points.surjective v
      · refine ⟨Sum.inl 0, by simp [hz, interiorCollapse, configurationPoint], fun _ => rfl,
          fun hn => absurd (Finset.inl_mem_disjSum.2 (T.points_inl_mem i)) hn⟩
      · exact ⟨Sum.inl i.succ, by simp [hz, interiorCollapse, configurationPoint, Fin.tail],
          fun hm => absurd (Finset.inl_mem_disjSum.1 hm) (T.points_inr_notMem i),
          fun _ => ⟨fun e => Fin.succ_ne_zero _ (Sum.inl.inj e), by simp⟩⟩
    · refine ⟨Sum.inr c, by simp [hz, interiorCollapse, configurationPoint], fun hm => ?_,
        fun _ => ⟨Sum.inr_ne_inl, rfl⟩⟩
      exact absurd (Finset.inr_mem_disjSum.1 hm) (Finset.notMem_empty _)
  obtain ⟨b, hb, hbm, hbo⟩ := key p
  obtain ⟨b', hb', hbm', hbo'⟩ := key p'
  rw [hb, hb']
  intro he
  obtain rfl := hinj he
  by_cases hp : p ∈ stratumMembers (Sum.inr T)
  · exact (hbo' fun hp' => h ⟨hp, hp'⟩).1 (hbm hp)
  by_cases hp' : p' ∈ stratumMembers (Sum.inr T)
  · exact (hbo hp).1 (hbm' hp')
  obtain ⟨hb0, e⟩ := hbo hp
  obtain ⟨-, e'⟩ := hbo' hp'
  rcases b with b | b
  · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 fun e0 => hb0 (congrArg Sum.inl e0)
    exact hne (e.trans (by simpa using e'.symm))
  · exact hne (e.trans e'.symm)

end QuantisationTheory.BVBFV
