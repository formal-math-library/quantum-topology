import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Kan
import Canon.Other.Proofs.Lemmas.HigherCategory.SimplicialSpace.TopologicalSimplexZero

/-!
# Paths between vertices of framed bordisms

A framed family over the interval joins its ends.

## Main definitions

* `Canon.Bordism.edgeTime`: the coordinate of the topological interval.
* `Canon.Bordism.StructuredFamily.endAt`, `constPath`: the ends of a path, constant paths.

## Main results

* `Canon.Bordism.π₀_mk_endAt`: the ends of a path lie in one component.
-/

open CategoryTheory Opposite Set Simplicial
attribute [local instance] Canon.TopologicalSimplex.uniqueZero

namespace Canon.Bordism

variable {n : ℕ} {v : MultiSimplex n}

/-- The coordinate of the topological interval. -/
noncomputable def edgeTime : C(TopologicalSimplex 1, unitInterval) where
  toFun s := ⟨s.1 1, s.2.1 1, stdSimplex.le_one s 1⟩
  continuous_toFun :=
    Continuous.subtype_mk ((continuous_apply 1).comp continuous_subtype_val) _

theorem edgeTime_map (i : Fin 2) (s : TopologicalSimplex 0) :
    (edgeTime (TopologicalSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) s) : ℝ) = (i : ℕ) := by
  show FunOnFinite.linearMap ℝ ℝ (fun _ ↦ i) s.1 1 = _
  rw [FunOnFinite.linearMap_apply_apply]
  fin_cases i
  · simp
  · simpa using s.2.2

theorem edgeTime_δ_one (s : TopologicalSimplex 0) :
    edgeTime (TopologicalSimplex.map (SimplexCategory.δ 1 : ⦋0⦌ ⟶ ⦋1⦌) s) = 0 := by
  refine Subtype.ext ?_
  rw [show (SimplexCategory.δ 1 : ⦋0⦌ ⟶ ⦋1⦌) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 by
    ext x; fin_cases x; rfl]
  simpa using edgeTime_map 0 s

theorem edgeTime_δ_zero (s : TopologicalSimplex 0) :
    edgeTime (TopologicalSimplex.map (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌) s) = 1 := by
  refine Subtype.ext ?_
  rw [show (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 by
    ext x; fin_cases x; rfl]
  simpa using edgeTime_map 1 s

namespace StructuredFamily

/-- The framed family at an end of a framed family over the interval. -/
noncomputable abbrev endAt {k : Fin n → ℕ} (η : StructuredFamily (framingStructure n) 1 k ⦋1⦌)
    (i : Fin 2) : StructuredFamily (framingStructure n) 1 k ⦋0⦌ :=
  η.reindex some (fun _ ↦ OrderHom.id) (SimplexCategory.δ i)

/-- The constant path at a framed vertex. -/
noncomputable abbrev constPath {k : Fin n → ℕ}
    (σ : StructuredFamily (framingStructure n) 1 k ⦋0⦌) :
    StructuredFamily (framingStructure n) 1 k ⦋1⦌ :=
  σ.reindex some (fun _ ↦ OrderHom.id) (SimplexCategory.σ 0)

variable {k : Fin n → ℕ} {σ : StructuredFamily (framingStructure n) 1 k ⦋0⦌}

/-- A path which has the member of a vertex at its start starts at the vertex. -/
theorem endAt_one_eq {η : StructuredFamily (framingStructure n) 1 k ⦋1⦌}
    (h : ∀ s, (edgeTime s : ℝ) = 0 → η.SameMember s σ.constPath s) : η.endAt 1 = σ := by
  refine eq_of_sameMember fun s ↦ ?_
  have e := Subtype.ext_iff.1 (edgeTime_δ_one s)
  refine (sameMember_reindex η _ s).trans ((h _ e).trans ?_)
  have := sameMember_reindex σ (SimplexCategory.σ 0 : ⦋1⦌ ⟶ ⦋0⦌)
    (TopologicalSimplex.map (SimplexCategory.δ 1 : ⦋0⦌ ⟶ ⦋1⦌) s)
  convert this using 1
  exact Subsingleton.elim _ _

theorem intervals_constPath_lo (i : Fin n) (t : Fin (k i + 1)) (s : TopologicalSimplex 1) :
    (σ.constPath.family.intervals i).lo t s = (σ.family.intervals i).lo t default :=
  congrArg ((σ.family.intervals i).lo t) (Subsingleton.elim _ _)

theorem intervals_constPath_hi (i : Fin n) (t : Fin (k i + 1)) (s : TopologicalSimplex 1) :
    (σ.constPath.family.intervals i).hi t s = (σ.family.intervals i).hi t default :=
  congrArg ((σ.family.intervals i).hi t) (Subsingleton.elim _ _)

theorem mem_total_constPath {e : Ambient n} {s : TopologicalSimplex 1} :
    (e, s) ∈ σ.constPath.family.total ↔ (e, default) ∈ σ.family.total :=
  ((sameMember_reindex σ _ s).1.mem_total_iff e).trans (by rw [Subsingleton.elim default])

end StructuredFamily

/-- The ends of a framed family over the interval are in one component. -/
theorem π₀_mk_endAt (η : StructuredFamily (framingStructure n) 1 (fun i ↦ (v i).len) ⦋1⦌) :
    SSet.π₀.mk (X := ((PBordFr n).level 1).obj (op v)) (η.endAt 1) = SSet.π₀.mk (η.endAt 0) :=
  SSet.π₀.sound (SSet.Edge.mk (X := ((PBordFr n).level 1).obj (op v)) η rfl rfl)

end Canon.Bordism
