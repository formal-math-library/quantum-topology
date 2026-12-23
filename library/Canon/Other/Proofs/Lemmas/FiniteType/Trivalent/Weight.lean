import Canon.Other.Proofs.Lemmas.FiniteType.CrossProduct.Weight
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Connected

/-!
# The cross product weight of trivalent graphs and the theta graph

The cross product weight is a linear form on trivalent graphs modulo AS and IHX which does not
vanish on the theta graph.
-/

namespace Canon.FiniteType

open JacobiDiagram

theorem isStablePredicate_true {C : Type*} :
    IsStablePredicate fun _ : JacobiDiagram (Skeleton.circles 0) C ↦ True :=
  ⟨fun _ _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl, fun _ _ _ _ _ _ _ ↦ ⟨Iff.rfl, Iff.rfl⟩⟩

/-- The cross product weight as a sum over the labellings of the edges. -/
theorem crossProductWeight_eq_sum_edges {X : Skeleton} {C : Type*} (D : JacobiDiagram X C) {k : ℕ}
    (e : D.Ends → Fin k) (rep : Fin k → D.Ends) (h₁ : ∀ i, e (rep i) = i)
    (h₂ : ∀ a, a = rep (e a) ∨ D.mate a = rep (e a)) :
    D.crossProductWeight = ∑ τ : Fin k → Fin 3, D.labelWeight (τ ∘ e) := by
  refine (Fintype.sum_of_injective (fun τ : Fin k → Fin 3 ↦ τ ∘ e) ?_ _ _ ?_ fun _ ↦ rfl).symm
  · intro τ τ' h
    funext i
    simpa [h₁] using congrFun h (rep i)
  · intro σ hσ
    refine if_neg fun h ↦ hσ ⟨σ ∘ rep, funext fun a ↦ ?_⟩
    rcases h₂ a with ha | ha
    · simp [← ha]
    · simp [← ha, h.1 a]

variable (R : Type) [CommRing R]

/-- The cross product weight as a linear form on all trivalent graphs. -/
noncomputable def trivalentWeight : TrivalentSpace R →ₗ[R] R :=
  JacobiModule.lift (fun D ↦ (D.1.crossProductWeight : R)) <|
    linearCombination_relation_eq_zero isStablePredicate_true _
      (fun D D' e ↦ by rw [crossProductWeight_eq_of_iso e])
      (fun D D' w h ↦ by
        rw [← Int.cast_add, h, crossProductWeight_add_flipVertex, Int.cast_zero])
      (fun D D₁ D₂ u i w j huw he h₁ h₂ ↦ by
        rw [← Int.cast_add, ← Int.cast_add, h₁, h₂, crossProductWeight_add_ihxCycle D.1 huw he,
          Int.cast_zero])

theorem trivalentWeight_mk (D : JacobiDiagram (Skeleton.circles 0) Empty) :
    trivalentWeight R (JacobiModule.mk D trivial) = D.crossProductWeight :=
  JacobiModule.lift_mk _ _ _ _

/-- The theta graph: two vertices, the end `i` of one joined to the end `i` of the other. -/
@[reducible]
def thetaGraph : JacobiDiagram (Skeleton.circles 0) Empty where
  numVertices := 2
  numPoints := fun _ ↦ 0
  numLegs := 0
  colour := Fin.elim0
  mate
    | .inl (w, i) => .inl (w.rev, i)
    | .inr x => .inr x
  mate_involutive := by
    rintro (⟨w, i⟩ | ⟨x, p⟩ | j)
    · simp
    · exact p.elim0
    · exact j.elim0
  mate_ne := by
    rintro (⟨w, i⟩ | ⟨x, p⟩ | j) h
    · have key : ∀ w : Fin 2, w.rev ≠ w := by decide
      exact key w (Prod.mk.inj (Sum.inl.inj h)).1
    · exact p.elim0
    · exact j.elim0

theorem crossProductWeight_thetaGraph : thetaGraph.crossProductWeight = 6 := by
  rw [crossProductWeight]
  decide +kernel

theorem isConnected_thetaGraph : thetaGraph.IsConnected := by
  refine ⟨⟨.inl ((0 : Fin 2), 0)⟩, ?_⟩
  have h : ∀ a : thetaGraph.Ends, thetaGraph.Reach a (vertexEnd (0 : Fin 2) 0) := by
    rintro (⟨w, i⟩ | ⟨x, p⟩ | j)
    · match w with
      | ⟨0, _⟩ => exact reach_vertexEnd _ _ _
      | ⟨1, _⟩ => exact (reach_mate _).trans (reach_vertexEnd (D := thetaGraph) (0 : Fin 2) i 0)
    · exact p.elim0
    · exact j.elim0
  exact fun a b ↦ (h a).trans (h b).symm

end Canon.FiniteType
