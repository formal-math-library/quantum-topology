import Canon.Models.FinalPoint.IdPoint

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits
  SimplicialCategory

noncomputable section

namespace SSet

/-- The empty simplicial set. -/
def _root_.FinalPoint.emptySSet : SSet.{u} := (Functor.const _).obj PEmpty

/-- The empty Kan complex (horns are nonempty, so every horn filling problem is vacuous). -/
def emptyK : Kan.{u} :=
  ⟨FinalPoint.emptySSet, KanComplex.iff.2 fun _ i f _ =>
    (yonedaEquiv (f _ (Fin.succAbove_ne i 0)) : PEmpty).elim⟩

/-- The vertex `∅` of `S`. -/
def emptyV : Spc.{u} _⦋0⦌ := kanComplexNerve.ofKanComplex emptyK

/-- The simplex `(0 → 1, const 0)` of `Δ¹ ⊗ Δ⁰`. -/
def edgeQ : (Δ[1] ⊗ Δ[0] : SSet.{u + 1}) _⦋1⦌ :=
  (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), stdSimplex.const 0 0 _)

/-- `Map_S(Δ⁰, ∅)` has no vertex: its edge would give a map `Δ⁰ ⟶ ∅`. -/
theorem isEmpty_homSpace_pt_empty : IsEmpty ((homSpace Spc.{u} pt.{u} emptyV.{u}) _⦋0⦌) := by
  refine ⟨fun a => ?_⟩
  let E : kanComplexNerve.{u} _⦋1⦌ := uncurryVal a edgeQ
  have h1 : E.obj ⟨⟨1⟩⟩ = emptyK := homSpaceTailObj _ _ _ a 1 edgeQ 1 rfl
  have h0 : E.obj ⟨⟨0⟩⟩ = ptK.{u} :=
    congrArg (fun A : Spc.{u} _⦋0⦌ => A.obj ⟨⟨0⟩⟩)
      (homSpaceHeadFace _ _ _ a 1 edgeQ 0 (Nat.zero_le _) fun j hj => by
        obtain rfl : j = 0 := Fin.ext (Nat.le_zero.mp hj)
        rfl)
  have v0 : (E.obj ⟨⟨0⟩⟩).obj _⦋0⦌ := by
    rw [h0]
    exact stdSimplex.obj₀Equiv.symm 0
  have v1 := (kanComplexNerve.edgeMap E).app _ v0
  rw [h1] at v1
  exact (v1 : PEmpty).elim

/-- A simplicial set with no vertex is not contractible: `toUnit` is no trivial fibration (no
lift against `∂Δ⁰ ⟶ Δ⁰`). -/
theorem not_trivialFibrations_toUnit_of_isEmpty {A : SSet.{u}} (hA : IsEmpty (A _⦋0⦌)) :
    ¬ trivialFibrations (toUnit A) := by
  intro h
  have hl := h (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
    (show Mono (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι from inferInstance)
  have sq : CommSq (Subcomplex.isInitialBot.to A) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (toUnit _) (toUnit _) := ⟨toUnit_unique _ _⟩
  exact hA.false (yonedaEquiv sq.lift)

/-- Both ends of the degenerate edge `id_x` of `S^{Δ¹}` are `x`. -/
theorem evalAt_diagramVertex_const (x : Spc.{u} _⦋0⦌) (k : Δ[1] _⦋0⦌) :
    (evalAt Spc.{u} k).app _ (diagramVertex (const x : Δ[1] ⟶ Spc.{u})) = x := by
  unfold diagramVertex
  rw [← yonedaEquiv_comp]
  unfold evalAt
  rw [curry_evAt, lift_fst_assoc, comp_const, yonedaEquiv_const]

end SSet
