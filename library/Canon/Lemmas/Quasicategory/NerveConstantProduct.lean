import Canon.AlgebraicTopology.Quasicategory.Limit
import Canon.AlgebraicTopology.Quasicategory.Operad.Basic
import Canon.Lemmas.Quasicategory.NerveLimit

/-!
# Products of copies of one element in the nerve of a preorder

An element `a` is the product of copies of itself in the nerve of a preorder, over a nonempty
index type, and over the empty one when it is a greatest element; all projections are the
degenerate edge.

## Main results

* `SSet.NerveLimit.exists_limitCone_const`: the limit cone.
-/

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

namespace SSet

namespace NerveLimit

open InitialVertex

/-- The edge of an arrow takes at the two vertices of `Δ[1]` the values of the arrow. -/
theorem yonedaEquiv_symm_edgeOfArrowVertex_app {X : SSet.{u}}
    (v : ((ihom Δ[1]).obj X) _⦋0⦌) (i : Fin 2) :
    (SSet.yonedaEquiv.symm (edgeOfArrowVertex v)).app _ (V i) =
      ((ihom.ev Δ[1]).app X).app _ (V i, v) := by
  rw [edgeOfArrowVertex, Equiv.symm_apply_apply]
  have h2 : (uncurry (SSet.yonedaEquiv.symm v)).app (op ⦋0⦌)
      ((V i, (stdSimplex.isTerminalObj₀.from Δ[1]).app _ (V i)) :
        (Δ[1] : SSet.{u}) _⦋0⦌ × (Δ[0] : SSet.{u}) _⦋0⦌) =
        ((ihom.ev Δ[1]).app X).app _ (V i, (SSet.yonedaEquiv.symm v).app _
          ((stdSimplex.isTerminalObj₀.from Δ[1]).app _ (V i))) := by
    rw [uncurry_eq]
    rfl
  exact h2.trans (congrArg (fun t ↦ ((ihom.ev Δ[1]).app X).app (op ⦋0⦌) (V i, t))
    (InitialVertex.yonedaEquiv_symm_app v _))

/-- An element is the product of copies of itself, over an empty index type only when it is a
greatest element; the projections are any edge from it to itself. -/
theorem exists_limitCone_const {P : Type u} [Preorder P] {a : P} {ι : Type u} {κ : Type w}
    (h : IsEmpty ι → ∀ b, b ≤ a) (f : κ → ι) (e : (nerve P) _⦋1⦌)
    (he₀ : (nerve P).δ 1 e = nerveEquiv.symm a) (he₁ : (nerve P).δ 0 e = nerveEquiv.symm a) :
    ∃ c : (coneSpace (discreteDiagram fun _ : ι ↦ (nerveEquiv.symm a : (nerve P) _⦋0⦌))) _⦋0⦌,
      IsLimitCone c ∧ coneApex c = nerveEquiv.symm a ∧
        ∀ k : κ, edgeOfArrowVertex (O := nerve P) ((evalAt _ ((Sigma.ι
          (fun _ : ι ↦ (Δ[0] : SSet.{u})) (f k)).app _ (stdSimplex.obj₀Equiv.symm 0))).app _
            (coneLegs c)) = e := by
  let x : ι → (nerve P) _⦋0⦌ := fun _ ↦ nerveEquiv.symm a
  let G : ι → ((Δ[0] : SSet.{u}) ⟶ nerve P) := fun i ↦ SSet.yonedaEquiv.symm (x i)
  have hconst : discreteDiagram x = SSet.const (nerveEquiv.symm a) := by
    refine Sigma.hom_ext _ _ fun i ↦ (Sigma.ι_desc G i).trans ?_
    refine SSet.yonedaEquiv.injective ?_
    exact (Equiv.apply_symm_apply _ _).trans
      ((congrArg SSet.yonedaEquiv (comp_const _ _)).trans (yonedaEquiv_const _)).symm
  have hq : ∀ k, (discreteDiagram x).app (op ⦋0⦌) k = nerveEquiv.symm a := fun k ↦
    (congrArg (fun φ : (∐ fun _ : ι ↦ (Δ[0] : SSet.{u})) ⟶ nerve P ↦ φ.app (op ⦋0⦌) k)
      hconst).trans (const_app_zero _ _)
  obtain ⟨c, hc⟩ := (exists_coneApex_eq_iff (discreteDiagram x) (nerveEquiv.symm a)).2
    fun k ↦ (congrArg nerveEquiv (hq k)).ge
  refine ⟨c, (isLimitCone_iff_isGLB _ c).2 ⟨?_, fun b hb ↦ ?_⟩, hc, fun k ↦ ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact coneApex_le _ c k
  · refine le_of_le_of_eq ?_ ((congrArg nerveEquiv hc).trans (Equiv.apply_symm_apply _ _)).symm
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
    · exact h hι b
    · refine le_of_le_of_eq (hb ⟨(Sigma.ι (fun _ : ι ↦ (Δ[0] : SSet.{u})) i).app _
        (stdSimplex.obj₀Equiv.symm 0), rfl⟩) ?_
      exact (congrArg nerveEquiv (hq _)).trans (Equiv.apply_symm_apply _ _)
  · refine SSet.yonedaEquiv.symm.injective (vertexSeparated_nerve P _ _ fun t ↦ ?_)
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    refine (yonedaEquiv_symm_edgeOfArrowVertex_app _ i).trans ?_
    refine (congrArg (fun z ↦ ((ihom.ev Δ[1]).app (nerve P)).app (op ⦋0⦌) (V i, z))
      (evalAt_app _ _)).trans ?_
    fin_cases i
    · refine (ev₂_coneLegs_zero (discreteDiagram x) c _).trans (hc.trans ?_)
      exact (Edge.yonedaEquiv_symm_app_zero (Edge.mk e he₀ he₁)).symm
    · refine (ev₂_coneLegs_one (discreteDiagram x) c _).trans ((hq _).trans ?_)
      exact (Edge.yonedaEquiv_symm_app_one (Edge.mk e he₀ he₁)).symm

end NerveLimit

end SSet
