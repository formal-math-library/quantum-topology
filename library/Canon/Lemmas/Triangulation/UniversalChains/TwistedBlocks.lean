/-
The twisted boundary matrices as blocks of the boundary over the group ring.
-/
import Canon.Lemmas.Triangulation.UniversalChains.Lifted
import Canon.Lemmas.Torsion.ConjugateBlocks
import Canon.Triangulation.Torsion

/-!
# Twisted boundaries from the boundary over the group ring

The boundary matrix of the chains twisted by a representation is the matrix of the blocks of the
boundary over the group ring.

* `TriangulationB.twistedBoundary_eq_comp`: the identity.
-/

namespace TriangulationB

universe u

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X) {x₀ : X} {F : Type u} [Field F]
  {k : ℕ}

/-- A representation as a homomorphism to matrices. -/
noncomputable def coeffHom (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F) :
    FundamentalGroup X x₀ →* Matrix (Fin k) (Fin k) F :=
  (Units.coeHom _).comp ρ

/-- The twisted boundary consists of the blocks of the boundary over the group ring. -/
theorem twistedBoundary_eq_comp (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (n : ℕ) :
    T.twistedBoundary ρ γ n = Matrix.comp _ _ _ _ F
      ((T.universalBoundary γ n).map (Torsion.representationBlocks (coeffHom ρ))) := by
  classical
  ext ⟨p, i⟩ ⟨q, j⟩
  let f : Fin T.numVertices → F := fun v => if q.1.erase v = p.1 then
    (-1) ^ (q.1.filter (· < v)).card *
      (ρ (T.edgeLoop γ (q.vertex 0) (p.vertex 0)) : Matrix (Fin k) (Fin k) F) i j else 0
  have h := Finset.sum_map Finset.univ q.vertex.toEmbedding f
  have hmap : Finset.univ.map q.vertex.toEmbedding = q.1 := Finset.map_orderEmbOfFin_univ q.1 q.2.2
  rw [hmap] at h
  refine h.trans ?_
  simp only [Matrix.comp_apply, Matrix.map_apply, universalBoundary, Matrix.of_apply, map_sum,
    Matrix.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h1 : (q.1.filter (· < q.vertex.toEmbedding l)).card = l := Simplex.card_filter_lt_vertex q l
  have h2 : q.1.erase (q.vertex.toEmbedding l) = (q.face l).1 := rfl
  simp only [f, h1, h2]
  by_cases hl : q.face l = p
  · rw [if_pos (congrArg Subtype.val hl), if_pos hl, Torsion.representationBlocks_single]
    simp [coeffHom]
  · rw [if_neg fun h' => hl (Subtype.ext h'), if_neg hl, map_zero, Matrix.zero_apply]

end TriangulationB
