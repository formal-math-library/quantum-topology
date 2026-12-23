/-
Pieces of a linked triangulation.
-/
import Canon.Lemmas.SpineCalculus.Moves.CarrierEdges

/-!
# Pieces of a linked triangulation

Equal points of two tetrahedra have the same coordinates up to their order. A tetrahedron is a
piece when it is, up to renaming its vertices, a given map of the simplex.

## Main results

* `SpineCalculus.exists_perm_of_tetMap_eq`: equal points have the same coordinates up to order.
-/

noncomputable section

open TuraevViro

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- Points of two tetrahedra with the same image have the same coordinates up to order. -/
theorem exists_perm_of_tetMap_eq (hT : T.IsQuasiRegular) {t u : T.Tet}
    {x y : stdSimplex ℝ (Fin 4)} (h : tetMap hT t x = tetMap hT u y) :
    ∃ σ : Equiv.Perm (Fin 4), y = renamePoint σ x := by
  let S : (Σ t : T.Tet, TuraevViro.truncatedTetrahedron (T.ideal t)) → Prop := fun c =>
    ∃ σ : Equiv.Perm (Fin 4), (c.2 : Fin 4 → ℝ) = (x : Fin 4 → ℝ) ∘ σ.symm
  have hS : ∀ p q, GlueStep T.side T.perm T.ideal p q → (S p ↔ S q) := by
    rintro p q ⟨f, -, -, -, hq⟩
    constructor
    · rintro ⟨σ, hσ⟩
      exact ⟨T.perm f * σ, by rw [hq, hσ]; rfl⟩
    · rintro ⟨σ, hσ⟩
      refine ⟨(T.perm f).symm * σ, funext fun c => ?_⟩
      have := congrFun (hσ.symm.trans hq) (T.perm f c)
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at this
      exact this.symm
  obtain ⟨σ, hσ⟩ := (QuotInvariant.iff_of_mk_eq hS (a := ⟨t, simplexPoint hT t x⟩)
    (b := ⟨u, simplexPoint hT u y⟩) (T.homeo.injective h)).1 ⟨1, rfl⟩
  exact ⟨σ, Subtype.ext hσ⟩

/-- The coordinates of the centre of a tetrahedron. -/
theorem barycenter_four (b : Fin 4) :
    ((stdSimplex.barycenter : stdSimplex ℝ (Fin 4)) : Fin 4 → ℝ) b = 1 / 4 :=
  (stdSimplex.barycenter_apply b).trans (by simp)

/-- No coordinate of the centre vanishes, in any order. -/
theorem renamePoint_barycenter_ne_zero (π : Equiv.Perm (Fin 4)) (b : Fin 4) :
    (renamePoint π stdSimplex.barycenter : Fin 4 → ℝ) b ≠ 0 :=
  (barycenter_four (π.symm b)).trans_ne (by norm_num)

namespace LinkedTriangulation

/-- The tetrahedron `z` of `Y` is, up to renaming, the piece `φ`. -/
def IsPiece (Y : LinkedTriangulation M) (z : Y.tri.Tet) (φ : stdSimplex ℝ (Fin 4) → M) : Prop :=
  ∃ π : Equiv.Perm (Fin 4), ∀ x, tetMap Y.quasiRegular z x = φ (renamePoint π x)

end LinkedTriangulation

end SpineCalculus

end
