/-
Positive numberings of a quasi-regular triangulation exist and are unique up to even permutations.
-/
import Canon.Lemmas.SpineCalculus.QuasiRegular.Coordinates
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Positive numberings

A numbering of the vertices of a tetrahedron is positive exactly when the chart it gives has
local sign one at the barycentre. By invariance of domain every numbering has a sign there, and
renumbering multiplies it by the sign of the permutation: positive numberings exist and any two
differ by even permutations.

## Main results

* `SpineCalculus.isPositiveNumbering_iff`.
* `SpineCalculus.exists_isPositiveNumbering`.
* `SpineCalculus.isPositiveNumbering_mul`, `SpineCalculus.sign_symm_mul_of_isPositiveNumbering`.
-/

open TuraevViro Module Filter Topology
open scoped Manifold

noncomputable section

namespace SpineCalculus

/-- The matrix of a permutation of the positions. -/
def renumberMatrix (ρ : Equiv.Perm (Fin 4)) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i l => if ρ.symm i = l then 1 else 0

/-- The columns of the matrix of a permutation add up to one. -/
theorem sum_renumberMatrix : ∀ (ρ : Equiv.Perm (Fin 4)) (l : Fin 4),
    ∑ i, renumberMatrix ρ i l = 1 := by
  decide

/-- The linear part of a renumbering has the sign of the permutation as determinant. -/
theorem det_renumberMatrix (ρ : Equiv.Perm (Fin 4)) :
    (reducedMatrix (renumberMatrix ρ)).det = (Equiv.Perm.sign ρ : ℤ) := by
  rw [Matrix.det_fin_three]
  revert ρ
  decide

/-- Renumbering permutes the barycentric coordinates. -/
theorem positionCoords_renumber (ρ : Equiv.Perm (Fin 4)) (y : EuclideanSpace ℝ (Fin 3))
    (i : Fin 4) :
    positionCoords (affineChange (renumberMatrix ρ) y) i = positionCoords y (ρ.symm i) := by
  rw [positionCoords_affineChange (sum_renumberMatrix ρ), Finset.sum_eq_single (ρ.symm i)]
  · simp [renumberMatrix]
  · intro l _ hl
    simp [renumberMatrix, hl.symm]
  · simp

/-- Renumbering fixes the barycentre. -/
theorem affineChange_renumber_barycentre (ρ : Equiv.Perm (Fin 4)) :
    affineChange (renumberMatrix ρ) barycentre = barycentre :=
  positionCoords_injective (funext fun i => by simp [positionCoords_renumber])

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The chart of a renumbering is the chart after an affine change of coordinates. -/
theorem tetPoint_renumber (hT : T.IsQuasiRegular) (t : T.Tet) (π ρ : Equiv.Perm (Fin 4)) :
    tetPoint hT t (π * ρ) = tetPoint hT t π ∘ affineChange (renumberMatrix ρ) := by
  funext y
  have e : tetCoords (π * ρ) y = tetCoords π (affineChange (renumberMatrix ρ) y) := by
    funext b
    simp [tetCoords, positionCoords_renumber, Equiv.Perm.mul_def]
  simp only [tetPoint, Function.comp_apply]
  split_ifs with h1 h2 h2
  · exact congrArg (T.tetrahedronMap t) (Subtype.ext e)
  · exact absurd (e ▸ h1) h2
  · exact absurd (e.symm ▸ h2) h1
  · rfl

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- The standard orientation of space carried by an automorphism. -/
theorem map_euclidean (A : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) :
    _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) A
        ((Manifold.Orientation.euclidean 3).toFun y) =
      (((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
        (finCongr finrank_euclideanSpace_fin.symm)).map A).orientation := by
  rw [Basis.orientation_map, Basis.orientation_reindex]
  rfl

variable (hT : T.IsQuasiRegular) {π π' : T.Tet → Equiv.Perm (Fin 4)}

/-- A numbering is positive exactly when its charts have local sign one at the barycentres. -/
theorem isPositiveNumbering_iff :
    T.IsPositiveNumbering o π ↔
      ∀ t, o.HasLocalSign (tetPoint hT t (π t)) barycentre 1 := by
  have hb : ∀ y ∈ {y : EuclideanSpace ℝ (Fin 3) | ∀ l, 0 < positionCoords y l}, ∀ l,
      0 ≤ positionCoords y l := fun y hy l => (hy l).le
  refine forall_congr' fun t => ⟨?_, ?_⟩
  · rintro ⟨g, A, hg, ho, hop⟩
    have heq : g =ᶠ[𝓝 barycentre] tetPoint hT t (π t) := by
      filter_upwards [isOpen_openSimplex.mem_nhds barycentre_mem] with y hy
      rw [tetPoint_eq hT t (hb y hy)]
      exact hg y _ fun i => show tetCoords (π t) y (π t i.succ) = y i by simp [tetCoords]
    refine Manifold.Orientation.HasLocalSign.congr ?_ heq
    exact ⟨A, Or.inl ⟨rfl, (map_euclidean A barycentre).trans ho.symm⟩, hop⟩
  · rintro ⟨A, hA, hop⟩
    refine ⟨tetPoint hT t (π t), A, fun y x hx => ?_, ?_, hop⟩
    · have hsum : positionCoords y 0 = (x : Fin 4 → ℝ) (π t 0) := by
        have h := (Equiv.sum_comp (π t) (x : Fin 4 → ℝ)).trans x.2.1.2
        rw [Fin.sum_univ_succ] at h
        simp only [hx] at h
        simp only [positionCoords, Fin.cons_zero]
        linarith
      have hc : ∀ l, positionCoords y l = (x : Fin 4 → ℝ) (π t l) := fun l => by
        cases l using Fin.cases with
        | zero => exact hsum
        | succ i => simp [hx]
      rw [tetPoint_eq hT t fun l => (hc l).symm ▸ x.2.1.1 _]
      refine congrArg (T.tetrahedronMap t) (Subtype.ext (funext fun b => ?_))
      change tetCoords (π t) y b = _
      simpa [tetCoords] using hc ((π t).symm b)
    · rcases hA with ⟨-, e⟩ | ⟨h, -⟩
      · exact ((map_euclidean A barycentre).symm.trans e).symm
      · norm_num at h

/-- Renumbering multiplies the local sign by the sign of the permutation. -/
theorem hasLocalSign_renumber {t : T.Tet} {π : Equiv.Perm (Fin 4)} {s : ℤ}
    (h : o.HasLocalSign (tetPoint hT t π) barycentre s) (ρ : Equiv.Perm (Fin 4)) :
    o.HasLocalSign (tetPoint hT t (π * ρ)) barycentre ((Equiv.Perm.sign ρ : ℤ) * s) := by
  rw [tetPoint_renumber hT t π ρ]
  refine hasLocalSign_affineChange (det_renumberMatrix ρ) ?_ ?_
  · rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with e | e <;> simp [e]
  · rwa [affineChange_renumber_barycentre]

include hT in
/-- Every quasi-regular triangulation of an oriented manifold has a positive numbering. -/
theorem exists_isPositiveNumbering : ∃ π, T.IsPositiveNumbering o π := by
  have h : ∀ t, ∃ σ : Equiv.Perm (Fin 4), o.HasLocalSign (tetPoint hT t σ) barycentre 1 := by
    intro t
    obtain ⟨s, hs⟩ := Manifold.Orientation.exists_hasLocalSign (by norm_num) o
      isOpen_openSimplex ((continuousOn_tetPoint hT t 1).mono fun y hy l => (hy l).le)
      ((injOn_tetPoint hT t 1).mono fun y hy l => (hy l).le) barycentre_mem
    rcases hs.eq_one_or_neg_one with rfl | rfl
    · exact ⟨1, hs⟩
    · refine ⟨Equiv.swap 1 2, ?_⟩
      simpa using hasLocalSign_renumber hT hs (Equiv.swap 1 2)
  choose σ hσ using h
  exact ⟨σ, (isPositiveNumbering_iff hT).2 hσ⟩

include hT in
/-- An even renumbering of a positive numbering is positive. -/
theorem isPositiveNumbering_mul (hπ : T.IsPositiveNumbering o π)
    (ρ : T.Tet → Equiv.Perm (Fin 4)) (hρ : ∀ t, Equiv.Perm.sign (ρ t) = 1) :
    T.IsPositiveNumbering o fun t => π t * ρ t :=
  (isPositiveNumbering_iff hT).2 fun t => by
    simpa [hρ] using hasLocalSign_renumber hT ((isPositiveNumbering_iff hT).1 hπ t) (ρ t)

include hT in
/-- Two positive numberings differ in each tetrahedron by an even permutation. -/
theorem sign_symm_mul_of_isPositiveNumbering (hπ : T.IsPositiveNumbering o π)
    (hπ' : T.IsPositiveNumbering o π') (t : T.Tet) :
    Equiv.Perm.sign ((π t).symm * π' t) = 1 := by
  have h1 := hasLocalSign_renumber hT ((isPositiveNumbering_iff hT).1 hπ t) ((π t).symm * π' t)
  have e : π t * ((π t).symm * π' t) = π' t := by
    ext x
    simp [Equiv.Perm.mul_def]
  rw [e, mul_one] at h1
  exact Units.ext (h1.unique isOpen_openSimplex
    ((continuousOn_tetPoint hT t _).mono fun y hy l => (hy l).le)
    ((injOn_tetPoint hT t _).mono fun y hy l => (hy l).le) barycentre_mem
    ((isPositiveNumbering_iff hT).1 hπ' t))

end SpineCalculus

end
