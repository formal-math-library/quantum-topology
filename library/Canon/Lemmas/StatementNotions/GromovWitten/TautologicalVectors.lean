import Canon.Lemmas.GopakumarVafa.TautologicalCohomology.LineForms

/-!
# The tautological line in the plane

The homogeneous coordinates are two functions on the tautological line of the projective line.  By
them its sections, pulled back along a morphism to the projective line, are the vectors of two
functions that lie on the line through the homogeneous coordinates of the morphism.

## Main results

* `GromovWitten.exists_coordinates_pullbackTautologicalLine`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial
open ClassicalLanglands

attribute [local instance] MvPolynomial.gradedAlgebra

namespace GromovWitten

variable {k : Type} [Field k] {C : Scheme.{0}} (φ : C ⟶ (projectiveLine k).left)

/-- **The pull back of the tautological line is a line in the plane.**  There are two homogeneous
coordinates on it with values in the functions on `C`.  A vector `v` of two functions on an open
set is the vector of the coordinates of a section, and then of exactly one, if and only if it lies
on the line through the homogeneous coordinates of `φ`: where `x i ≠ 0`, the function `v j` is
`x j / x i` times `v i`. -/
theorem exists_coordinates_pullbackTautologicalLine :
    ∃ x : Fin 2 → (pullbackTautologicalLine φ ⟶ SheafOfModules.unit C.ringCatSheaf),
      ∀ (V : C.Opens) (v : Fin 2 → Γ(C, V)),
        (∃! s : Γ(pullbackTautologicalLine φ, V), ∀ l, (x l).app V s = v l) ↔
          ∀ i j, restrictFun (inf_le_left : V ⊓ φ ⁻¹ᵁ standardChart k i ≤ V) (v j) =
            restrictFun inf_le_right (φ.app (standardChart k i) (coordinateRatio k i j)) *
              restrictFun inf_le_left (v i) := by
  have hf := isFormValues_coordinateValue φ
  have hU := iSup_preimage_standardChart φ
  refine ⟨coordinateForm φ, fun V v => ⟨?_, fun hv => ?_⟩⟩
  · rintro ⟨s, hs, -⟩ i j
    let s' : cocycleSections (fun i => φ ⁻¹ᵁ standardChart k i) (tautologicalTransition φ) V := s
    have hs' (l : Fin 2) : cocycleFormValue hU (hf l) s' = v l := hs l
    have hspec (l : Fin 2) := cocycleFormValue_spec hU (hf l) s' i
    rw [← hs' j, ← hs' i]
    refine (hspec j).trans (Eq.trans ?_ (congrArg (_ * ·) (hspec i)).symm)
    rw [coordinateValue_self, map_one, mul_one]
    exact mul_comm _ _
  · have hmem : (fun i => restrictFun inf_le_left (v i)) ∈
        cocycleSections (fun i => φ ⁻¹ᵁ standardChart k i) (tautologicalTransition φ) V := by
      intro i j T hV hi hj
      have h := congrArg (restrictFun (le_inf hV hi)) (hv i j)
      rw [map_mul, restrictFun_restrictFun, restrictFun_restrictFun, restrictFun_restrictFun] at h
      rw [restrictFun_restrictFun, restrictFun_restrictFun]
      exact h.trans (congrArg (· * _) (restrictFun_restrictFun _ _ _).symm)
    refine ⟨(⟨_, hmem⟩ : cocycleSections _ _ V), fun l => ?_, fun s hs => ?_⟩
    · refine eq_cocycleFormValue hU (hf l) ⟨_, hmem⟩ fun i => ?_
      exact (hv i l).trans (mul_comm _ _)
    · let s' : cocycleSections (fun i => φ ⁻¹ᵁ standardChart k i) (tautologicalTransition φ) V := s
      refine Subtype.ext (a1 := s') (funext fun i => ?_)
      have h := cocycleFormValue_spec hU (hf i) s' i
      rw [coordinateValue_self, map_one, mul_one] at h
      exact h.symm.trans (congrArg (restrictFun inf_le_left) (hs i))

end GromovWitten

end
