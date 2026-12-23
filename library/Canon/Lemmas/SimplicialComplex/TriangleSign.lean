/-
The signs of the triangles of an oriented complex.
-/
import Canon.Lemmas.SimplicialComplex.OnFinsuppOrientation
import Mathlib.GroupTheory.Perm.Fin

/-!
# The signs of the triangles of an oriented complex

An orientation of the standard realisation of an abstract complex, in dimension two, gives a sign to
the lists of the vertices of its triangles.

* `Geometry.SimplicialComplex.Orientation.triSign`: the sign.
* `Geometry.SimplicialComplex.Orientation.triSign_opposite`: triangles on the two sides of an edge
  have opposite signs.
-/

noncomputable section

open Finset

namespace Geometry.SimplicialComplex

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}

namespace Orientation

variable (ω : (onFinsupp (𝕜 := ℝ) K).Orientation 2) {a b c d : ι}

/-- The sign that an orientation gives to a list of three vertices. -/
def triSign (a b c : ι) : ℤ := ω.toFun (basisList ![a, b, c])

/-- The exchange of two vertices changes the sign. -/
theorem triSign_swap (a b c : ι) : ω.triSign b a c = -ω.triSign a b c := by
  have h := ω.toFun_comp_perm (basisList ![a, b, c]) (Equiv.swap 0 1)
  rw [Equiv.Perm.sign_swap (by decide)] at h
  refine (congrArg ω.toFun (funext fun i => ?_)).trans (h.trans (neg_one_mul _))
  fin_cases i <;> rfl

/-- The sign depends only on the cyclic order. -/
theorem triSign_rotate (a b c : ι) : ω.triSign b c a = ω.triSign a b c := by
  have h := ω.toFun_comp_perm (basisList ![a, b, c]) (finRotate 3)
  rw [sign_finRotate] at h
  refine (congrArg ω.toFun (funext fun i => ?_)).trans (h.trans (one_mul _))
  fin_cases i <;> rfl

/-- Three vertices list a triangle if they are distinct and span a simplex. -/
theorem isOrderedFace_triple : (onFinsupp (𝕜 := ℝ) K).IsOrderedFace (basisList ![a, b, c]) ↔
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ {a, b, c} ∈ K.faces := by
  rw [isOrderedFace_basisList, image_univ_fin_three]
  refine ⟨fun ⟨h, hf⟩ => ⟨h.ne (by decide : (0 : Fin 3) ≠ 1), h.ne (by decide : (0 : Fin 3) ≠ 2),
    h.ne (by decide : (1 : Fin 3) ≠ 2), hf⟩, fun ⟨hab, hac, hbc, hf⟩ => ⟨fun i j h => ?_, hf⟩⟩
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

/-- Three vertices with a sign are those of a triangle. -/
theorem of_triSign_ne_zero (h : ω.triSign a b c ≠ 0) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ {a, b, c} ∈ K.faces :=
  isOrderedFace_triple.1 (not_not.1 (mt (ω.toFun_eq_zero _) h))

/-- Triangles on the two sides of an edge have opposite signs. -/
theorem triSign_opposite (hcd : c ≠ d) (hc : ω.triSign a b c ≠ 0) (hd : ω.triSign a b d ≠ 0) :
    ω.triSign a b c = -ω.triSign a b d := by
  have hcons (x : ι) : (Fin.cons (Finsupp.single x 1) (basisList ![a, b]) : Fin 3 → _) =
      basisList ![x, a, b] := funext fun i => by fin_cases i <;> rfl
  have hface {x : ι} (hx : ω.triSign a b x ≠ 0) :
      (onFinsupp (𝕜 := ℝ) K).IsOrderedFace
        (Fin.cons (Finsupp.single x 1) (basisList ![a, b]) : Fin 3 → _) := by
    rw [ω.triSign_rotate x a b] at hx
    rw [hcons]
    exact not_not.1 (mt (ω.toFun_eq_zero _) hx)
  obtain ⟨hab, -, -, hf⟩ := ω.of_triSign_ne_zero hc
  have hab' : univ.image (basisList ![a, b]) ∈ (onFinsupp (𝕜 := ℝ) K).faces := by
    refine (isOrderedFace_basisList.2 ⟨?_, ?_⟩).2
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    · refine (K.isRelLowerSet_faces hf).2 (image_subset_iff.2 fun i _ => ?_) (univ_nonempty.image _)
      fin_cases i <;> simp
  have h := ω.opposite _ _ (basisList ![a, b]) (single_one_injective.ne hcd) hab' (hface hc)
    (hface hd)
  rw [hcons, hcons] at h
  rw [ω.triSign_rotate c a b, ω.triSign_rotate d a b]
  exact h

/-- Three vertices of a triangle have a sign. -/
theorem triSign_eq_one_or (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hf : {a, b, c} ∈ K.faces) :
    ω.triSign a b c = 1 ∨ ω.triSign b a c = 1 := by
  refine (ω.toFun_eq_one_or _ (isOrderedFace_triple.2 ⟨hab, hac, hbc, hf⟩)).imp_right fun h => ?_
  rw [triSign_swap, neg_eq_iff_eq_neg]
  exact h

end Orientation

end Geometry.SimplicialComplex

end
