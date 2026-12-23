import Canon.Lemmas.WFoam.Classify.Equivalence

/-!
# Expansions from the equations

Theorem 4.17 of Bar-Natan and Dancso, *Finite type invariants of w-knotted objects II*, for
orientable foams: a v-small vertex series and the exponential of wheels on the cap that satisfy R4,
unitarity and the cap equation are the values of an expansion that commutes with the disc unzips
at positive vertices, the direction from the cap equation to homomorphicity of Lemma 4.16.

## Main results

* `WFoamB.exists_isHomomorphicExpansionOn_of_isCapSeries`.
-/

open GradedCompletion (component exp)
open KV KV.Ass

namespace WFoamB

open Diagram ArrowAlgebra ArrowSpace

variable {K : Type*} [Field K] [CharZero K]

/-- **From the equations to an expansion.** -/
theorem exists_isHomomorphicExpansionOn_of_isCapSeries {b : tr K (Fin 2)} {D : tder K 2}
    {g : Ass K (Fin 1)} (hV : IsVertexSeries (exp (wheelsOfTr b + upper D 0)))
    (hC : IsCapSeries (exp (wheelsOfTr b + upper D 0)) (exp (wheelsOfTr (tr.mk g)))) :
    ∃ Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m,
      IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z ∧
        (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧
        IsVertexValue K true Z (exp (wheelsOfTr b + upper D 0)) ∧
        IsPlacedOnStrands K true true (Function.Embedding.refl (Fin 1))
          (exp (wheelsOfTr (tr.mk g))) (capValue K true Z) := by
  obtain ⟨L, a, hD, hL, ha, hk⟩ := exists_isSolution_of_isVertexSeries hV hC
  obtain ⟨Z, hZ, hg, ⟨b', D', hb'⟩, V', c, hV', hL', hc', hck⟩ :=
    exists_isHomomorphicExpansionOn_of_isDufloFunction hL ha
  obtain rfl := ArrowSpace.eq_of_isVertexValue hb' hV'
  obtain ⟨g', hg'⟩ := IsGroupLike.exists_isPlacedOnStrands_exp_wheelSum isOnSkeleton_capGen
    (hg (capGen true).1 (capGen true).2)
  obtain ⟨b₁, e⟩ := StrandWords.exp_wheelSum_add_upper_eq b D
  have hDL : IsVertexTangentialAut (exp (wheelsOfTr b + upper D 0)) L :=
    ⟨b₁, D, e, by rw [hD, tanExp_ins_swap_ins_swap]⟩
  have eD := (eq_ins_swap_of_isVertexTangentialAut hDL).symm.trans
    (eq_ins_swap_of_isVertexTangentialAut hL')
  have eD' : D = D' := by
    refine Subtype.ext (tanExp_injOn_tder D.2 D'.2 ?_)
    rw [← tanExp_ins_swap_ins_swap (D : Fin 2 → Ass K (Fin 2)), tanExp_ins_swap, eD,
      ← tanExp_ins_swap, tanExp_ins_swap_ins_swap]
  subst eD'
  have hw : (wheelsOfTr (tr.mk c) : Series K 1) = wheelsOfTr (tr.mk g) :=
    wheelSum_mk_congr fun k hk2 =>
      smul_right_injective _ (two_ne_zero : (2 : K) ≠ 0) ((hck k).symm.trans (hk k hk2))
  refine ⟨Z, hZ, hg, ?_, hw ▸ hc'⟩
  rwa [eq_of_isVertexSeries hV (hZ.series_equations hg b' D g' hb' hg').1]

end WFoamB
