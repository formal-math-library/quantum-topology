/-
Horizontal chord associators are associators of chord diagrams.
-/
import Canon.Lemmas.KashiwaraVergne.ChordEquations
import Canon.Lemmas.StrandChord.GroupLikeSeries
import Canon.Lemmas.StrandChord.HorizontalAssociator
import Canon.WFoam.HorizontalAssociator

/-!
# Horizontal chord associators

An associator is a group-like element of the completed algebra of chord diagrams on three strands
that becomes `1` when a strand is deleted, is inverted by the exchange of the first and the last
strand and satisfies the pentagon and hexagon equations.  A series in the chords `t¹²`, `t¹³`, `t²³`
represents such an element exactly when `WFoamB.IsHorizontalChordAssociator` holds.

## Main results

* `WFoamB.isHorizontalChordAssociator_iff`
-/

open StrandChord CompletedChordAlgebra GradedCompletion Published3.HorizontalEmbedding
open ChordDiagram (HorizontalAlgebra)
open KV (Ass)

noncomputable section

namespace WFoamB

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- Exchanging the first and the last strand exchanges the two variables of a series. -/
theorem permute_evalChords (φ : Ass K (Fin 2)) :
    permute K (Equiv.swap 0 2) (evalChords K 1 φ) =
      evalChords K 1 (Ass.subst ![Ass.gen 1, Ass.gen 0] φ) := by
  refine Subtype.ext ?_
  have h := KV.eval_subst_swap_smul (K := K) 1 φ
    (ChordAlgebra.of K (Fin 3) (Diagram.chord 0 1)) (ChordAlgebra.of K (Fin 3) (Diagram.chord 1 2))
  rw [one_smul, one_smul, one_smul, one_smul] at h
  rw [coe_evalChords, one_smul, one_smul, h]
  refine coe_pull_evalChords _ ?_ ?_ <;>
    rw [ChordAlgebra.pull_symm_of_chord K _ (by decide), ChordAlgebra.of_chord_symm] <;> rfl

/-- **Horizontal chord associators are associators all of whose chords are horizontal.**  Let the
series `Φ` in the chords `t¹²`, `t¹³`, `t²³` represent the element `x` of the completed algebra of
chord diagrams on three strands.  Then `Φ` is a horizontal chord associator exactly when `x` is
group-like and `x³²¹`, the inverse of `x`, is an associator. -/
theorem isHorizontalChordAssociator_iff (Φ : Ass K (Fin 3)) {x : CompletedChordAlgebra K (Fin 3)}
    (hx : ∀ d, component (ChordAlgebra.degreePart K (Fin 3)) d x = FreeAlgebra.lift K
      ![ChordAlgebra.of K (Fin 3) (Diagram.chord 0 1),
        ChordAlgebra.of K (Fin 3) (Diagram.chord 0 2),
        ChordAlgebra.of K (Fin 3) (Diagram.chord 1 2)]
          (component (FreeAlgebra.gradedPart K (Fin 3)) d Φ)) :
    IsHorizontalChordAssociator Φ ↔
      IsGroupLike x ∧ IsAssociator K (permute K (Equiv.swap 0 2) x) := by
  -- the value of a series in two variables is `x` exactly when the definition holds for it
  have key (Ψ : Ass K (Fin 2)) : evalChords K 1 Ψ = x ↔ ∀ d, FreeAlgebra.lift K
      ![HorizontalAlgebra.chord K (0 : Fin 3) 1 (by decide),
        HorizontalAlgebra.chord K (0 : Fin 3) 2 (by decide),
        HorizontalAlgebra.chord K (1 : Fin 3) 2 (by decide)]
          (component (FreeAlgebra.gradedPart K (Fin 3)) d Φ) =
      FreeAlgebra.lift K ![HorizontalAlgebra.chord K (0 : Fin 3) 1 (by decide),
        HorizontalAlgebra.chord K (1 : Fin 3) 2 (by decide)]
          (component (FreeAlgebra.gradedPart K (Fin 2)) d Ψ) := by
    have e3 : (toChords K 3).comp (FreeAlgebra.lift K
        ![HorizontalAlgebra.chord K (0 : Fin 3) 1 (by decide),
          HorizontalAlgebra.chord K (0 : Fin 3) 2 (by decide),
          HorizontalAlgebra.chord K (1 : Fin 3) 2 (by decide)]) = FreeAlgebra.lift K
      ![ChordAlgebra.of K (Fin 3) (Diagram.chord 0 1),
        ChordAlgebra.of K (Fin 3) (Diagram.chord 0 2),
        ChordAlgebra.of K (Fin 3) (Diagram.chord 1 2)] :=
      FreeAlgebra.hom_ext (funext fun a => by fin_cases a <;> simp [toChords_chord])
    have e2 : (toChords K 3).comp (FreeAlgebra.lift K
        ![HorizontalAlgebra.chord K (0 : Fin 3) 1 (by decide),
          HorizontalAlgebra.chord K (1 : Fin 3) 2 (by decide)]) = FreeAlgebra.lift K
      ![(1 : K) • ChordAlgebra.of K (Fin 3) (Diagram.chord 0 1),
        (1 : K) • ChordAlgebra.of K (Fin 3) (Diagram.chord 1 2)] :=
      FreeAlgebra.hom_ext (funext fun a => by fin_cases a <;> simp [toChords_chord])
    rw [GradedCompletion.ext_iff]
    refine forall_congr' fun d => ?_
    rw [hx, evalChords, component_map, ← e2, ← e3, AlgHom.comp_apply, AlgHom.comp_apply,
      (toChords_injective 3).eq_iff, eq_comm]
  constructor
  · rintro ⟨Ψ, hΨ, h⟩
    obtain rfl := (key Ψ).2 h
    have hG := (Ass.isGroupLike_iff_comul Ψ).1 hΨ.1
    refine ⟨⟨component_zero_evalChords K 1 hG.component_zero, isComulSquare_evalChords K 1 hG⟩, ?_⟩
    rw [permute_evalChords]
    exact isAssociator_evalChords ((KV.isDrinfeldAssociator_iff_subst_swap Ψ).1 hΨ)
  · rintro ⟨hG, hA⟩
    have hG' : IsGroupLike (permute K (Equiv.swap 0 2) x) :=
      ⟨by rw [permute, CompletedChordAlgebra.pull, component_map, hG.component_zero, map_one],
        IsComulSquare.pull hG.comul_component _⟩
    obtain ⟨φ, hφ, hφx⟩ := exists_isDrinfeldAssociator (fun d => by
      rw [permute, CompletedChordAlgebra.pull, component_map, hx]
      refine ChordAlgebra.pull_mem_horizontalPart K _ d _
        (FreeAlgebra.lift_mem_of_mem_gradedPart (fun a => ?_) d _ (component_mem d Φ))
      fin_cases a <;> exact ChordAlgebra.of_chord_mem_horizontalPart K (by decide)) hG' hA
    have h0 : ∀ a : Fin 2, Ass.coeff [] ((![Ass.gen 1, Ass.gen 0] : Fin 2 → Ass K (Fin 2)) a) = 0 :=
      Fin.forall_fin_two.2 ⟨Ass.mem_degreeGE_one_iff.1 (Ass.gen_mem_degreeGE_one 1),
        Ass.mem_degreeGE_one_iff.1 (Ass.gen_mem_degreeGE_one 0)⟩
    have h2 : Ass.subst ![Ass.gen 1, Ass.gen 0] (Ass.subst ![Ass.gen 1, Ass.gen 0] φ) = φ := by
      rw [Ass.subst_subst _ _ h0, show (fun a => Ass.subst ![Ass.gen 1, Ass.gen 0]
        ((![Ass.gen 1, Ass.gen 0] : Fin 2 → Ass K (Fin 2)) a)) = Ass.gen from
          funext (Fin.forall_fin_two.2 ⟨Ass.subst_gen_of_coeff_nil (h0 1),
            Ass.subst_gen_of_coeff_nil (h0 0)⟩), Ass.subst_gen_self]
    refine ⟨_, (KV.isDrinfeldAssociator_iff_subst_swap _).2 (h2.symm ▸ hφ), (key _).1 ?_⟩
    rw [← permute_evalChords, hφx, permute, CompletedChordAlgebra.pull_pull]
    refine (congrArg (CompletedChordAlgebra.pull K · x) (funext fun a => ?_)).trans
      (CompletedChordAlgebra.pull_some K x)
    simp

end WFoamB
