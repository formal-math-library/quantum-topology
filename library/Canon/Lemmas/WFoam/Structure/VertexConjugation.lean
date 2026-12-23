/-
The tangential automorphism of a vertex value is its action on the arrows to a third strand.
-/
import Canon.Lemmas.KashiwaraVergne.TauTuple
import Canon.Lemmas.WFoam.Structure.ArrowsTo
import Canon.Lemmas.WFoam.Structure.VertexAutUnique
import Canon.Lemmas.WFoam.Translate.CompatibleEquations

/-!
# The action of a vertex value on the arrows to a third strand

Conjugation by the value `V = e^b e^{uD}` of a vertex acts on the Lie series in the arrows from its
two strands to a third one, by the tangential automorphism attached to `V` (Bar-Natan–Dancso II,
Section 4.5).

## Main results

* `WFoamB.StrandWords.injOn_evalGen_arrowsTo`: a Lie series is determined by its value at the arrows
  to a further strand.
* `WFoamB.isVertexTangentialAut_iff_conj`: **the tangential automorphism attached to `V` is
  conjugation by `V`.**
-/

open GradedCompletion (exp component)
open KV KV.Ass

namespace WFoamB

variable {K : Type*} [Field K] [CharZero K]

namespace StrandWords

/-- A Lie series is determined by its value at the arrows to a further strand. -/
theorem injOn_evalGen_arrowsTo {n : ℕ} :
    Set.InjOn (Ass.evalGen (arrowsTo K)) (lie K (Fin n) : Set (Ass K (Fin n))) := by
  have hT (f : Ass K (Fin n)) (hf : f ∈ lie K (Fin n)) :
      Pi.single (Fin.last n) (subst (strandSum K (forgetLast n)) f) ∈ tder K (n + 1) := by
    refine mem_tder_iff.2 fun k => ?_
    rcases eq_or_ne k (Fin.last n) with rfl | hk
    · rw [Pi.single_eq_same]
      refine ⟨Ass.subst_mem_lie (fun l => ?_) hf, ?_⟩
      · rw [strandSum_forgetLast]
        exact gen_mem_lie _
      · rw [Ass.coeff_subst_strandSum, if_neg (by simp [forgetLast])]
    · rw [Pi.single_eq_of_ne hk]
      exact ⟨zero_mem _, map_zero _⟩
  intro f hf f' hf' h
  rw [← treeSeries_single_last_eq_evalGen, ← treeSeries_single_last_eq_evalGen] at h
  have hD := (ArrowAlgebra.eq_of_upper_add_wheelSum_eq (D := ⟨_, hT f hf⟩) (D' := ⟨_, hT f' hf'⟩)
    (α := 0) (α' := 0) (f := 0) (f' := 0) (by
      rw [← treeSeries_eq_upper, ← treeSeries_eq_upper]
      simpa using h)).1
  have hs : subst (strandSum K (forgetLast n)) f = subst (strandSum K (forgetLast n)) f' := by
    simpa using congrFun (congrArg Subtype.val hD) (Fin.last n)
  refine Ass.ext fun w => ?_
  have e (i : Fin n) : forgetLast n i.castSucc = some i := by simp [forgetLast]
  have hw := congrArg (coeff (w.map Fin.castSucc)) hs
  simpa [Ass.coeff_subst_strandSum, e] using hw

omit [CharZero K] in
/-- Exchanging the two variables exchanges the arrows at which a series is evaluated. -/
theorem evalGen_arrowsTo_rev (f : Ass K (Fin 2)) :
    Ass.evalGen (fun i : Fin 2 => arrowsTo K i.rev) f =
      Ass.evalGen (arrowsTo K) (subst ![Ass.gen 1, Ass.gen 0] f) := by
  rw [← evalGen_subst_gen_comp]
  congr 2
  exact congrArg subst (funext fun i => by fin_cases i <;> rfl)

/-- A vertex value acts on the arrows to a third strand by the tangential automorphism attached to
it. -/
theorem placeSeries_mul_evalGen_rev (b : tr K (Fin 2)) (D : tder K 2) (g : Ass K (Fin 2)) :
    ArrowAlgebra.placeSeries K Fin.castSucc (Fin.castSucc_injective 2)
          (exp (ArrowAlgebra.wheelsOfTr b) * exp (ArrowAlgebra.upper D 0)) *
        Ass.evalGen (fun i : Fin 2 => arrowsTo K i.rev) g =
      Ass.evalGen (fun i : Fin 2 => arrowsTo K i.rev)
          (tanExp (ins ![some 1, some 0] (D : Fin 2 → Ass K (Fin 2))) g) *
        ArrowAlgebra.placeSeries K Fin.castSucc (Fin.castSucc_injective 2)
          (exp (ArrowAlgebra.wheelsOfTr b) * exp (ArrowAlgebra.upper D 0)) := by
  rw [evalGen_arrowsTo_rev, evalGen_arrowsTo_rev, tanExp_ins_swap, Module.End.mul_apply,
    Module.End.mul_apply, subst_swap_subst_swap, ← treeSeries_eq_upper]
  have h := placeSeries_vertex_mul_evalGen (a := (D : Fin 2 → Ass K (Fin 2)))
    (fun k => (mem_tder_iff.1 D.2 k).1) b (subst ![Ass.gen 1, Ass.gen 0] g)
  simpa using h

end StrandWords

/-- **The tangential automorphism attached to `V` is conjugation by `V`.**  Let `φ` evaluate a Lie
series in `x` and `y` on three strands, `x` at the arrow from the second strand to the third and `y`
at the arrow from the first strand to the third.  The automorphism `F = e^L` is attached to `V`
exactly if `V` has the form `e^b e^{uD}` and `V φ(g) = φ(F g) V` for all Lie series `g`. -/
theorem isVertexTangentialAut_iff_conj {V : GradedCompletion (ArrowAlgebra.degreePart K 2)}
    {L : tder K 2} :
    IsVertexTangentialAut V L ↔
      (∃ (b : tr K (Fin 2)) (D : tder K 2),
        V = exp (ArrowAlgebra.wheelsOfTr b) * exp (ArrowAlgebra.upper D 0)) ∧
      ∀ g ∈ lie K (Fin 2),
        ArrowAlgebra.placeSeries K Fin.castSucc (Fin.castSucc_injective 2) V *
            Ass.evalGen (fun i : Fin 2 => StrandWords.arrowsTo K i.rev) g =
          Ass.evalGen (fun i : Fin 2 => StrandWords.arrowsTo K i.rev)
              (tanExp (L : Fin 2 → Ass K (Fin 2)) g) *
            ArrowAlgebra.placeSeries K Fin.castSucc (Fin.castSucc_injective 2) V := by
  constructor
  · rintro ⟨b, D, rfl, hL⟩
    refine ⟨⟨b, D, rfl⟩, fun g _ => ?_⟩
    rw [hL]
    exact StrandWords.placeSeries_mul_evalGen_rev b D g
  · rintro ⟨⟨b, D, rfl⟩, h⟩
    refine ⟨b, D, rfl, ?_⟩
    refine (isFilteredAlgHom_tanExp _).ext_gen (isFilteredAlgHom_tanExp _) fun i => ?_
    have hu : IsUnit (exp (ArrowAlgebra.wheelsOfTr b) * exp (ArrowAlgebra.upper D 0)) :=
      (GradedCompletion.isUnit_of_component_zero_eq_one _
        (GradedCompletion.component_zero_exp _)).mul
      (GradedCompletion.isUnit_of_component_zero_eq_one _ (GradedCompletion.component_zero_exp _))
    have key := (hu.map (ArrowAlgebra.placeSeries K Fin.castSucc
      (Fin.castSucc_injective 2))).mul_right_cancel
      ((h (gen i) (gen_mem_lie i)).symm.trans (StrandWords.placeSeries_mul_evalGen_rev b D (gen i)))
    have hlie {u : Fin 2 → Ass K (Fin 2)} (hu : u ∈ tder K 2) :
        subst ![gen 1, gen 0] (tanExp u (gen i)) ∈ lie K (Fin 2) :=
      Ass.subst_mem_lie (fun k => by fin_cases k <;> exact gen_mem_lie _)
        (tanExp_mem_lie (fun k => (mem_tder_iff.1 hu k).1) (gen_mem_lie i))
    rw [StrandWords.evalGen_arrowsTo_rev, StrandWords.evalGen_arrowsTo_rev] at key
    rw [← subst_swap_subst_swap (tanExp (L : Fin 2 → Ass K (Fin 2)) (gen i)),
      StrandWords.injOn_evalGen_arrowsTo (hlie L.2) (hlie (ins_mem_tder _ D.2)) key,
      subst_swap_subst_swap]

end WFoamB
