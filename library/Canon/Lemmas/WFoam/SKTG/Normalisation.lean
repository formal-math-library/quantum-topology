import Canon.Lemmas.WFoam.LoopCode
import Canon.Lemmas.WFoam.SKTG.CompatibleEquation
import Canon.Lemmas.WFoam.SKTG.NooseFoam
import Canon.Lemmas.WFoam.UnknotInvariant
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# The normalisation of a compatible expansion

In degree one the value of an expansion of knotted graphs on the noose is `-1/4` of the chord on
the loop. So compatibility at the noose fixes the degree one part of the derivation of the vertex
value: `u = (y / 2, 0) + ⋯` (Bar-Natan–Dancso II, Theorem 4.27).

## Main results

* `WFoamB.IsCompatible.component_one_eq_zero`.
-/

open GradedCompletion (component exp)
open FreeAlgebra (gradedPart)
open KV KV.Ass

namespace WFoamB

variable {K : Type*} [Field K] [CharZero K]

namespace IsNooseValue

open ChordDiagram

/-- The term of degree one of `e^{-c/4} ν^{1/2}`. -/
theorem IsRoot.apply_one {ν n : Space.Completed K 1} (h : IsRoot K ν n)
    (hν : IsUnknotInvariant K ν) :
    (n 1 : Space K 1) = -(1 / 4 : K) • Space.of K theta := by
  have hθ : component (Space.degree K 1) 1 (expTheta K (1 / 2 : K)) =
      (1 / 2 : K) • Space.of K theta := by
    rw [expTheta, GradedCompletion.component_one_exp]
    exact PowerSeries.coeff_monomial_same 1 _
  have h0 : component (Space.degree K 1) 0 (expTheta K (1 / 2 : K)) = 1 :=
    GradedCompletion.component_zero_exp _
  have hn := h.2
  apply_fun (fun x => component (Space.degree K 1) 1 (Space.Completed.equivGradedCompletion x))
    at hn
  simp only [map_mul, expChord, AlgEquiv.apply_symm_apply, GradedCompletion.component_mul,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    zero_add, Space.Completed.component_equivGradedCompletion,
    Kontsevich.RationalHump.apply_one hν, h.1, hθ, h0, one_mul, mul_one] at hn
  have e : (2 : K) • (n 1 : Space K 1) + (1 / 2 : K) • Space.of K theta = 0 := by
    rw [two_smul, ← hn]
    abel
  calc (n 1 : Space K 1)
      = (1 / 2 : K) • ((2 : K) • (n 1 : Space K 1) + (1 / 2 : K) • Space.of K theta) -
          (1 / 4 : K) • Space.of K theta := by module
    _ = _ := by rw [e, smul_zero, zero_sub, neg_smul]

end IsNooseValue

open WFoamB.Diagram ArrowAlgebra ArrowSpace StrandWords

namespace SKTG

/-- A functional that reads one arrow on the loop of the noose. -/
theorem exists_weight_nooseFrame :
    ∃ φ : ArrowSpace.Raw K true →ₗ[K] K, ∀ ms : List Mark,
      ms = [Mark.over 0, Mark.under 0] ∨ ms = [Mark.under 0, Mark.over 0] →
      φ (ArrowSpace.of K true (Diagram.mk 1 [true] 0
        [(End.leg 0 0, [], End.tangle 0), (End.leg 0 2, ms, End.leg 0 1)] [] [()])) = 1 := by
  classical
  let θ : End → K × K := fun e => if e = End.leg 0 2 ∨ e = End.leg 0 1 then (1, 1) else 0
  let d : List Mark → Diagram Unit := fun ms => Diagram.mk 1 [true] 0
    [(End.leg 0 0, [], End.tangle 0), (End.leg 0 2, ms, End.leg 0 1)] [] [()]
  have hcls : ∀ ms, ms = [Mark.over 0, Mark.under 0] ∨ ms = [Mark.under 0, Mark.over 0] →
      ArrowFlow.cls K (d ms) = ArrowFlow.cls K (d [Mark.over 0, Mark.under 0]) := by
    rintro ms (rfl | rfl) <;> rfl
  obtain ⟨φ, hφ⟩ := ArrowFlow.exists_weight (two_ne_zero' K) true θ
    (ArrowFlow.cls K (d [Mark.over 0, Mark.under 0]))
  refine ⟨φ, fun ms hms => ?_⟩
  rw [hφ, if_pos (hcls ms hms)]
  have hv : (d ms).Valid := by rcases hms with rfl | rfl <;> decide
  have hk : ArrowFlow.KirL θ (d ms).vertices.length (d ms).strands := by
    intro v hv'
    obtain rfl : v = 0 := by
      change v < 1 at hv'
      omega
    rw [Fin.sum_univ_three]
    simp +decide [θ, d, Diagram.strands, Diagram.mk]
  have hs : ArrowFlow.SFlow θ (d ms).vertices (d ms).strands := by
    intro s hs
    simp [d, Diagram.strands, Diagram.mk] at hs
    rcases hs with rfl | rfl <;> rcases hms with rfl | rfl <;>
      simp +decide [θ, d, ArrowFlow.chi, ArrowFlow.tau, Diagram.vertices, Diagram.mk]
  unfold ArrowFlow.V
  rw [if_pos ⟨hv, rfl, rfl, hk, hs⟩]
  rcases hms with rfl | rfl <;>
    simp +decide [θ, ArrowFlow.SWt, ArrowFlow.tau, Diagram.strands, Diagram.vertices, Diagram.mk]

end SKTG

namespace IsCompatible

/-- **Compatibility at the noose normalises the derivation of the vertex value.** -/
theorem component_one_eq_zero
    {Zu : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}
    {Zw : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
    (h : IsCompatible K Zu Zw) (hn : IsNooseValue K Zu)
    (hZ : IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Zw)
    (hg : ∀ α x, ArrowSpace.IsGroupLike K true (Zw α x)) {b : tr K (Fin 2)} {D : tder K 2}
    (hV : IsVertexValue K true Zw (exp (wheelsOfTr b + upper D 0))) {u : tder K 2}
    (hu : IsSolution u) (hVu : IsVertexTangentialAut (exp (wheelsOfTr b + upper D 0)) u) :
    component (gradedPart K (Fin 2)) 1 ((u : Fin 2 → Ass K (Fin 2)) 1) = 0 := by
  obtain ⟨φ, hφ⟩ := SKTG.exists_weight_nooseFrame (K := K)
  set V : Series K 2 := exp (wheelsOfTr b + upper D 0)
  obtain ⟨g, hgC⟩ := IsGroupLike.exists_isPlacedOnStrands_exp_wheelSum
    isOnSkeleton_capGen (hg (capGen true).1 (capGen true).2)
  -- the foam side
  obtain ⟨β, x, hx, hval⟩ := hZ.hasValue_standard hg hV hgC
    (d := IsFoamOf.toFoam SKTG.nooseDiagram) (by decide) (by decide)
  have hG : (Zw β x 1).1 =
      fill K true SKTG.nooseFrame (fold K (component (degreePart K 2) 1 V)) := by
    rw [← component_foldSeries]
    refine (congrFun hval 1).trans ?_
    rw [value_toFoam_nooseDiagram]
    rfl
  -- the graph side
  obtain ⟨ν, n, hν, hroot, hterm⟩ := hn
  obtain ⟨c, -, hn1, hc⟩ := hterm 1
  obtain ⟨L, hL⟩ := LoopCode.exists_linearMap K
  have hcd : ChordRel.IsChordDiagram (IsNooseValue.codeDiagram [0, 0]) :=
    LoopCode.isChordDiagram_loopDiag (ms := [Mark.over 0, Mark.under 0]) (n := 1) (by decide)
  set θ' : ChordRel.Diag →₀ K :=
    Finsupp.single ⟨IsNooseValue.codeDiagram [0, 0], hcd⟩ 1 with hθ'
  have hθ : ChordSpace.mk K θ' = ChordSpace.of K (IsNooseValue.codeDiagram [0, 0]) := by
    unfold ChordSpace.of
    congr 1
    rw [hθ']
    exact (ChordRel.chordSum_singleton ⟨_, hcd⟩).symm
  have hF : (Zu sKTG.noose.1 sKTG.noose.2 1).1 = ChordSpace.mk K (-(1 / 4 : K) • θ') := by
    have hL' : ∀ w : {w : Fin 1 → List ℕ // ChordDiagram.IsCode w},
        L (ChordDiagram.Space.of K (ChordDiagram.OnCircles.mk w.1 w.2)) =
          ChordSpace.of K (IsNooseValue.codeDiagram (w.1 0)) := fun w => hL w.1 w.2
    have e := congrArg L hn1
    rw [hroot.apply_one hν, map_smul, map_finsuppSum] at e
    simp only [map_smul, hL'] at e
    rw [map_smul, hθ, hc, ← e]
    exact congrArg _ (hL' ⟨![[0, 0]], by decide⟩)
  have hcompat := h.mk_alphaLin (x := sKTG.noose) (y := ⟨β, x⟩)
    ⟨SKTG.nooseDiagram, rfl, hx⟩ hF.symm
  rw [map_smul, map_smul] at hcompat
  have hα : φ (ArrowSpace.mk K true (alphaLin K θ')) = 2 := by
    have e : alphaLin K θ' = ∑ T ∈ (Finset.range 1).powerset, Finsupp.single
        ((IsFoamOf.toFoam (IsNooseValue.codeDiagram [0, 0])).mapMarks (SKTG.flipMark T)) 1 := by
      rw [hθ', alphaLin, Finsupp.linearCombination_single, one_smul]
      rfl
    rw [e, show (Finset.range 1).powerset = {∅, {0}} by decide, Finset.sum_pair (by decide),
      map_add, map_add]
    change φ (ArrowSpace.of K true _) + φ (ArrowSpace.of K true _) = 2
    rw [show (IsFoamOf.toFoam (IsNooseValue.codeDiagram [0, 0])).mapMarks (SKTG.flipMark ∅) =
        Diagram.mk 1 [true] 0 [(End.leg 0 0, [], End.tangle 0),
          (End.leg 0 2, [Mark.over 0, Mark.under 0], End.leg 0 1)] [] [()] by decide,
      show (IsFoamOf.toFoam (IsNooseValue.codeDiagram [0, 0])).mapMarks (SKTG.flipMark {0}) =
        Diagram.mk 1 [true] 0 [(End.leg 0 0, [], End.tangle 0),
          (End.leg 0 2, [Mark.under 0, Mark.over 0], End.leg 0 1)] [] [()] by decide,
      hφ _ (Or.inl rfl), hφ _ (Or.inr rfl)]
    norm_num
  have key : φ (fill K true SKTG.nooseFrame (fold K (component (degreePart K 2) 1 V))) =
      -(1 / 2 : K) := by
    rw [← hG, ← hcompat, map_smul, hα, smul_eq_mul]
    ring
  -- the degree one part of the vertex
  have harrow : ∀ i j : Fin 2, i ≠ j →
      φ (fill K true SKTG.nooseFrame (fold K (ArrowAlgebra.of K (StrandDiagram.arrow i j)))) =
        -1 := by
    intro i j hij
    set E : StrandDiagram 1 :=
      ((StrandDiagram.arrow i j).reverseOn ![true, false]).reword ![[0, 1]]
    have e : fold K (ArrowAlgebra.of K (StrandDiagram.arrow i j)) =
        -ArrowAlgebra.of K E := by
      change foldLin K _ = _
      rw [foldLin, LinearMap.comp_apply, switchStrands_of, map_smul, reword_of,
        show (StrandDiagram.arrow i j).endsOn ![true, false] = 1 by
          fin_cases i <;> fin_cases j <;> first | decide | exact absurd rfl hij,
        pow_one, neg_one_smul]
    rw [e, map_neg, map_neg, fill_of K true SKTG.isFrame_nooseFrame]
    fin_cases i <;> fin_cases j
    all_goals
      first
        | exact absurd rfl hij
        | exact congrArg Neg.neg ((congrArg (fun d => φ (ArrowSpace.of K true d))
            (show E.fillIn SKTG.nooseFrame = Diagram.mk 1 [true] 0 [(End.leg 0 0, [], End.tangle 0),
              (End.leg 0 2, [Mark.over 0, Mark.under 0], End.leg 0 1)] [] [()] by decide)).trans
            (hφ _ (Or.inl rfl)))
        | exact congrArg Neg.neg ((congrArg (fun d => φ (ArrowSpace.of K true d))
            (show E.fillIn SKTG.nooseFrame = Diagram.mk 1 [true] 0 [(End.leg 0 0, [], End.tangle 0),
              (End.leg 0 2, [Mark.under 0, Mark.over 0], End.leg 0 1)] [] [()] by decide)).trans
            (hφ _ (Or.inr rfl)))
  obtain ⟨b', D', hVD, hD'⟩ := hVu
  have hud : (u : Fin 2 → Ass K (Fin 2)) = ins ![some 1, some 0] (D' : Fin 2 → Ass K (Fin 2)) :=
    tanExp_injOn_tder u.2 (ins_mem_tder _ D'.2) hD'
  have hlin : ∀ (a : tder K 2) (k l : Fin 2), k ≠ l →
      component (gradedPart K (Fin 2)) 1 ((a : Fin 2 → Ass K (Fin 2)) k) =
        coeff [l] ((a : Fin 2 → Ass K (Fin 2)) k) • FreeAlgebra.ι K l := by
    intro a k l hkl
    have e : FreeAlgebra.basisFreeMonoid K (Fin 2) (FreeMonoid.ofList [l]) =
        FreeAlgebra.ι K l := by
      simp [FreeAlgebra.basisFreeMonoid_apply]
    classical
    refine (FreeAlgebra.basisFreeMonoid K (Fin 2)).repr.injective (Finsupp.ext fun w => ?_)
    obtain ⟨v, rfl⟩ := FreeMonoid.ofList.surjective w
    rw [← e, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
    by_cases hv : v.length = 1
    · obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hv
      have he := coeff_eq_repr_component [i] ((a : Fin 2 → Ass K (Fin 2)) k)
      rw [List.length_singleton] at he
      rw [← he]
      by_cases hi : i = l
      · subst hi
        simp
      · obtain rfl : i = k := by omega
        rw [if_neg fun h => hi (List.singleton_injective (FreeMonoid.ofList.injective h)).symm,
          smul_zero]
        exact (KV.mem_tder_iff.1 a.2 i).2
    · rw [FreeAlgebra.repr_eq_zero_of_mem_gradedPart (component_mem 1 _)
          (show (FreeMonoid.ofList v).length ≠ 1 from hv),
        if_neg fun h => hv (by rw [← FreeMonoid.ofList.injective h]; rfl), smul_zero]
  have hcomp : ∀ (k l : Fin 2), (![some 1, some 0] : Fin 2 → Option (Fin 2)) k = some l →
      component (gradedPart K (Fin 2)) 1 ((u : Fin 2 → Ass K (Fin 2)) k) =
        renameLetters K ![1, 0] (component (gradedPart K (Fin 2)) 1
          ((D' : Fin 2 → Ass K (Fin 2)) l)) := by
    intro k l h
    rw [hud, ins_apply_of_eq_some _ h, strandSum_one_zero,
      show (![Ass.gen 1, Ass.gen 0] : Fin 2 → Ass K (Fin 2)) = fun i => FreeAlgebra.lift K
        (Ass.gen : Fin 2 → Ass K (Fin 2)) (FreeAlgebra.ι K ((![1, 0] : Fin 2 → Fin 2) i)) from
        funext fun i => by fin_cases i <;> simp]
    exact Ass.component_subst_lift_gen (fun i => FreeAlgebra.ι_mem_gradedPart_one _) _ 1
  set p := coeff [1] ((D' : Fin 2 → Ass K (Fin 2)) 0)
  set q := coeff [0] ((D' : Fin 2 → Ass K (Fin 2)) 1)
  have hu1 : component (gradedPart K (Fin 2)) 1 ((u : Fin 2 → Ass K (Fin 2)) 1) =
      p • FreeAlgebra.ι K 0 := by
    rw [hcomp 1 0 rfl, hlin D' 0 1 (by decide), map_smul, renameLetters, FreeAlgebra.lift_ι_apply]
    rfl
  have hu0 : component (gradedPart K (Fin 2)) 1 ((u : Fin 2 → Ass K (Fin 2)) 0) =
      q • FreeAlgebra.ι K 1 := by
    rw [hcomp 0 1 rfl, hlin D' 1 0 (by decide), map_smul, renameLetters, FreeAlgebra.lift_ι_apply]
    rfl
  have hp : coeff [0] ((u : Fin 2 → Ass K (Fin 2)) 1) = p := by
    rw [coeff_eq_repr_component, List.length_singleton, hu1, map_smul,
      show FreeAlgebra.ι K (0 : Fin 2) =
          FreeAlgebra.basisFreeMonoid K (Fin 2) (FreeMonoid.ofList [0]) by
        simp [FreeAlgebra.basisFreeMonoid_apply], Module.Basis.repr_self]
    simp
  have hq : coeff [1] ((u : Fin 2 → Ass K (Fin 2)) 0) = q := by
    rw [coeff_eq_repr_component, List.length_singleton, hu0, map_smul,
      show FreeAlgebra.ι K (1 : Fin 2) =
          FreeAlgebra.basisFreeMonoid K (Fin 2) (FreeMonoid.ofList [1]) by
        simp [FreeAlgebra.basisFreeMonoid_apply], Module.Basis.repr_self]
    simp
  have hdiff := coeff_sub_coeff_of_tanExp_add_eq_ch hu.1
  rw [hp, hq] at hdiff
  rw [hVD, wheelSum_mk, ← treeSeries_coe, component_one_exp_wheelSum_mul_exp_treeSeries,
    component_treeSeries, Fin.sum_univ_two, hlin D' 0 1 (by decide), hlin D' 1 0 (by decide)] at key
  simp only [map_add, map_smul, treeMap_ι, harrow _ _ (by decide : (0 : Fin 2) ≠ 1),
    harrow _ _ (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul] at key
  have hp0 : p = 0 := by
    have : q - p = 1 / 2 := hdiff
    linear_combination (-(1 / 2 : K)) * key - (1 / 2 : K) * this
  rw [hu1, hp0, zero_smul]

end IsCompatible

end WFoamB
