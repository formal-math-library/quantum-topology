import Canon.Lemmas.WFoam.SKTG.CodeArrows
import Canon.Lemmas.WFoam.SKTG.ZigzagValue
import Canon.Lemmas.WFoam.Translate.NormalisedSolution
import Canon.Lemmas.KashiwaraVergne.AssociatorKZ
import Canon.Lemmas.StrandChord.ZigzagDeframe
import Canon.Lemmas.StrandChord.ZigzagUnit
import Canon.Lemmas.Kontsevich.Wheels.Formula

/-!
# The invariant of the unknot as arrows

Over the complex numbers the invariant of the unknot is the closure of the inverse of the zigzag
of the Knizhnik–Zamolodchikov associator. Directing the chords carries this zigzag to the zigzag
of arrow diagrams, which a solution of the associator equation computes. So `α ν` is
`exp (2 ι a₊)` (Bar-Natan–Dancso II, proof of Theorem 4.27).

## Main results

* `WFoamB.ArrowAlgebra.zigzag_lift_chordArrows`: the zigzag of a polynomial in two chords.
* `WFoamB.ArrowAlgebra.exists_evenPart_exp_eq_codeArrows_finalFramedIntegral`: `α ν` over `ℂ`.
-/

open GradedCompletion (component exp)
open FreeAlgebra (gradedPart)
open KV KV.Ass

namespace WFoamB

open SKTG LoopCode StrandWords

namespace ArrowAlgebra

variable {K : Type*} [Field K] {β : ChordDiagram.Space K 1 →ₐ[K] ArrowAlgebra K 1}

/-- The marks on the strand `i` of three for a word of chords between neighbours: the chord of
the letter at the place `p` joins the strands `x` and `x + 1`. -/
def zigzagMarks (w : List (Fin 2)) (i : Fin 3) : List Mark :=
  w.zipIdx.filterMap fun a =>
    if a.1.castSucc = i then some (Mark.over a.2)
    else if a.1.succ = i then some (Mark.under a.2) else none

theorem map_zigzagMarks_singleton (x : Fin 2) (i : Fin 3) (f : ℕ → ℕ) :
    (zigzagMarks [x] i).map (Mark.map f) = [(x, f 0)].filterMap fun a =>
      if a.1.castSucc = i then some (Mark.over a.2)
      else if a.1.succ = i then some (Mark.under a.2) else none := by
  fin_cases x <;> fin_cases i <;> simp +decide [zigzagMarks] <;> rfl

theorem zigzagMarks_append_singleton (w : List (Fin 2)) (x : Fin 2) (i : Fin 3) :
    zigzagMarks (w ++ [x]) i =
      zigzagMarks w i ++ (zigzagMarks [x] i).map (Mark.map (· + w.length)) := by
  rw [map_zigzagMarks_singleton, zigzagMarks, zigzagMarks, List.zipIdx_append,
    List.filterMap_append]
  rfl

theorem zigzagMarks_perm (w : List (Fin 2)) :
    ((List.finRange 3).flatMap (zigzagMarks w)).Perm (allMarks w.length) := by
  induction w using List.reverseRecOn with
  | nil => decide
  | append_singleton u x ih =>
    rw [funext (zigzagMarks_append_singleton u x), List.length_append, List.length_singleton,
      allMarks_succ]
    refine (List.flatMap_append_perm _ (zigzagMarks u) _).symm.trans ?_
    rw [← List.map_flatMap]
    have h1 : ((List.finRange 3).flatMap (zigzagMarks [x])).Perm [Mark.over 0, Mark.under 0] := by
      revert x
      decide
    refine (ih.append (h1.map _)).trans (List.Perm.of_eq ?_)
    change _ ++ [Mark.over (0 + u.length), Mark.under (0 + u.length)] = _
    rw [Nat.zero_add]

/-- A word of directed chords between neighbours is the product of the sums of its arrows. -/
theorem flipSum_zigzagMarks [CharZero K] (w : List (Fin 2)) :
    flipSum K (zigzagMarks w) w.length = (w.map fun x : Fin 2 =>
      (chordArrows K (x.castSucc : Fin 3) x.succ : ArrowAlgebra K 3)).prod := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [List.map_nil, List.prod_nil, List.length_nil]
    exact flipSum_nil
  | append_singleton u x ih =>
    rw [List.map_append, List.prod_append, ← ih, List.map_singleton, List.prod_singleton,
      List.length_append, List.length_singleton,
      funext (zigzagMarks_append_singleton u x)]
    refine (flipSum_mul (zigzagMarks_perm u) (zigzagMarks_perm [x])).symm.trans ?_
    refine congrArg (flipSum K (zigzagMarks u) u.length * ·) ?_
    change flipSum K _ 1 = _
    rw [flipSum, show (Finset.range 1).powerset = {∅, {0}} by decide, Finset.sum_pair (by decide)]
    exact congrArg₂ (· + ·) (congrArg (of K) (by revert x; decide))
      (congrArg (of K) (by revert x; decide))

/-- The zigzag of directed chords. -/
theorem zigzag_flipSum {M : Fin 3 → List Mark} {n : ℕ}
    (h : ((List.finRange 3).flatMap M).Perm (allMarks n)) :
    zigzag K (flipSum K M n) =
      (-1 : K) ^ (M 1).length • flipSum K (fun _ => M 0 ++ (M 1).reverse ++ M 2) n := by
  rw [flipSum, flipSum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  obtain ⟨e, -⟩ := StrandDiagram.ofMarks_val (StrandDiagram.flatMap_map_flipMark_perm h T)
  rw [zigzag_of, e, List.length_map, List.length_map]
  refine congrArg _ (congrArg (of K) (Subtype.ext ?_))
  have h' : ((List.finRange 1).flatMap fun _ : Fin 1 =>
      (M 0 ++ (M 1).reverse ++ M 2).map (flipMark T)).Perm (allMarks n) := by
    rw [StrandDiagram.flatMap_finRange_one]
    refine map_flipMark_perm (List.Perm.trans ?_ h) T
    simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    exact (((List.reverse_perm _).append_right _).append_left _)
  rw [StrandDiagram.zigzag_val, e, (StrandDiagram.ofMarks_val h').1]
  funext q
  simp [List.map_append, List.map_reverse, List.append_assoc]

/-- **Directing the chords commutes with the zigzag**, on polynomials in two chords. -/
theorem zigzag_lift_chordArrows [CharZero K]
    (hβ : ∀ (w : Fin 1 → List ℕ) (h : ChordDiagram.IsCode w) (ms : List Mark) (n : ℕ) (ν : ℕ → ℕ),
      ms.Perm (allMarks n) → Set.InjOn ν {a | a ∈ w 0} → ms.map num = (w 0).map ν →
        β (ChordDiagram.Space.of K (ChordDiagram.OnCircles.mk w h)) = flipSum K (fun _ => ms) n)
    (c : K) (y : FreeAlgebra K (Fin 2)) :
    β (StrandChord.ChordAlgebra.closure K [0]
        (StrandChord.ChordAlgebra.glue K ![((0 : Fin 1), 2), (0, 1), (0, 0)] ![false, true, false]
          (FreeAlgebra.lift K
            ![c • StrandChord.ChordAlgebra.of K (Fin 3) (StrandChord.Diagram.chord 0 1),
            c • StrandChord.ChordAlgebra.of K (Fin 3) (StrandChord.Diagram.chord 1 2)] y))) =
      zigzag K (FreeAlgebra.lift K ![c • (chordArrows K (0 : Fin 3) 1 : ArrowAlgebra K 3),
        c • (chordArrows K (1 : Fin 3) 2 : ArrowAlgebra K 3)] y) := by
  have key : (β.toLinearMap ∘ₗ (StrandChord.ChordAlgebra.closure K [0]) ∘ₗ
        (StrandChord.ChordAlgebra.glue K ![((0 : Fin 1), 2), (0, 1), (0, 0)]
          ![false, true, false])) ∘ₗ
        (FreeAlgebra.lift K
          ![c • StrandChord.ChordAlgebra.of K (Fin 3) (StrandChord.Diagram.chord 0 1),
            c • StrandChord.ChordAlgebra.of K (Fin 3) (StrandChord.Diagram.chord 1 2)]).toLinearMap =
      zigzag K ∘ₗ (FreeAlgebra.lift K ![c • (chordArrows K (0 : Fin 3) 1 : ArrowAlgebra K 3),
        c • (chordArrows K (1 : Fin 3) 2 : ArrowAlgebra K 3)]).toLinearMap := by
    refine (FreeAlgebra.basisFreeMonoid K (Fin 2)).ext fun v => ?_
    set w := FreeMonoid.toList v with hw
    set l : List (ℕ × Fin 2) := w.zipIdx.map Prod.swap with hl
    have hl2 : l.map Prod.snd = w := by
      rw [hl, List.map_map, show (Prod.snd ∘ Prod.swap : Fin 2 × ℕ → Fin 2) = Prod.fst from rfl,
        List.zipIdx_map_fst]
    have hl1 : l.map Prod.fst = List.range w.length := by
      rw [hl, List.map_map, show (Prod.fst ∘ Prod.swap : Fin 2 × ℕ → ℕ) = Prod.snd from rfl,
        List.zipIdx_map_snd, List.range_eq_range']
    have hnd : (l.map Prod.fst).Nodup := hl1 ▸ List.nodup_range
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [FreeAlgebra.lift_basisFreeMonoid_eq_prod K _ v l hl2,
      StrandChord.ChordAlgebra.closure_glue_zigzag_lift_basis K c l hnd,
      FreeAlgebra.lift_basisFreeMonoid_eq_prod K _ v l hl2]
    have e : (l.map fun c' => (![c • (chordArrows K (0 : Fin 3) 1 : ArrowAlgebra K 3),
        c • (chordArrows K (1 : Fin 3) 2 : ArrowAlgebra K 3)] :
          Fin 2 → ArrowAlgebra K 3) c'.2) =
        l.map fun c' =>
          c • (chordArrows K (c'.2.castSucc : Fin 3) c'.2.succ : ArrowAlgebra K 3) := by
      refine List.map_congr_left fun c' _ => ?_
      obtain ⟨t, x⟩ := c'
      fin_cases x <;> rfl
    rw [e, List.prod_map_smul_eq_pow_smul, map_smul, map_smul, map_smul,
      show (l.map fun c' => (chordArrows K (c'.2.castSucc : Fin 3) c'.2.succ : ArrowAlgebra K 3)) =
        w.map (fun x : Fin 2 => (chordArrows K (x.castSucc : Fin 3) x.succ : ArrowAlgebra K 3)) by
          conv_rhs => rw [← hl2, List.map_map]
          rfl,
      ← flipSum_zigzagMarks, zigzag_flipSum (zigzagMarks_perm w)]
    have h1 : (zigzagMarks w 1).map num = l.map Prod.fst ∧
        (zigzagMarks w 0).map num = (l.filter fun c => c.2 = 0).map Prod.fst ∧
        (zigzagMarks w 2).map num = (l.filter fun c => c.2 = 1).map Prod.fst := by
      rw [hl]
      clear_value w
      clear hl hl1 hl2 hnd hw e l
      induction w using List.reverseRecOn with
      | nil => simp [zigzagMarks]
      | append_singleton u x ih =>
        obtain ⟨i1, i0, i2⟩ := ih
        simp only [zigzagMarks_append_singleton, map_zigzagMarks_singleton, List.map_append,
          List.zipIdx_append, List.filter_append, i0, i1, i2]
        fin_cases x <;> simp +decide [num_over, num_under]
    have hlen : l.length = w.length := by rw [hl, List.length_map, List.length_zipIdx]
    have hone : (zigzagMarks w 1).length = w.length := by
      rw [← List.length_map num, h1.1, List.length_map, hlen]
    have hword : (zigzagMarks w 0 ++ (zigzagMarks w 1).reverse ++ zigzagMarks w 2).map num =
        StrandChord.zigzagWord l := by
      rw [List.map_append, List.map_append, List.map_reverse, h1.1, h1.2.1, h1.2.2,
        StrandChord.zigzagWord, List.append_assoc]
    have hcode : ChordDiagram.IsCode fun _ : Fin 1 => StrandChord.zigzagWord l := by
      refine ChordDiagram.isCode_one_iff.2 fun a ha => ?_
      have h := List.count_pos_iff.2 ha
      rw [StrandChord.count_zigzagWord] at h ⊢
      rw [List.count_eq_one_of_mem hnd (List.count_pos_iff.1 (by omega))]
    have hperm : (zigzagMarks w 0 ++ (zigzagMarks w 1).reverse ++ zigzagMarks w 2).Perm
        (allMarks w.length) := by
      refine List.Perm.trans ?_ (zigzagMarks_perm w)
      simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
      exact ((List.reverse_perm _).append_right _).append_left _
    rw [ChordDiagram.Space.ofWords_of_isCode K hcode,
      hβ _ hcode _ w.length id hperm (Set.injOn_id _) (hword.trans (List.map_id _).symm), hone,
      hlen]
  exact LinearMap.congr_fun key y

/-- Substituting multiples of letters and then values. -/
theorem evalGen_subst_smul_gen [CharZero K] {n k l : ℕ} (x : Fin l → degreePart K n 1)
    (g : Fin k → Fin l) (c : K) (f : Ass K (Fin k)) :
    Ass.evalGen x (subst (fun y => c • Ass.gen (g y)) f) =
      Ass.evalGen (fun y => c • x (g y)) f := by
  refine GradedCompletion.ext fun d => ?_
  rw [Ass.component_evalGen, Ass.component_evalGen,
    show (fun y => c • Ass.gen (g y) : Fin k → Ass K (Fin l)) = fun y =>
      FreeAlgebra.lift K Ass.gen (c • FreeAlgebra.ι K (g y)) from funext fun y => by
        rw [map_smul, FreeAlgebra.lift_ι_apply],
    Ass.component_subst_lift_gen fun y =>
      Submodule.smul_mem _ c (FreeAlgebra.ι_mem_gradedPart_one _)]
  exact AlgHom.congr_fun (FreeAlgebra.hom_ext (funext fun y => by simp) :
    (FreeAlgebra.lift K fun i => (x i : ArrowAlgebra K n)).comp
      (FreeAlgebra.lift K fun y => c • FreeAlgebra.ι K (g y)) =
        FreeAlgebra.lift K fun y => ((c • x (g y) : degreePart K n 1) : ArrowAlgebra K n)) _

end ArrowAlgebra

open ArrowAlgebra

/-- **The invariant of the unknot over `ℂ` as arrows**: `α ν = exp (2 ι a₊)`. -/
theorem ArrowAlgebra.exists_evenPart_exp_eq_codeArrows_finalFramedIntegral
    {β : ChordDiagram.Space ℂ 1 →ₐ[ℂ] ArrowAlgebra ℂ 1}
    (hβ : ∀ (w : Fin 1 → List ℕ) (h : ChordDiagram.IsCode w) (ms : List Mark) (n : ℕ) (ν : ℕ → ℕ),
      ms.Perm (allMarks n) → Set.InjOn ν {a | a ∈ w 0} → ms.map num = (w 0).map ν →
        β (ChordDiagram.Space.of ℂ (ChordDiagram.OnCircles.mk w h)) = flipSum ℂ (fun _ => ms) n) :
    ∃ (u : tder ℂ 2) (a : PowerSeries ℂ), IsSolution u ∧ IsDufloFunction u a ∧
      ∀ d, β (Kontsevich.finalFramedIntegral Kontsevich.hump 0 d : ChordDiagram.Space ℂ 1) =
        component (degreePart ℂ 1) d
          (exp ((2 : ℂ) • wheelsOfTr (tr.mk (evalSeries (evenPart a) (Ass.gen (0 : Fin 1)))))) := by
  set c : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  set Ψ : Ass ℂ (Fin 2) := subst ![c • Ass.gen 1, c • Ass.gen 0] KZ.phi
  have hΨ : IsDrinfeldAssociator Ψ := isDrinfeldAssociator_subst_phi
  have hA : IsHorizontalChordAssociator (subst ![Ass.gen 0, Ass.gen 2] Ψ) := .of_subst hΨ
  obtain ⟨u, hu, -, hass, h1⟩ := exists_normalised_isSolution hA
  obtain ⟨a, ha⟩ := hu.2
  refine ⟨u, a, hu, ha, fun d => ?_⟩
  let x : Fin 2 → degreePart ℂ 3 1 := ![chordArrows ℂ 0 1, chordArrows ℂ 1 2]
  set W' : Series ℂ 3 := Ass.evalGen (fun y => c • x y) KZ.phi with hW'
  have hswap : Ass.evalGen x (subst ![Ass.gen 1, Ass.gen 0] Ψ) = W' := by
    rw [show (![Ass.gen 1, Ass.gen 0] : Fin 2 → Ass ℂ (Fin 2)) = fun y => Ass.gen (![1, 0] y) from
      funext fun y => by fin_cases y <;> rfl, evalGen_subst_gen_comp,
      show Ψ = subst (fun y => c • Ass.gen ((![1, 0] : Fin 2 → Fin 2) y)) KZ.phi from
        congrArg (fun s => subst s KZ.phi) (funext fun y => by fin_cases y <;> rfl),
      evalGen_subst_smul_gen]
    exact congrArg (fun z => Ass.evalGen z KZ.phi) (funext fun y => by fin_cases y <;> rfl)
  have hW : W' * Ass.evalGen ![chordArrows ℂ (0 : Fin 3) 1, chordArrows ℂ 0 2, chordArrows ℂ 1 2]
      (subst ![Ass.gen 0, Ass.gen 2] Ψ) = 1 := by
    rw [show (![Ass.gen 0, Ass.gen 2] : Fin 2 → Ass ℂ (Fin 3)) = fun y => Ass.gen (![0, 2] y) from
      funext fun y => by fin_cases y <;> rfl, evalGen_subst_gen_comp,
      show (fun y => (![chordArrows ℂ (0 : Fin 3) 1, chordArrows ℂ 0 2, chordArrows ℂ 1 2] :
        Fin 3 → degreePart ℂ 3 1) ((![0, 2] : Fin 2 → Fin 3) y)) = x from
          funext fun y => by fin_cases y <;> rfl,
      ← hswap, ← map_mul, hΨ.2.1, map_one]
  have hz := zigzagSeries_mul_exp_eq_one hA hu ha h1 hass hW
  let B : GradedCompletion (ChordDiagram.Space.degree ℂ 1) →ₐ[ℂ] Series ℂ 1 :=
    GradedCompletion.map β fun d _ hx => codeArrows_mem_degreePart hβ d hx
  let eqv := (ChordDiagram.Space.Completed.equivGradedCompletion (R := ℂ))
  have hB : B (eqv (StrandChord.circleClosure ℂ (StrandChord.zigzag ℂ StrandChord.kzAssociator))) =
      zigzagSeries ℂ W' := by
    refine GradedCompletion.ext fun k => ?_
    rw [GradedCompletion.component_map,
      ChordDiagram.Space.Completed.component_equivGradedCompletion,
      StrandChord.circleClosure_apply, component_zigzagSeries, hW', Ass.component_evalGen]
    unfold StrandChord.zigzag StrandChord.kzAssociator StrandChord.CompletedChordAlgebra.evalChords
    rw [StrandChord.CompletedChordAlgebra.component_glue, GradedCompletion.component_map,
      zigzag_lift_chordArrows hβ]
    congr 2
    refine FreeAlgebra.hom_ext (funext fun y => ?_)
    fin_cases y <;> simp [x, c]
  have hinv : B (eqv (Kontsevich.finalFramedIntegral Kontsevich.hump 0)) *
      zigzagSeries ℂ W' = 1 := by
    rw [← hB, ← map_mul, ← map_mul, Kontsevich.finalFramedIntegral_eq_circleClosure_inverse_zigzag
      Kontsevich.hump Kontsevich.Invariance.isMorse_hump
      Kontsevich.Invariance.unknot_isotopic_hump.symm, ← StrandChord.circleClosure_mul,
      Ring.inverse_mul_cancel _ (StrandChord.isUnit_zigzag StrandChord.kzAssociator_isAssociator),
      StrandChord.circleClosure_one, map_one, map_one]
  have heq := congrArg (component (degreePart ℂ 1) d) (left_inv_eq_right_inv hinv hz)
  rw [GradedCompletion.component_map,
    ChordDiagram.Space.Completed.component_equivGradedCompletion] at heq
  exact heq

end WFoamB
