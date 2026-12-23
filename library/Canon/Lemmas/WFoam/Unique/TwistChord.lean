import Canon.Lemmas.WFoam.Translate.CompatibleEquations
import Canon.Lemmas.WFoam.Eval.Symmetry

/-!
# The hexagon of exponentials of a chord

The hexagons of a Drinfeld associator are equations between operators. By Lemma 4.28 they are
equations between series of arrows, and renumbering the strands and inverting gives the hexagon
equation of the twisted bubbles for the exponential of half a chord and for its inverse.

## Main results

* `WFoamB.StrandWords.hexagon_exp_chord`.
* `WFoamB.StrandWords.component_one_evalGen_eq_zero`: an associator has no term of degree one.
-/

open GradedCompletion (component exp ofHomogeneous)
open FreeAlgebra (gradedPart)
open KV KV.Ass

namespace WFoamB

namespace StrandWords

variable {m n : ℕ} {K : Type*} [Field K]

/-- A chord drawn on other strands. -/
theorem placeHom_chordArrows {f : Fin n → Fin m} (hf : Function.Injective f) (i j : Fin n) :
    ArrowAlgebra.placeHom K f hf (chordArrows K i j : ArrowAlgebra K n) =
      (chordArrows K (f i) (f j) : ArrowAlgebra K m) := by
  simp only [chordArrows, ← treeMap_ι, map_add, placeHom_treeMap hf, renameLetters,
    FreeAlgebra.lift_ι_apply]

/-- A chord series drawn on other strands. -/
theorem placeSeries_ofHomogeneous_chordArrows {f : Fin n → Fin m} (hf : Function.Injective f)
    (i j : Fin n) :
    ArrowAlgebra.placeSeries K f hf
        (ofHomogeneous (ArrowAlgebra.degreePart K n) 1 (chordArrows K i j)) =
      ofHomogeneous (ArrowAlgebra.degreePart K m) 1 (chordArrows K (f i) (f j)) := by
  refine GradedCompletion.ext fun d => ?_
  rw [ArrowAlgebra.component_placeSeries, GradedCompletion.component_ofHomogeneous,
    GradedCompletion.component_ofHomogeneous]
  split_ifs
  · exact placeHom_chordArrows hf i j
  · exact map_zero _

/-- A series of chords drawn on other strands. -/
theorem placeSeries_evalGen {k : ℕ} {f : Fin n → Fin m} (hf : Function.Injective f)
    {x : Fin k → ArrowAlgebra.degreePart K n 1} {y : Fin k → ArrowAlgebra.degreePart K m 1}
    (h : ∀ l, ArrowAlgebra.placeHom K f hf (x l : ArrowAlgebra K n) = (y l : ArrowAlgebra K m))
    (g : Ass K (Fin k)) :
    ArrowAlgebra.placeSeries K f hf (Ass.evalGen x g) = Ass.evalGen y g := by
  refine GradedCompletion.ext fun d => ?_
  rw [ArrowAlgebra.component_placeSeries, Ass.component_evalGen, Ass.component_evalGen]
  exact AlgHom.congr_fun (FreeAlgebra.hom_ext (funext fun l => by simp [h]) :
    (ArrowAlgebra.placeHom K f hf).comp (FreeAlgebra.lift K fun l => (x l : ArrowAlgebra K n)) =
      FreeAlgebra.lift K fun l => (y l : ArrowAlgebra K m)) _

variable [CharZero K]

omit [CharZero K] in
/-- The chord with one strand doubled is the sum of the two chords. -/
theorem cableSeries_ofHomogeneous_chordArrows :
    ArrowAlgebra.cableSeries K (![0, 1, 1] : Fin 3 → Fin 2)
        (ofHomogeneous (ArrowAlgebra.degreePart K 2) 1 (chordArrows K 0 1)) =
      ofHomogeneous (ArrowAlgebra.degreePart K 3) 1 (chordArrows K 0 1) +
        ofHomogeneous (ArrowAlgebra.degreePart K 3) 1 (chordArrows K 0 2) := by
  refine GradedCompletion.ext fun d => ?_
  rw [map_add, ArrowAlgebra.component_cableSeries, GradedCompletion.component_ofHomogeneous,
    GradedCompletion.component_ofHomogeneous, GradedCompletion.component_ofHomogeneous]
  split_ifs
  · simp only [chordArrows, map_add, cable_arrow]
    simp [Finset.sum_filter, Fin.sum_univ_three]
    abel
  · simp

/-- The exponential of a multiple of the chord between two strands. -/
theorem isTanAutSeries_exp_chord (h : K) {i j : Fin n} (hij : i ≠ j) :
    IsTanAutSeries (exp (h • ofHomogeneous (ArrowAlgebra.degreePart K n) 1 (chordArrows K i j)))
      (tanExp (h • infBraid K n i j)) := by
  have ht := Submodule.smul_mem (tder K n) h (infBraid_mem_tder (K := K) hij)
  have := isTanAutSeries_exp_treeSeries ht
    ((jac_eq_zero_iff fun k => coeff_nil_of_mem_tder ht k).2 (by
      rw [map_smul, div_infBraid hij, smul_zero]))
  rwa [map_smul, treeSeries_infBraid hij] at this

variable {Ψ : Ass K (Fin 2)}

/-- The hexagon of an associator between series of chords. -/
theorem exp_half_chords_eq (hΨ : IsDrinfeldAssociator Ψ) :
    exp ((1 / 2 : K) • (ofHomogeneous (ArrowAlgebra.degreePart K 3) 1 (chordArrows K 0 2) +
        ofHomogeneous (ArrowAlgebra.degreePart K 3) 1 (chordArrows K 1 2))) =
      Ass.evalGen ![chordArrows K (1 : Fin 3) 0, chordArrows K 0 2] Ψ *
        exp ((1 / 2 : K) • ofHomogeneous (ArrowAlgebra.degreePart K 3) 1 (chordArrows K 0 2)) *
        Ass.evalGen ![chordArrows K (0 : Fin 3) 2, chordArrows K 2 1] Ψ *
        exp ((1 / 2 : K) • ofHomogeneous (ArrowAlgebra.degreePart K 3) 1 (chordArrows K 1 2)) *
        Ass.evalGen ![chordArrows K (2 : Fin 3) 1, chordArrows K 1 0] Ψ := by
  have h := hΨ.2.2.2.1
  rw [IsDrinfeldAssociator.hexagonDefect] at h
  replace h := (sub_eq_zero (G := Module.End K (Ass K (Fin 3)))).1 h
  have ht : (1 / 2 : K) • (infBraid K 3 0 2 + infBraid K 3 1 2) ∈ tder K 3 :=
    Submodule.smul_mem _ _
      (Submodule.add_mem _ (infBraid_mem_tder (by decide)) (infBraid_mem_tder (by decide)))
  have hl := isTanAutSeries_exp_treeSeries ht
    ((jac_eq_zero_iff fun k => coeff_nil_of_mem_tder ht k).2 (by
      rw [map_smul, map_add, div_infBraid (by decide), div_infBraid (by decide), add_zero,
        smul_zero]))
  rw [map_smul, map_add, treeSeries_infBraid (by decide), treeSeries_infBraid (by decide)] at hl
  exact (hl.eq_iff (((((isTanAutSeries_assocAut hΨ (by decide) (by decide)).mul
    (isTanAutSeries_exp_chord _ (by decide))).mul
      (isTanAutSeries_assocAut hΨ (by decide) (by decide))).mul
    (isTanAutSeries_exp_chord _ (by decide))).mul
      (isTanAutSeries_assocAut hΨ (by decide) (by decide)))).2 h

/-- Reversing the order of the three strands inverts an associator. -/
theorem evalGen_assoc_mul_reverse (hΨ : IsDrinfeldAssociator Ψ) (i j k : Fin n) :
    Ass.evalGen ![chordArrows K i j, chordArrows K j k] Ψ *
        Ass.evalGen ![chordArrows K k j, chordArrows K j i] Ψ = 1 := by
  have hc : ∀ i j : Fin n, chordArrows K i j = chordArrows K j i := fun i j =>
    Subtype.ext (add_comm _ _)
  have hg : (![Ass.gen 1, Ass.gen 0] : Fin 2 → Ass K (Fin 2)) =
      fun y => Ass.gen (![1, 0] y) := by
    funext y
    fin_cases y <;> rfl
  have e := congrArg (Ass.evalGen ![chordArrows K k j, chordArrows K j i]) hΨ.2.1
  rw [map_mul, map_one, hg, evalGen_subst_gen_comp] at e
  rw [← e, show (fun y => ![chordArrows K k j, chordArrows K j i] ((![1, 0] : Fin 2 → Fin 2) y)) =
    ![chordArrows K i j, chordArrows K j k] by
      funext y
      fin_cases y
      exacts [hc j i, hc k j]]

/-- **The hexagon of half a chord**: the exponentials of half the chord and of minus half the
chord solve the equation of the twisted bubbles. -/
theorem hexagon_exp_chord {Φ : Ass K (Fin 3)} (hA : IsHorizontalChordAssociator Φ) {h : K}
    (hh : h = 1 / 2 ∨ h = -(1 / 2)) :
    let P := Ass.evalGen ![chordArrows K (0 : Fin 3) 1, chordArrows K 0 2, chordArrows K 1 2] Φ
    let E := exp (h • ofHomogeneous (ArrowAlgebra.degreePart K 2) 1 (chordArrows K 0 1))
    P * ArrowAlgebra.cableSeries K (![0, 1, 1] : Fin 3 → Fin 2) E *
        ArrowAlgebra.placeSeries K (![1, 2, 0] : Fin 3 → Fin 3) (by decide) P =
      ArrowAlgebra.placeSeries K (![0, 1] : Fin 2 → Fin 3) (by decide) E *
          ArrowAlgebra.placeSeries K (![1, 0, 2] : Fin 3 → Fin 3) (by decide) P *
        ArrowAlgebra.placeSeries K (![0, 2] : Fin 2 → Fin 3) (by decide) E := by
  intro P E
  obtain ⟨Ψ, hΨ, hΦ⟩ := hA
  set Q : Fin 3 → Fin 3 → Fin 3 → ArrowAlgebra.Series K 3 :=
    fun i j k => Ass.evalGen ![chordArrows K i j, chordArrows K j k] Ψ with hQ
  set e : K → Fin 3 → Fin 3 → ArrowAlgebra.Series K 3 := fun h i j =>
    exp (h • ofHomogeneous (ArrowAlgebra.degreePart K 3) 1 (chordArrows K i j)) with he
  set c : Fin 3 → Fin 3 → ArrowAlgebra.Series K 3 :=
    fun i j => ofHomogeneous (ArrowAlgebra.degreePart K 3) 1 (chordArrows K i j) with hcd
  have hc : ∀ i j : Fin 3, chordArrows K i j = chordArrows K j i := fun i j =>
    Subtype.ext (add_comm _ _)
  have hQQ : ∀ i j k, Q i j k * Q k j i = 1 := evalGen_assoc_mul_reverse hΨ
  have hP : P = Q 0 1 2 := evalGen_chords_eq hΦ
  have hQp : ∀ {f : Fin 3 → Fin 3} (hf : Function.Injective f) i j k,
      ArrowAlgebra.placeSeries K f hf (Q i j k) = Q (f i) (f j) (f k) := fun hf i j k =>
    placeSeries_evalGen hf (fun l => by fin_cases l <;> exact placeHom_chordArrows hf _ _) Ψ
  have hep : ∀ {f : Fin 3 → Fin 3} (hf : Function.Injective f) (h : K) i j,
      ArrowAlgebra.placeSeries K f hf (e h i j) = e h (f i) (f j) := fun {f} hf h i j => by
    show ArrowAlgebra.placeSeries K f hf (exp _) = exp _
    rw [ArrowAlgebra.placeSeries, GradedCompletion.map_exp, map_smul]
    exact congrArg (fun x => exp (h • x)) (placeSeries_ofHomogeneous_chordArrows hf i j)
  have hEp : ∀ {f : Fin 2 → Fin 3} (hf : Function.Injective f),
      ArrowAlgebra.placeSeries K f hf E = e h (f 0) (f 1) := fun {f} hf => by
    show ArrowAlgebra.placeSeries K f hf (exp _) = exp _
    rw [ArrowAlgebra.placeSeries, GradedCompletion.map_exp, map_smul]
    exact congrArg (fun x => exp (h • x)) (placeSeries_ofHomogeneous_chordArrows hf 0 1)
  have hEc : ArrowAlgebra.cableSeries K (![0, 1, 1] : Fin 3 → Fin 2) E =
      exp (h • (c 0 1 + c 0 2)) := by
    show ArrowAlgebra.cableSeries K _ (exp _) = exp _
    rw [ArrowAlgebra.cableSeries, GradedCompletion.map_exp, map_smul]
    exact congrArg (fun x => exp (h • x)) cableSeries_ofHomogeneous_chordArrows
  have h00 : ∀ i j, component (ArrowAlgebra.degreePart K 3) 0 (c i j) = 0 := fun i j => by
    rw [hcd, GradedCompletion.component_ofHomogeneous, if_neg Nat.zero_ne_one]
  have hinv : ∀ x : ArrowAlgebra.Series K 3, component (ArrowAlgebra.degreePart K 3) 0 x = 0 →
      exp ((1 / 2 : K) • x) * exp ((-(1 / 2) : K) • x) = 1 ∧
        exp ((-(1 / 2) : K) • x) * exp ((1 / 2 : K) • x) = 1 := fun x hx => by
    have h0 : component (ArrowAlgebra.degreePart K 3) 0 ((1 / 2 : K) • x) = 0 := by
      rw [map_smul, hx, smul_zero]
    rw [neg_smul]
    refine ⟨GradedCompletion.exp_mul_exp_neg h0, ?_⟩
    have h := GradedCompletion.exp_mul_exp_neg (x := -((1 / 2 : K) • x))
      (by rw [map_neg, h0, neg_zero])
    rwa [neg_neg] at h
  have he0 : ∀ i j, e (1 / 2) i j * e (-(1 / 2)) i j = 1 ∧
      e (-(1 / 2)) i j * e (1 / 2) i j = 1 := fun i j => hinv _ (h00 i j)
  -- the case of half the chord, by renumbering the hexagon of the associator
  have hplus : Q 0 1 2 * exp ((1 / 2 : K) • (c 0 1 + c 0 2)) * Q 1 2 0 =
      e (1 / 2) 0 1 * Q 1 0 2 * e (1 / 2) 0 2 := by
    have h0 := congrArg (ArrowAlgebra.placeSeries K (![1, 2, 0] : Fin 3 → Fin 3) (by decide))
      (exp_half_chords_eq hΨ)
    change ArrowAlgebra.placeSeries K _ _ (exp _) =
      ArrowAlgebra.placeSeries K _ _ (Q 1 0 2 * e _ 0 2 * Q 0 2 1 * e _ 1 2 * Q 2 1 0) at h0
    simp only [map_mul, hQp, hep] at h0
    rw [ArrowAlgebra.placeSeries, GradedCompletion.map_exp, map_smul, map_add] at h0
    change exp ((1 / 2 : K) • (ArrowAlgebra.placeSeries K _ _ (c 0 2) +
      ArrowAlgebra.placeSeries K _ _ (c 1 2))) = _ at h0
    rw [hcd, placeSeries_ofHomogeneous_chordArrows, placeSeries_ofHomogeneous_chordArrows] at h0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
    rw [show e (1 / 2) (1 : Fin 3) 0 = e (1 / 2) 0 1 by rw [he]; simp only [hc 1 0],
      show e (1 / 2) (2 : Fin 3) 0 = e (1 / 2) 0 2 by rw [he]; simp only [hc 2 0],
      hc 1 0, hc 2 0] at h0
    rw [h0]
    simp only [mul_assoc]
    rw [hQQ 0 2 1, mul_one, ← mul_assoc, hQQ 0 1 2, one_mul]
  rcases hh with rfl | rfl
  · rw [hP, hEc, hQp, hQp, hEp, hEp]
    exact hplus
  -- minus half the chord is the inverse, with the last two strands exchanged
  rw [hP, hEc, hQp, hQp, hEp, hEp]
  set L := Q 0 1 2 * exp ((1 / 2 : K) • (c 0 1 + c 0 2)) * Q 1 2 0
  set M := Q 0 2 1 * exp ((-(1 / 2) : K) • (c 0 1 + c 0 2)) * Q 2 1 0
  set R := e (-(1 / 2)) 0 2 * Q 2 0 1 * e (-(1 / 2)) 0 1
  have hLR : R * L = 1 := by
    rw [show L = _ from hplus]
    show e (-(1 / 2)) 0 2 * Q 2 0 1 * e (-(1 / 2)) 0 1 *
      (e (1 / 2) 0 1 * Q 1 0 2 * e (1 / 2) 0 2) = 1
    simp only [mul_assoc]
    rw [← mul_assoc (e (-(1 / 2)) 0 1), (he0 0 1).2, one_mul, ← mul_assoc (Q 2 0 1), hQQ,
      one_mul, (he0 0 2).2]
  have hLM : L * M = 1 := by
    show Q 0 1 2 * exp _ * Q 1 2 0 * (Q 0 2 1 * exp _ * Q 2 1 0) = 1
    simp only [mul_assoc]
    rw [← mul_assoc (Q 1 2 0), hQQ, one_mul, ← mul_assoc (exp _),
      (hinv _ (by rw [map_add, h00, h00, add_zero])).1, one_mul, hQQ]
  have hMR : M = R := (left_inv_eq_right_inv hLR hLM).symm
  have h1 := congrArg (ArrowAlgebra.placeSeries K (![0, 2, 1] : Fin 3 → Fin 3) (by decide)) hMR
  simp only [M, R, map_mul, hQp, hep] at h1
  rw [ArrowAlgebra.placeSeries, GradedCompletion.map_exp, map_smul, map_add] at h1
  change _ * exp (_ • (ArrowAlgebra.placeSeries K _ _ (c 0 1) +
    ArrowAlgebra.placeSeries K _ _ (c 0 2))) * _ = _ at h1
  rw [hcd, placeSeries_ofHomogeneous_chordArrows, placeSeries_ofHomogeneous_chordArrows] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_comm] at h1 ⊢
  exact h1

/-- The series of an associator has no term of degree one. -/
theorem component_one_evalGen_eq_zero {Φ : Ass K (Fin 3)} (hA : IsHorizontalChordAssociator Φ) :
    component (ArrowAlgebra.degreePart K 3) 1
      (Ass.evalGen ![chordArrows K (0 : Fin 3) 1, chordArrows K 0 2, chordArrows K 1 2] Φ) = 0 := by
  obtain ⟨Ψ, hΨ, hΦ⟩ := hA
  have h1 : component (gradedPart K (Fin 2)) 1 Ψ = 0 := by
    refine (FreeAlgebra.basisFreeMonoid K (Fin 2)).ext_elem fun w => ?_
    obtain ⟨v, rfl⟩ := FreeMonoid.ofList.surjective w
    rw [map_zero, Finsupp.zero_apply]
    by_cases hv : v.length = 1
    · obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hv
      rw [← hΨ.coeff_letter i, coeff_eq_repr_component]
      rfl
    · exact FreeAlgebra.repr_eq_zero_of_mem_gradedPart (Ass.component_mem 1 _) hv
  rw [evalGen_chords_eq hΦ, Ass.component_evalGen, h1, map_zero]

end StrandWords

end WFoamB
