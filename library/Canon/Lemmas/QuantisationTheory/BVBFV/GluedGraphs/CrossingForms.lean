/-
Several pairs of forms contracted with the frames of their own points.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.Contraction
import Canon.Lemmas.QuantisationTheory.BVBFV.Plugging.FaceFactorisation

/-!
# Several crossings contracted at once

Crossings are products of forms on `E × F`, each with its own copy of `F`.  Their product with
forms on `E`, on vectors of `E` followed by a frame in each copy of `F`, is the product of the
latter with the contracted crossings, up to an explicit sign of the degrees.

## Main definitions

* `QuantisationTheory.BVBFV.powerFrame`: frames in all copies, one copy after the other.
* `QuantisationTheory.BVBFV.crossingForms`: the forms of all crossings on the common space.

## Main results

* `QuantisationTheory.BVBFV.wedgeValue_crossingForms`: **all crossings contracted.**

This file contains lemmas and auxiliary definitions only.
-/

open Module Function
open _root_.BVBFV (HomForm degreeSum wedgeValue wedgeForm degreeSum_append wedgeValue_map_comp
  degreeSum_map_compContinuousLinearMap wedgeValue_congr_cast)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {k r D : ℕ}

/-- The frames `u` in the copies of `F`, one copy after the other. -/
def powerFrame (u : Fin k → Fin r → F) (a : Fin (k * r)) : Fin k → F :=
  Pi.single (finProdFinEquiv.symm a).1 (u (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2)

omit [NormedSpace ℝ F] in
/-- The frame of a copy. -/
theorem powerFrame_finProdFinEquiv (u : Fin k → Fin r → F) (j : Fin k) (s : Fin r) :
    powerFrame u (finProdFinEquiv (j, s)) = Pi.single j (u j s) := by
  rw [powerFrame, Equiv.symm_apply_apply]

/-- The forms of all crossings, each on `E` and its own copy of `F`. -/
def crossingForms (C : Fin k → List (HomForm (E × F))) : List (HomForm (E × (Fin k → F))) :=
  (List.finRange k).flatMap fun j => (C j).map
    (·.comp ((ContinuousLinearMap.id ℝ E).prodMap (ContinuousLinearMap.proj j)))

/-- The degree of all crossings. -/
theorem degreeSum_crossingForms (C : Fin k → List (HomForm (E × F))) :
    degreeSum (crossingForms C) = ∑ j, degreeSum (C j) := by
  rw [crossingForms, ← List.sum_ofFn, List.ofFn_eq_map]
  induction List.finRange k with
  | nil => rfl
  | cons j L ih =>
    simp only [List.flatMap_cons, degreeSum_append, List.map_cons, List.sum_cons, ih]
    exact congrArg (· + _) (degreeSum_map_compContinuousLinearMap _ _)

/-- The last copy of `F` and the others. -/
def lastCopy (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (k : ℕ) : (E × (Fin k → F)) × F →L[ℝ] E × (Fin (k + 1) → F) :=
  ((ContinuousLinearMap.fst ℝ E (Fin k → F)).comp (ContinuousLinearMap.fst ℝ _ F)).prod
    (ContinuousLinearMap.pi (Fin.lastCases (ContinuousLinearMap.snd ℝ _ F) fun j =>
      (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.snd ℝ E (Fin k → F)).comp
        (ContinuousLinearMap.fst ℝ _ F))))

/-- The frames of all copies, taken apart at the last one. -/
theorem lastCopy_pairFrame (v : Fin D → E) (u : Fin (k + 1) → Fin r → F) :
    ⇑(lastCopy E F k) ∘ pairFrame (pairFrame v (powerFrame fun j => u j.castSucc)) (u (Fin.last k)) =
      pairFrame v (powerFrame u) ∘ Fin.cast (by ring) := by
  funext a
  induction a using Fin.addCases with
  | left b =>
    induction b using Fin.addCases with
    | left i =>
      rw [comp_apply, comp_apply, show Fin.cast _ (Fin.castAdd r (Fin.castAdd (k * r) i)) =
        Fin.castAdd ((k + 1) * r) i from Fin.ext rfl]
      refine Prod.ext ?_ (funext fun j => ?_)
      · simp [lastCopy, pairFrame]
      · induction j using Fin.lastCases <;> simp [lastCopy, pairFrame]
    | right p =>
      obtain ⟨⟨i, s⟩, rfl⟩ := finProdFinEquiv.surjective p
      rw [comp_apply, comp_apply, show Fin.cast _ (Fin.castAdd r (Fin.natAdd D
          (finProdFinEquiv (i, s)))) = Fin.natAdd D (finProdFinEquiv (i.castSucc, s)) from
        Fin.ext (by simp [finProdFinEquiv])]
      refine Prod.ext ?_ (funext fun j => ?_)
      · simp [lastCopy, pairFrame]
      · induction j using Fin.lastCases with
        | last => simp [lastCopy, pairFrame, powerFrame_finProdFinEquiv, (Fin.castSucc_lt_last i).ne']
        | cast j =>
          simp [lastCopy, pairFrame, powerFrame_finProdFinEquiv, Pi.single_apply, Fin.castSucc_inj]
  | right s =>
    rw [comp_apply, comp_apply, show Fin.cast _ (Fin.natAdd (D + k * r) s) =
        Fin.natAdd D (finProdFinEquiv (Fin.last k, s)) from
      Fin.ext (by simp [finProdFinEquiv]; ring)]
    refine Prod.ext ?_ (funext fun j => ?_)
    · simp [lastCopy, pairFrame]
    · induction j using Fin.lastCases with
      | last => simp [lastCopy, pairFrame, powerFrame_finProdFinEquiv]
      | cast j => simp [lastCopy, pairFrame, powerFrame_finProdFinEquiv, (Fin.castSucc_lt_last j).ne]

/-- **All crossings contracted**: a crossing passes the frames of those before it. -/
theorem wedgeValue_crossingForms (d : Fin k → ℕ) (L₀ : List (HomForm E))
    (C : Fin k → List (HomForm (E × F))) (hC : ∀ j, degreeSum (C j) = d j + r)
    (u : Fin k → Fin r → F) (hD : degreeSum L₀ + ∑ j, d j = D) (v : Fin D → E) :
    wedgeValue (L₀.map (·.comp (ContinuousLinearMap.fst ℝ E (Fin k → F))) ++ crossingForms C)
        (pairFrame v (powerFrame u)) =
      (-1) ^ (r * ∑ j : Fin k, (j : ℕ) * d j) *
        wedgeValue (L₀ ++ List.ofFn fun j => ⟨d j, secondSlot (wedgeForm (d j + r) (C j)) (u j)⟩)
          v := by
  induction k generalizing L₀ with
  | zero =>
    subst hD
    rw [wedgeValue_congr_cast _ (show degreeSum L₀ + ∑ j, d j = degreeSum L₀ + ∑ j, d j + 0 * r by
      simp)]
    simp only [crossingForms, List.finRange_zero, List.flatMap_nil, List.append_nil,
      List.ofFn_zero, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, pow_zero, one_mul]
    rw [wedgeValue_map_comp]
    congr 1
    funext i
    simp only [comp_apply]
    rw [show Fin.cast _ i = Fin.castAdd (0 * r) i from Fin.ext rfl]
    simp [pairFrame]
  | succ k ih =>
    set E' := E × (Fin k → F)
    set fst' := ContinuousLinearMap.fst ℝ E' F
    set last := Fin.last k
    set merged : HomForm E :=
      ⟨d last, secondSlot (wedgeForm (d last + r) (C last)) (u last)⟩
    set pre : List (HomForm E') :=
      L₀.map (·.comp (ContinuousLinearMap.fst ℝ E (Fin k → F))) ++
        crossingForms fun j => C j.castSucc
    have hsum : ∑ j, d j = (∑ j : Fin k, d j.castSucc) + d last := Fin.sum_univ_castSucc _
    have hpre : degreeSum pre = degreeSum L₀ + ∑ j : Fin k, (d j.castSucc + r) := by
      refine (degreeSum_append _ _).trans (congrArg₂ (· + ·) ?_ ?_)
      · exact degreeSum_map_compContinuousLinearMap _ _
      · exact (degreeSum_crossingForms _).trans (Finset.sum_congr rfl fun j _ => hC j.castSucc)
    have hsplit : (L₀.map (·.comp (ContinuousLinearMap.fst ℝ E (Fin (k + 1) → F))) ++
        crossingForms C).map (fun a => a.comp (lastCopy E F k)) =
        pre.map (·.comp fst') ++ (C last).map (·.comp
          ((ContinuousLinearMap.fst ℝ E (Fin k → F)).prodMap (ContinuousLinearMap.id ℝ F))) := by
      have hmap : ∀ j : Fin k, ((ContinuousLinearMap.id ℝ E).prodMap
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => F) j.castSucc)).comp
            (lastCopy E F k) = ((ContinuousLinearMap.id ℝ E).prodMap
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => F) j)).comp fst' :=
        fun j => ContinuousLinearMap.ext fun z => Prod.ext rfl (by simp [lastCopy, fst'])
      have hlast : ((ContinuousLinearMap.id ℝ E).prodMap
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => F) last)).comp
            (lastCopy E F k) = (ContinuousLinearMap.fst ℝ E (Fin k → F)).prodMap
              (ContinuousLinearMap.id ℝ F) :=
        ContinuousLinearMap.ext fun z => Prod.ext rfl (by simp [lastCopy, last])
      simp only [pre, crossingForms, List.finRange_succ_last, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append, List.map_map,
        List.map_flatMap, List.flatMap_map, List.append_assoc]
      refine congrArg₂ (· ++ ·) rfl (congrArg₂ (· ++ ·)
        (List.flatMap_congr fun j _ => List.map_congr_left fun a _ => ?_)
        (List.map_congr_left fun a _ => ?_))
      · exact congrArg (fun A => a.comp A) (hmap j)
      · exact congrArg (fun A => a.comp A) hlast
    have hstep := wedgeValue_map_fst_append pre
      ((C last).map (·.comp ((ContinuousLinearMap.fst ℝ E (Fin k → F)).prodMap
        (ContinuousLinearMap.id ℝ F)))) (q := d last) (p := D + k * r)
      (by rw [hpre, ← hD, hsum, Finset.sum_add_distrib]; simp; ring)
      (pairFrame v (powerFrame fun j => u j.castSucc)) (u last)
    have hcontract : secondSlot (wedgeForm (d last + r) ((C last).map (·.comp
        ((ContinuousLinearMap.fst ℝ E (Fin k → F)).prodMap (ContinuousLinearMap.id ℝ F)))))
          (u last) = merged.2.compContinuousLinearMap (ContinuousLinearMap.fst ℝ E (Fin k → F)) := by
      rw [show wedgeForm (d last + r) ((C last).map (·.comp
          ((ContinuousLinearMap.fst ℝ E (Fin k → F)).prodMap (ContinuousLinearMap.id ℝ F)))) =
          (wedgeForm (d last + r) (C last)).compContinuousLinearMap
            ((ContinuousLinearMap.fst ℝ E (Fin k → F)).prodMap (ContinuousLinearMap.id ℝ F)) from
        ContinuousAlternatingMap.ext fun x => by
          rw [_root_.BVBFV.wedgeForm_apply, wedgeValue_map_comp, ← _root_.BVBFV.wedgeForm_apply]
          rfl, secondSlot_compContinuousLinearMap]
      rfl
    rw [hcontract] at hstep
    have hmove : wedgeValue (pre ++ [merged.comp (ContinuousLinearMap.fst ℝ E (Fin k → F))])
        (pairFrame v (powerFrame fun j => u j.castSucc)) =
        (-1) ^ ((∑ j : Fin k, (d j.castSucc + r)) * d last) *
          wedgeValue ((L₀ ++ [merged]).map (·.comp (ContinuousLinearMap.fst ℝ E (Fin k → F))) ++
            crossingForms fun j => C j.castSucc) (pairFrame v (powerFrame fun j => u j.castSucc)) := by
      have hA : degreeSum (L₀.map (·.comp (ContinuousLinearMap.fst ℝ E (Fin k → F)))) =
          degreeSum L₀ := degreeSum_map_compContinuousLinearMap _ _
      rw [wedgeValue_move_front, hpre, List.append_nil, List.map_append, List.map_cons,
        List.map_nil, List.append_assoc, List.singleton_append, wedgeValue_move_front, hA,
        ← mul_assoc, ← pow_add, show merged.comp (ContinuousLinearMap.fst ℝ E (Fin k → F)) =
          ⟨d last, merged.2.compContinuousLinearMap _⟩ from rfl]
      simp only [pre]
      refine congrArg (· * _) (neg_one_pow_congr ?_)
      simp only [Nat.even_add, Nat.even_mul]
      tauto
    rw [wedgeValue_congr_cast _ (show D + k * r + r = D + (k + 1) * r by ring),
      ← lastCopy_pairFrame, ← wedgeValue_map_comp, hsplit, hstep,
      show (⟨d last, merged.2.compContinuousLinearMap (ContinuousLinearMap.fst ℝ E (Fin k → F))⟩ :
        HomForm E') = merged.comp (ContinuousLinearMap.fst ℝ E (Fin k → F)) from rfl, hmove,
      ih (fun j => d j.castSucc) (L₀ ++ [merged]) (fun j => C j.castSucc) (fun j => hC _)
        (fun j => u j.castSucc)
        (by rw [degreeSum_append, ← hD, hsum]; simp [degreeSum, merged]; ring), ← mul_assoc,
      ← pow_add, List.append_assoc, List.singleton_append, wedgeValue_move_front L₀ merged,
      List.ofFn_succ', List.concat_eq_append, ← List.append_assoc, wedgeValue_move_front (L₀ ++ _)
        (⟨d last, _⟩ : HomForm E) [], List.append_nil, degreeSum_append, ← mul_assoc, ← pow_add,
      ← mul_assoc, ← pow_add]
    have hofFn : degreeSum (List.ofFn fun i : Fin k => (⟨d i.castSucc,
        secondSlot (wedgeForm (d i.castSucc + r) (C i.castSucc)) (u i.castSucc)⟩ : HomForm E)) =
          ∑ i : Fin k, d i.castSucc := by
      rw [List.ofFn_eq_map, ← List.sum_ofFn, List.ofFn_eq_map]
      exact _root_.BVBFV.degreeSum_map _ _ _
    refine congrArg (fun e : ℕ => (-1 : ℝ) ^ e * _) ?_
    rw [hofFn, Fin.sum_univ_castSucc (f := fun j : Fin (k + 1) => (j : ℕ) * d j),
      Finset.sum_add_distrib]
    simp only [Fin.val_castSucc, Fin.val_last, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, merged, last]
    ring

end QuantisationTheory.BVBFV
