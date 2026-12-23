/-
Crossings of the wrong degree contracted give zero.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CrossingForms

/-!
# A crossing of the wrong degree

A crossing whose forms come from its own copy of the seam vectors contributes only in the degree
of that copy: doubling that copy multiplies the product by a power of two of that degree, and by
one of the number of vectors of the frame.

## Main results

* `QuantisationTheory.BVBFV.wedgeValue_append_map_comp_smul`: scaling a block of forms.
* `QuantisationTheory.BVBFV.wedgeValue_crossingForms_eq_zero`: the vanishing.
-/

open Module Function
open _root_.BVBFV (HomForm degreeSum wedgeValue wedgeValue_smul wedgeValue_map_comp wedgeForm_apply)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {k r D : ℕ}

/-- A scaled map scales a block of forms by the power of its degree. -/
theorem wedgeValue_append_map_comp_smul {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (c : ℝ) (B : W →L[ℝ] V) (l : List (HomForm V))
    (pre post : List (HomForm W)) {N : ℕ} (w : Fin N → W) :
    wedgeValue (pre ++ l.map (·.comp (c • B)) ++ post) w =
      c ^ degreeSum l * wedgeValue (pre ++ l.map (·.comp B) ++ post) w := by
  induction l generalizing pre with
  | nil => simp [degreeSum]
  | cons a l ih =>
    have ha : a.comp (c • B) = ⟨a.1, c ^ a.1 • a.2.compContinuousLinearMap B⟩ :=
      congrArg (Sigma.mk a.1) (ContinuousAlternatingMap.ext fun v => by
        simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
          ContinuousAlternatingMap.smul_apply]
        exact (a.2.toContinuousMultilinearMap.map_smul_univ (fun _ => c) fun i => B (v i)).trans
          (by simp [Function.comp_def]))
    rw [List.map_cons, List.map_cons, ha, List.append_assoc, List.cons_append, wedgeValue_smul,
      List.append_assoc, List.cons_append]
    have h := ih (pre ++ [a.comp B])
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h
    rw [show (⟨a.1, a.2.compContinuousLinearMap B⟩ : HomForm W) = a.comp B from rfl, h,
      degreeSum, pow_add]
    ring

/-- **A crossing of forms of its own copy only, of another degree than that copy, gives zero.** -/
theorem wedgeValue_crossingForms_eq_zero (L₀ : List (HomForm E))
    (C : Fin k → List (HomForm (E × F))) {j : Fin k} {Cj : List (HomForm F)}
    (hj : C j = Cj.map (·.comp (ContinuousLinearMap.snd ℝ E F))) (hd : degreeSum Cj ≠ r)
    (u : Fin k → Fin r → F) (v : Fin D → E) :
    wedgeValue (L₀.map (·.comp (ContinuousLinearMap.fst ℝ E (Fin k → F))) ++ crossingForms C)
      (pairFrame v (powerFrame u)) = 0 := by
  classical
  obtain ⟨s, t, hst⟩ := List.append_of_mem (List.mem_finRange j)
  have hnd : (s ++ j :: t).Nodup := hst ▸ List.nodup_finRange k
  rw [List.nodup_append] at hnd
  have hs : ∀ i ∈ s, i ≠ j := fun i hi => hnd.2.2 i hi j (List.mem_cons_self ..)
  have ht : ∀ i ∈ t, i ≠ j := fun i hi h => (List.nodup_cons.1 hnd.2.1).1 (h ▸ hi)
  let X : E × (Fin k → F) →L[ℝ] F :=
    (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ E (Fin k → F))
  let crossing : Fin k → List (HomForm (E × (Fin k → F))) := fun i => (C i).map
    (·.comp ((ContinuousLinearMap.id ℝ E).prodMap (ContinuousLinearMap.proj i)))
  let pre := L₀.map (·.comp (ContinuousLinearMap.fst ℝ E (Fin k → F))) ++ s.flatMap crossing
  let post := t.flatMap crossing
  let Φ : E × (Fin k → F) →L[ℝ] E × (Fin k → F) :=
    (ContinuousLinearMap.id ℝ E).prodMap (ContinuousLinearMap.pi fun i =>
      (if i = j then (2 : ℝ) else 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => F) i)
  have hblock : crossing j = Cj.map (·.comp X) := by
    simp only [crossing, hj, List.map_map]
    exact List.map_congr_left fun a _ => rfl
  have hlist : L₀.map (·.comp (ContinuousLinearMap.fst ℝ E (Fin k → F))) ++ crossingForms C =
      pre ++ Cj.map (·.comp X) ++ post := by
    simp only [crossingForms, hst, List.flatMap_append, List.flatMap_cons, pre, post,
      List.append_assoc]
    rw [← hblock]
  have hfix : ∀ i, i ≠ j → (crossing i).map (·.comp Φ) = crossing i := fun i hi => by
    simp only [crossing, List.map_map]
    refine List.map_congr_left fun a _ => ?_
    show a.comp (((ContinuousLinearMap.id ℝ E).prodMap (ContinuousLinearMap.proj i)).comp Φ) = _
    refine congrArg (fun A => a.comp A) ?_
    exact ContinuousLinearMap.ext fun z => Prod.ext rfl (by simp [Φ, hi])
  have hpre : pre.map (·.comp Φ) = pre := by
    simp only [pre, List.map_append, List.map_map, List.map_flatMap]
    exact congrArg₂ (· ++ ·) (List.map_congr_left fun a _ => rfl)
      (List.flatMap_congr fun i hi => hfix i (hs i hi))
  have hpost : post.map (·.comp Φ) = post := by
    simp only [post, List.map_flatMap]
    exact List.flatMap_congr fun i hi => hfix i (ht i hi)
  have hmap : (Cj.map (·.comp X)).map (·.comp Φ) = Cj.map (·.comp ((2 : ℝ) • X)) := by
    simp only [List.map_map]
    refine List.map_congr_left fun a _ => ?_
    show a.comp (X.comp Φ) = _
    exact congrArg (fun A => a.comp A) (ContinuousLinearMap.ext fun z => by simp [Φ, X])
  let w := pairFrame v (powerFrame u)
  let c : Fin (D + k * r) → ℝ :=
    Fin.append (fun _ => 1) fun a => if (finProdFinEquiv.symm a).1 = j then 2 else 1
  have hw : ⇑Φ ∘ w = fun i => c i • w i := funext fun i => by
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · rw [comp_apply, show c (Fin.castAdd (k * r) a) = 1 from Fin.append_left .., one_smul]
      exact Prod.ext (by simp [Φ, w, pairFrame]) (funext fun i => by simp [Φ, w, pairFrame])
    · obtain ⟨⟨i, b⟩, rfl⟩ := finProdFinEquiv.surjective a
      rw [comp_apply, show c (Fin.natAdd D (finProdFinEquiv (i, b))) = if i = j then 2 else 1 by
        simp only [c, Fin.append_right, Equiv.symm_apply_apply]]
      refine Prod.ext (by split_ifs <;> simp [Φ, w, pairFrame]) (funext fun i' => ?_)
      by_cases h : i' = i
      · subst h
        split_ifs with h' <;> simp [Φ, w, pairFrame, powerFrame_finProdFinEquiv, h']
      · by_cases h' : i' = j <;> split_ifs <;>
          simp_all [Φ, w, pairFrame, powerFrame_finProdFinEquiv]
  have hc : ∏ i, c i = 2 ^ r := by
    rw [Fin.prod_univ_add]
    simp only [c, Fin.append_left, Fin.append_right, Finset.prod_const_one, one_mul]
    rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
    simp only [Equiv.symm_apply_apply]
    rw [Finset.prod_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  have h2 : wedgeValue (pre ++ Cj.map (·.comp X) ++ post) (⇑Φ ∘ w) =
      (2 : ℝ) ^ r * wedgeValue (pre ++ Cj.map (·.comp X) ++ post) w := by
    rw [hw, ← wedgeForm_apply, ← wedgeForm_apply]
    exact ((_root_.BVBFV.wedgeForm (D + k * r)
      (pre ++ Cj.map (·.comp X) ++ post)).toContinuousMultilinearMap.map_smul_univ c w).trans
        (congrArg (· * _) hc)
  rw [← wedgeValue_map_comp, List.map_append, List.map_append, hpre, hpost, hmap,
    wedgeValue_append_map_comp_smul] at h2
  rw [hlist]
  by_contra h0
  exact hd (Nat.pow_right_injective le_rfl (by exact_mod_cast mul_right_cancel₀ h0 h2))

end QuantisationTheory.BVBFV

end
