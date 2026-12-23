/-
Layered lanes of strands of one colour and the words of crossings of their permutations.
-/
import Canon.Lemmas.RibbonGraph.LaneBraid
import Canon.Lemmas.SLnSkein.VectorSkein
import Canon.Lemmas.Skein.SLnCounit.Resolved

/-!
# Lanes of coloured strands

In the category of strands coloured by the vector representation layered lanes of one colour
whose rank decreases with their places at the bottom have as value the positive braid of a word
of least length for their permutation.

## Main results

* `Skein.SLnCounit.listPowIso_neighbourBraiding`: the two crossings of neighbours agree.
* `Skein.SLnCounit.exists_word_value`: the positive braids.
-/

open CategoryTheory MonoidalCategory RibbonGraphB
open HeckeAlgebraB.TensorRep (posL posR)
open QuantumGroup (inversions)

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ} (v : Rˣ) (x : Bool)

/-- Splitting off the first of equal strands in the two bracketings. -/
theorem tensorListAppend_comp_listPowIso : ∀ j : ℕ,
    (tensorListAppend [(⟨.gen x⟩ : VectorCat R n v)] (List.replicate j ⟨.gen x⟩)).hom ≫
        (listPowIso n v x (j + 1)).hom =
      (⟨.gen x⟩ : VectorCat R n v) ◁ (listPowIso n v x j).hom
  | 0 => by
    set c : VectorCat R n v := ⟨.gen x⟩
    show (tensorListAppend [c] []).hom ≫ (ρ_ c).inv = c ◁ 𝟙 _
    rw [tensorListAppend_nil_right, MonoidalCategory.whiskerLeft_id]
    erw [Category.comp_id, Iso.hom_inv_id]
    rfl
  | j + 1 => by
    rw [Lanes.tensorListAppend_singleton_replicate]
    exact Category.id_comp _

/-- A crossing of the first two of several factors, in two bracketings of the other factors. -/
private theorem crossing_rebracket {V : Type*} [Category V] [MonoidalCategory V] {d T G L : V}
    (A : d ⊗ T ≅ L) (I : T ≅ G) (P : L ≅ d ⊗ G) (App : (d ⊗ d) ⊗ T ≅ d ⊗ L)
    (hP : A.hom ≫ P.hom = d ◁ I.hom) (hApp : App.hom = (α_ d d T).hom ≫ d ◁ A.hom)
    (b : d ⊗ d ⟶ d ⊗ d) :
    d ◁ P.hom ≫ ((α_ d d G).inv ≫ b ▷ G ≫ (α_ d d G).hom) ≫ d ◁ P.inv =
      App.inv ≫ b ▷ T ≫ App.hom := by
  obtain rfl : P = A.symm ≪≫ whiskerLeftIso d I := Iso.ext (by simp [← hP])
  obtain rfl : App = α_ d d T ≪≫ whiskerLeftIso d A := Iso.ext (by simp [hApp])
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc]
  simp only [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp_assoc,
    MonoidalCategory.whiskerLeft_id, Iso.hom_inv_id, Category.id_comp]

/-- **The crossings of neighbours agree**: in the bracketing of lists and in that of words. -/
theorem listPowIso_neighbourBraiding : ∀ (k : ℕ) (i : Fin (k - 1)),
    (listPowIso n v x k).hom ≫ VectorCat.neighbourBraiding (R := R) v x k i ≫
        (listPowIso n v x k).inv =
      Lanes.neighbourHom (⟨.gen x⟩ : VectorCat R n v) k i
  | 0, i => i.elim0
  | 1, i => i.elim0
  | j + 2, i => by
    set c : VectorCat R n v := ⟨.gen x⟩
    induction i using Fin.cases with
    | zero =>
      refine crossing_rebracket (tensorListAppend [c] (List.replicate j c)) (listPowIso n v x j)
        (listPowIso n v x (j + 1)) (tensorListAppend [c, c] (List.replicate j c))
        (tensorListAppend_comp_listPowIso v x j) ?_ (β_ c c).hom
      show 𝟙 (c ⊗ c) ▷ _ ≫ (α_ c c _).hom ≫ c ◁ _ ≫ 𝟙 _ = _
      rw [MonoidalCategory.id_whiskerRight, Category.id_comp]
      erw [Category.comp_id]
      rfl
    | succ l =>
      show (c ◁ (listPowIso n v x (j + 1)).hom) ≫
          (c ◁ VectorCat.neighbourBraiding v x (j + 1) l) ≫
            c ◁ (listPowIso n v x (j + 1)).inv = c ◁ Lanes.neighbourHom c (j + 1) l
      rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
        listPowIso_neighbourBraiding (j + 1) l]

variable {v}

/-- A permutation other than the identity exchanges two neighbours. -/
theorem exists_descent {k : ℕ} {π : Equiv.Perm (Fin k)} (hπ : π ≠ 1) :
    ∃ i : Fin (k - 1), π (posR i) < π (posL i) := by
  obtain _ | k := k
  · exact absurd (Subsingleton.elim π 1) hπ
  by_contra h
  simp only [not_exists, not_lt] at h
  have hmono : StrictMono π := Fin.strictMono_iff_lt_succ.2 fun i =>
    lt_of_le_of_ne (h i) fun e => (Fin.castSucc_lt_succ).ne (π.injective e)
  refine hπ (Equiv.ext fun p => ?_)
  exact congrFun (congrArg DFunLike.coe (Subsingleton.elim
    (hmono.orderIsoOfSurjective π π.surjective) (OrderIso.refl _))) p

/-- **Positive braids.** For every permutation `π` of the places there is a word of least length,
of the inverse permutation, whose positive braid is the value of all lanes that are layered by a
decreasing rank and send the place `p` at the bottom to the place `π p` at the top. -/
theorem exists_word_value (hθ : TensorCat.IsRibbon (VectorCat.twist R n v)) {k : ℕ}
    (π : Equiv.Perm (Fin k)) :
    ∃ w : List (Fin (k - 1)), adjPerm w = π⁻¹ ∧ w.length = inversions π ∧
      ∀ (L : Lanes k) (rank : Fin k → ℝ), StrictAnti rank → L.Layered rank →
        StrictMono (fun p => (L.pos p 0).2) → StrictMono (fun p => (L.pos (π⁻¹ p) 1).2) →
        L.value hθ (⟨.gen x⟩ : VectorCat R n v) =
          (listPowIso n v x k).hom ≫ VectorCat.braidWordHom v x k w ≫
            (listPowIso n v x k).inv := by
  generalize hN : inversions π = N
  induction N using Nat.strong_induction_on generalizing π with
  | _ N ih => ?_
  subst hN
  have hstd : ∀ τ : Equiv.Perm (Fin k), StrictMono (fun p => ((Lanes.permLanes τ).pos p 0).2) ∧
      StrictMono fun p => ((Lanes.permLanes τ).pos (τ⁻¹ p) 1).2 := fun τ =>
    ⟨fun p q h => by simpa only [Lanes.snd_permLanes_zero] using Lanes.strictMono_evenPos k h,
      fun p q h => by
        simpa only [Lanes.snd_permLanes_one, Equiv.Perm.inv_def, Equiv.apply_symm_apply] using
          Lanes.strictMono_evenPos k h⟩
  -- it is enough to value the lanes of the permutation
  suffices ∃ w : List (Fin (k - 1)), adjPerm w = π⁻¹ ∧ w.length = inversions π ∧
      (Lanes.permLanes π).value hθ (⟨.gen x⟩ : VectorCat R n v) =
        (listPowIso n v x k).hom ≫ VectorCat.braidWordHom v x k w ≫
          (listPowIso n v x k).inv by
    obtain ⟨w, hw, hl, hv⟩ := this
    refine ⟨w, hw, hl, fun L rank hr hL h0 h1 => ?_⟩
    rw [← hv]
    exact Lanes.value_eq_of_perm hθ _ L _ hr.injective hL
      (Lanes.layered_permLanes π rank fun i j hij _ => hr hij) π⁻¹ h0 (hstd π).1 h1 (hstd π).2
  by_cases hπ : π = 1
  · subst hπ
    refine ⟨[], by simp [adjPerm], by rw [List.length_nil]; exact
      QuantumGroup.inversions_id.symm, ?_⟩
    rw [Lanes.value_eq_of_perm hθ _ _ (Lanes.straight k)
      (Lanes.strictAnti_permDepth k).injective
      (Lanes.layered_permLanes 1 _ fun i j hij _ => Lanes.strictAnti_permDepth k hij)
      (Lanes.layered_slide _ _ _ _ _) 1 (hstd 1).1
      (fun p q h => by simpa only [Lanes.straight_pos] using Lanes.strictMono_evenPos k h)
      (by simpa using (hstd 1).2)
      (fun p q h => by simpa [Lanes.straight_pos] using Lanes.strictMono_evenPos k h),
      Lanes.value_straight]
    simp [VectorCat.braidWordHom]
  obtain ⟨i, hi⟩ := exists_descent hπ
  set s : Equiv.Perm (Fin k) := Equiv.swap (posL i) (posR i) with hs
  set π' : Equiv.Perm (Fin k) := π * s with hπ'
  have huv : (posR i : Fin k).val = (posL i : Fin k).val + 1 := rfl
  have hlt : π' (posL i) < π' (posR i) := by
    simpa [hπ', hs] using hi
  have hπs : ⇑π = ⇑π' ∘ s := by
    funext p
    simp [hπ', hs]
  have hinv : inversions ⇑π = inversions ⇑π' + 1 := by
    rw [hπs]
    exact QuantumGroup.inversions_comp_swap_of_lt _ huv hlt
  obtain ⟨w, hw, hlen, hval⟩ := ih _ (by omega) π' rfl
  refine ⟨i :: w, ?_, by rw [List.length_cons, hlen, hinv], ?_⟩
  · show s * adjPerm w = π⁻¹
    rw [hw, hπ', mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
  -- first the crossing of the two neighbours, then the other lanes
  set r : Fin k → ℝ := Lanes.permDepth k
  have hr := Lanes.strictAnti_permDepth k
  set A := Lanes.permLanes s
  set B := (Lanes.permLanes π').reindex s
  have hAB : ∀ p, A.pos p 1 = B.pos p 0 := fun p =>
    Prod.ext ((A.fst_one p).trans (B.fst_zero p).symm)
      ((Lanes.snd_permLanes_one s p).trans (Lanes.snd_permLanes_zero π' (s p)).symm)
  have hA : A.Layered r := Lanes.layered_permLanes s r fun p q hpq _ => hr hpq
  have hB : B.Layered r := by
    have h := Lanes.layered_permLanes π' (fun p => r (s p)) fun p q hpq hπpq => by
      refine hr ?_
      simp only [hs, Equiv.swap_apply_def]
      have hne : ¬(p = posL i ∧ q = posR i) := fun e => by
        rw [e.1, e.2] at hπpq
        exact hπpq.not_gt hlt
      simp only [Fin.lt_def, Fin.ext_iff] at hpq hne ⊢
      split_ifs <;> omega
    intro t p q hy hpq
    exact h t (s p) (s q) hy (by simpa [hs] using hpq)
  have hA' : A.value hθ (⟨.gen x⟩ : VectorCat R n v) =
      (listPowIso n v x k).hom ≫ VectorCat.neighbourBraiding v x k i ≫
        (listPowIso n v x k).inv := by
    rw [listPowIso_neighbourBraiding]
    exact Lanes.value_swap hθ _ k A i r hr.injective (hr (Fin.mk_lt_mk.2 (Nat.lt_succ_self _)))
      hA (hstd s).1 (by
        have h := (hstd s).2
        rw [show s⁻¹ = s from Equiv.swap_inv _ _] at h
        exact h)
  have hB' := hval (Lanes.permLanes π') r hr
    (Lanes.layered_permLanes π' r fun p q hpq _ => hr hpq) (hstd π').1 (hstd π').2
  have h := Lanes.value_eq_of_perm hθ (⟨.gen x⟩ : VectorCat R n v) (Lanes.permLanes π)
    (A.concat B hAB) hr.injective (Lanes.layered_permLanes π r fun p q hpq _ => hr hpq)
    (hA.concat hB hAB) π⁻¹ (hstd π).1
    (fun p q h => by
      simp only [Lanes.concat_pos_zero, A, Lanes.snd_permLanes_zero]
      exact Lanes.strictMono_evenPos k h)
    (hstd π).2
    (fun p q h => by
      simp only [Lanes.concat_pos_one, B, Lanes.reindex, Lanes.snd_permLanes_one,
        show ∀ p, π' (s (π⁻¹ p)) = p from fun p =>
          (congrFun hπs (π⁻¹ p)).symm.trans (π.apply_symm_apply p)]
      exact Lanes.strictMono_evenPos k h)
  rw [h, Lanes.value_concat, Lanes.value_reindex, hA', hB']
  simp [VectorCat.braidWordHom]

end Skein.SLnCounit

end
