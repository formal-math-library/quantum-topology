/-
The action on exponents of the maps of the last two handles.
-/
import Canon.Lemmas.StableMappingClass.Torelli.LevelMaps
import Canon.Lemmas.StableMappingClass.Torelli.TopHandle

/-!
# The level maps on homology

In genus `n + 1` the twist of the last handle and the half turn act on the two top classes by the
elementary matrices; the twist `levelD` between the last two handles fixes the first top class
and the class `a` of the handle before, and moves the second top class by their difference; the
half turn commutes with the first handles.

## Main results

* `StableMappingClass.Torelli.homAction_levelA_top`, `homAction_halfTurn_inv_top`,
  `homAction_levelD_top`, `homAction_push_top`
* `StableMappingClass.Torelli.commute_halfTurn_wordExt`
-/

noncomputable section

namespace StableMappingClass.Torelli

open Surface.Johnson (Homology expo wordStabilizer)
open StableMappingClass.Unimodular (topA topB lower inclVec)
open StableMappingClass.Johnson (homAction homAction_expo)
open StableMappingClass.Handles (incl firstHandles)

variable {n : ℕ}

/-- The class of a first generator. -/
theorem expo_handleA {g i : ℕ} (hi : i < g) :
    expo (handleA g i) = Finsupp.single (Sum.inl ⟨i, hi⟩) 1 := by
  simp [handleA, hi]

/-- The class of a second generator. -/
theorem expo_handleB {g i : ℕ} (hi : i < g) :
    expo (handleB g i) = Finsupp.single (Sum.inr ⟨i, hi⟩) 1 := by
  simp [handleB, hi]

/-- The first top class is that of the last first generator. -/
theorem topA_eq_expo : topA n = expo (handleA (n + 1) n) := by
  simp [topA, handleA, Fin.last]

/-- The second top class is that of the last second generator. -/
theorem topB_eq_expo : topB n = expo (handleB (n + 1) n) := by
  simp [topB, handleB, Fin.last]

/-- The twist of the last handle on the top classes. -/
theorem homAction_levelA_top :
    homAction (n + 1) (levelA (n + 1) n : MulAut (HandleFree (n + 1))) (topA n) = topA n ∧
      homAction (n + 1) (levelA (n + 1) n : MulAut (HandleFree (n + 1))) (topB n) =
        topB n - topA n := by
  have hn : n < n + 1 := Nat.lt_succ_self n
  rw [topA_eq_expo, topB_eq_expo, homAction_expo, homAction_expo,
    (levelA_apply hn hn).1, (levelA_apply hn hn).2, if_pos rfl]
  refine ⟨rfl, ?_⟩
  rw [Surface.Johnson.expo_mul, Surface.Johnson.expo_inv]
  abel

/-- The inverse of the half turn of the last handle on the top classes. -/
theorem homAction_halfTurn_inv_top :
    homAction (n + 1) ((halfTurn (n + 1) n)⁻¹ : wordStabilizer (n + 1)) (topA n) = -topB n ∧
      homAction (n + 1) ((halfTurn (n + 1) n)⁻¹ : wordStabilizer (n + 1)) (topB n) =
        topA n := by
  obtain ⟨hA, hB⟩ := halfTurn_apply (g := n + 1) (Nat.lt_succ_self n)
  have eA : homAction (n + 1) (halfTurn (n + 1) n : MulAut (HandleFree (n + 1))) (topA n) =
      topB n := by
    rw [topA_eq_expo, topB_eq_expo, homAction_expo, hA, Surface.Johnson.expo_mul,
      Surface.Johnson.expo_mul, Surface.Johnson.expo_inv]
    abel
  have eB : homAction (n + 1) (halfTurn (n + 1) n : MulAut (HandleFree (n + 1))) (topB n) =
      -topA n := by
    rw [topA_eq_expo, topB_eq_expo, homAction_expo, hB, Surface.Johnson.expo_inv]
  rw [InvMemClass.coe_inv, map_inv]
  constructor
  · refine (LinearEquiv.symm_apply_eq _).2 ?_
    rw [map_neg, eB, neg_neg]
  · refine (LinearEquiv.symm_apply_eq _).2 ?_
    rw [eA]

variable {m : ℕ}

/-- The twist between the last two handles on the top classes and on the class `a` before. -/
theorem homAction_levelD_top :
    homAction (m + 2) (levelD (m + 2) m : MulAut (HandleFree (m + 2))) (topA (m + 1)) =
        topA (m + 1) ∧
      homAction (m + 2) (levelD (m + 2) m : MulAut (HandleFree (m + 2)))
          (inclVec (lower (m + 1)) (topA m)) = inclVec (lower (m + 1)) (topA m) ∧
      homAction (m + 2) (levelD (m + 2) m : MulAut (HandleFree (m + 2))) (topB (m + 1)) =
        topB (m + 1) - (topA (m + 1) - inclVec (lower (m + 1)) (topA m)) := by
  have h0 : m < m + 2 := by omega
  have h1 : m + 1 < m + 2 := by omega
  have hne : m + 1 ≠ m := by omega
  have hl : inclVec (lower (m + 1)) (topA m) = expo (handleA (m + 2) m) := by
    rw [Unimodular.inclVec_single, expo_handleA h0]
    rfl
  -- the factors on exponents
  have eB : ∀ (j i : ℕ) (hj : j < m + 2) (hi : i < m + 2),
      homAction (m + 2) (levelB (m + 2) j : MulAut (HandleFree (m + 2)))
          (expo (handleA (m + 2) i)) =
        (if i = j then expo (handleA (m + 2) i) + expo (handleB (m + 2) i)
          else expo (handleA (m + 2) i)) ∧
      homAction (m + 2) (levelB (m + 2) j : MulAut (HandleFree (m + 2)))
          (expo (handleB (m + 2) i)) = expo (handleB (m + 2) i) := by
    intro j i hj hi
    rw [homAction_expo, homAction_expo, (levelB_apply hj hi).1, (levelB_apply hj hi).2]
    refine ⟨?_, rfl⟩
    split_ifs with h
    · rw [h, Surface.Johnson.expo_mul]
    · rfl
  have eC : ∀ (i : ℕ) (hi : i < m + 2),
      homAction (m + 2) (levelC (m + 2) m : MulAut (HandleFree (m + 2)))
          (expo (handleA (m + 2) i)) =
        (if i = m then expo (handleA (m + 2) i) - expo (gapWord (m + 2) m)
          else if i = m + 1 then expo (gapWord (m + 2) m) + expo (handleA (m + 2) i)
          else expo (handleA (m + 2) i)) ∧
      homAction (m + 2) (levelC (m + 2) m : MulAut (HandleFree (m + 2)))
          (expo (handleB (m + 2) i)) =
        (if i = m then expo (gapWord (m + 2) m) + expo (handleB (m + 2) i)
          else if i = m + 1 then expo (handleB (m + 2) i) - expo (gapWord (m + 2) m)
          else expo (handleB (m + 2) i)) := by
    intro i hi
    rw [homAction_expo, homAction_expo, (levelC_apply h1 hi).1, (levelC_apply h1 hi).2]
    constructor <;> split_ifs with h h' <;>
      first
      | (rw [h, Surface.Johnson.expo_mul, Surface.Johnson.expo_inv, sub_eq_add_neg])
      | (rw [h, Surface.Johnson.expo_mul])
      | (rw [h', Surface.Johnson.expo_mul, Surface.Johnson.expo_inv, sub_eq_add_neg])
      | (rw [h', Surface.Johnson.expo_mul])
      | rfl
  have eu : expo (gapWord (m + 2) m) = -expo (handleA (m + 2) m) - expo (handleB (m + 2) m) +
      expo (handleA (m + 2) (m + 1)) + expo (handleB (m + 2) (m + 1)) := by
    simp only [gapWord, Surface.Johnson.expo_mul, Surface.Johnson.expo_inv]
    abel
  set β := homAction (m + 2) (levelB (m + 2) m : MulAut (HandleFree (m + 2))) *
    homAction (m + 2) (levelB (m + 2) (m + 1) : MulAut (HandleFree (m + 2)))
  have hD : ∀ x y, homAction (m + 2) (levelC (m + 2) m : MulAut (HandleFree (m + 2))) (β x) = β y →
      homAction (m + 2) (levelD (m + 2) m : MulAut (HandleFree (m + 2))) x = y := fun x y h => by
    simp only [levelD, Subgroup.coe_mul, InvMemClass.coe_inv, map_mul, map_inv]
    exact (LinearEquiv.symm_apply_eq _).2 h
  rw [hl, topA_eq_expo, topB_eq_expo]
  refine ⟨hD _ _ ?_, hD _ _ ?_, hD _ _ ?_⟩ <;>
    simp only [β, LinearEquiv.mul_apply, map_add, map_sub, eB _ _ h0 h0, eB _ _ h0 h1,
      eB _ _ h1 h0, eB _ _ h1 h1, eC _ h0, eC _ h1, hne, hne.symm, if_true, if_false, eu] <;>
    abel

/-- The push on the top classes. -/
theorem homAction_push_top :
    homAction (m + 2) (push (m + 2) m : MulAut (HandleFree (m + 2))) (topA (m + 1)) =
        topA (m + 1) ∧
      homAction (m + 2) (push (m + 2) m : MulAut (HandleFree (m + 2))) (topB (m + 1)) =
        topB (m + 1) + inclVec (lower (m + 1)) (topA m) := by
  obtain ⟨hDA, hDl, hDB⟩ := homAction_levelD_top (m := m)
  obtain ⟨hAA, hAB⟩ := homAction_levelA_top (n := m + 1)
  have h0 : m < m + 2 := by omega
  have h1 : m + 1 < m + 2 := by omega
  have hsA : homAction (m + 2) (levelA (m + 2) m : MulAut (HandleFree (m + 2))) (topA (m + 1)) =
      topA (m + 1) := by
    rw [topA_eq_expo, homAction_expo, (levelA_apply h0 h1).1]
  have hsB : homAction (m + 2) (levelA (m + 2) m : MulAut (HandleFree (m + 2))) (topB (m + 1)) =
      topB (m + 1) := by
    rw [topB_eq_expo, homAction_expo, (levelA_apply h0 h1).2,
      if_neg (show m + 1 ≠ m by omega)]
  set S := homAction (m + 2) (levelA (m + 2) m : MulAut (HandleFree (m + 2)))
  set T := homAction (m + 2) (levelA (m + 2) (m + 1) : MulAut (HandleFree (m + 2)))
  simp only [push, Subgroup.coe_mul, InvMemClass.coe_inv, map_mul, map_inv, LinearEquiv.mul_apply]
  have hTA : T⁻¹ (topA (m + 1)) = topA (m + 1) := (LinearEquiv.symm_apply_eq _).2 hAA.symm
  have hTB : T⁻¹ (topB (m + 1)) = topB (m + 1) + topA (m + 1) :=
    (LinearEquiv.symm_apply_eq _).2 (by rw [map_add, hAB, hAA, sub_add_cancel])
  have hSA : S⁻¹ (topA (m + 1)) = topA (m + 1) := (LinearEquiv.symm_apply_eq _).2 hsA.symm
  have hSB : S⁻¹ (topB (m + 1)) = topB (m + 1) := (LinearEquiv.symm_apply_eq _).2 hsB.symm
  refine ⟨?_, ?_⟩
  · rw [hTA, hSA, hDA]
  · rw [hTB, map_add, hSA, hSB, map_add, hDA, hDB]
    abel

/-- The half turn of the last handle commutes with the first handles. -/
theorem commute_halfTurn_wordExt (γ : wordStabilizer n) :
    Commute (halfTurn (n + 1) n) (wordExt n γ) := by
  have hn : n < n + 1 := Nat.lt_succ_self n
  have hfix : ∀ w, (halfTurn (n + 1) n : MulAut (HandleFree (n + 1)))
      (incl (firstHandles (Nat.le_succ n)) w) = incl (firstHandles (Nat.le_succ n)) w := fun w => by
    suffices ((halfTurn (n + 1) n : MulAut (HandleFree (n + 1))).toMonoidHom.comp
        (incl (firstHandles (Nat.le_succ n)))) = incl (firstHandles (Nat.le_succ n)) from
      DFunLike.congr_fun this w
    refine FreeGroup.ext_hom _ _ fun x => ?_
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rcases x with i | i
    · have e : FreeGroup.of (Sum.inl i) = handleA n i := by simp [handleA]
      rw [e, (incl_firstHandles_handle _ i.isLt).1]
      exact (halfTurn_out hn (by omega) (by omega)).1
    · have e : FreeGroup.of (Sum.inr i) = handleB n i := by simp [handleB]
      rw [e, (incl_firstHandles_handle _ i.isLt).2]
      exact (halfTurn_out hn (by omega) (by omega)).2
  refine ext_handles fun i hi => ?_
  simp only [Subgroup.coe_mul, MulAut.mul_apply, coe_wordExt]
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
  · obtain ⟨ha, hb⟩ := halfTurn_out hn hi h.ne
    rw [ha, hb, ← (incl_firstHandles_handle (Nat.le_succ n) h).1,
      ← (incl_firstHandles_handle (Nat.le_succ n) h).2, Handles.ext_incl, Handles.ext_incl, hfix,
      hfix]
    exact ⟨rfl, rfl⟩
  · have hlast : ¬ (⟨i, hn⟩ : Fin (i + 1)) ∈ Set.range (firstHandles (Nat.le_succ i)) := by
      rintro ⟨j, hj⟩
      exact absurd (congrArg Fin.val hj) (by simp [firstHandles]; omega)
    have hA : Handles.ext (firstHandles (Nat.le_succ i)) (γ : MulAut (HandleFree i))
        (handleA (i + 1) i) = handleA (i + 1) i := by
      simp only [handleA, dif_pos hn]
      exact Handles.ext_of_notMem _ _ (x := Sum.inl ⟨i, hn⟩) hlast
    have hB : Handles.ext (firstHandles (Nat.le_succ i)) (γ : MulAut (HandleFree i))
        (handleB (i + 1) i) = handleB (i + 1) i := by
      simp only [handleB, dif_pos hn]
      exact Handles.ext_of_notMem _ _ (x := Sum.inr ⟨i, hn⟩) hlast
    obtain ⟨e₁, e₂⟩ := halfTurn_apply (g := i + 1) hn
    rw [hA, hB, e₁, e₂]
    simp only [map_mul, map_inv, hA, hB, and_self]

end StableMappingClass.Torelli
