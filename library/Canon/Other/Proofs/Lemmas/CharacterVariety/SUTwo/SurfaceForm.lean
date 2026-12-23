import Canon.Other.Proofs.Lemmas.CharacterVariety.SUTwo.Deformation

/-!
# Goldman's form over a free group

On cocycles of a free group, read at a representation, the form of the fundamental chain has no
kernel on the left: block by block its coefficients determine the values on the generators. A
coboundary pairs with a cocycle to the value of the cocycle on the relator. So the value on the
relator runs through `su(2)` at an irreducible representation of the surface group.
-/

noncomputable section

open Matrix
open scoped commutatorElement

namespace Canon.CharacterVariety

variable {g : ℕ}

/-- The generators `aᵢ` of the free group of a surface word. -/
def freeA (i : Fin g) : FreeGroup (Fin g × Fin 2) := FreeGroup.of (i, 0)

/-- The generators `bᵢ` of the free group of a surface word. -/
def freeB (i : Fin g) : FreeGroup (Fin g × Fin 2) := FreeGroup.of (i, 1)

theorem commutatorPrefix_free :
    commutatorPrefix (freeA (g := g)) freeB g = SurfaceWord.orientableWord g := by
  rw [commutatorPrefix, List.take_of_length_le (by simp)]
  rfl

/-- Goldman's form, block by block. -/
theorem goldmanForm_eq_sum {π : Type*} [Group π] (a b : Fin g → π)
    (ρ : π →* specialUnitaryGroup (Fin 2) ℂ) (u v : π → Matrix (Fin 2) (Fin 2) ℂ) :
    goldmanForm a b ρ u v = ∑ i, (adjointCup ρ u v (a i, b i) +
      adjointCup ρ u v (a i * b i, (a i)⁻¹) - adjointCup ρ u v (a i, (a i)⁻¹) +
      adjointCup ρ u v (a i * b i * (a i)⁻¹, (b i)⁻¹) - adjointCup ρ u v (b i, (b i)⁻¹) +
      adjointCup ρ u v (commutatorPrefix a b i, ⁅a i, b i⁆)) := by
  let F : (π × π →₀ ℤ) →+ ℝ :=
    Finsupp.liftAddHom fun q => AddMonoidHom.mk' (fun n : ℤ => (n : ℝ) * adjointCup ρ u v q)
      fun m n => by push_cast; ring
  have hF : goldmanForm a b ρ u v = F (fundamentalChain a b) := rfl
  have hs : ∀ q, F (Finsupp.single q 1) = adjointCup ρ u v q := fun q => by simp [F]
  rw [hF, fundamentalChain, map_sum]
  simp only [map_add, map_sub, hs]

theorem traceForm_zero_left (X : Matrix (Fin 2) (Fin 2) ℂ) : traceForm 0 X = 0 := by
  simp [traceForm]

theorem traceForm_zero_right (X : Matrix (Fin 2) (Fin 2) ℂ) : traceForm X 0 = 0 := by
  simp [traceForm]

theorem traceForm_neg_right (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    traceForm X (-Y) = -traceForm X Y := by
  simp [traceForm]

theorem traceForm_adjointMap_right {π : Type*} [Group π]
    {ρ : π →* specialUnitaryGroup (Fin 2) ℂ} (x : π) (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    traceForm X (adjointMap ρ x Y) = traceForm (adjointMap ρ x⁻¹ X) Y := by
  conv_rhs => rw [← traceForm_adjointMap (ρ := ρ) x, ← adjointMap_mul, mul_inv_cancel,
    adjointMap_one]

variable {σ : FreeGroup (Fin g × Fin 2) →* specialUnitaryGroup (Fin 2) ℂ}

/-- Goldman's form of the free group has no kernel on the left. -/
theorem eq_zero_of_goldmanForm_free {v : FreeGroup (Fin g × Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    (hv : IsAdjointCocycle σ v) (hsu : ∀ z, IsSUTwoMatrix (v z))
    (h : ∀ w, IsAdjointCocycle σ w → (∀ z, IsSUTwoMatrix (w z)) →
      goldmanForm freeA freeB σ v w = 0) : v = 0 := by
  classical
  let A : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ := fun p => σ (FreeGroup.of p)
  have hσ : FreeGroup.lift A = σ := FreeGroup.ext_hom _ _ fun p => by simp [A]
  -- the value at a prefix vanishes once the earlier generators do
  have hpre : ∀ k : ℕ, k ≤ g → (∀ j : Fin g, (j : ℕ) < k → v (freeA j) = 0 ∧ v (freeB j) = 0) →
      v (commutatorPrefix freeA freeB k) = 0 := by
    intro k
    induction k with
    | zero => exact fun _ _ => by simpa [commutatorPrefix] using hv.map_one
    | succ k ih =>
      intro hk hz
      obtain ⟨ha, hb⟩ := hz ⟨k, hk⟩ (Nat.lt_succ_self k)
      have e := commutatorPrefix_mul (a := freeA) (b := freeB) (⟨k, hk⟩ : Fin g)
      rw [← e, hv, ih (Nat.le_of_succ_le hk) fun j hj => hz j (Nat.lt_succ_of_lt hj),
        commutatorElement_def, hv, hv, hv, hv.map_inv, hv.map_inv, ha, hb]
      simp [adjointMap_zero]
  have hgen : ∀ k : ℕ, ∀ j : Fin g, (j : ℕ) = k → v (freeA j) = 0 ∧ v (freeB j) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rintro i rfl
      have hP := hpre i i.2.le fun j hj => ih j hj j rfl
      set C := freeA i * freeB i * (freeA i)⁻¹ with hC
      set p := v (freeA i) with hp
      set q := v (freeB i) with hq
      -- a cocycle supported on the `i`th pair of generators
      have key : ∀ p' q', IsSUTwoMatrix p' → IsSUTwoMatrix q' →
          traceForm (p - adjointMap σ C⁻¹ (v (freeA i * freeB i))) p' +
            traceForm (adjointMap σ (freeA i)⁻¹ p + q -
              adjointMap σ (C * (freeB i)⁻¹)⁻¹ (v C)) q' = 0 := by
        intro p' q' hp' hq'
        obtain ⟨w, hw, hwsu, hwgen⟩ := exists_cocycle A
          (p := fun m => if m.1 = i then ![p', q'] m.2 else 0) fun m => by
            split_ifs
            · exact (Fin.forall_fin_two (p := fun j => IsSUTwoMatrix (![p', q'] j))).2 ⟨hp',
                  hq'⟩ m.2
            · exact isSUTwoMatrix_zero
        rw [hσ] at hw
        have hwa : w (freeA i) = p' := by simp [freeA, hwgen]
        have hwb : w (freeB i) = q' := by simp [freeB, hwgen]
        have hz := h w hw hwsu
        rw [goldmanForm_eq_sum, Finset.sum_eq_single i] at hz
        · simp only [adjointCup_eq, hP, traceForm_zero_left, add_zero, hw.map_inv, hwa, hwb,
            adjointMap_neg, traceForm_neg_right, ← adjointMap_mul, mul_inv_cancel,
            adjointMap_one] at hz
          rw [traceForm_sub_left, traceForm_sub_left, traceForm_add_left,
            ← traceForm_adjointMap_right, ← traceForm_adjointMap_right,
            ← traceForm_adjointMap_right]
          rw [← hz, hC]
          ring
        · intro j _ hj
          have ha0 : w (freeA j) = 0 := by simp [freeA, hwgen, hj]
          have hb0 : w (freeB j) = 0 := by simp [freeB, hwgen, hj]
          have hK : w ⁅freeA j, freeB j⁆ = 0 := by
            rw [commutatorElement_def, hw, hw, hw, hw.map_inv, hw.map_inv, ha0, hb0]
            simp [adjointMap_zero]
          simp [adjointCup_eq, hw.map_inv, ha0, hb0, hK, adjointMap_zero, traceForm_zero_right]
        · simp
      have hα : p = adjointMap σ C⁻¹ (v (freeA i * freeB i)) := by
        have hm := (hsu (freeA i)).sub
          ((hsu (freeA i * freeB i)).adjointMap (ρ := σ) C⁻¹)
        refine sub_eq_zero.1 (hm.eq_zero_of_traceForm_self ?_)
        have := key _ 0 hm isSUTwoMatrix_zero
        rwa [traceForm_zero_right, add_zero] at this
      have hvC : v C = 0 := by
        rw [hC, hv, hv.map_inv, adjointMap_neg, ← adjointMap_mul, ← hC, ← hp, hα,
          ← adjointMap_mul, mul_inv_cancel, adjointMap_one, add_neg_cancel]
      have hβ := ((((hsu (freeA i)).adjointMap (ρ := σ) (freeA i)⁻¹).add (hsu (freeB i))).sub
        ((hsu C).adjointMap (ρ := σ) (C * (freeB i)⁻¹)⁻¹))
      have hβ0 := hβ.eq_zero_of_traceForm_self (by
        have := key 0 _ isSUTwoMatrix_zero hβ
        rwa [traceForm_zero_right, zero_add] at this)
      rw [hvC, adjointMap_zero, sub_zero, ← hp, ← hq] at hβ0
      have hab : v (freeA i * freeB i) = 0 := by
        rw [hv, ← hp, ← hq]
        have := congrArg (adjointMap σ (freeA i)) hβ0
        rwa [adjointMap_add, ← adjointMap_mul, mul_inv_cancel, adjointMap_one,
          adjointMap_zero] at this
      have hp0 : p = 0 := by rw [hα, hab, adjointMap_zero]
      refine ⟨hp0, ?_⟩
      rwa [hp0, adjointMap_zero, zero_add] at hβ0
  refine hv.ext_of_surjective (f := MonoidHom.id _) Function.surjective_id
    (by intro x y; simp [adjointMap_zero]) fun m => ?_
  obtain ⟨i, j⟩ := m
  fin_cases j
  · exact (hgen i i rfl).1
  · exact (hgen i i rfl).2

/-- A coboundary pairs with a cocycle to its value on the relator. -/
theorem goldmanForm_coboundary_free
    {w : FreeGroup (Fin g × Fin 2) → Matrix (Fin 2) (Fin 2) ℂ} (hw : IsAdjointCocycle σ w)
    (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    goldmanForm freeA freeB σ (adjointCoboundary σ Y) w =
      -traceForm Y (w (SurfaceWord.orientableWord g)) := by
  have e := sum_boundary_fundamentalChain_eq (a := freeA) (b := freeB)
    fun x => traceForm Y (w x)
  simp only [hw.map_one, traceForm_zero_right, mul_zero, zero_sub, commutatorPrefix_free] at e
  rw [← e, goldmanForm]
  refine Finsupp.sum_congr fun q _ => ?_
  rw [adjointCup_eq, adjointCoboundary, traceForm_sub_left, traceForm_adjointMap]
  simp only [hw q.1 q.2, traceForm_add_right]
  ring

end Canon.CharacterVariety

end
