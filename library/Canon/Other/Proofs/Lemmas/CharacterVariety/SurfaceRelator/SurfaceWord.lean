import Canon.Other.Proofs.Lemmas.CharacterVariety.GroupEquiv
import Canon.Other.Proofs.Lemmas.CharacterVariety.SurfaceRelator.Reduced
import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.Standard

/-!
# Representation rings of surface groups

The standard relators of the closed orientable surfaces and of the closed non-orientable surfaces
of even Euler characteristic are handle words. So the representation rings of their groups are
reduced for negative Euler characteristic.
-/

open scoped MatrixGroups commutatorElement

namespace Canon.CharacterVariety.Relator

open Canon.SurfaceWord (orientableWord nonorientableWord)

universe u w

/-- Separating the first of `n + 1` pairs of generators. -/
def firstHandleEquiv (n : ℕ) : Fin 2 ⊕ (Fin n × Fin 2) ≃ Fin (n + 1) × Fin 2 where
  toFun := Sum.elim (fun b => (0, b)) fun x => (x.1.succ, x.2)
  invFun x := Fin.cases (Sum.inl x.2) (fun i => Sum.inr (i, x.2)) x.1
  left_inv := by rintro (b | ⟨i, b⟩) <;> simp
  right_inv := by
    rintro ⟨i, b⟩
    induction i using Fin.cases <;> simp

/-- Separating the first pair, beside the two generators of a Klein bottle. -/
def firstHandleSumEquiv (m : ℕ) :
    Fin 2 ⊕ ((Fin m × Fin 2) ⊕ Fin 2) ≃ (Fin (m + 1) × Fin 2) ⊕ Fin 2 :=
  (Equiv.sumAssoc _ _ _).symm.trans ((firstHandleEquiv m).sumCongr (Equiv.refl _))

theorem map_firstHandleEquiv (g : ℕ) :
    FreeGroup.map (firstHandleEquiv g) (handleWord (orientableWord g)) =
      orientableWord (g + 1) := by
  simp only [handleWord, orientableWord, List.ofFn_succ, List.prod_cons, commutatorElement_def,
    map_mul, map_inv, FreeGroup.map.of, map_list_prod, List.map_ofFn]
  rfl

theorem map_firstHandleSumEquiv (m : ℕ) :
    FreeGroup.map (firstHandleSumEquiv m) (handleWord (nonorientableWord m)) =
      nonorientableWord (m + 1) := by
  have h : FreeGroup.map (Sum.inl (β := Fin 2)) (orientableWord (m + 1)) =
      FreeGroup.map Sum.inl (FreeGroup.map (firstHandleEquiv m) (handleWord (orientableWord m))) :=
    (congrArg _ (map_firstHandleEquiv m)).symm
  simp only [nonorientableWord, h, handleWord, map_mul, map_inv, FreeGroup.map.of,
    FreeGroup.map.comp, mul_assoc]
  rfl

variable {k : Type w} [Field k] {σ σ' : Type u}

theorem lift_map (e : σ → σ') {G : Type*} [Group G] (ρ : σ' → G) (r : FreeGroup σ) :
    FreeGroup.lift ρ (FreeGroup.map e r) = FreeGroup.lift (fun x => ρ (e x)) r :=
  DFunLike.congr_fun (FreeGroup.ext_hom ((FreeGroup.lift ρ).comp (FreeGroup.map e))
    (FreeGroup.lift fun x => ρ (e x)) fun x => by simp) r

theorem HasParameterBound.map (e : σ ≃ σ') {r : FreeGroup σ} {N : ℕ}
    (h : HasParameterBound k r N) : HasParameterBound k (FreeGroup.map e r) N := by
  intro K _ _ ρ hρ
  rw [lift_map] at hρ
  obtain ⟨S, hS, hS'⟩ := h (fun x => ρ (e x)) hρ
  exact ⟨S, hS, fun i => by simpa using hS' (e.symm i)⟩

theorem HasParameterBound.mono {r : FreeGroup σ} {M N : ℕ} (h : HasParameterBound k r M)
    (hMN : M ≤ N) : HasParameterBound k r N := fun _ _ _ ρ hρ =>
  let ⟨S, hS, hS'⟩ := h ρ hρ
  ⟨S, hS.trans hMN, hS'⟩

/-- No generator, no parameter. -/
theorem hasParameterBound_of_isEmpty [IsEmpty σ] (r : FreeGroup σ) : HasParameterBound k r 0 :=
  fun _ _ _ _ _ => ⟨∅, by simp, isEmptyElim⟩

/-- The solutions of a product of `g` commutators have at most `max 4 (6 g - 3)` parameters. -/
theorem hasParameterBound_orientableWord :
    ∀ g : ℕ, HasParameterBound k (orientableWord g) (max 4 (6 * g - 3))
  | 0 => (hasParameterBound_of_isEmpty _).mono zero_le
  | 1 => by
    have h := ((hasParameterBound_of_isEmpty (k := k) (orientableWord 0)).handleWord).map
      (firstHandleEquiv 0)
    rw [map_firstHandleEquiv] at h
    exact h.mono (by simp)
  | g + 2 => by
    have h := (hasParameterBound_orientableWord (g + 1)).handleWord.map (firstHandleEquiv (g + 1))
    rw [map_firstHandleEquiv] at h
    refine h.mono ?_
    simp only [Fintype.card_prod, Fintype.card_fin]
    omega

/-- The relator of the Klein bottle has four parameters. -/
theorem hasParameterBound_nonorientableWord_zero :
    HasParameterBound k (nonorientableWord 0) 4 := by
  intro K _ _ ρ h
  classical
  simp only [nonorientableWord, orientableWord, List.ofFn_zero, List.prod_nil, map_one, one_mul,
    map_mul, map_inv, FreeGroup.lift_apply_of] at h
  obtain ⟨S, -, h2, h3, h4⟩ := exists_entriesIn_of_conj (k := k) (∅ : Finset K) (ρ (Sum.inr 0))
    (ρ (Sum.inr 1)) (·⁻¹) (fun _ hA => hA.inv) (by
      calc ρ (Sum.inr 0) * ρ (Sum.inr 1)
          = (ρ (Sum.inr 0) * ρ (Sum.inr 1) * (ρ (Sum.inr 0))⁻¹ * ρ (Sum.inr 1)) *
              ((ρ (Sum.inr 1))⁻¹ * ρ (Sum.inr 0)) := by group
        _ = (ρ (Sum.inr 1))⁻¹ * ρ (Sum.inr 0) := by rw [h, one_mul])
  refine ⟨S, by simpa using h2, ?_⟩
  rintro (⟨i, -⟩ | i)
  · exact i.elim0
  · fin_cases i
    exacts [h3, h4]

/-- The solutions of the relator of a non-orientable surface have at most `max 4 (6 m + 3)`
parameters. -/
theorem hasParameterBound_nonorientableWord :
    ∀ m : ℕ, HasParameterBound k (nonorientableWord m) (max 4 (6 * m + 3))
  | 0 => hasParameterBound_nonorientableWord_zero.mono (le_max_left _ _)
  | m + 1 => by
    have h : HasParameterBound k (nonorientableWord m) (6 * m + 4) :=
      (hasParameterBound_nonorientableWord m).mono (by omega)
    have h' := h.handleWord.map (firstHandleSumEquiv m)
    rw [map_firstHandleSumEquiv] at h'
    refine h'.mono ?_
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    omega

/-- Relabelling the generators of a handle word keeps the representation ring reduced. -/
theorem isReduced_representationRing_map {τ : Type u} [Fintype τ] {s : FreeGroup τ} {N : ℕ}
    (hs : HasParameterBound ℂ s N) (hN : N + 4 < 3 * Fintype.card τ + 3)
    (e : Fin 2 ⊕ τ ≃ σ') :
    IsReduced (representationRing (PresentedGroup {FreeGroup.map e (handleWord s)})) := by
  have := isReduced_representationRing_handle hs hN
  refine isReduced_representationRing_of_mulEquiv
    ((PresentedGroup.equivPresentedGroup {handleWord s} e).trans
      (QuotientGroup.quotientMulEquivOfEq ?_))
  rw [Set.image_singleton]
  rfl

/-- The representation ring of the group of a closed orientable surface of genus at least two is
reduced. -/
theorem isReduced_representationRing_orientableWord {g : ℕ} (hg : 2 ≤ g) :
    IsReduced (representationRing (PresentedGroup {orientableWord g})) := by
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  rw [← map_firstHandleEquiv]
  exact isReduced_representationRing_map (hasParameterBound_orientableWord k)
    (by simp only [Fintype.card_prod, Fintype.card_fin]; omega) _

/-- The representation ring of the group of a closed non-orientable surface of even negative
Euler characteristic is reduced. -/
theorem isReduced_representationRing_nonorientableWord {m : ℕ} (hm : 1 ≤ m) :
    IsReduced (representationRing (PresentedGroup {nonorientableWord m})) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [← map_firstHandleSumEquiv]
  exact isReduced_representationRing_map (hasParameterBound_nonorientableWord k)
    (by simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; omega) _

/-- The character ring of the group of a closed orientable surface of genus at least two is
reduced. -/
theorem isReduced_characterRing_orientableWord {g : ℕ} (hg : 2 ≤ g) :
    IsReduced (characterRing (PresentedGroup {orientableWord g})) := by
  have := isReduced_representationRing_orientableWord hg
  exact isReduced_of_injective (characterRing _).val Subtype.val_injective

/-- The character ring of the group of a closed non-orientable surface of even negative Euler
characteristic is reduced. -/
theorem isReduced_characterRing_nonorientableWord {m : ℕ} (hm : 1 ≤ m) :
    IsReduced (characterRing (PresentedGroup {nonorientableWord m})) := by
  have := isReduced_representationRing_nonorientableWord hm
  exact isReduced_of_injective (characterRing _).val Subtype.val_injective

end Canon.CharacterVariety.Relator
