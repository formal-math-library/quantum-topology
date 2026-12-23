import Canon.Lemmas.Port.CharacterVariety.GroupEquiv
import Canon.Lemmas.Port.CharacterVariety.SurfaceRelator.Reduced
import Canon.Lemmas.Port.Combinatorics.SurfaceWord.Standard

/-!
# Representation rings of surface groups

The standard relators of the closed orientable surfaces and of the closed non-orientable surfaces
of even Euler characteristic are handle words. So the representation rings of their groups are
reduced for negative Euler characteristic.
-/

open scoped MatrixGroups commutatorElement

namespace Port.CharacterVariety.Relator

open Port.SurfaceWord (orientableWord nonorientableWord)

universe u w

/-- Separating the first of `n + 1` pairs of generators. -/
def firstHandleEquiv (n : ℕ) : Fin 2 ⊕ (Fin n × Fin 2) ≃ Fin (n + 1) × Fin 2 where
  toFun := Sum.elim (fun b => (0, b)) fun x => (x.1.succ, x.2)
  invFun x := Fin.cases (Sum.inl x.2) (fun i => Sum.inr (i, x.2)) x.1
  left_inv := by rintro (b | ⟨i, b⟩) <;> simp
  right_inv := by
    rintro ⟨i, b⟩
    induction i using Fin.cases <;> simp

theorem map_firstHandleEquiv (g : ℕ) :
    FreeGroup.map (firstHandleEquiv g) (handleWord (orientableWord g)) =
      orientableWord (g + 1) := by
  simp only [handleWord, orientableWord, List.ofFn_succ, List.prod_cons, commutatorElement_def,
    map_mul, map_inv, FreeGroup.map.of, map_list_prod, List.map_ofFn]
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

end Port.CharacterVariety.Relator
