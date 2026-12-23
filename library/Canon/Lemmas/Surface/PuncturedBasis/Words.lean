/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.StandardGroup

/-!
# The free basis of the relator of a punctured surface

The group with generators `aᵢ`, `bᵢ`, `q₀, …, q_m` and the relator `q_m ⋯ q₀` times the twisted
commutators in decreasing order is free on `2 g + m` generators; the `q` become the generators
`pⱼ` and the inverse of `∏ᵢ [aᵢ, bᵢ] ∏ⱼ pⱼ`.

## Main definitions and statements

* `Surface.peripheralWord`: the words of the punctures.
* `Surface.exists_mulEquiv_free_of_relator`: the change of generators.
-/

noncomputable section

namespace Surface

/-- The words of the `m + 1` punctures of a surface of genus `g` in a free basis: the last `m`
generators and the inverse of the product of the commutators and of all of these. -/
def peripheralWord (g m : ℕ) : Fin (m + 1) → FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m) :=
  Fin.lastCases
    (FreeGroup.map Sum.inl (surfaceRelator g) *
      (List.ofFn fun j => FreeGroup.of (Sum.inr j)).prod)⁻¹
    fun j => FreeGroup.of (Sum.inr j)

/-- The word of a puncture other than the last is a generator. -/
@[simp]
theorem peripheralWord_castSucc (g m : ℕ) (j : Fin m) :
    peripheralWord g m j.castSucc = FreeGroup.of (Sum.inr j) := by
  simp [peripheralWord]

/-- The word of the last puncture. -/
theorem peripheralWord_last (g m : ℕ) :
    peripheralWord g m (Fin.last m) = (FreeGroup.map Sum.inl (surfaceRelator g) *
      (List.ofFn fun j => FreeGroup.of (Sum.inr j)).prod)⁻¹ := by
  simp [peripheralWord]

/-- The product of a list of values of a function on `Fin n` read backwards. -/
theorem reverse_map_finRange {α : Type*} {n : ℕ} (f : Fin n → α) :
    ((List.finRange n).map f).reverse = List.ofFn fun j => f j.rev := by
  rw [← List.map_reverse, List.finRange_reverse, List.map_map, List.ofFn_eq_map]
  rfl

/-- **The change of generators.** -/
theorem exists_mulEquiv_free_of_relator (g m : ℕ) :
    ∃ h : PresentedGroup {((List.finRange (m + 1)).map fun j =>
          (FreeGroup.of (Sum.inr j) : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin (m + 1)))).reverse.prod *
        FreeGroup.map Sum.inl ((List.finRange g).map (twistedCommutator g)).reverse.prod} ≃*
        FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m),
      ∀ k : Fin (m + 1), h (PresentedGroup.of (Sum.inr k.rev)) = peripheralWord g m k := by
  set T := ((List.finRange g).map (twistedCommutator g)).reverse.prod with hT
  set W := ((List.finRange (m + 1)).map fun j =>
    (FreeGroup.of (Sum.inr j) : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin (m + 1)))).reverse.prod *
      FreeGroup.map Sum.inl T with hW
  let θ : FreeGroup (Fin g ⊕ Fin g) ≃* FreeGroup (Fin g ⊕ Fin g) :=
    (FreeGroup.freeGroupCongr ((Fin.revPerm).sumCongr Fin.revPerm)).trans (invertRight g)
  have hθ : θ T = surfaceRelator g := by
    rw [← invertRight_prod_twistedCommutator g, hT]
    show invertRight g (FreeGroup.freeGroupCongr _ _) = _
    refine congrArg (invertRight g) ?_
    rw [map_list_prod, List.map_reverse, List.map_map]
    refine congrArg List.prod (congrArg List.reverse (List.map_congr_left fun i _ => ?_))
    simp [twistedCommutator]
  let f : (Fin g ⊕ Fin g) ⊕ Fin (m + 1) → FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m) :=
    Sum.elim (fun x => FreeGroup.map Sum.inl (θ (FreeGroup.of x)))
      fun k => peripheralWord g m k.rev
  have hfl : ∀ y, FreeGroup.lift f (FreeGroup.map Sum.inl y) = FreeGroup.map Sum.inl (θ y) :=
    fun y => DFunLike.congr_fun (show (FreeGroup.lift f).comp (FreeGroup.map Sum.inl) =
      (FreeGroup.map Sum.inl).comp θ.toMonoidHom by ext x; simp [f]) y
  have hrel : ∀ r ∈ ({W} : Set _), FreeGroup.lift f r = 1 := by
    rintro r rfl
    rw [hW, map_mul, hfl, hθ, map_list_prod, reverse_map_finRange, List.map_ofFn,
      List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    simp [f, peripheralWord_last]
  let F := PresentedGroup.toGroup hrel
  have hF : ∀ y, F (PresentedGroup.mk {W} y) = FreeGroup.lift f y := fun y => rfl
  let G : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m) →* PresentedGroup {W} :=
    FreeGroup.lift (Sum.elim
      (fun x => PresentedGroup.mk {W} (FreeGroup.map Sum.inl (θ.symm (FreeGroup.of x))))
      fun j => PresentedGroup.of (Sum.inr j.castSucc.rev))
  have hGl : ∀ y, G (FreeGroup.map Sum.inl y) =
      PresentedGroup.mk {W} (FreeGroup.map Sum.inl (θ.symm y)) :=
    fun y => DFunLike.congr_fun (show G.comp (FreeGroup.map Sum.inl) =
      ((PresentedGroup.mk {W}).comp (FreeGroup.map Sum.inl)).comp θ.symm.toMonoidHom by
        ext x; simp [G]) y
  have hone : PresentedGroup.mk {W} W = 1 :=
    PresentedGroup.one_of_mem (Set.mem_singleton W)
  refine ⟨MonoidHom.toMulEquiv F G ?_ ?_, fun k => ?_⟩
  · refine PresentedGroup.ext fun y => ?_
    rcases y with x | k
    · simp [f, hGl, PresentedGroup.of, hF]
    · rw [MonoidHom.comp_apply, PresentedGroup.toGroup.of, MonoidHom.id_apply]
      show G (peripheralWord g m k.rev) = _
      obtain ⟨k, rfl⟩ := Fin.revPerm.surjective k
      rw [Fin.revPerm_apply, Fin.rev_rev]
      induction k using Fin.lastCases with
      | cast j => simp [G]
      | last =>
        rw [peripheralWord_last, map_inv, map_mul, hGl, ← hθ, MulEquiv.symm_apply_apply]
        have h : PresentedGroup.mk {W} ((List.ofFn fun j : Fin (m + 1) =>
            (FreeGroup.of (Sum.inr j.rev) : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin (m + 1)))).prod *
            FreeGroup.map Sum.inl T) = 1 := by
          refine (congrArg (PresentedGroup.mk {W}) ?_).trans hone
          rw [hW, reverse_map_finRange]
        rw [map_mul, map_list_prod (PresentedGroup.mk {W}), List.map_ofFn, List.ofFn_succ',
          List.concat_eq_append, List.prod_append, List.prod_singleton] at h
        rw [map_list_prod G, List.map_ofFn, inv_eq_iff_mul_eq_one, mul_assoc]
        simp only [Function.comp_def, G, FreeGroup.lift_apply_of, Sum.elim_inr]
        exact mul_eq_one_comm.1 h
  · ext y
    rcases y with x | j
    · simp [G, hF, hfl]
    · simp [G, F, f]
  · simp [F, f]

end Surface
