import Canon.Lemmas.MainEquivalence.Groups.BlockMatrix

/-!
# Vectors of two blocks with sum zero

## Main results

* `MainEquivalence.exists_blockSwap_blockSum`: the exchange and the sum of the two blocks.
-/

namespace MainEquivalence

/-- Maps into the image of an injective map. -/
theorem exists_comp_eq_of_mem_range {X Y V : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup V] {x : X →ₗ[ℤ] V} (hx : Function.Injective x) (h : Y →ₗ[ℤ] V)
    (hh : ∀ y, h y ∈ LinearMap.range x) : ∃ f : Y →+ X, ∀ y, x (f y) = h y :=
  ⟨((LinearEquiv.ofInjective x hx).symm.toLinearMap ∘ₗ h.codRestrict _ hh).toAddMonoidHom,
    fun _ ↦ congrArg Subtype.val ((LinearEquiv.ofInjective x hx).apply_symm_apply _)⟩

variable {m : ℕ} {X X' : Type*} [AddCommGroup X] [AddCommGroup X'] {x : X →ₗ[ℤ] Fin (m + 1) → ℤ}
  {x' : X' →ₗ[ℤ] Fin (2 * m + 1 + 1) → ℤ}

/-- **The exchange `σ` and the sum `ν` of two blocks**, on the vectors with sum zero. On vectors
that are constant on the blocks `σ` is the sign and `ν` is zero. -/
theorem exists_blockSwap_blockSum (hx : Function.Injective x)
    (hxr : ∀ v, v ∈ LinearMap.range x ↔ ∑ i, v i = 0) (hx' : Function.Injective x')
    (hxr' : ∀ v, v ∈ LinearMap.range x' ↔ ∑ i, v i = 0) :
    ∃ (σ : X' →+ X') (ν : X' →+ X), (∀ y i, x' (σ y) i = x' y (blockSwap m i)) ∧
      (∀ y i, x (ν y) i = x' y (blockEquiv m (0, i)) + x' y (blockEquiv m (1, i))) ∧
      ν.comp σ = ν ∧ ∀ y, (∀ a (i : Fin m),
        x' y (blockRoot a i).castSucc = x' y (blockRoot a i).succ) → σ y = -y ∧ ν y = 0 := by
  have h0 (y) : ∑ i, (x' y (blockEquiv m (0, i)) + x' y (blockEquiv m (1, i))) = 0 := by
    have h := (hxr' _).1 ⟨y, rfl⟩
    rwa [← Equiv.sum_comp (blockEquiv m), Fintype.sum_prod_type, Fin.sum_univ_two,
      ← Finset.sum_add_distrib] at h
  obtain ⟨σ, hσ⟩ := exists_comp_eq_of_mem_range hx' (LinearMap.funLeft ℤ ℤ (blockSwap m) ∘ₗ x')
    fun y ↦ (hxr' _).2 ((Equiv.sum_comp (blockSwap m) (x' y)).trans ((hxr' _).1 ⟨y, rfl⟩))
  replace hσ (y i) : x' (σ y) i = x' y (blockSwap m i) := congrFun (hσ y) i
  obtain ⟨ν, hν⟩ := exists_comp_eq_of_mem_range hx
    ((LinearMap.funLeft ℤ ℤ (fun i ↦ blockEquiv m (0, i)) +
      LinearMap.funLeft ℤ ℤ fun i ↦ blockEquiv m (1, i)) ∘ₗ x') fun y ↦ (hxr _).2 (h0 y)
  replace hν (y i) : x (ν y) i = x' y (blockEquiv m (0, i)) + x' y (blockEquiv m (1, i)) :=
    congrFun (hν y) i
  refine ⟨σ, ν, hσ, hν, AddMonoidHom.ext fun y ↦ hx (funext fun i ↦ ?_), fun y hy ↦ ?_⟩
  · rw [AddMonoidHom.comp_apply, hν, hσ, hσ, hν, blockSwap_apply, blockSwap_apply, add_comm]
    rfl
  have hc (a i) : x' y (blockEquiv m (a, i)) = x' y (blockEquiv m (a, 0)) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => rw [← ih, ← succ_blockRoot, ← hy, castSucc_blockRoot]
  have hs : x' y (blockEquiv m (0, 0)) + x' y (blockEquiv m (1, 0)) = 0 := by
    have h := h0 y
    simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h
    exact (smul_eq_zero.1 h).resolve_left (by omega)
  refine ⟨hx' (funext fun p ↦ ?_), hx (funext fun p ↦ ?_)⟩
  · obtain ⟨⟨a, i⟩, rfl⟩ := (blockEquiv m).surjective p
    rw [hσ, blockSwap_apply, map_neg, Pi.neg_apply, hc (Equiv.swap 0 1 a), hc a,
      eq_neg_iff_add_eq_zero]
    fin_cases a
    exacts [(add_comm _ _).trans hs, hs]
  · rw [hν, hc, hc 1, hs, map_zero, Pi.zero_apply]

end MainEquivalence
