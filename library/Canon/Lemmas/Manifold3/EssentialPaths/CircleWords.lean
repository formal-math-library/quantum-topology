/-
The words of the boundary circles of a surface are malnormal.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Horizontal.Base
import Canon.Lemmas.Surface.PuncturedBasis.Words

/-!
# The words of the boundary circles

The fundamental group of a compact orientable surface of genus `g` with `m + 1` boundary circles
is free, and the circles are the words `Surface.peripheralWord g m k` of a free basis.  Unless the
surface is a disc or an annulus, a power of one of these words is conjugate to a power of another
only if the two words are the same, and then the conjugating element is a power of that word.

## Main results

* `Surface.eq_and_mem_of_conj_peripheralWord`
-/

open NormalSurfaces.SeifertClass LowDimensionalTopology.Fibred

namespace Surface

variable {g m : ℕ}

/-- The handles of the base as handles of the surface. -/
private def genWord (g m : ℕ) : Gen true g (0 + (m + 1)) → FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m)
  | Sum.inl i => peripheralWord g m (i.cast (zero_add _))
  | Sum.inr (j, false) => FreeGroup.of (Sum.inl (Sum.inl j))
  | Sum.inr (j, true) => FreeGroup.of (Sum.inl (Sum.inr j))

private theorem lift_baseWord {G : Type*} [Group G] (f : Gen true g (0 + (m + 1)) → G) :
    FreeGroup.lift f (baseWord true g (0 + (m + 1))) =
      (List.ofFn fun j : Fin m => f (Sum.inl (Fin.natAdd 0 j.castSucc))).prod *
        f (Sum.inl (Fin.natAdd 0 (Fin.last m))) *
      (List.ofFn fun j : Fin g => f (Sum.inr (j, false)) * f (Sum.inr (j, true)) *
        (f (Sum.inr (j, false)))⁻¹ * (f (Sum.inr (j, true)))⁻¹).prod := by
  have hcast : ∀ i : Fin (m + 1), Fin.cast (zero_add (m + 1)).symm i = Fin.natAdd 0 i :=
    fun i => Fin.ext (by simp)
  rw [baseWord_eq, surfaceWord_eq, map_mul, map_list_prod, map_list_prod, List.map_ofFn,
    List.map_ofFn, List.ofFn_congr (zero_add (m + 1)), List.ofFn_succ', List.concat_eq_append,
    List.prod_append, List.prod_singleton]
  simp only [hcast, Function.comp_apply, coneGen, FreeGroup.lift_apply_of]
  congr 1
  refine congrArg _ (congrArg _ (funext fun j => ?_))
  simp [handleWord]

private theorem map_inl_surfaceRelator :
    FreeGroup.map Sum.inl (surfaceRelator g) =
      (List.ofFn fun j : Fin g => (FreeGroup.of (Sum.inl (Sum.inl j)) :
          FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m)) * FreeGroup.of (Sum.inl (Sum.inr j)) *
        (FreeGroup.of (Sum.inl (Sum.inl j)))⁻¹ * (FreeGroup.of (Sum.inl (Sum.inr j)))⁻¹).prod := by
  simp [surfaceRelator, map_list_prod, List.map_ofFn, Function.comp_def]

/-- **The words of the boundary circles are malnormal**, unless the surface is a disc or an
annulus. -/
theorem eq_and_mem_of_conj_peripheralWord (hgm : g ≠ 0 ∨ 1 < m) {j k : Fin (m + 1)}
    {w : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m)} {p q : ℤ} (hp : p ≠ 0)
    (h : w * peripheralWord g m j ^ p * w⁻¹ = peripheralWord g m k ^ q) :
    j = k ∧ w ∈ Subgroup.zpowers (peripheralWord g m j) := by
  have hL : LowDimensionalTopology.SeifertBordered.IsLarge true g (m + 1) (Fin.elim0 : Fin 0 → ℕ) :=
    { bordered := by omega
      two_le := fun i => i.elim0
      crosscap := fun h => nomatch h
      projective := fun h => nomatch h
      sphere := fun _ hg => by omega
      notTwoTwo := fun _ _ _ hr => by omega }
  let φ : HorizontalBase true g (m + 1) →* FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m) :=
    PresentedGroup.toGroup (f := genWord g m) (by
      rintro W (rfl | ⟨i, rfl⟩)
      · have e : ∀ k : Fin (m + 1), genWord g m (Sum.inl (Fin.natAdd 0 k)) = peripheralWord g m k :=
          fun k => congrArg (peripheralWord g m) (Fin.ext (by simp))
        rw [lift_baseWord]
        simp only [e, peripheralWord_castSucc, peripheralWord_last, map_inl_surfaceRelator,
          mul_inv_rev, mul_inv_cancel_left]
        exact inv_mul_cancel _
      · simp [coneWord])
  let ψ : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m) →* HorizontalBase true g (m + 1) :=
    FreeGroup.lift (Sum.elim (Sum.elim (fun j => PresentedGroup.of (Sum.inr (j, false)))
      fun j => PresentedGroup.of (Sum.inr (j, true))) fun j => basePeriph j.castSucc)
  have hψ : ∀ k, ψ (peripheralWord g m k) = basePeriph k := fun k => by
    induction k using Fin.lastCases with
    | cast j => simp [ψ]
    | last =>
      have h1 := (DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift PresentedGroup.of)
        (PresentedGroup.mk (orbifoldRels true g fun _ : Fin (0 + (m + 1)) => 0))
        fun _ => FreeGroup.lift_apply_of) _).trans (PresentedGroup.one_of_mem
          (Set.mem_insert (baseWord true g (0 + (m + 1))) _))
      rw [lift_baseWord, mul_eq_one_iff_eq_inv, ← eq_inv_mul_iff_mul_eq] at h1
      refine Eq.trans ?_ h1.symm
      simp only [peripheralWord_last, map_inl_surfaceRelator, map_inv, map_mul, map_list_prod,
        List.map_ofFn, mul_inv_rev]
      congr 3
  have hφ : ∀ k, φ (basePeriph k) = peripheralWord g m k := fun k =>
    (PresentedGroup.toGroup.of _).trans (congrArg (peripheralWord g m) (Fin.ext (by simp)))
  have hφψ : ∀ u, φ (ψ u) = u := fun u => by
    refine DFunLike.congr_fun (FreeGroup.ext_hom (φ.comp ψ) (MonoidHom.id _) fun a => ?_) u
    rcases a with (a | a) | a
    · simp only [ψ, MonoidHom.comp_apply, FreeGroup.lift_apply_of, Sum.elim_inl, MonoidHom.id_apply]
      exact PresentedGroup.toGroup.of _
    · simp only [ψ, MonoidHom.comp_apply, FreeGroup.lift_apply_of, Sum.elim_inl, Sum.elim_inr,
        MonoidHom.id_apply]
      exact PresentedGroup.toGroup.of _
    · simp only [ψ, MonoidHom.comp_apply, FreeGroup.lift_apply_of, Sum.elim_inr,
        MonoidHom.id_apply, hφ, peripheralWord_castSucc]
  have h' := congrArg ψ h
  simp only [map_mul, map_inv, map_zpow, hψ] at h'
  obtain ⟨hjk, n, hn⟩ := eq_and_mem_of_conj_basePeriph hL hp h'
  exact ⟨hjk, n, by rw [← hφψ w, ← hn, map_zpow, hφ]⟩

end Surface
