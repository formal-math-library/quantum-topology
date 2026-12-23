/-
A bounded integral solution of linear equations outside a given subspace.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.ShortBasis

/-!
# Bounded solutions outside a subspace

If homogeneous equations with small integral coefficients have a rational solution outside a
subspace, then they have an integral one there with entries bounded by Cramer's rule: a solution of
least support outside the subspace is, up to a factor, fixed by the equations and the unit vectors
off its support.

## Main results

* `LowDimensionalTopology.Tower.exists_bounded_solution`.
-/

open Finset

namespace LowDimensionalTopology.Tower

variable {κ : Type*} {N K : ℕ}

/-- A solution of least support outside a subspace. -/
theorem exists_least_support (A : κ → Fin N → ℤ) (U : Submodule ℚ (Fin N → ℚ))
    (h : ∃ v : Fin N → ℚ, (∀ r, ∑ k, (A r k : ℚ) * v k = 0) ∧ v ∉ U) :
    ∃ v : Fin N → ℚ, (∀ r, ∑ k, (A r k : ℚ) * v k = 0) ∧ v ∉ U ∧
      ∀ u : Fin N → ℚ, (∀ r, ∑ k, (A r k : ℚ) * u k = 0) → (∀ k, v k = 0 → u k = 0) →
        ∃ c : ℚ, u = c • v := by
  classical
  let supp (v : Fin N → ℚ) : ℕ := (univ.filter fun k => v k ≠ 0).card
  have hex : ∃ n, ∃ v : Fin N → ℚ, (∀ r, ∑ k, (A r k : ℚ) * v k = 0) ∧ v ∉ U ∧ supp v = n :=
    let ⟨v, hv, hvU⟩ := h; ⟨_, v, hv, hvU, rfl⟩
  obtain ⟨v, hv, hvU, hcard⟩ := Nat.find_spec hex
  refine ⟨v, hv, hvU, fun u hu hsub => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h0
    exact hvU ((funext h0 : v = 0) ▸ U.zero_mem)
  have hmem : ∀ w : Fin N → ℚ, (∀ r, ∑ k, (A r k : ℚ) * w k = 0) → (∀ k, v k = 0 → w k = 0) →
      ∀ j, v j ≠ 0 → w j = 0 → w ∈ U := fun w hw hwsub j hj hwj => by
    by_contra hwU
    refine (Nat.find_min hex (m := supp w) ?_) ⟨w, hw, hwU, rfl⟩
    rw [← hcard]
    refine card_lt_card ((ssubset_iff_of_subset fun k hk => ?_).2 ⟨j, by simpa, by simpa⟩)
    simp only [mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact fun h => hk (hwsub k h)
  have hlin : ∀ a b : ℚ, ∀ r, ∑ k, (A r k : ℚ) * (a • u + b • v) k = 0 := fun a b r => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib,
      mul_left_comm _ a, mul_left_comm _ b, ← mul_sum, hu r, hv r, mul_zero, add_zero]
  refine ⟨u i / v i, by_contra fun hne => ?_⟩
  set z : Fin N → ℚ := (1 : ℚ) • u + (-(u i / v i)) • v with hz
  have hzi : z i = 0 := by simp [hz, div_mul_cancel₀ _ hi]
  have hzsub : ∀ k, v k = 0 → z k = 0 := fun k hk => by simp [hz, hsub k hk, hk]
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra! h0
    refine hne (funext fun k => ?_)
    have := h0 k
    simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, neg_mul] at this ⊢
    linarith
  have hvj : v j ≠ 0 := fun h => hj (hzsub j h)
  have hzU := hmem z (hlin _ _) hzsub i hi hzi
  have hwU := hmem (v - (v j / z j) • z)
    (fun r => by
      have := hlin 1 (-(u i / v i)) r
      simp only [← hz] at this
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, sum_sub_distrib,
        mul_left_comm _ (v j / z j), ← mul_sum, this, hv r, mul_zero, sub_zero])
    (fun k hk => by simp [hzsub k hk, hk]) j hvj (by simp [div_mul_cancel₀ _ hj])
  exact hvU (by simpa using U.add_mem hwU (U.smul_mem (v j / z j) hzU))

/-- **A bounded solution outside a subspace.** -/
theorem exists_bounded_solution (A : κ → Fin N → ℤ) (hA : ∀ r k, |A r k| ≤ K)
    (U : Submodule ℚ (Fin N → ℚ))
    (h : ∃ v : Fin N → ℚ, (∀ r, ∑ k, (A r k : ℚ) * v k = 0) ∧ v ∉ U) :
    ∃ w : Fin N → ℤ, (∀ r, ∑ k, A r k * w k = 0) ∧ (fun k => (w k : ℚ)) ∉ U ∧
      ∀ k, |w k| ≤ cramerBound N K := by
  classical
  obtain ⟨v, hv, hvU, hline⟩ := exists_least_support A U h
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h0
    exact hvU ((funext h0 : v = 0) ▸ U.zero_mem)
  set c : (Fin N → ℤ) → Fin N → ℚ := fun w k => (w k : ℚ)
  set rows : Set (Fin N → ℚ) :=
    {c (Pi.single i 1)} ∪ (c '' Set.range A ∪ (fun k => c (Pi.single k 1)) '' {k | v k = 0})
  have hspan : ⊤ ≤ Submodule.span ℚ rows := by
    refine le_of_eq (Eq.symm ?_)
    by_contra hne
    obtain ⟨f, hf, hf0⟩ := Submodule.exists_le_ker_of_lt_top _ (Ne.lt_top hne)
    set u : Fin N → ℚ := fun k => f (Pi.single k 1)
    have hfu : ∀ w : Fin N → ℚ, f w = ∑ k, w k * u k := fun w => by
      conv_lhs => rw [pi_eq_sum_univ' w]
      simp [u]
    have hzero : ∀ w ∈ rows, ∑ k, w k * u k = 0 := fun w hw => by
      rw [← hfu]
      exact LinearMap.mem_ker.1 (hf0 (Submodule.subset_span hw))
    have hsingle : ∀ k, c (Pi.single k 1) ∈ rows → u k = 0 := fun k hk => by
      simpa [c, Pi.single_apply] using hzero _ hk
    obtain ⟨a, ha⟩ := hline u (fun r => hzero _ (.inr (.inl ⟨A r, ⟨r, rfl⟩, rfl⟩)))
      fun k hk => hsingle k (.inr (.inr ⟨k, hk, rfl⟩))
    have hui := hsingle i (.inl rfl)
    rw [ha] at hui
    obtain rfl : a = 0 := by simpa [hi] using hui
    exact hf (LinearMap.ext fun w => by simp [hfu, ha])
  have hind : LinearIndepOn ℚ id ({c (Pi.single i 1)} : Set (Fin N → ℚ)) :=
    LinearIndepOn.singleton fun h0 => by simpa [c] using congrFun h0 i
  set B := Module.Basis.extendLe hind Set.subset_union_left hspan
  set σ := B.indexEquiv (Pi.basisFun ℚ (Fin N))
  have hz : ∀ r, ∃ z, c z = B (σ.symm r) ∧ (∀ k, |z k| ≤ ((K + 1 : ℕ) : ℤ)) ∧
      (z = Pi.single i 1 ∨ ∑ k, (z k : ℚ) * v k = 0) := by
    intro r
    have hsingle : ∀ l k : Fin N, |(Pi.single l 1 : Fin N → ℤ) k| ≤ ((K + 1 : ℕ) : ℤ) :=
      fun l k => by
        simp only [Pi.single_apply]
        split <;> simp; positivity
    rcases Module.Basis.extendLe_subset hind Set.subset_union_left hspan ⟨σ.symm r, rfl⟩ with
      h | ⟨_, ⟨a, rfl⟩, h⟩ | ⟨k, hk, h⟩
    · exact ⟨_, h.symm, hsingle i, .inl rfl⟩
    · exact ⟨A a, h, fun k => (hA a k).trans (by simp), .inr (hv a)⟩
    · exact ⟨_, h, hsingle k, .inr (by simpa [Pi.single_apply] using hk)⟩
  choose z hzc hzK hz2 using hz
  set M : Matrix (Fin N) (Fin N) ℤ := Matrix.of z
  obtain ⟨r₀, hr₀⟩ : ∃ r, z r = Pi.single i 1 := by
    obtain ⟨l, hl⟩ := Module.Basis.subset_extendLe hind Set.subset_union_left hspan rfl
    refine ⟨σ l, funext fun k => ?_⟩
    have := congrFun ((hzc (σ l)).trans ((congrArg B (σ.symm_apply_apply l)).trans hl)) k
    exact Int.cast_injective (α := ℚ) this
  have hli : LinearIndependent ℚ (fun r => B (σ.symm r)) :=
    B.linearIndependent.comp _ σ.symm.injective
  have hu := Matrix.linearIndependent_rows_iff_isUnit.1
    (show LinearIndependent ℚ (M.map (Int.castRingHom ℚ)).row by
      convert hli using 1
      funext r
      exact hzc r)
  rw [Matrix.isUnit_iff_isUnit_det] at hu
  have hdet : M.det ≠ 0 := fun h0 => by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero] at hu
    exact not_isUnit_zero hu
  have hdet_le : ∀ A' : Matrix (Fin N) (Fin N) ℤ, (∀ a b, |A' a b| ≤ ((K + 1 : ℕ) : ℤ)) →
      |A'.det| ≤ cramerBound N K := fun A' hA' => by
    refine (Matrix.det_le (abv := AbsoluteValue.abs) hA').trans_eq ?_
    simp [cramerBound]
  have hbound : ∀ k, |M.adjugate k r₀| ≤ cramerBound N K := fun k => by
    rw [Matrix.adjugate_apply]
    refine hdet_le _ fun p q => ?_
    rw [Matrix.updateRow_apply]
    split
    · simp only [Pi.single_apply]
      split <;> simp; positivity
    · exact hzK p q
  set w : Fin N → ℤ := fun k => M.adjugate k r₀
  have hMw : ∀ r, ∑ k, (z r k : ℚ) * w k = if r = r₀ then (M.det : ℚ) else 0 := fun r => by
    have := congrFun (congrFun M.mul_adjugate r) r₀
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero] at this
    have h' := congrArg (Int.cast : ℤ → ℚ) this
    rw [apply_ite (Int.cast : ℤ → ℚ)] at h'
    simpa [M, w] using h'
  have hMv : ∀ r, ∑ k, (z r k : ℚ) * v k = if r = r₀ then v i else 0 := fun r => by
    split_ifs with hr
    · simp [hr, hr₀, Pi.single_apply]
    · refine (hz2 r).resolve_left fun h => hr ?_
      exact σ.symm.injective (B.injective ((hzc r).symm.trans ((congrArg c (h.trans hr₀.symm)).trans
        (hzc r₀))))
  have hprop : v = (v i / M.det) • c w := by
    have hinj := Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hu)
    refine hinj (funext fun r => ?_)
    rw [Matrix.mulVec_smul]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      eq_intCast, c, M, Matrix.of_apply, hMv r, hMw r]
    split_ifs
    · rw [div_mul_cancel₀ _ (Int.cast_ne_zero.2 hdet)]
    · rw [mul_zero]
  have hwv : c w = ((M.det : ℚ) / v i) • v := by
    have h1 : ((M.det : ℚ) / v i) * (v i / M.det) = 1 := by
      rw [div_mul_div_cancel₀ hi, div_self (Int.cast_ne_zero.2 hdet : (M.det : ℚ) ≠ 0)]
    have h2 := congrArg (fun u => ((M.det : ℚ) / v i) • u) hprop
    simp only [smul_smul, h1, one_smul] at h2
    exact h2.symm
  refine ⟨w, fun r => ?_, fun hU => hvU (hprop ▸ U.smul_mem _ hU), hbound⟩
  have h0 : ((∑ k, A r k * w k : ℤ) : ℚ) = ∑ k, (A r k : ℚ) * c w k := by simp [c]
  rw [hwv] at h0
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ ((M.det : ℚ) / v i), ← mul_sum, hv r,
    mul_zero] at h0
  exact_mod_cast h0

end LowDimensionalTopology.Tower
