/-
Restriction of a window to fewer powers of `x`.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.WindowQuotient

/-!
# Windows of different lengths

Forgetting the powers `x ^ j`, `j ≥ L'`, maps the window of length `L` onto that of length
`L' ≤ L`, commutes with `x` and `y`, and its kernel lies in every invariant subspace of colength
at most `L'`; so the preimage keeps colengths.  An invariant subspace killed by the top
coefficient consists of multiples of `x`.

## Main definitions

* `SkeinStructure.PlaneCurve.restrictLevel`: the restriction.

## Main results

* `SkeinStructure.PlaneCurve.restrictLevel_mulX`, `SkeinStructure.PlaneCurve.restrictLevel_mulY`.
* `SkeinStructure.PlaneCurve.ker_restrictLevel_le`,
  `SkeinStructure.PlaneCurve.finrank_comap_restrictLevel`.
* `SkeinStructure.PlaneCurve.le_range_mulX_of_le_ker_topCoeff`.
-/

open Module Polynomial

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {f : Polynomial (PowerSeries ℂ)} {L L' n : ℕ}

/-- The restriction of the window of length `L` to that of length `L' ≤ L`. -/
def restrictLevel (n : ℕ) (h : L' ≤ L) :
    (Fin L × Fin n → ℂ) →ₗ[ℂ] (Fin L' × Fin n → ℂ) :=
  LinearMap.funLeft ℂ ℂ (Prod.map (Fin.castLE h) id)

/-- The restriction reads the same coordinates. -/
theorem restrictLevel_apply (h : L' ≤ L) (v : Fin L × Fin n → ℂ) (p : Fin L' × Fin n) :
    restrictLevel n h v p = v (Fin.castLE h p.1, p.2) :=
  rfl

/-- The restriction is onto. -/
theorem restrictLevel_surjective (h : L' ≤ L) :
    Function.Surjective (restrictLevel n h) :=
  LinearMap.funLeft_surjective_of_injective ℂ ℂ _
    ((Fin.castLE_injective h).prodMap Function.injective_id)

/-- The restriction of the coordinates of an element are its coordinates. -/
theorem restrictLevel_toCoord (h : L' ≤ L) (a : Polynomial (PowerSeries ℂ)) :
    restrictLevel f.natDegree h (toCoord f L a) = toCoord f L' a := by
  funext p
  rw [restrictLevel_apply, toCoord_apply, toCoord_apply]
  rfl

/-- The restriction commutes with `x`. -/
theorem restrictLevel_mulX (h : L' ≤ L) (v : Fin L × Fin n → ℂ) :
    restrictLevel n h (mulX L n v) = mulX L' n (restrictLevel n h v) := by
  funext p
  rw [restrictLevel_apply, mulX, mulX, LinearMap.pi_apply, LinearMap.pi_apply]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd h₁ h₂
  · exact absurd h₂ h₁
  · rfl

/-- The restriction commutes with `y`. -/
theorem restrictLevel_mulY (hf : f.Monic) (h : L' ≤ L) (v : Fin L × Fin f.natDegree → ℂ) :
    restrictLevel f.natDegree h (mulY f L f.natDegree v) =
      mulY f L' f.natDegree (restrictLevel f.natDegree h v) := by
  obtain ⟨a, rfl⟩ := toCoord_surjective hf v
  rw [← toCoord_X_mul hf, restrictLevel_toCoord, restrictLevel_toCoord, toCoord_X_mul hf]

/-- An invariant subspace of colength at most `L'` contains the kernel of the restriction. -/
theorem ker_restrictLevel_le (hf : f.Monic) (h : L' ≤ L)
    {W : Submodule ℂ (Fin L × Fin f.natDegree → ℂ)} (hx : W ≤ W.comap (mulX L f.natDegree))
    (hy : W ≤ W.comap (mulY f L f.natDegree)) {m : ℕ}
    (hm : finrank ℂ W + m = L * f.natDegree) (hmL : m ≤ L') :
    LinearMap.ker (restrictLevel f.natDegree h) ≤ W := by
  let π : Polynomial (PowerSeries ℂ) →ₗ[ℂ] (Fin L × Fin f.natDegree → ℂ) ⧸ W :=
    W.mkQ ∘ₗ toCoord f L
  have hker : LinearMap.ker π = (windowIdeal hf hx hy).restrictScalars ℂ := by
    ext a
    simp [π, mem_windowIdeal, Submodule.Quotient.mk_eq_zero]
  let e := (Submodule.Quotient.restrictScalarsEquiv ℂ (windowIdeal hf hx hy)).symm ≪≫ₗ
    (Submodule.quotEquivOfEq _ _ hker).symm ≪≫ₗ
      π.quotKerEquivOfSurjective (W.mkQ_surjective.comp (toCoord_surjective hf))
  have : Module.Finite ℂ (Polynomial (PowerSeries ℂ) ⧸ windowIdeal hf hx hy) :=
    Module.Finite.equiv e.symm
  have hrank : finrank ℂ (Polynomial (PowerSeries ℂ) ⧸ windowIdeal hf hx hy) ≤ m := by
    rw [e.finrank_eq]
    have hq := W.finrank_quotient_add_finrank
    rw [finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hq
    omega
  have hxL : Polynomial.C (PowerSeries.X ^ L') ∈ windowIdeal hf hx hy := by
    have := X_pow_mem_of_finrank_quotient_le hrank
    rw [show L' = m + (L' - m) by omega, pow_add, map_mul]
    exact Ideal.mul_mem_right _ _ this
  have hfW : f ∈ windowIdeal hf hx hy := by
    rw [mem_windowIdeal, (toCoord_eq_zero_iff hf f).2 self_mem_truncIdeal]
    exact W.zero_mem
  intro v hv
  obtain ⟨a, rfl⟩ := toCoord_surjective hf v
  rw [LinearMap.mem_ker, restrictLevel_toCoord, toCoord_eq_zero_iff hf] at hv
  refine (mem_windowIdeal (hf := hf) (hx := hx) (hy := hy)).1 ?_
  obtain ⟨b, c, rfl⟩ := Ideal.mem_span_pair.1 hv
  exact add_mem (Ideal.mul_mem_left _ _ hfW) (Ideal.mul_mem_left _ _ hxL)

/-- The preimage under the restriction has the same colength. -/
theorem finrank_comap_restrictLevel (h : L' ≤ L) (T : Submodule ℂ (Fin L' × Fin n → ℂ)) :
    finrank ℂ (T.comap (restrictLevel n h)) + L' * n = finrank ℂ T + L * n := by
  have h₁ := ((restrictLevel n h).domRestrict
    (T.comap (restrictLevel n h))).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    Submodule.map_comap_eq_of_surjective (restrictLevel_surjective h),
    (Submodule.comapSubtypeEquivOfLe (LinearMap.ker_le_comap _)).finrank_eq] at h₁
  have h₂ := (restrictLevel n h).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (restrictLevel_surjective h), finrank_top,
    finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card] at h₂
  simp only [Fintype.card_prod, Fintype.card_fin] at h₂
  omega

/-- An invariant subspace killed by the top coefficient consists of multiples of `x`. -/
theorem le_range_mulX_of_le_ker_topCoeff {J : Submodule ℂ (Fin L × Fin f.natDegree → ℂ)}
    (hy : J ≤ J.comap (mulY f L f.natDegree))
    (h0 : J ≤ LinearMap.ker (topCoeff L f.natDegree)) :
    J ≤ LinearMap.range (mulX L f.natDegree) := by
  intro v hv
  rcases L.eq_zero_or_pos with rfl | hL
  · exact ⟨0, funext fun p => p.1.elim0⟩
  have key : ∀ (i : ℕ) (p : Fin f.natDegree), (p : ℕ) + i + 1 = f.natDegree →
      ∀ u ∈ J, u (⟨0, hL⟩, p) = 0 := by
    intro i
    induction i with
    | zero =>
      intro p hp u hu
      have hu0 := h0 hu
      simp only [LinearMap.mem_ker, topCoeff, dif_pos (show 0 < L ∧ 0 < f.natDegree from
        ⟨hL, by omega⟩), LinearMap.proj_apply] at hu0
      rwa [show p = ⟨f.natDegree - 1, by omega⟩ from Fin.ext (by simp only; omega)]
    | succ i ih =>
      intro p hp u hu
      have h' := ih ⟨p + 1, by omega⟩ (by simp only; omega) _ (hy hu)
      simp only [mulY, LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.sum_apply,
        dif_pos (Nat.succ_pos _), LinearMap.proj_apply, Nat.add_sub_cancel, Fin.eta] at h'
      rw [Finset.sum_eq_zero, sub_zero] at h'
      · exact h'
      intro k _
      split
      · next hk =>
        rw [LinearMap.smul_apply, LinearMap.proj_apply,
          show k = ⟨0, hL⟩ from Fin.ext (Nat.le_zero.1 hk)]
        have hu0 := h0 hu
        simp only [LinearMap.mem_ker, topCoeff, dif_pos (show 0 < L ∧ 0 < f.natDegree from
          ⟨hL, by omega⟩), LinearMap.proj_apply] at hu0
        rw [hu0, smul_zero]
      · rfl
  refine ⟨fun q => if h : (q.1 : ℕ) + 1 < L then v (⟨q.1 + 1, h⟩, q.2) else 0, funext fun p => ?_⟩
  rw [mulX, LinearMap.pi_apply]
  split_ifs with hp
  · rw [LinearMap.proj_apply]
    have := p.1.isLt
    rw [dif_pos (by simp only; omega)]
    exact congrArg (fun q => v (q, p.2)) (Fin.ext (by simp only; omega))
  · rw [LinearMap.zero_apply,
      show p = (⟨0, hL⟩, p.2) from Prod.ext (Fin.ext (by simp only; omega)) rfl]
    exact (key (f.natDegree - 1 - p.2) p.2 (by have := p.2.isLt; omega) v hv).symm

end SkeinStructure.PlaneCurve

end
