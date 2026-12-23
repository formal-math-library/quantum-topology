/-
The characteristic polynomial of `y` on an ideal modulo its multiples of `x`.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.WindowQuotient
import Canon.Lemmas.LinearAlgebra.CharpolyExact

/-!
# The residual characteristic polynomial

Multiplication by `x` has the same kernel, the top layer of the window, on every ideal of
colength `l`, and `y` acts there by the companion map of `f (0, y)`.  The exact sequences of `x`
give the ideal modulo its multiples of `x` the same characteristic polynomial.

## Main results

* `SkeinStructure.PlaneCurve.charpoly_mapQ_mulY`: it is `f (0, y)`.
-/

open Set Module Polynomial

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {f : Polynomial (PowerSeries ℂ)} {l : ℕ}

/-- Multiplication by `y` modulo a monic polynomial over `ℂ`, in the coordinates `y ^ i`. -/
def companionMap (χ : ℂ[X]) (n : ℕ) : End ℂ (Fin n → ℂ) :=
  LinearMap.pi fun i =>
    (if h : 0 < (i : ℕ) then LinearMap.proj ⟨i - 1, by have := i.isLt; omega⟩ else 0) -
      χ.coeff i • LinearMap.proj (⟨n - 1, by have := i.isLt; omega⟩ : Fin n)

/-- The companion map has the polynomial as characteristic polynomial. -/
theorem charpoly_companionMap {χ : ℂ[X]} (hχ : χ.Monic) {n : ℕ} (hn : χ.natDegree = n) :
    LinearMap.charpoly (companionMap χ n) = χ := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact (eq_one_of_monic_natDegree_zero (companionMap χ 0).charpoly_monic
      (by rw [LinearMap.charpoly_natDegree]; simp)).trans
      (eq_one_of_monic_natDegree_zero hχ hn).symm
  set T := companionMap χ n
  let e : ℕ → Fin n → ℂ := fun k i => if (i : ℕ) = k then 1 else 0
  have hstep : ∀ k, k + 1 < n → T (e k) = e (k + 1) := fun k hk => funext fun i => by
    simp only [T, companionMap, LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, e, smul_eq_mul, if_neg (show n - 1 ≠ k by omega), mul_zero, sub_zero]
    by_cases h : 0 < (i : ℕ)
    · rw [dif_pos h, LinearMap.proj_apply]
      exact if_congr (by simp only; omega) rfl rfl
    · rw [dif_neg h, LinearMap.zero_apply, if_neg (by omega)]
  have hpow : ∀ k < n, (T ^ k) (e 0) = e k := fun k hk => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih (by omega), hstep k hk]
  have hχ0 : aeval T χ (e 0) = 0 := by
    rw [aeval_eq_sum_range, hn, Finset.sum_range_succ, LinearMap.add_apply, LinearMap.coe_sum,
      Finset.sum_apply, LinearMap.smul_apply, show χ.coeff n = 1 by rw [← hn]; exact hχ,
      one_smul, show T ^ n = T * T ^ (n - 1) by rw [← pow_succ', Nat.sub_add_cancel hpos],
      Module.End.mul_apply, hpow (n - 1) (by omega)]
    funext i
    rw [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_single (i : ℕ)
      (fun k hk hki => by
        rw [LinearMap.smul_apply, hpow k (Finset.mem_range.1 hk), Pi.smul_apply]
        simp [e, Ne.symm hki])
      (fun h => absurd (Finset.mem_range.2 i.isLt) h), LinearMap.smul_apply, hpow i i.isLt]
    simp only [T, companionMap, LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, e, smul_eq_mul, Pi.smul_apply, Pi.zero_apply]
    by_cases h : 0 < (i : ℕ)
    · rw [dif_pos h, LinearMap.proj_apply, if_neg (show ¬((⟨(i : ℕ) - 1, by omega⟩ : Fin n) : ℕ) =
        n - 1 by have := i.isLt; simp only; omega)]
      simp
    · rw [dif_neg h]
      simp
  have hlt : (T.charpoly - χ).degree < n := by
    have hd : T.charpoly.natDegree = n := by rw [LinearMap.charpoly_natDegree]; simp
    have hdeg : T.charpoly.degree = χ.degree := by
      rw [degree_eq_natDegree T.charpoly_monic.ne_zero, degree_eq_natDegree hχ.ne_zero, hd, hn]
    have := degree_sub_lt_left hdeg T.charpoly_monic.ne_zero
      (by rw [T.charpoly_monic.leadingCoeff, hχ.leadingCoeff])
    rwa [degree_eq_natDegree T.charpoly_monic.ne_zero, hd] at this
  rw [← sub_eq_zero]
  ext k
  rw [coeff_zero]
  by_cases hk : k < n
  · have h := congrFun (show aeval T (T.charpoly - χ) (e 0) = 0 by
      rw [map_sub, LinearMap.sub_apply, hχ0, LinearMap.aeval_self_charpoly]; simp) ⟨k, hk⟩
    by_cases hP : T.charpoly - χ = 0
    · simp [hP]
    rw [aeval_eq_sum_range' (n := n) ((natDegree_lt_iff_degree_lt hP).2 hlt)] at h
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply] at h
    rw [Finset.sum_eq_single k (fun j hj hjk => by
      rw [hpow j (Finset.mem_range.1 hj)]; simp [e, Ne.symm hjk])
      (fun h => absurd (Finset.mem_range.2 hk) h), hpow k hk] at h
    simpa [e] using h
  · exact coeff_eq_zero_of_degree_lt (hlt.trans_le (by exact_mod_cast not_lt.1 hk))

/-- **The residual characteristic polynomial.** On an ideal modulo its multiples of `x`, the
operator of `y` has the characteristic polynomial `f (0, y)`. -/
theorem charpoly_mapQ_mulY (hf : f.Monic)
    {W : Submodule ℂ (Fin (l + 1) × Fin f.natDegree → ℂ)} (hW : W ∈ idealSubspaces f l) :
    LinearMap.charpoly (Submodule.mapQ _ _ ((mulY f (l + 1) f.natDegree).restrict hW.2.1)
      (shifted_le_comap_mulY hf hW.2.1)) = f.map PowerSeries.constantCoeff := by
  set Y := (mulY f (l + 1) f.natDegree).restrict hW.2.1 with hY
  set Z := W.map (mulX (l + 1) f.natDegree)
  set K := LinearMap.ker (mulX (l + 1) f.natDegree)
  have hKY : ∀ v ∈ K, mulY f (l + 1) f.natDegree v ∈ K := fun v hv => by
    rw [LinearMap.mem_ker] at hv ⊢
    rw [← mulY_mulX hf, hv, map_zero]
  have hZY : ∀ v ∈ Z, mulY f (l + 1) f.natDegree v ∈ Z := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, hW.2.1 hw, (mulY_mulX hf w).symm⟩
  have hZW : Z ≤ W := Submodule.map_le_iff_le_comap.2 hW.1
  -- `x` maps `W` onto `x W` with kernel that of `x`
  have h₁ := LinearMap.charpoly_eq_mul_of_exact ((mulY f (l + 1) f.natDegree).restrict hKY) Y
    ((mulY f (l + 1) f.natDegree).restrict hZY) (Submodule.inclusion (ker_mulX_le hW.1 hW.2.2))
    ((mulX (l + 1) f.natDegree).restrict fun v hv => Submodule.mem_map_of_mem hv)
    (Submodule.inclusion_injective _)
    (fun ⟨_, w, hw, e⟩ => ⟨⟨w, hw⟩, Subtype.ext e⟩)
    (fun w => ⟨fun h => ⟨⟨w.1, congrArg Subtype.val h⟩, Subtype.ext rfl⟩,
      fun ⟨v, hv⟩ => Subtype.ext (by rw [← hv]; exact v.2)⟩)
    (fun _ => Subtype.ext rfl) (fun w => Subtype.ext (mulY_mulX hf w.1).symm)
  -- and sits in it as the multiples of `x`
  have h₂ := LinearMap.charpoly_eq_mul_of_exact ((mulY f (l + 1) f.natDegree).restrict hZY) Y
    (Submodule.mapQ _ _ Y (shifted_le_comap_mulY hf hW.2.1)) (Submodule.inclusion hZW)
    (shifted (l + 1) f.natDegree W).mkQ (Submodule.inclusion_injective _)
    (Submodule.mkQ_surjective _)
    (fun w => ⟨fun h => ⟨⟨w.1,
        ((Submodule.Quotient.mk_eq_zero (shifted (l + 1) f.natDegree W)).1 h :)⟩, Subtype.ext rfl⟩,
      fun ⟨v, hv⟩ => (Submodule.Quotient.mk_eq_zero (shifted (l + 1) f.natDegree W)).2
        (show (w : Fin (l + 1) × Fin f.natDegree → ℂ) ∈ Z from congrArg Subtype.val hv ▸ v.2)⟩)
    (fun _ => Subtype.ext rfl) (fun _ => rfl)
  -- the kernel of `x` carries the companion map
  let i : (Fin f.natDegree → ℂ) →ₗ[ℂ] Fin (l + 1) × Fin f.natDegree → ℂ :=
    LinearMap.pi fun p => if p.1 = Fin.last l then LinearMap.proj p.2 else 0
  have hi : ∀ u, i u ∈ K := fun u => by
    refine (ker_mulX_eq_range_pow l f.natDegree).ge ?_
    refine ⟨fun p => u p.2, funext fun p => ?_⟩
    rw [mulX_pow_apply]
    rcases eq_or_ne p.1 (Fin.last l) with h | h
    · simp [i, h]
    · simp [i, h, show ¬ l ≤ (p.1 : ℕ) by have := Fin.val_lt_last h; omega]
  let e : (Fin f.natDegree → ℂ) ≃ₗ[ℂ] K := LinearEquiv.ofBijective (i.codRestrict K hi)
    ⟨fun u w h => funext fun k => by
      simpa [i] using congrFun (congrArg Subtype.val h) (Fin.last l, k), by
    rintro ⟨v, hv⟩
    obtain ⟨u, rfl⟩ := (ker_mulX_eq_range_pow l f.natDegree).le hv
    refine ⟨fun k => u (0, k), Subtype.ext (funext fun p => ?_)⟩
    rcases eq_or_ne p.1 (Fin.last l) with h | h
    · simp [i, h, mulX_pow_apply]
    · simp [i, h, mulX_pow_apply, show ¬ l ≤ (p.1 : ℕ) by have := Fin.val_lt_last h; omega]⟩
  have hconj : e.conj (companionMap (f.map PowerSeries.constantCoeff) f.natDegree) =
      (mulY f (l + 1) f.natDegree).restrict hKY := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨u, rfl⟩ := e.surjective v
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    refine Subtype.ext (funext fun p => ?_)
    show i _ p = mulY f (l + 1) f.natDegree (i u) p
    have hn : 0 < f.natDegree := Nat.zero_lt_of_lt p.2.isLt
    simp only [i, mulY, companionMap, LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.coe_sum,
      Finset.sum_apply, Polynomial.coeff_map]
    rcases eq_or_ne p.1 (Fin.last l) with h | h
    · rw [Finset.sum_eq_single (Fin.last l) (fun k _ hk => by split <;> simp [hk]) (by simp)]
      simp only [h, le_refl, if_true, tsub_self, PowerSeries.coeff_zero_eq_constantCoeff]
      split <;> simp_all
    · rw [Finset.sum_eq_zero fun k _ => ?_]
      · rw [if_neg h]
        split <;> simp [h]
      · by_cases hk : k ≤ p.1
        · rw [if_pos hk, LinearMap.smul_apply, LinearMap.proj_apply, LinearMap.pi_apply,
            if_neg (ne_of_lt (lt_of_le_of_lt hk (lt_of_le_of_ne (Fin.le_last _) h)))]
          simp
        · rw [if_neg hk]; simp
  have hmon := hf.map PowerSeries.constantCoeff
  rw [← hconj, LinearEquiv.charpoly_conj,
    charpoly_companionMap hmon (hf.natDegree_map _)] at h₁
  rw [h₁, mul_comm] at h₂
  exact (mul_left_cancel₀ (LinearMap.charpoly_monic _).ne_zero h₂).symm
end SkeinStructure.PlaneCurve

end
