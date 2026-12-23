import Canon.Lemmas.QuantumAffine.Lowering
import Canon.Lemmas.QuantumAffine.StringExponent

/-!
# The monomials below a string

A simple module with a highest vector whose monomial is a string of `k` variables at one node has
that vector as its highest eigenspace, and every other monomial is that string times
`A (i, c)⁻¹` times inverse root monomials, where `c` is the point `qᵢ` right of the last
variable; for `k = 0` there is no other monomial.
-/

open Module PowerSeries

namespace QuantumAffine

variable {K I V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The coefficients of the series of one variable. -/
theorem coeff_variableSeries (r a : Kˣ) (k : ℕ) :
    coeff k (variableSeries r a : PowerSeries K) =
      if k = 0 then (r : K) else ((a * r : Kˣ) : K) ^ k * ((r : K) - (r : K)⁻¹) := by
  set F : PowerSeries K :=
    mk fun k => if k = 0 then (r : K) else ((a * r : Kˣ) : K) ^ k * ((r : K) - (r : K)⁻¹) with hF
  suffices h : (variableSeries r a : PowerSeries K) = F by rw [h, hF, coeff_mk]
  refine (linearUnit (a * r)).isUnit.mul_right_cancel ?_
  rw [variableSeries, ← Units.val_mul, inv_mul_cancel_right, Units.val_mul, coe_constUnit,
    coe_linearUnit, coe_linearUnit]
  refine PowerSeries.ext fun k => ?_
  rw [mul_sub, mul_sub, mul_one, mul_one, ← mul_assoc, ← map_mul, map_sub, map_sub,
    show F * (C ((a * r : Kˣ) : K) * X) = C ((a * r : Kˣ) : K) * (X * F) by ring]
  rcases k with - | k
  · simp [hF]
  · simp only [hF, coeff_C, coeff_C_mul, coeff_succ_X_mul, coeff_mk,
      coeff_X, Nat.succ_ne_zero, if_false, zero_sub]
    rcases k with - | k
    · simp; field_simp; ring
    · simp [pow_succ]; ring

/-- The eigenvalue of the difference `φ⁺ - φ⁻` on a string at its own node, in every degree. -/
theorem eigen_string_difference [DecidableEq I] (d : I → ℕ) (q : Kˣ) (i : I) (k : ℕ) (a : Kˣ)
    (n : ℤ) :
    (if 0 ≤ n then monomialEigen d q (stringExponent (q ^ d i) i k a) (.inl (i, n.toNat)) else 0) -
      (if n ≤ 0 then
        monomialEigen d q (stringExponent (q ^ d i) i k a) (.inr (i, (-n).toNat)) else 0) =
    (((q ^ d i) ^ k : Kˣ) - (((q ^ d i) ^ k : Kˣ) : K)⁻¹) *
      ((a * (q ^ d i) ^ (2 * k) * (q ^ d i)⁻¹ : Kˣ) : K) ^ n := by
  rw [show a * (q ^ d i) ^ (2 * k) * (q ^ d i)⁻¹ =
    a * (q ^ d i) ^ k * (q ^ d i)⁻¹ * (q ^ d i) ^ k by rw [two_mul, pow_add]; ac_rfl]
  set r := (q ^ d i) ^ k
  set b := a * r * (q ^ d i)⁻¹
  have hl : ∀ m, monomialEigen d q (stringExponent (q ^ d i) i k a) (.inl (i, m)) =
      coeff m (variableSeries r b : PowerSeries K) := fun m => by
    simp [monomialEigen, monomialSeries_stringExponent (fun i => q ^ d i), r, b]
  have hr : ∀ m, monomialEigen d q (stringExponent (q ^ d i) i k a) (.inr (i, m)) =
      coeff m (variableSeries r⁻¹ b⁻¹ : PowerSeries K) := fun m => by
    simp [monomialEigen, monomialSeriesInfty_stringExponent (fun i => q ^ d i), r, b]
  simp only [hl, hr, coeff_variableSeries, Units.val_inv_eq_inv_val, inv_inv, Units.val_mul]
  rcases lt_trichotomy n 0 with h | rfl | h
  · rw [if_neg h.not_ge, if_pos h.le, if_neg (by omega), zero_sub, neg_mul_eq_mul_neg, ← mul_inv,
      neg_sub, inv_pow, ← zpow_natCast, ← zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg,
      mul_comm]
  · simp
  · rw [if_pos h.le, if_neg h.not_ge, if_neg (by omega), sub_zero, ← zpow_natCast,
      Int.toNat_of_nonneg h.le, mul_comm]

/-- The eigenvalues of a string at the other nodes are those of the trivial monomial. -/
theorem eigen_string_of_ne [DecidableEq I] (d : I → ℕ) (q : Kˣ) {i j : I} (h : i ≠ j) (k : ℕ)
    (a : Kˣ) (m : ℕ) :
    monomialEigen d q (stringExponent (q ^ d i) i k a) (.inl (j, m)) =
        (if m = 0 then 1 else 0) ∧
      monomialEigen d q (stringExponent (q ^ d i) i k a) (.inr (j, m)) =
        (if m = 0 then 1 else 0) := by
  constructor <;>
    simp [monomialEigen, monomialSeries_stringExponent (fun i => q ^ d i),
      monomialSeriesInfty_stringExponent (fun i => q ^ d i), h, coeff_one]

namespace LoopAction

variable {C : I → I → ℤ} {d : I → ℕ} {q : Kˣ} (A : LoopAction C d q V)

/-- In a simple module with a highest vector whose monomial is a string: the highest eigenspace
is a line, and every other monomial is the string times `A (i, c)⁻¹` times inverse root monomials,
`c` being `qᵢ` to the right of the last variable. -/
theorem string_special [IsAlgClosed K] [FiniteDimensional K V] [Fintype I] [DecidableEq I]
    (hdiag : ∀ i, C i i = 2) (hoff : ∀ i j, i ≠ j → C i j ≤ 0) (hd : ∀ i, 0 < d i)
    (hq : ¬ IsOfFinOrder q) (hsh : ShortStrings C d) {i : I} {k : ℕ} {a : Kˣ} {v : V}
    (hne : v ≠ 0)
    (hv : ∀ x, A.cartan x v = monomialEigen d q (stringExponent (q ^ d i) i k a) x • v)
    (hplus : ∀ j n, A.xPlus j n v = 0) (hs : A.IsSimple) (hfull : A.IsFull) :
    finrank K (A.lSpace (monomialEigen d q (stringExponent (q ^ d i) i k a))) = 1 ∧
      ∀ p, A.lSpace p ≠ ⊥ → p = monomialEigen d q (stringExponent (q ^ d i) i k a) ∨
        (k ≠ 0 ∧ ∃ l, ∃ s ∈ rootSums C d q l, p = monomialEigen d q (stringExponent (q ^ d i) i k a -
          rootExponent C d q i (a * (q ^ d i) ^ (2 * k) * (q ^ d i)⁻¹) + s)) := by
  classical
  have hd' : ∀ i, (q : K) ^ d i - ((q : K) ^ d i)⁻¹ ≠ 0 := by
    intro i he
    have h2 : q ^ (d i + d i) = q ^ 0 := by
      rw [pow_zero, pow_add]
      refine Units.ext ?_
      rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one]
      nth_rw 2 [sub_eq_zero.mp he]
      exact mul_inv_cancel₀ (pow_ne_zero _ q.ne_zero)
    have := injective_pow_iff_not_isOfFinOrder.mpr hq h2
    have := hd i
    omega
  set Y : I × Kˣ →₀ ℤ := stringExponent (q ^ d i) i k a with hY
  set c₀ : Kˣ := a * (q ^ d i) ^ (2 * k) * (q ^ d i)⁻¹ with hc₀
  set κ : K := ((((q ^ d i) ^ k : Kˣ) : K) - (((q ^ d i) ^ k : Kˣ) : K)⁻¹) /
    ((q : K) ^ d i - ((q : K) ^ d i)⁻¹) with hκ
  have htop := A.iSup_layer_eq_top hd' hv hplus hne hs
  have hvmem : v ∈ A.layer v 0 := Submodule.mem_span_singleton_self v
  have hker : ∀ u ∈ A.layer v 1, (∀ j n, A.xPlus j n u = 0) → u = 0 := fun u hu hu' => by
    have h := A.iSup_layer_succ_inf_singularVectors hdiag hoff hd hq hsh hv hne hs
    rw [eq_bot_iff] at h
    exact (Submodule.mem_bot K).mp
      (h ⟨le_iSup (fun k => A.layer v (k + 1)) 0 hu, A.mem_singularVectors.mpr hu'⟩)
  -- raising a lowered highest vector
  have hraise : ∀ j r l n, A.xPlus r l (A.xMinus j n v) =
      if r = i ∧ j = i then (κ * (c₀ : K) ^ (l + n)) • v else 0 := by
    intro j r l n
    by_cases hrj : r = j
    · subst hrj
      have hc := LinearMap.congr_fun (hfull r l n) v
      simp only [cartanDifference, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, hplus, map_zero,
        sub_zero] at hc
      refine smul_right_injective V (hd' r) ?_
      beta_reduce
      rw [hc]
      by_cases hri : r = i
      · subst hri
        rw [if_pos (show r = r ∧ r = r from ⟨rfl, rfl⟩), smul_smul, ← mul_assoc,
          show ((q : K) ^ d r - ((q : K) ^ d r)⁻¹) * κ = _ by rw [hκ, mul_div_cancel₀ _ (hd' r)],
          hc₀, ← eigen_string_difference d q r k a (l + n), sub_smul]
        simp only [ite_smul, zero_smul]
        congr 1 <;> split_ifs <;> simp [hv, hY]
      · rw [if_neg (show ¬(r = i ∧ r = i) from fun h => hri h.1), smul_zero]
        have he := eigen_string_of_ne d q (Ne.symm hri) k a
        rcases lt_trichotomy (l + n) 0 with h | h | h
        · rw [if_neg h.not_ge, if_pos h.le, hv, (he _).2, if_neg (by omega)]; simp
        · rw [h]; simp [hv, hY, (he 0).1, (he 0).2]
        · rw [if_pos h.le, if_neg h.not_ge, hv, (he _).1, if_neg (by omega)]; simp
    · rw [← Module.End.mul_apply, (A.commutator_ne r j l n hrj).eq, Module.End.mul_apply, hplus,
        map_zero, if_neg (fun h => hrj (h.1.trans h.2.symm))]
  have hzero : ∀ j n, j ≠ i → A.xMinus j n v = 0 := fun j n hj =>
    hker _ (A.xMinus_mem_lowered hvmem j n) fun r l => by
      rw [hraise, if_neg (fun h => hj h.2)]
  have hgeo : ∀ n, A.xMinus i n v = (c₀ : K) ^ n • A.xMinus i 0 v := fun n =>
    sub_eq_zero.mp <| hker _ (Submodule.sub_mem _ (A.xMinus_mem_lowered hvmem i n)
        (Submodule.smul_mem _ _ (A.xMinus_mem_lowered hvmem i 0))) fun r l => by
      rw [map_sub, map_smul, hraise, hraise]
      split_ifs with h
      · rw [smul_smul, mul_left_comm ((c₀ : K) ^ n) κ, ← zpow_add₀ (Units.ne_zero _), add_zero,
          add_comm n l, sub_self]
      · rw [smul_zero, sub_zero]
  set second : I × Kˣ →₀ ℤ := Y - rootExponent C d q i c₀ with hsecond
  have hone : A.layer v 1 ≤ A.lSpace (monomialEigen d q second) := by
    have hspan : A.layer v 1 ≤ Submodule.span K {A.xMinus i 0 v} := by
      refine A.lowered_le fun j n u hu => ?_
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      by_cases hj : j = i
      · subst hj
        exact hgeo n ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton.mpr ⟨1, one_smul K _⟩)
      · rw [hzero j n hj]
        exact Submodule.zero_mem _
    refine hspan.trans ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
    obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp A.lSpace _).mp
      (A.iSup_lSpace.symm ▸ Submodule.mem_top : A.xMinus i 0 v ∈ ⨆ p, A.lSpace p)
    rw [← hsum]
    refine Submodule.sum_mem _ fun p' hp' => ?_
    have hne' : A.xMinus i 0 v ∉ A.otherSpaces p' := by
      intro hmem
      have hrest : ∑ r ∈ f.support.erase p', f r ∈ A.otherSpaces p' :=
        Submodule.sum_mem _ fun r hr => le_biSup A.lSpace (Finset.ne_of_mem_erase hr) (hf r)
      rw [← hsum, Finsupp.sum, ← Finset.add_sum_erase _ _ hp'] at hmem
      exact Finsupp.mem_support_iff.mp hp' ((Submodule.disjoint_def.mp (A.iSupIndep_lSpace p')) _
        (hf p') ((Submodule.add_mem_iff_left _ hrest).mp hmem))
    have hU : Submodule.span K {v} ≤ A.lSpace (monomialEigen d q Y) :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr ((Submodule.mem_iInf _).mpr fun x =>
        End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.mpr (hv x)))
    obtain ⟨c, u, l, hu, hl0, hl, rfl⟩ := A.exists_rootExponent_of_component hdiag hoff hd hq i
      (Submodule.span K {v}) hU (fun x => A.mapsTo_layer hv 0 x) ⟨0, v, hvmem, hne'⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
    have h1 := hl 1
    rw [map_smul, hgeo 1, smul_comm, ← map_smul, map_smul l] at h1
    have hc : c = c₀ := Units.ext (by simpa using (mul_right_cancel₀ hl0 h1).symm)
    subst hc
    exact hf _
  -- the longer words
  have hlayers : ∀ k, A.layer v (k + 1) ≤
      ⨆ m ∈ (second + ·) '' rootSums C d q k, A.lSpace (monomialEigen d q m) := by
    intro k
    induction k with
    | zero => exact hone.trans (le_biSup (fun m => A.lSpace (monomialEigen d q m))
        (⟨0, rfl, add_zero _⟩ : second ∈ (second + ·) '' rootSums C d q 0))
    | succ k ih =>
      refine A.lowered_le_iSup_lSpace hdiag hoff hd hq ?_ ih
      rintro _ ⟨r, hr, rfl⟩ j c -
      exact ⟨r - rootExponent C d q j c, ⟨r, hr, j, c, rfl⟩, add_sub_assoc' second r _⟩
  have hempty : k = 0 → ∀ l, A.layer v (l + 1) ≤ ⊥ := by
    intro hk l
    induction l with
    | zero =>
      refine A.lowered_le fun j n u hu => ?_
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [map_smul, hker _ (A.xMinus_mem_lowered hvmem j n) fun r l => by
        rw [hraise]; simp [hκ, hk], smul_zero]
      exact Submodule.zero_mem _
    | succ l ih =>
      refine A.lowered_le fun j n u hu => ?_
      rw [(Submodule.mem_bot K).mp (ih hu), map_zero]
      exact Submodule.zero_mem _
  obtain ⟨hline, -⟩ := A.lSpace_highest hdiag hoff hd hq hsh hv htop
  refine ⟨by rw [hline, finrank_span_singleton hne], fun p hp => ?_⟩
  by_contra h
  push Not at h
  refine hp (eq_bot_iff.mpr fun u hu => ?_)
  refine (Submodule.mem_bot K).mpr ((Submodule.disjoint_def.mp (A.iSupIndep_lSpace p)) u hu ?_)
  refine (iSup_le fun l => ?_ : (⨆ l, A.layer v l) ≤ A.otherSpaces p) (htop.symm ▸ trivial)
  rcases l with - | l
  · refine le_trans ?_ (le_biSup A.lSpace (show monomialEigen d q Y ∈ {r | r ≠ p} from
      fun he => h.1 he.symm))
    rw [layer, hline]
  · rcases eq_or_ne k 0 with hk | hk
    · exact (hempty hk l).trans bot_le
    refine (hlayers l).trans (iSup₂_le ?_)
    rintro _ ⟨r, hr, rfl⟩
    exact le_biSup A.lSpace fun he => h.2 hk l r hr he.symm

end LoopAction

end QuantumAffine
