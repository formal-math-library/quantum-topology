import Canon.Lemmas.Soergel.ExtensionWords
import Canon.Lemmas.Soergel.Rasmussen.Detection
import Canon.Lemmas.Soergel.Rasmussen.FreeStrand

/-!
# Detection after adding a variable

If a complex of bimodules `M` is detected for the exponent `N + 1`, so is `M[y]`: below the power
`y ^ N` a coefficient is seen by the maps `M[y] → R[y]` induced by maps `M → R`, and `y ^ N` is,
up to the unit `N + 1`, the operator `π` of the new variable. The polynomial ring in any number
of variables is detected.

## Main results

* `Soergel.BimoduleComplex.IsDetected.extend`: detection passes to `M[y]`.
* `Soergel.BimoduleComplex.isDetected_regular`: the polynomial ring is detected.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The top coefficient of a polynomial in `n + 1` variables is the top coefficient of its
coefficient at the power `N - 1` of the last variable. -/
theorem coeff_top_extendRegularHom (N : ℕ) (u : ℕ →₀ MvPolynomial (Fin n) k) :
    MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin (n + 1) => N - 1)
        (extendRegularHom k n u) =
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin n => N - 1) (u (N - 1)) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, MvPolynomial.coeff_add, hu, hv, Finsupp.add_apply,
      MvPolynomial.coeff_add]
  | single m f =>
    set top := (Finsupp.equivFunOnFinite.symm fun _ : Fin n => N - 1) with htop
    set top' := (Finsupp.equivFunOnFinite.symm fun _ : Fin (n + 1) => N - 1) with htop'
    rw [extendRegularHom_single, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
    by_cases hm : m = N - 1
    · subst hm
      have hle : Finsupp.single (Fin.last n) (N - 1) ≤ top' :=
        Finsupp.single_le_iff.2 (by simp [htop'])
      have he : top' - Finsupp.single (Fin.last n) (N - 1) =
          Finsupp.mapDomain Fin.castSucc top := by
        ext i
        induction i using Fin.lastCases with
        | last =>
          rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
          simp [htop']
        | cast i =>
          rw [Finsupp.mapDomain_apply (Fin.castSucc_injective n)]
          simp [htop, htop']
      rw [if_pos hle, one_mul, he,
        MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective n), Finsupp.single_eq_same]
    · rw [Finsupp.single_apply, if_neg hm, MvPolynomial.coeff_zero]
      split_ifs with hle
      · rw [one_mul]
        refine MvPolynomial.coeff_rename_eq_zero _ _ _ fun u hu => absurd ?_ hm
        have h1 := DFunLike.congr_fun hu (Fin.last n)
        rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)] at h1
        have h2 : m ≤ N - 1 := by
          have := Finsupp.single_le_iff.1 hle
          simpa [htop'] using this
        have h3 : (0 : ℕ) = N - 1 - m := by simpa [htop'] using h1
        omega
      · rfl

/-! ### The coefficients of an element of `M[y]` -/

/-- The coefficient at `y ^ c`. -/
def extendCoeff (M : BimoduleComplex k n) (c : ℕ) : M.extend.carrier →ₗ[k] M.carrier :=
  Finsupp.lapply c

/-- The monomial with the coefficient `m` at `y ^ c`. -/
def extendMonomial (M : BimoduleComplex k n) (c : ℕ) : M.carrier →ₗ[k] M.extend.carrier :=
  Finsupp.lsingle c

/-- The map induced on `M[y]` by a linear map, coefficient by coefficient. -/
def extendMap {M M' : BimoduleComplex k n} (f : M.carrier →ₗ[k] M'.carrier) :
    M.extend.carrier →ₗ[k] M'.extend.carrier :=
  Finsupp.mapRange.linearMap f

variable (M : BimoduleComplex k n)

/-- An element of `M[y]` is determined by its coefficients. -/
theorem extendCoeff_ext {x y : M.extend.carrier}
    (h : ∀ c, M.extendCoeff c x = M.extendCoeff c y) : x = y :=
  Finsupp.ext h

/-- The coefficient of a monomial is its coefficient in its own degree and zero otherwise. -/
theorem extendCoeff_monomial (c d : ℕ) (m : M.carrier) :
    M.extendCoeff d (M.extendMonomial c m) = if c = d then m else 0 := by
  classical
  exact Finsupp.single_apply

/-- An induced map acts on each coefficient. -/
theorem extendCoeff_extendMap {M' : BimoduleComplex k n} (f : M.carrier →ₗ[k] M'.carrier) (c : ℕ)
    (x : M.extend.carrier) :
    M'.extendCoeff c (extendMap f x) = f (M.extendCoeff c x) :=
  Finsupp.mapRange_apply (hf := map_zero f) (g := x)

/-- An old variable acts on each coefficient. -/
theorem extendCoeff_theta_castSucc (i : Fin n) (c : ℕ) (x : M.extend.carrier) :
    M.extendCoeff c (M.extend.theta i.castSucc x) = M.theta i (M.extendCoeff c x) := by
  rw [extend_theta_castSucc]
  exact M.extendCoeff_extendMap (M.theta i) c x

/-- Forming a monomial commutes with the old variables. -/
theorem extendMonomial_theta (i : Fin n) (c : ℕ) (m : M.carrier) :
    M.extendMonomial c (M.theta i m) = M.extend.theta i.castSucc (M.extendMonomial c m) := by
  rw [extend_theta_castSucc]
  exact (Finsupp.mapRange_single (hf := map_zero (M.theta i))).symm

/-- Forming a monomial commutes with the arc operators of the old variables. -/
theorem extendMonomial_arcOp (N : ℕ) (i : Fin n) (c : ℕ) (m : M.carrier) :
    M.extendMonomial c (M.arcOp N i m) = M.extend.arcOp N i.castSucc (M.extendMonomial c m) := by
  rw [extend_arcOp_castSucc]
  exact (Finsupp.mapRange_single (hf := map_zero (M.arcOp N i))).symm

/-- The coefficients of `y ^ b` times an element. -/
theorem extendCoeff_xl_last_pow (b c : ℕ) (x : M.extend.carrier) :
    M.extendCoeff c ((M.extend.xl (Fin.last n) ^ b) x) =
      if b ≤ c then M.extendCoeff (c - b) x else 0 := by
  induction b generalizing c with
  | zero => simp only [pow_zero, Module.End.one_apply, Nat.zero_le, if_true, Nat.sub_zero]
  | succ b ih =>
    rw [pow_succ', Module.End.mul_apply, extend_xl_last]
    match c with
    | 0 =>
      rw [if_neg (by omega)]
      exact mulVar_apply_zero _
    | c + 1 =>
      refine (mulVar_apply_succ _ c).trans ?_
      rw [extend_xl_last] at ih
      simp only [Nat.succ_sub_succ, Nat.add_le_add_iff_right]
      exact ih c

/-- Every element is the sum of its monomials below `y ^ N` and a multiple of `y ^ N`, whose
coefficients are the higher ones. -/
theorem exists_eq_sum_monomial_add_pow (N : ℕ) (v : M.extend.carrier) :
    ∃ w : M.extend.carrier, (∀ c, M.extendCoeff c w = M.extendCoeff (N + c) v) ∧
      v = (∑ c ∈ Finset.range N, M.extendMonomial c (M.extendCoeff c v)) +
        (M.extend.xl (Fin.last n) ^ N) w := by
  let v' : ℕ →₀ M.carrier := v
  have hinj : Set.InjOn (N + ·) ((N + ·) ⁻¹' ↑v'.support) := fun _ _ _ _ h => Nat.add_left_cancel h
  let w : M.extend.carrier := (Finsupp.comapDomain (N + ·) v' hinj : ℕ →₀ M.carrier)
  have hw : ∀ c, M.extendCoeff c w = M.extendCoeff (N + c) v := fun c =>
    Finsupp.comapDomain_apply (N + ·) v' hinj c
  refine ⟨w, hw, M.extendCoeff_ext fun c => ?_⟩
  rw [map_add, map_sum, extendCoeff_xl_last_pow, hw]
  simp only [extendCoeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  by_cases hc : c < N
  · rw [if_pos hc, if_neg (by omega), add_zero]
  · rw [if_neg hc, if_pos (by omega), zero_add, Nat.add_sub_cancel' (by omega)]

variable {M}

/-- A map of bimodules induces one after adding a variable. -/
theorem IsBimodLinear.extend {M' : BimoduleComplex k n} {f : M.carrier →ₗ[k] M'.carrier}
    (hf : IsBimodLinear M M' f) :
    IsBimodLinear M.extend M'.extend (extendMap f) := by
  constructor <;> intro i x <;> induction i using Fin.lastCases with
  | last =>
    simp only [extend_xl_last, extend_xr_last]
    exact (mulVar_mapRange f x).symm
  | cast i =>
    simp only [extend_xl_castSucc, extend_xr_castSucc]
    refine M'.extendCoeff_ext fun c => ((M.extendCoeff_extendMap f c _).trans ?_).trans
      (M'.extendCoeff_extendMap _ c _).symm
    rw [extendCoeff_extendMap]
    first
      | exact (congrArg f (M.extendCoeff_extendMap (M.xl i) c x)).trans (hf.1 i _)
      | exact (congrArg f (M.extendCoeff_extendMap (M.xr i) c x)).trans (hf.2 i _)

/-- The multiplication by a power of a variable from the left is a map of bimodules. -/
theorem IsBimodLinear.xl_pow (M : BimoduleComplex k n) (p : Fin n) (b : ℕ) :
    IsBimodLinear M M (M.xl p ^ b) :=
  ⟨fun i x => LinearMap.congr_fun
      ((show Commute (M.xl p) (M.xl i) from M.xl_comm p i).pow_left b).eq x,
    fun i x => LinearMap.congr_fun
      ((show Commute (M.xl p) (M.xr i) from M.xl_xr_comm p i).pow_left b).eq x⟩

/-- A coefficient below `y ^ N` of an undetected element of `M[y]` is undetected. -/
theorem IsUndetected.extendCoeff {N : ℕ} {v : M.extend.carrier}
    (hv : M.extend.IsUndetected N v) {c : ℕ} (hc : c < N) :
    M.IsUndetected N (M.extendCoeff c v) := by
  intro φ hφ
  have hb : IsBimodLinear M.extend (regular k n).extend
      (((regular k n).extend.xl (Fin.last n) ^ (N - 1 - c)) ∘ₗ extendMap φ) :=
    (IsBimodLinear.xl_pow _ _ _).comp hφ.extend
  have h := hv _
    ((IsBimodLinear.of_isBimodHom (extendRegularEquiv_isBimodHom k n)).comp hb)
  have h0 : ∀ w : (regular k n).extend.carrier,
      topCoefficient k (n + 1) N ((extendRegularEquiv k n).toLinearMap w) =
        topCoefficient k n N ((regular k n).extendCoeff (N - 1) w) :=
    fun w => coeff_top_extendRegularHom N w
  rw [LinearMap.comp_apply, h0, LinearMap.comp_apply, extendCoeff_xl_last_pow, if_pos (by omega),
    show N - 1 - (N - 1 - c) = c by omega, extendCoeff_extendMap] at h
  exact h

/-- **A strand without wide edge.** If `M` is detected, with `N + 1` invertible in the ground
ring, so is `M[y]`. -/
theorem IsDetected.extend {N : ℕ} (hN : IsUnit ((N + 1 : ℕ) : k))
    (h : M.IsDetected N) : M.extend.IsDetected N := by
  intro v hθ hu
  have hc : ∀ (c : ℕ) (i : Fin n), M.theta i (M.extendCoeff c v) = 0 := fun c i => by
    rw [← extendCoeff_theta_castSucc, hθ i.castSucc, map_zero]
  obtain ⟨w, hw, hv⟩ := M.exists_eq_sum_monomial_add_pow N v
  have hlast : M.extend.theta (Fin.last n) = 0 := M.extend_theta_last
  have hwθ : ∀ i, M.extend.theta i w = 0 := fun i => by
    induction i using Fin.lastCases with
    | last => rw [hlast, LinearMap.zero_apply]
    | cast i =>
      refine M.extendCoeff_ext fun c => ?_
      rw [extendCoeff_theta_castSucc, hw, hc, map_zero]
  obtain ⟨U, hU⟩ := hN
  rw [hv]
  refine add_mem (Submodule.sum_mem _ fun c hc' => ?_) ?_
  · exact mem_rowImage_of_init (M.extendMonomial c) (fun i x => M.extendMonomial_theta i c x)
      (fun i x => M.extendMonomial_arcOp N i c x)
      (fun x => by rw [hlast, LinearMap.zero_apply])
      (h _ (hc c) (hu.extendCoeff (Finset.mem_range.1 hc')))
  · have h1 := apply_last_mem_rowImage (π := M.extend.arcOp N)
      (v := ((U⁻¹ : kˣ) : k) • w) fun i => by rw [map_smul, hwθ i, smul_zero]
    rw [extend_arcOp_last, LinearMap.smul_apply, map_smul, smul_smul, ← hU, Units.mul_inv,
      one_smul] at h1
    exact h1

/-- The polynomial ring is detected, when `N + 1` is invertible in the ground ring. -/
theorem isDetected_regular (N : ℕ) (hN : IsUnit ((N + 1 : ℕ) : k)) (n : ℕ) :
    (regular k n).IsDetected N := by
  induction n with
  | zero =>
    intro v _ hu
    have h := hu LinearMap.id (IsBimodLinear.id _)
    rw [show v = 0 from MvPolynomial.ext (v : MvPolynomial (Fin 0) k) 0 fun d => by
      rw [Subsingleton.elim d (Finsupp.equivFunOnFinite.symm fun _ => N - 1)]
      exact h.trans (MvPolynomial.coeff_zero _).symm]
    exact zero_mem _
  | succ n ih =>
    have he : IsBimodLinear (regular k n).extend (regular k (n + 1))
        (extendRegularEquiv k n).toLinearMap :=
      IsBimodLinear.of_isBimodHom (extendRegularEquiv_isBimodHom k n)
    exact (ih.extend hN).of_retract (extendRegularEquiv k n).apply_symm_apply he.symm he

end BimoduleComplex

end Soergel
