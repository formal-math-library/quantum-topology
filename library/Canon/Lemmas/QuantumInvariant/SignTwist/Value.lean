/-
The quantum invariant of a coloured framed link at the negative of the parameter.
-/
import Canon.Lemmas.QuantumInvariant.LinkValueUnique
import Canon.Lemmas.QuantumInvariant.SignTwist.Word

/-!
# The quantum invariant at the negative of the parameter

Let `ζ` be a unit with `ζ ^ (2 D) = 1`, where the parameter is `v = s ^ D`.  Then the parameter of
`ζ * s` is `v` or `-v`, and the quantum invariants of a coloured framed link at `s` and at `ζ * s`
differ by a power of `ζ` (`QuantumInvariant.IsLinkValue.exists_zpow_mul`).
-/

open scoped Manifold

namespace QuantumInvariant

open QuantumGroup IsLinkValue SignTwist

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K : Type*} [Field K]
  {s ζ : Kˣ}

namespace SignTwist

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {col β : ι → I → ℤ}
  {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}
  {ρ' : Uq K ((ζ * s) ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}

/-- The element `K_{-2ρ}` at `v'` acts by the entries of the one at `v` times powers of `ζ` that
depend on the colours only. -/
theorem IsSignTwist.map_K_neg_twoRho (h : IsSignTwist ρ col β ζ ρ') (hC : C.IsFiniteType)
    (hζ : (ζ ^ C.index) ^ (2 : ℤ) = 1)
    (hK : IsWeightBasis C s ρ fun a => col a - C.toWeight (β a)) (a b : ι) :
    ρ' (Uq.K K _ _ (-C.twoRho)) a b =
      ((ζ ^ (C.index * C.form C.twoRho (col b)) : Kˣ) : K) * ρ (Uq.K K _ _ (-C.twoRho)) a b := by
  rw [h.isWeightBasis.map_K, hK.map_K, Matrix.diagonal_apply, Matrix.diagonal_apply]
  split_ifs with hab
  · subst hab
    have h1 : ∑ i, (-C.twoRho) i * (C.d i * (col a - C.toWeight (β a)) i) =
        -C.form C.twoRho (col a) + 2 * C.form (β a) C.rho := by
      have h2 := C.form_toWeight_comm (β a) C.twoRho
      rw [hC.toWeight_twoRho, ← ofNat_zsmul, C.form_smul_right] at h2
      rw [h2]
      simp only [CartanDatum.form, Finsupp.coe_neg, Pi.neg_apply, Pi.sub_apply, mul_sub, neg_mul,
        Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      ring
    rw [h1, mul_zpow, mul_zpow, Units.val_mul, zpow_mul]
    congr 2
    refine zpow_eq_zpow_of_even hζ (Int.even_iff.2 ?_)
    omega
  · rw [mul_zero]

end SignTwist

/-- **The quantum invariant at the negative of the parameter**: for a unit `ζ` with `ζ ^ (2 D) = 1`,
the value at `ζ * s` is the one at `s` times a power of `ζ`. -/
theorem IsLinkValue.exists_zpow_mul (hζ : (ζ ^ C.index) ^ (2 : ℤ) = 1) {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {wt : Fin m → I → ℤ} {x : K} (hx : IsLinkValue C s L wt x) :
    ∃ p : ℤ, IsLinkValue C (ζ * s) L wt (((ζ ^ p : Kˣ) : K) * x) := by
  classical
  obtain ⟨hs, n, w, e, hfc, N₀, ρ₀, col₀, hρ₀, hcol₀, w₀, hw₀, rfl⟩ := hx
  have hC := hw₀.isFiniteType
  have hq := pow_index_pow_ne_one C s hC hs
  obtain ⟨N, ρ, col, β, hρ, hcol, hK⟩ := exists_isHighestWeightSum_isWeightBasis C s hC hq wt
    fun c i => by
      obtain ⟨a, ha⟩ := hcol₀ c
      exact ha ▸ hρ₀.nonneg hq a i
  obtain ⟨ρ', h⟩ := exists_module hC hq hρ.1 hK hζ
  have hρ' := h.isHighestWeightSum hC hq hζ hρ hK
  obtain ⟨hexch, hdet⟩ := braiding_exchange_and_isUnit C s ρ hq hρ w₀ hw₀
  have hexch' := (braiding_exchange_and_isUnit C _ ρ' (twist_pow_ne_one hq hζ) hρ' w₀ hw₀).1
  have hbr := isBraiding_braiding C s hq ρ col hρ w₀ hw₀
  obtain ⟨Φ, hΦ⟩ := exists_wordOp_twistBraiding (C := C) (ζ := ζ) hdet hexch
    (fun p q => add_eq_of_ne_zero hC hq hK hbr.2.2.1 hexch)
    (fun p q => add_eq_of_ne_zero hC hq hK (fun γ => inv_mul_kronecker_comm hdet (hbr.2.2.1 γ))
      (col_eq_of_inv_ne_zero col hexch)) w
  rw [← h.braiding_eq hq hζ hρ hK hw₀] at hΦ
  -- the colours of the slots
  set κ : ReshetikhinTuraev.Component w → I → ℤ :=
    fun k => wt ((Equiv.ofBijective e hfc.bijective).symm k) with hκ
  have hω : (fun (k : ReshetikhinTuraev.Component w) (μ : I → ℤ) =>
      if ∃ c, e c = k ∧ wt c = μ then (1 : K) else 0) = fun k μ => if κ k = μ then 1 else 0 := by
    funext k μ
    refine if_congr ⟨?_, fun h => ⟨_, (Equiv.ofBijective e hfc.bijective).apply_symm_apply k, h⟩⟩
      rfl rfl
    rintro ⟨c, rfl, rfl⟩
    exact congrArg wt ((Equiv.ofBijective e hfc.bijective).symm_apply_apply c)
  refine ⟨∑ j, C.index * C.form C.twoRho (κ (ReshetikhinTuraev.Component.mk w j)) +
    Φ (κ ∘ ReshetikhinTuraev.Component.mk w), fun hfin => ?_, n, w, e, hfc, N, ρ', col, hρ', hcol,
    w₀, hw₀, ?_⟩
  · obtain ⟨k, hk, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
    refine twist_pow_ne_one hq hζ k hk.ne' ?_
    rw [← zpow_natCast, ← zpow_mul, mul_comm C.index, zpow_mul, zpow_natCast, h1, one_zpow]
  · rw [braidValue_eq_of_isHighestWeightSum C s ρ₀ ρ hq hρ₀ hρ hw₀ hw₀ w _ fun k μ h => by
      split_ifs at h with h1
      · obtain ⟨c, -, rfl⟩ := h1
        exact ⟨hcol₀ c, hcol c⟩
      · exact absurd rfl h]
    rw [hω, braidValue_eq_trace_colourProj C s ρ
        (fun a b h => by_contra fun hab => h (hρ.1 _ a b hab)) hexch w κ,
      braidValue_eq_trace_colourProj C _ ρ'
        (fun a b h => by_contra fun hab => h (hρ'.1 _ a b hab)) hexch' w κ]
    unfold Matrix.trace
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.diag_apply, Matrix.diag_apply, colourProj, Matrix.diagonal_mul, Matrix.diagonal_mul]
    split_ifs with hf
    · rw [one_mul, one_mul, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hpow : powOp (ρ' (Uq.K K _ _ (-C.twoRho))) f g =
          ((ζ ^ (∑ j, C.index * C.form C.twoRho (col (g j))) : Kˣ) : K) *
            powOp (ρ (Uq.K K _ _ (-C.twoRho))) f g := by
        have hz : ∏ j, ζ ^ (C.index * C.form C.twoRho (col (g j))) =
            ζ ^ ∑ j, C.index * C.form C.twoRho (col (g j)) :=
          (map_prod (zpowersHom Kˣ ζ) (fun j => Multiplicative.ofAdd _) Finset.univ).symm
        simp only [powOp, Matrix.of_apply, h.map_K_neg_twoRho hC hζ hK]
        rw [Finset.prod_mul_distrib, ← Units.coe_prod, hz]
      rw [hΦ, hpow]
      by_cases h0 : ∏ j, ρ (Uq.K K _ _ (-C.twoRho)) (f j) (g j) = 0
      · rw [powOp, Matrix.of_apply, h0, mul_zero, zero_mul, zero_mul, mul_zero]
      · have hfg : f = g := funext fun j => by_contra fun hne =>
          Finset.prod_ne_zero_iff.1 h0 j (Finset.mem_univ j) (by
            rw [hK.map_K, Matrix.diagonal_apply_ne _ hne])
        have hcf : ∀ j, col (f j) = κ (ReshetikhinTuraev.Component.mk w j) := congrFun hf
        subst hfg
        rw [inv_mul_cancel_comm, hf, zpow_add, Units.val_mul]
        simp only [hcf]
        ring
    · rw [zero_mul, zero_mul, mul_zero]

end QuantumInvariant
