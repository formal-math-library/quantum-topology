import Canon.NumberTheory.PAdicHodge.FieldOfNorms
import Canon.NumberTheory.PAdicHodge.Sen.Decompletion
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.NumberTheory.Multiplicity

open Filter Topology Module TensorProduct

noncomputable section

variable (p : ℕ) [Fact p.Prime]

/-- `log a = lim_m (a^{m!} - 1)/m!`, the `p`-adic logarithm of an element `a` of a topological
`ℚ_p`-algebra of which a power is close to `1` (for a matrix `U`, `log U` as in (3.8)). It is the
series `Σ_{n≥1} (-1)^{n+1} (a - 1)^n/n` for `a` close to `1`, and the Iwasawa logarithm on `ℤ_p^×`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 3.23.
Catalogue: nt-def-sen-operator. -/
def padicLogLim {A : Type*} [Ring A] [TopologicalSpace A] [Module ℚ_[p] A] (a : A) : A :=
  limUnder atTop fun m : ℕ => ((m.factorial : ℕ) : ℚ_[p])⁻¹ • (a ^ m.factorial - 1)

namespace RamifiedZpExtension

variable {p} {K Kbar : Type*} [NormedField K] [NormedField Kbar] [NormedAlgebra K Kbar]
  (E : RamifiedZpExtension p K Kbar) {C W : Type*} [Field C] [TopologicalSpace C]
  [IsTopologicalRing C] [MulSemiringAction Gal(Kbar/K) C] [ContinuousSMul Gal(Kbar/K) C]
  [AddCommGroup W] [Module C W] [TopologicalSpace W] [IsModuleTopology C W]

/-- `W_∞`, the `K`-finite vectors of `Ŵ_∞ = W^H`: those `ω` whose translates `g(ω)` (`g ∈ G`; they
only depend on the image of `g` in `Γ`) span a finite-dimensional `K`-vector space, `K` acting on
`W` by restriction of scalars along `K → C` (`[IsScalarTower K C W]`).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 3.20.
Catalogue: nt-def-k-finite-vector-and-the-subspace-w. -/
def finiteVectors [Algebra K C] [Module K W] [IsScalarTower K C W]
    (ρ : SemilinearRep Gal(Kbar/K) C W) : Set W :=
  {w | w ∈ E.fixedSubspace ρ ∧
    FiniteDimensional K (Submodule.span K (Set.range fun g : Gal(Kbar/K) => ρ.act g w))}

end RamifiedZpExtension

/-- Sen's operator `φ` of a `C`-representation `W`: the endomorphism whose matrix in `e` is
`Φ = log(U_σ)/log χ(σ)`, for a basis `e` of `W_r` as in Proposition 3.16 and `σ ∈ G` with image
`γ_r` in `Γ`. Here `U_σ` is the matrix of `σ` in `e`, and `log χ(σ)` is the Iwasawa logarithm, as
`χ(σ)` is close to `1` only up to a root of unity. Instead of `σ` one may take every element of
`G_{K_r}` with `log χ(σ) ≠ 0`: `Φ` is the same. For other `e` and `σ` the formula gives a default
value, `0` if `log χ(σ) = 0`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 3.23.
Catalogue: nt-def-sen-operator. -/
def SemilinearRep.senOperator {K Kbar C W : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    [Field C] [TopologicalSpace C] [IsTopologicalRing C] [MulSemiringAction Gal(Kbar/K) C]
    [ContinuousSMul Gal(Kbar/K) C] [Algebra ℚ_[p] C] [AddCommGroup W] [Module C W]
    [TopologicalSpace W] [IsModuleTopology C W] (ρ : SemilinearRep Gal(Kbar/K) C W) {d : ℕ}
    (e : Basis (Fin d) C W) (σ : Gal(Kbar/K)) : Module.End C W :=
  Matrix.toLin e e
    ((cyclotomicCharacter.log p K Kbar σ)⁻¹ • padicLogLim p (ρ.cocycleMatrix e σ))

namespace SenFiltration

variable {K Kbar F : Type*} [Field K] [Field Kbar] [Algebra K Kbar] [NormedField F]
  [IsUltrametricDist F] [NormedAlgebra ℚ_[p] F] [MulSemiringAction Gal(Kbar/K) F]
  [IsIsometricSMul Gal(Kbar/K) F] {d : ℕ}
  (U : groupCohomology.ContinuousCocycle₁ Gal(Kbar/K) (GL (Fin d) F))
  (Φ : Matrix (Fin d) (Fin d) F)

/-- `G_n = {σ | U_σ ≡ I, Φ log χ(σ) ≡ 0 mod p^n}` (3.12), `n ≥ 2`, for the cocycle `U` and the
Sen matrix `Φ`: a subgroup of `G` (`log ∘ χ` is a homomorphism, `U` a cocycle for an isometric
action).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 52, proof of Theorem 3.30.
Catalogue: nt-con-filtration-gn-limit-g-and-quotient-p-adic-lie-group-g-in-the. -/
def level (n : ℕ) (hn : 2 ≤ n) : Subgroup Gal(Kbar/K) :=
  have hp : ‖(p : F)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have hc0 : 0 ≤ ‖(p : F)‖ ^ n := by positivity
  have hc1 : ‖(p : F)‖ ^ n < 1 := pow_lt_one₀ (norm_nonneg _) hp (by omega)
  have hlog : ∀ σ τ : Gal(Kbar/K), cyclotomicCharacter.log p K Kbar (σ * τ) =
      cyclotomicCharacter.log p K Kbar σ + cyclotomicCharacter.log p K Kbar τ := by
    have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hp0' : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hex : ∀ {u : ℤ_[p]}, ‖u - 1‖ < 1 → ∃ L : ℚ_[p],
        Tendsto (fun k : ℕ => ((u : ℚ_[p]) ^ p ^ k - 1) / (p : ℚ_[p]) ^ k) atTop (𝓝 L) := by
      intro u hu
      obtain ⟨x, hx⟩ : (p : ℤ_[p]) ∣ u - 1 := (PadicInt.norm_lt_one_iff_dvd _).1 hu
      have hj : ∀ k : ℕ, ∃ j : ℤ_[p], u ^ p ^ k = 1 + (p : ℤ_[p]) ^ (k + 1) * j := fun k => by
        induction k with
        | zero => exact ⟨x, by rw [pow_zero, pow_one, zero_add, pow_one, ← hx]; ring⟩
        | succ k ih =>
          obtain ⟨j, hj⟩ := ih
          obtain ⟨e, he⟩ := sq_dvd_add_pow_sub_sub ((p : ℤ_[p]) ^ (k + 1) * j) (1 : ℤ_[p]) p
          refine ⟨j + p ^ k * j ^ 2 * e, ?_⟩
          rw [pow_succ, pow_mul, hj]
          linear_combination he
      choose j hjeq using hj
      have hjQ : ∀ k, (u : ℚ_[p]) ^ p ^ k = 1 + (p : ℚ_[p]) ^ (k + 1) * j k := fun k => by
        have := congrArg ((↑) : ℤ_[p] → ℚ_[p]) (hjeq k)
        push_cast at this
        exact this
      have ha : ∀ k, ((u : ℚ_[p]) ^ p ^ k - 1) / (p : ℚ_[p]) ^ k = p * j k := fun k => by
        rw [hjQ, add_sub_cancel_left, div_eq_iff (pow_ne_zero _ hp0)]
        ring
      have hstep : ∀ k, ∃ e : ℤ_[p],
          (p : ℚ_[p]) * j (k + 1) - p * j k = p ^ (k + 1) * (j k ^ 2 * e) := fun k => by
        obtain ⟨e, he⟩ := sq_dvd_add_pow_sub_sub ((p : ℤ_[p]) ^ (k + 1) * j k) (1 : ℤ_[p]) p
        refine ⟨e, ?_⟩
        have h1 : (p : ℤ_[p]) ^ (k + 2) * (j (k + 1) - j k - p ^ k * (j k ^ 2 * e)) = 0 := by
          have h2 := hjeq (k + 1)
          rw [pow_succ, pow_mul, hjeq k] at h2
          linear_combination he - h2
        have h3 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hp0')
        have h4 := congrArg ((↑) : ℤ_[p] → ℚ_[p]) h3
        push_cast at h4
        linear_combination (p : ℚ_[p]) * h4
      have hcauchy : CauchySeq fun k => (p : ℚ_[p]) * j k := by
        refine cauchySeq_of_le_geometric ‖(p : ℚ_[p])‖ ‖(p : ℚ_[p])‖ Padic.norm_p_lt_one
          fun k => ?_
        obtain ⟨e, he⟩ := hstep k
        show dist ((p : ℚ_[p]) * j k) (p * j (k + 1)) ≤ _
        rw [dist_eq_norm, ← norm_neg, neg_sub, he, norm_mul, norm_mul, norm_pow, norm_pow,
          ← pow_succ', PadicInt.padic_norm_e_of_padicInt, PadicInt.padic_norm_e_of_padicInt]
        refine mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) ?_
        exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (PadicInt.norm_le_one _))
          (norm_nonneg _) (PadicInt.norm_le_one _)
      obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
      exact ⟨L, hL.congr fun k => (ha k).symm⟩
    have hmul : ∀ {a b La Lb : ℚ_[p]},
        Tendsto (fun k : ℕ => (a ^ p ^ k - 1) / (p : ℚ_[p]) ^ k) atTop (𝓝 La) →
        Tendsto (fun k : ℕ => (b ^ p ^ k - 1) / (p : ℚ_[p]) ^ k) atTop (𝓝 Lb) →
        Tendsto (fun k : ℕ => ((a * b) ^ p ^ k - 1) / (p : ℚ_[p]) ^ k) atTop
          (𝓝 (La + Lb)) := by
      intro a b La Lb ha hb
      have hpn : Tendsto (fun k : ℕ => (p : ℚ_[p]) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one
      have h := (ha.mul (hpn.mul hb)).add (ha.add hb)
      rw [zero_mul, mul_zero, zero_add] at h
      refine h.congr fun k => ?_
      have hq : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero _ hp0
      rw [mul_pow]
      field_simp
      ring
    have heq : ∀ (u : ℤ_[p]ˣ) {L : ℚ_[p]},
        Tendsto (fun k : ℕ => ((((u : ℤ_[p]) : ℚ_[p]) ^ (p - 1)) ^ p ^ k - 1) /
          (p : ℚ_[p]) ^ k) atTop (𝓝 L) →
        iwasawaLog p ((u : ℤ_[p]) : ℚ_[p]) = L / ((p - 1 : ℕ) : ℚ_[p]) := by
      intro u L hL
      have hpow : ∀ i : ℕ, Tendsto (fun k : ℕ =>
          (((((u : ℤ_[p]) : ℚ_[p]) ^ (p - 1)) ^ i) ^ p ^ k - 1) / (p : ℚ_[p]) ^ k) atTop
          (𝓝 (i * L)) := fun i => by
        induction i with
        | zero =>
          simp only [pow_zero, one_pow, sub_self, zero_div, Nat.cast_zero, zero_mul]
          exact tendsto_const_nhds
        | succ i ih =>
          rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
          exact hmul ih hL
      have hn : ‖((u : ℤ_[p]) : ℚ_[p])‖ = 1 := by
        rw [PadicInt.padic_norm_e_of_padicInt]
        exact PadicInt.isUnit_iff.mp u.isUnit
      have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
      rw [iwasawaLog]
      refine (tendsto_const_nhds.congr' ?_).limUnder_eq
      filter_upwards [eventually_ge_atTop (p - 1)] with m hm
      obtain ⟨i, hi⟩ := Nat.dvd_factorial hp1 hm
      have hi0 : (i : ℚ_[p]) ≠ 0 := by
        have : i ≠ 0 := by rintro rfl; exact m.factorial_ne_zero (by rw [hi, mul_zero])
        exact_mod_cast this
      have hp1' : ((p - 1 : ℕ) : ℚ_[p]) ≠ 0 := by exact_mod_cast hp1.ne'
      rw [hn, Real.logb_one, mul_zero, round_zero, zpow_zero, div_one, hi, pow_mul,
        padicLogOneUnit, (hpow i).limUnder_eq, Nat.cast_mul]
      field_simp
    have hferm : ∀ u : ℤ_[p]ˣ, ‖(u : ℤ_[p]) ^ (p - 1) - 1‖ < 1 := fun u => by
      have h0 : PadicInt.toZMod (u : ℤ_[p]) ≠ 0 := (u.isUnit.map PadicInt.toZMod).ne_zero
      have hm : (u : ℤ_[p]) ^ (p - 1) - 1 ∈
          RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
        rw [RingHom.mem_ker, map_sub, map_pow, ZMod.pow_card_sub_one_eq_one h0, map_one,
          sub_self]
      rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal] at hm
      exact PadicInt.mem_nonunits.1 hm
    intro σ τ
    obtain ⟨La, ha⟩ := hex (hferm (cyclotomicCharacter.galHom p K Kbar σ))
    obtain ⟨Lb, hb⟩ := hex (hferm (cyclotomicCharacter.galHom p K Kbar τ))
    push_cast at ha hb
    show iwasawaLog p (((cyclotomicCharacter.galHom p K Kbar (σ * τ) : ℤ_[p]) : ℚ_[p])) =
      iwasawaLog p ((cyclotomicCharacter.galHom p K Kbar σ : ℤ_[p]) : ℚ_[p]) +
        iwasawaLog p ((cyclotomicCharacter.galHom p K Kbar τ : ℤ_[p]) : ℚ_[p])
    rw [heq _ ha, heq _ hb, map_mul, heq _ (L := La + Lb) ?_, add_div]
    refine (hmul ha hb).congr fun k => ?_
    push_cast
    ring
  have hlog1 : cyclotomicCharacter.log p K Kbar 1 = 0 := by
    have h := hlog 1 1
    rw [mul_one] at h
    exact add_eq_left.mp h.symm
  have hU1 : U 1 = 1 := by
    have h := U.map_mul' 1 1
    rw [mul_one, one_smul] at h
    exact left_eq_mul.mp h
  have hnm : ∀ {A B : Matrix (Fin d) (Fin d) F} {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      (∀ i j, ‖A i j‖ ≤ a) → (∀ i j, ‖B i j‖ ≤ b) → ∀ i j, ‖(A * B) i j‖ ≤ a * b := by
    intro A B a b ha hb hA hB i j
    rw [Matrix.mul_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha hb) fun k _ => by
      rw [norm_mul]
      exact mul_le_mul (hA i k) (hB k j) (norm_nonneg _) ha
  have hsm : ∀ (σ : Gal(Kbar/K)) (M : Matrix (Fin d) (Fin d) F) (i j : Fin d),
      ‖((σ • M) - 1) i j‖ = ‖(M - 1) i j‖ := by
    intro σ M i j
    have h : ((σ • M) - 1) i j = σ • ((M - 1) i j) := by
      rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, smul_sub, Matrix.one_apply]
      split_ifs <;> simp only [smul_one, smul_zero]
    rw [h]
    simpa only [dist_zero_right, smul_zero] using dist_smul σ ((M - 1) i j) 0
  { carrier := {σ | ∀ i j, ‖((U σ : Matrix (Fin d) (Fin d) F) - 1) i j‖ ≤ ‖(p : F)‖ ^ n ∧
      ‖(cyclotomicCharacter.log p K Kbar σ • Φ) i j‖ ≤ ‖(p : F)‖ ^ n}
    mul_mem' := fun {σ τ} hσ hτ i j => by
      have hU : (U (σ * τ) : Matrix (Fin d) (Fin d) F) =
          (U σ : Matrix (Fin d) (Fin d) F) * σ • (U τ : Matrix (Fin d) (Fin d) F) := by
        rw [show U (σ * τ) = U σ * σ • U τ from U.map_mul' σ τ, Units.val_mul]
        rfl
      have hτ' : ∀ i j, ‖((σ • (U τ : Matrix (Fin d) (Fin d) F)) - 1) i j‖ ≤ ‖(p : F)‖ ^ n :=
        fun i j => by
          rw [hsm]
          exact (hτ i j).1
      have hXY := hnm hc0 hc0 (fun i j => (hσ i j).1) hτ' i j
      refine ⟨?_, ?_⟩
      · rw [hU, show ∀ A B : Matrix (Fin d) (Fin d) F,
          A * B - 1 = (A - 1) * (B - 1) + (A - 1) + (B - 1) from fun A B => by noncomm_ring,
          Matrix.add_apply, Matrix.add_apply]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (hτ' i j))
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (hσ i j).1)
        exact hXY.trans (by nlinarith)
      · rw [hlog, add_smul, Matrix.add_apply]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hσ i j).2 (hτ i j).2)
    one_mem' := fun i j => by
      refine ⟨?_, ?_⟩
      · rw [hU1, Units.val_one, sub_self, Matrix.zero_apply, norm_zero]
        exact hc0
      · rw [hlog1, zero_smul, Matrix.zero_apply, norm_zero]
        exact hc0
    inv_mem' := fun {σ} hσ i j => by
      have hinv : U σ⁻¹ = σ⁻¹ • (U σ)⁻¹ := by
        have h := U.map_mul' σ σ⁻¹
        rw [mul_inv_cancel] at h
        change U 1 = _ at h
        rw [hU1] at h
        rw [← eq_inv_of_mul_eq_one_right h.symm, inv_smul_smul]
      let _ : NormedAddCommGroup (Matrix (Fin d) (Fin d) F) := Matrix.normedAddCommGroup
      set A : Matrix (Fin d) (Fin d) F := ((U σ : GL (Fin d) F) : Matrix (Fin d) (Fin d) F)
      set Z : Matrix (Fin d) (Fin d) F :=
        (((U σ)⁻¹ : GL (Fin d) F) : Matrix (Fin d) (Fin d) F) - 1
      have hAZ : A * (Z + 1) = 1 := by
        rw [sub_add_cancel]
        exact (U σ).mul_inv
      have hZ : Z = -((A - 1) + (A - 1) * Z) := by
        have : Z + 1 - 1 = Z := by abel
        rw [← this]
        rw [show ∀ B : Matrix (Fin d) (Fin d) F,
          -((A - 1) + (A - 1) * (B - 1)) = 1 - A * B - 0 + B - 1 from fun B => by noncomm_ring,
          hAZ]
        abel
      have hm : ‖Z‖ ≤ max (‖(p : F)‖ ^ n) (‖(p : F)‖ ^ n * ‖Z‖) := by
        refine (Matrix.norm_le_iff (le_max_of_le_left hc0)).2 fun i j => ?_
        have hij : ‖Z i j‖ = ‖(A - 1) i j + ((A - 1) * Z) i j‖ := by
          conv_lhs => rw [hZ]
          rw [Matrix.neg_apply, norm_neg, Matrix.add_apply]
        rw [hij]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hσ i j).1
          (hnm hc0 (norm_nonneg Z) (fun i j => (hσ i j).1)
            (fun k l => Matrix.norm_entry_le_entrywise_sup_norm Z (i := k) (j := l)) i j))
      have hZc : ‖Z‖ ≤ ‖(p : F)‖ ^ n := by
        rcases le_max_iff.1 hm with h | h
        · exact h
        · nlinarith [norm_nonneg Z]
      refine ⟨?_, ?_⟩
      · rw [hinv, Units.coe_smul, hsm]
        exact (Matrix.norm_entry_le_entrywise_sup_norm Z).trans hZc
      · have h := hlog σ σ⁻¹
        rw [mul_inv_cancel, hlog1] at h
        rw [(neg_eq_of_add_eq_zero_right h.symm).symm, neg_smul, Matrix.neg_apply, norm_neg]
        exact (hσ i j).2 }

/-- `G_∞ = ⋂_{n ≥ 2} G_n` (3.13).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 52, proof of Theorem 3.30.
Catalogue: nt-con-filtration-gn-limit-g-and-quotient-p-adic-lie-group-g-in-the. -/
def limit : Subgroup Gal(Kbar/K) := ⨅ (n : ℕ) (hn : 2 ≤ n), level p U Φ n hn

/-- `G_1 = {σ | U_σ ≡ I mod p²}`, the neighbourhood of `1` the quotient is taken in: a subgroup
(the `U`-condition of `G_2`, i.e. `G_2` for `Φ = 0`).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 52, proof of Theorem 3.30.
Catalogue: nt-con-filtration-gn-limit-g-and-quotient-p-adic-lie-group-g-in-the. -/
def nbhd : Subgroup Gal(Kbar/K) :=
  have h : ∀ σ, σ ∈ level p U 0 2 le_rfl ↔
      ∀ i j, ‖((U σ : Matrix (Fin d) (Fin d) F) - 1) i j‖ ≤ ‖(p : F)‖ ^ 2 := fun σ =>
    ⟨fun hσ i j => (hσ i j).1, fun hσ i j => ⟨hσ i j, by
      rw [smul_zero, Matrix.zero_apply, norm_zero]
      positivity⟩⟩
  { carrier := {σ | ∀ i j, ‖((U σ : Matrix (Fin d) (Fin d) F) - 1) i j‖ ≤ ‖(p : F)‖ ^ 2}
    mul_mem' := fun {σ τ} hσ hτ => (h (σ * τ)).1 (mul_mem ((h σ).2 hσ) ((h τ).2 hτ))
    one_mem' := (h 1).1 (one_mem _)
    inv_mem' := fun {σ} hσ => (h σ⁻¹).1 (inv_mem ((h σ).2 hσ)) }

/-- `G^∨ = G_1/G_∞`, the quotient of `G_1` by `G_∞ ∩ G_1 = G_∞`; a group (Mathlib's quotient
group) when `G_∞` is normal in `G_1`, which the cocycle law alone does not give and enters as an
instance argument `[((limit p U Φ).subgroupOf (nbhd p U)).Normal]`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 52, proof of Theorem 3.30.
Catalogue: nt-con-filtration-gn-limit-g-and-quotient-p-adic-lie-group-g-in-the. -/
abbrev LieQuotient : Type _ := nbhd p U ⧸ (limit p U Φ).subgroupOf (nbhd p U)

/-- The Lie filtration `G_m^∨ = G_m/G_∞ ⊆ G^∨`, `m ≥ 2`: the image of `G_1 ∩ G_m`, a subgroup.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 52, proof of Theorem 3.30.
Catalogue: nt-con-filtration-gn-limit-g-and-quotient-p-adic-lie-group-g-in-the. -/
def LieQuotient.level [((limit p U Φ).subgroupOf (nbhd p U)).Normal] (m : ℕ) (hm : 2 ≤ m) :
    Subgroup (LieQuotient p U Φ) :=
  ((SenFiltration.level p U Φ m hm).subgroupOf (nbhd p U)).map (QuotientGroup.mk' _)

end SenFiltration

/-- A Tate–Sen quadruple `(G_0, χ, Λ̃, v)`: `G_0` profinite, `χ : G_0 → ℤ_p^×` continuous with open
image, `Λ̃` a (commutative) `ℤ_p`-algebra complete for `v : Λ̃ → ℝ ∪ {+∞}` with (i)–(iv), on which
`G_0` acts continuously preserving `v`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §3.4.1, p. 57, prose.
Catalogue: nt-con-tate-sen-quadruple-g-0-v. -/
structure TateSenQuadruple (G₀ Λ : Type*) [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀]
    [CompactSpace G₀] [T2Space G₀] [TotallyDisconnectedSpace G₀] [CommRing Λ] [Algebra ℤ_[p] Λ]
    [MulSemiringAction G₀ Λ] [SMulCommClass G₀ ℤ_[p] Λ] where
  /-- The character `χ`.
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §3.4.1, p. 57, prose.
  Catalogue: nt-con-tate-sen-quadruple-g-0-v. -/
  χ : G₀ →ₜ* ℤ_[p]ˣ
  /-- `χ` has open image.
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §3.4.1, p. 57, prose.
  Catalogue: nt-con-tate-sen-quadruple-g-0-v. -/
  isOpen_range : IsOpen (Set.range χ)
  /-- The valuation `v`.
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §3.4.1, p. 57, prose.
  Catalogue: nt-con-tate-sen-quadruple-g-0-v. -/
  v : Λ → WithTop ℝ
  /-- (i) `v(x) = +∞` iff `x = 0`.
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §3.4.1, p. 57, prose.
  Catalogue: nt-con-tate-sen-quadruple-g-0-v. -/
  v_eq_top_iff (x : Λ) : v x = ⊤ ↔ x = 0
  /-- (ii) `v(xy) ≥ v(x) + v(y)`.
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §3.4.1, p. 57, prose.
  Catalogue: nt-con-tate-sen-quadruple-g-0-v. -/
  v_mul (x y : Λ) : v x + v y ≤ v (x * y)
  /-- (iii) `v(x + y) ≥ min(v(x), v(y))`.
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §3.4.1, p. 57, prose.
  Catalogue: nt-con-tate-sen-quadruple-g-0-v. -/
  v_add (x y : Λ) : min (v x) (v y) ≤ v (x + y)
  /-- (iv) `v(p) > 0`.
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §3.4.1, p. 57, prose.
  Catalogue: nt-con-tate-sen-quadruple-g-0-v. -/
  v_p_pos : 0 < v (p : Λ)
  /-- (iv) `v(px) = v(p) + v(x)`.
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §3.4.1, p. 57, prose.
  Catalogue: nt-con-tate-sen-quadruple-g-0-v. -/
  v_p_mul (x : Λ) : v ((p : Λ) * x) = v p + v x
  /-- `Λ̃` is complete for `v`: `v`-Cauchy sequences converge.
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §3.4.1, p. 57, prose.
  Catalogue: nt-con-tate-sen-quadruple-g-0-v. -/
  complete (s : ℕ → Λ) : (∀ C : ℝ, ∃ N, ∀ m ≥ N, ∀ n ≥ N, (C : WithTop ℝ) ≤ v (s m - s n)) →
    ∃ x, ∀ C : ℝ, ∃ N, ∀ n ≥ N, (C : WithTop ℝ) ≤ v (s n - x)
  /-- `G_0` preserves `v`.
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §3.4.1, p. 57, prose.
  Catalogue: nt-con-tate-sen-quadruple-g-0-v. -/
  v_smul (g : G₀) (x : Λ) : v (g • x) = v x
  /-- The action is continuous for the `v`-topology.
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §3.4.1, p. 57, prose.
  Catalogue: nt-con-tate-sen-quadruple-g-0-v. -/
  continuous_orbit (x : Λ) (C : ℝ) : {g : G₀ | (C : WithTop ℝ) ≤ v (g • x - x)} ∈ 𝓝 1

namespace TateSenQuadruple

variable {p} {G₀ Λ : Type*} [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀]
  [CompactSpace G₀] [T2Space G₀] [TotallyDisconnectedSpace G₀] [CommRing Λ] [Algebra ℤ_[p] Λ]
  [MulSemiringAction G₀ Λ] [SMulCommClass G₀ ℤ_[p] Λ] (Q : TateSenQuadruple p G₀ Λ)

/-- `H_0 = ker χ`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §3.4.1, p. 57, prose.
Catalogue: nt-con-tate-sen-quadruple-g-0-v. -/
def ker : Subgroup G₀ := Q.χ.toMonoidHom.ker

/-- `Λ̃^H` for a subgroup `H ⊆ H_0`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 3.37.
Catalogue: nt-def-tate-sen-conditions. -/
def fixed (H : Subgroup Q.ker) : Set Λ := {x | ∀ h ∈ H, ((h : Q.ker) : G₀) • x = x}

/-- (TS1): for `C_1 > 0` and open `H_1 ⊆ H_2 ⊆ H_0` there is `α ∈ Λ̃^{H_1}`, `v(α) > -C_1`,
`Σ_{τ ∈ H_2/H_1} τ(α) = 1`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 3.37.
Catalogue: nt-def-tate-sen-conditions. -/
def TS1 : Prop :=
  ∀ C₁ : ℝ, 0 < C₁ → ∀ H₁ H₂ : Subgroup Q.ker, IsOpen (H₁ : Set Q.ker) → H₁ ≤ H₂ →
    ∃ α ∈ Q.fixed H₁, ((-C₁ : ℝ) : WithTop ℝ) < Q.v α ∧
      ∑ᶠ τ : H₂ ⧸ H₁.subgroupOf H₂, (((τ.out : H₂) : Q.ker) : G₀) • α = 1

/-- The conjugate `gHg⁻¹ ⊆ H_0` of `H ⊆ H_0` by `g ∈ G_0`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 3.37.
Catalogue: nt-def-tate-sen-conditions. -/
def conj (g : G₀) (H : Subgroup Q.ker) : Subgroup Q.ker :=
  ((H.map Q.ker.subtype).map (MulAut.conj g).toMonoidHom).subgroupOf Q.ker

/-- The data of (TS2), with its laws (a)–(e) on open `H ⊆ H_0`: `C_2 > 0`, `n(H)`, increasing
`Λ_{H,n} ⊆ Λ̃^H` and the normalised traces `R_{H,n} : Λ̃^H → Λ_{H,n}`, for `n ≥ n(H)`: `level`
and `trace` are total in `n`, and every law is imposed only for `n ≥ n(H)` (for `n(H_1)` and
`n(H_2)` in (a), for `n(H)` and `n(gHg⁻¹)` in (b)); the values below `n(H)` are unconstrained.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 3.37.
Catalogue: nt-def-tate-sen-conditions. -/
structure NormalizedTraces where
  /-- The constant `C_2 > 0`.
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 3.37.
  Catalogue: nt-def-tate-sen-conditions. -/
  C₂ : ℝ
  /-- `C_2 > 0`.
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 3.37.
  Catalogue: nt-def-tate-sen-conditions. -/
  C₂_pos : 0 < C₂
  /-- `n(H)`.
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 3.37.
  Catalogue: nt-def-tate-sen-conditions. -/
  n₀ : Subgroup Q.ker → ℕ
  /-- `Λ_{H,n}` (meaningful for `n ≥ n(H)`).
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 3.37.
  Catalogue: nt-def-tate-sen-conditions. -/
  level : Subgroup Q.ker → ℕ → Subalgebra ℤ_[p] Λ
  /-- `R_{H,n}` (meaningful for `n ≥ n(H)`).
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 3.37.
  Catalogue: nt-def-tate-sen-conditions. -/
  trace : Subgroup Q.ker → ℕ → Λ → Λ
  /-- `Λ_{H,n} ⊆ Λ̃^H` for `n ≥ n(H)`.
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 3.37.
  Catalogue: nt-def-tate-sen-conditions. -/
  level_le (H : Subgroup Q.ker) (n : ℕ) : IsOpen (H : Set Q.ker) → n₀ H ≤ n →
    (level H n : Set Λ) ⊆ Q.fixed H
  /-- `Λ_{H,n}` increases with `n ≥ n(H)`.
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 3.37.
  Catalogue: nt-def-tate-sen-conditions. -/
  level_mono (H : Subgroup Q.ker) : IsOpen (H : Set Q.ker) → MonotoneOn (level H) (Set.Ici (n₀ H))
  /-- (a) `Λ_{H_2,n} = (Λ_{H_1,n})^{H_2}` for `n ≥ n(H_1), n(H_2)`.
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 3.37.
  Catalogue: nt-def-tate-sen-conditions. -/
  level_eq (H₁ H₂ : Subgroup Q.ker) (n : ℕ) (x : Λ) : IsOpen (H₁ : Set Q.ker) → H₁ ≤ H₂ →
    max (n₀ H₁) (n₀ H₂) ≤ n → (x ∈ level H₂ n ↔ x ∈ level H₁ n ∧ x ∈ Q.fixed H₂)
  /-- (a) `R_{H_1,n} = R_{H_2,n}` on `Λ̃^{H_2}` for `n ≥ n(H_1), n(H_2)`.
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 3.37.
  Catalogue: nt-def-tate-sen-conditions. -/
  trace_eq (H₁ H₂ : Subgroup Q.ker) (n : ℕ) (x : Λ) : IsOpen (H₁ : Set Q.ker) → H₁ ≤ H₂ →
    max (n₀ H₁) (n₀ H₂) ≤ n → x ∈ Q.fixed H₂ → trace H₁ n x = trace H₂ n x
  /-- (b) `g(Λ_{H,n}) ⊆ Λ_{gHg⁻¹,n}` for `n ≥ n(H), n(gHg⁻¹)`.
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 3.37.
  Catalogue: nt-def-tate-sen-conditions. -/
  smul_mem_level (g : G₀) (H : Subgroup Q.ker) (n : ℕ) (x : Λ) : IsOpen (H : Set Q.ker) →
    max (n₀ H) (n₀ (Q.conj g H)) ≤ n → x ∈ level H n → g • x ∈ level (Q.conj g H) n
  /-- (b) `g ∘ R_{H,n} = R_{gHg⁻¹,n} ∘ g` for `n ≥ n(H), n(gHg⁻¹)`.
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 3.37.
  Catalogue: nt-def-tate-sen-conditions. -/
  smul_trace (g : G₀) (H : Subgroup Q.ker) (n : ℕ) (x : Λ) : IsOpen (H : Set Q.ker) →
    max (n₀ H) (n₀ (Q.conj g H)) ≤ n → x ∈ Q.fixed H →
      g • trace H n x = trace (Q.conj g H) n (g • x)
  /-- (c) `R_{H,n}` lands in `Λ_{H,n}` for `n ≥ n(H)`.
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 3.37.
  Catalogue: nt-def-tate-sen-conditions. -/
  trace_mem (H : Subgroup Q.ker) (n : ℕ) (x : Λ) : IsOpen (H : Set Q.ker) → n₀ H ≤ n →
    x ∈ Q.fixed H → trace H n x ∈ level H n
  /-- (c) `R_{H,n}` is additive for `n ≥ n(H)`.
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 3.37.
  Catalogue: nt-def-tate-sen-conditions. -/
  trace_add (H : Subgroup Q.ker) (n : ℕ) (x y : Λ) : IsOpen (H : Set Q.ker) → n₀ H ≤ n →
    x ∈ Q.fixed H → y ∈ Q.fixed H → trace H n (x + y) = trace H n x + trace H n y
  /-- (c) `R_{H,n}` is `Λ_{H,n}`-linear for `n ≥ n(H)`.
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 3.37.
  Catalogue: nt-def-tate-sen-conditions. -/
  trace_mul (H : Subgroup Q.ker) (n : ℕ) (a x : Λ) : IsOpen (H : Set Q.ker) → n₀ H ≤ n →
    a ∈ level H n → x ∈ Q.fixed H → trace H n (a * x) = a * trace H n x
  /-- (c) `R_{H,n}` is the identity on `Λ_{H,n}` for `n ≥ n(H)`.
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 3.37.
  Catalogue: nt-def-tate-sen-conditions. -/
  trace_of_mem (H : Subgroup Q.ker) (n : ℕ) (a : Λ) : IsOpen (H : Set Q.ker) → n₀ H ≤ n →
    a ∈ level H n → trace H n a = a
  /-- (d) `v(R_{H,n}(x)) ≥ v(x) - C_2` for `n ≥ n(H)`.
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 3.37.
  Catalogue: nt-def-tate-sen-conditions. -/
  v_trace (H : Subgroup Q.ker) (n : ℕ) (x : Λ) : IsOpen (H : Set Q.ker) → n₀ H ≤ n →
    x ∈ Q.fixed H → Q.v x ≤ Q.v (trace H n x) + (C₂ : WithTop ℝ)
  /-- (e) `R_{H,n}(x) → x`.
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 3.37.
  Catalogue: nt-def-tate-sen-conditions. -/
  tendsto_trace (H : Subgroup Q.ker) (x : Λ) : IsOpen (H : Set Q.ker) → x ∈ Q.fixed H →
    ∀ C : ℝ, ∃ N, ∀ n ≥ N, (C : WithTop ℝ) ≤ Q.v (trace H n x - x)

/-- (TS3) for traces `N`: some `C_3` such that for every open `G ⊆ G_0`, `H = G ∩ H_0`, there is
`n(G) ≥ n(H)` with `γ - 1` invertible on `X_{H,n} = (R_{H,n} - 1)Λ̃^H`, `v((γ-1)⁻¹x) ≥ v(x) - C_3`,
for `n ≥ n(G)` and `γ ∈ G` with `v_p(log χ(γ)) ≤ n`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 3.37.
Catalogue: nt-def-tate-sen-conditions. -/
def NormalizedTraces.TS3 (N : Q.NormalizedTraces) : Prop :=
  ∃ C₃ : ℝ, ∀ G : Subgroup G₀, IsOpen (G : Set G₀) → ∃ nG ≥ N.n₀ (G.subgroupOf Q.ker),
    ∀ n ≥ nG, ∀ γ ∈ G, Padic.addValuation (iwasawaLog p ((Q.χ γ : ℤ_[p]) : ℚ_[p])) ≤ n →
      let X := {y | ∃ z ∈ Q.fixed (G.subgroupOf Q.ker), y = N.trace (G.subgroupOf Q.ker) n z - z}
      (∀ y ∈ X, ∃ x ∈ X, γ • x - x = y ∧ Q.v y ≤ Q.v x + (C₃ : WithTop ℝ)) ∧
        ∀ x ∈ X, γ • x = x → x = 0

/-- Tate–Sen's conditions: (TS1), and normalised traces (TS2) satisfying (TS3).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 3.37.
Catalogue: nt-def-tate-sen-conditions. -/
def IsTateSen : Prop := Q.TS1 ∧ ∃ N : Q.NormalizedTraces, N.TS3

/-- `D_{H,n}(T) ⊆ Λ̃ ⊗ T` for `T` free over `ℤ_p`, `G ⊆ G_0` open, `H = G ∩ H_0`: a `Λ̃`-basis of
`Λ̃ ⊗ T`, fixed by `H`, in which each `γ ∈ G` has matrix `V_γ` over `Λ_{H,n}` with
`v(V_γ - 1) > C_3`; `D_{H,n}(T)` is the `Λ_{H,n}`-span of the basis.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Proposition 3.46.
Catalogue: nt-con-the-descended-lattice-d-h-n-t. -/
structure DescendedLattice (N : Q.NormalizedTraces) {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]
    [Module.Free ℤ_[p] T] [Module.Finite ℤ_[p] T] (ρ : Representation ℤ_[p] G₀ T)
    (G : Subgroup G₀) (n : ℕ) (C₃ : ℝ) where
  /-- The basis `e_1, …, e_d` of `Λ̃ ⊗ T`.
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Proposition 3.46.
  Catalogue: nt-con-the-descended-lattice-d-h-n-t. -/
  basis : Basis (Fin (finrank ℤ_[p] T)) Λ (Λ ⊗[ℤ_[p]] T)
  /-- `H` fixes the basis.
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Proposition 3.46.
  Catalogue: nt-con-the-descended-lattice-d-h-n-t. -/
  fixed (h : Q.ker) (i) : h ∈ G.subgroupOf Q.ker →
    (Representation.ofDistribMulAction ℤ_[p] G₀ Λ).tprod ρ h (basis i) = basis i
  /-- `V_γ` has entries in `Λ_{H,n}`.
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Proposition 3.46.
  Catalogue: nt-con-the-descended-lattice-d-h-n-t. -/
  mem_level (γ : G₀) (i j) : γ ∈ G → basis.repr
    ((Representation.ofDistribMulAction ℤ_[p] G₀ Λ).tprod ρ γ (basis j)) i ∈
      N.level (G.subgroupOf Q.ker) n
  /-- `v(V_γ - 1) > C_3`.
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Proposition 3.46.
  Catalogue: nt-con-the-descended-lattice-d-h-n-t. -/
  v_sub_one (γ : G₀) (i j) : γ ∈ G → (C₃ : WithTop ℝ) < Q.v (basis.repr
    ((Representation.ofDistribMulAction ℤ_[p] G₀ Λ).tprod ρ γ (basis j)) i - if i = j then 1 else 0)

/-- The set `D_{H,n}(T) = ⊕ Λ_{H,n} e_i`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Proposition 3.46.
Catalogue: nt-con-the-descended-lattice-d-h-n-t. -/
def DescendedLattice.carrier {N : Q.NormalizedTraces} {T : Type*} [AddCommGroup T]
    [Module ℤ_[p] T] [Module.Free ℤ_[p] T] [Module.Finite ℤ_[p] T] {ρ : Representation ℤ_[p] G₀ T}
    {G : Subgroup G₀} {n : ℕ} {C₃ : ℝ} (D : Q.DescendedLattice N ρ G n C₃) : Set (Λ ⊗[ℤ_[p]] T) :=
  {x | ∀ i, D.basis.repr x i ∈ N.level (G.subgroupOf Q.ker) n}

end TateSenQuadruple

namespace Representation

variable {p} {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar] (C : Type*) [Field C]
  [Algebra ℚ_[p] C] [MulSemiringAction Gal(Kbar/K) C] [SMulCommClass Gal(Kbar/K) ℚ_[p] C]
  {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] (ρ : Representation ℚ_[p] Gal(Kbar/K) V)

/-- `gr^i D_HT(V) = (C(i) ⊗ V)^{G_K}`, realised as `(C ⊗ (V ⊗ ℚ_p(χ^i)))^{G_K}`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 89, prose.
Catalogue: nt-con-grading-of-the-hodge-tate-module. -/
def hodgeTateGraded (i : ℤ) :=
  periodModule C (ρ.tprod (ofPadicCharacter (cyclotomicCharacter.galHom p K Kbar ^ i)))

/-- `gr^i D*_HT(V) = L_{ℚ_p}(V, C(i))^{G_K}`: the `f` with `χ(g)^i g(f(v)) = f(g v)`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 89, prose.
Catalogue: nt-con-dual-hodge-tate-module-gr-i-d-ht-v. -/
def dualHodgeTateGraded (i : ℤ) :
    Submodule (FixedPoints.subalgebra ℚ_[p] C Gal(Kbar/K)) (V →ₗ[ℚ_[p]] C) where
  carrier := {f | ∀ g v, (((cyclotomicCharacter.galHom p K Kbar ^ i) g : ℤ_[p]) : ℚ_[p]) • g • f v =
    f (ρ g v)}
  add_mem' hf hf' g v := by simp only [LinearMap.add_apply, smul_add, hf g v, hf' g v]
  zero_mem' g v := by simp only [LinearMap.zero_apply, smul_zero]
  smul_mem' s f hf g v := by
    simp only [LinearMap.smul_apply, Subalgebra.smul_def, smul_eq_mul, smul_mul', s.2 g]
    rw [← mul_smul_comm, hf g v]

/-- The Hodge–Tate number `h_i = dim_K (C(-i) ⊗ V)^{G_K} = dim_K gr^{-i} D_HT(V)`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 5.6.
Catalogue: nt-def-hodge-tate-weights-with-multiplicity. -/
def hodgeTateNumber (i : ℤ) : ℕ :=
  finrank (FixedPoints.subalgebra ℚ_[p] C Gal(Kbar/K)) (hodgeTateGraded C ρ (-i))

end Representation
