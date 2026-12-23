import Canon.NumberTheory.Automorphic.SemisimpleZeta
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.RiemannZeta

noncomputable section

open Representation Module Matrix

namespace SemisimpleZetaSanity

/-- `ℤ` acting on `ℂⁿ` by `g ↦ β^{-g}`: the arithmetic Frobenius `1` acts by `β⁻¹`, `Φ` by `β`. -/
def charRep (β : ℂ) (hβ : β ≠ 0) (n : ℕ) : Representation ℂ (Multiplicative ℤ) (Fin n → ℂ) where
  toFun g := β ^ (-Multiplicative.toAdd g) • 1
  map_one' := by simp
  map_mul' g h := LinearMap.ext fun v => by
    simp [zpow_add₀ hβ, smul_smul]

/-- The arithmetic Frobenius `1 ∈ ℤ`. -/
abbrev frob : Multiplicative ℤ := Multiplicative.ofAdd 1

/-- The dimensions `0, 0, 1` of `H^i_c` of the affine line. -/
def affineDim (i : Fin (2 * 1 + 1)) : ℕ := if (i : ℕ) = 2 then 1 else 0

/-- `u = (1 1; 0 1) ∈ SL₂(ℂ)`. -/
abbrev upperU : SpecialLinearGroup (Fin 2) ℂ := ⟨!![1, 1; 0, 1], by simp⟩

/-- The standard representation of `SL₂(ℂ)` on `ℂ²`. -/
def stdRep : Representation ℂ (SpecialLinearGroup (Fin 2) ℂ) (Fin 2 → ℂ) where
  toFun g := Matrix.toLin' (g : Matrix (Fin 2) (Fin 2) ℂ)
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' g h := by simp [Matrix.toLin'_mul, Module.End.mul_eq_comp]

/-- `N(x₀, x₁) = (x₁, 0)` on `ℂ²`. -/
def nilp : Module.End ℂ (Fin 2 → ℂ) :=
  LinearMap.single ℂ (fun _ : Fin 2 => ℂ) 0 ∘ₗ LinearMap.proj 1

/-- `t(σ) = b` for `σ = (0, b)` in the inertia `ker fst` of `ℤ × ℤ`. -/
def tameChar : (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ)).ker → ℂ :=
  fun σ => ((Multiplicative.toAdd (σ : Multiplicative ℤ × Multiplicative ℤ).2 : ℤ) : ℂ)

/-- A prime is nonzero. -/
instance (p : Nat.Primes) : NeZero (p : ℕ) := ⟨p.prop.ne_zero⟩

/-- The filtration `0 ⊂ W`, admissible for any `I` acting trivially. -/
def oneStep {Λ Γ W : Type*} [Field Λ] [Group Γ] [AddCommGroup W] [Module Λ W]
    (σ : Representation Λ Γ W) (I : Subgroup Γ) (hI : ∀ g ∈ I, σ g = 1) :
    σ.AdmissibleFiltration I where
  length := 1
  step := ![⊥, ⊤]
  monotone := Fin.monotone_iff_le_succ.2 fun i => by fin_cases i; simp
  step_zero := rfl
  step_last := rfl
  le_comap k g := by fin_cases k <;> simp
  finite_quotient := ⟨I, le_rfl, by rw [Subgroup.subgroupOf_self]; infer_instance,
    fun n hn k v _ => by simp [hI n hn]⟩

/-- `exp(Σ_{r ≥ 1} z^r / r) = (1 - z)⁻¹` for `‖z‖ < 1`. -/
theorem exp_tsum_taylor {z : ℂ} (hz : ‖z‖ < 1) :
    Complex.exp (∑' r : ℕ, z ^ (r + 1) / (r + 1 : ℂ)) = (1 - z)⁻¹ := by
  have h1 : 1 - z ≠ 0 := by
    intro h
    rw [(eq_of_sub_eq_zero h).symm, norm_one] at hz
    exact lt_irrefl _ hz
  rw [(Complex.hasSum_taylorSeries_neg_log' hz).tsum_eq, Complex.exp_neg, Complex.exp_log h1]

/-- `‖q^{-s}‖ < 1` for `q > 1`, `Re s > 0`. -/
theorem norm_cpow_neg_lt_one {q : ℕ} (hq : 1 < q) {s : ℂ} (hs : 0 < s.re) :
    ‖(q : ℂ) ^ (-s)‖ < 1 := by
  rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hq) (by linarith)

/-- A vector fixed by `g` is fixed by every `g^n`. -/
theorem apply_zpow_of_apply_eq {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V]
    [Module k V] (ρ : Representation k G V) {g : G} {v : V} (h : ρ g v = v) (n : ℤ) :
    ρ (g ^ n) v = v := by
  have hinv : ρ g⁻¹ v = v := by
    conv_lhs => rw [← h]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  refine Int.induction_on n (by simp) (fun i ih => ?_) fun i ih => ?_
  · rw [_root_.zpow_add_one, map_mul, Module.End.mul_apply, h, ih]
  · rw [_root_.zpow_sub_one, map_mul, Module.End.mul_apply, hinv, ih]

/-- A representation acting trivially has every vector invariant. -/
theorem invariants_eq_top {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V]
    [Module k V] (ρ : Representation k G V) (h : ∀ g, ρ g = 1) : invariants ρ = ⊤ :=
  eq_top_iff.2 fun v _ => (mem_invariants ρ v).2 fun g => by rw [h g, Module.End.one_apply]

/-- The trivial subgroup acts trivially. -/
theorem bot_trivial {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
    (ρ : Representation k G V) : ∀ g ∈ (⊥ : Subgroup G), ρ g = 1 := fun g hg => by
  rw [Subgroup.mem_bot.1 hg, map_one]

/-- `det(1 - q^{-s} ρ(Fr) | V^I)⁻¹ = (1 - q^{-s}α)^{-dim V^I}` when `V^I = J` and `Fr` acts on
`J` by `α`. -/
theorem inertiaLFactor_of_eigen {W V : Type*} [Group W] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ W V) (I : Subgroup W) (Fr : W) (q : ℕ)
    (s : ℂ) (J : Submodule ℂ V) (α : ℂ) (hJ : invariants (ρ.comp I.subtype) = J)
    (h : ∀ v ∈ J, ρ Fr v = α • v) :
    inertiaLFactor ρ I Fr q s = ((1 - (q : ℂ) ^ (-s) * α) ^ finrank ℂ J)⁻¹ := by
  subst hJ
  have hp : ∀ v ∈ invariants (ρ.comp I.subtype), ρ Fr v ∈ invariants (ρ.comp I.subtype) :=
    fun v hv => by rw [h v hv]; exact Submodule.smul_mem _ _ hv
  rw [inertiaLFactor, dif_pos hp]
  congr 1
  have : (1 - ((q : ℂ) ^ (-s)) • (ρ Fr).restrict hp) =
      (1 - (q : ℂ) ^ (-s) * α) • (1 : Module.End ℂ (invariants (ρ.comp I.subtype))) :=
    LinearMap.ext fun x => Subtype.ext <| by
      simp [LinearMap.restrict_apply, h x x.2, sub_smul, mul_smul]
  rw [this, LinearMap.det_smul, map_one, mul_one]

section General

variable {Λ Γ W : Type*} [Field Λ] [Group Γ] [AddCommGroup W] [Module Λ W]
  {ρ : Representation Λ Γ W} {I : Subgroup Γ}

/-- If `g` acts on `V` by a scalar `c`, it acts on every `gr_k` by `c`. -/
theorem graded_eq_of_eq_smul (F : ρ.AdmissibleFiltration I) (k : Fin F.length) (g : Γ) (c : Λ)
    (h : ρ g = c • 1) : F.graded k g = c • 1 := by
  apply Submodule.linearMap_qext
  ext w
  change Submodule.Quotient.mk (p := (F.step k.castSucc).comap (F.step k.succ).subtype)
      ((Representation.subrepresentation ρ (F.step k.succ) (F.le_comap k.succ) g) w) =
    c • Submodule.Quotient.mk (p := (F.step k.castSucc).comap (F.step k.succ).subtype) w
  rw [← Submodule.Quotient.mk_smul]
  congr 1
  ext
  simp [h]

/-- `dim Q/(P ∩ Q) + dim P = dim Q` for `P ≤ Q`. -/
theorem finrank_quotient_comap_subtype_add [FiniteDimensional Λ W] {P Q : Submodule Λ W}
    (h : P ≤ Q) : finrank Λ (Q ⧸ P.comap Q.subtype) + finrank Λ P = finrank Λ Q := by
  rw [← (Submodule.comapSubtypeEquivOfLe h).finrank_eq]
  exact Submodule.finrank_quotient_add_finrank _

/-- If `Φ` acts by a scalar `c` then `Tr^ss(Φ) = Σ_k c · dim gr_k^I`. -/
theorem semisimpleTrace_eq_of_eq_smul [CharZero Λ] [FiniteDimensional Λ W] [I.Normal]
    (F : ρ.AdmissibleFiltration I) (Φ : Γ) (c : Λ) (h : ρ Φ = c • 1) :
    F.semisimpleTrace Φ =
      ∑ k, c * finrank Λ (Representation.invariants ((F.graded k).comp I.subtype)) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  have hg := graded_eq_of_eq_smul F k Φ c h
  have hi : (F.graded k).toInvariants I Φ = c • 1 := by
    ext ⟨x, hx⟩
    simp [hg]
  rw [hi, map_smul, LinearMap.trace_one, smul_eq_mul]

/-- If `I` acts trivially on `gr_k`, then `dim gr_k^I + dim V_k = dim V_{k+1}`. -/
theorem finrank_invariants_of_trivial [FiniteDimensional Λ W] (F : ρ.AdmissibleFiltration I)
    (k : Fin F.length) (h : ∀ g ∈ I, F.graded k g = 1) :
    finrank Λ (Representation.invariants ((F.graded k).comp I.subtype)) +
      finrank Λ (F.step k.castSucc) = finrank Λ (F.step k.succ) := by
  have htop : Representation.invariants ((F.graded k).comp I.subtype) = ⊤ := by
    ext x
    simp only [Submodule.mem_top, iff_true, Representation.mem_invariants]
    rintro ⟨g, hg⟩
    simp [h g hg]
  rw [htop, finrank_top]
  exact finrank_quotient_comap_subtype_add (F.monotone (Fin.castSucc_le_succ k))

/-- `Tr^ss(Φ) = c · dim W` for the one-step filtration and `Φ` acting by `c`. -/
theorem oneStep_semisimpleTrace [CharZero Λ] [FiniteDimensional Λ W] [I.Normal]
    (σ : Representation Λ Γ W) (hI : ∀ g ∈ I, σ g = 1) (Φ : Γ) (c : Λ) (h : σ Φ = c • 1) :
    (oneStep σ I hI).semisimpleTrace Φ = c * finrank Λ W := by
  rw [semisimpleTrace_eq_of_eq_smul _ Φ c h]
  change ∑ k : Fin 1, _ = _
  rw [Fin.sum_univ_one]
  have hq := finrank_invariants_of_trivial (oneStep σ I hI) (0 : Fin 1) fun g hg =>
    (graded_eq_of_eq_smul _ _ g 1 (by rw [hI g hg, one_smul])).trans (one_smul _ _)
  rw [show finrank Λ ((oneStep σ I hI).step (Fin.castSucc (0 : Fin 1))) = 0 from finrank_bot Λ W,
    show finrank Λ ((oneStep σ I hI).step (Fin.succ (0 : Fin 1))) = finrank Λ W from
      finrank_top Λ W, add_zero] at hq
  rw [hq]

end General

/-- `Φ^m = frob^{-m}` acts by `β^m`. -/
theorem charRep_frobInv_pow (β : ℂ) (hβ : β ≠ 0) (n m : ℕ) :
    charRep β hβ n (frob⁻¹ ^ m) = β ^ m • 1 := by
  simp [charRep]

/-- `Tr^ss(Φ^m) = β^m n` on `ℂⁿ` with the one-step filtration. -/
theorem oneStep_charRep_trace (β : ℂ) (hβ : β ≠ 0) (n m : ℕ) (I : Subgroup (Multiplicative ℤ))
    (hI : ∀ g ∈ I, charRep β hβ n g = 1) :
    (oneStep (charRep β hβ n) I hI).semisimpleTrace (frob⁻¹ ^ m) = β ^ m * n := by
  rw [oneStep_semisimpleTrace _ hI _ _ (charRep_frobInv_pow β hβ n m), finrank_fin_fun]

/-- The inertia `ker id` of `ℤ` acts trivially. -/
theorem idKer_trivial (β : ℂ) (hβ : β ≠ 0) (n : ℕ) :
    ∀ g ∈ (MonoidHom.id (Multiplicative ℤ)).ker, charRep β hβ n g = 1 := fun g hg => by
  rw [show g = 1 from hg, map_one]

/-- On the vectors `(x, 0)`, `u` acts trivially; `V^{⟨u⟩} = ℂ e₀` for the standard
representation. -/
theorem invariants_stdRep_snd (S : Subgroup (Multiplicative ℤ × SpecialLinearGroup (Fin 2) ℂ))
    (h1 : ((1 : Multiplicative ℤ), upperU) ∈ S) (h2 : ∀ g ∈ S, g.2 ∈ Subgroup.zpowers upperU) :
    invariants ((stdRep.comp (MonoidHom.snd _ _)).comp S.subtype) = ℂ ∙ Pi.single 0 1 := by
  have hu : ∀ v : Fin 2 → ℂ, stdRep upperU v = ![v 0 + v 1, v 1] := fun v => by
    ext i; fin_cases i <;> simp [stdRep, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ext v
  rw [mem_invariants, Submodule.mem_span_singleton]
  constructor
  · intro hv
    have h := congrFun (hv ⟨_, h1⟩) 0
    change stdRep upperU v 0 = v 0 at h
    rw [hu] at h
    refine ⟨v 0, funext fun i => ?_⟩
    fin_cases i
    · simp
    · simp only [cons_val_zero, add_eq_left, Fin.mk_one, Pi.smul_apply, ne_eq, one_ne_zero,
        not_false_eq_true, Pi.single_eq_of_ne, smul_eq_mul, mul_zero] at h ⊢
      exact h.symm
  · rintro ⟨a, rfl⟩ ⟨g, hg⟩
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (h2 g hg)
    change stdRep g.2 _ = _
    rw [← hn]
    refine apply_zpow_of_apply_eq stdRep ?_ n
    rw [hu]
    ext i; fin_cases i <;> simp

/-- The local factor at `Φ = frob⁻¹` acting by `β` on `ℂⁿ`, no inertia: `(1 - q^{-s}β)^{-n}`. -/
theorem inertiaLFactor_charRep (β : ℂ) (hβ : β ≠ 0) (n q : ℕ) (s : ℂ) :
    inertiaLFactor (charRep β hβ n) ⊥ frob⁻¹ q s = ((1 - (q : ℂ) ^ (-s) * β) ^ n)⁻¹ := by
  rw [inertiaLFactor_of_eigen _ _ _ _ _ ⊤ β
    (invariants_eq_top _ fun g => bot_trivial (charRep β hβ n) g g.2) fun v _ => by simp [charRep],
    finrank_top, finrank_fin_fun]

/-- The affine line over `𝔽₃` at `s = 0`: `Z(0, 𝔸¹) = (1 - 3)⁻¹ = -1/2`. -/
theorem hasseWeilLocalFactor_affineLine :
    hasseWeilLocalFactor ⊥ frob 3 (d := 1) (fun i => charRep 3 three_ne_zero (affineDim i)) 0 =
      -1 / 2 := by
  simp only [hasseWeilLocalFactor, inertiaLFactor_charRep]
  show ∏ i : Fin 3, _ = _
  rw [Fin.prod_univ_three]
  norm_num [affineDim]

/-- The point over `𝔽_q`: `Z_p(s, pt) = (1 - q^{-s})⁻¹`. -/
theorem hasseWeilLocalFactor_point (q : ℕ) (s : ℂ) :
    hasseWeilLocalFactor ⊥ frob q (d := 0) (fun _ => charRep 1 one_ne_zero 1) s =
      (1 - (q : ℂ) ^ (-s))⁻¹ := by
  simp only [hasseWeilLocalFactor, inertiaLFactor_charRep]
  show ∏ i : Fin 1, _ = _
  rw [Fin.prod_univ_one]
  simp

/-- `ρ_λ(Φ⁻¹σ) = 1 + N` for `σ = (0, 1)`, `t(σ) = 1`: `e₁ ↦ e₀ + e₁`. -/
theorem lAdicAvatar_frob_mul_inertia :
    lAdicAvatar (Representation.trivial ℂ (Multiplicative ℤ × Multiplicative ℤ) (Fin 2 → ℂ))
      nilp (MonoidHom.fst _ _) (frob, 1) rfl tameChar (frob, frob) (Pi.single 1 1) = ![1, 1] := by
  ext i
  fin_cases i <;>
    simp [lAdicAvatar, Finset.sum_range_succ, nilp, tameChar]

/-- With `N = 0` the avatar is `ρ` itself (unramified-monodromy case). -/
theorem lAdicAvatar_zero_monodromy {Λ W V : Type*} [Field Λ] [Group W] [AddCommGroup V]
    [Module Λ V] [FiniteDimensional Λ V] (ρ : Representation Λ W V) (ν : W →* Multiplicative ℤ)
    (Frob : W) (hFrob : ν Frob = Multiplicative.ofAdd 1) (t : ν.ker → Λ) (w : W) :
    lAdicAvatar ρ 0 ν Frob hFrob t w = ρ w := by
  rcases Nat.eq_zero_or_pos (finrank Λ V) with h | h
  · have : Subsingleton V := Module.finrank_zero_iff.1 h
    exact LinearMap.ext fun v => Subsingleton.elim _ _
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    simp [lAdicAvatar, hn, Finset.sum_range_succ']

/-- The Steinberg parameter at `q = 4`, `s = 0`: `L = (1 - 4^{-1/2})⁻¹ = 2`. -/
theorem localLanglandsLFactor_steinberg :
    localLanglandsLFactor stdRep (MonoidHom.snd (Multiplicative ℤ) _) ⊥ frob 4 0 = 2 := by
  have h4 : ((Real.sqrt 4 : ℝ) : ℂ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  refine (inertiaLFactor_of_eigen _ _ _ _ _ (ℂ ∙ Pi.single 0 1) (1 / 2)
    (invariants_stdRep_snd _ ?_ ?_) ?_).trans ?_
  · exact Subgroup.mem_prod.2 ⟨Subgroup.one_mem _, Subgroup.mem_zpowers _⟩
  · exact fun g hg => (Subgroup.mem_prod.1 hg).2
  · intro v hv
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
    ext i
    fin_cases i
    · simp only [stdRep, Nat.cast_ofNat, h4, MonoidHom.coe_comp, MonoidHom.coe_mk, OneHom.coe_mk,
        MonoidHom.coe_snd, Function.comp_apply, Fin.zero_eta, map_smul, toLin'_apply, mulVec_single,
        MulOpposite.op_one, one_smul, Pi.smul_apply, col_apply, of_apply, cons_val', cons_val_zero,
        cons_val_fin_one, smul_eq_mul, one_div, Pi.single_eq_same, mul_one]
      ring
    · simp [stdRep, h4]
  · rw [finrank_span_singleton (fun h => by simpa using congrFun h 0)]
    norm_num

/-- An unramified character `Φ ↦ 3` (geometric Frobenius): `L = (1 - 3q^{-s})⁻¹`. -/
theorem localLanglandsLFactor_unramified (q : ℕ) [NeZero q] (s : ℂ) :
    localLanglandsLFactor (charRep 3 three_ne_zero 1)
      (MonoidHom.fst _ (SpecialLinearGroup (Fin 2) ℂ)) ⊥ frob q s = (1 - (q : ℂ) ^ (-s) * 3)⁻¹ := by
  refine (inertiaLFactor_of_eigen _ _ _ _ _ ⊤ 3 (invariants_eq_top _ fun g => ?_)
    fun v _ => ?_).trans ?_
  · change charRep 3 three_ne_zero 1 g.1.1 = 1
    rw [Subgroup.mem_bot.1 (Subgroup.mem_prod.1 g.2).1, map_one]
  · simp [charRep]
  · rw [finrank_top, finrank_fin_fun, pow_one]

/-- The trivial parameter: `L = (1 - q^{-s})⁻¹`. -/
theorem localLanglandsLFactor_trivial (q : ℕ) [NeZero q] (s : ℂ) :
    localLanglandsLFactor (Representation.trivial ℂ Unit (Fin 1 → ℂ))
      (1 : Multiplicative ℤ × SpecialLinearGroup (Fin 2) ℂ →* Unit) ⊥ frob q s =
      (1 - (q : ℂ) ^ (-s))⁻¹ := by
  refine (inertiaLFactor_of_eigen _ _ _ _ _ ⊤ 1 (invariants_eq_top _ fun g => rfl)
    fun v _ => by simp).trans ?_
  rw [finrank_top, finrank_fin_fun, pow_one, mul_one]

/-- Trivial parameters at the primes and no archimedean factor: `L = ζ` for `Re s > 1`. -/
theorem automorphicLFunction_trivial_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    localLanglandsAutomorphicLFunction (W := fun _ : Nat.Primes => Multiplicative ℤ)
      (Representation.trivial ℂ Unit (Fin 1 → ℂ)) (fun _ => 1) (fun _ => ⊥) (fun _ => frob)
      (fun p => (p : ℕ)) (fun _ => 1) s = riemannZeta s := by
  simp only [localLanglandsAutomorphicLFunction, localLanglandsLFactor_trivial, one_mul]
  exact riemannZeta_eulerProduct_tprod hs

/-- With `Γ_ℝ(s) = π^{-s/2}Γ(s/2)` at infinity: `L = Λ(s)`, the completed zeta, for `Re s > 1`. -/
theorem automorphicLFunction_trivial_eq_completedRiemannZeta {s : ℂ} (hs : 1 < s.re) :
    localLanglandsAutomorphicLFunction (W := fun _ : Nat.Primes => Multiplicative ℤ)
      (Representation.trivial ℂ Unit (Fin 1 → ℂ)) (fun _ => 1) (fun _ => ⊥) (fun _ => frob)
      (fun p => (p : ℕ)) Complex.Gammaℝ s = completedRiemannZeta s := by
  simp only [localLanglandsAutomorphicLFunction, localLanglandsLFactor_trivial]
  rw [riemannZeta_eulerProduct_tprod hs, riemannZeta_def_of_ne_zero
    (fun h => by rw [h, Complex.zero_re] at hs; linarith),
    mul_div_cancel₀ _ (Complex.Gammaℝ_ne_zero_of_re_pos (by linarith))]

/-- If `Σ_i (-1)^i Tr^ss(Φ^r; H^i) = β^r` for all `r ≥ 1` and `‖β q^{-s}‖ < 1`, then
`Z_p^ss(s) = (1 - β q^{-s})⁻¹`. -/
theorem semisimpleLocalZeta_eq_of_traces {Γ : Type*} [Group Γ] (I : Subgroup Γ) [I.Normal]
    (Frob : Γ) (q : ℕ) {d : ℕ} {H : Fin (2 * d + 1) → Type*} [∀ i, AddCommGroup (H i)]
    [∀ i, Module ℂ (H i)] {ρ : ∀ i, Representation ℂ Γ (H i)}
    (F : ∀ i, (ρ i).AdmissibleFiltration I) (s β : ℂ)
    (h : ∀ r : ℕ, ∑ i : Fin (2 * d + 1),
      (-1 : ℂ) ^ (i : ℕ) * (F i).semisimpleTrace (Frob⁻¹ ^ (r + 1)) = β ^ (r + 1))
    (hβ : ‖β * (q : ℂ) ^ (-s)‖ < 1) :
    semisimpleLocalZeta I Frob q F s = (1 - β * (q : ℂ) ^ (-s))⁻¹ := by
  rw [semisimpleLocalZeta]
  simp_rw [h, ← mul_pow]
  exact exp_tsum_taylor hβ

/-- `3^{-2} = 1/9`. -/
theorem three_cpow_neg_two : ((3 : ℕ) : ℂ) ^ (-(2 : ℂ)) = 1 / 9 := by
  rw [Complex.cpow_neg, Nat.cast_ofNat, Complex.cpow_two]; norm_num

/-- The affine line over `𝔽₃` at `s = 2`: `Z^ss(2, 𝔸¹) = (1 - 3·3^{-2})⁻¹ = 3/2`. -/
theorem semisimpleLocalZeta_affineLine :
    semisimpleLocalZeta ⊥ frob 3 (d := 1)
      (fun i => oneStep (charRep 3 three_ne_zero (affineDim i)) ⊥ (bot_trivial _)) 2 = 3 / 2 := by
  refine (semisimpleLocalZeta_eq_of_traces _ _ _ _ _ 3 (fun r => ?_) ?_).trans ?_
  · show ∑ i : Fin 3, _ = _
    rw [Fin.sum_univ_three]
    simp only [oneStep_charRep_trace]
    simp [affineDim]
  · rw [three_cpow_neg_two]; norm_num
  · rw [three_cpow_neg_two]; norm_num

/-- The same value written through `Complex.exp`: `Z^ss(2, 𝔸¹) = exp(-log(2/3))`. -/
theorem semisimpleLocalZeta_affineLine_exp :
    semisimpleLocalZeta ⊥ frob 3 (d := 1)
      (fun i => oneStep (charRep 3 three_ne_zero (affineDim i)) ⊥ (bot_trivial _)) 2 =
      Complex.exp (-Complex.log (2 / 3)) := by
  rw [semisimpleLocalZeta_affineLine, Complex.exp_neg, Complex.exp_log (by norm_num)]
  norm_num

/-- The point over `ℚ`: `Z^ss(s, pt) = ζ(s)` for `Re s > 1`. -/
theorem semisimpleZeta_point_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    semisimpleZeta (Γ := fun _ : Nat.Primes => Multiplicative ℤ) (fun _ => ⊥) (fun _ => frob)
      (fun p => (p : ℕ)) (d := 0) (H := fun _ _ => Fin 1 → ℂ)
      (fun _ _ => oneStep (charRep 1 one_ne_zero 1) ⊥ (bot_trivial _)) s = riemannZeta s := by
  rw [← riemannZeta_eulerProduct_tprod hs, semisimpleZeta]
  refine tprod_congr fun p => ?_
  refine (semisimpleLocalZeta_eq_of_traces _ _ _ _ s 1 (fun r => ?_) ?_).trans (by rw [one_mul])
  · show ∑ i : Fin 1, _ = _
    simp only [Fin.sum_univ_one, oneStep_charRep_trace]
    simp
  · rw [one_mul]
    exact norm_cpow_neg_lt_one p.prop.one_lt (by linarith)

/-- The empty variety (all `H^i_c = 0`): `Z^ss = 1`. -/
theorem semisimpleZeta_empty (s : ℂ) :
    semisimpleZeta (Γ := fun _ : Nat.Primes => Multiplicative ℤ) (fun _ => ⊥) (fun _ => frob)
      (fun p => (p : ℕ)) (d := 0) (H := fun _ _ => Fin 0 → ℂ)
      (fun _ _ => oneStep (charRep 1 one_ne_zero 0) ⊥ (bot_trivial _)) s = 1 := by
  simp only [semisimpleZeta, semisimpleLocalZeta, oneStep_charRep_trace]
  simp

/-- An unramified `(ρ, 0)` is its own ℓ-adic avatar. -/
theorem charRep_eq_lAdicAvatar (β : ℂ) (hβ : β ≠ 0) (n : ℕ) :
    ⇑(charRep β hβ n) = lAdicAvatar (charRep β hβ n) 0 (MonoidHom.id _) frob rfl 0 :=
  funext fun w => (lAdicAvatar_zero_monodromy _ _ _ _ _ w).symm

/-- If `Tr^ss(ρ_λ(Φ^r)) = β^r` for all `r ≥ 1` and `‖β q^{-s}‖ < 1`, then
`L^ss(s) = (1 - β q^{-s})⁻¹`. -/
theorem semisimpleLocalLFunction_eq_of_traces {W V : Type*} [Group W] [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ W V) (N : Module.End ℂ V) (ν : W →* Multiplicative ℤ)
    (Frob : W) (hFrob : ν Frob = Multiplicative.ofAdd 1) (t : ν.ker → ℂ)
    {ρl : Representation ℂ W V} (hρl : ⇑ρl = lAdicAvatar ρ N ν Frob hFrob t)
    (F : ρl.AdmissibleFiltration ν.ker) (q : ℕ) (s β : ℂ)
    (h : ∀ r : ℕ, F.semisimpleTrace (Frob⁻¹ ^ (r + 1)) = β ^ (r + 1))
    (hβ : ‖β * (q : ℂ) ^ (-s)‖ < 1) :
    semisimpleLocalLFunction ρ N ν Frob hFrob t hρl F q s = (1 - β * (q : ℂ) ^ (-s))⁻¹ := by
  rw [semisimpleLocalLFunction]
  simp_rw [h, ← mul_pow]
  exact exp_tsum_taylor hβ

/-- The unramified character `Φ ↦ 3` at `q = 3`, `s = 2`: `L^ss = (1 - 1/3)⁻¹ = 3/2`. -/
theorem semisimpleLocalLFunction_unramified :
    semisimpleLocalLFunction (charRep 3 three_ne_zero 1) 0 (MonoidHom.id _) frob rfl 0
      (charRep_eq_lAdicAvatar 3 three_ne_zero 1) (oneStep _ _ (idKer_trivial _ _ _)) 3 2 =
      3 / 2 := by
  refine (semisimpleLocalLFunction_eq_of_traces _ _ _ _ _ _ _ _ _ _ 3 (fun r => ?_) ?_).trans ?_
  · rw [oneStep_charRep_trace]; simp
  · rw [three_cpow_neg_two]; norm_num
  · rw [three_cpow_neg_two]; norm_num

/-- The same value written through `Complex.exp`: `exp(-log(2/3))`. -/
theorem semisimpleLocalLFunction_unramified_exp :
    semisimpleLocalLFunction (charRep 3 three_ne_zero 1) 0 (MonoidHom.id _) frob rfl 0
      (charRep_eq_lAdicAvatar 3 three_ne_zero 1) (oneStep _ _ (idKer_trivial _ _ _)) 3 2 =
      Complex.exp (-Complex.log (2 / 3)) := by
  rw [semisimpleLocalLFunction_unramified, Complex.exp_neg, Complex.exp_log (by norm_num)]
  norm_num

/-- The trivial character at `q > 1`, `Re s > 0`: `L^ss = (1 - q^{-s})⁻¹`. -/
theorem semisimpleLocalLFunction_trivial {q : ℕ} (hq : 1 < q) {s : ℂ} (hs : 0 < s.re) :
    semisimpleLocalLFunction (charRep 1 one_ne_zero 1) 0 (MonoidHom.id _) frob rfl 0
      (charRep_eq_lAdicAvatar 1 one_ne_zero 1) (oneStep _ _ (idKer_trivial _ _ _)) q s =
      (1 - (q : ℂ) ^ (-s))⁻¹ := by
  refine (semisimpleLocalLFunction_eq_of_traces _ _ _ _ _ _ _ _ _ _ 1 (fun r => ?_) ?_).trans
    (by rw [one_mul])
  · rw [oneStep_charRep_trace]; simp
  · rw [one_mul]; exact norm_cpow_neg_lt_one hq hs

/-- Trivial characters at the primes, no archimedean factor: `L^ss = ζ` for `Re s > 1`. -/
theorem semisimpleAutomorphicLFunction_trivial_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    semisimpleAutomorphicLFunction (W := fun _ : Nat.Primes => Multiplicative ℤ)
      (fun _ => charRep 1 one_ne_zero 1) (fun _ => 0) (fun _ => MonoidHom.id _) (fun _ => frob)
      (fun _ => rfl) (fun _ => 0) (fun _ => charRep_eq_lAdicAvatar 1 one_ne_zero 1)
      (fun _ => oneStep _ _ (idKer_trivial _ _ _)) (fun p => (p : ℕ)) (fun _ => 1) s =
      riemannZeta s := by
  rw [semisimpleAutomorphicLFunction, one_mul, ← riemannZeta_eulerProduct_tprod hs]
  exact tprod_congr fun p => semisimpleLocalLFunction_trivial p.prop.one_lt (by linarith)

/-- With `Γ_ℝ` at infinity: `L^ss = Λ(s)`, the completed zeta, for `Re s > 1`. -/
theorem semisimpleAutomorphicLFunction_trivial_eq_completedRiemannZeta {s : ℂ} (hs : 1 < s.re) :
    semisimpleAutomorphicLFunction (W := fun _ : Nat.Primes => Multiplicative ℤ)
      (fun _ => charRep 1 one_ne_zero 1) (fun _ => 0) (fun _ => MonoidHom.id _) (fun _ => frob)
      (fun _ => rfl) (fun _ => 0) (fun _ => charRep_eq_lAdicAvatar 1 one_ne_zero 1)
      (fun _ => oneStep _ _ (idKer_trivial _ _ _)) (fun p => (p : ℕ)) Complex.Gammaℝ s =
      completedRiemannZeta s := by
  rw [semisimpleAutomorphicLFunction, tprod_congr fun p : Nat.Primes =>
    semisimpleLocalLFunction_trivial p.prop.one_lt (by linarith), riemannZeta_eulerProduct_tprod hs,
    riemannZeta_def_of_ne_zero (fun h => by rw [h, Complex.zero_re] at hs; linarith),
    mul_div_cancel₀ _ (Complex.Gammaℝ_ne_zero_of_re_pos (by linarith))]

end SemisimpleZetaSanity
