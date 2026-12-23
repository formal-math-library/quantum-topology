import Canon.NumberTheory.PAdicHodge.DeRhamPeriodRing.Filtration
import Canon.NumberTheory.ArithmeticDuality.Torsion
import Canon.RingTheory.Perfectoid.Tilt.Sequence
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

namespace FiltrationSanity

open Filter WittVector TensorProduct

section PadicLog

variable {O A : Type*} [CommRing O] [CommRing A] [Algebra O A] [Algebra ℚ A] [TopologicalSpace A]
  [T2Space A]

/-- `log a = 0` when `a = [ā]` is its own Teichmüller representative (then `a⁺ = 1`).
Catalogue: nt-def-p-adic-logarithm. -/
theorem padicLog_eq_zero_of_teichmuller (I : Ideal O) (τ : O ⧸ I →* O) (a : Oˣ)
    (ha : (a : O) = τ (Ideal.Quotient.mk I a)) : a.padicLog (A := A) I τ = 0 := by
  have h1 : (a : O) * τ (Ideal.Quotient.mk I ((a⁻¹ : Oˣ) : O)) = 1 := by
    rw [ha, ← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  unfold Units.padicLog
  simp only [h1, sub_self, map_zero, pow_succ, mul_zero, Finset.sum_const_zero]
  exact tendsto_const_nhds.limUnder_eq

local notation "𝔻" => TrivSqZeroExt ℚ ℚ
local notation "𝔢" => (TrivSqZeroExt.inr (1 : ℚ) : TrivSqZeroExt ℚ ℚ)

/-- The unit `1 + e` of `ℚ[e]`, with inverse `1 - e`. -/
def onePlusE : 𝔻ˣ where
  val := 1 + 𝔢
  inv := 1 - 𝔢
  val_inv := by
    rw [add_mul, one_mul, mul_sub, mul_one, TrivSqZeroExt.inr_mul_inr, sub_zero, sub_add_cancel]
  inv_val := by
    rw [sub_mul, one_mul, mul_add, mul_one, TrivSqZeroExt.inr_mul_inr, add_zero,
      add_sub_cancel_right]

/-- The Teichmüller section `ℚ[e]/(e) → ℚ[e]`, `x̄ ↦ x.fst`. -/
def constSection : 𝔻 ⧸ Ideal.span {𝔢} →* 𝔻 :=
  (Ideal.Quotient.lift _ ((algebraMap ℚ 𝔻).comp (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom)
    fun a ha => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
        TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inr, mul_zero,
        map_zero]).toMonoidHom

private theorem constSection_mk (x : 𝔻) :
    constSection (Ideal.Quotient.mk _ x) = algebraMap ℚ 𝔻 x.fst := rfl

variable [TopologicalSpace 𝔻] [T2Space 𝔻]

/-- Example `ℚ[e]`, `I = (e)`, `[x̄] = x.fst`: `(1 + e)⁺ = 1 + e` and `log(1 + e) = e` (the series
stops, `e² = 0`), in every Hausdorff topology.
Catalogue: nt-def-p-adic-logarithm. -/
theorem padicLog_onePlusE : onePlusE.padicLog (A := 𝔻) (Ideal.span {𝔢}) constSection = 𝔢 := by
  have h : (onePlusE : 𝔻) * constSection (Ideal.Quotient.mk (Ideal.span {𝔢})
      ((onePlusE⁻¹ : 𝔻ˣ) : 𝔻)) - 1 = 𝔢 := by
    change (1 + 𝔢) * constSection (Ideal.Quotient.mk _ (1 - 𝔢)) - 1 = 𝔢
    rw [constSection_mk, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_one, TrivSqZeroExt.fst_inr,
      sub_zero, map_one, mul_one, add_sub_cancel_left]
  unfold Units.padicLog
  refine Tendsto.limUnder_eq (tendsto_atTop_of_eventually_const (i₀ := 1) fun N hN => ?_)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [h, Finset.sum_range_succ']
  simp only [pow_succ, mul_neg, mul_one, Nat.cast_add, Nat.cast_one, Algebra.algebraMap_self,
    RingHom.id_apply, mul_assoc, TrivSqZeroExt.inr_mul_inr, mul_zero, Finset.sum_const_zero,
    pow_zero, CharP.cast_eq_zero, zero_add, ne_eq, one_ne_zero, not_false_eq_true, div_self,
    map_one, one_mul]

/-- Degenerate `I = 0`, `[·] = (O/0 ≅ O)`: every unit is its own Teichmüller representative, so
`log(1 + e) = 0` (a definition forgetting `[ā]` would give `e`).
Catalogue: nt-def-p-adic-logarithm. -/
theorem padicLog_bot : onePlusE.padicLog (A := 𝔻) ⊥ (RingEquiv.quotientBot 𝔻).toMonoidHom = 0 :=
  padicLog_eq_zero_of_teichmuller _ _ _ (RingEquiv.quotientBot_mk _).symm

end PadicLog

section Tate

variable (p : ℕ) [Fact p.Prime]

local notation "𝐐" => ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])

private theorem exists_p_smul (x : 𝐐) : ∃ y : 𝐐, p • y = x := by
  obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine ⟨Submodule.Quotient.mk (q / p), ?_⟩
  rw [← Submodule.Quotient.mk_smul, nsmul_eq_mul, mul_div_cancel₀ _ hp]

private theorem exists_pow_smul_eq_zero (x : 𝐐) : ∃ n : ℕ, p ^ n • x = 0 := by
  obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖q‖
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt : (1 : ℝ) < p)
  refine ⟨n, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_one]
  refine ⟨⟨p ^ n • q, ?_⟩, rfl⟩
  rw [nsmul_eq_mul, Nat.cast_pow, norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast]
  exact inv_mul_le_one_of_le₀ hn.le (by positivity)

/-- `T_p(ℤ/p) = 0`: `ℚ_p/ℤ_p` is `p`-divisible and `ℤ/p` is killed by `p` (`Hom(ℤ_p, ℤ/p) ≠ 0`).
Catalogue: nt-not-tate-module-and-tate-twist. -/
theorem subsingleton_tateModule_zmod : Subsingleton (AddCommGroup.HomTateModule p (ZMod p)) := by
  have key (h : 𝐐 →+ ZMod p) : h = 0 := AddMonoidHom.ext fun x => by
    obtain ⟨y, rfl⟩ := exists_p_smul p x
    rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, AddMonoidHom.zero_apply]
  exact ⟨fun f g => (key f).trans (key g).symm⟩

/-- `ℤ_p(1) = T_p(K^×) = 0` for a field `K` of characteristic `p` (no nontrivial `p`-power roots
of unity), whereas `ℤ_p(1)` is free of rank one for `K = K̄` of characteristic `0`.
Catalogue: nt-not-tate-module-and-tate-twist. -/
theorem subsingleton_cyclotomic_of_charP (K : Type*) [Field K] [CharP K p] :
    Subsingleton (AddCommGroup.HomTateModule.cyclotomic p K) := by
  have key (h : 𝐐 →+ Additive Kˣ) : h = 0 := AddMonoidHom.ext fun x => by
    obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero p x
    have h1 : ((Additive.toMul (h x) : Kˣ) : K) ^ p ^ n = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← toMul_nsmul, ← map_nsmul, hn, map_zero, toMul_zero,
        Units.val_one]
    have h2 : ((Additive.toMul (h x) : Kˣ) : K) = 1 := (frobenius_inj K p).iterate n
      (by rw [iterate_frobenius, iterate_frobenius, h1, one_pow])
    have h3 : Additive.toMul (h x) = 1 := Units.ext (by rw [h2, Units.val_one])
    rw [AddMonoidHom.zero_apply, ← ofMul_toMul (h x), h3, ofMul_one]
  exact ⟨fun f g => (key f).trans (key g).symm⟩

/-- `M(1) = M ⊗ ℤ_p(1) = 0` for `K` of characteristic `p`; the untwisted `M` would not be.
Catalogue: nt-not-tate-module-and-tate-twist. -/
theorem subsingleton_tateTwist_of_charP (K : Type*) [Field K] [CharP K p] (M : Type*)
    [AddCommGroup M] [Module ℤ_[p] M] : Subsingleton (Module.TateTwist p K M) := by
  have := subsingleton_cyclotomic_of_charP p K
  have h (z : Module.TateTwist p K M) : z = 0 := by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul m t => rw [Subsingleton.elim t 0, TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  exact ⟨fun x y => (h x).trans (h y).symm⟩

/-- `p` is invertible on `V_p(T) = ℚ_p ⊗ T_p(T)` (`T_p(T)` itself is only a `ℤ_p`-module).
Catalogue: nt-not-tate-module-and-tate-twist. -/
theorem exists_p_smul_rationalTateModule (T : Type*) [AddCommGroup T]
    (v : AddCommGroup.RationalTateModule p T) : ∃ w, (p : ℤ_[p]) • w = v :=
  ⟨(p⁻¹ : ℚ_[p]) • v, by
    rw [← algebraMap_smul ℚ_[p] (p : ℤ_[p]), smul_smul, map_natCast,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero), one_smul]⟩

end Tate

section TateEquiv

variable (p : ℕ) [hp : Fact p.Prime] {T : Type*} [AddCommGroup T]

local notation "𝐐" => ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])

private theorem mk_padicInt_eq_zero (c : ℤ_[p]) :
    (Submodule.Quotient.mk (c : ℚ_[p]) : 𝐐) = 0 := by
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_one]
  exact ⟨c, rfl⟩

private theorem natCast_ne_zero' : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero

/-- `f ↦ (f(p^{-n} mod ℤ_p))_n`. -/
private noncomputable def toSeq (f : 𝐐 →+ T) : AddCommGroup.tateModule T (p : ℤ) :=
  ⟨fun n => f (Submodule.Quotient.mk ((p : ℚ_[p]) ^ n)⁻¹), (AddCommGroup.mem_tateModule _ _ _).2
    ⟨fun n => by
      rw [← Nat.cast_pow, natCast_zsmul, ← map_nsmul, ← Submodule.Quotient.mk_smul, nsmul_eq_mul,
        Nat.cast_pow, mul_inv_cancel₀ (pow_ne_zero _ (natCast_ne_zero' p)), ← PadicInt.coe_one,
        mk_padicInt_eq_zero, map_zero],
    fun n => by
      rw [natCast_zsmul, ← map_nsmul, ← Submodule.Quotient.mk_smul, nsmul_eq_mul, pow_succ,
        mul_inv, mul_left_comm, mul_inv_cancel₀ (natCast_ne_zero' p), mul_one]⟩⟩

variable {p} (x : AddCommGroup.tateModule T (p : ℤ))

omit hp in
private theorem tate_pow_smul (n : ℕ) : (p : ℤ) ^ n • (x : ℕ → T) n = 0 :=
  ((AddCommGroup.mem_tateModule _ _ _).1 x.2).1 n

omit hp in
private theorem tate_smul_succ (n : ℕ) : (p : ℤ) • (x : ℕ → T) (n + 1) = (x : ℕ → T) n :=
  ((AddCommGroup.mem_tateModule _ _ _).1 x.2).2 n

/-- `ℤ/pⁿ → T`, `1 ↦ xₙ`. -/
private noncomputable def gn (n : ℕ) : ZMod (p ^ n) →+ T :=
  ZMod.lift (p ^ n) ⟨zmultiplesHom T ((x : ℕ → T) n), by
    rw [zmultiplesHom_apply, Nat.cast_pow]
    exact tate_pow_smul x n⟩

omit hp in
private theorem gn_intCast (n : ℕ) (k : ℤ) : gn x n (k : ZMod (p ^ n)) = k • (x : ℕ → T) n := by
  rw [gn, ZMod.lift_coe]
  rfl

/-- `ℤ_p → ℤ/pⁿ → T`. -/
private noncomputable def psi (n : ℕ) : ℤ_[p] →+ T :=
  (gn x n).comp (PadicInt.toZModPow n : ℤ_[p] →+* ZMod (p ^ n)).toAddMonoidHom

private theorem psi_apply (n : ℕ) (a : ℤ_[p]) : psi x n a = gn x n (PadicInt.toZModPow n a) :=
  rfl

private theorem psi_succ (n : ℕ) (a : ℤ_[p]) : psi x (n + 1) (p * a) = psi x n a := by
  rw [psi_apply, psi_apply, map_mul, map_natCast, ← nsmul_eq_mul, map_nsmul,
    ← PadicInt.cast_toZModPow n (n + 1) (Nat.le_succ n) a, ← ZMod.intCast_cast,
    gn_intCast, ← ZMod.intCast_zmod_cast (PadicInt.toZModPow (n + 1) a), gn_intCast,
    ZMod.intCast_cast, ZMod.cast_id', id, ← tate_smul_succ x n, ← natCast_zsmul, smul_comm]

private theorem psi_pow_mul (n m : ℕ) (a : ℤ_[p]) : psi x (n + m) (p ^ m * a) = psi x n a := by
  induction m with
  | zero => rw [pow_zero, one_mul, add_zero]
  | succ m ih => rw [← Nat.add_assoc, pow_succ', mul_assoc, psi_succ, ih]

private theorem psi_eq {q : ℚ_[p]} {n m : ℕ} {a b : ℤ_[p]} (ha : (a : ℚ_[p]) = p ^ n * q)
    (hb : (b : ℚ_[p]) = p ^ m * q) : psi x n a = psi x m b := by
  have e : (p : ℤ_[p]) ^ m * a = p ^ n * b := Subtype.ext (by
    simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, ha, hb]
    ring)
  rw [← psi_pow_mul x n m a, e, ← psi_pow_mul x m n b, Nat.add_comm]

variable (p) in
private theorem exists_norm_pow_mul_le_one (q : ℚ_[p]) : ∃ n : ℕ, ‖(p : ℚ_[p]) ^ n * q‖ ≤ 1 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖q‖
    (Nat.one_lt_cast.2 hp.out.one_lt : (1 : ℝ) < p)
  refine ⟨n, ?_⟩
  rw [norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast]
  exact inv_mul_le_one_of_le₀ hn.le (by positivity)

/-- `pⁿ q ∈ ℤ_p`. -/
private noncomputable def liftZp {q : ℚ_[p]} {n : ℕ} (h : ‖(p : ℚ_[p]) ^ n * q‖ ≤ 1) : ℤ_[p] :=
  ⟨_, h⟩

private theorem coe_liftZp {q : ℚ_[p]} {n : ℕ} (h : ‖(p : ℚ_[p]) ^ n * q‖ ≤ 1) :
    (liftZp h : ℚ_[p]) = p ^ n * q := rfl

/-- `q ↦ ψ_N(pᴺ q)` for a chosen `N` with `pᴺ q ∈ ℤ_p`. -/
private noncomputable def phi (q : ℚ_[p]) : T :=
  psi x (exists_norm_pow_mul_le_one p q).choose
    (liftZp (exists_norm_pow_mul_le_one p q).choose_spec)

private theorem phi_eq {q : ℚ_[p]} {n : ℕ} {a : ℤ_[p]} (ha : (a : ℚ_[p]) = p ^ n * q) :
    phi x q = psi x n a :=
  psi_eq x (coe_liftZp _) ha

private theorem phi_padicInt (c : ℤ_[p]) : phi x c = 0 := by
  rw [phi_eq x (n := 0) (a := c) (by rw [pow_zero, one_mul]), psi_apply,
    ← ZMod.intCast_zmod_cast (PadicInt.toZModPow 0 c), gn_intCast]
  have h0 := tate_pow_smul x 0
  rw [pow_zero, one_zsmul] at h0
  rw [h0, zsmul_zero]

private theorem phi_add (q q' : ℚ_[p]) : phi x (q + q') = phi x q + phi x q' := by
  obtain ⟨N, hN⟩ := exists_norm_pow_mul_le_one p q
  obtain ⟨N', hN'⟩ := exists_norm_pow_mul_le_one p q'
  have ha : (((p : ℤ_[p]) ^ N' * liftZp hN : ℤ_[p]) : ℚ_[p]) = p ^ (N + N') * q := by
    simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, coe_liftZp]
    ring
  have hb : (((p : ℤ_[p]) ^ N * liftZp hN' : ℤ_[p]) : ℚ_[p]) = p ^ (N + N') * q' := by
    simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, coe_liftZp]
    ring
  have hab : ((((p : ℤ_[p]) ^ N' * liftZp hN + (p : ℤ_[p]) ^ N * liftZp hN' : ℤ_[p])) : ℚ_[p]) =
      p ^ (N + N') * (q + q') := by
    rw [PadicInt.coe_add, ha, hb, mul_add]
  rw [phi_eq x hab, map_add, ← phi_eq x ha, ← phi_eq x hb]

/-- `ℚ_p → T`, killing `ℤ_p`. -/
private noncomputable def phiHom : ℚ_[p] →+ T where
  toFun := phi x
  map_zero' := by simpa only [PadicInt.coe_zero] using phi_padicInt x 0
  map_add' := phi_add x

variable (p) in
/-- `x ↦ (q mod ℤ_p ↦ ψ_N(pᴺ q))`. -/
private noncomputable def ofSeq (x : AddCommGroup.tateModule T (p : ℤ)) : 𝐐 →+ T :=
  QuotientAddGroup.lift (1 : Submodule ℤ_[p] ℚ_[p]).toAddSubgroup (phiHom x) fun q hq => by
    obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hq
    exact phi_padicInt x c

private theorem ofSeq_mk (q : ℚ_[p]) : ofSeq p x (Submodule.Quotient.mk q) = phi x q := rfl

variable (p T)

/-- Agreement with Canon's `AddCommGroup.tateModule`: `T_p(T) = Hom(ℚ_p/ℤ_p, T) ≃ lim_n T[pⁿ]`,
`f ↦ (f(p^{-n} mod ℤ_p))_n`, with inverse `x ↦ (q ↦ (pᴺq mod pᴺ) • x_N)` for `pᴺq ∈ ℤ_p`.
Catalogue: nt-not-tate-module-and-tate-twist. -/
noncomputable def homTateModuleEquivTateModule :
    AddCommGroup.HomTateModule p T ≃+ AddCommGroup.tateModule T (p : ℤ) where
  toFun f := toSeq p f
  invFun x := ofSeq p x
  left_inv f := by
    change ofSeq p (toSeq p f) = (f : 𝐐 →+ T)
    refine AddMonoidHom.ext fun y => ?_
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨N, hN⟩ := exists_norm_pow_mul_le_one p q
    set a : ℤ_[p] := liftZp hN with ha
    set k : ℤ := (PadicInt.toZModPow N a).cast
    rw [ofSeq_mk, phi_eq _ (n := N) (a := a) (coe_liftZp hN), psi_apply, ← ZMod.intCast_zmod_cast
      (PadicInt.toZModPow N a), gn_intCast]
    change k • (show 𝐐 →+ T from f) (Submodule.Quotient.mk ((p : ℚ_[p]) ^ N)⁻¹) = _
    rw [← map_zsmul, ← Submodule.Quotient.mk_smul]
    congr 1
    rw [Submodule.Quotient.eq, Submodule.mem_one]
    have hk : (k : ℤ_[p]) - a ∈ RingHom.ker (PadicInt.toZModPow N : ℤ_[p] →+* ZMod (p ^ N)) := by
      rw [RingHom.mem_ker, map_sub, map_intCast, ZMod.intCast_zmod_cast, sub_self]
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton'] at hk
    obtain ⟨c, hc⟩ := hk
    refine ⟨c, ?_⟩
    have hc' := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) hc
    simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, PadicInt.coe_sub,
      PadicInt.coe_intCast] at hc'
    change (c : ℚ_[p]) = k • ((p : ℚ_[p]) ^ N)⁻¹ - q
    have hpN : (p : ℚ_[p]) ^ N ≠ 0 := pow_ne_zero _ (natCast_ne_zero' p)
    rw [ha, coe_liftZp] at hc'
    rw [zsmul_eq_mul]
    field_simp
    linear_combination hc'
  right_inv x := by
    refine Subtype.ext (funext fun n => ?_)
    change ofSeq p x (Submodule.Quotient.mk ((p : ℚ_[p]) ^ n)⁻¹) = (x : ℕ → T) n
    rw [ofSeq_mk, phi_eq x (n := n) (a := 1)
      (by rw [PadicInt.coe_one, mul_inv_cancel₀ (pow_ne_zero _ (natCast_ne_zero' p))]),
      psi_apply, map_one, ← Int.cast_one, gn_intCast, one_zsmul]
  map_add' _ _ := rfl

variable {T}

/-- The `ℤ_p`-action on `T_p(T)` is precomposition: `(c • f)(x) = f(c x)`.
Catalogue: nt-not-tate-module-and-tate-twist. -/
theorem homTateModule_smul_apply (c : ℤ_[p]) (f : AddCommGroup.HomTateModule p T) (x : 𝐐) :
    (show 𝐐 →+ T from c • f) x = (show 𝐐 →+ T from f) (c • x) := rfl

/-- Non-degenerate: `T_p(ℚ_p/ℤ_p) ≠ 0` (it contains the identity; it is `≅ ℤ_p`), whereas the
zero group and `Hom(ℚ_p/ℤ_p, T)` for `T` of bounded exponent vanish.
Catalogue: nt-not-tate-module-and-tate-twist. -/
theorem nontrivial_homTateModule_self : Nontrivial (AddCommGroup.HomTateModule p 𝐐) := by
  refine ⟨⟨AddMonoidHom.id 𝐐, 0, fun h => ?_⟩⟩
  have h1 := DFunLike.congr_fun (show AddMonoidHom.id 𝐐 = (0 : 𝐐 →+ 𝐐) from h)
    (Submodule.Quotient.mk (p : ℚ_[p])⁻¹)
  rw [AddMonoidHom.id_apply, AddMonoidHom.zero_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_one] at h1
  obtain ⟨c, hc⟩ := h1
  have h2 : ‖(c : ℚ_[p])‖ ≤ 1 := c.2
  change ‖(algebraMap ℤ_[p] ℚ_[p] c)‖ ≤ 1 at h2
  rw [hc, norm_inv, Padic.norm_p, inv_inv] at h2
  exact absurd h2 (not_le.2 (Nat.one_lt_cast.2 hp.out.one_lt))

end TateEquiv

section AinfK

variable (A V : Type*) [CommRing A] [CommRing V] [Algebra A V] (p : ℕ) [Fact p.Prime]
  [Fact ¬IsUnit (p : V)] [IsAdicComplete (Ideal.span {(p : V)}) V]

/-- `p` is a unit of `A_{inf,K} = A_inf[1/p]`.
Catalogue: nt-def-the-ring-a-inf-k-and-the-extended-projection. -/
theorem isUnit_natCast_invertP : IsUnit (p : RelativeAinf.InvertP A V p) := by
  simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit
    (S := RelativeAinf.InvertP A V p) (p : RelativeAinf A V p)

/-- `θ : A_{inf,K} → C` extends `θ : A_inf → O_C`: `θ(a/1) = θ(a)`.
Catalogue: nt-def-the-ring-a-inf-k-and-the-extended-projection. -/
theorem thetaInvertP_algebraMap (a : RelativeAinf A V p) :
    RelativeAinf.thetaInvertP A V p (algebraMap _ _ a) =
      algebraMap V _ (RelativeAinf.theta A V p a) := by
  rw [RelativeAinf.thetaInvertP, Localization.awayLift, IsLocalization.Away.lift_eq,
    RingHom.comp_apply]

/-- `ker θ ⊆ J_K`, and `θ(1/p) = 1/p`: `θ(p⁻¹) · p = 1` in `C`.
Catalogue: nt-def-the-ring-a-inf-k-and-the-extended-projection. -/
theorem algebraMap_mem_kerThetaInvertP (a : RelativeAinf A V p)
    (ha : a ∈ RingHom.ker (RelativeAinf.theta A V p)) :
    algebraMap _ (Localization.Away (p : RelativeAinf A V p)) a ∈
      RingHom.ker (RelativeAinf.thetaInvertP A V p) := by
  rw [RingHom.mem_ker, thetaInvertP_algebraMap, RingHom.mem_ker.1 ha, map_zero]

end AinfK

section Split

variable (p : ℕ) (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]

/-- The kernel of `A_0 → O_K̄` is `T_p(Ω)`: `(u, 0) ∈ A_0 ↔ u_0 = 0`.
Catalogue: nt-con-the-split-square-zero-extension-a-c-1-o-c-and-the-resulting. -/
theorem inr_mem_splitExtensionZero_iff (u : Module.pPowerCompatible p B Ω[B⁄A]) :
    (TrivSqZeroExt.inr u : KaehlerDifferential.SplitExtension p B A) ∈
      KaehlerDifferential.splitExtensionZero p B A ↔ (u : ℕ → Ω[B⁄A]) 0 = 0 := by
  change (u : ℕ → Ω[B⁄A]) 0 = KaehlerDifferential.D A B 0 ↔ _
  rw [map_zero]

/-- `(u, b) ∈ A_0` whenever `u_0 = db`.
Catalogue: nt-con-the-split-square-zero-extension-a-c-1-o-c-and-the-resulting. -/
theorem mem_splitExtensionZero_of (u : Module.pPowerCompatible p B Ω[B⁄A]) (b : B)
    (h : (u : ℕ → Ω[B⁄A]) 0 = KaehlerDifferential.D A B b) :
    (TrivSqZeroExt.inl b + TrivSqZeroExt.inr u : KaehlerDifferential.SplitExtension p B A) ∈
      KaehlerDifferential.splitExtensionZero p B A := by
  change ((0 + u : Module.pPowerCompatible p B Ω[B⁄A]) : ℕ → Ω[B⁄A]) 0 =
    KaehlerDifferential.D A B (b + 0)
  rw [zero_add, add_zero]
  exact h

/-- Degenerate `O_K̄ = O_K` (`B = A`): `Ω = 0`, so `A_0 = A`.
Catalogue: nt-con-the-split-square-zero-extension-a-c-1-o-c-and-the-resulting. -/
theorem splitExtensionZero_self : KaehlerDifferential.splitExtensionZero p A A = ⊤ := by
  have : Subsingleton Ω[A⁄A] := KaehlerDifferential.subsingleton_of_surjective A A fun a => ⟨a, rfl⟩
  refine eq_top_iff.2 fun x _ => ?_
  change (x.snd : ℕ → Ω[A⁄A]) 0 = KaehlerDifferential.D A A x.fst
  exact Subsingleton.elim _ _

/-- `(p^{-n})_n ∈ V_p(ℚ)`, `p · p^{-(n+1)} = p^{-n}`.
Catalogue: nt-con-the-split-square-zero-extension-a-c-1-o-c-and-the-resulting. -/
theorem inv_pow_mem_pPowerCompatible [Fact p.Prime] :
    (fun n : ℕ => ((p : ℚ) ^ n)⁻¹) ∈ Module.pPowerCompatible p ℤ ℚ := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  change ∀ n : ℕ, p • ((p : ℚ) ^ (n + 1))⁻¹ = ((p : ℚ) ^ n)⁻¹
  intro n
  rw [nsmul_eq_mul, pow_succ, mul_inv, mul_left_comm, mul_inv_cancel₀ hp, mul_one]

private theorem int_eq_zero_of_forall_dvd [Fact p.Prime] (v : ℤ) (h : ∀ n : ℕ, (p : ℤ) ^ n ∣ v) :
    v = 0 := by
  refine Int.eq_zero_of_abs_lt_dvd (h v.natAbs) ?_
  have : v.natAbs < p ^ v.natAbs := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  rw [Int.abs_eq_natAbs]
  exact_mod_cast this

/-- Degenerate: `V_p(ℤ) = 0`; `ℤ` has no nonzero `p`-divisible sequence (a definition without
`p u_{n+1} = u_n` would contain the constant sequences).
Catalogue: nt-con-the-split-square-zero-extension-a-c-1-o-c-and-the-resulting. -/
theorem pPowerCompatible_int_eq_bot [Fact p.Prime] : Module.pPowerCompatible p ℤ ℤ = ⊥ := by
  refine eq_bot_iff.2 fun u hu => (Submodule.mem_bot ℤ).2 (funext fun k => ?_)
  have hu' : ∀ n, p • u (n + 1) = u n := hu
  have key : ∀ n k, (p : ℤ) ^ n ∣ u k := by
    intro n
    induction n with
    | zero => exact fun k => by rw [pow_zero]; exact one_dvd _
    | succ n ih =>
      intro k
      obtain ⟨c, hc⟩ := ih (k + 1)
      rw [← hu' k, hc, nsmul_eq_mul]
      exact ⟨c, by ring⟩
  exact int_eq_zero_of_forall_dvd p _ fun n => key n k

end Split

section DeRham

variable (O : Type*) [CommRing O] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O]

set_option hygiene false in
local notation "𝕃" => Localization.Away (p : WittVector p (PreTilt O p))
set_option hygiene false in
local notation "𝕀" => RingHom.ker (fontaineThetaInvertP O p)
set_option quotPrecheck false in
set_option hygiene false in
local notation "𝔹" => Localization (M := BDeRhamPlus O p)
  (Submonoid.closure (AdicCompletion.of 𝕀 𝕃 '' {a | 𝕀 = Ideal.span {a}}))
set_option hygiene false in
local notation "ι" => @id (WittVector p (PreTilt O p) →+* BDeRhamPlus O p)
  (RingHom.comp (algebraMap 𝕃 (AdicCompletion 𝕀 𝕃)) (algebraMap _ 𝕃))

/-- `x ∈ Fil^n B_dR⁺` iff its component `x_n ∈ 𝕃/𝕀ⁿ` vanishes.
Catalogue: nt-def-de-rham-filtration-on-b-dr. -/
theorem mem_fil_iff (n : ℕ) (x : AdicCompletion 𝕀 𝕃) :
    (x : BDeRhamPlus O p) ∈ BDeRhamPlus.fil O p n ↔ x.val n = 0 := by
  have h₁ : 𝕀 ^ n ≤ 𝕀 ^ n • ⊤ := by rw [smul_eq_mul, Ideal.mul_top]
  have h₂ : 𝕀 ^ n • ⊤ ≤ 𝕀 ^ n := by rw [smul_eq_mul, Ideal.mul_top]
  change AdicCompletion.evalₐ 𝕀 n x = 0 ↔ x.val n = 0
  constructor
  · intro h
    rw [← AdicCompletion.eval_apply, ← AdicCompletion.factor_evalₐ_eq_eval 𝕀 x h₁, h, map_zero]
  · intro h
    rw [← AdicCompletion.factor_eval_eq_evalₐ 𝕀 x h₂, AdicCompletion.eval_apply, h, map_zero]

/-- Degenerate index: `Fil^0 B_dR⁺ = B_dR⁺`.
Catalogue: nt-def-de-rham-filtration-on-b-dr. -/
theorem fil_zero : BDeRhamPlus.fil O p 0 = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  change AdicCompletion.evalₐ 𝕀 0 x = 0
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ 𝕀 0 x)
  rw [← hy, Ideal.Quotient.eq_zero_iff_mem, pow_zero, Ideal.one_eq_top]
  exact Submodule.mem_top

/-- `ker θ ⊆ Fil^1 B_dR⁺`.
Catalogue: nt-def-de-rham-filtration-on-b-dr. -/
theorem of_mem_fil_one (x : 𝕃) (hx : x ∈ 𝕀) :
    (AdicCompletion.of 𝕀 𝕃 x : BDeRhamPlus O p) ∈ BDeRhamPlus.fil O p 1 := by
  change AdicCompletion.evalₐ 𝕀 1 (AdicCompletion.of 𝕀 𝕃 x) = 0
  rw [AdicCompletion.evalₐ_of, Ideal.Quotient.eq_zero_iff_mem, pow_one]
  exact hx

/-- `Fil^• B_dR⁺` is decreasing.
Catalogue: nt-def-de-rham-filtration-on-b-dr. -/
theorem fil_antitone : Antitone (BDeRhamPlus.fil O p) := by
  intro k l hkl x hx
  let y : AdicCompletion 𝕀 𝕃 := x
  have hy : y.val l = 0 := (mem_fil_iff O p l y).1 hx
  refine (mem_fil_iff O p k y).2 ?_
  rw [← y.property hkl, hy, map_zero]

/-- `B_dR⁺ ⊆ Fil^0 B_dR`.
Catalogue: nt-def-de-rham-filtration-on-b-dr. -/
theorem algebraMap_mem_bDeRham_fil_zero (x : BDeRhamPlus O p) :
    algebraMap _ 𝔹 x ∈ BDeRham.fil O p 0 := by
  intro n _ y hy
  refine ⟨x * y, ?_, (map_mul _ _ _).symm⟩
  simpa only [zero_add, Int.toNat_natCast] using Ideal.mul_mem_left _ x hy

/-- `Fil^• B_dR` is decreasing in `m ∈ ℤ` (an index of the wrong sign makes it increasing).
Catalogue: nt-def-de-rham-filtration-on-b-dr. -/
theorem bDeRham_fil_antitone : Antitone (BDeRham.fil O p) := by
  intro m' m hm b hb n hn y hy
  obtain ⟨z, hz, e⟩ := hb n (by omega) y hy
  exact ⟨z, fil_antitone O p (Int.toNat_le_toNat (by omega)) hz, e⟩

/-- `W(R) ⊆ S`: `w = w β⁰ + 0 β + ⋯`.
Catalogue: nt-con-the-subring-s-w-r-of-b-dr-and-its-truncated-projections-i. -/
theorem mem_wittSeries (β : BDeRhamPlus O p) (w : WittVector p (PreTilt O p)) :
    ι w ∈ BDeRhamPlus.wittSeries O p β := by
  rw [BDeRhamPlus.wittSeries, Set.mem_ofPred_eq]
  refine ⟨fun k => if k = 0 then w else 0, fun n => ?_⟩
  rcases n with _ | n
  · rw [fil_zero]
    exact Submodule.mem_top
  · dsimp only
    rw [Finset.sum_range_succ', Finset.sum_eq_zero fun k _ => by
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, map_zero, zero_mul],
      zero_add, if_pos rfl,
      pow_zero, mul_one, sub_self]
    exact zero_mem _

/-- `θ_0 = θ` on `S`.
Catalogue: nt-con-the-subring-s-w-r-of-b-dr-and-its-truncated-projections-i. -/
theorem wittSeriesTheta_zero (β x : BDeRhamPlus O p) (hx : x ∈ BDeRhamPlus.wittSeries O p β) :
    BDeRhamPlus.wittSeriesTheta O p β 0 x = Ideal.Quotient.lift (𝕀 ^ 1) (fontaineThetaInvertP O p)
      (fun a ha => RingHom.mem_ker.1 (by rwa [pow_one] at ha)) (AdicCompletion.evalₐ 𝕀 1 x) := by
  have h : ∃ a ∈ BDeRhamPlus.wittSeries O p β, x = β ^ 0 * a := ⟨x, hx, by rw [pow_zero, one_mul]⟩
  rw [BDeRhamPlus.wittSeriesTheta, dif_pos h]
  have hxa : x = h.choose :=
    h.choose_spec.2.trans ((congrArg (· * h.choose) (pow_zero β)).trans (one_mul _))
  rw [← hxa]

/-- `θ_i(β^i a) = θ(a)` for `a ∈ S` when `β` is not a zero divisor (as `ξ` in the DVR `B_dR⁺`).
Catalogue: nt-con-the-subring-s-w-r-of-b-dr-and-its-truncated-projections-i. -/
theorem wittSeriesTheta_pow_mul (β a : BDeRhamPlus O p) (hβ : IsLeftRegular β) (i : ℕ)
    (ha : a ∈ BDeRhamPlus.wittSeries O p β) :
    BDeRhamPlus.wittSeriesTheta O p β i (β ^ i * a) =
      Ideal.Quotient.lift (𝕀 ^ 1) (fontaineThetaInvertP O p)
        (fun a ha => RingHom.mem_ker.1 (by rwa [pow_one] at ha)) (AdicCompletion.evalₐ 𝕀 1 a) := by
  have h : ∃ b ∈ BDeRhamPlus.wittSeries O p β, β ^ i * a = β ^ i * b := ⟨a, ha, rfl⟩
  rw [BDeRhamPlus.wittSeriesTheta, dif_pos h]
  obtain ⟨-, hab⟩ := h.choose_spec
  rw [← hβ.pow i hab]

/-- `β ∈ S` for `β ∈ Fil^1` (`β = 0 + 1 β + 0 β² + ⋯`), so `S ⊋ W(R)` in general.
Catalogue: nt-con-the-subring-s-w-r-of-b-dr-and-its-truncated-projections-i. -/
theorem mem_wittSeries_self (β : BDeRhamPlus O p) (hβ : β ∈ BDeRhamPlus.fil O p 1) :
    β ∈ BDeRhamPlus.wittSeries O p β := by
  rw [BDeRhamPlus.wittSeries, Set.mem_ofPred_eq]
  refine ⟨fun k => if k = 1 then 1 else 0, fun n => ?_⟩
  match n with
  | 0 =>
    rw [fil_zero]
    exact Submodule.mem_top
  | 1 =>
    simpa only [Finset.range_one, id_eq, MonoidWithZeroHom.map_ite_one_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_singleton, one_ne_zero, ↓reduceIte,
      sub_zero] using hβ
  | n + 2 =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [id_eq, Nat.add_eq_right, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      map_zero, zero_mul, Finset.sum_const_zero, zero_add, map_one, pow_one, one_mul,
      zero_ne_one, pow_zero, mul_one, add_zero, sub_self, zero_mem]

/-- Value check: `θ_0(w) = θ(w) ∈ O[1/p]` for `w ∈ W(R) ⊆ S`, with Fontaine's `θ`.
Catalogue: nt-con-the-subring-s-w-r-of-b-dr-and-its-truncated-projections-i. -/
theorem wittSeriesTheta_zero_witt (β : BDeRhamPlus O p) (w : WittVector p (PreTilt O p)) :
    BDeRhamPlus.wittSeriesTheta O p β 0 (ι w) =
      algebraMap O (Localization.Away (p : O)) (fontaineTheta O p w) := by
  have h : ∃ a ∈ BDeRhamPlus.wittSeries O p β, ι w = β ^ 0 * a :=
    ⟨ι w, mem_wittSeries O p β w, by rw [pow_zero, one_mul]⟩
  rw [BDeRhamPlus.wittSeriesTheta, dif_pos h]
  have hxa : ι w = h.choose :=
    h.choose_spec.2.trans ((congrArg (· * h.choose) (pow_zero β)).trans (one_mul _))
  rw [← hxa]
  change Ideal.Quotient.lift _ _ _ (AdicCompletion.evalₐ 𝕀 1
    (AdicCompletion.of 𝕀 𝕃 (algebraMap _ 𝕃 w))) = _
  rw [AdicCompletion.evalₐ_of, Ideal.Quotient.lift_mk]
  simp only [fontaineThetaInvertP, IsLocalization.Away.lift_eq, RingHom.coe_comp,
    Function.comp_apply]

/-- `v_dR(0) = ∞`: `0 ∈ Fil^m B_dR` for every `m`.
Catalogue: nt-def-de-rham-filtration-on-b-dr. -/
theorem bDeRham_ord_zero : BDeRham.ord O p 0 = ⊤ := by
  refine WithTop.sSup_of_not_bddAbove ?_
  rw [Set.preimage_image_eq _ WithTop.coe_injective]
  rintro ⟨M, hM⟩
  have h : M + 1 ≤ M := hM (BDeRham.fil O p (M + 1)).zero_mem
  omega

/-- `v_dR ≥ 0` on `B_dR⁺` (`B_dR⁺ ⊆ Fil^0 B_dR`).
Catalogue: nt-def-de-rham-filtration-on-b-dr. -/
theorem zero_le_bDeRham_ord_algebraMap (x : BDeRhamPlus O p) :
    0 ≤ BDeRham.ord O p (algebraMap _ 𝔹 x) := by
  have h0 : (0 : ℤ) ∈ {m : ℤ | algebraMap _ 𝔹 x ∈ BDeRham.fil O p m} :=
    algebraMap_mem_bDeRham_fil_zero O p x
  by_cases hb : BddAbove {m : ℤ | algebraMap _ 𝔹 x ∈ BDeRham.fil O p m}
  · rw [BDeRham.ord, ← WithTop.coe_sSup' hb, ← WithTop.coe_zero, WithTop.coe_le_coe]
    exact le_csSup hb h0
  · rw [BDeRham.ord, WithTop.sSup_of_not_bddAbove
      (by rwa [Set.preimage_image_eq _ WithTop.coe_injective])]
    exact le_top

/-- The filtration `Fil^m B_dR = {v_dR ≥ m}`, for `b` in some `Fil^{m₀} B_dR` (off that set
`v_dR = 0` is junk). The constant `⊤` and the sign-flipped `sup {-m | b ∈ Fil^m}` fail it.
Catalogue: nt-def-de-rham-filtration-on-b-dr. -/
theorem mem_bDeRham_fil_iff_le_ord (b : 𝔹) (hb : ∃ m₀, b ∈ BDeRham.fil O p m₀) (m : ℤ) :
    b ∈ BDeRham.fil O p m ↔ (m : WithTop ℤ) ≤ BDeRham.ord O p b := by
  have hanti := bDeRham_fil_antitone O p
  set S := {m : ℤ | b ∈ BDeRham.fil O p m}
  have hpre : (((↑) : ℤ → WithTop ℤ) ⁻¹' ((↑) '' S)) = S :=
    Set.preimage_image_eq _ WithTop.coe_injective
  obtain ⟨m₀, hm₀⟩ := hb
  by_cases hB : BddAbove S
  · have hne : S.Nonempty := ⟨m₀, hm₀⟩
    rw [BDeRham.ord, ← WithTop.coe_sSup' hB, WithTop.coe_le_coe]
    exact ⟨fun h => le_csSup hB h, fun h => hanti h (Int.csSup_mem hne hB)⟩
  · rw [BDeRham.ord, WithTop.sSup_of_not_bddAbove (by rwa [hpre])]
    refine ⟨fun _ => le_top, fun _ => ?_⟩
    obtain ⟨m', hm', hlt⟩ := not_bddAbove_iff.1 hB m
    exact hanti hlt.le hm'

/-- `Fil^m B_dR⁺ · Fil^n B_dR⁺ ⊆ Fil^{m+n} B_dR⁺`. -/
private theorem fil_mul_le (m n : ℕ) :
    BDeRhamPlus.fil O p m * BDeRhamPlus.fil O p n ≤ BDeRhamPlus.fil O p (m + n) := by
  refine Ideal.mul_le.2 fun x hx y hy => ?_
  let x' : AdicCompletion 𝕀 𝕃 := x
  let y' : AdicCompletion 𝕀 𝕃 := y
  have hx' : x'.val m = 0 := (mem_fil_iff O p m x').1 hx
  have hy' : y'.val n = 0 := (mem_fil_iff O p n y').1 hy
  refine (mem_fil_iff O p (m + n) (x' * y')).2 ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x'.val (m + n))
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (y'.val (m + n))
  have ham : a ∈ (𝕀 ^ m • ⊤ : Ideal 𝕃) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,
      ← AdicCompletion.transitionMap_ideal_mk 𝕀 (Nat.le_add_right m n), ha,
      AdicCompletion.transitionMap_comp_eval_apply, hx']
  have hcn : c ∈ (𝕀 ^ n • ⊤ : Ideal 𝕃) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,
      ← AdicCompletion.transitionMap_ideal_mk 𝕀 (Nat.le_add_left n m), hc,
      AdicCompletion.transitionMap_comp_eval_apply, hy']
  rw [AdicCompletion.val_mul, ← ha, ← hc, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  rw [smul_eq_mul, Ideal.mul_top] at ham hcn ⊢
  rw [pow_add]
  exact Ideal.mul_mem_mul ham hcn

/-- `Fil^m B_dR ∩ B_dR⁺ = Fil^m B_dR⁺` (`m ≥ 0`), read through `B_dR⁺ → B_dR`: `x ∈ Fil^m B_dR` iff
`x` has the image of some `z ∈ Fil^m B_dR⁺`. The constant `⊤` fails it once that image is proper.
Catalogue: nt-def-de-rham-filtration-on-b-dr. -/
theorem algebraMap_mem_bDeRham_fil_iff (m : ℕ) (x : BDeRhamPlus O p) :
    algebraMap _ 𝔹 x ∈ BDeRham.fil O p m ↔
      ∃ z ∈ BDeRhamPlus.fil O p m, algebraMap _ 𝔹 x = algebraMap _ 𝔹 z := by
  have htoNat (n : ℕ) : ((m : ℤ) + n).toNat = m + n := by omega
  constructor
  · intro h
    have h1 : (1 : BDeRhamPlus O p) ∈ BDeRhamPlus.fil O p 0 := by
      rw [fil_zero]
      exact Submodule.mem_top
    obtain ⟨z, hz, e⟩ := h 0 (by omega) 1 h1
    rw [htoNat, add_zero] at hz
    rw [map_one, mul_one] at e
    exact ⟨z, hz, e⟩
  · rintro ⟨z, hz, e⟩ n _ y hy
    refine ⟨z * y, ?_, by rw [e, map_mul]⟩
    rw [htoNat]
    exact fil_mul_le O p m n (Ideal.mul_mem_mul hz hy)

end DeRham

section Epsilon

variable {O : Type*} [CommRing O] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O]

/-- Non-instance: `ε = 1` does not generate `ℤ_p(1)` (`1⁽¹⁾ = 1`).
Catalogue: nt-def-the-element-1-and-the-valuations-v-0-v-r. -/
theorem not_isCyclotomicGenerator_one : ¬PreTilt.IsCyclotomicGenerator p (1 : PreTilt O p) :=
  fun h => h.2 (by rw [map_one, map_one])

/-- `θ(π_ε) = ε⁽⁰⁾ - 1 = 0`.
Catalogue: nt-def-the-element-1-and-the-valuations-v-0-v-r. -/
theorem fontaineTheta_piEpsilon (ε : PreTilt O p) (hε : PreTilt.untilt ε = 1) :
    fontaineTheta O p (WittVector.piEpsilon p ε) = 0 := by
  rw [WittVector.piEpsilon, map_sub, map_one, fontaineTheta_teichmuller, hε, sub_self]

omit [IsAdicComplete (Ideal.span {(p : O)}) O] in
/-- `π_ε = ξ · ([ε'] - 1) = ξ · φ⁻¹(π_ε)`, `[ε']^p = [ε]`.
Catalogue: nt-def-the-element-1-and-the-valuations-v-0-v-r. -/
theorem piEpsilon_eq_xiEpsilon_mul (ε : PreTilt O p) :
    WittVector.piEpsilon p ε = WittVector.xiEpsilon p ε *
      (teichmuller p ((_root_.frobeniusEquiv (PreTilt O p) p).symm ε) - 1) := by
  rw [WittVector.piEpsilon, WittVector.xiEpsilon, geom_sum_mul, ← map_pow,
    frobeniusEquiv_symm_pow_p]

/-- `θ(ξ) = Σ_{0 ≤ i < p} (ε⁽¹⁾)^i`.
Catalogue: nt-def-the-element-1-and-the-valuations-v-0-v-r. -/
theorem fontaineTheta_xiEpsilon (ε : PreTilt O p) :
    fontaineTheta O p (WittVector.xiEpsilon p ε) = ∑ i ∈ Finset.range p,
      PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt O p) p).symm ε) ^ i := by
  rw [WittVector.xiEpsilon, map_sum]
  simp only [map_pow, fontaineTheta_teichmuller]

/-- For a generator `ε` and `O` a domain, `θ(ξ) = 0`: `ξ ∈ ker θ`.
Catalogue: nt-def-the-element-1-and-the-valuations-v-0-v-r. -/
theorem fontaineTheta_xiEpsilon_eq_zero [IsDomain O] (ε : PreTilt O p)
    (hε : PreTilt.IsCyclotomicGenerator p ε) :
    fontaineTheta O p (WittVector.xiEpsilon p ε) = 0 := by
  have hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt O p) p).symm ε) ^ p = 1 := by
    rw [← map_pow, frobeniusEquiv_symm_pow_p, hε.1]
  have h := geom_sum_mul (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt O p) p).symm ε)) p
  rw [hζ, sub_self] at h
  rw [fontaineTheta_xiEpsilon]
  exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hε.2)

end Epsilon

section Oracle

open Polynomial

variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℝ))

private theorem zero_le_of_expNeg_le_one {x : K} (h : v.expNeg x ≤ 1) : 0 ≤ v x := by
  rw [AddValuation.expNeg_apply] at h
  split_ifs at h with hx
  · rw [hx]
    exact le_top
  · rw [← WithTop.coe_untop (v x) hx, ← WithTop.coe_zero, WithTop.coe_le_coe]
    have h1 := Real.exp_le_one_iff.1 (Real.toNNReal_le_one.1 h)
    linarith

private theorem le_map_one_sub_pow {η : K} (hη : 0 ≤ v η) (k : ℕ) : v (1 - η) ≤ v (1 - η ^ k) := by
  rw [← mul_neg_geom_sum, v.map_mul]
  exact le_add_of_nonneg_right (v.map_le_sum fun i _ => by
    rw [v.map_pow]
    exact nsmul_nonneg hη i)

private theorem addValuation_map_prod {ι : Type*} (s : Finset ι) (f : ι → K) :
    v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, v.map_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, v.map_mul, ih]

private theorem map_one_sub_primitiveRoot (p k : ℕ) [hp : Fact p.Prime] (hvp : v (p : K) = 1)
    {z : K} (hz : IsPrimitiveRoot z (p ^ (k + 1))) (hz0 : 0 ≤ v z) :
    v (1 - z) = ((1 / (p ^ k * (p - 1)) : ℝ) : WithTop ℝ) := by
  have hpos : 0 < p ^ (k + 1) := pow_pos hp.out.pos _
  have : NeZero (p ^ (k + 1)) := ⟨hpos.ne'⟩
  have hall : ∀ μ ∈ primitiveRoots (p ^ (k + 1)) K, v (1 - μ) = v (1 - z) := by
    intro μ hμ
    rw [mem_primitiveRoots hpos] at hμ
    obtain ⟨i, -, rfl⟩ := hz.eq_pow_of_pow_eq_one hμ.pow_eq_one
    obtain ⟨j, -, hj⟩ := hμ.eq_pow_of_pow_eq_one hz.pow_eq_one
    refine le_antisymm ?_ (le_map_one_sub_pow v hz0 i)
    calc v (1 - z ^ i) ≤ v (1 - (z ^ i) ^ j) :=
          le_map_one_sub_pow v (by rw [v.map_pow]; exact nsmul_nonneg hz0 i) j
      _ = v (1 - z) := by rw [hj]
  have hprod : v (p : K) = ∑ μ ∈ primitiveRoots (p ^ (k + 1)) K, v (1 - μ) := by
    rw [← addValuation_map_prod, ← eval_one_cyclotomic_prime_pow (R := K) k,
      cyclotomic_eq_prod_X_sub_primitiveRoots hz, eval_prod]
    simp only [eval_sub, eval_X, eval_C]
  rw [Finset.sum_congr rfl hall, Finset.sum_const, hz.card_primitiveRoots,
    Nat.totient_prime_pow_succ hp.out, hvp] at hprod
  have hne : v (1 - z) ≠ ⊤ := by
    rw [AddValuation.ne_top_iff, sub_ne_zero]
    exact (hz.ne_one (Nat.one_lt_pow (Nat.succ_ne_zero k) hp.out.one_lt)).symm
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hne
  rw [← hr] at hprod ⊢
  rw [← WithTop.coe_nsmul, ← WithTop.coe_one, WithTop.coe_eq_coe, nsmul_eq_mul] at hprod
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  have hne' : ((p : ℝ) ^ k * (p - 1)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by linarith)) (by
      have : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
      linarith)
  rw [WithTop.coe_eq_coe, eq_div_iff hne']
  push_cast [Nat.cast_sub hp.out.one_lt.le] at hprod
  linarith

variable {O : Type*} [CommRing O] [Algebra O K] (hv : v.expNeg.Integers O) (p : ℕ)
  [hp : Fact p.Prime] [Fact ¬IsUnit (p : O)]

private theorem addVal_eq_of_coeff {x : PreTilt O p} {n : ℕ} {y : O}
    (hy : (Ideal.Quotient.mk _ y : ModP O p) = PreTilt.coeff n x) (hx : PreTilt.coeff n x ≠ 0) :
    PreTilt.addVal v hv p x = p ^ n • v (algebraMap O K y) := by
  have hy0 : v (algebraMap O K y) ≠ ⊤ := by
    rw [AddValuation.ne_top_iff]
    intro h0
    apply hx
    rw [← hy, (map_eq_zero_iff _ hv.hom_inj).1 h0, map_zero]
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hy0
  have hw : PreTilt.val K v.expNeg O hv p x = (Real.exp (-r)).toNNReal ^ p ^ n := by
    change PreTilt.valAux K v.expNeg O p x = _
    rw [PreTilt.valAux_eq hv hx, ← hy, ModP.preVal_mk hv (hy ▸ hx), AddValuation.expNeg_apply,
      dif_neg hy0]
    simp only [← hr, WithTop.untop_coe]
  have hw0 : PreTilt.val K v.expNeg O hv p x ≠ 0 := by
    rw [hw]
    exact pow_ne_zero _ (Real.toNNReal_pos.2 (Real.exp_pos _)).ne'
  simp only [PreTilt.addVal, AddValuation.of_apply]
  rw [if_neg hw0, hw, ← hr, ← WithTop.coe_nsmul, WithTop.coe_eq_coe, nsmul_eq_mul,
    NNReal.coe_pow, Real.coe_toNNReal _ (Real.exp_pos _).le, Real.log_pow, Real.log_exp]
  push_cast
  ring

variable [IsAdicComplete (Ideal.span {(p : O)}) O]

/-- Test, first half: `v_R(ε - 1) = p/(p-1)` for `v(p) = 1` (read at `(ε - 1)⁽²⁾ = ζ_{p²} - 1`,
`v(ζ_{p²} - 1) = 1/(p(p-1))` from `Φ_{p²}(1) = p`).
Catalogue: nt-def-the-element-1-and-the-valuations-v-0-v-r. -/
theorem addVal_epsilon_sub_one (hvp : v (p : K) = 1) (ε : PreTilt O p)
    (hε : PreTilt.IsCyclotomicGenerator p ε) :
    PreTilt.addVal v hv p (ε - 1) = ((p / (p - 1) : ℝ) : WithTop ℝ) := by
  set φ := (_root_.frobeniusEquiv (PreTilt O p) p).symm
  have hφ2 : φ^[2] ε ^ p = φ ε := by
    rw [Function.iterate_succ_apply', Function.iterate_one, frobeniusEquiv_symm_pow_p]
  set ζ := PreTilt.untilt (φ^[2] ε) with hζ
  have hinj := hv.hom_inj
  have hz : IsPrimitiveRoot (algebraMap O K ζ) (p ^ (1 + 1)) := by
    rw [IsPrimitiveRoot.iff_orderOf]
    refine orderOf_eq_prime_pow ?_ ?_
    · rw [pow_one, ← map_pow, hζ, ← map_pow, hφ2, ← map_one (algebraMap O K)]
      exact fun h => hε.2 (hinj h)
    · rw [← map_pow, hζ, PreTilt.untilt_iterate_frobeniusEquiv_symm_pow, hε.1, map_one]
  have hz0 : 0 ≤ v (algebraMap O K ζ) := zero_le_of_expNeg_le_one v (hv.map_le_one ζ)
  have hv1 := map_one_sub_primitiveRoot v p 1 hvp hz hz0
  have hmk : (Ideal.Quotient.mk _ (ζ - 1) : ModP O p) = PreTilt.coeff 2 (ε - 1) := by
    rw [map_sub, map_sub, map_one, map_one, hζ, PreTilt.mk_untilt_eq_coeff_zero,
      PreTilt.coeff_iterate_frobeniusEquiv_symm]
  have hval : v (algebraMap O K (ζ - 1)) = ((1 / (p ^ 1 * (p - 1)) : ℝ) : WithTop ℝ) := by
    rw [map_sub, map_one, AddValuation.map_sub_swap, hv1]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hne : PreTilt.coeff 2 (ε - 1) ≠ 0 := by
    rw [← hmk, Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
    rintro ⟨a, ha⟩
    have hle : (1 : WithTop ℝ) ≤ v (algebraMap O K (ζ - 1)) := by
      rw [← ha, map_mul, v.map_mul, map_natCast, hvp]
      exact le_add_of_nonneg_left (zero_le_of_expNeg_le_one v (hv.map_le_one a))
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
    rw [hval, ← WithTop.coe_one, WithTop.coe_le_coe, le_div_iff₀ (by positivity)] at hle
    nlinarith
  rw [addVal_eq_of_coeff v hv p hmk hne, hval, ← WithTop.coe_nsmul, WithTop.coe_eq_coe,
    nsmul_eq_mul]
  have : (p : ℝ) - 1 ≠ 0 := by linarith
  have : (p : ℝ) ≠ 0 := by linarith
  push_cast
  field_simp

/-- Test, second half: `v_R(ξ̄) = 1` for `ξ̄ = ξ mod p = Σ_{i<p} ε'^i`, since
`ξ̄ (ε' - 1) = ε - 1` and `(ε' - 1)^p = ε - 1`, i.e. `v_R(ξ̄) = ((p-1)/p) v_R(ε - 1)`.
Catalogue: nt-def-the-element-1-and-the-valuations-v-0-v-r. -/
theorem addVal_xiEpsilon_coeff_zero (hvp : v (p : K) = 1) (ε : PreTilt O p)
    (hε : PreTilt.IsCyclotomicGenerator p ε) :
    PreTilt.addVal v hv p ((WittVector.xiEpsilon p ε).coeff 0) = ((1 : ℝ) : WithTop ℝ) := by
  set ε' := (_root_.frobeniusEquiv (PreTilt O p) p).symm ε
  have hξ : (WittVector.xiEpsilon p ε).coeff 0 = ∑ i ∈ Finset.range p, ε' ^ i := by
    change WittVector.constantCoeff (WittVector.xiEpsilon p ε) = _
    rw [WittVector.xiEpsilon, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_pow]
    exact congrArg (· ^ i) (WittVector.teichmuller_coeff_zero p ε')
  have hmul : (WittVector.xiEpsilon p ε).coeff 0 * (ε' - 1) = ε - 1 := by
    rw [hξ, geom_sum_mul, frobeniusEquiv_symm_pow_p]
  have hpow : (ε' - 1) ^ p = ε - 1 := by
    rw [sub_pow_char, one_pow, frobeniusEquiv_symm_pow_p]
  have h1 := addVal_epsilon_sub_one v hv p hvp ε hε
  have hs : PreTilt.addVal v hv p (ε' - 1) ≠ ⊤ := by
    intro h
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
    rw [← hpow, AddValuation.map_pow, h, hn, succ_nsmul, add_top] at h1
    exact WithTop.top_ne_coe h1
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hs
  have hb : PreTilt.addVal v hv p ((WittVector.xiEpsilon p ε).coeff 0) ≠ ⊤ := by
    intro h
    rw [← hmul, AddValuation.map_mul, h, top_add] at h1
    exact WithTop.top_ne_coe h1
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.1 hb
  have e1 := h1
  rw [← hpow, AddValuation.map_pow, ← hs, ← WithTop.coe_nsmul, WithTop.coe_eq_coe,
    nsmul_eq_mul] at e1
  rw [← hmul, AddValuation.map_mul, ← hs, ← hb, ← WithTop.coe_add, WithTop.coe_eq_coe] at h1
  rw [← hb, WithTop.coe_eq_coe]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have : (p : ℝ) - 1 ≠ 0 := by linarith
  have : (p : ℝ) ≠ 0 := by linarith
  have hs' : s = 1 / (p - 1) := by
    field_simp at e1 ⊢
    nlinarith
  rw [hs'] at h1
  field_simp at h1
  nlinarith

end Oracle

end FiltrationSanity
