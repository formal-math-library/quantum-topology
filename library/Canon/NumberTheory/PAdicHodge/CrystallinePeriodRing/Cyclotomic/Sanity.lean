import Canon.NumberTheory.PAdicHodge.CrystallinePeriodRing.Cyclotomic
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.NumberTheory.Bernoulli

open IntermediateField PowerSeries PAdicHodge
open scoped Nat

noncomputable section

namespace CyclotomicSanity

section Tower

variable (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar] (ε : ℕ → Kbar)

/-- With `ε⁽⁰⁾ = 1` the bottom layer of the tower is the base: `K_0 = K`.
Catalogue: nt-con-cyclotomic-tower-and-its-iwasawa-type-galois-group. -/
theorem cyclotomicLayer_zero (h : ε 0 = 1) : cyclotomicLayer K Kbar ε 0 = ⊥ := by
  rw [cyclotomicLayer, adjoin_simple_eq_bot_iff, h]
  exact one_mem _

/-- Every `ε⁽ⁿ⁾` lies in `K_∞`.
Catalogue: nt-con-cyclotomic-tower-and-its-iwasawa-type-galois-group. -/
theorem mem_cyclotomicLimit (n : ℕ) : ε n ∈ cyclotomicLimit K Kbar ε :=
  (le_iSup (cyclotomicLayer K Kbar ε) n) (mem_adjoin_simple_self K (ε n))

/-- `Γ_0 = G_0/H_0`: restriction `Gal(K̄/K) → Γ_0` is onto when `K̄/K` and `K_∞/K` are normal.
Catalogue: nt-con-cyclotomic-tower-and-its-iwasawa-type-galois-group. -/
theorem restrict_surjective [Normal K Kbar] [Normal K (cyclotomicLimit K Kbar ε)] :
    Function.Surjective (AlgEquiv.restrictNormalHom (cyclotomicLimit K Kbar ε) :
      Gal(Kbar/K) → cyclotomicGal K Kbar ε) := by
  apply AlgEquiv.restrictNormalHom_surjective

/-- Every element of finite order of `Γ_0` lies in `Γ_tor`.
Catalogue: nt-con-cyclotomic-tower-and-its-iwasawa-type-galois-group. -/
theorem mem_cyclotomicGalTorsion (g : cyclotomicGal K Kbar ε) (hg : IsOfFinOrder g) :
    g ∈ cyclotomicGalTorsion K Kbar ε :=
  Subgroup.subset_normalClosure hg

/-- `Γ_tor` dies under every homomorphism `Γ_0 → ℤ`. This does not show `Γ_tor ≠ Γ_0` when
`Γ_0 ↠ ℤ_p`: every homomorphism `ℤ_p → ℤ` is trivial (`ℤ_p` is `ℓ`-divisible for `ℓ ≠ p`).
Catalogue: nt-con-cyclotomic-tower-and-its-iwasawa-type-galois-group. -/
theorem cyclotomicGalTorsion_le_ker (f : cyclotomicGal K Kbar ε →* Multiplicative ℤ) :
    cyclotomicGalTorsion K Kbar ε ≤ f.ker := by
  refine Subgroup.normalClosure_le_normal fun g hg => ?_
  obtain ⟨n, hn, hgn⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
  have h2 : n • Multiplicative.toAdd (f g) = 0 := by
    rw [← toAdd_pow, ← map_pow, hgn, map_one, toAdd_one]
  rw [SetLike.mem_coe, MonoidHom.mem_ker, ← ofAdd_toAdd (f g),
    (smul_eq_zero.mp h2).resolve_left hn.ne', ofAdd_zero]

/-- The image in `Γ = Γ_0/Γ_tor` of an element of finite order is trivial.
Catalogue: nt-con-cyclotomic-tower-and-its-iwasawa-type-galois-group. -/
theorem rankOne_mk_eq_one (g : cyclotomicGal K Kbar ε) (hg : IsOfFinOrder g) :
    (g : cyclotomicGalRankOne K Kbar ε) = 1 :=
  (QuotientGroup.eq_one_iff g).mpr (Subgroup.subset_normalClosure hg)

/-- For commutative `Γ_0` (as in the source) `Γ_tor` consists of elements of finite order: it is
the torsion subgroup, so `Γ_tor ≠ Γ_0` once `Γ_0` has an element of infinite order.
Catalogue: nt-con-cyclotomic-tower-and-its-iwasawa-type-galois-group. -/
theorem isOfFinOrder_of_mem_cyclotomicGalTorsion
    (hc : ∀ a b : cyclotomicGal K Kbar ε, a * b = b * a) :
    ∀ g ∈ cyclotomicGalTorsion K Kbar ε, IsOfFinOrder g := by
  intro g hg
  let T : Subgroup (cyclotomicGal K Kbar ε) :=
    { carrier := {g | IsOfFinOrder g}
      mul_mem' := fun {a b} ha hb => (show Commute a b from hc a b).isOfFinOrder_mul ha hb
      one_mem' := IsOfFinOrder.one
      inv_mem' := fun ha => ha.inv }
  have hT : T.Normal := ⟨fun n hn x => by rwa [hc x n, mul_assoc, mul_inv_cancel, mul_one]⟩
  exact Subgroup.normalClosure_le_normal (N := T) (fun x hx => hx) hg

end Tower

section Action

variable (K₀ : Type*) [Field K₀] (p : ℕ) [Fact p.Prime] [Algebra ℤ_[p] K₀]
  (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar] (σ : K₀ →+* K₀)

/-- `g(t) = χ(g) t` for `g ∈ G_0`, `χ` the cyclotomic character.
Catalogue: nt-con-the-ring-k-0-t-with-its-galois-action-and-frobenius-and-the. -/
theorem powerSeriesGaloisAction_X (g : Gal(Kbar/K)) :
    powerSeriesGaloisAction K₀ p K Kbar g X =
      C (algebraMap ℤ_[p] K₀ (cyclotomicCharacter.galHom p K Kbar g)) * X := by
  simp [powerSeriesGaloisAction, rescaleAut, rescale_X]

/-- The action on `K₀((t))` extends the one on `K₀⟦t⟧`.
Catalogue: nt-con-the-ring-k-0-t-with-its-galois-action-and-frobenius-and-the. -/
theorem laurentGaloisAction_algebraMap (g : Gal(Kbar/K)) (f : PowerSeries K₀) :
    laurentGaloisAction K₀ p K Kbar g (algebraMap (PowerSeries K₀) (LaurentSeries K₀) f) =
      algebraMap (PowerSeries K₀) (LaurentSeries K₀) (powerSeriesGaloisAction K₀ p K Kbar g f) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (powerSeriesGaloisAction K₀ p K Kbar g) f

/-- Degenerate case: if `K̄` lacks some primitive `p^i`-th root of unity, Mathlib's `χ` is trivial,
and so is the action of `G_0` on `K₀⟦t⟧`.
Catalogue: nt-con-the-ring-k-0-t-with-its-galois-action-and-frobenius-and-the. -/
theorem powerSeriesGaloisAction_of_not_roots
    (H : ¬ ∀ i : ℕ, ∃ ζ : Kbar, IsPrimitiveRoot ζ (p ^ i)) (g : Gal(Kbar/K)) :
    powerSeriesGaloisAction K₀ p K Kbar g = 1 := by
  have hχ : cyclotomicCharacter.galHom p K Kbar g = 1 := by
    apply Units.ext
    simp [cyclotomicCharacter.galHom, cyclotomicCharacter, cyclotomicCharacter.toFun, dif_neg H]
  simp only [powerSeriesGaloisAction, MonoidHom.comp_apply, hχ, map_one]

omit [Fact p.Prime] [Algebra ℤ_[p] K₀] in
/-- `φ(t) = p t`.
Catalogue: nt-con-the-ring-k-0-t-with-its-galois-action-and-frobenius-and-the. -/
theorem powerSeriesFrobenius_X : powerSeriesFrobenius K₀ p σ X = C (p : K₀) * X := by
  simp [powerSeriesFrobenius, rescale_X]

omit [Fact p.Prime] [Algebra ℤ_[p] K₀] in
/-- `φ` is `σ` on the constants `K₀`.
Catalogue: nt-con-the-ring-k-0-t-with-its-galois-action-and-frobenius-and-the. -/
theorem powerSeriesFrobenius_C (a : K₀) : powerSeriesFrobenius K₀ p σ (C a) = C (σ a) := by
  ext n
  simp only [powerSeriesFrobenius, RingHom.comp_apply, map_C, coeff_rescale, coeff_C]
  split_ifs with h <;> simp [h]

omit [Algebra ℤ_[p] K₀] in
/-- The Frobenius of `K₀((t))` extends the one of `K₀⟦t⟧`.
Catalogue: nt-con-the-ring-k-0-t-with-its-galois-action-and-frobenius-and-the. -/
theorem laurentFrobenius_algebraMap [CharZero K₀] (f : PowerSeries K₀) :
    laurentFrobenius K₀ p σ (algebraMap (PowerSeries K₀) (LaurentSeries K₀) f) =
      algebraMap (PowerSeries K₀) (LaurentSeries K₀) (powerSeriesFrobenius K₀ p σ f) :=
  IsFractionRing.lift_algebraMap _ f

end Action

section SEps

variable (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] (O : Type*) [CommRing O]
  [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [Algebra k (PreTilt O p)]

omit [IsAdicComplete (Ideal.span {(p : O)}) O] in
/-- `π_ε = [ε] - 1 ∈ S_ε`.
Catalogue: nt-con-the-ring-s-e-and-its-embedding-into-a-e. -/
theorem piEpsilon_mem_sEps (ε : PreTilt O p) : WittVector.piEpsilon p ε ∈ sEps p k O ε := by
  rw [sEps, WittVector.powerSeriesSubring, Subring.mem_adicClosure]
  exact fun n => ⟨_, Subring.subset_closure (Set.mem_union_right _ (Set.mem_singleton _)),
    by rw [sub_self]; exact Ideal.zero_mem _⟩

omit [IsAdicComplete (Ideal.span {(p : O)}) O] in
/-- `S_ε` is closed in `W(R)` for the `(p, π_ε)`-adic topology (a completion, not `W[π_ε]`).
Catalogue: nt-con-the-ring-s-e-and-its-embedding-into-a-e. -/
theorem sEps_adicClosed (ε : PreTilt O p) (x : WittVector p (PreTilt O p))
    (hx : ∀ n : ℕ, ∃ y ∈ sEps p k O ε,
      x - y ∈ Ideal.span {(p : WittVector p (PreTilt O p)), WittVector.piEpsilon p ε} ^ n) :
    x ∈ sEps p k O ε := by
  simp only [sEps, WittVector.powerSeriesSubring, Subring.mem_adicClosure] at hx ⊢
  intro n
  obtain ⟨y, hy, hxy⟩ := hx n
  obtain ⟨z, hz, hyz⟩ := hy n
  exact ⟨z, hz, by simpa using Ideal.add_mem _ hxy hyz⟩

omit [IsAdicComplete (Ideal.span {(p : O)}) O] in
/-- `S_ε` is a `W(k)`-algebra: the image of `W(k) → W(R)` lies in `S_ε`.
Catalogue: nt-con-the-ring-s-e-and-its-embedding-into-a-e. -/
theorem map_mem_sEps (ε : PreTilt O p) (w : WittVector p k) :
    WittVector.map (algebraMap k (PreTilt O p)) w ∈ sEps p k O ε := by
  rw [sEps, WittVector.powerSeriesSubring, Subring.mem_adicClosure]
  exact fun n => ⟨_, Subring.subset_closure (Set.mem_union_left _ ⟨w, rfl⟩),
    by rw [sub_self]; exact Ideal.zero_mem _⟩

omit [IsAdicComplete (Ideal.span {(p : O)}) O] in
/-- `[ε] = 1 + π_ε ∈ S_ε`.
Catalogue: nt-con-the-ring-s-e-and-its-embedding-into-a-e. -/
theorem teichmuller_mem_sEps (ε : PreTilt O p) :
    WittVector.teichmuller p ε ∈ sEps p k O ε := by
  have h := add_mem (piEpsilon_mem_sEps p k O ε) (one_mem (sEps p k O ε))
  rwa [WittVector.piEpsilon, sub_add_cancel] at h

omit [IsAdicComplete (Ideal.span {(p : O)}) O] in
/-- Degenerate case `ε = 1` (`π_ε = 0`): `S_1` is the `p`-adic closure of the image of `W(k)`.
Catalogue: nt-con-the-ring-s-e-and-its-embedding-into-a-e. -/
theorem sEps_one : sEps p k O 1 =
    (Subring.closure (Set.range (WittVector.map (algebraMap k (PreTilt O p))))).adicClosure
      (Ideal.span {(p : WittVector p (PreTilt O p))}) := by
  rw [sEps, WittVector.powerSeriesSubring, WittVector.piEpsilon, map_one, sub_self,
    Subring.closure_union, Subring.closure_singleton_zero, sup_bot_eq, Set.pair_comm,
    Ideal.span_insert_zero]

variable (W K₀ : Type*) [CommRing W] [Field K₀] [CharZero K₀] [Algebra W K₀]

/-- `log [ε] = t`: `log(1 + π_ε)` (Mathlib's `logOf`) is `t` in `K₀⟦t⟧`.
Catalogue: nt-con-the-ring-s-e-and-its-embedding-into-a-e. -/
theorem logOf_sEpsEmbedding : logOf (1 + sEpsEmbedding W K₀ X) = X := by
  have hι : sEpsEmbedding W K₀ X = exp K₀ - 1 := substAlgHom_X _
  rw [hι, show (1 : PowerSeries K₀) + (exp K₀ - 1) = exp K₀ by ring]
  refine derivative.ext ?_ (by rw [constantCoeff_logOf (constantCoeff_exp), constantCoeff_X])
  have hgeom : (mk fun n => algebraMap ℚ K₀ ((-1 : ℚ) ^ n)) * (1 + X) = 1 := by
    ext n
    rcases n with _ | n
    · simp
    · simp [mul_add, coeff_succ_mul_X, pow_succ, coeff_one]
  have key := congrArg (substAlgHom (R := K₀) (HasSubst.exp_sub_one (A := K₀))) hgeom
  rw [map_mul, map_add, map_one, substAlgHom_X, coe_substAlgHom,
    show (1 : PowerSeries K₀) + (exp K₀ - 1) = exp K₀ by ring] at key
  rw [logOf_eq, derivative_subst HasSubst.exp_sub_one, deriv_log, derivative_X, map_sub,
    derivative_exp, derivative_one, sub_zero]
  exact key

/-- The weak form `π_ε = v_0 t`: `e^t - 1 = t · v_0` with `v_0` a unit of `K₀⟦t⟧`.
Catalogue: nt-con-the-ring-s-e-and-its-embedding-into-a-e. -/
theorem sEpsEmbedding_X_eq_X_mul_unit : ∃ v : PowerSeries K₀, IsUnit v ∧
    sEpsEmbedding W K₀ X = X * v := by
  have hι : sEpsEmbedding W K₀ X = exp K₀ - 1 := substAlgHom_X _
  obtain ⟨v, hv⟩ := X_dvd_iff.mpr (show constantCoeff (exp K₀ - 1) = 0 by simp)
  refine ⟨v, isUnit_iff_constantCoeff.mpr ?_, hι.trans hv⟩
  have h1 := congrArg (coeff 1) hv
  rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul] at h1
  rw [← coeff_zero_eq_constantCoeff_apply, ← h1]
  simp

omit [Fact p.Prime] in
/-- `φ`-compatibility: `φ(e^t - 1) = e^{pt} - 1 = (1 + π_ε)^p - 1`, i.e. `φ([ε]) = [ε]^p`.
Catalogue: nt-con-the-ring-s-e-and-its-embedding-into-a-e. -/
theorem powerSeriesFrobenius_sEpsEmbedding (σ : K₀ →+* K₀) :
    powerSeriesFrobenius K₀ p σ (sEpsEmbedding W K₀ X) =
      sEpsEmbedding W K₀ ((1 + X) ^ p - 1) := by
  have hι : sEpsEmbedding W K₀ X = exp K₀ - 1 := substAlgHom_X _
  rw [map_sub, map_pow, map_add, map_one, hι,
    show (1 : PowerSeries K₀) + (exp K₀ - 1) = exp K₀ by ring, exp_pow_eq_rescale_exp]
  simp [powerSeriesFrobenius, map_exp]

/-- Non-instance: for `W = ℤ` (not `p`-local), `p = 3`, `e^t - 1 ∉ A_ε⁺`, since
`c_5 = 3² · 2!/5! = 3/20 ∉ ℤ`.
Catalogue: nt-con-the-ring-s-e-and-its-embedding-into-a-e. -/
theorem sEpsEmbedding_X_not_mem_lambdaEps_three : sEpsEmbedding ℤ ℚ X ∉ lambdaEps 3 ℤ ℚ := by
  have hι : sEpsEmbedding ℤ ℚ X = exp ℚ - 1 := substAlgHom_X _
  rintro ⟨a, -, h⟩
  have h5 := h 5
  rw [hι, map_sub, coeff_exp, coeff_one] at h5
  norm_num [Nat.factorial] at h5
  have h6 : ((a 5 * 20 : ℤ) : ℚ) = 3 := by push_cast; linarith
  have h7 : a 5 * 20 = 3 := by exact_mod_cast h6
  omega

end SEps

section PLocal

variable (p : ℕ) [hp : Fact p.Prime]

/-- `v_p(j!) ≤ ⌊n/(p-1)⌋` gives `c ∈ ℤ_p` with `c · j! = p^q q!`, `p^{q - v_p(j!)} q! ∣ c`.
Catalogue: nt-con-the-ring-s-e-and-its-embedding-into-a-e. -/
theorem exists_mul_factorial_eq (n j : ℕ) (hv : padicValNat p j ! ≤ n / (p - 1)) :
    ∃ c : ℤ_[p], c * (j ! : ℤ_[p]) = ((p ^ (n / (p - 1)) * (n / (p - 1))! : ℕ) : ℤ_[p]) ∧
      (p : ℤ_[p]) ^ (n / (p - 1) - padicValNat p j !) * (((n / (p - 1))! : ℕ) : ℤ_[p]) ∣ c := by
  have hu : IsUnit ((ordCompl[p] j ! : ℕ) : ℤ_[p]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
      ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr
        (Nat.not_dvd_ordCompl hp.out (Nat.factorial_ne_zero j))))
  obtain ⟨u, hu⟩ := hu
  have hj : (j ! : ℤ_[p]) = (p : ℤ_[p]) ^ padicValNat p j ! * u := by
    rw [hu, ← Nat.factorization_def _ hp.out]
    exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self j ! p).symm
  refine ⟨(p : ℤ_[p]) ^ (n / (p - 1) - padicValNat p j !) * ((n / (p - 1))! : ℕ) * ↑u⁻¹,
    ?_, dvd_mul_right _ _⟩
  rw [hj]
  push_cast
  calc (p : ℤ_[p]) ^ (n / (p - 1) - padicValNat p j !) * ((n / (p - 1))! : ℤ_[p]) * ↑u⁻¹ *
        ((p : ℤ_[p]) ^ padicValNat p j ! * ↑u)
      = (p : ℤ_[p]) ^ (n / (p - 1) - padicValNat p j ! + padicValNat p j !) *
        ((n / (p - 1))! : ℤ_[p]) * (↑u⁻¹ * ↑u) := by ring
    _ = _ := by rw [Nat.sub_add_cancel hv, Units.inv_mul, mul_one]

/-- `v_p(n!) ≤ ⌊n/(p-1)⌋`, strictly when `(p-1) ∣ n ≠ 0`, and `v_p((n+1)!) ≤ ⌊n/(p-1)⌋`.
Catalogue: nt-con-the-ring-s-e-and-its-embedding-into-a-e. -/
theorem padicValNat_factorial_le_div (n : ℕ) :
    padicValNat p n ! ≤ n / (p - 1) ∧ padicValNat p (n + 1)! ≤ n / (p - 1) ∧
      ((p - 1) ∣ n → n ≠ 0 → padicValNat p n ! < n / (p - 1)) := by
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  refine ⟨?_, ?_, fun hd hn => ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Nat.le_div_iff_mul_le hp1, mul_comm]
      exact (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hn.ne').le
  · rw [Nat.le_div_iff_mul_le hp1, mul_comm]
    exact Nat.lt_succ_iff.mp (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p n.succ_ne_zero)
  · obtain ⟨r, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left _ hp1]
    exact Nat.lt_of_mul_lt_mul_left (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hn)

/-- `p^m ∣ ⌊n/(p-1)⌋!` in `ℤ_p` for `n ≫ 0`.
Catalogue: nt-con-the-ring-s-e-and-its-embedding-into-a-e. -/
theorem eventually_pow_dvd_factorial (m : ℕ) :
    ∀ᶠ n in Filter.atTop, (p : ℤ_[p]) ^ m ∣ (((n / (p - 1))! : ℕ) : ℤ_[p]) := by
  rw [Filter.eventually_atTop]
  refine ⟨(p - 1) * (p * m), fun n hn => ?_⟩
  have hq : p * m ≤ n / (p - 1) :=
    (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hp.out.one_lt)).mpr (by rw [mul_comm]; exact hn)
  have hpm : p ^ m ∣ (n / (p - 1))! :=
    ((pow_dvd_pow p (by rw [padicValNat_factorial_mul]; omega)).trans
      pow_padicValNat_dvd).trans (Nat.factorial_dvd_factorial hq)
  exact_mod_cast Nat.cast_dvd_cast (α := ℤ_[p]) hpm

variable (W K₀ : Type*) [CommRing W] [Field K₀] [CharZero K₀] [Algebra W K₀]
  [Algebra ℤ_[p] W] [Algebra ℤ_[p] K₀] [IsScalarTower ℤ_[p] W K₀]

omit [CharZero K₀] in
/-- An element of `ℤ_p` with rational value `r` maps to `r` in any `ℤ_p`-field `K₀`.
Catalogue: nt-con-the-ring-s-e-and-its-embedding-into-a-e. -/
theorem algebraMap_padicInt_eq_rat [CharZero K₀] (z : ℤ_[p]) (r : ℚ) (h : (z : ℚ_[p]) = r) :
    algebraMap ℤ_[p] K₀ z = (r : K₀) := by
  have hz : z * (r.den : ℤ_[p]) = (r.num : ℤ_[p]) := by
    apply Subtype.ext
    rw [PadicInt.coe_mul, h, PadicInt.coe_natCast, PadicInt.coe_intCast]
    exact_mod_cast Rat.mul_den_eq_num r
  have h' := congrArg (algebraMap ℤ_[p] K₀) hz
  rw [map_mul, map_natCast, map_intCast] at h'
  rw [Rat.cast_def, ← h', mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr r.den_nz)]

omit [CharZero K₀] [IsScalarTower ℤ_[p] W K₀] in
/-- Membership in `A_ε⁺` from `ℤ_p`-coefficients divisible by `⌊n/(p-1)⌋!`.
Catalogue: nt-con-the-ring-s-e-and-its-embedding-into-a-e. -/
theorem mem_lambdaEps_of_padicInt [IsScalarTower ℤ_[p] W K₀] (f : PowerSeries K₀)
    (h : ∀ n : ℕ, ∃ a : ℤ_[p], (((n / (p - 1))! : ℕ) : ℤ_[p]) ∣ a ∧
      ((p ^ (n / (p - 1)) * (n / (p - 1))! : ℕ) : K₀) * coeff n f = algebraMap ℤ_[p] K₀ a) :
    f ∈ lambdaEps p W K₀ := by
  choose a hdvd ha using h
  refine ⟨fun n => algebraMap ℤ_[p] W (a n), fun m => ?_, fun n => ?_⟩
  · filter_upwards [eventually_pow_dvd_factorial p m] with n hn
    simpa using map_dvd (algebraMap ℤ_[p] W) (hn.trans (hdvd n))
  · rw [ha, IsScalarTower.algebraMap_apply ℤ_[p] W K₀]

/-- `‖B_n‖_p ≤ p`, and `‖B_n‖_p ≤ 1` unless `(p-1) ∣ n` (von Staudt–Clausen).
Catalogue: nt-con-the-ring-s-e-and-its-embedding-into-a-e. -/
theorem norm_bernoulli_le (n : ℕ) :
    ‖((bernoulli n : ℚ) : ℚ_[p])‖ ≤ p ∧
      (¬ (p - 1) ∣ n → ‖((bernoulli n : ℚ) : ℚ_[p])‖ ≤ 1) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  have hterm : ∀ q : ℕ, q.Prime → ‖((1 : ℚ_[p]) / q)‖ ≤ p ∧ (q ≠ p → ‖((1 : ℚ_[p]) / q)‖ ≤ 1) := by
    intro q hq
    rw [norm_div, norm_one]
    by_cases hqp : q = p
    · subst hqp
      rw [Padic.norm_p, one_div, inv_inv]
      exact ⟨le_rfl, fun h => absurd rfl h⟩
    · have : ‖(q : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr
        ((Nat.coprime_primes hp.out hq).mpr (Ne.symm hqp))
      rw [this, div_one]
      exact ⟨hp1, fun _ => le_rfl⟩
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hodd
  · obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
    rw [← two_mul]
    have hB : ((bernoulli (2 * k) : ℚ) : ℚ_[p]) = (z : ℚ_[p]) -
        ∑ q ∈ Finset.range (2 * k + 2) with q.Prime ∧ (q - 1) ∣ 2 * k, (1 : ℚ_[p]) / q := by
      have : (bernoulli (2 * k) : ℚ) = z -
          ∑ q ∈ Finset.range (2 * k + 2) with q.Prime ∧ (q - 1) ∣ 2 * k, (1 : ℚ) / q := by
        rw [hz]; ring
      rw [this]; push_cast; rfl
    rw [hB]
    have hsub : ∀ a b : ℚ_[p], ‖a - b‖ ≤ max ‖a‖ ‖b‖ := fun a b => by
      simpa only [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max a (-b)
    have hz1 : ‖(z : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one z
    refine ⟨?_, fun hd => ?_⟩
    · refine (hsub _ _).trans (max_le (hz1.trans hp1) ?_)
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
        fun q hq => (hterm q (Finset.mem_filter.mp hq).2.1).1
    · refine (hsub _ _).trans (max_le hz1 ?_)
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun q hq => ?_
      obtain ⟨-, hq, hqd⟩ := Finset.mem_filter.mp hq
      exact (hterm q hq).2 fun h => hd (h ▸ hqd)
  · rcases (Nat.one_le_iff_ne_zero.mpr hodd.pos.ne').lt_or_eq with h1 | h1
    · rw [bernoulli_eq_zero_of_odd hodd h1, Rat.cast_zero, norm_zero]
      exact ⟨by positivity, fun _ => zero_le_one⟩
    · rw [← h1, bernoulli_one]
      push_cast
      rw [norm_div, norm_neg, norm_one]
      have h2 := hterm 2 Nat.prime_two
      rw [norm_div, norm_one] at h2
      refine ⟨h2.1, fun hd => h2.2 fun h => hd (by rw [← h])⟩

/-- `π_ε ↦ e^t - 1` lands in `A_ε⁺` (`e^t - 1 = Σ c_n γ_n(t)`, `c_n = p^{q(n)} q(n)!/n! ∈ ℤ_p`,
`c_n → 0`), for `p`-local `W`.
Catalogue: nt-con-the-ring-s-e-and-its-embedding-into-a-e. -/
theorem sEpsEmbedding_X_mem_lambdaEps : sEpsEmbedding W K₀ X ∈ lambdaEps p W K₀ := by
  have hι : sEpsEmbedding W K₀ X = exp K₀ - 1 := substAlgHom_X _
  refine mem_lambdaEps_of_padicInt p W K₀ _ fun n => ?_
  rw [hι]
  rcases eq_or_ne n 0 with rfl | h0
  · exact ⟨0, dvd_zero _, by simp⟩
  obtain ⟨c, hc, hdvd⟩ := exists_mul_factorial_eq p n n (padicValNat_factorial_le_div p n).1
  refine ⟨c, (dvd_mul_left _ _).trans hdvd, ?_⟩
  have h := congrArg (algebraMap ℤ_[p] K₀) hc
  rw [map_mul, map_natCast, map_natCast] at h
  rw [map_sub, coeff_exp, coeff_one, if_neg h0, sub_zero, ← h, map_div₀, map_one, map_natCast]
  field_simp [Nat.factorial_ne_zero]

/-- `π_ε = v_0 t` in `A_ε⁺`: `e^t - 1 = v_0 · t` with `v_0` and `v_0⁻¹ = t/(e^t - 1)`
(the Bernoulli series `Σ B_n t^n/n!`) both in `A_ε⁺`, for `p`-local `W` (von Staudt–Clausen).
Catalogue: nt-con-the-ring-s-e-and-its-embedding-into-a-e. -/
theorem sEpsEmbedding_X_eq_unit_mul_X :
    ∃ v ∈ lambdaEps p W K₀, ∃ w ∈ lambdaEps p W K₀, v * w = 1 ∧
      sEpsEmbedding W K₀ X = v * X := by
  have hι : sEpsEmbedding W K₀ X = exp K₀ - 1 := substAlgHom_X _
  set v : PowerSeries K₀ := mk fun n => algebraMap ℚ K₀ (1 / (n + 1)!) with hvdef
  have hv : exp K₀ - 1 = v * X := by
    ext n
    rcases n with _ | n
    · simp
    · rw [coeff_succ_mul_X, hvdef, coeff_mk, map_sub, coeff_exp, coeff_one, if_neg n.succ_ne_zero,
        sub_zero]
  refine ⟨v, ?_, bernoulliPowerSeries K₀, ?_, ?_, hι.trans hv⟩
  · refine mem_lambdaEps_of_padicInt p W K₀ _ fun n => ?_
    obtain ⟨c, hc, hdvd⟩ :=
      exists_mul_factorial_eq p n (n + 1) (padicValNat_factorial_le_div p n).2.1
    refine ⟨c, (dvd_mul_left _ _).trans hdvd, ?_⟩
    have h := congrArg (algebraMap ℤ_[p] K₀) hc
    rw [map_mul, map_natCast, map_natCast] at h
    rw [hvdef, coeff_mk, ← h, map_div₀, map_one, map_natCast]
    field_simp [Nat.factorial_ne_zero]
  · refine mem_lambdaEps_of_padicInt p W K₀ _ fun n => ?_
    obtain ⟨c, hc, hdvd⟩ := exists_mul_factorial_eq p n n (padicValNat_factorial_le_div p n).1
    have hc' := congrArg (algebraMap ℤ_[p] K₀) hc
    rw [map_mul, map_natCast, map_natCast] at hc'
    rw [bernoulliPowerSeries, coeff_mk, map_div₀, map_natCast, ← hc']
    have hn : (n ! : K₀) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    by_cases hβ : ‖((bernoulli n : ℚ) : ℚ_[p])‖ ≤ 1
    · obtain ⟨b, hb⟩ : ∃ b : ℤ_[p], (b : ℚ_[p]) = ((bernoulli n : ℚ) : ℚ_[p]) := ⟨⟨_, hβ⟩, rfl⟩
      refine ⟨c * b, ((dvd_mul_left _ _).trans hdvd).mul_right _, ?_⟩
      rw [map_mul, algebraMap_padicInt_eq_rat p K₀ b (bernoulli n) hb, eq_ratCast]
      field_simp
    · obtain ⟨hle, hnd⟩ := norm_bernoulli_le p n
      have hd : (p - 1) ∣ n := by_contra fun h => hβ (hnd h)
      have h0 : n ≠ 0 := by rintro rfl; simp at hβ
      have hlt := (padicValNat_factorial_le_div p n).2.2 hd h0
      have hpβ : ‖((p * bernoulli n : ℚ) : ℚ_[p])‖ ≤ 1 := by
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
        push_cast
        rw [norm_mul, Padic.norm_p]
        calc (p : ℝ)⁻¹ * ‖((bernoulli n : ℚ) : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ * p := by gcongr
          _ = 1 := inv_mul_cancel₀ hp0.ne'
      obtain ⟨e, he⟩ := hdvd
      have hcd : c = p * ((p : ℤ_[p]) ^ (n / (p - 1) - padicValNat p n ! - 1) *
          (((n / (p - 1))! : ℕ) : ℤ_[p]) * e) := by
        rw [he, ← Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt), pow_succ, Nat.add_sub_cancel]
        ring
      obtain ⟨b, hb⟩ : ∃ b : ℤ_[p], (b : ℚ_[p]) = ((p * bernoulli n : ℚ) : ℚ_[p]) :=
        ⟨⟨_, hpβ⟩, rfl⟩
      refine ⟨((p : ℤ_[p]) ^ (n / (p - 1) - padicValNat p n ! - 1) *
          (((n / (p - 1))! : ℕ) : ℤ_[p]) * e) * b,
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _, ?_⟩
      have hb := algebraMap_padicInt_eq_rat p K₀ b (p * bernoulli n) hb
      have hcd' := congrArg (algebraMap ℤ_[p] K₀) hcd
      rw [map_mul, map_natCast] at hcd'
      rw [map_mul, hb, hcd', eq_ratCast]
      push_cast
      field_simp
  · have h := bernoulliPowerSeries_mul_exp_sub_one K₀
    rw [hv, ← mul_assoc] at h
    exact mul_right_cancel₀ X_ne_zero (by rw [mul_comm v, h, one_mul])

/-- `k! · [t^k] (e^t - 1)^j = j! · S(k, j)`, `S` the Stirling numbers of the second kind.
Catalogue: nt-con-the-ring-s-e-and-its-embedding-into-a-e. -/
theorem factorial_mul_coeff_exp_sub_one_pow (k j : ℕ) :
    (k ! : K₀) * coeff k ((exp K₀ - 1) ^ j) = (j ! : K₀) * (Nat.stirlingSecond k j : K₀) := by
  induction k generalizing j with
  | zero =>
    rcases j with _ | j
    · simp
    · simp [coeff_zero_eq_constantCoeff_apply, zero_pow (Nat.succ_ne_zero j)]
  | succ k ih =>
    rcases j with _ | j
    · simp [coeff_one]
    · have hder : d⁄dX K₀ ((exp K₀ - 1) ^ (j + 1)) =
          C ((j + 1 : ℕ) : K₀) * ((exp K₀ - 1) ^ j + (exp K₀ - 1) ^ (j + 1)) := by
        rw [derivative_pow, map_sub, derivative_exp, Derivation.map_one_eq_zero, sub_zero,
          Nat.add_sub_cancel, ← map_natCast (C (R := K₀)) (j + 1)]
        ring
      have hd := congrArg (coeff k) hder
      rw [coeff_derivative, coeff_C_mul, map_add] at hd
      calc ((k + 1)! : K₀) * coeff (k + 1) ((exp K₀ - 1) ^ (j + 1))
          = (k ! : K₀) * (coeff (k + 1) ((exp K₀ - 1) ^ (j + 1)) * ((k : K₀) + 1)) := by
            push_cast [Nat.factorial_succ]; ring
        _ = ((j + 1 : ℕ) : K₀) * ((k ! : K₀) * coeff k ((exp K₀ - 1) ^ j) +
            (k ! : K₀) * coeff k ((exp K₀ - 1) ^ (j + 1))) := by rw [hd]; ring
        _ = _ := by
            rw [ih, ih, Nat.stirlingSecond_succ_succ]
            push_cast [Nat.factorial_succ]
            ring

/-- The `t^k`-coefficient of `log(1 + π_ε) = t`, `π_ε ↦ e^t - 1`, as a finite sum.
Catalogue: nt-con-the-ring-s-e-and-its-embedding-into-a-e. -/
theorem coeff_X_eq_sum (k M : ℕ) (hM : k ≤ M) :
    coeff k (X : PowerSeries K₀) = ∑ n ∈ Finset.range M,
      (-1 : K₀) ^ n / ((n : K₀) + 1) * coeff k ((exp K₀ - 1) ^ (n + 1)) := by
  have hvan : ∀ d, k < d → coeff k ((exp K₀ - 1) ^ d) = 0 := fun d hd => by
    have h := factorial_mul_coeff_exp_sub_one_pow K₀ k d
    rw [Nat.stirlingSecond_eq_zero_of_lt hd, Nat.cast_zero, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have h := congrArg (coeff k) (logOf_sEpsEmbedding K₀ K₀)
  have hι : sEpsEmbedding K₀ K₀ X = exp K₀ - 1 := substAlgHom_X _
  rw [hι, logOf_eq,
    show (1 : PowerSeries K₀) + (exp K₀ - 1) - 1 = exp K₀ - 1 by ring,
    coeff_subst' HasSubst.exp_sub_one] at h
  rw [← h, finsum_eq_sum_of_support_subset (s := Finset.range (M + 1)), Finset.sum_range_succ']
  · simp only [coeff_log, smul_eq_mul, Nat.succ_ne_zero, if_false, if_true, zero_mul,
      add_zero, eq_ratCast]
    refine Finset.sum_congr rfl fun n _ => ?_
    push_cast
    ring
  · intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hdM
    exact hd (by rw [hvan d (by omega), smul_zero])

/-- The convergence half, for `p`-local `W`: the partial sums of
`log [ε] = Σ (-1)^{n-1} π_ε^n/n` tend to `t` `p`-adically in `A_ε⁺` (the `N`-th remainder lies in
`p^m A_ε⁺` for `N ≥ p m`).
Catalogue: nt-con-the-ring-s-e-and-its-embedding-into-a-e. -/
theorem log_partialSum_tendsto_in_lambdaEps : ∀ m : ℕ, ∀ᶠ N in Filter.atTop,
    ∃ g ∈ lambdaEps p W K₀, X - ∑ n ∈ Finset.range N,
      C ((-1 : K₀) ^ n / ((n : K₀) + 1)) * sEpsEmbedding W K₀ X ^ (n + 1) =
        C ((p : K₀) ^ m) * g := by
  intro m
  have hι : sEpsEmbedding W K₀ X = exp K₀ - 1 := substAlgHom_X _
  rw [Filter.eventually_atTop]
  refine ⟨p * m, fun N hN => ?_⟩
  have hdvd : ∀ n, N ≤ n → p ^ m ∣ n ! := fun n hn =>
    ((pow_dvd_pow p (by rw [padicValNat_factorial_mul]; omega)).trans
      pow_padicValNat_dvd).trans (Nat.factorial_dvd_factorial (hN.trans hn))
  have hp0 : ((p : K₀) ^ m) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  set T := X - ∑ n ∈ Finset.range N,
    C ((-1 : K₀) ^ n / ((n : K₀) + 1)) * sEpsEmbedding W K₀ X ^ (n + 1) with hT
  refine ⟨C ((p : K₀) ^ m)⁻¹ * T, ?_, by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hp0, map_one, one_mul]⟩
  refine mem_lambdaEps_of_padicInt p W K₀ _ fun k => ?_
  obtain ⟨c, hc, hcd⟩ := exists_mul_factorial_eq p k k (padicValNat_factorial_le_div p k).1
  refine ⟨c * ∑ n ∈ Finset.Ico N (N + k),
      (-1 : ℤ_[p]) ^ n * ((n ! / p ^ m : ℕ) : ℤ_[p]) * (Nat.stirlingSecond k (n + 1) : ℤ_[p]),
    (((dvd_mul_left _ _).trans hcd).mul_right _), ?_⟩
  have hcK := congrArg (algebraMap ℤ_[p] K₀) hc
  rw [map_mul, map_natCast, map_natCast] at hcK
  have hcoeff : coeff k T = ∑ n ∈ Finset.Ico N (N + k),
      (-1 : K₀) ^ n / ((n : K₀) + 1) * coeff k ((exp K₀ - 1) ^ (n + 1)) := by
    rw [hT, map_sub, map_sum, hι]
    simp only [coeff_C_mul]
    rw [coeff_X_eq_sum K₀ k (N + k) (by omega),
      ← Finset.sum_range_add_sum_Ico _ (by omega : N ≤ N + k), add_sub_cancel_left]
  rw [coeff_C_mul, hcoeff, ← hcK, map_mul, map_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hnN : N ≤ n := (Finset.mem_Ico.mp hn).1
  have hA := factorial_mul_coeff_exp_sub_one_pow K₀ k (n + 1)
  have hq : ((n ! / p ^ m : ℕ) : K₀) * (p : K₀) ^ m = (n ! : K₀) := by
    exact_mod_cast Nat.div_mul_cancel (hdvd n hnN)
  have hn1 : ((n : K₀) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
  rw [Nat.factorial_succ, Nat.cast_mul] at hA
  calc algebraMap ℤ_[p] K₀ c * (k ! : K₀) *
        ((((p : K₀) ^ m)⁻¹) * ((-1 : K₀) ^ n / ((n : K₀) + 1) * coeff k ((exp K₀ - 1) ^ (n + 1))))
      = algebraMap ℤ_[p] K₀ c * (-1) ^ n * ((p : K₀) ^ m)⁻¹ * ((n : K₀) + 1)⁻¹ *
          ((k ! : K₀) * coeff k ((exp K₀ - 1) ^ (n + 1))) := by ring
    _ = _ := by
      rw [hA, ← hq]
      push_cast
      field_simp

end PLocal

section PiZero

/-- `μ_2(ℚ) = {1, -1}`.
Catalogue: nt-con-the-trace-element-0-the-ring-s-and-the-isomorphism-s-e-s-a-a. -/
theorem nthRootsFinset_two_rat : Polynomial.nthRootsFinset 2 (1 : ℚ) = {1, -1} := by
  ext x
  simp [Polynomial.mem_nthRootsFinset, sq, mul_self_eq_one_iff]

/-- `p = 2`: `π_0 = -2 + [ε] + [ε]⁻¹ = e^t + e^{-t} - 2` has coefficients `0, 0, 1` in degrees
`0, 1, 2`.
Catalogue: nt-con-the-trace-element-0-the-ring-s-and-the-isomorphism-s-e-s-a-a. -/
theorem piZero_two : coeff 0 (piZero 2 ℤ ℚ) = 0 ∧ coeff 1 (piZero 2 ℤ ℚ) = 0 ∧
    coeff 2 (piZero 2 ℤ ℚ) = 1 := by
  have hι : sEpsEmbedding ℤ ℚ X = exp ℚ - 1 := substAlgHom_X _
  have hd : (if (2 : ℕ) = 2 then 2 else 2 - 1) = 2 := by norm_num
  have h0 : constantCoeff (rescale (-1 : ℚ) (exp ℚ)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_exp]
  rw [piZero, torsionTrace, hι, hd, nthRootsFinset_two_rat, Finset.sum_pair (by norm_num)]
  simp [coeff_rescale, coeff_exp, coeff_one, h0]
  norm_num [Nat.factorial]

/-- `p = 3` (`d = p - 1 = 2`): `π_0 = 2 Σ_{2 ∣ n ≥ 1} t^n/n!` has coefficients `0, 0, 1` in
degrees `0, 1, 2`.
Catalogue: nt-con-the-trace-element-0-the-ring-s-and-the-isomorphism-s-e-s-a-a. -/
theorem piZero_three : coeff 0 (piZero 3 ℤ ℚ) = 0 ∧ coeff 1 (piZero 3 ℤ ℚ) = 0 ∧
    coeff 2 (piZero 3 ℤ ℚ) = 1 := by
  have hι : sEpsEmbedding ℤ ℚ X = exp ℚ - 1 := substAlgHom_X _
  have hd : (if (3 : ℕ) = 2 then 2 else 3 - 1) = 2 := by norm_num
  have h0 : constantCoeff (rescale (-1 : ℚ) (exp ℚ)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_exp]
  rw [piZero, torsionTrace, hι, hd, nthRootsFinset_two_rat, Finset.sum_pair (by norm_num)]
  simp [coeff_rescale, coeff_exp, coeff_one, h0]
  norm_num [Nat.factorial]

/-- `π_ε ∉ S` (`p = 3`): `e^t - 1` is not fixed by `t ↦ -t`.
Catalogue: nt-con-the-trace-element-0-the-ring-s-and-the-isomorphism-s-e-s-a-a. -/
theorem sEpsEmbedding_X_not_mem_sFixed : sEpsEmbedding ℤ ℚ X ∉ sFixed 3 ℤ ℚ := by
  have hι : sEpsEmbedding ℤ ℚ X = exp ℚ - 1 := substAlgHom_X _
  intro h
  have h2 := Subring.mem_iInf.mp (Subring.mem_inf.mp h).2 (-1)
  have h3 : rescale (-1 : ℚ) (sEpsEmbedding ℤ ℚ X) = sEpsEmbedding ℤ ℚ X :=
    Subring.mem_iInf.mp h2 (by norm_num)
  have h4 := congrArg (coeff 1) h3
  rw [hι, coeff_rescale] at h4
  norm_num [coeff_exp] at h4

/-- `π_0 ∈ S` (`p = 2`): `π_0 = [ε] + [ε]⁻¹ - 2` is the image of `(1 + X) + (1 + X)⁻¹ - 2` and
is fixed by `t ↦ ±t`.
Catalogue: nt-con-the-trace-element-0-the-ring-s-and-the-isomorphism-s-e-s-a-a. -/
theorem piZero_mem_sFixed : piZero 2 ℤ ℚ ∈ sFixed 2 ℤ ℚ := by
  have hι : sEpsEmbedding ℤ ℚ X = exp ℚ - 1 := substAlgHom_X _
  have hd : (if (2 : ℕ) = 2 then 2 else 2 - 1) = 2 := by norm_num
  have hπ : piZero 2 ℤ ℚ = (exp ℚ - 1) + rescale (-1 : ℚ) (exp ℚ - 1) := by
    rw [piZero, torsionTrace, hι, hd, nthRootsFinset_two_rat, Finset.sum_pair (by norm_num),
      rescale_one, RingHom.id_apply]
  refine Subring.mem_inf.mpr ⟨?_, Subring.mem_iInf.mpr fun ζ => Subring.mem_iInf.mpr fun hζ => ?_⟩
  · have hgeom : (mk fun n => ((-1 : ℤ) ^ n)) * (1 + X) = 1 := by
      ext n
      rcases n with _ | n
      · simp
      · simp [mul_add, coeff_succ_mul_X, pow_succ, coeff_one]
    have key := congrArg (sEpsEmbedding ℤ ℚ) hgeom
    rw [map_mul, map_add, map_one, hι, show (1 : PowerSeries ℚ) + (exp ℚ - 1) = exp ℚ by ring]
      at key
    have hneg : sEpsEmbedding ℤ ℚ (mk fun n => ((-1 : ℤ) ^ n)) = rescale (-1 : ℚ) (exp ℚ) :=
      left_inv_eq_right_inv key (exp_mul_exp_neg_eq_one (A := ℚ))
    refine ⟨(1 + X) + (mk fun n => ((-1 : ℤ) ^ n)) - 2, ?_⟩
    show sEpsEmbedding ℤ ℚ ((1 + X) + (mk fun n => ((-1 : ℤ) ^ n)) - 2) = piZero 2 ℤ ℚ
    rw [hπ, map_sub, map_add, map_add, map_one, hι, hneg, map_sub, map_one, map_ofNat]
    ring
  · have hζ' : ζ = 1 ∨ ζ = -1 := by
      simpa [sq, mul_self_eq_one_iff] using hζ
    show rescale ζ (piZero 2 ℤ ℚ) = piZero 2 ℤ ℚ
    rcases hζ' with rfl | rfl
    · rw [rescale_one, RingHom.id_apply]
    · rw [hπ, map_add, rescale_rescale]
      norm_num [rescale_one]
      ring

/-- Degenerate case `p = 1` (`d = 0`, outside the source): `μ_0 = ∅`, so `π_0 = 0`.
Catalogue: nt-con-the-trace-element-0-the-ring-s-and-the-isomorphism-s-e-s-a-a. -/
theorem piZero_one (W K₀ : Type*) [CommRing W] [Field K₀] [CharZero K₀] [Algebra W K₀] :
    piZero 1 W K₀ = 0 := by
  simp [piZero, torsionTrace, Polynomial.nthRootsFinset_zero]

end PiZero

end CyclotomicSanity
