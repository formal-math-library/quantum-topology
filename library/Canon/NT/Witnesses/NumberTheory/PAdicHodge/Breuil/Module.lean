import Canon.NumberTheory.PAdicHodge.Breuil.Module
import Canon.NumberTheory.PAdicHodge.Breuil.Module.Sanity
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.PowerSeries.Evaluation
import Mathlib.RingTheory.AdicCompletion.RingHom

noncomputable section

open CategoryTheory

namespace NT.Witnesses.NumberTheory.PAdicHodge.Breuil.Module

variable (p : ℕ) [hp : Fact p.Prime]

/-- `W(𝔽_p) = ℤ_p ⊆ ℚ_p`. -/
instance wittAlgebra : Algebra (WittVector p (ZMod p)) ℚ_[p] :=
  (PadicInt.Coe.ringHom.comp (WittVector.equiv p).toRingHom).toAlgebra

/-- The unramified Eisenstein polynomial `E = u - p` (`K = K₀ = ℚ_p`). -/
abbrev eis : Polynomial (WittVector p (ZMod p)) :=
  Polynomial.X - Polynomial.C ((p : ℕ) : WittVector p (ZMod p))

/-- The envelope `ℤ_p[u]⟨(u - p)^i/i!⟩ ⊆ ℚ_p[u]`. -/
abbrev env : Subalgebra (WittVector p (ZMod p)) (Polynomial ℚ_[p]) :=
  BreuilRing.envelope p (ZMod p) (eis p) ℚ_[p]

/-- `i! ∣ pⁱ` in `W(𝔽_p) = ℤ_p` (`v_p(i!) ≤ i`). -/
theorem exists_factorial_mul_eq_pow (i : ℕ) :
    ∃ a : WittVector p (ZMod p), (i.factorial : WittVector p (ZMod p)) * a = (p : _) ^ i := by
  obtain ⟨v, m, hm, hfac⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.factorial_ne_zero i) p
    hp.out.ne_one
  have hv : v ≤ i := by
    have h1 := sub_one_mul_padicValNat_factorial (p := p) i
    have h2 : padicValNat p i.factorial = v := by
      rw [hfac, padicValNat.mul (pow_ne_zero _ hp.out.ne_zero) (by rintro rfl; simp at hm),
        padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hm, add_zero]
    have h3 : 1 ≤ p - 1 := Nat.le_sub_of_add_le hp.out.two_le
    calc v = 1 * v := (one_mul v).symm
      _ ≤ (p - 1) * v := Nat.mul_le_mul_right _ h3
      _ = i - (p.digits i).sum := h2 ▸ h1
      _ ≤ i := Nat.sub_le _ _
  have hu : IsUnit (m : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact (Nat.Prime.coprime_iff_not_dvd hp.out).2 hm
  refine ⟨(WittVector.equiv p).symm (↑hu.unit⁻¹ * (p : ℤ_[p]) ^ (i - v)), ?_⟩
  apply (WittVector.equiv p).injective
  rw [map_mul, map_pow, map_natCast, map_natCast, RingEquiv.apply_symm_apply, hfac, Nat.cast_mul,
    Nat.cast_pow]
  calc ((p : ℤ_[p]) ^ v * m) * (↑hu.unit⁻¹ * (p : ℤ_[p]) ^ (i - v))
      = (p : ℤ_[p]) ^ v * (p : ℤ_[p]) ^ (i - v) * (m * ↑hu.unit⁻¹) := by ring
    _ = (p : ℤ_[p]) ^ i := by
      rw [IsUnit.mul_val_inv, mul_one, ← pow_add, Nat.add_sub_cancel' hv]

local notation "W" => WittVector p (ZMod p)
local notation "K[X]" => Polynomial ℚ_[p]

/-- `(p z)^i/i!` lies in the envelope with `z`. -/
theorem mem_env_of_factorial_mul {z : K[X]} (hz : z ∈ env p) {i : ℕ} {y : K[X]}
    (hy : (i.factorial : K[X]) * y = ((p : K[X]) * z) ^ i) : y ∈ env p := by
  obtain ⟨a, ha⟩ := exists_factorial_mul_eq_pow p i
  have : y = algebraMap W K[X] a * z ^ i := by
    apply mul_left_cancel₀
      (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero i) : (i.factorial : K[X]) ≠ 0)
    rw [hy, ← mul_assoc, ← map_natCast (algebraMap W K[X]) i.factorial, ← map_mul, ha,
      map_pow,
      map_natCast, mul_pow]
  exact this ▸ Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a) (Subalgebra.pow_mem _ hz i)

/-- `E(u) = u - p` in `ℚ_p[u]`. -/
theorem aeval_eis : Polynomial.aeval (Polynomial.X : K[X]) (eis p) = Polynomial.X - (p : K[X]) := by
  simp [eis]

/-- `u` lies in the envelope. -/
theorem X_mem_env : (Polynomial.X : K[X]) ∈ env p := Algebra.subset_adjoin (Set.mem_insert _ _)

/-- The divided powers `(u - p)^i/i!` lie in the envelope. -/
theorem mem_env_of_factorial_mul_eq {i : ℕ} (hi : 1 ≤ i) {y : K[X]}
    (hy : (i.factorial : K[X]) * y = (Polynomial.X - (p : K[X])) ^ i) : y ∈ env p :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, hi, by rw [aeval_eis]; exact hy⟩)

/-- `φ(E) = u^p - p = p w` with `w` in the envelope. -/
theorem exists_p_mul_eq : ∃ w ∈ env p, (p : K[X]) * w = Polynomial.X ^ p - (p : K[X]) := by
  have hY : Polynomial.X - (p : K[X]) ∈ env p :=
    mem_env_of_factorial_mul_eq p le_rfl (by rw [Nat.factorial_one, Nat.cast_one, one_mul, pow_one])
  have hg : (p.factorial : K[X]) * (Polynomial.C ((p.factorial : ℚ_[p])⁻¹) *
      (Polynomial.X - (p : K[X])) ^ p) = (Polynomial.X - (p : K[X])) ^ p := by
    rw [← mul_assoc, ← map_natCast Polynomial.C, ← Polynomial.C_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero p)), Polynomial.C_1, one_mul]
  have hgm := mem_env_of_factorial_mul_eq p hp.out.one_lt.le hg
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out (⟨_, hY⟩ : env p) (p : env p)
  have hr' := congrArg Subtype.val hr
  push_cast at hr'
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.out.one_lt.le).symm⟩
  refine ⟨(q.factorial : K[X]) * (Polynomial.C ((p.factorial : ℚ_[p])⁻¹) *
      (Polynomial.X - (p : K[X])) ^ p) + (p : K[X]) ^ q - 1 +
    (Polynomial.X - (p : K[X])) * (p : K[X]) * (r : K[X]), ?_, ?_⟩
  · have := r.2
    apply_rules [Subalgebra.add_mem, Subalgebra.sub_mem, Subalgebra.mul_mem, Subalgebra.pow_mem,
      Subalgebra.natCast_mem, Subalgebra.one_mem, Subalgebra.neg_mem]
  · have hfac : (p : K[X]) * (q.factorial : K[X]) = (p.factorial : K[X]) := by
      have h : p * q.factorial = p.factorial := by rw [hq, Nat.factorial_succ]
      exact_mod_cast h
    have hpow : (p : K[X]) * (p : K[X]) ^ q = (p : K[X]) ^ p := by
      rw [← pow_succ', ← hq]
    linear_combination (Polynomial.C ((p.factorial : ℚ_[p])⁻¹) *
      (Polynomial.X - (p : K[X])) ^ p) * hfac + hg + hpow - hr'

/-- `u ↦ u^p` on `ℚ_p[u]`, the identity on `ℚ_p ⊇ ℤ_p = W(𝔽_p)`. -/
abbrev expandHom : K[X] →ₐ[W] K[X] := (Polynomial.expand ℚ_[p] p).restrictScalars W

/-- `u ↦ u^p` preserves the envelope. -/
theorem env_le_comap : env p ≤ (env p).comap (expandHom p) := by
  refine Algebra.adjoin_le ?_
  rintro y (rfl | ⟨i, hi, hy⟩)
  · show Polynomial.expand ℚ_[p] p Polynomial.X ∈ env p
    rw [Polynomial.expand_X]
    exact Subalgebra.pow_mem _ (X_mem_env p) p
  · obtain ⟨w, hw, hpw⟩ := exists_p_mul_eq p
    refine mem_env_of_factorial_mul p hw (i := i) ?_
    have h := congrArg (Polynomial.expand ℚ_[p] p) hy
    rw [aeval_eis, map_mul, map_natCast, map_pow, map_sub, map_natCast, Polynomial.expand_X,
      ← hpw] at h
    exact h

/-- `φ` on the envelope. -/
def envFrob : env p →ₐ[W] env p :=
  ((expandHom p).comp (env p).val).codRestrict (env p) fun x => env_le_comap p x.2

/-- The ideal `(p)` of the envelope. -/
abbrev ideal : Ideal (env p) := Ideal.span {((p : ℕ) : env p)}

/-- `φ` preserves `(p)ⁿ`. -/
theorem ideal_pow_le_comap (n : ℕ) :
    ideal p ^ n ≤ (ideal p ^ n).comap (envFrob p).toRingHom := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, Ideal.map_span, Set.image_singleton,
    map_natCast]

/-- The stages of an adic completion are compatible. -/
theorem factorPow_evalₐ {R : Type*} [CommRing R] (I : Ideal R) {m n : ℕ} (hle : m ≤ n)
    (x : AdicCompletion I R) :
    Ideal.Quotient.factorPow I hle (AdicCompletion.evalₐ I n x) =
      AdicCompletion.evalₐ I m x := by
  obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective I R x
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk]
  exact AdicCompletion.Ideal.mk_eq_mk I hle c

local notation "SS" => BreuilRing p (ZMod p) (eis p) ℚ_[p]

/-- The family `S → env/(p)ⁿ → env/(p)ⁿ` inducing `φ_S`. -/
def frobStage (n : ℕ) : SS →+* env p ⧸ ideal p ^ n :=
  (Ideal.quotientMap (ideal p ^ n) (envFrob p).toRingHom (ideal_pow_le_comap p n)).comp
    (AdicCompletion.evalₐ (ideal p) n).toRingHom

/-- Unfolding `frobStage`. -/
theorem frobStage_apply (n : ℕ) (x : SS) :
    frobStage p n x = Ideal.quotientMap (ideal p ^ n) (envFrob p).toRingHom
      (ideal_pow_le_comap p n) (AdicCompletion.evalₐ (ideal p) n x) := rfl

/-- The stages of `φ_S` are compatible. -/
theorem frobStage_compat {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (ideal p) hle).comp (frobStage p n) = frobStage p m := by
  ext x
  rw [RingHom.comp_apply, frobStage_apply, frobStage_apply, ← factorPow_evalₐ _ hle x]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (ideal p) n x)
  rw [← hy]
  rfl

/-- Breuil's Frobenius `φ_S` on `S` for `k = 𝔽_p`, `E = u - p`. -/
def frobS : SS →+* SS :=
  AdicCompletion.liftRingHom (ideal p) (frobStage p) (frobStage_compat p)

/-- The stages of `env → S`. -/
theorem evalₐ_algebraMap (n : ℕ) (y : env p) :
    AdicCompletion.evalₐ (ideal p) n (algebraMap (env p) SS y) = Ideal.Quotient.mk _ y :=
  AdicCompletion.evalₐ_of _ n y

/-- Breuil's Frobenius `φ_S` for `k = 𝔽_p`, `K₀ = ℚ_p`, `E = u - p`: `F = id` on
`W(𝔽_p) = ℤ_p`, `u ↦ u^p`. -/
def frobeniusS : BreuilRing.Frobenius p (ZMod p) (eis p) ℚ_[p] where
  toRingHom := frobS p
  map_algebraMap w := by
    rw [WittVector.frobenius_zmodp]
    refine AdicCompletion.ext_evalₐ fun n => ?_
    rw [frobS, AdicCompletion.evalₐ_liftRingHom]
    show frobStage p n (algebraMap (env p) SS (algebraMap W (env p) w)) =
      AdicCompletion.evalₐ (ideal p) n (algebraMap (env p) SS (algebraMap W (env p) w))
    rw [frobStage_apply, evalₐ_algebraMap, Ideal.quotientMap_mk]
    exact congrArg _ ((envFrob p).commutes w)
  map_u := by
    refine AdicCompletion.ext_evalₐ fun n => ?_
    rw [frobS, AdicCompletion.evalₐ_liftRingHom, frobStage_apply, BreuilRing.u,
      evalₐ_algebraMap,
      Ideal.quotientMap_mk, map_pow, evalₐ_algebraMap, ← map_pow]
    exact congrArg _ (Subtype.ext (Polynomial.expand_X (R := ℚ_[p]) p))

/-- Elements of the envelope are integral at `u = p`. -/
theorem norm_eval_le_one {e : K[X]} (he : e ∈ env p) : ‖e.eval (p : ℚ_[p])‖ ≤ 1 := by
  induction he using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨i, hi, hy⟩
    · rw [Polynomial.eval_X]; exact Padic.norm_p_lt_one.le
    · have h := congrArg (Polynomial.eval (p : ℚ_[p])) hy
      rw [aeval_eis, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_natCast, sub_self,
        zero_pow (by omega), mul_eq_zero] at h
      rcases h with h | h
      · exact absurd h (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero i))
      · rw [h, norm_zero]; exact zero_le_one
  | algebraMap w =>
    rw [Polynomial.algebraMap_apply, Polynomial.eval_C]
    exact PadicInt.norm_le_one ((WittVector.equiv p) w)
  | add x y _ _ hx hy =>
    rw [Polynomial.eval_add]; exact (Padic.nonarchimedean _ _).trans (max_le hx hy)
  | mul x y _ _ hx hy =>
    rw [Polynomial.eval_mul, norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy

/-- `p` is not a unit of the envelope. -/
theorem not_isUnit_p : ¬ IsUnit ((p : ℕ) : env p) := by
  rintro ⟨u, hu⟩
  have h := congrArg (fun e : env p => Polynomial.eval (p : ℚ_[p]) (e : K[X])) u.mul_inv
  simp only [hu, Subalgebra.coe_mul, Subalgebra.coe_one, Polynomial.eval_mul,
    Polynomial.eval_one] at h
  have h2 := congrArg norm h
  push_cast at h2
  rw [Polynomial.eval_natCast, norm_mul, norm_one] at h2
  have h3 := norm_eval_le_one p (↑u⁻¹ : env p).2
  have h4 : ‖((p : ℕ) : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  nlinarith [norm_nonneg ((p : ℕ) : ℚ_[p]),
    norm_nonneg (Polynomial.eval (p : ℚ_[p]) (↑↑u⁻¹ : K[X]))]

/-- `S ≠ 0`: `p` is not a unit of `W(k)[u]⟨E^i/i!⟩` (evaluate at `u = p`). -/
instance nontrivial : Nontrivial SS := by
  refine ⟨⟨0, 1, fun h => not_isUnit_p p ?_⟩⟩
  have h1 := congrArg (AdicCompletion.evalₐ (ideal p) 1) h
  rw [map_zero, map_one] at h1
  have h2 := Ideal.Quotient.zero_eq_one_iff.1 h1
  rw [pow_one, Ideal.span_singleton_eq_top] at h2
  exact h2

/-- `u` in the envelope. -/
abbrev uEnv : env p := ⟨Polynomial.X, X_mem_env p⟩

/-- `u^{pn} ∈ pⁿ env`. -/
theorem uEnv_pow_mem (n : ℕ) : uEnv p ^ (p * n) ∈ ideal p ^ n := by
  obtain ⟨w, hw, hpw⟩ := exists_p_mul_eq p
  have h : uEnv p ^ p =
      ((p : ℕ) : env p) * ⟨w + 1, Subalgebra.add_mem _ hw (Subalgebra.one_mem _)⟩ :=
    Subtype.ext (by push_cast; linear_combination -hpw)
  rw [pow_mul, h, mul_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n)

/-- `u` is nilpotent modulo `pⁿ`. -/
theorem isNilpotent_mk_uEnv (n : ℕ) : IsNilpotent (Ideal.Quotient.mk (ideal p ^ n) (uEnv p)) :=
  ⟨p * n, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact uEnv_pow_mem p n⟩

/-- `𝔖 → env/(p)ⁿ`, `Σ aⱼ uʲ ↦ Σ aⱼ uʲ` (a finite sum: `u^{pn} ∈ pⁿ env`). -/
def kisinStage (n : ℕ) : BreuilKisinRing p (ZMod p) →+* env p ⧸ ideal p ^ n :=
  letI : UniformSpace W := ⊥
  haveI : DiscreteTopology W := inferInstance
  letI : UniformSpace (env p ⧸ ideal p ^ n) := ⊥
  haveI : DiscreteTopology (env p ⧸ ideal p ^ n) := inferInstance
  haveI : IsTopologicalRing (env p ⧸ ideal p ^ n) := DiscreteTopology.topologicalRing
  haveI h : PowerSeries.HasEval (Ideal.Quotient.mk (ideal p ^ n) (uEnv p)) := by
    have := isNilpotent_mk_uEnv p n
    exact this.isTopologicallyNilpotent
  PowerSeries.eval₂Hom (φ := (Ideal.Quotient.mk _).comp (algebraMap W (env p)))
    continuous_of_discreteTopology h

/-- `𝔖 → env/pⁿ` on constants. -/
theorem kisinStage_C (n : ℕ) (w : W) :
    kisinStage p n (PowerSeries.C w) = Ideal.Quotient.mk _ (algebraMap W (env p) w) := by
  let : UniformSpace W := ⊥
  have : DiscreteTopology W := inferInstance
  let : UniformSpace (env p ⧸ ideal p ^ n) := ⊥
  have : DiscreteTopology (env p ⧸ ideal p ^ n) := inferInstance
  have : IsTopologicalRing (env p ⧸ ideal p ^ n) := DiscreteTopology.topologicalRing
  rw [kisinStage, PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_C]
  rfl

/-- `𝔖 → env/pⁿ` on `u`. -/
theorem kisinStage_X (n : ℕ) :
    kisinStage p n PowerSeries.X = Ideal.Quotient.mk _ (uEnv p) := by
  let : UniformSpace W := ⊥
  have : DiscreteTopology W := inferInstance
  let : UniformSpace (env p ⧸ ideal p ^ n) := ⊥
  have : DiscreteTopology (env p ⧸ ideal p ^ n) := inferInstance
  have : IsTopologicalRing (env p ⧸ ideal p ^ n) := DiscreteTopology.topologicalRing
  rw [kisinStage, PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_X]

/-- The stages of `𝔖 → S` are compatible. -/
theorem kisinStage_compat {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (ideal p) hle).comp (kisinStage p n) = kisinStage p m := by
  let : UniformSpace W := ⊥
  have : DiscreteTopology W := inferInstance
  let : UniformSpace (env p ⧸ ideal p ^ n) := ⊥
  have : DiscreteTopology (env p ⧸ ideal p ^ n) := inferInstance
  have : IsTopologicalRing (env p ⧸ ideal p ^ n) := DiscreteTopology.topologicalRing
  let : UniformSpace (env p ⧸ ideal p ^ m) := ⊥
  have : DiscreteTopology (env p ⧸ ideal p ^ m) := inferInstance
  have : IsTopologicalRing (env p ⧸ ideal p ^ m) := DiscreteTopology.topologicalRing
  refine RingHom.coe_inj ?_
  have hE : PowerSeries.HasEval (Ideal.Quotient.mk (ideal p ^ n) (uEnv p)) :=
    (isNilpotent_mk_uEnv p n).isTopologicallyNilpotent
  have key := PowerSeries.comp_eval₂ (φ := (Ideal.Quotient.mk _).comp (algebraMap W (env p)))
    continuous_of_discreteTopology hE (T := env p ⧸ ideal p ^ m)
    (ε := Ideal.Quotient.factorPow (ideal p) hle)
    continuous_of_discreteTopology
  rw [RingHom.coe_comp, kisinStage, kisinStage, PowerSeries.coe_eval₂Hom,
    PowerSeries.coe_eval₂Hom, key]
  rfl

/-- `𝔖 = W(𝔽_p)[[u]] → S`, `u ↦ u`. -/
def kisinToS : BreuilKisinRing p (ZMod p) →+* SS :=
  AdicCompletion.liftRingHom (ideal p) (kisinStage p) (kisinStage_compat p)

/-- The map `𝔖 → S` of §12.3 for `k = 𝔽_p`, `E = u - p`: the identity on `ℤ_p`,
`u ↦ u`. -/
def ofBreuilKisinRing : BreuilRing.OfBreuilKisinRing p (ZMod p) (eis p) ℚ_[p] where
  toRingHom := kisinToS p
  map_C w := AdicCompletion.ext_evalₐ fun n => by
    rw [kisinToS, AdicCompletion.evalₐ_liftRingHom, kisinStage_C]
    exact (evalₐ_algebraMap p n _).symm
  map_X := AdicCompletion.ext_evalₐ fun n => by
    rw [kisinToS, AdicCompletion.evalₐ_liftRingHom, kisinStage_X, BreuilRing.u,
      evalₐ_algebraMap]

/-- Two ring maps out of `𝔖 = W(𝔽_p)[[u]]` that agree on constants and on `u`, and kill a power
of `u`, are equal (split off the first `N` coefficients). -/
theorem ringHom_ext_of_X_pow {A : Type*} [CommRing A] {f g : BreuilKisinRing p (ZMod p) →+* A}
    (hC : ∀ w, f (PowerSeries.C w) = g (PowerSeries.C w)) (hX : f PowerSeries.X = g PowerSeries.X)
    {N : ℕ} (hN : f PowerSeries.X ^ N = 0) : f = g := by
  have hpoly : f.comp Polynomial.coeToPowerSeries.ringHom =
      g.comp Polynomial.coeToPowerSeries.ringHom := by
    refine Polynomial.ringHom_ext (fun w => ?_) ?_
    · simpa only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_C] using hC w
    · simpa only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_X] using hX
  refine RingHom.ext fun a => ?_
  have ha := RingHom.congr_fun hpoly (a.trunc N)
  rw [RingHom.comp_apply, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply] at ha
  rw [a.eq_X_pow_mul_shift_add_trunc N, map_add, map_add, map_mul, map_mul, map_pow, map_pow,
    ← hX, hN, zero_mul, zero_mul, zero_add, zero_add, ha]

/-- At each stage, `φ` on `env/(p)ⁿ` after `𝔖 → env/(p)ⁿ` is `𝔖 → env/(p)ⁿ` after `φ_𝔖`. -/
theorem quotientMap_comp_kisinStage (n : ℕ) :
    (Ideal.quotientMap (ideal p ^ n) (envFrob p).toRingHom (ideal_pow_le_comap p n)).comp
      (kisinStage p n) = (kisinStage p n).comp (BreuilKisinRing.frobenius p (ZMod p)) := by
  have hF : ∀ a, BreuilKisinRing.frobenius p (ZMod p) a =
      PowerSeries.expand p hp.out.ne_zero a := fun a => by
    have hm : PowerSeries.map (WittVector.frobenius : WittVector p (ZMod p) →+* _) a = a :=
      PowerSeries.ext fun i => by rw [PowerSeries.coeff_map, WittVector.frobenius_zmodp]
    rw [BreuilKisinRing.frobenius, RingHom.comp_apply, hm]
    rfl
  refine ringHom_ext_of_X_pow (A := env p ⧸ ideal p ^ n) p (fun w => ?_) ?_ (N := p * n) ?_
  · rw [RingHom.comp_apply, RingHom.comp_apply, kisinStage_C, Ideal.quotientMap_mk, hF,
      PowerSeries.expand_C, kisinStage_C]
    exact congrArg _ ((envFrob p).commutes w)
  · rw [RingHom.comp_apply, RingHom.comp_apply, kisinStage_X, Ideal.quotientMap_mk, hF,
      PowerSeries.expand_X, map_pow, kisinStage_X, ← map_pow]
    exact congrArg _ (Subtype.ext (Polynomial.expand_X (R := ℚ_[p]) p))
  · rw [RingHom.comp_apply, kisinStage_X, ← map_pow, ← map_pow,
      (Ideal.Quotient.eq_zero_iff_mem).2 (uEnv_pow_mem p n), map_zero]

/-- `φ_S ∘ ι = ι ∘ φ_𝔖` on all of `𝔖` for `k = 𝔽_p`, `K₀ = ℚ_p`, `E = u - p`: the hypothesis
`hφ` of Breuil's base change functor holds at these witnesses. -/
theorem frobeniusS_ofBreuilKisinRing (a : BreuilKisinRing p (ZMod p)) :
    (frobeniusS p).toRingHom ((ofBreuilKisinRing p).toRingHom a) =
      (ofBreuilKisinRing p).toRingHom (BreuilKisinRing.frobenius p (ZMod p) a) := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  change AdicCompletion.evalₐ (ideal p) n (frobS p (kisinToS p a)) =
    AdicCompletion.evalₐ (ideal p) n (kisinToS p (BreuilKisinRing.frobenius p (ZMod p) a))
  rw [frobS, AdicCompletion.evalₐ_liftRingHom, frobStage_apply, kisinToS,
    AdicCompletion.evalₐ_liftRingHom, AdicCompletion.evalₐ_liftRingHom]
  exact RingHom.congr_fun (quotientMap_comp_kisinStage p n) a

/-- Example 12.2.2's `M(ℚ_p/ℤ_p) = (S, Fil¹ = S, φ_S)` over the concrete `S`. -/
abbrev breuilModuleQpZp : BreuilModule (frobeniusS p) := BreuilRing.muModule (frobeniusS p)

/-- `M([a])` for `a ∈ ℤ_p = End(ℚ_p/ℤ_p)`: multiplication by `a` on `M(ℚ_p/ℤ_p) = S`. -/
def scalarHom (a : W) :
    BreuilModule.Hom (frobeniusS p) (breuilModuleQpZp p) (breuilModuleQpZp p) where
  toLinearMap := LinearMap.mulLeft SS (algebraMap W SS a)
  map_fil _ _ := Submodule.mem_top
  map_phi m := by
    change algebraMap W SS a * frobS p m.1 = frobS p (algebraMap W SS a * m.1)
    rw [map_mul]
    congr 1
    exact (((frobeniusS p).map_algebraMap a).trans (by rw [WittVector.frobenius_zmodp])).symm

/-- `M([p])`: multiplication by `p` on `M(ℚ_p/ℤ_p)`, a morphism of `BT^φ_{/S}`. -/
def homMulP : BreuilModule.Hom (frobeniusS p) (breuilModuleQpZp p) (breuilModuleQpZp p) :=
  scalarHom p (p : W)

/-- `S ⊗_{φ,𝔖} 𝔖 = (S, Fil¹ S, φ_S)`: the unit object of §12.3's `S`-modules with `Fil¹`
and `φ`. -/
abbrev filPhiUnit : BreuilRing.FilPhiModule (frobeniusS p) where
  carrier := ModuleCat.of SS SS
  fil := BreuilRing.filOne p (ZMod p) (eis p) ℚ_[p]
  phi := { toFun := fun x => frobS p x, map_add' := map_add (frobS p),
           map_smul' := map_mul (frobS p) }

/-- Multiplication by `p` on `(S, Fil¹ S, φ_S)`: preserves the ideal `Fil¹ S`, commutes with
`φ_S` (`φ_S(p) = p`). -/
def filPhiHomMulP : BreuilRing.FilPhiModule.Hom (frobeniusS p) (filPhiUnit p) (filPhiUnit p) where
  toLinearMap := (LinearMap.mulLeft SS ((p : ℕ) : SS) : SS →ₗ[SS] SS)
  map_fil m hm := Ideal.mul_mem_left (BreuilRing.filOne p (ZMod p) (eis p) ℚ_[p])
    ((p : ℕ) : SS) (show (m : SS) ∈ BreuilRing.filOne p (ZMod p) (eis p) ℚ_[p] from hm)
  map_phi m := by
    change ((p : ℕ) : SS) * frobS p (m : SS) = frobS p (((p : ℕ) : SS) * (m : SS))
    rw [map_mul, map_natCast]

/-- Breuil's Frobenius `φ_S` on `S` for `p = 3`, `k = 𝔽_3`, `K₀ = ℚ_3`, `E = u - 3`:
`F = id` on `W(𝔽_3) = ℤ_3`, `φ_S(u) = u³`; `S ≠ 0` (`nontrivial`).
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §12.2, prose, p. 188. -/
def frobeniusThree : BreuilRing.Frobenius 3 (ZMod 3) (eis 3) ℚ_[3] := frobeniusS 3

/-- The map `𝔖 = ℤ_3[[u]] → S` for `p = 3`, `E = u - 3`: `a ↦ a` on `ℤ_3`, `u ↦ u`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §12.3, unnumbered, p. 191. -/
def ofBreuilKisinRingThree : BreuilRing.OfBreuilKisinRing 3 (ZMod 3) (eis 3) ℚ_[3] :=
  ofBreuilKisinRing 3

/-- Example 12.2.2's `M(ℚ_3/ℤ_3) = (S, Fil¹ = S, φ_S)`, an object of `BT^φ_{/S}` over the
concrete `S` of `p = 3`, `E = u - 3`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 12.2.1, Example 12.2.2,
p. 189. -/
def breuilModuleThree : BreuilModule (frobeniusS 3) := breuilModuleQpZp 3

/-- `M([3]) : M(ℚ_3/ℤ_3) → M(ℚ_3/ℤ_3)`, multiplication by `3`, a morphism of `BT^φ_{/S}`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 12.2.1, p. 189. -/
def homMulThree : BreuilModule.Hom (frobeniusS 3) (breuilModuleQpZp 3) (breuilModuleQpZp 3) :=
  homMulP 3

/-- `(S, Fil¹ S, φ_S) = S ⊗_{φ,𝔖} 𝔖` over the concrete `S` of `p = 3`, `E = u - 3`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §12.3, unnumbered, p. 191. -/
def filPhiModuleThree : BreuilRing.FilPhiModule (frobeniusS 3) := filPhiUnit 3

/-- Multiplication by `3` on `(S, Fil¹ S, φ_S)` for `p = 3`, `E = u - 3`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §12.3, unnumbered, p. 191. -/
def filPhiHomMulThree :
    BreuilRing.FilPhiModule.Hom (frobeniusS 3) (filPhiUnit 3) (filPhiUnit 3) :=
  filPhiHomMulP 3

/-- Breuil's functor `M ↦ S ⊗_{φ,𝔖} M` for `p = 3`, `k = 𝔽_3`, `K₀ = ℚ_3`, `E = u - 3`, its
hypothesis `φ_S ∘ ι = ι ∘ φ_𝔖` discharged by `frobeniusS_ofBreuilKisinRing`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §12.3, unnumbered, p. 191. -/
def breuilBaseChangeThree :
    BreuilKisinModule 3 (ZMod 3) (eis 3) ⥤ BreuilRing.FilPhiModule (frobeniusS 3) :=
  BreuilKisinModule.breuilBaseChange (frobeniusS 3) (ofBreuilKisinRing 3)
    (frobeniusS_ofBreuilKisinRing 3)

/-- `S ⊗_{φ,𝔖} 𝔖` for `p = 3`, `E = u - 3` (`S ≠ 0`): the functor's value on the unit object
`(𝔖, φ_𝔖)`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §12.3, unnumbered, p. 191. -/
def breuilTensorUnitThree : BreuilRing.FilPhiModule (frobeniusS 3) :=
  breuilBaseChangeThree.obj (BreuilRing.breuilKisinUnit (E := eis 3))

end NT.Witnesses.NumberTheory.PAdicHodge.Breuil.Module
