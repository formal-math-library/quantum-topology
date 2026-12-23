import Canon.Other.Proofs.DiagramAlgebra.CategorifiedQuantumGroup.Categorification
import Canon.Other.Proofs.DiagramAlgebra.CategorifiedQuantumGroup.DividedPower.Sequence
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Commutation
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.IntegralFormMap
import Mathlib.RingTheory.Localization.BaseChange

/-!
# The map from the integral idempotented quantum group to the Grothendieck group

Sending a word to the class of its path defines a map to `ℚ(q) ⊗ K₀` which kills the defining
relations when the quantum Serre relations hold in `K₀`. If `K₀` is torsion free it embeds in this
extension, and if a power of a generator is the quantum factorial times a class, the image of the
integral form lies in `K₀`.

## Main statements

* `Canon.CategorifiedQuantumGroup.exists_categorificationMap`: the homomorphism `γ`.
-/

noncomputable section

open CategoryTheory TensorProduct

namespace Canon

attribute [local instance] KLR.laurentAlgebra

/-! ### Laurent polynomials and `ℚ(q)` -/

/-- A rational polynomial becomes a Laurent polynomial after multiplication by an integer. -/
lemma exists_intCast_mul_eq_integralLaurentHom (p : Polynomial ℚ) :
    ∃ (N : ℤ) (r : LaurentPolynomial ℤ), N ≠ 0 ∧
      algebraMap (Polynomial ℚ) (RatFunc ℚ) p * N = integralLaurentHom r := by
  induction p using Polynomial.induction_on' with
  | add p p' hp hp' =>
    obtain ⟨N, r, hN, h⟩ := hp
    obtain ⟨N', r', hN', h'⟩ := hp'
    refine ⟨N * N', r * (N' : LaurentPolynomial ℤ) + r' * (N : LaurentPolynomial ℤ),
      mul_ne_zero hN hN', ?_⟩
    rw [map_add, map_add, map_mul, map_mul, map_intCast, map_intCast, ← h, ← h']
    push_cast
    ring
  | monomial n c =>
    refine ⟨c.den, (c.num : LaurentPolynomial ℤ) * LaurentPolynomial.T n,
      Int.natCast_ne_zero.2 c.den_ne_zero, ?_⟩
    have hc : (c : RatFunc ℚ) * c.den = c.num := by exact_mod_cast c.mul_den_eq_num
    rw [map_mul, map_intCast, integralLaurentHom_T, zpow_natCast, Units.val_pow_eq_pow_val,
      coe_qVar, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X,
      RatFunc.algebraMap_C, eq_ratCast, ← hc]
    push_cast
    ring

/-- `ℚ(q)` is the fraction field of the Laurent polynomials over `ℤ`. -/
lemma isFractionRing_ratFunc : IsFractionRing (LaurentPolynomial ℤ) (RatFunc ℚ) where
  map_units y := isUnit_iff_ne_zero.2 fun h => nonZeroDivisors.coe_ne_zero y
    (integralLaurentHom_injective (h.trans (map_zero _).symm))
  surj z := by
    obtain ⟨N, r, hN, hr⟩ := exists_intCast_mul_eq_integralLaurentHom z.num
    obtain ⟨M, s, hM, hs⟩ := exists_intCast_mul_eq_integralLaurentHom z.denom
    have hd : algebraMap (Polynomial ℚ) (RatFunc ℚ) z.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero z.denom_ne_zero
    have h0 : s * (N : LaurentPolynomial ℤ) ≠ 0 := fun h => by
      have h' := congrArg integralLaurentHom h
      rw [map_mul, map_intCast, ← hs, map_zero] at h'
      exact mul_ne_zero (mul_ne_zero hd (Int.cast_ne_zero.2 hM)) (Int.cast_ne_zero.2 hN) h'
    refine ⟨(r * (M : LaurentPolynomial ℤ), ⟨_, mem_nonZeroDivisors_of_ne_zero h0⟩), ?_⟩
    show z * integralLaurentHom (s * (N : LaurentPolynomial ℤ)) =
      integralLaurentHom (r * (M : LaurentPolynomial ℤ))
    rw [map_mul, map_mul, map_intCast, map_intCast, ← hr, ← hs]
    have hz : z * algebraMap (Polynomial ℚ) (RatFunc ℚ) z.denom =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) z.num :=
      (eq_div_iff hd).1 z.num_div_denom.symm
    linear_combination (M : RatFunc ℚ) * (N : RatFunc ℚ) * hz
  exists_of_eq h := ⟨1, by rw [integralLaurentHom_injective h]⟩

/-- A torsion free module over the Laurent polynomials embeds in its extension to `ℚ(q)`. -/
lemma one_tmul_injective_of_torsionFree {M : Type*} [AddCommGroup M]
    [Module (LaurentPolynomial ℤ) M]
    (h : ∀ (c : LaurentPolynomial ℤ) (x : M), c ≠ 0 → c • x = 0 → x = 0) :
    Function.Injective fun x : M => (1 : RatFunc ℚ) ⊗ₜ[LaurentPolynomial ℤ] x := by
  have := isFractionRing_ratFunc
  intro x y e
  have h0 : TensorProduct.mk (LaurentPolynomial ℤ) (RatFunc ℚ) M 1 (x - y) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact e
  obtain ⟨s, hs⟩ :=
    (IsLocalizedModule.eq_zero_iff (nonZeroDivisors (LaurentPolynomial ℤ)) _).1 h0
  exact sub_eq_zero.1 (h s _ (nonZeroDivisors.coe_ne_zero s) hs)

namespace CategorifiedQuantumGroup

open RootDatum TwoPresentation TwoPresentation.K0 SignedIndex

universe u v w

variable {I : Type u} {X : Type v} {k : Type w} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  (R : RootDatum D X) (P : KLRParameters D k)

/-- The quantum Serre relations in the Grothendieck group, for the upward strands (`σ = pos`) or
the downward ones (`σ = neg`). -/
def SerreHolds (σ : I → SignedIndex I) : Prop :=
  ∀ (i j : I), i ≠ j → ∀ (lam mu : X) (h : ∀ s ∈ Finset.range ((1 - D.a i j).toNat + 1),
      lam + R.seqWeight (List.replicate ((1 - D.a i j).toNat - s) (σ i) ++ [σ j] ++
        List.replicate s (σ i)) = mu),
    ∑ s ∈ (Finset.range ((1 - D.a i j).toNat + 1)).attach,
      ((-1) ^ (s : ℕ) * qBinom (KLR.qUnit (D.d i)) (1 - D.a i j).toNat s :
        LaurentPolynomial ℤ) •
        K0.ofPath (S := presentation R P) _ (h s s.2) = 0

/-- `ℚ(q) ⊗ K₀`. -/
abbrev ratK0 (lam mu : X) : Type _ :=
  RatFunc ℚ ⊗[LaurentPolynomial ℤ] K0 (presentation R P) lam mu

/-- A combination of words to the combination of the classes of those leading from `λ` to `μ`. -/
def wordClass (lam mu : X) : FreeWord I →ₗ[RatFunc ℚ] ratK0 R P lam mu :=
  open scoped Classical in
  (MonoidAlgebra.basis (FreeMonoid (SignedIndex I)) (RatFunc ℚ)).constr (RatFunc ℚ) fun w =>
    if h : lam + R.seqWeight w.toList = mu then 1 ⊗ₜ K0.ofPath (S := presentation R P) w.toList h
    else 0

lemma wordClass_word {lam mu : X} (w : SignedSequence I) (h : lam + R.seqWeight w = mu) :
    wordClass R P lam mu (word w) = 1 ⊗ₜ K0.ofPath w h := by
  classical
  rw [wordClass, word, ← MonoidAlgebra.basis_apply, Module.Basis.constr_basis]
  exact dif_pos h

lemma wordClass_word_of_ne {lam mu : X} (w : SignedSequence I) (h : lam + R.seqWeight w ≠ mu) :
    wordClass R P lam mu (word w) = 0 := by
  classical
  rw [wordClass, word, ← MonoidAlgebra.basis_apply, Module.Basis.constr_basis]
  exact dif_neg h

lemma algebraMap_smul_one_tmul {lam mu : X} (c : LaurentPolynomial ℤ)
    (y : K0 (presentation R P) lam mu) :
    integralLaurentHom c • ((1 : RatFunc ℚ) ⊗ₜ[LaurentPolynomial ℤ] y) = 1 ⊗ₜ (c • y) := by
  rw [TensorProduct.tmul_smul, algebra_compatible_smul (RatFunc ℚ)]
  rfl

lemma wordClass_mul_mul {lam mu ν ν' : X} (u v : SignedSequence I)
    (hu : ν' + R.seqWeight u = mu) (hv : lam + R.seqWeight v = ν) (x : FreeWord I) :
    wordClass R P lam mu (word u * x * word v) =
      ((mulLinear (presentation R P) lam ν' mu (K0.ofPath u hu)).comp
        ((mulLinear (presentation R P) lam ν ν').flip (K0.ofPath v hv))).baseChange (RatFunc ℚ)
          (wordClass R P ν ν' x) := by
  suffices h : (wordClass R P lam mu).comp
      ((LinearMap.mulRight (RatFunc ℚ) (word v)).comp (LinearMap.mulLeft (RatFunc ℚ) (word u))) =
      (((mulLinear (presentation R P) lam ν' mu (K0.ofPath u hu)).comp
        ((mulLinear (presentation R P) lam ν ν').flip (K0.ofPath v hv))).baseChange
            (RatFunc ℚ)).comp
          (wordClass R P ν ν') from DFunLike.congr_fun h x
  refine (MonoidAlgebra.basis (FreeMonoid (SignedIndex I)) (RatFunc ℚ)).ext fun b => ?_
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
  show wordClass R P lam mu (word u * word b.toList * word v) = LinearMap.baseChange (RatFunc ℚ)
    ((mulLinear (presentation R P) lam ν' mu (K0.ofPath u hu)).comp
      ((mulLinear (presentation R P) lam ν ν').flip (K0.ofPath v hv)))
    (wordClass R P ν ν' (word b.toList))
  rw [← word_append, ← word_append]
  by_cases hw : ν + R.seqWeight b.toList = ν'
  · rw [wordClass_word R P _ hw, LinearMap.baseChange_tmul, wordClass_word R P _ (by
      rw [seqWeight_append, seqWeight_append, ← hu, ← hw, ← hv]; abel)]
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, mulLinear_apply, List.append_assoc]
    exact congrArg _ ((congrArg _ (K0.mul_ofPath _ _ hw hv)).trans (K0.mul_ofPath _ _ hu _)).symm
  · rw [wordClass_word_of_ne R P _ hw, map_zero, wordClass_word_of_ne]
    intro h
    apply hw
    rw [seqWeight_append, seqWeight_append, ← hu] at h
    rw [← hv]
    refine add_right_cancel (b := R.seqWeight u) (Eq.trans ?_ h)
    abel

section relations

variable {R P} (hSp : SerreHolds R P pos) (hSn : SerreHolds R P neg)

lemma wordClass_quantumSerre {σ : I → SignedIndex I} (hS : SerreHolds R P σ) {i j : I} (hij : i ≠ j)
    (ν ν' : X) : wordClass R P ν ν' (D.quantumSerre qVar (fun l => word [σ l]) i j) = 0 := by
  have hpow : ∀ (a : SignedIndex I) (m : ℕ), word [a] ^ m = word (List.replicate m a) := by
    intro a m
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', ih, ← word_append]; rfl
  set n := (1 - D.a i j).toNat with hn
  have hw : ∀ s ∈ Finset.range (n + 1),
      R.seqWeight (List.replicate (n - s) (σ i) ++ [σ j] ++ List.replicate s (σ i)) =
        n • R.signedRoot (σ i) + R.signedRoot (σ j) := fun s hs => by
    have hsn : s ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
    simp only [seqWeight_append, seqWeight_replicate, seqWeight_cons, seqWeight_nil, add_zero]
    rw [add_right_comm, ← add_nsmul, Nat.sub_add_cancel hsn]
  simp only [CartanDatum.quantumSerre, ← hn, hpow, ← word_append, map_sum, map_smul]
  by_cases h : ν + (n • R.signedRoot (σ i) + R.signedRoot (σ j)) = ν'
  · have h' := fun s hs => (congrArg (ν + ·) (hw s hs)).trans h
    have e := congrArg (TensorProduct.mk (LaurentPolynomial ℤ) (RatFunc ℚ)
      (K0 (presentation R P) ν ν') 1) (hS i j hij ν ν' h')
    rw [map_zero, map_sum] at e
    rw [← Finset.sum_attach]
    refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) e
    rw [wordClass_word R P _ (h' s s.2), map_smul, TensorProduct.mk_apply,
      algebra_compatible_smul (RatFunc ℚ) (_ : LaurentPolynomial ℤ)]
    congr 1
    rw [RingHom.algebraMap_toAlgebra, map_mul, map_pow, map_neg, map_one, map_qBinom,
      KLR.integralLaurentHom_qUnit]
  · refine Finset.sum_eq_zero fun s hs => ?_
    rw [wordClass_word_of_ne R P _ (by rwa [hw s hs]), smul_zero]

include hSp hSn in
lemma wordClass_udotRelation {ν : X} {r : FreeWord I} (hr : R.IsUdotRelation ν r) (ν' : X) :
    wordClass R P ν ν' r = 0 := by
  induction hr with
  | commute i j hij =>
    have hw : R.seqWeight [pos i, neg j] = R.seqWeight [neg j, pos i] := by
      simp [add_comm]
    rw [map_sub]
    by_cases h : ν + R.seqWeight [pos i, neg j] = ν'
    · rw [wordClass_word R P _ h, wordClass_word R P _ (hw ▸ h),
        ofPath_pos_neg_comm hij h (hw ▸ h), sub_self]
    · rw [wordClass_word_of_ne R P _ h, wordClass_word_of_ne R P _ (hw ▸ h), sub_self]
  | commutator i =>
    have h₁ : R.seqWeight [pos i, neg i] = 0 := by simp
    have h₂ : R.seqWeight [neg i, pos i] = 0 := by simp
    rw [map_sub, map_sub, map_smul, ← word_nil]
    by_cases h : ν = ν'
    · subst h
      rw [wordClass_word R P _ (by rw [h₁, add_zero]), wordClass_word R P _ (by rw [h₂, add_zero]),
        wordClass_word R P [] (by simp), ofPath_pos_neg _ (by rw [h₂, add_zero]),
        TensorProduct.tmul_add, add_sub_cancel_left, TensorProduct.tmul_smul,
        algebra_compatible_smul (RatFunc ℚ) (qInt (KLR.qUnit (D.d i)) _),
        RingHom.algebraMap_toAlgebra, map_qInt, KLR.integralLaurentHom_qUnit]
      exact sub_self _
    · rw [wordClass_word_of_ne R P _ (by rwa [h₁, add_zero]),
        wordClass_word_of_ne R P _ (by rwa [h₂, add_zero]),
        wordClass_word_of_ne R P [] (by simpa using h), smul_zero, sub_zero, sub_zero]
  | serrePos i j hij => exact wordClass_quantumSerre hSp hij ν ν'
  | serreNeg i j hij => exact wordClass_quantumSerre hSn hij ν ν'

include hSp hSn in
lemma wordClass_relationSpan {lam : X} (mu : X) {x : FreeWord I}
    (hx : x ∈ R.relationSpan lam) : wordClass R P lam mu x = 0 := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨u, v, r, hr, rfl⟩ := ha
    rw [wordClass_mul_mul R P u v (sub_add_cancel mu _) rfl r,
      wordClass_udotRelation hSp hSn hr, map_zero]
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul t a _ ha => rw [map_smul, ha, smul_zero]

/-- The map `1_μ U̇ 1_λ → ℚ(q) ⊗ K₀`. -/
def ratClass (lam mu : X) : R.IdempotentedHom lam mu →ₗ[RatFunc ℚ] ratK0 R P lam mu :=
  Submodule.liftQ _ ((wordClass R P lam mu).comp (R.wordSpan lam mu).subtype)
    fun _ hx => wordClass_relationSpan hSp hSn mu hx

lemma ratClass_ofSeq {lam mu : X} (w : SignedSequence I) (h : lam + R.seqWeight w = mu) :
    ratClass hSp hSn lam mu (R.ofSeq w h) = 1 ⊗ₜ K0.ofPath w h :=
  wordClass_word R P w h

variable (hP : ∀ (lam mu : X) (s : SignedIndex I) (m : ℕ)
    (h : lam + R.seqWeight (List.replicate m s) = mu),
    K0.ofPath (S := presentation R P) (List.replicate m s) h =
      qFactorial (KLR.qUnit (D.d s.index)) m • K0.of (dividedPower R P s m h))

variable (D) in
/-- The product of the quantum factorials of a sequence of powers. -/
def powersFactorial (s : List (SignedIndex I × ℕ)) : LaurentPolynomial ℤ :=
  (s.map fun p => qFactorial (KLR.qUnit (D.d p.1.index)) p.2).prod

lemma powersFactorial_append (s t : List (SignedIndex I × ℕ)) :
    powersFactorial D (s ++ t) = powersFactorial D s * powersFactorial D t := by
  simp [powersFactorial]

lemma integralLaurentHom_powersFactorial_ne_zero (s : List (SignedIndex I × ℕ)) :
    integralLaurentHom (powersFactorial D s) ≠ 0 := by
  rw [powersFactorial, map_list_prod]
  refine List.prod_ne_zero ?_
  simp only [List.map_map, List.mem_map, Function.comp_apply, not_exists, not_and]
  intro p _
  rw [KLR.integralLaurentHom_qFactorial]
  exact NegativeHalf.qFactorial_qVar_pow_ne_zero _ _

include hP in
/-- The class of the path of an expanded sequence is the product of the quantum factorials times
the class of the product of the divided powers. -/
lemma ofPath_expandDivided {lam mu : X} (s : List (SignedIndex I × ℕ))
    (h : lam + R.seqWeight (expandDivided s) = mu) :
    K0.ofPath (S := presentation R P) (expandDivided s) h =
      powersFactorial D s • K0.of (dividedPowerSequence R P s h) := by
  induction s generalizing mu with
  | nil => exact (one_smul _ _).symm
  | cons p s ih =>
    have h' : lam + R.seqWeight (expandDivided s) + R.seqWeight (List.replicate p.2 p.1) = mu := by
      rw [← h, expandDivided_cons, seqWeight_append]
      abel
    calc K0.ofPath (S := presentation R P) (expandDivided (p :: s)) h =
        mulLinear (presentation R P) _ _ _ (K0.ofPath (List.replicate p.2 p.1) h')
          (K0.ofPath (expandDivided s) rfl) := (K0.mul_ofPath _ _ h' rfl).symm
      _ = _ := by
        rw [hP, ih rfl, map_smul, map_smul, LinearMap.smul_apply, smul_smul, powersFactorial,
          powersFactorial, List.map_cons, List.prod_cons, mul_comm, mulLinear_apply, mul_of_of,
          dividedPowerSequence]

lemma smul_ratClass_dividedMonomial {lam mu : X} (s : List (SignedIndex I × ℕ))
    (h : lam + R.seqWeight (expandDivided s) = mu) :
    integralLaurentHom (powersFactorial D s) •
        ratClass hSp hSn lam mu (R.dividedMonomial s h) =
      1 ⊗ₜ K0.ofPath (expandDivided s) h := by
  rw [dividedMonomial, map_smul, ratClass_ofSeq, smul_smul]
  convert one_smul (RatFunc ℚ) ((1 : RatFunc ℚ) ⊗ₜ[LaurentPolynomial ℤ]
    K0.ofPath (S := presentation R P) (expandDivided s) h)
  have hne := integralLaurentHom_powersFactorial_ne_zero (D := D) s
  have e : integralLaurentHom (powersFactorial D s) =
      (s.map fun p => qFactorial (qVar ^ D.d p.1.index) p.2).prod := by
    rw [powersFactorial, map_list_prod, List.map_map]
    exact congrArg _ (List.map_congr_left fun p _ => KLR.integralLaurentHom_qFactorial _ _)
  rw [e] at hne ⊢
  clear e h
  induction s with
  | nil => simp
  | cons p s ih =>
    simp only [List.map_cons, List.prod_cons, mul_ne_zero_iff] at hne ⊢
    rw [mul_mul_mul_comm, mul_inv_cancel₀ hne.1, ih hne.2, one_mul]

variable (hT : ∀ (lam mu : X) (c : LaurentPolynomial ℤ) (x : K0 (presentation R P) lam mu),
    c ≠ 0 → c • x = 0 → x = 0)

include hP in
lemma exists_tmul_eq_ratClass {lam mu : X} {x : R.IdempotentedHom lam mu}
    (hx : x ∈ R.integralForm lam mu) :
    ∃ y : K0 (presentation R P) lam mu, ratClass hSp hSn lam mu x = 1 ⊗ₜ y := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨s, h, rfl⟩ := ha
    refine ⟨K0.of (dividedPowerSequence R P s h),
      smul_right_injective _ (integralLaurentHom_powersFactorial_ne_zero (D := D) s) ?_⟩
    show _ • _ = _ • _
    rw [smul_ratClass_dividedMonomial, ofPath_expandDivided hP, algebraMap_smul_one_tmul]
  | zero => exact ⟨0, by rw [map_zero, TensorProduct.tmul_zero]⟩
  | add a b _ _ ha hb =>
    obtain ⟨y, hy⟩ := ha
    obtain ⟨z, hz⟩ := hb
    exact ⟨y + z, by rw [map_add, hy, hz, TensorProduct.tmul_add]⟩
  | smul t a _ ha =>
    obtain ⟨y, hy⟩ := ha
    refine ⟨laurentIso.symm t • y, ?_⟩
    rw [Subring.smul_def, map_smul, hy, ← algebraMap_smul_one_tmul,
      show integralLaurentHom (laurentIso.symm t) = (t : RatFunc ℚ) from
        congrArg Subtype.val (laurentIso.apply_symm_apply t)]

/-- The map `γ : 1_μ (_A U̇) 1_λ → K₀`. -/
def categorificationMap (lam mu : X) :
    R.integralForm lam mu →ₗ[integralLaurent] K0 (presentation R P) lam mu where
  toFun x := (exists_tmul_eq_ratClass hSp hSn hP x.2).choose
  map_add' x y := one_tmul_injective_of_torsionFree (hT lam mu) (by
    show (1 : RatFunc ℚ) ⊗ₜ[LaurentPolynomial ℤ] _ = 1 ⊗ₜ (_ + _)
    rw [TensorProduct.tmul_add, ← (exists_tmul_eq_ratClass hSp hSn hP (x + y).2).choose_spec,
      ← (exists_tmul_eq_ratClass hSp hSn hP x.2).choose_spec,
      ← (exists_tmul_eq_ratClass hSp hSn hP y.2).choose_spec]
    exact map_add _ _ _)
  map_smul' t x := one_tmul_injective_of_torsionFree (hT lam mu) (by
    show (1 : RatFunc ℚ) ⊗ₜ[LaurentPolynomial ℤ] _ =
      1 ⊗ₜ (laurentIso.symm t • (exists_tmul_eq_ratClass hSp hSn hP x.2).choose)
    rw [← algebraMap_smul_one_tmul,
      ← (exists_tmul_eq_ratClass hSp hSn hP (t • x).2).choose_spec,
      ← (exists_tmul_eq_ratClass hSp hSn hP x.2).choose_spec,
      show integralLaurentHom (laurentIso.symm t) = (t : RatFunc ℚ) from
        congrArg Subtype.val (laurentIso.apply_symm_apply t)]
    exact map_smul _ (t : RatFunc ℚ) (x : R.IdempotentedHom lam mu))

lemma tmul_categorificationMap {lam mu : X} (x : R.integralForm lam mu) :
    (1 : RatFunc ℚ) ⊗ₜ[LaurentPolynomial ℤ] categorificationMap hSp hSn hP hT lam mu x =
      ratClass hSp hSn lam mu x.1 :=
  (exists_tmul_eq_ratClass hSp hSn hP x.2).choose_spec.symm

lemma categorificationMap_integralOfSeq {lam mu : X} (w : SignedSequence I)
    (h : lam + R.seqWeight w = mu) :
    categorificationMap hSp hSn hP hT lam mu (R.integralOfSeq w h) = K0.ofPath w h :=
  one_tmul_injective_of_torsionFree (hT lam mu)
    ((tmul_categorificationMap hSp hSn hP hT _).trans (ratClass_ofSeq hSp hSn w h))

lemma categorificationMap_dividedMonomial {lam mu : X} (s : List (SignedIndex I × ℕ))
    (h : lam + R.seqWeight (expandDivided s) = mu) :
    powersFactorial D s • categorificationMap hSp hSn hP hT lam mu
        ⟨_, R.dividedMonomial_mem_integralForm s h⟩ =
      K0.ofPath (expandDivided s) h := by
  apply one_tmul_injective_of_torsionFree (hT lam mu)
  show (1 : RatFunc ℚ) ⊗ₜ _ = _
  rw [← algebraMap_smul_one_tmul, tmul_categorificationMap, smul_ratClass_dividedMonomial]

/-- The map sends a product of divided powers to the class of the composite of the divided power
1-morphisms. -/
lemma categorificationMap_dividedPowerSequence {lam mu : X} (s : List (SignedIndex I × ℕ))
    (h : lam + R.seqWeight (expandDivided s) = mu) :
    categorificationMap hSp hSn hP hT lam mu ⟨_, R.dividedMonomial_mem_integralForm s h⟩ =
      K0.of (dividedPowerSequence R P s h) :=
  sub_eq_zero.1 (hT lam mu (powersFactorial D s) _
    (fun h0 => integralLaurentHom_powersFactorial_ne_zero (D := D) s (by rw [h0, map_zero]))
    (by rw [smul_sub, categorificationMap_dividedMonomial, ofPath_expandDivided hP, sub_self]))

lemma categorificationMap_integralMul {lam mu nu : X} (g : R.integralForm mu nu)
    (f : R.integralForm lam mu) :
    categorificationMap hSp hSn hP hT lam nu (R.integralMul lam mu nu g f) =
      mulLinear (presentation R P) lam mu nu (categorificationMap hSp hSn hP hT mu nu g)
        (categorificationMap hSp hSn hP hT lam mu f) := by
  obtain ⟨g, hg⟩ := g
  induction hg using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨s, hs, rfl⟩ := ha
    obtain ⟨f, hf⟩ := f
    induction hf using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨t, ht, rfl⟩ := hb
      refine sub_eq_zero.1 (hT lam nu (powersFactorial D (s ++ t)) _ ?_ ?_)
      · exact fun e => integralLaurentHom_powersFactorial_ne_zero (D := D) (s ++ t)
          (by rw [e, map_zero])
      · have e : R.integralMul lam mu nu ⟨_, R.dividedMonomial_mem_integralForm s hs⟩
            ⟨_, R.dividedMonomial_mem_integralForm t ht⟩ =
            ⟨R.dividedMonomial (s ++ t) _, R.dividedMonomial_mem_integralForm _ _⟩ :=
          Subtype.ext (R.idempotentedMul_dividedMonomial hs ht)
        rw [smul_sub, sub_eq_zero, e, categorificationMap_dividedMonomial, powersFactorial_append,
          mul_smul, ← map_smul, ← LinearMap.smul_apply (M := K0 (presentation R P) lam mu),
          ← map_smul, categorificationMap_dividedMonomial, categorificationMap_dividedMonomial,
          mulLinear_apply]
        refine Eq.trans ?_ (K0.mul_ofPath _ _ hs ht).symm
        simp only [expandDivided_append]
    | zero =>
      change categorificationMap hSp hSn hP hT lam nu (R.integralMul lam mu nu _ 0) =
        mulLinear _ _ _ _ _ (categorificationMap hSp hSn hP hT lam mu 0)
      simp only [map_zero]
    | add b c hb hc ihb ihc =>
      change categorificationMap hSp hSn hP hT lam nu
          (R.integralMul lam mu nu _ (⟨b, hb⟩ + ⟨c, hc⟩)) =
        mulLinear _ _ _ _ _ (categorificationMap hSp hSn hP hT lam mu (⟨b, hb⟩ + ⟨c, hc⟩))
      simp only [map_add, ihb, ihc]
    | smul r b hb ihb =>
      change categorificationMap hSp hSn hP hT lam nu (R.integralMul lam mu nu _ (r • ⟨b, hb⟩)) =
        mulLinear _ _ _ _ _ (categorificationMap hSp hSn hP hT lam mu (r • ⟨b, hb⟩))
      rw [map_smul, map_smul, map_smul, ihb]
      exact ((mulLinear _ _ _ _ _).map_smul (laurentIso.symm r) _).symm
  | zero =>
    change categorificationMap hSp hSn hP hT lam nu (R.integralMul lam mu nu 0 f) =
      mulLinear _ _ _ _ (categorificationMap hSp hSn hP hT mu nu 0) _
    simp only [map_zero, LinearMap.zero_apply]
  | add b c hb hc ihb ihc =>
    change categorificationMap hSp hSn hP hT lam nu
        (R.integralMul lam mu nu (⟨b, hb⟩ + ⟨c, hc⟩) f) =
      mulLinear _ _ _ _ (categorificationMap hSp hSn hP hT mu nu (⟨b, hb⟩ + ⟨c, hc⟩)) _
    simp only [map_add, LinearMap.add_apply, ihb, ihc]
  | smul r b hb ihb =>
    change categorificationMap hSp hSn hP hT lam nu (R.integralMul lam mu nu (r • ⟨b, hb⟩) f) =
      mulLinear _ _ _ _ (categorificationMap hSp hSn hP hT mu nu (r • ⟨b, hb⟩)) _
    rw [map_smul, LinearMap.smul_apply, map_smul, map_smul, ihb]
    exact ((mulLinear _ lam mu nu).map_smul₂ (laurentIso.symm r) _ _).symm

include hSp hSn hP hT in
/-- When `K₀` is torsion free, satisfies the quantum Serre relations and has the divided powers,
sending a monomial to the class of its path defines a homomorphism on the integral form, which
sends a product of divided powers to the class of the composite of their 1-morphisms. -/
theorem exists_categorificationMap :
    ∃ γ : ∀ lam mu : X, R.integralForm lam mu →ₗ[integralLaurent] K0 (presentation R P) lam mu,
      (∀ lam : IntegralIdempotentedQuantumGroup R, γ lam lam (𝟙 lam) =
        K0.one (presentation R P) lam) ∧
      (∀ (lam mu nu : IntegralIdempotentedQuantumGroup R) (f : lam ⟶ mu) (g : mu ⟶ nu),
        γ lam nu (f ≫ g) =
          K0.mulLinear (presentation R P) lam mu nu (γ mu nu g) (γ lam mu f)) ∧
      (∀ (lam mu : X) (w : SignedSequence I) (h : lam + R.seqWeight w = mu),
        γ lam mu (R.integralOfSeq w h) = K0.ofPath w h) ∧
      (∀ (lam mu : X) (s : List (SignedIndex I × ℕ))
          (h : lam + R.seqWeight (expandDivided s) = mu),
        γ lam mu ⟨R.dividedMonomial s h, R.dividedMonomial_mem_integralForm s h⟩ =
          K0.of (dividedPowerSequence R P s h)) ∧
      ∀ (lam mu : X) (x : R.integralForm lam mu) (M : Completion (presentation R P) lam mu),
        γ lam mu x = K0.of M →
          γ lam mu ((⟨_, qVar_zpow_mem_integralLaurent 1⟩ : integralLaurent) • x) =
            K0.of (M.shiftBy 1) := by
  refine ⟨categorificationMap hSp hSn hP hT, fun (lam : X) => ?_,
    fun lam mu nu f g => categorificationMap_integralMul hSp hSn hP hT g f,
    fun lam mu w h => categorificationMap_integralOfSeq hSp hSn hP hT w h,
    fun lam mu s h => categorificationMap_dividedPowerSequence hSp hSn hP hT s h,
    fun lam mu x M hx => ?_⟩
  · exact categorificationMap_integralOfSeq hSp hSn hP hT [] (add_zero lam)
  · rw [map_smul, hx]
    show laurentIso.symm _ • K0.of M = _
    rw [show laurentIso.symm ⟨_, qVar_zpow_mem_integralLaurent 1⟩ =
      (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) from
        laurentIso.symm_apply_eq.2 (Subtype.ext (integralLaurentHom_T 1).symm), T_one_smul_of]

end relations

end CategorifiedQuantumGroup

end Canon

end
