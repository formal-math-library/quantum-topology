import Canon.Lemmas.QuantumTorus.XMutation

/-!
# Laurent polynomials related by quantum dilogarithms

A quantum mutation multiplies every monomial by ratios of quantum dilogarithms that depend only on
the weights of the monomial.  So if the image of a Laurent polynomial is a Laurent polynomial, the
parts of given weight of the two differ by these ratios.

## Main definitions

* `Published5.SchwartzAction.weightPart`: the part of a given weight.

## Main results

* `Published5.SchwartzAction.toFractionField_weightPart`: one or two commuting directions.
* `Published5.SchwartzAction.exists_apply_e_eq`, `Published5.SchwartzAction.exists_weightPart_eq`:
  the quantum mutations.
-/

namespace Published5.SchwartzAction

open Skein Skein.QuantumTorus Skein.QuantumTorus.FractionField Cluster

section Weight

variable {R : Type*} [CommRing R] {t q : Rˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}
  {Γ : Type*} [DecidableEq Γ] {w : Λ → Γ} {b : Λ}

/-- The part of an element of a quantum torus in the exponents of the weight `γ`. -/
noncomputable def weightPart (t : Rˣ) (ω : Λ →+ Λ →+ ℤ) (w : Λ → Γ) (γ : Γ) :
    Skein.QuantumTorus R t ω →ₗ[R] Skein.QuantumTorus R t ω :=
  (basis t ω).constr R fun a => if w a = γ then e t ω a else 0

/-- The part of given weight of a generator. -/
theorem weightPart_e (w : Λ → Γ) (γ : Γ) (a : Λ) :
    weightPart (R := R) t ω w γ (e t ω a) = if w a = γ then e t ω a else 0 := by
  rw [← basis_apply, weightPart, Module.Basis.constr_basis, basis_apply]

/-- Multiplication by a generator that does not change the weight. -/
theorem weightPart_e_mul (hb : ∀ a, w (b + a) = w a) (γ : Γ) (x : Skein.QuantumTorus R t ω) :
    weightPart t ω w γ (e t ω b * x) = e t ω b * weightPart t ω w γ x := by
  suffices h : (weightPart t ω w γ).comp (LinearMap.mulLeft R (e t ω b)) =
      (LinearMap.mulLeft R (e t ω b)).comp (weightPart t ω w γ) from DFunLike.congr_fun h x
  refine (basis t ω).ext fun a => ?_
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, basis_apply, e_mul_e, map_smul,
    weightPart_e, hb]
  split_ifs
  · rw [e_mul_e]
  · rw [mul_zero, smul_zero]

/-- Multiplication by a product of factors `1 + c • e b` that does not change the weight. -/
theorem weightPart_dilogPoly_mul (hb : ∀ a, w (b + a) = w a) (γ : Γ) (c : R) (n : ℕ)
    (x : Skein.QuantumTorus R t ω) :
    weightPart t ω w γ (dilogPoly q (c • e t ω b) n * x) =
      dilogPoly q (c • e t ω b) n * weightPart t ω w γ x := by
  induction n generalizing x with
  | zero => rw [dilogPoly_zero, one_mul, one_mul]
  | succ n ih =>
    rw [dilogPoly_succ, mul_assoc, mul_assoc, ih, dilogFactor, add_mul, add_mul, one_mul, one_mul,
      map_add, smul_smul, smul_mul_assoc, smul_mul_assoc, map_smul, weightPart_e_mul hb]

/-- The part of a given weight is a sum of monomials. -/
theorem weightPart_eq_sum (γ : Γ) (A : Skein.QuantumTorus R t ω) :
    weightPart t ω w γ A =
      ∑ m ∈ ((basis t ω).repr A).support with w m = γ, (basis t ω).repr A m • e t ω m := by
  rw [weightPart, Module.Basis.constr_apply, Finsupp.sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs <;> simp

/-- The part of a part. -/
theorem weightPart_weightPart (γ : Γ) (A : Skein.QuantumTorus R t ω) :
    weightPart t ω w γ (weightPart t ω w γ A) = weightPart t ω w γ A := by
  rw [weightPart_eq_sum γ A, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [map_smul, weightPart_e, if_pos (Finset.mem_filter.1 hm).2]

/-- The exponents of the part have the given weight. -/
theorem eq_of_mem_support_weightPart {γ : Γ} {A : Skein.QuantumTorus R t ω} {m : Λ}
    (hm : m ∈ ((basis t ω).repr (weightPart t ω w γ A)).support) : w m = γ := by
  classical
  by_contra h
  refine Finsupp.mem_support_iff.1 hm ?_
  rw [weightPart_eq_sum, map_sum, Finset.sum_apply']
  refine Finset.sum_eq_zero fun l hl => ?_
  rw [map_smul, ← basis_apply, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
    if_neg fun h1 : l = m => h (h1 ▸ (Finset.mem_filter.1 hl).2), smul_zero]

/-- A Laurent polynomial is the sum of its parts. -/
theorem sum_weightPart {A : Skein.QuantumTorus R t ω} {S : Finset Γ}
    (hS : ∀ m ∈ ((basis t ω).repr A).support, w m ∈ S) : ∑ γ ∈ S, weightPart t ω w γ A = A := by
  simp only [weightPart_eq_sum]
  rw [Finset.sum_fiberwise_of_maps_to hS]
  conv_rhs => rw [← (basis t ω).linearCombination_repr A, Finsupp.linearCombination_apply]
  simp only [basis_apply]
  rfl

end Weight

section Ratio

variable {R : Type*} [CommRing R] {t q : Rˣ}

/-- The ratio of index `-n` with `n ≤ m` becomes a polynomial when it is multiplied by the product
of the factors of the ratio of index `-m`. -/
theorem dilogRatio_mul_dilogPoly {D : Type*} [DivisionRing D] [Algebra R D] {x : D}
    (hx : ∀ a : ℤ, dilogFactor q x a ≠ 0) {n : ℤ} {m : ℕ} (hn : n ≤ m) :
    dilogRatio q x (-n) * dilogPoly q (((q ^ (2 * (-(m : ℤ))) : Rˣ) : R) • x) m =
      dilogPoly q (((q ^ (2 * (-(m : ℤ))) : Rˣ) : R) • x) (m - n).toNat := by
  set y := ((q ^ (2 * (-(m : ℤ))) : Rˣ) : R) • x
  have h1 : dilogRatio q x (-n) = (dilogPoly q y m)⁻¹ * dilogPoly q y (m - n).toNat := by
    rw [← dilogRatio_neg_natCast, ← dilogRatio_natCast q y, Int.toNat_of_nonneg (sub_nonneg.2 hn),
      ← dilogRatio_add hx]
    congr 1
    ring
  have h2 : dilogPoly q y m ≠ 0 := dilogPoly_ne_zero (dilogFactor_smul_ne_zero hx _) m
  have h3 : Commute (dilogPoly q y (m - n).toNat) (dilogPoly q y m) :=
    DilogTwist.commute_poly (DilogTwist.commute_poly (Commute.refl y) m).symm _
  rw [h1, mul_assoc, h3.eq, inv_mul_cancel_left₀ h2]

variable [IsDomain R] {Λ : Type*} [AddCommGroup Λ] [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ} {b₁ b₂ : Λ}
  {Γ : Type*} [DecidableEq Γ] {w : Λ → Γ}

/-- If two Laurent polynomials differ by products of two ratios of quantum dilogarithms which depend
on the weights, then so do their parts. -/
theorem toFractionField_weightPart (n₁ n₂ : Γ → ℤ) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (h₁₂ : ω b₁ b₂ = ω b₂ b₁) (hw₁ : ∀ m, w (b₁ + m) = w m) (hw₂ : ∀ m, w (b₂ + m) = w m)
    {A : Skein.QuantumTorus R t ω} {ι : Type*} {S : Finset ι} {c : ι → R} {y : ι → Λ}
    (h : toFractionField t ω A = ∑ i ∈ S, c i •
      (dilogRatio q (toFractionField t ω (e t ω b₁)) (n₁ (w (y i))) *
        ((dilogRatio q (toFractionField t ω (e t ω b₂)) (n₂ (w (y i))))⁻¹ *
          toFractionField t ω (e t ω (y i))))) (γ : Γ) :
    toFractionField t ω (weightPart t ω w γ A) =
      dilogRatio q (toFractionField t ω (e t ω b₁)) (n₁ γ) *
        ((dilogRatio q (toFractionField t ω (e t ω b₂)) (n₂ γ))⁻¹ *
          toFractionField t ω (weightPart t ω w γ (∑ i ∈ S, c i • e t ω (y i)))) := by
  set u₁ := toFractionField t ω (e (R := R) t ω b₁)
  set u₂ := toFractionField t ω (e (R := R) t ω b₂)
  have hx₁ := scaled_dilogFactor_toFractionField_e_ne_zero (R := R) (t := t) (ω := ω) q hb₁
  have hx₂ := scaled_dilogFactor_toFractionField_e_ne_zero (R := R) (t := t) (ω := ω) q hb₂
  have hc : Commute u₁ u₂ := by
    rw [commute_iff_eq, ← map_mul, ← map_mul, e_mul_e, e_mul_e, h₁₂, add_comm]
  obtain ⟨n, hn, hnγ⟩ : ∃ n : ℕ, (∀ i ∈ S, -n₁ (w (y i)) ≤ n ∧ n₂ (w (y i)) ≤ n) ∧
      -n₁ γ ≤ n ∧ n₂ γ ≤ n := by
    refine ⟨∑ i ∈ S, ((n₁ (w (y i))).natAbs + (n₂ (w (y i))).natAbs) +
      ((n₁ γ).natAbs + (n₂ γ).natAbs), fun i hi => ?_, by omega, by omega⟩
    have h1 := Finset.single_le_sum (f := fun i => (n₁ (w (y i))).natAbs + (n₂ (w (y i))).natAbs)
      (fun _ _ => Nat.zero_le _) hi
    omega
  have hp : ∀ (b : Λ), (∀ m, w (b + m) = w m) → ∀ (r : R) (j : ℕ) z,
      weightPart t ω w γ (dilogPoly q (r • e t ω b) j * z) =
        dilogPoly q (r • e t ω b) j * weightPart t ω w γ z :=
    fun b hb r j z => weightPart_dilogPoly_mul hb γ r j z
  have hD : ∀ (b : Λ) (r : R) (j : ℕ), toFractionField t ω (dilogPoly q (r • e t ω b) j) =
      dilogPoly q (r • toFractionField t ω (e t ω b)) j := fun b r j => by
    rw [map_dilogPoly, map_smul]
  set r : R := ((q ^ (2 * (-(n : ℤ))) : Rˣ) : R)
  -- the common denominator and the numerators
  set Δ := dilogPoly q (r • e t ω b₁) n * dilogPoly q ((1 : R) • e t ω b₂) n with hΔ
  set p : Γ → Skein.QuantumTorus R t ω := fun γ =>
    dilogPoly q (r • e t ω b₁) (n - -n₁ γ).toNat *
      dilogPoly q ((((q ^ (2 * n₂ γ) : Rˣ) : R)) • e t ω b₂) (n - n₂ γ).toNat with hp'
  have hΔ0 : toFractionField t ω Δ ≠ 0 := by
    rw [map_mul, hD, hD, one_smul]
    exact mul_ne_zero (dilogPoly_ne_zero (dilogFactor_smul_ne_zero hx₁ _) _)
      (dilogPoly_ne_zero hx₂ _)
  have key : ∀ γ : Γ, -n₁ γ ≤ n → n₂ γ ≤ n → toFractionField t ω Δ *
      (dilogRatio q u₁ (n₁ γ) * (dilogRatio q u₂ (n₂ γ))⁻¹) = toFractionField t ω (p γ) :=
    fun γ hγ₁ hγ₂ => by
    rw [map_mul, map_mul, hD, hD, hD, hD, one_smul]
    have h1 := dilogRatio_mul_dilogPoly hx₁ hγ₁
    have h2 := dilogRatio_add hx₂ (n₂ γ) (n - n₂ γ)
    rw [neg_neg] at h1
    rw [add_sub_cancel, dilogRatio_natCast, ← Int.toNat_of_nonneg (sub_nonneg.2 hγ₂),
      dilogRatio_natCast] at h2
    have c1 : Commute (dilogPoly q u₂ n) (dilogRatio q u₁ (n₁ γ)) :=
      DilogTwist.commute_poly (DilogTwist.commute_ratio hc _).symm _
    have c2 : Commute (dilogPoly q (r • u₁) n) (dilogRatio q u₁ (n₁ γ)) :=
      DilogTwist.commute_poly (DilogTwist.commute_ratio ((Commute.refl u₁).smul_right r) _).symm _
    have c3 : Commute (dilogRatio q u₂ (n₂ γ))
        (dilogPoly q ((((q ^ (2 * n₂ γ) : Rˣ) : R)) • u₂) (n - n₂ γ).toNat) :=
      DilogTwist.commute_ratio (DilogTwist.commute_poly ((Commute.refl u₂).smul_left _) _).symm _
    rw [← h1, ← c2.eq, mul_assoc, mul_assoc, ← mul_assoc (dilogPoly q u₂ n), c1.eq, mul_assoc, h2,
      c3.eq, mul_inv_cancel_right₀ (dilogRatio_ne_zero hx₂ _)]
  clear_value Δ p
  have h1 : Δ * A = ∑ i ∈ S, c i • (p (w (y i)) * e t ω (y i)) := by
    refine toFractionField_injective ?_
    rw [map_mul, h, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_smul, map_mul, ← key _ (hn i hi).1 (hn i hi).2, mul_smul_comm]
    simp only [mul_assoc]
  have h2 : Δ * weightPart t ω w γ A =
      p γ * weightPart t ω w γ (∑ i ∈ S, c i • e t ω (y i)) := by
    have h3 := congrArg (weightPart t ω w γ) h1
    rw [hΔ, mul_assoc, hp _ hw₁, hp _ hw₂, ← mul_assoc, ← hΔ] at h3
    rw [h3, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, hp', mul_assoc, hp _ hw₁, hp _ hw₂, weightPart_e, mul_smul_comm]
    split_ifs with hi
    · rw [hi, mul_assoc]
    · simp only [mul_zero]
  refine mul_left_cancel₀ hΔ0 ?_
  rw [← map_mul, h2, map_mul, ← key γ hnγ.1 hnγ.2]
  simp only [mul_assoc]

end Ratio

/-- A linear map on Laurent polynomials, monomial by monomial. -/
theorem map_toFractionField_eq_sum {R : Type*} [CommRing R] [IsDomain R] {t : Rˣ} {Λ : Type*}
    [AddCommGroup Λ] [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ} {M F : Type*} [AddCommGroup M] [Module R M]
    [FunLike F (FractionField R t ω) M] [LinearMapClass F R (FractionField R t ω) M] (μ : F)
    (A : Skein.QuantumTorus R t ω) : μ (toFractionField t ω A) =
      ∑ x ∈ ((basis t ω).repr A).support,
        (basis t ω).repr A x • μ (toFractionField t ω (e t ω x)) := by
  conv_lhs => rw [← (basis t ω).linearCombination_repr A, Finsupp.linearCombination_apply]
  simp only [Finsupp.sum, map_sum, map_smul, basis_apply]

variable {R : Type*} [CommRing R] [IsDomain R] {q : Rˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ω ω' : (ι → ℤ) →+ (ι → ℤ) →+ ℤ} {ε : Matrix ι ι ℤ} {k : ι}
  {μ : FractionField R q ω' ≃ₐ[R] FractionField R q ω}

/-- A quantum mutation on all monomials. -/
theorem exists_apply_e_eq (hμ : IsQuantumXMutation 1 q (fun _ => 1) ε k q
      (fun i => toFractionField q ω (e q ω (Pi.single i 1)))
      (fun i => toFractionField q ω' (e q ω' (Pi.single i 1))) μ) :
    ∃ P : (ι → ℤ) ≃+ (ι → ℤ), (∀ x y, ω (P x) (P y) = ω' x y) ∧
      P (Pi.single k 1) = -Pi.single k 1 ∧
      (∀ i ≠ k, P (Pi.single i 1) = Pi.single i 1 + max (ε i k) 0 • Pi.single k 1) ∧
      ∀ x, μ (toFractionField q ω' (e q ω' x)) =
        (dilogRatio q (toFractionField q ω (e q ω (Pi.single k 1))) (ω (P x) (Pi.single k 1)))⁻¹ *
          toFractionField q ω (e q ω (P x)) := by
  obtain ⟨hN, hd, hr, hε, ⟨-, b, hb, hX⟩, ⟨-, b', hb', hX'⟩, hk, hi⟩ := hμ
  have hbi (i : ι) : b i = Pi.single i 1 := (toFractionField_e_injective (R := R) q ω (hX i)).symm
  have hbi' (i : ι) : b' i = Pi.single i 1 :=
    (toFractionField_e_injective (R := R) q ω' (hX' i)).symm
  have hσ (x : ι → ℤ) : columnFunctional b ε k x = ω x (b k) := by
    simpa using columnFunctional_mul b hb k x
  let P : (ι → ℤ) ≃+ (ι → ℤ) := (b'.equiv (mutatedBasis b ε k) (Equiv.refl ι)).toAddEquiv
  have hPb (i : ι) : P (b' i) = mutatedBasis b ε k i := b'.equiv_apply i _ _
  have hPb' (i j : ι) : ω (P (b' i)) (P (b' j)) = ω' (b' i) (b' j) := by
    have h := form_mutatedBasis_nsmul hd hε b hb k i j
    rw [← hb'] at h
    simpa [hPb] using h
  have hP₁ (x : ι → ℤ) (j : ι) : ω (P x) (P (b' j)) = ω' x (b' j) := DFunLike.congr_fun
    (b'.ext (f₁ := ((ω.flip (P (b' j))).comp P.toAddMonoidHom).toIntLinearMap)
      (f₂ := (ω'.flip (b' j)).toIntLinearMap) fun i => hPb' i j) x
  have hP (x y : ι → ℤ) : ω (P x) (P y) = ω' x y := DFunLike.congr_fun
    (b'.ext (f₁ := ((ω (P x)).comp P.toAddMonoidHom).toIntLinearMap)
      (f₂ := (ω' x).toIntLinearMap) (hP₁ x)) y
  have hω (x : ι → ℤ) : ω x x = 0 := by
    have h := skew_of_seed hd hε b hb x x
    omega
  have hdir := isDirection_column (R := R) (k := k) hN hd hr hε b hb
  have hℓ : 0 < (b.coord k).toAddMonoidHom (b k) := by simp
  let A : FractionField R q ω ≃ₐ[R] FractionField R q ω :=
    (QuantumTorus.mutationEquiv q (b k) _ hdir _ hℓ).symm
  have hA (x : ι → ℤ) : ((monomialEquiv (R := R) (q := q) P hP).trans A)
      (toFractionField q ω' (e q ω' x)) = toFractionField q ω (e q ω (P x)) *
        dilogRatio q (toFractionField q ω (e q ω (b k))) (-columnFunctional b ε k (P x)) := by
    rw [AlgEquiv.trans_apply, monomialEquiv_e]
    exact mutationEquiv_symm_e (b k) hdir _ hℓ (b.ne_zero k) (P x)
  have hμ : μ = (monomialEquiv (R := R) (q := q) P hP).trans A := by
    obtain ⟨-, -, -, -, -, -, hk₀, hi₀⟩ :=
      isQuantumXMutation_of_isometry hN hd hr hε b hb P hP hA
    have hsymm (i : ι) : P.symm (mutatedBasis b ε k i) = Pi.single i 1 := by
      rw [← hPb, P.symm_apply_apply, hbi']
    simp only [hsymm, hbi] at hk₀ hi₀
    refine algEquiv_ext_basis (fun x => (hP x x).symm.trans (hω _)) b' fun i => ?_
    rw [hbi']
    rcases eq_or_ne i k with rfl | hik
    · exact hk.trans hk₀.symm
    · rcases le_total (ε i k) 0 with h0 | h0
      · exact ((hi i hik).1 h0).trans ((hi₀ i hik).1 h0).symm
      · exact ((hi i hik).2 h0).trans ((hi₀ i hik).2 h0).symm
  refine ⟨P, hP, ?_, fun i hik => ?_, fun x => ?_⟩
  · rw [← hbi k, ← mutatedBasis_self b ε k, ← hPb, hbi', hbi]
  · rw [← hbi i, ← hbi k, ← mutatedBasis_of_ne b ε hik, ← hPb, hbi', hbi]
  · have hx := scaled_dilogFactor_toFractionField_e_ne_zero (R := R) (t := q) (ω := ω) q
      (b.ne_zero k)
    rw [hμ, hA, ← hbi, ← hσ, eq_inv_mul_iff_mul_eq₀ (dilogRatio_ne_zero hx _),
      dilogRatio_mul_mul_dilogRatio hx (hdir.mul_comm (toFractionField (R := R) q ω) _),
      add_neg_cancel, dilogRatio_zero, one_mul]

/-- The parts of given weight of Laurent polynomials related by a quantum mutation. -/
theorem exists_weightPart_eq (hμ : IsQuantumXMutation 1 q (fun _ => 1) ε k q
      (fun i => toFractionField q ω (e q ω (Pi.single i 1)))
      (fun i => toFractionField q ω' (e q ω' (Pi.single i 1))) μ) {A' : Skein.QuantumTorus R q ω'}
    {A : Skein.QuantumTorus R q ω} (h : μ (toFractionField q ω' A') = toFractionField q ω A)
    (hk : ω (Pi.single k 1) (Pi.single k 1) = 0) (n : ℤ) :
    ∃ B, toFractionField q ω (weightPart q ω (fun m => ω m (Pi.single k 1)) n A) =
      (dilogRatio q (toFractionField q ω (e q ω (Pi.single k 1))) n)⁻¹ * toFractionField q ω B := by
  obtain ⟨P, -, -, -, hP⟩ := exists_apply_e_eq hμ
  have hb : (Pi.single k 1 : ι → ℤ) ≠ 0 := by simp
  have hw : ∀ m, ω (Pi.single k 1 + m) (Pi.single k 1) = ω m (Pi.single k 1) := fun m => by
    rw [map_add, AddMonoidHom.add_apply, hk, zero_add]
  have h1 := toFractionField_weightPart (A := A) (q := q) (w := fun m => ω m (Pi.single k 1)) 0 id
    hb hb rfl hw hw (S := ((basis q ω').repr A').support) (c := (basis q ω').repr A') (y := P)
    (by simp only [← h, map_toFractionField_eq_sum, hP, Pi.zero_apply, dilogRatio_zero, one_mul,
      id]) n
  rw [Pi.zero_apply, dilogRatio_zero, one_mul] at h1
  exact ⟨_, h1⟩

end Published5.SchwartzAction
