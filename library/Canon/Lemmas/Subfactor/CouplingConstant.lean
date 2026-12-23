import Canon.Lemmas.Subfactor.OrthonormalBasis

/-!
# Module coordinates in standard form and finite coupling constant

Let `N ≤ M` be von Neumann algebras on `K`, with `Ω` a cyclic tracial unit vector for `M`, so that
`K` is `L²(M)`. An `N`-linear isometry of `K` into `ℓ²(ℕ) ⊗ L²(N)` amounts to vectors `ξ n` of
`K` together with coordinates `c n η` in the closure of `N Ω` such that
`⟪a Ω, c n η⟫ = ⟪a (ξ n), η⟫` for `a` in `N` and `∑ n, ‖c n η‖² = ‖η‖²`
(`TracialVector.IsCoordinates`); the number `∑ n, ‖ξ n‖²` is the trace of its range projection.

* `TracialVector.IsCoordinates.tsum_apply_eq`: for `T` in the commutant of `N` and two such
  families, `∑ n, ‖T (ξ n)‖² = ∑ m, ‖star T (ζ m)‖²`; so `∑ n, ‖ξ n‖²` does not depend on the
  family, and `T ↦ ∑ n, ⟪ξ n, T (ξ n)⟫` is tracial on the commutant of `N`.
* `TracialVector.IsCoordinates.exists_isQuasiBasis`: if the sum is finite and `N`, `M` are
  factors, `M` has a finite Pimsner–Popa basis over `N`.
-/

open scoped InnerProductSpace ENNReal
open Subfactor

namespace TracialVector

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N M : VonNeumannAlgebra K} {Ω : K}

/-- The squared norm of an element of `ℓ²` is the sum of the squared norms of its entries. -/
theorem tsum_enorm_sq_eq {ι : Type*} {G : Type*} [NormedAddCommGroup G]
    (f : lp (fun _ : ι => G) 2) : ∑' i, ‖f i‖ₑ ^ 2 = ‖f‖ₑ ^ 2 := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) f
  have h' : HasSum (fun i => ‖f i‖ ^ 2) (‖f‖ ^ 2) := by simpa using h
  have he : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal (x ^ 2) = ENNReal.ofReal x ^ 2 := fun x hx =>
    ENNReal.ofReal_pow hx 2
  rw [← ofReal_norm, ← he _ (norm_nonneg _), ← h'.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h'.summable]
  exact tsum_congr fun i => by rw [← ofReal_norm, ← he _ (norm_nonneg _)]

/-- Vectors `ξ n` and coordinates `c n` of an `N`-linear isometry into sequences in the closure
of `N Ω`. -/
def IsCoordinates (N : VonNeumannAlgebra K) (Ω : K) (ξ : ℕ → K) (c : ℕ → K → K) : Prop :=
  (∀ n η, ∀ a ∈ N, ⟪a Ω, c n η⟫_ℂ = ⟪a (ξ n), η⟫_ℂ) ∧
    (∀ n η, expProj N Ω (c n η) = c n η) ∧ ∀ η, ∑' n, ‖c n η‖ₑ ^ 2 = ‖η‖ₑ ^ 2

/-- A vector in the closure of `N Ω` has norm at most `C` when its inner products against the
`a Ω` are at most `C * ‖a Ω‖`. -/
theorem norm_le_of_expProj_eq {x : K} (hx : expProj N Ω x = x) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a ∈ N, ‖⟪a Ω, x⟫_ℂ‖ ≤ C * ‖a Ω‖) : ‖x‖ ≤ C := by
  have hmem : x ∈ closure {v : K | ∃ a ∈ N, a Ω = v} := by
    rw [← range_expProj]
    exact ⟨x, hx⟩
  have key : ‖⟪x, x⟫_ℂ‖ ≤ C * ‖x‖ := by
    refine closure_minimal (s := {v : K | ∃ a ∈ N, a Ω = v})
      (t := {v | ‖⟪v, x⟫_ℂ‖ ≤ C * ‖v‖}) ?_ (isClosed_le (by fun_prop) (by fun_prop)) hmem
    rintro _ ⟨a, ha, rfl⟩
    exact h a ha
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at key
  nlinarith [norm_nonneg x]

namespace IsCoordinates

variable {ξ ζ : ℕ → K} {c d : ℕ → K → K}

/-- The coordinates of two families are exchanged by the adjoint, in norm. -/
theorem norm_comm (hξ : IsCoordinates N Ω ξ c) (hζ : IsCoordinates N Ω ζ d)
    (hbal : IsBalanced N Ω) {T : K →L[ℂ] K} (hT : T ∈ N.commutant) (n m : ℕ) :
    ‖c n (T (ζ m))‖ = ‖d m (star T (ξ n))‖ := by
  have key : ∀ {ξ ζ : ℕ → K} {c d : ℕ → K → K}, IsCoordinates N Ω ξ c → IsCoordinates N Ω ζ d →
      ∀ {T : K →L[ℂ] K}, T ∈ N.commutant → ∀ n m : ℕ,
      ‖c n (T (ζ m))‖ ≤ ‖d m (star T (ξ n))‖ := by
    intro ξ ζ c d hξ hζ T hT n m
    refine norm_le_of_expProj_eq (hξ.2.1 _ _) (norm_nonneg _) fun a ha => ?_
    have hcom : star T * a = a * star T :=
      (VonNeumannAlgebra.mem_commutant_iff.mp (star_mem hT) a ha).symm
    have e : ⟪a Ω, c n (T (ζ m))⟫_ℂ = starRingEnd ℂ ⟪star a Ω, d m (star T (ξ n))⟫_ℂ := by
      rw [hξ.1 _ _ a ha, hζ.1 _ _ _ (star_mem ha), inner_conj_symm, ← inner_star_apply,
        ← mul_apply_eq_comp, hcom, mul_apply_eq_comp, ← inner_star_apply (star a), star_star]
    rw [e, RCLike.norm_conj, mul_comm, ← hbal a ha]
    exact norm_inner_le_norm _ _
  refine le_antisymm (key hξ hζ hT n m) ?_
  have h := key hζ hξ (star_mem hT) m n
  rwa [star_star] at h

/-- For `T` in the commutant of `N`, `∑ n, ‖T (ξ n)‖² = ∑ m, ‖star T (ζ m)‖²` for any two
families. -/
theorem tsum_apply_eq (hξ : IsCoordinates N Ω ξ c) (hζ : IsCoordinates N Ω ζ d)
    (hbal : IsBalanced N Ω) {T : K →L[ℂ] K} (hT : T ∈ N.commutant) :
    ∑' n, ‖T (ξ n)‖ₑ ^ 2 = ∑' m, ‖star T (ζ m)‖ₑ ^ 2 := by
  simp_rw [← fun n => hζ.2.2 (T (ξ n)), ← fun m => hξ.2.2 (star T (ζ m))]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun m => tsum_congr fun n => ?_
  rw [← ofReal_norm, ← ofReal_norm, hζ.norm_comm hξ hbal hT m n]

/-- All families have the same total squared norm. -/
theorem tsum_eq (hξ : IsCoordinates N Ω ξ c) (hζ : IsCoordinates N Ω ζ d)
    (hbal : IsBalanced N Ω) : ∑' n, ‖ξ n‖ₑ ^ 2 = ∑' m, ‖ζ m‖ₑ ^ 2 := by
  simpa using hξ.tsum_apply_eq hζ hbal (one_mem N.commutant)

/-- The projection `e` onto the closure of `N Ω` satisfies `∑ n, ‖e (T (ξ n))‖² = ‖star T Ω‖²`
for `T` in the commutant of `N`. -/
theorem tsum_expProj_apply_eq (hξ : IsCoordinates N Ω ξ c) (hbal : IsBalanced N Ω)
    {T : K →L[ℂ] K} (hT : T ∈ N.commutant) :
    ∑' n, ‖expProj N Ω (T (ξ n))‖ₑ ^ 2 = ‖star T Ω‖ₑ ^ 2 := by
  rw [← hξ.2.2 (star T Ω)]
  refine tsum_congr fun n => ?_
  have hee : ∀ v, expProj N Ω (expProj N Ω v) = expProj N Ω v := fun v => by
    rw [← mul_apply_eq_comp, expProj_mul_self]
  have e : ∀ a ∈ N, ⟪a Ω, expProj N Ω (T (ξ n))⟫_ℂ =
      starRingEnd ℂ ⟪star a Ω, c n (star T Ω)⟫_ℂ := by
    intro a ha
    have hcom : star T * a = a * star T :=
      (VonNeumannAlgebra.mem_commutant_iff.mp (star_mem hT) a ha).symm
    rw [hξ.1 _ _ _ (star_mem ha), inner_conj_symm, ← inner_star_apply (expProj N Ω),
      star_expProj, expProj_apply_of_mem ha, ← inner_star_apply, ← mul_apply_eq_comp, hcom,
      mul_apply_eq_comp, ← inner_star_apply (star a), star_star]
  rw [← ofReal_norm, ← ofReal_norm]
  congr 2
  refine le_antisymm (norm_le_of_expProj_eq (hee _) (norm_nonneg _) fun a ha => ?_)
    (norm_le_of_expProj_eq (hξ.2.1 _ _) (norm_nonneg _) fun a ha => ?_)
  · rw [e a ha, RCLike.norm_conj, mul_comm, ← hbal a ha]
    exact norm_inner_le_norm _ _
  · have h := e (star a) (star_mem ha)
    rw [star_star] at h
    rw [← RCLike.norm_conj, ← h, mul_comm, ← hbal a ha]
    exact norm_inner_le_norm _ _

/-- An operator of the commutant of `N` that vanishes on all `ξ n` vanishes. -/
theorem eq_zero_of_forall_apply_eq_zero (hξ : IsCoordinates N Ω ξ c) {T : K →L[ℂ] K}
    (hT : T ∈ N.commutant) (h : ∀ n, T (ξ n) = 0) : T = 0 := by
  rw [← star_eq_zero]
  ext η
  have h0 : ∀ n, c n (star T η) = 0 := fun n => norm_le_zero_iff.mp <|
    norm_le_of_expProj_eq (hξ.2.1 _ _) le_rfl fun a ha => by
      rw [hξ.1 _ _ a ha, ← inner_star_apply (star T), star_star, ← mul_apply_eq_comp,
        ← VonNeumannAlgebra.mem_commutant_iff.mp hT a ha, mul_apply_eq_comp, h, map_zero,
        inner_zero_left, norm_zero, zero_mul]
  have hs := hξ.2.2 (star T η)
  simp only [h0, enorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    tsum_zero] at hs
  simpa using hs.symm

end IsCoordinates

open VonNeumannAlgebra in
/-- The vector-sum functional of a family whose squared norms are exchanged by the adjoint is
tracial on a von Neumann algebra. -/
theorem vecSum_mul_comm_of_norm_star {P : VonNeumannAlgebra K} {ι : Type*}
    (Ξ : lp (fun _ : ι => K) 2)
    (h : ∀ T ∈ P, ‖ampApply Ξ (star T)‖ = ‖ampApply Ξ T‖) {A B : K →L[ℂ] K} (hA : A ∈ P)
    (hB : B ∈ P) : vecSum Ξ (A * B) = vecSum Ξ (B * A) := by
  have key : ∀ X ∈ P, ∀ Y ∈ P,
      ⟪ampApply Ξ X, ampApply Ξ Y⟫_ℂ = ⟪ampApply Ξ (star Y), ampApply Ξ (star X)⟫_ℂ := by
    intro X hX Y hY
    have hI : RCLike.I = Complex.I := rfl
    have h1 : ‖ampApply Ξ (star Y + star X)‖ = ‖ampApply Ξ (X + Y)‖ := by
      rw [← h _ (add_mem hX hY), star_add, add_comm]
    have h2 : ‖ampApply Ξ (star Y - star X)‖ = ‖ampApply Ξ (X - Y)‖ := by
      rw [← h _ (sub_mem hX hY), star_sub, ampApply_sub, ampApply_sub, norm_sub_rev]
    have h3 : ‖ampApply Ξ (star Y + Complex.I • star X)‖ =
        ‖ampApply Ξ (X + Complex.I • Y)‖ := by
      have e : star Y + Complex.I • star X = Complex.I • star (X + Complex.I • Y) := by
        rw [star_add, star_smul, smul_add, smul_smul]
        simp [add_comm]
      rw [e, ampApply_smul, norm_smul, Complex.norm_I, one_mul,
        h _ (add_mem hX (P.smul_mem _ hY))]
    have h4 : ‖ampApply Ξ (star Y - Complex.I • star X)‖ =
        ‖ampApply Ξ (X - Complex.I • Y)‖ := by
      have e : star Y - Complex.I • star X = (-Complex.I) • star (X - Complex.I • Y) := by
        rw [star_sub, star_smul, smul_sub, smul_smul]
        simp [neg_add_eq_sub]
      rw [e, ampApply_smul, norm_smul, norm_neg, Complex.norm_I, one_mul,
        h _ (sub_mem hX (P.smul_mem _ hY))]
    rw [inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four, hI]
    simp only [← ampApply_smul, ← ampApply_add, ← ampApply_sub]
    rw [h1, h2, h3, h4]
  calc vecSum Ξ (A * B) = ⟪ampApply Ξ (star A), ampApply Ξ B⟫_ℂ := by
        rw [inner_ampApply, star_star]
    _ = ⟪ampApply Ξ (star B), ampApply Ξ A⟫_ℂ := by
        rw [key _ (star_mem hA) _ hB, star_star]
    _ = vecSum Ξ (B * A) := by rw [inner_ampApply, star_star]

namespace IsCoordinates

variable {ξ : ℕ → K} {c : ℕ → K → K}

open VonNeumannAlgebra in
/-- **Finite coupling constant gives a Pimsner–Popa basis.** Let `N ≤ M` be factors in standard
form. If some family of coordinates of `L²(M)` over `N` has finite total squared norm, then `M`
has a finite Pimsner–Popa basis over `N`. -/
theorem exists_isQuasiBasis (hξ : IsCoordinates N Ω ξ c) (hN : N.IsFactorB) (hM : M.IsFactorB)
    (hΩ : ‖Ω‖ = 1) (hcyc : IsCyclic M Ω) (htr : IsTracial M Ω)
    {E : (K →L[ℂ] K) → (K →L[ℂ] K)} (hE : IsExpectation N M E)
    (hEΩ : ∀ x ∈ M, ⟪Ω, E x Ω⟫_ℂ = ⟪Ω, x Ω⟫_ℂ) (hfin : ∑' n, ‖ξ n‖ₑ ^ 2 ≠ ⊤) :
    ∃ (n : ℕ) (b : Fin n → K →L[ℂ] K), IsQuasiBasis M E b := by
  have hbalM := htr.isBalanced
  have hbal : IsBalanced N Ω := fun a ha => hbalM a (hE.le ha)
  have hsumm : Summable fun n => ‖ξ n‖ ^ 2 := by
    have h := ENNReal.summable_toReal hfin
    exact h.congr fun n => by rw [ENNReal.toReal_pow, toReal_enorm]
  let Ξ : lp (fun _ : ℕ => K) 2 := ⟨ξ, memℓp_gen (by simpa using hsumm)⟩
  have hΞn : ∀ T : K →L[ℂ] K, ‖ampApply Ξ T‖ₑ ^ 2 = ∑' n, ‖T (ξ n)‖ₑ ^ 2 := fun T =>
    (tsum_enorm_sq_eq (ampApply Ξ T)).symm
  have henorm : ∀ {G G' : Type _} [NormedAddCommGroup G] [NormedAddCommGroup G'] (x : G)
      (y : G'), ‖x‖ₑ ^ 2 = ‖y‖ₑ ^ 2 → ‖x‖ = ‖y‖ := by
    intro G G' _ _ x y h
    have h' := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_pow, ENNReal.toReal_pow, toReal_enorm, toReal_enorm] at h'
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h'
  have hnstar : ∀ T ∈ N.commutant, ‖ampApply Ξ (star T)‖ = ‖ampApply Ξ T‖ := fun T hT =>
    henorm _ _ (by rw [hΞn, hΞn]; exact (hξ.tsum_apply_eq hξ hbal hT).symm)
  set e := expProj N Ω with he
  have heT : ∀ T ∈ N.commutant, ‖ampApply Ξ (e * T)‖ = ‖star T Ω‖ := fun T hT =>
    henorm _ _ (by rw [hΞn]; exact hξ.tsum_expProj_apply_eq hbal hT)
  have hee := isStarProjection_expProj N Ω
  have heP := expProj_mem_commutant N Ω
  have hval : ‖ampApply Ξ e‖ = 1 := by
    have := heT 1 (one_mem _)
    rwa [mul_one, star_one, one_apply_eq_self, hΩ] at this
  set S : ℝ := ‖Ξ‖ ^ 2 with hS
  have hS0 : 0 < S := by
    have h := norm_ampApply_le Ξ e
    rw [hval] at h
    have : ‖Ξ‖ ≠ 0 := fun h0 => by rw [h0, mul_zero] at h; linarith
    positivity
  set c₀ : ℂ := (((Real.sqrt S)⁻¹ : ℝ) : ℂ) with hc₀
  let Ξ' : lp (fun _ : ℕ => K) 2 := c₀ • Ξ
  have hΞ' : ∀ T : K →L[ℂ] K, vecSum Ξ' T = ((S⁻¹ : ℝ) : ℂ) * vecSum Ξ T := by
    intro T
    have hT : ampApply Ξ' T = c₀ • ampApply Ξ T := by ext i; simp [Ξ']
    rw [vecSum, vecSum, hT, inner_smul_left, inner_smul_right, ← mul_assoc, hc₀,
      Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hS0.le]
  have hnormStar : ∀ T : K →L[ℂ] K, vecSum Ξ (star T * T) = ((‖ampApply Ξ T‖ ^ 2 : ℝ) : ℂ) :=
    vecSum_star_mul_self Ξ
  have hσ : N.commutant.IsTrace (vecSum Ξ') := by
    refine ⟨⟨fun i => Ξ' i, ?_, fun x _ => vecSum_eq_tsum Ξ' x⟩, ?_, fun x hx y hy => ?_,
      fun x hx h0 => ?_⟩
    · simpa using (lp.hasSum_norm (p := 2) (by norm_num) Ξ').summable
    · rw [hΞ', vecSum_one, ← hS, ← Complex.ofReal_mul, inv_mul_cancel₀ hS0.ne',
        Complex.ofReal_one]
    · rw [hΞ', hΞ', vecSum_mul_comm_of_norm_star Ξ hnstar hx hy]
    · rw [hΞ', hnormStar, ← Complex.ofReal_mul, Complex.ofReal_eq_zero] at h0
      have h1 : ampApply Ξ x = 0 := by
        rcases mul_eq_zero.mp h0 with h | h
        · exact absurd h (inv_ne_zero hS0.ne')
        · exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)
      exact hξ.eq_zero_of_forall_apply_eq_zero hx fun i =>
        congrArg (fun f : lp (fun _ : ℕ => K) 2 => f i) h1
  have hσe : vecSum Ξ' e = ((S⁻¹ : ℝ) : ℂ) := by
    have h : star e * e = e := by rw [hee.isSelfAdjoint.star_eq, hee.isIdempotentElem.eq]
    rw [hΞ', ← h, hnormStar, hval]
    simp
  -- vectors `v Ω`, `v` in the commutant of `N`, are bounded for `M`
  have hcyc' := hcyc.commutant hbalM
  have hbal' := IsBalanced.commutant hcyc hbalM
  have hτ' := isTrace_commutant hΩ hcyc htr
  have hMN : ∀ R ∈ M.commutant, R ∈ N.commutant := fun R hR =>
    commutant_le_commutant hE.le hR
  have hR : ∀ R ∈ M.commutant, ‖ampApply Ξ R‖ ^ 2 = S * ‖R Ω‖ ^ 2 := by
    intro R hR
    have h := hτ'.vecSum_eq_of_isFactor (isFactor_commutant hM) Ξ
      (fun a ha b hb => vecSum_mul_comm_of_norm_star Ξ hnstar (hMN a ha) (hMN b hb))
      (mul_mem (star_mem hR) hR)
    rw [hnormStar, vecSum_one, ← hS, mul_apply_eq_comp, ← inner_star_apply (star R), star_star,
      inner_self_eq_norm_sq_to_K] at h
    refine Complex.ofReal_injective ?_
    rw [h]
    push_cast
    rfl
  have hbdd : ∀ v ∈ N.commutant, IsBoundedVector M.commutant Ω (v Ω) := by
    intro v hv
    refine ⟨‖v‖ * Real.sqrt S, fun R hR' => ?_⟩
    have hT : star (R * v) ∈ N.commutant := star_mem (mul_mem (hMN R hR') hv)
    have h1 : ‖R (v Ω)‖ = ‖ampApply Ξ (e * star (R * v))‖ := by
      rw [heT _ hT, star_star, mul_apply_eq_comp]
    have h2 : ampApply Ξ (e * star (R * v)) =
        ampApply (ampApply Ξ (star R)) (e * star v) := by
      ext i
      simp [star_mul]
    have h3 : ‖e * star v‖ ≤ ‖v‖ := by
      refine (norm_mul_le _ _).trans ?_
      rw [norm_star]
      exact mul_le_of_le_one_left (norm_nonneg _) (IsStarProjection.norm_le _ hee)
    have h4 : ‖ampApply Ξ (star R)‖ = Real.sqrt S * ‖R Ω‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (ampApply Ξ (star R))), hR _ (star_mem hR'),
        Real.sqrt_mul hS0.le, hbal' R hR', Real.sqrt_sq (norm_nonneg (R Ω))]
    rw [h1, h2, mul_assoc, ← h4]
    exact (norm_ampApply_le _ _).trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
  have hform : ∀ v ∈ N.commutant, v * e = v → ∃ m ∈ M, v = rmul M Ω (star m) * e := by
    intro v hv hve
    have hη := hbdd v hv
    have hm : ofVector M.commutant Ω (v Ω) ∈ M := by
      simpa only [M.commutant_commutant] using ofVector_mem_commutant hcyc' hη
    refine ⟨star (ofVector M.commutant Ω (v Ω)), star_mem hm, ?_⟩
    rw [star_star]
    refine eq_of_mul_expProj_of_apply_eq hv
      (mul_mem (hMN _ (rmul_mem_commutant hcyc hbalM hm)) heP) hve
      (by rw [mul_assoc, expProj_mul_self]) ?_
    rw [mul_apply_eq_comp, expProj_self, rmul_self hcyc hbalM hm, ofVector_self hcyc' hη]
  -- a frame of copies of `e` in the commutant of `N`
  obtain ⟨v, w, hvP, hwP, hv, -, hwe, -, hsum⟩ :=
    hσ.exists_frame_of_isStarProjection (isFactor_commutant hN) heP hee hσe
      (n := ⌊S⌋₊)
      (by rw [← div_eq_mul_inv, div_le_one hS0]; exact Nat.floor_le hS0.le)
      (by rw [← div_eq_mul_inv, one_lt_div hS0]; exact Nat.lt_floor_add_one S)
  have hve : ∀ i, v i * e = v i := fun i =>
    VonNeumannAlgebra.mul_eq_self_of_star_mul_self_eq hee (by simpa using hv i i)
  choose cv hcvM hcv using fun i => hform _ (hvP i) (hve i)
  obtain ⟨cw, hcwM, hcw⟩ := hform _ hwP hwe
  refine ⟨⌊S⌋₊ + 1, Fin.snoc cv cw,
    isQuasiBasis_of_sum_rmul_mul_expProj_mul_star hcyc htr hE hEΩ (fun j => ?_) ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa using hcwM
    · simpa using hcvM i
  · rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, ← he, ← hcv, ← hcw]
    exact hsum

end IsCoordinates

end TracialVector
