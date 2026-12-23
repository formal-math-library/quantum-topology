import Canon.Lemmas.Published5.SchwartzAction.MaximalDomain

/-!
# The modular double for `ħ = 1 / 2`

For `ħ = 1 / 2` the two parameters of the modular double are `q = i` and `q = 1`, and the second
copy of a coordinate `X` is `X ^ 2`.  The products `(1 + q X) (1 + q ^ 3 X) ⋯` of a quantum mutation
then have the factor `1 + X ^ 2` in both copies, if all weights are even.  So the parts of negative
weight of every function, in the direction of an edge that can be flipped, are divisible by
`1 + X ^ 2`, where `X` is the coordinate of the edge.

## Main definitions

* `Published5.SchwartzAction.divisibleOperators`: the operators with this property.

## Main results

* `Published5.SchwartzAction.IsDoubleAction.mem_divisibleOperators`: the modular double acts on the
  entire vectors by operators with this property.
-/

open Complex FareySet FareySet.IdealTriangulation FurtherTheory.WeylOrbit Skein Skein.QuantumTorus
open scoped InnerProductSpace LaurentPolynomial Real TensorProduct

noncomputable section

namespace Published5.SchwartzAction

section Divisible

variable {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {W : (ι → ℝ) → H →L[ℂ] H} {M : ι → ι → ℝ} {ω : (ι → ℤ) →+ (ι → ℤ) →+ ℤ}
  {b : ι → ℤ}

/-- The monomial with the exponents `m` in the exponentials of the generators. -/
def monomialOperator
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (m : ι → ℤ) : Module.End ℂ (entireVectors W) :=
  complexOperator hW fun i => -I * (m i : ℝ)

/-- Products of monomials. -/
theorem monomialOperator_mul
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (hM : ∀ m n : ι → ℤ, complexForm M (fun i => m i) (fun i => n i) = π * (1 / 2 : ℝ) * ω m n)
    (m n : ι → ℤ) : monomialOperator hW m * monomialOperator hW n =
      cexp (π / 2 * ω m n * I) • monomialOperator hW (m + n) := by
  rw [monomialOperator, monomialOperator, complexOperator_mul, monomialOperator]
  congr 2
  · rw [complexForm_mul_left, complexForm_mul_right]
    simp only [ofReal_intCast, hM]
    push_cast
    linear_combination (-(π / 2 * ω m n * I) : ℂ) * I_mul_I
  · funext i
    simp only [Pi.add_apply]
    push_cast
    ring

variable (ω b) in
/-- The operators of the form `N + (1 + X ^ 2) B`, where `X` is the exponential of the combination
`b` of the generators, `N` and `B` are combinations of monomials in their exponentials, and the
monomials in `N` have nonnegative weight. -/
def divisibleOperators
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v)) :
    Submodule ℂ (Module.End ℂ (entireVectors W)) :=
  Submodule.span ℂ (monomialOperator hW '' {m | 0 ≤ ω m b}) ⊔
    (Submodule.span ℂ (Set.range (monomialOperator hW))).map
      (LinearMap.mulLeft ℂ (1 + monomialOperator hW (2 • b)))

/-- The square of an exponential commutes with the monomials. -/
theorem commute_monomialOperator
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (hM : ∀ m n : ι → ℤ, complexForm M (fun i => m i) (fun i => n i) = π * (1 / 2 : ℝ) * ω m n)
    (hω : ∀ m n, ω n m = -ω m n) {A : Module.End ℂ (entireVectors W)}
    (hA : A ∈ Submodule.span ℂ (Set.range (monomialOperator hW))) :
    Commute (monomialOperator hW (2 • b)) A := by
  induction hA using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨m, rfl⟩ := h
    rw [commute_iff_eq, monomialOperator_mul hW hM, monomialOperator_mul hW hM, add_comm, hω]
    congr 1
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-ω m b, ?_⟩
    rw [map_nsmul, nsmul_eq_mul]
    push_cast
    ring
  | zero => exact Commute.zero_right _
  | add _ _ _ _ h h' => exact h.add_right h'
  | smul c _ _ h => exact h.smul_right c

/-- Products of combinations of monomials. -/
theorem mul_mem_span_monomialOperator
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (hM : ∀ m n : ι → ℤ, complexForm M (fun i => m i) (fun i => n i) = π * (1 / 2 : ℝ) * ω m n)
    {P : Set (ι → ℤ)} (hP : ∀ m ∈ P, ∀ n ∈ P, m + n ∈ P) {A B : Module.End ℂ (entireVectors W)}
    (hA : A ∈ Submodule.span ℂ (monomialOperator hW '' P))
    (hB : B ∈ Submodule.span ℂ (monomialOperator hW '' P)) :
    A * B ∈ Submodule.span ℂ (monomialOperator hW '' P) := by
  have h := Submodule.mul_mem_mul hA hB
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨_, ⟨m, hm, rfl⟩, _, ⟨n, hn, rfl⟩, rfl⟩
  simp only [monomialOperator_mul hW hM]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m + n, hP m hm n hn, rfl⟩)

/-- Products of operators of this form are of this form. -/
theorem mul_mem_divisibleOperators
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (hM : ∀ m n : ι → ℤ, complexForm M (fun i => m i) (fun i => n i) = π * (1 / 2 : ℝ) * ω m n)
    (hω : ∀ m n, ω n m = -ω m n) {A A' : Module.End ℂ (entireVectors W)}
    (hA : A ∈ divisibleOperators ω b hW) (hA' : A' ∈ divisibleOperators ω b hW) :
    A * A' ∈ divisibleOperators ω b hW := by
  have hS : ∀ {A B : Module.End ℂ (entireVectors W)},
      A ∈ Submodule.span ℂ (Set.range (monomialOperator hW)) →
      B ∈ Submodule.span ℂ (Set.range (monomialOperator hW)) →
      A * B ∈ Submodule.span ℂ (Set.range (monomialOperator hW)) := by
    simpa using fun {A B} => mul_mem_span_monomialOperator hW hM (P := Set.univ) (A := A) (B := B)
      (by simp)
  obtain ⟨N, hN, _, ⟨B, hB, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hA
  obtain ⟨N', hN', _, ⟨B', hB', rfl⟩, rfl⟩ := Submodule.mem_sup.1 hA'
  simp only [LinearMap.mulLeft_apply]
  set Z := 1 + monomialOperator hW (2 • b) with hZ
  have hNS := Submodule.span_mono (Set.image_subset_range _ _) hN
  have hNS' := Submodule.span_mono (Set.image_subset_range _ _) hN'
  have hc : ∀ {A}, A ∈ Submodule.span ℂ (Set.range (monomialOperator hW)) → A * Z = Z * A :=
    fun {A} hA => ((Commute.one_left A).add_left (commute_monomialOperator hW hM hω hA)).eq.symm
  refine Submodule.mem_sup.2 ⟨N * N', mul_mem_span_monomialOperator hW hM (fun m hm n hn => ?_) hN
    hN', _, ⟨B * N' + N * B' + B * B' * Z, ?_, rfl⟩, ?_⟩
  · rw [Set.mem_ofPred_eq, map_add, AddMonoidHom.add_apply]
    exact add_nonneg hm hn
  · refine add_mem (add_mem (hS hB hNS') (hS hNS hB')) ?_
    rw [mul_add, mul_one]
    exact add_mem (hS hB hB') (hS (hS hB hB') (Submodule.subset_span ⟨_, rfl⟩))
  · rw [LinearMap.mulLeft_apply, ← hZ]
    simp only [mul_add, add_mul]
    rw [hc (hS hB hB'), ← mul_assoc N Z B', hc hNS]
    simp only [mul_assoc]
    rw [← mul_assoc B Z B', hc hB]
    simp only [mul_assoc, add_assoc]

variable {R : Type*} [CommRing R] {q : Rˣ} {χ : R →+* ℂ} {s : ℝ}

/-- The values of a factor of the products of a quantum mutation. -/
theorem map_dilogFactor_eq
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    {θ : Skein.QuantumTorus R q ω →+* Module.End ℂ (entireVectors W)} {s : ℕ}
    (hθ : ∀ A x, (θ A x : H) = torusValue χ (fun v => extendedOrbit W x fun i => s * v i) A)
    (n : ℤ) : θ (dilogFactor q (e q ω b) n) =
      1 + χ ((q ^ (2 * n + 1) : Rˣ) : R) • monomialOperator hW (s • b) := by
  rw [dilogFactor, map_add, map_one]
  congr 1
  refine LinearMap.ext fun x => Subtype.ext ?_
  rw [hθ, torusValue_smul, torusValue_e]
  refine congrArg (χ _ • extendedOrbit W x ·) ?_
  funext i
  simp only [Pi.smul_apply, nsmul_eq_mul]
  push_cast
  ring

/-- Laurent polynomials act by combinations of monomials. -/
theorem map_mem_span_monomialOperator
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    {θ : Skein.QuantumTorus R q ω →+* Module.End ℂ (entireVectors W)} {s : ℕ} {P : Set (ι → ℤ)}
    (hθ : ∀ A x, (θ A x : H) = torusValue χ (fun v => extendedOrbit W x fun i => s * v i) A)
    {A : Skein.QuantumTorus R q ω} (hA : ∀ m ∈ ((basis q ω).repr A).support, s • m ∈ P) :
    θ A ∈ Submodule.span ℂ (monomialOperator hW '' P) := by
  have : θ A = ((basis _ _).repr A).sum fun m r => χ r • monomialOperator hW (s • m) := by
    refine LinearMap.ext fun x => Subtype.ext ((hθ A x).trans ?_)
    rw [Finsupp.sum, LinearMap.sum_apply, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun m _ => congrArg (χ _ • extendedOrbit W x ·) ?_
    funext i
    simp only [Pi.smul_apply, nsmul_eq_mul]
    push_cast
    ring
  rw [this]
  exact Submodule.finsuppSum_mem _ _ _ _ fun m hm => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, hA m (Finsupp.mem_support_iff.2 hm), rfl⟩)

/-- Laurent polynomials whose parts of negative weight are divisible by the products of a quantum
mutation act by operators of the form `N + (1 + X ^ 2) B`. -/
theorem map_mem_divisibleOperators
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (hM : ∀ m n : ι → ℤ, complexForm M (fun i => m i) (fun i => n i) = π * (1 / 2 : ℝ) * ω m n)
    (hω : ∀ m n, ω n m = -ω m n)
    {θ : Skein.QuantumTorus R q ω →+* Module.End ℂ (entireVectors W)} {s : ℕ}
    (hθ : ∀ A x, (θ A x : H) = torusValue χ (fun v => extendedOrbit W x fun i => s * v i) A)
    {j : ℕ} (hj : θ (dilogPoly q (((q ^ (2 * (-(j : ℤ))) : Rˣ) : R) • e q ω b) j) =
      1 + monomialOperator hW (2 • b))
    (hjω : ∀ m, ω m b < 0 → ω m b ≤ -j) {A : Skein.QuantumTorus R q ω}
    (hA : ∀ n : ℕ, ∃ B, weightPart q ω (fun m => ω m b) (-n) A =
      dilogPoly q (((q ^ (2 * (-(n : ℤ))) : Rˣ) : R) • e q ω b) n * B) :
    θ A ∈ divisibleOperators ω b hW := by
  have hS : ∀ B, θ B ∈ Submodule.span ℂ (Set.range (monomialOperator hW)) := fun B => by
    rw [← Set.image_univ]
    exact map_mem_span_monomialOperator hW hθ fun _ _ => Set.mem_univ _
  rw [← sum_weightPart (w := fun m => ω m b) fun m hm =>
    Finset.mem_image_of_mem (s := ((basis q ω).repr A).support) _ hm, map_sum]
  refine Submodule.sum_mem _ fun n _ => ?_
  have hsupp : ∀ m ∈ ((basis q ω).repr (weightPart q ω (fun m => ω m b) n A)).support, ω m b = n :=
    fun m => eq_of_mem_support_weightPart
  rcases le_or_gt 0 n with hn | hn
  · refine Submodule.mem_sup_left (map_mem_span_monomialOperator hW hθ fun m hm => ?_)
    rw [Set.mem_ofPred_eq, map_nsmul, AddMonoidHom.nsmul_apply, hsupp m hm]
    exact nsmul_nonneg hn s
  · by_cases h0 : weightPart q ω (fun m => ω m b) n A = 0
    · rw [h0, map_zero]
      exact zero_mem _
    obtain ⟨m, hm⟩ :
        ((basis q ω).repr (weightPart q ω (fun m => ω m b) n A)).support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      exact (map_ne_zero_iff _ (basis q ω).repr.injective).2 h0
    have hmj := hjω m (by rw [hsupp m hm]; exact hn)
    rw [hsupp m hm] at hmj
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -n - j)
    obtain ⟨B, hB⟩ := hA (k + j)
    rw [show (-((k + j : ℕ) : ℤ)) = n by push_cast; omega] at hB
    have hc := ((Commute.one_left _).add_left (commute_monomialOperator (b := b) hW hM hω
      (hS (dilogPoly q (((q ^ (2 * n) : Rˣ) : R) • e q ω b) k)))).eq
    refine Submodule.mem_sup_right
      ⟨θ (dilogPoly q (((q ^ (2 * n) : Rˣ) : R) • e q ω b) k * B), hS _, ?_⟩
    rw [hB, dilogPoly_add, smul_smul, ← Units.val_mul, ← zpow_add,
      show 2 * (k : ℤ) + 2 * n = 2 * -j by omega, LinearMap.mulLeft_apply, map_mul θ, map_mul θ,
      map_mul θ, hj, ← hc, mul_assoc]

end Divisible

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The form of the Weyl relations on exponents. -/
theorem sum_mul_adjacency (T : IdealTriangulation G p cusp ι) (ħ : ℝ) (m n : ι → ℤ) :
    ∑ e, ∑ f, (m e : ℝ) * n f * (π * ħ * T.adjacency e f) = π * ħ * T.edgeForm m n := by
  show _ = π * ħ * ((∑ e, ∑ f, T.adjacency e f * (m e * n f) : ℤ) : ℝ)
  push_cast
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring

omit [DecidableEq ι] in
/-- The complex form of the Weyl relations on exponents. -/
theorem complexForm_adjacency (T : IdealTriangulation G p cusp ι) (ħ : ℝ) (m n : ι → ℤ) :
    complexForm (fun e f => π * ħ * T.adjacency e f) (fun i => m i) (fun i => n i) =
      π * ħ * T.edgeForm m n := by
  have h := congrArg ((↑) : ℝ → ℂ) (sum_mul_adjacency T ħ m n)
  push_cast at h
  simpa [complexForm] using h

/-- The parts of negative weight of a function on the quantum moduli space are divisible by the
products of a quantum mutation. -/
theorem exists_weightPart_inverseChart_eq (A : QuantumFunctions G p cusp ι)
    {T T' : NondegenerateTriangulation G p cusp ι} {k : ι} (hk : T.1.IsFlip T'.1 k) (n : ℕ) :
    ∃ B, weightPart formalParameter T.1.edgeForm (fun m => T.1.edgeForm m (Pi.single k 1)) (-n)
      (inverseChart T A) = dilogPoly formalParameter (((formalParameter ^ (2 * (-(n : ℤ))) :
        ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • e formalParameter T.1.edgeForm (Pi.single k 1)) n * B := by
  obtain ⟨μ, hμ, h⟩ := (isGlued_inverseChart A).flip hk
  obtain ⟨B, hB⟩ := exists_weightPart_eq hμ h
    (by linarith [T.1.edgeForm_antisymm (Pi.single k 1) (Pi.single k 1)]) (-n)
  refine ⟨B, toFractionField_injective ?_⟩
  rw [hB, dilogRatio_neg_natCast, inv_inv, map_mul, map_dilogPoly, map_smul]

/-- **The modular double for `ħ = 1 / 2`.**  If the edge `k` can be flipped and its column of the
adjacency matrix is even, then the functions on the quantum moduli space act on the entire vectors
by operators of the form `N + (1 + X ^ 2) B`, where `X` is the exponential of the generator of `k`
and the monomials in `N` have nonnegative weight in the direction of `k`. -/
theorem IsDoubleAction.mem_divisibleOperators {T T' : NondegenerateTriangulation G p cusp ι} {k : ι}
    (hk : T.1.IsFlip T'.1 k) (hT : ∀ i, Even (T.1.adjacency i k)) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {lam : C → ℝ}
    {W : (ι → ℝ) → H →L[ℂ] H} (hW : T.1.IsHeisenbergRepresentation (1 / 2) lam W)
    {a : QuantumFunctions G p cusp ι ⊗[ℤ] QuantumFunctions G p cusp ι →+*
      Module.End ℂ (entireVectors W)} (ha : IsDoubleAction (1 / 2) T W a) (c) :
    a c ∈ divisibleOperators T.1.edgeForm (Pi.single k 1) hW.mul_eq := by
  have hM := complexForm_adjacency T.1 (1 / 2)
  have hω : ∀ m n, T.1.edgeForm n m = -T.1.edgeForm m n := fun m n => T.1.edgeForm_antisymm n m
  obtain ⟨θ, hθ⟩ := exists_torusAction (s := 1) hM hW.mul_eq hW.map_zero (χ := phaseHom (1 / 2 : ℝ))
    ((phaseHom_formalParameter _).trans (by simp))
  obtain ⟨θ', hθ'⟩ := exists_torusAction (s := 2) hM hW.mul_eq hW.map_zero (χ := phaseHom (2 : ℝ))
    ((phaseHom_formalParameter _).trans (by norm_num))
  have hk2 : ∀ m, Even (T.1.edgeForm m (Pi.single k 1)) := fun m => by
    show Even (∑ e, ∑ f, T.1.adjacency e f * (m e * (Pi.single k 1 : ι → ℤ) f))
    refine Finset.even_sum _ fun e _ => ?_
    rw [Finset.sum_eq_single k (fun f _ hf => by rw [Pi.single_eq_of_ne hf, mul_zero, mul_zero])
      (fun h => absurd (Finset.mem_univ k) h)]
    exact (hT e).mul_right _
  have hk0 : T.1.edgeForm (Pi.single k 1) (Pi.single k 1) = 0 := by
    have := hω (Pi.single k 1) (Pi.single k 1)
    omega
  induction c using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | tmul A B =>
    have hAB : A ⊗ₜ[ℤ] B = (A ⊗ₜ 1) * (1 ⊗ₜ B) := by simp
    have h1 : a (A ⊗ₜ 1) = θ (inverseChart T A) := LinearMap.ext fun x => Subtype.ext <| by
      rw [hθ, ha.apply_left]
      simp
    have h2 : a (1 ⊗ₜ B) = θ' (inverseChart T B) := LinearMap.ext fun x => Subtype.ext <| by
      rw [hθ', ha.apply_right]
      norm_num
    rw [hAB, map_mul, h1, h2]
    refine mul_mem_divisibleOperators _ hM hω ?_ ?_
    · refine map_mem_divisibleOperators (s := 1) (j := 2) _ hM hω (by simpa using hθ) ?_ ?_
        fun n => exists_weightPart_inverseChart_eq A hk n
      · have h3 := map_dilogFactor_eq (b := Pi.single k 1) hW.mul_eq (s := 1)
          (χ := phaseHom (1 / 2 : ℝ)) (by simpa using hθ)
        have e1 : cexp (π * (1 / 2 : ℝ) * (2 * (-(2 : ℕ) + (0 : ℕ)) + 1 : ℤ) * I) = I := by
          rw [show (π * (1 / 2 : ℝ) * (2 * (-(2 : ℕ) + (0 : ℕ)) + 1 : ℤ) * I : ℂ) =
            π / 2 * I - 2 * π * I by push_cast; ring, exp_sub, exp_two_pi_mul_I, div_one,
            exp_pi_div_two_mul_I]
        have e2 : cexp (π * (1 / 2 : ℝ) * (2 * (-(2 : ℕ) + (1 : ℕ)) + 1 : ℤ) * I) = -I := by
          rw [show (π * (1 / 2 : ℝ) * (2 * (-(2 : ℕ) + (1 : ℕ)) + 1 : ℤ) * I : ℂ) =
            -(π / 2 * I) by push_cast; ring, Complex.exp_neg, exp_pi_div_two_mul_I, inv_I]
        have e3 := map_zpow_eq_exp (phaseHom_formalParameter (1 / 2 : ℝ))
        rw [dilogPoly_succ, dilogPoly_succ, dilogPoly_zero, one_mul, dilogFactor_smul,
          dilogFactor_smul, map_mul, h3, h3, e3, e3, e1, e2, one_smul, add_mul, one_mul, mul_add,
          mul_one, smul_mul_smul_comm, monomialOperator_mul hW.mul_eq hM, hk0, two_smul]
        simp only [mul_neg, I_mul_I, neg_neg, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
          one_smul]
        module
      · intro m hm
        obtain ⟨r, hr⟩ := hk2 m
        push_cast
        omega
    · refine map_mem_divisibleOperators (s := 2) (j := 1) _ hM hω (by simpa using hθ') ?_ ?_
        fun n => exists_weightPart_inverseChart_eq B hk n
      · have h3 := map_dilogFactor_eq (b := Pi.single k 1) hW.mul_eq (s := 2)
          (χ := phaseHom (2 : ℝ)) (by simpa using hθ')
        have e1 : cexp (π * (2 : ℝ) * (2 * (-(1 : ℕ) + (0 : ℕ)) + 1 : ℤ) * I) = 1 := by
          rw [show (π * (2 : ℝ) * (2 * (-(1 : ℕ) + (0 : ℕ)) + 1 : ℤ) * I : ℂ) = -(2 * π * I) by
            push_cast; ring, Complex.exp_neg, exp_two_pi_mul_I, inv_one]
        rw [dilogPoly_succ, dilogPoly_zero, one_mul, dilogFactor_smul, h3,
          map_zpow_eq_exp (phaseHom_formalParameter _), e1, one_smul]
      · intro m hm
        push_cast
        omega
  | add c d hc hd => rw [map_add]; exact add_mem hc hd

end Published5.SchwartzAction
