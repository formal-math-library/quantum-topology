/-
The framed amplitude of the topological vertex in the coupling.
-/
import Canon.Lemmas.Homfly.TorusKnot.FramingOperator
import Canon.Lemmas.SymmetricFunction.Transpose
import Canon.Lemmas.TopologicalVertex.Continuation.PointSeries
import Canon.Lemmas.TopologicalVertex.Continuation.ShiftedPairing
import Canon.Lemmas.TopologicalVertex.CouplingExpansion
import Canon.Lemmas.TopologicalVertex.GeneratingFunction

/-!
# The framed amplitude

Put `q^(1/2) = e^(u/2)` in the vertex.  For framings `f` and three multisets of positive integers
the amplitude is `∑ ∏ χ_(λ i)(M i) q^(f i κ_(λ i) / 2) C(λ 0, λ 1, λ 2)`.  With the third diagram
fixed, transposition of the first turns the vertex into the scalar product between the shifts by
`q^(ν+ρ)` and `q^(ν'+ρ)`, and the first framing `f` into `-(1 + f)`.

## Main results

* `TopologicalVertex.Continuation.vertexForm_rotate`: the cyclic symmetry.
* `TopologicalVertex.Continuation.amplitude_eq_sum`: the sum over three diagrams.
* `TopologicalVertex.Continuation.amplitude_eq_sum_shiftedPairing`: the reduction to the pairing.
-/

noncomputable section

open Finset MvPolynomial SymmetricFunction Homfly.TorusKnot

namespace TopologicalVertex.Continuation

variable {L : Type*} [CommRing L]

/-- The substitution `p_k ↦ (-1)^(k+1) p_k`. -/
def signFlip : MvPolynomial ℕ L →ₐ[L] MvPolynomial ℕ L :=
  aeval fun j => C ((-1) ^ j) * X j

/-- The substitution transposes the Schur functions. -/
theorem signFlip_schurPower [Algebra ℚ L] (μ : YoungDiagram) :
    signFlip (schurPower (L := L) μ) = schurPower μ.transpose := by
  have ht : (⊥ : YoungDiagram).transpose = ⊥ :=
    SetLike.ext fun c => by simp [YoungDiagram.mem_transpose]
  have h := specializePowerSum_skewSchur_transpose
    (fun k => (X (k - 1) : MvPolynomial ℕ L)) μ ⊥
  rw [ht, skewSchur_bot, skewSchur_bot] at h
  rw [schurPower, schurPower, h, ← AlgHom.coe_toRingHom,
    Homfly.TorusKnot.ringHom_specializePowerSum]
  rw [specializePowerSum, specializePowerSum]
  refine congrArg (fun v => MvPolynomial.aeval v (schur ℚ μ)) (funext fun m => ?_)
  refine completeOfPowerSum_congr (fun k hk => ?_) _
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 hk
  simp [signFlip, pow_add]

/-- The product of the power sums of a multiset. -/
def powerProduct (M : Multiset ℕ) : MvPolynomial ℕ L :=
  (M.map fun m => X (m - 1)).prod

/-- One more power sum. -/
theorem powerProduct_cons (m : ℕ) (M : Multiset ℕ) :
    powerProduct (L := L) (m ::ₘ M) = X (m - 1) * powerProduct M := by
  rw [powerProduct, Multiset.map_cons, Multiset.prod_cons, powerProduct]

/-- The coordinates of a product of power sums are the values of the characters. -/
theorem repr_monomial_one [Algebra ℚ L] (μ : ℕ →₀ ℕ) (V : YoungDiagram) :
    schurPowerBasis.repr (monomial μ (1 : L)) V = algebraMap ℚ L (symmetricCharacter V μ) := by
  rw [← hallPairing_schurPower_left, hallPairing_comm, hallPairing_monomial, schurPower_eq_map,
    coeff_map, one_mul, symmetricCharacter, map_mul, map_natCast]

section Trilinear

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] (b : Module.Basis ι R M)
  (Φ : M →ₗ[R] M →ₗ[R] M →ₗ[R] R)

/-- A trilinear form after three maps, by the coordinates. -/
theorem trilinear_eq_sum (T U V : M →ₗ[R] M) (G H J : M) : Φ (T G) (U H) (V J) =
    (b.repr G).sum fun i x => (b.repr H).sum fun j y => (b.repr J).sum fun k z =>
      x * y * z * Φ (T (b i)) (U (b j)) (V (b k)) := by
  conv_lhs => rw [← b.linearCombination_repr G, ← b.linearCombination_repr H,
    ← b.linearCombination_repr J]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  refine (sum_congr rfl fun j _ => sum_comm).trans ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

/-- A trilinear form with the last argument fixed that is a multiple of a bilinear one on a
basis. -/
theorem trilinear_eq_mul (Ψ : M →ₗ[R] M →ₗ[R] R) (T : M →ₗ[R] M) {c : M} {k : R}
    (h : ∀ i j, Φ (b i) (b j) c = k * Ψ (T (b i)) (b j)) (G H : M) :
    Φ G H c = k * Ψ (T G) H := by
  conv_lhs => rw [← b.linearCombination_repr G, ← b.linearCombination_repr H]
  conv_rhs => rw [← b.linearCombination_repr G, ← b.linearCombination_repr H]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, mul_sum, h]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end Trilinear

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The power sums at `q^(ν+ρ)` by the degree. -/
def pointValues (ν : YoungDiagram) (k : ℕ) : LaurentSeries K :=
  pointSum ν (k : K)

/-- The closed power sums go to the series. -/
theorem couplingExpansion_shiftedPowerSum (ν : YoungDiagram) {k : ℕ} (hk : 0 < k) :
    couplingExpansion (shiftedPowerSum ν k) = pointValues (K := K) ν k := by
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  have hpow : ∀ n : ℕ, couplingExpansion (K := K) (RatFunc.X ^ n) = halfPow (n : K) := fun n => by
    simpa using couplingExpansion_X_zpow (K := K) n
  rw [pointValues, pointSum_eq_sum_rows, shiftedPowerSum, map_add, map_sum, map_div₀, map_sub,
    map_one, hpow, hpow]
  congr 1
  · have hne : varsigma (k : K) ≠ 0 := varsigma_ne_zero (Nat.cast_ne_zero.2 hk.ne')
    have h2 : halfPow ((2 * k : ℕ) : K) = halfPow (k : K) * halfPow (k : K) := by
      rw [← halfPow_add]; congr 1; push_cast; ring
    have e : halfPow ((2 * k : ℕ) : K) - 1 = halfPow (k : K) * varsigma (k : K) := by
      rw [h2, varsigma_eq_halfPow, mul_sub, halfPow_mul_neg]
    have hk0 : halfPow (k : K) ≠ 0 := left_ne_zero_of_mul ((halfPow_mul_neg (k : K)).trans_ne one_ne_zero)
    rw [e]
    field_simp
  · refine sum_congr rfl fun i _ => ?_
    rw [map_sub, couplingExpansion_X_zpow, couplingExpansion_X_zpow]
    push_cast
    congr 2 <;> ring

/-- The values of symmetric functions at `q^(ν+ρ)` in the coupling. -/
theorem couplingExpansion_shiftedEval (ν : YoungDiagram) (G : MvPolynomial ℕ ℚ) :
    couplingExpansion (shiftedEval ν G) = specializePowerSum (pointValues (K := K) ν) G := by
  rw [shiftedEval, Homfly.TorusKnot.ringHom_specializePowerSum, specializePowerSum,
    specializePowerSum]
  refine congrArg (fun v => MvPolynomial.aeval v G) (funext fun m => ?_)
  exact completeOfPowerSum_congr (fun k hk => couplingExpansion_shiftedPowerSum ν hk) _

/-- **The vertex is the scalar product between two shifts.** -/
theorem couplingExpansion_vertex (lam μ ν : YoungDiagram) :
    couplingExpansion (K := K) (vertex lam μ ν) =
      halfPow (lam.kappa : K) *
        (halfPow (ν.kappa : K) * specializePowerSum (pointValues ⊥) (schur ℚ ν.transpose) *
          shiftedPairing (pointValues ν) (pointValues ν.transpose) (schurPower lam.transpose)
            (schurPower μ)) := by
  rw [vertex, map_mul, map_mul, couplingExpansion_X_zpow, couplingExpansion_shiftedEval,
    shiftedPairing_schurPower, Int.cast_add, halfPow_add]
  rw [show couplingExpansion (∑ᶠ η : YoungDiagram, _) = _ from
    AddMonoidHom.map_finsum_of_injective couplingExpansion.toAddMonoidHom couplingExpansion.injective _]
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, map_mul,
    couplingExpansion_shiftedEval]
  ring

/-- The values of the framing on Schur functions. -/
theorem framing_schurPower (f : K) (V : YoungDiagram) :
    framing f (schurPower V) = halfPow ((V.kappa : K) * f) • schurPower V := by
  rw [schurPower, framing_schur, halfPow]
  congr 2
  rw [Algebra.smul_def, map_inv₀, map_ofNat]
  ring

/-- Framings compose. -/
theorem framing_framing (f g : K) (G : MvPolynomial ℕ (LaurentSeries K)) :
    framing f (framing g G) = framing (f + g) G := by
  refine LinearMap.congr_fun (schurPowerBasis.ext (f₁ := (framing f).comp (framing g))
    (f₂ := framing (f + g)) fun V => ?_) G
  rw [LinearMap.comp_apply, schurPowerBasis_apply, framing_schurPower, map_smul, framing_schurPower,
    framing_schurPower, smul_smul, ← halfPow_add]
  congr 2
  ring

/-- Transposition changes the sign of the framing. -/
theorem signFlip_framing (f : K) (G : MvPolynomial ℕ (LaurentSeries K)) :
    signFlip (framing f G) = framing (-f) (signFlip G) := by
  refine LinearMap.congr_fun (schurPowerBasis.ext (f₁ := signFlip.toLinearMap.comp (framing f))
    (f₂ := (framing (-f)).comp signFlip.toLinearMap) fun V => ?_) G
  simp only [LinearMap.comp_apply, schurPowerBasis_apply, AlgHom.toLinearMap_apply,
    framing_schurPower, map_smul, signFlip_schurPower]
  congr 2
  rw [kappa_eq, kappa_eq, YoungDiagram.transpose_transpose]
  push_cast
  ring

/-- The sign of a multiset of parts under transposition. -/
def legSign (M : Multiset ℕ) : K :=
  (M.map fun m => (-1 : K) ^ (m - 1)).prod

omit [Algebra ℚ K] in
/-- Transposition of a product of power sums. -/
theorem signFlip_powerProduct (M : Multiset ℕ) :
    signFlip (powerProduct (L := LaurentSeries K) M) =
      (HahnSeries.C (legSign M) : LaurentSeries K) • powerProduct (L := LaurentSeries K) M := by
  induction M using Multiset.induction_on with
  | empty => simp [powerProduct, legSign]
  | cons m M ih =>
    rw [powerProduct_cons, map_mul, ih, legSign, legSign, Multiset.map_cons, Multiset.prod_cons,
      map_mul, map_pow, map_neg, map_one, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
    simp [signFlip]
    ring

/-- The vertex as a trilinear form on symmetric functions. -/
def vertexForm : MvPolynomial ℕ (LaurentSeries K) →ₗ[LaurentSeries K]
    MvPolynomial ℕ (LaurentSeries K) →ₗ[LaurentSeries K]
      MvPolynomial ℕ (LaurentSeries K) →ₗ[LaurentSeries K] LaurentSeries K :=
  schurPowerBasis.constr (LaurentSeries K) fun lam =>
    schurPowerBasis.constr (LaurentSeries K) fun μ =>
      schurPowerBasis.constr (LaurentSeries K) fun ν => couplingExpansion (vertex lam μ ν)

/-- The values of the form. -/
theorem vertexForm_schurPower (lam μ ν : YoungDiagram) :
    vertexForm (schurPower lam) (schurPower μ) (schurPower ν) =
      couplingExpansion (K := K) (vertex lam μ ν) := by
  rw [← schurPowerBasis_apply, ← schurPowerBasis_apply, ← schurPowerBasis_apply]
  simp only [vertexForm, Module.Basis.constr_basis]

/-- The rational vertex is invariant under rotations. -/
theorem vertex_rotate (lam μ ν : YoungDiagram) : vertex lam μ ν = vertex μ ν lam :=
  expansion.injective (by rw [expansion_vertex, expansion_vertex, vertexSeries_shift])

/-- **The cyclic symmetry of the form.** -/
theorem vertexForm_rotate (G H J : MvPolynomial ℕ (LaurentSeries K)) :
    vertexForm G H J = vertexForm H J G := by
  have h : ∀ lam μ : YoungDiagram, ∀ J, vertexForm (K := K) (schurPower lam) (schurPower μ) J =
      vertexForm (schurPower μ) J (schurPower lam) := fun lam μ J => by
    refine LinearMap.congr_fun (schurPowerBasis.ext (f₁ := vertexForm (schurPower lam) (schurPower μ))
      (f₂ := (vertexForm (schurPower μ)).flip (schurPower lam)) fun ν => ?_) J
    rw [LinearMap.flip_apply, schurPowerBasis_apply, vertexForm_schurPower, vertexForm_schurPower,
      vertex_rotate]
  have h' : ∀ lam : YoungDiagram, ∀ H J, vertexForm (K := K) (schurPower lam) H J =
      vertexForm H J (schurPower lam) := fun lam H J => by
    refine LinearMap.congr_fun (schurPowerBasis.ext (f₁ := (vertexForm (schurPower lam)).flip J)
      (f₂ := (vertexForm.flip J).flip (schurPower lam)) fun μ => ?_) H
    simpa using h lam μ J
  refine LinearMap.congr_fun (schurPowerBasis.ext (f₁ := (vertexForm.flip H).flip J)
    (f₂ := vertexForm H J) fun lam => ?_) G
  simpa using h' lam H J

/-- **The framed amplitude of three multisets of parts.** -/
def amplitude (f : Fin 3 → K) (A B C : Multiset ℕ) : LaurentSeries K :=
  vertexForm (framing (f 0) (powerProduct A)) (framing (f 1) (powerProduct B))
    (framing (f 2) (powerProduct C))

/-- The cyclic symmetry of the amplitude. -/
theorem amplitude_rotate (f : Fin 3 → K) (A B C : Multiset ℕ) :
    amplitude f A B C = amplitude ![f 1, f 2, f 0] B C A := by
  rw [amplitude, amplitude, vertexForm_rotate]
  rfl

/-- The amplitude as a sum over three diagrams. -/
theorem amplitude_eq_sum (f : Fin 3 → K) (A B C : Multiset ℕ) :
    amplitude f A B C = (schurPowerBasis.repr (powerProduct A)).sum fun lam a =>
      (schurPowerBasis.repr (powerProduct B)).sum fun μ b =>
        (schurPowerBasis.repr (powerProduct C)).sum fun ν c =>
          a * b * c * (halfPow ((lam.kappa : K) * f 0) * halfPow ((μ.kappa : K) * f 1) *
            halfPow ((ν.kappa : K) * f 2) * couplingExpansion (vertex lam μ ν)) := by
  rw [amplitude, trilinear_eq_sum schurPowerBasis vertexForm]
  simp only [schurPowerBasis_apply, framing_schurPower]
  refine Finsupp.sum_congr fun lam _ => Finsupp.sum_congr fun μ _ => Finsupp.sum_congr fun ν _ => ?_
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, vertexForm_schurPower]
  ring

/-- The form with the third argument a Schur function. -/
theorem vertexForm_eq_shiftedPairing (G H : MvPolynomial ℕ (LaurentSeries K)) (ν : YoungDiagram) :
    vertexForm G H (schurPower ν) =
      halfPow (ν.kappa : K) * specializePowerSum (pointValues ⊥) (schur ℚ ν.transpose) *
        shiftedPairing (pointValues ν) (pointValues ν.transpose) (signFlip (framing 1 G)) H := by
  refine trilinear_eq_mul schurPowerBasis vertexForm
    (shiftedPairing (pointValues ν) (pointValues ν.transpose))
    (signFlip.toLinearMap.comp (framing 1)) (fun lam μ => ?_) G H
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, schurPowerBasis_apply, schurPowerBasis_apply,
    vertexForm_schurPower, framing_schurPower, mul_one, map_smul, signFlip_schurPower, map_smul,
    LinearMap.smul_apply, smul_eq_mul, couplingExpansion_vertex]
  ring

/-- **The amplitude as a combination of scalar products between shifts**: the first leg enters with
the sign of transposition and the framing `-(1 + f 0)`. -/
theorem amplitude_eq_sum_shiftedPairing (f : Fin 3 → K) (A B C : Multiset ℕ) :
    amplitude f A B C = (schurPowerBasis.repr (framing (f 2) (powerProduct C))).sum fun ν c =>
      c * (halfPow (ν.kappa : K) * specializePowerSum (pointValues ⊥) (schur ℚ ν.transpose)) *
        (HahnSeries.C (legSign A) *
          shiftedPairing (pointValues ν) (pointValues ν.transpose)
            (framing (-(1 + f 0)) (powerProduct A)) (framing (f 1) (powerProduct B))) := by
  conv_lhs =>
    rw [amplitude, ← schurPowerBasis.linearCombination_repr (framing (f 2) (powerProduct C))]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, schurPowerBasis_apply,
    vertexForm_eq_shiftedPairing, framing_framing, signFlip_framing, signFlip_powerProduct,
    LinearMap.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun ν _ => ?_
  ring

end TopologicalVertex.Continuation
