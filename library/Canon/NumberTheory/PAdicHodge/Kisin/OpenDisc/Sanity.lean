import Canon.NumberTheory.PAdicHodge.Kisin.OpenDisc
import Mathlib.RingTheory.Bezout
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

noncomputable section

open Filter

namespace PowerSeries

variable {K₀ : Type*} [NormedField K₀] [IsUltrametricDist K₀]

/-- `1/(1 - u) = Σ uⁿ` converges on the open unit disc (not on the closed one). -/
theorem mk_one_mem_openUnitDiscAlgebra :
    PowerSeries.mk (fun _ => (1 : K₀)) ∈ openUnitDiscAlgebra K₀ := by
  intro r h0 h1
  rw [isRestricted_iff']
  simpa using tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1

/-- `Σ aⁿ uⁿ` with `|a| > 1` (radius of convergence `1/|a| < 1`) is not a function on `Δ`. -/
theorem mk_pow_not_mem_openUnitDiscAlgebra (a : K₀) (ha : 1 < ‖a‖) :
    PowerSeries.mk (fun n => a ^ n) ∉ openUnitDiscAlgebra K₀ := by
  intro h
  have ha0 : 0 < ‖a‖ := zero_lt_one.trans ha
  obtain ⟨r, hr1, hr2⟩ := exists_between (inv_lt_one_of_one_lt₀ ha)
  have h0 : 0 < r := (inv_pos.2 ha0).trans hr1
  have hlt : 1 < ‖a‖ * r := by
    have := mul_lt_mul_of_pos_left hr1 ha0
    rwa [mul_inv_cancel₀ ha0.ne'] at this
  have ht := (isRestricted_iff' r _).1 (h r h0 hr2)
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
  simp only [coeff_mk, norm_pow, ← mul_pow] at hn
  exact absurd hn (not_lt.2 (one_le_pow₀ hlt.le))

/-- `𝒪` is a domain (the domain part of the statement that `𝒪` is a Bézout domain). -/
theorem openUnitDiscAlgebra_isDomain : IsDomain (openUnitDiscAlgebra K₀) := inferInstance

/-- Degenerate case: for a trivially normed `K₀` (`‖a‖ = 1` for `a ≠ 0`), `𝒪 = K₀[[u]]`. -/
theorem openUnitDiscAlgebra_eq_top_of_norm_eq_one (h : ∀ a : K₀, a ≠ 0 → ‖a‖ = 1) :
    openUnitDiscAlgebra K₀ = ⊤ := by
  refine eq_top_iff.2 fun f _ r h0 h1 => ?_
  rw [isRestricted_iff']
  refine squeeze_zero (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg h0.le _)) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1)
  refine mul_le_of_le_one_left (pow_nonneg h0.le _) ?_
  by_cases hc : coeff n f = 0
  · simp [hc]
  · exact (h _ hc).le

/-- `𝒪` is a Bézout ring in the degenerate case of a trivially normed `K₀`, where
`𝒪 = K₀[[u]]` is a discrete valuation ring. -/
theorem isBezout_openUnitDiscAlgebra_of_norm_eq_one (h : ∀ a : K₀, a ≠ 0 → ‖a‖ = 1) :
    IsBezout (openUnitDiscAlgebra K₀) :=
  let e : K₀⟦X⟧ ≃+* openUnitDiscAlgebra K₀ :=
    (Subalgebra.topEquiv.symm.trans
      (Subalgebra.equivOfEq _ _ (openUnitDiscAlgebra_eq_top_of_norm_eq_one h).symm)).toRingEquiv
  Function.Surjective.isBezout (e : K₀⟦X⟧ →+* openUnitDiscAlgebra K₀) e.surjective

namespace openUnitDiscAlgebra

variable (K₀) in
/-- The topology `frechetTopology K₀` is the one induced by the Gauss norms. -/
theorem withSeminorms_frechetTopology :
    WithSeminorms (topology := frechetTopology K₀) (gaussSeminormFamily K₀) :=
  WithSeminorms.mk (topology := frechetTopology K₀) rfl

variable (K₀) in
/-- `‖u‖_r = r`: the coordinate has supremum `r` on `Δ_r`. -/
theorem gaussSeminorm_coordinate (r : Set.Ioo (0 : ℝ) 1) :
    gaussSeminorm K₀ r (coordinate K₀) = r := by
  change gaussNorm (‖·‖) r (X : K₀⟦X⟧) = r
  rw [gaussNorm_eq]
  refine le_antisymm (ciSup_le fun i => ?_) ?_
  · rw [coeff_X]
    split_ifs with h
    · simp [h]
    · simpa using r.2.1.le
  · refine le_trans ?_ (le_ciSup (f := fun i => ‖coeff i (X : K₀⟦X⟧)‖ * (r : ℝ) ^ i) ?_ 1)
    · simp
    · refine ⟨r, ?_⟩
      rintro _ ⟨i, rfl⟩
      dsimp only
      rw [coeff_X]
      split_ifs with h
      · simp [h]
      · simpa using r.2.1.le

variable (K₀) in
/-- The family is indexed by the radius: its member at `r` gives `‖u‖_r = r`. -/
theorem gaussSeminormFamily_coordinate (r : Set.Ioo (0 : ℝ) 1) :
    gaussSeminormFamily K₀ r (coordinate K₀) = r :=
  gaussSeminorm_coordinate K₀ r

variable (K₀) in
/-- Each `‖·‖_r` is a norm on `𝒪` (so the Fréchet topology is Hausdorff). -/
theorem gaussSeminorm_eq_zero_iff (r : Set.Ioo (0 : ℝ) 1) (f : openUnitDiscAlgebra K₀) :
    gaussSeminorm K₀ r f = 0 ↔ f = 0 := by
  change gaussNorm (‖·‖) r (f : K₀⟦X⟧) = 0 ↔ f = 0
  rw [gaussNorm_eq_zero_iff (fun a : K₀ => ‖a‖) (r : ℝ) (f : K₀⟦X⟧) norm_zero
    (fun _ => norm_nonneg _) (fun _ => norm_eq_zero.1) r.2.1
    ((isRestricted_iff' _ _).1 (f.2 r r.2.1 r.2.2)).bddAbove_range]
  exact ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩

variable (σ : K₀ →+* K₀) (hσ : ∀ a, ‖σ a‖ = ‖a‖) (p : ℕ) [Fact p.Prime]

/-- `φ_𝒪(u) = u^p`. -/
theorem frobenius_coordinate :
    frobenius σ hσ p (coordinate K₀) = coordinate K₀ ^ p := by
  apply Subtype.ext
  change expand p (Fact.out : p.Prime).ne_zero (map σ (X : K₀⟦X⟧)) = (X : K₀⟦X⟧) ^ p
  simp

/-- `φ_𝒪` acts on constants by `σ`: `φ_𝒪(a) = σ(a)`. -/
theorem frobenius_algebraMap (a : K₀) :
    frobenius σ hσ p (algebraMap K₀ _ a) = algebraMap K₀ _ (σ a) := by
  apply Subtype.ext
  change expand p (Fact.out : p.Prime).ne_zero (map σ (algebraMap K₀ K₀⟦X⟧ a)) =
    algebraMap K₀ K₀⟦X⟧ (σ a)
  simp [expand_C]

/-- `φ_W(u) = u`: the coefficientwise Frobenius does not move the coordinate. -/
theorem coeffFrobenius_coordinate : coeffFrobenius σ hσ (coordinate K₀) = coordinate K₀ := by
  apply Subtype.ext
  change map σ (X : K₀⟦X⟧) = X
  simp

/-- `φ_W` acts on constants by `σ`: `φ_W(a) = σ(a)`. -/
theorem coeffFrobenius_algebraMap (a : K₀) :
    coeffFrobenius σ hσ (algebraMap K₀ _ a) = algebraMap K₀ _ (σ a) := by
  apply Subtype.ext
  change map σ (algebraMap K₀ K₀⟦X⟧ a) = algebraMap K₀ K₀⟦X⟧ (σ a)
  simp

variable (K₀) in
/-- At the origin (`P = u`), `𝔪_x` is the ideal of functions vanishing at `0`. -/
theorem mem_idealOfPoint_X_iff (f : openUnitDiscAlgebra K₀) :
    f ∈ idealOfPoint K₀ Polynomial.X ↔ constantCoeff (f : K₀⟦X⟧) = 0 := by
  rw [idealOfPoint, Polynomial.aeval_X, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨g, rfl⟩
    simp [coordinate]
  · intro h
    have hg : PowerSeries.mk (fun n => coeff (n + 1) (f : K₀⟦X⟧)) ∈ openUnitDiscAlgebra K₀ := by
      intro r h0 h1
      have ht := ((isRestricted_iff' r _).1 (f.2 r h0 h1)).comp (tendsto_add_atTop_nat 1)
      have := ht.mul_const r⁻¹
      rw [zero_mul] at this
      rw [isRestricted_iff']
      refine Tendsto.congr (fun n => ?_) this
      change ‖coeff (n + 1) (f : K₀⟦X⟧)‖ * r ^ (n + 1) * r⁻¹ =
        ‖coeff n (PowerSeries.mk fun n => coeff (n + 1) (f : K₀⟦X⟧))‖ * r ^ n
      rw [coeff_mk, pow_succ, mul_assoc, mul_assoc, mul_inv_cancel₀ h0.ne', mul_one]
    refine ⟨⟨_, hg⟩, Subtype.ext ?_⟩
    have e := eq_X_mul_shift_add_const (f : K₀⟦X⟧)
    rw [h, map_zero, add_zero] at e
    exact e

variable (K₀) in
/-- In the complete local ring at the origin the coordinate `u` is not zero (it is zero in the
residue field `𝒪/𝔪_x`, not in `𝒪^∧_{Δ,x}`). -/
theorem algebraMap_coordinate_ne_zero :
    algebraMap (openUnitDiscAlgebra K₀) (completedLocalRing K₀ Polynomial.X)
      (coordinate K₀) ≠ 0 := by
  intro h
  have h2 := congrArg (AdicCompletion.evalₐ (idealOfPoint K₀ Polynomial.X) 2) h
  rw [AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of, map_zero,
    Ideal.Quotient.eq_zero_iff_mem, idealOfPoint, Polynomial.aeval_X, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at h2
  obtain ⟨g, hg⟩ := h2
  have := congrArg (fun x : openUnitDiscAlgebra K₀ => coeff 1 (x : K₀⟦X⟧)) hg
  simp [coordinate, coeff_X_pow_mul'] at this

variable (K₀) in
/-- The complete local ring of `Δ` at the origin is not the zero ring. -/
theorem completedLocalRing_X_nontrivial : Nontrivial (completedLocalRing K₀ Polynomial.X) :=
  nontrivial_of_ne _ _ (algebraMap_coordinate_ne_zero K₀)

end openUnitDiscAlgebra

end PowerSeries

namespace Polynomial

variable {K₀ : Type*} [NormedField K₀] [IsUltrametricDist K₀]

/-- `u - a` with `|a| < 1` is a point of `Δ` (the rational point `a`; `a = 0` is the origin). -/
theorem X_sub_C_mem_openUnitDisc {a : K₀} (ha : ‖a‖ < 1) : X - C a ∈ openUnitDisc K₀ := by
  refine ⟨monic_X_sub_C a, irreducible_X_sub_C a, fun i hi => ?_⟩
  rw [natDegree_X_sub_C] at hi
  obtain rfl : i = 0 := by omega
  simpa using ha

/-- `u - 1` is not a point of the open disc: `1` lies on the boundary `|x| = 1`. -/
theorem X_sub_one_not_mem_openUnitDisc : (X - C 1 : K₀[X]) ∉ openUnitDisc K₀ := by
  rintro ⟨-, -, h⟩
  have := h 0 (by rw [natDegree_X_sub_C]; exact one_pos)
  simp at this

/-- `u²` is not a point (it is the divisor `2·[0]`, not irreducible). -/
theorem X_sq_not_mem_openUnitDisc : (X ^ 2 : K₀[X]) ∉ openUnitDisc K₀ := by
  rintro ⟨-, h, -⟩
  exact not_irreducible_pow (by norm_num) h

end Polynomial

namespace MvPolynomial

/-- The alias `IsBezout` is not vacuous: in `K[X₀, X₁]` the ideal `(X₀, X₁)` is not principal
(a Noetherian Bezout domain is a PID, and `R[X]` a PID forces `R = K[X₀]` to be a field). -/
theorem not_isBezout_fin_two (K : Type*) [Field K] : ¬ IsBezout (MvPolynomial (Fin 2) K) := by
  intro hB
  have : IsPrincipalIdealRing (MvPolynomial (Fin 2) K) := inferInstance
  let e : MvPolynomial (Fin 2) K ≃+* Polynomial (MvPolynomial (Fin 1) K) :=
    (finSuccEquiv K 1).toRingEquiv
  have : IsPrincipalIdealRing (Polynomial (MvPolynomial (Fin 1) K)) :=
    IsPrincipalIdealRing.of_surjective e.toRingHom e.surjective
  have hF : IsField (MvPolynomial (Fin 1) K) := Ideal.IsField.of_isPrincipalIdealRing_polynomial
  exact Polynomial.not_isField (MvPolynomial (Fin 0) K)
    (((finSuccEquiv K 0).toRingEquiv.symm.toMulEquiv).isField hF)

end MvPolynomial

namespace PAdicFieldData

open IsLocalRing Polynomial

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (D : PAdicFieldData p O)

/-- `E(π) = 0`. -/
theorem eval₂_eisensteinPolynomial (π : O) : (D.eisensteinPolynomial π).eval₂ D.witt π = 0 := by
  let _ := D.witt.toAlgebra
  have := minpoly.aeval (WittVector p (ResidueField O)) π
  rwa [aeval_def] at this

/-- Unramified case: for `π = w ∈ W(k)` (e.g. `K = K_0`, `π = p`), `E = u - w`. -/
theorem eisensteinPolynomial_witt (w : WittVector p (ResidueField O))
    (hD : Function.Injective D.witt) : D.eisensteinPolynomial (D.witt w) = X - C w := by
  let _ := D.witt.toAlgebra
  exact minpoly.eq_X_sub_C_of_algebraMap_inj (A := WittVector p (ResidueField O)) (B := O) w hD

variable (π : O) (K₀ : Type*) [Field K₀] [Algebra (WittVector p (ResidueField O)) K₀]

/-- `x_0` is the point `π` itself: its polynomial is `E`. -/
theorem eisensteinPoint_zero :
    D.eisensteinPoint π K₀ 0 = (D.eisensteinPolynomial π).map (algebraMap _ K₀) := by
  simp [eisensteinPoint]

/-- `x_{n+1}` is obtained from `x_n` by `u ↦ u^p`: `π_{n+1}^p = π_n`. -/
theorem eisensteinPoint_succ (n : ℕ) :
    D.eisensteinPoint π K₀ (n + 1) = expand K₀ p (D.eisensteinPoint π K₀ n) := by
  rw [eisensteinPoint, eisensteinPoint, pow_succ', expand_mul]

/-- Unramified case: for `π = w ∈ W(k)`, `x_n` is `u^{p^n} - w`. -/
theorem eisensteinPoint_witt (w : WittVector p (ResidueField O))
    (hD : Function.Injective D.witt) (n : ℕ) :
    D.eisensteinPoint (D.witt w) K₀ n = X ^ p ^ n - C (algebraMap _ K₀ w) := by
  rw [eisensteinPoint, eisensteinPolynomial_witt D w hD]
  simp

end PAdicFieldData
