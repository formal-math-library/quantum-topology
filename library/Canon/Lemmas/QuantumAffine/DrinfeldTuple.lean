/-
Existence and uniqueness of the Drinfeld tuple of a simple module.
-/
import Canon.Lemmas.QuantumAffine.Lowering
import Canon.Lemmas.QuantumAffine.ModuleMonomial
import Canon.Lemmas.QuantumAffine.HighestVectorMonomial
import Canon.Lemmas.QuantumAffine.QCharacter
import Canon.Lemmas.QuantumAffine.TypeOne
import Canon.QuantumGroup.QuantumAffineDrinfeldTuple

/-!
# The Drinfeld tuple of a simple module of type 1

A simple finite-dimensional type 1 module has one singular common eigenvector up to scalars, its
eigenvalue series at each node are those of one polynomial of constant term `1`, and two simple modules with
singular eigenvectors of equal series are isomorphic.

## Main statements

* `QuantumGroup.QuantumAffine.exists_hasDrinfeldTuple`: a Drinfeld tuple exists.
* `QuantumGroup.QuantumAffine.hasDrinfeldTuple_unique`: it is unique.
* `QuantumGroup.QuantumAffine.nonempty_linearEquiv_of_hasDrinfeldTuple`: it determines the module.
* `QuantumGroup.QuantumAffine.hasDrinfeldTuple_of_linearEquiv`: it is invariant under isomorphism.
-/

open Module Polynomial

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]

/-- Composing with a multiple of the variable scales a reversed polynomial. -/
theorem reverse_comp_C_mul_X {K : Type*} [Field K] {a : K} (ha : a ≠ 0) (R : K[X]) :
    (((R.comp (Polynomial.C a * X)).reverse : K[X]) : PowerSeries K) =
      PowerSeries.C (a ^ R.natDegree) * PowerSeries.rescale a⁻¹ (R.reverse : PowerSeries K) := by
  have hd : (R.comp (Polynomial.C a * X)).natDegree = R.natDegree := by
    rw [natDegree_comp, natDegree_C_mul_X _ ha, mul_one]
  ext n
  rw [coeff_coe, coeff_reverse, hd, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, coeff_coe,
    coeff_reverse, comp_C_mul_X_coeff]
  rcases le_or_gt n R.natDegree with hn | hn
  · rw [revAt_le hn, pow_sub₀ _ ha hn, inv_pow]
    ring
  · rw [revAt_eq_self_of_lt hn, coeff_eq_zero_of_natDegree_lt hn]
    ring

/-- The conditions of a highest ℓ-weight vector at a node, for the normalised polynomial. -/
theorem frPolynomial_series_iff (i : I) {R : ℂ[X]} (h0 : R.coeff 0 ≠ 0) (Ψ : PowerSeries ℂ) :
    let P := frPolynomial C q i (Polynomial.C (R.coeff 0)⁻¹ * R)
    let b : ℂ := (qPow C q i : ℂ)
    (P.coeff 0 = 1) ∧
    (Ψ * ((P.comp (Polynomial.C b * X) : ℂ[X]) : PowerSeries ℂ) =
        ((Polynomial.C (b ^ P.natDegree) *
          P.comp (Polynomial.C (((qPow C q i)⁻¹ : ℂˣ) : ℂ) * X) : ℂ[X]) : PowerSeries ℂ) ↔
      Ψ * (R : PowerSeries ℂ) = PowerSeries.C (b ^ R.natDegree) *
        PowerSeries.rescale (b ^ 2)⁻¹ (R : PowerSeries ℂ)) ∧
    (Ψ * (((P.comp (Polynomial.C b * X)).reverse : ℂ[X]) : PowerSeries ℂ) =
        ((Polynomial.C (b ^ P.natDegree) *
          (P.comp (Polynomial.C (((qPow C q i)⁻¹ : ℂˣ) : ℂ) * X)).reverse : ℂ[X]) :
            PowerSeries ℂ) ↔
      Ψ * (R.reflect R.natDegree : PowerSeries ℂ) = PowerSeries.C (b ^ R.natDegree)⁻¹ *
        PowerSeries.rescale (b ^ 2) (R.reflect R.natDegree : PowerSeries ℂ)) := by
  intro P b
  have hb : b ≠ 0 := (qPow C q i).ne_zero
  have hc : (PowerSeries.C (R.coeff 0)⁻¹ : PowerSeries ℂ) ≠ 0 := by simpa using h0
  have hd : P.natDegree = R.natDegree := by
    simp only [P, frPolynomial, mul_comp, C_comp]
    rw [natDegree_C_mul (inv_ne_zero h0), natDegree_comp, natDegree_C_mul_X _ (by simp), mul_one]
  have hu : P.comp (Polynomial.C b * X) = Polynomial.C (R.coeff 0)⁻¹ * R := by
    simp [P, b, frPolynomial, mul_comp, comp_assoc, ← mul_assoc, ← map_mul]
  have hv : P.comp (Polynomial.C (((qPow C q i)⁻¹ : ℂˣ) : ℂ) * X) =
      Polynomial.C (R.coeff 0)⁻¹ * R.comp (Polynomial.C (b ^ 2)⁻¹ * X) := by
    simp [P, b, frPolynomial, mul_comp, comp_assoc, ← mul_assoc, ← map_mul, sq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [P, frPolynomial, mul_comp, C_comp, coeff_C_mul, comp_C_mul_X_coeff, pow_zero,
      mul_one]
    exact inv_mul_cancel₀ h0
  · rw [hd, hu, hv, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_C, ← QuantumLoop.rescale_coe, mul_left_comm,
      mul_left_comm (PowerSeries.C (b ^ _)), mul_right_inj' hc]
  · rw [hd, hu, hv, reverse_mul_of_domain, reverse_mul_of_domain, reverse_C, Polynomial.coe_mul,
      Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_C,
      mul_left_comm, mul_left_comm (PowerSeries.C (b ^ _)), mul_right_inj' hc,
      reverse_comp_C_mul_X (inv_ne_zero (pow_ne_zero 2 hb)), inv_inv, ← mul_assoc, ← map_mul,
      inv_pow, ← pow_mul, show b ^ R.natDegree * (b ^ (2 * R.natDegree))⁻¹ = (b ^ R.natDegree)⁻¹ by
        rw [two_mul, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hb), one_mul],
      Polynomial.reverse]

variable [Fintype I]

/-- In a simple finite-dimensional type 1 module all singular common eigenvectors are
proportional. -/
theorem exists_smul_eq_of_singular [FiniteDimensional ℂ V] [IsSimpleModule (QuantumAffine C q) V]
    (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) (h1 : IsTypeOne C q V) {v w : V} (hv0 : v ≠ 0)
    (hv : ∀ i r, x C q 1 i r • v = 0) (hw : ∀ i r, x C q 1 i r • w = 0)
    {p : CartanIndex I → ℂ}
    (hp : ∀ y, (loopAction C q V h1.1 (qPow_sub_inv_ne_zero hq)).cartan y v = p y • v) :
    ∃ a : ℂ, w = a • v := by
  classical
  set A := loopAction C q V h1.1 (qPow_sub_inv_ne_zero hq)
  obtain ⟨m, -, rfl⟩ := exists_dominant_of_singular h1 hq (N := ⊥)
    ⟨fun _ _ => bot_le, fun _ _ => bot_le, fun _ => bot_le⟩ (by simpa using hv0)
    (by simpa using hv) (p := p) fun y => by simp [A, hp y]
  have hd : ∀ i, (q : ℂ) ^ C.d i - ((q : ℂ) ^ C.d i)⁻¹ ≠ 0 := fun i =>
    sub_inv_pow_ne_zero hq (C.d_pos i)
  have hs := isSimple_loopAction (V := V) h1.1 (qPow_sub_inv_ne_zero hq)
  have htop := A.iSup_layer_eq_top hd hp hv hv0 hs
  have hsplit : (⊤ : Submodule ℂ V) ≤
      Submodule.span ℂ {v} ⊔ ⨆ k, A.layer v (k + 1) := by
    refine htop ▸ iSup_le fun k => ?_
    rcases k with - | k
    · exact le_sup_left
    · exact (le_iSup (fun k => A.layer v (k + 1)) k).trans le_sup_right
  obtain ⟨a', ha', u, hu, rfl⟩ := Submodule.mem_sup.mp (hsplit (Submodule.mem_top (x := w)))
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp ha'
  refine ⟨a, ?_⟩
  have husing : u ∈ A.singularVectors := A.mem_singularVectors.mpr fun i n => by
    have h := hw i n
    rw [smul_add, smul_comm, hv i n, smul_zero, zero_add] at h
    exact h
  have h0 : u ∈ (⨆ k, A.layer v (k + 1)) ⊓ A.singularVectors := ⟨hu, husing⟩
  rw [A.iSup_layer_succ_inf_singularVectors C.cartan_diag C.cartan_nonpos C.d_pos hq
    hC.shortStrings hp hv0 hs, Submodule.mem_bot] at h0
  rw [h0, add_zero]

omit [Fintype I] in
/-- The eigenvalues of a highest ℓ-weight vector. -/
theorem exists_eigen_of_isHighestLWeightVector (hc : ∀ v : V, cHalf C q 1 • v = v)
    (hq : ∀ i, (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0) {P : I → ℂ[X]} {v : V}
    (hv : IsHighestLWeightVector C q V P v) :
    ∃ p : CartanIndex I → ℂ, ∀ y, (loopAction C q V hc hq).cartan y v = p y • v := by
  choose Ψ hΨ using fun i => (hv.2.2.2 i).2
  refine ⟨Sum.elim (fun y => PowerSeries.coeff y.2 (Ψ y.1 1))
    fun y => PowerSeries.coeff y.2 (Ψ y.1 (-1)), ?_⟩
  rintro (⟨i, n⟩ | ⟨i, n⟩)
  exacts [(hΨ i).1 1 n, (hΨ i).1 (-1) n]

/-- A simple finite-dimensional type 1 module has a Drinfeld tuple. -/
theorem exists_hasDrinfeldTuple [FiniteDimensional ℂ V] [IsSimpleModule (QuantumAffine C q) V]
    (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) (h1 : IsTypeOne C q V) :
    ∃ P : I → ℂ[X], HasDrinfeldTuple C q V P := by
  classical
  have : Nontrivial V := IsSimpleModule.nontrivial (QuantumAffine C q) V
  obtain ⟨μ, v, hv0, -, hx, hphi⟩ := exists_highest_weight_vector hC
    (fun n hn h => hq (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn, h⟩)) V h1
  choose z hz using hphi
  set hq' := qPow_sub_inv_ne_zero (C := C) hq
  set A := loopAction C q V h1.1 hq'
  let p : CartanIndex I → ℂ :=
    Sum.elim (fun y => z 1 y.1 y.2) fun y => z (-1) y.1 (-(y.2 : ℤ))
  have hp : ∀ y, A.cartan y v = p y • v := by
    rintro (⟨i, n⟩ | ⟨i, n⟩) <;> simp [A, p, loopAction, phiMode, hz]
  have key : ∀ i, ∃ R : ℂ[X], R.Monic ∧ R.coeff 0 ≠ 0 ∧
      PowerSeries.mk (fun n => p (.inl (i, n))) * (R : PowerSeries ℂ) =
        PowerSeries.C ((qPow C q i : ℂ) ^ R.natDegree) *
          PowerSeries.rescale ((qPow C q i : ℂ) ^ 2)⁻¹ (R : PowerSeries ℂ) ∧
      PowerSeries.mk (fun n => p (.inr (i, n))) * (R.reflect R.natDegree : PowerSeries ℂ) =
        PowerSeries.C ((qPow C q i : ℂ) ^ R.natDegree)⁻¹ *
          PowerSeries.rescale ((qPow C q i : ℂ) ^ 2) (R.reflect R.natDegree : PowerSeries ℂ) := by
    intro i
    obtain ⟨N, hN⟩ := exists_zpow_of_lSpace_ne_bot h1 hq'
      (LoopAction.lSpace_ne_bot_of_eigenvector hv0 hp) i
    have T := slTwoRelations_node (V := V) h1.1 hq' i
    obtain ⟨R, hR, -, hR0, hR1, hR2, -⟩ := QuantumLoop.exists_monic_drinfeld_of_relations
      (qPow C q i).ne_zero (qPow_pow_ne_one hq i) T.minus_zero_mul_plus_zero
      (phiMode_zero_mul 1 i) T.plus_zero_lowering T.natCast_smul_plus T.natCast_smul_minus
      T.imag_lowering T.lowering_exchange T.commutator hv0 (fun a => hx i a)
      (fun n => hp (.inl (i, n))) (fun n => hp (.inr (i, n))) hN
    exact ⟨R, hR, hR0, hR1, hR2⟩
  choose R hR hR0 hR1 hR2 using key
  refine ⟨fun i => Polynomial.C ((R i).coeff 0)⁻¹ * R i,
    fun i => by rw [coeff_C_mul, inv_mul_cancel₀ (hR0 i)], h1, v, ⟨hv0, h1.1 v, hx, fun i => ?_⟩,
    IsSimpleModule.span_singleton_eq_top _ hv0⟩
  refine ⟨(frPolynomial_series_iff (C := C) (q := q) i (hR0 i) 0).1,
    fun s => PowerSeries.mk fun n =>
      if s = 1 then p (.inl (i, n)) else p (.inr (i, n)), fun s n => ?_, ?_, ?_⟩
  · rcases Int.units_eq_one_or s with rfl | rfl
    · simpa [A, loopAction, phiMode] using hp (.inl (i, n))
    · simpa [A, loopAction, phiMode] using hp (.inr (i, n))
  · exact (frPolynomial_series_iff i (hR0 i) _).2.1.mpr (by simpa using hR1 i)
  · exact (frPolynomial_series_iff i (hR0 i) _).2.2.mpr (by simpa using hR2 i)

omit [Fintype I] in
/-- A polynomial of constant term `1` is the multiple of constant term `1` of a monic one. -/
theorem exists_monic_of_coeff_zero_eq_one {P : ℂ[X]} (h : P.coeff 0 = 1) :
    ∃ R : ℂ[X], R.Monic ∧ R.coeff 0 ≠ 0 ∧ P = Polynomial.C (R.coeff 0)⁻¹ * R := by
  have hP : P ≠ 0 := fun h' => by simp [h'] at h
  have hl : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
  refine ⟨P * Polynomial.C P.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv hP, ?_, ?_⟩
  · rw [coeff_mul_C, h, one_mul]
    exact inv_ne_zero hl
  · rw [coeff_mul_C, h, one_mul, inv_inv, mul_comm P, ← mul_assoc, ← Polynomial.C_mul,
      mul_inv_cancel₀ hl, Polynomial.C_1, one_mul]

/-- A simple finite-dimensional type 1 module has at most one Drinfeld tuple. -/
theorem hasDrinfeldTuple_unique [FiniteDimensional ℂ V] [IsSimpleModule (QuantumAffine C q) V]
    (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) (h1 : IsTypeOne C q V) {P Q : I → ℂ[X]}
    (hP : HasDrinfeldTuple C q V P) (hQ : HasDrinfeldTuple C q V Q) : P = Q := by
  obtain ⟨hPt, -, v, hv, -⟩ := hP
  obtain ⟨hQt, -, w, hw, -⟩ := hQ
  obtain ⟨p, hp⟩ := exists_eigen_of_isHighestLWeightVector h1.1 (qPow_sub_inv_ne_zero hq) hv
  obtain ⟨a, rfl⟩ := exists_smul_eq_of_singular hC hq h1 hv.1 hv.2.2.1 hw.2.2.1 hp
  have ha : a ≠ 0 := fun h => hw.1 (by rw [h, zero_smul])
  funext i
  obtain ⟨-, Ψ, hΨ, hΨ1, -⟩ := hv.2.2.2 i
  obtain ⟨-, Φ, hΦ, hΦ1, -⟩ := hw.2.2.2 i
  have he : Φ 1 = Ψ 1 := PowerSeries.ext fun n => smul_left_injective ℂ hw.1 <| by
    change _ • a • v = _ • a • v
    rw [← hΦ, smul_comm, hΨ, smul_comm]
  obtain ⟨R, hR, hR0, hRP⟩ := exists_monic_of_coeff_zero_eq_one (hPt i)
  obtain ⟨S, hS, hS0, hSQ⟩ := exists_monic_of_coeff_zero_eq_one (hQt i)
  simp only [hRP] at hΨ1
  simp only [hSQ] at hΦ1
  rw [(frPolynomial_series_iff i hR0 _).2.1] at hΨ1
  rw [he, (frPolynomial_series_iff i hS0 _).2.1] at hΦ1
  rw [hRP, hSQ, QuantumLoop.monic_drinfeld_unique (qPow C q i).ne_zero (qPow_pow_ne_one hq i) hR
    hS hR0 hS0 hΨ1 hΦ1]

omit [Fintype I] in
/-- The eigenvalue series of two highest ℓ-weight vectors with one tuple agree. -/
theorem series_eq_of_isHighestLWeightVector {W : Type*} [AddCommGroup W] [Module ℂ W]
    [Module (QuantumAffine C q) W] [IsScalarTower ℂ (QuantumAffine C q) W] {P : I → ℂ[X]}
    {v : V} {w : W} (hv : IsHighestLWeightVector C q V P v)
    (hw : IsHighestLWeightVector C q W P w) (s : ℤˣ) (i : I) (n : ℕ) :
    ∃ c : ℂ, phi C q s i ((s : ℤ) * n) • v = c • v ∧ phi C q s i ((s : ℤ) * n) • w = c • w := by
  obtain ⟨h0, Ψ, hΨ, hΨ1, hΨ2⟩ := hv.2.2.2 i
  obtain ⟨-, Φ, hΦ, hΦ1, hΦ2⟩ := hw.2.2.2 i
  have hne : ∀ c : ℂ, (P i).comp (Polynomial.C c * X) ≠ 0 := fun c h => by
    simpa [comp_C_mul_X_coeff, h0] using congrArg (Polynomial.coeff · 0) h
  have e : Φ s = Ψ s := by
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact mul_right_cancel₀ (by simpa using hne _) (hΦ1.trans hΨ1.symm)
    · exact mul_right_cancel₀ (by simpa using hne _) (hΦ2.trans hΨ2.symm)
  exact ⟨_, hΨ s n, by rw [hΦ, e]⟩

/-- Simple finite-dimensional type 1 modules with one Drinfeld tuple are isomorphic. -/
theorem nonempty_linearEquiv_of_hasDrinfeldTuple {W : Type*} [AddCommGroup W] [Module ℂ W]
    [Module (QuantumAffine C q) W] [IsScalarTower ℂ (QuantumAffine C q) W] [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ W] [IsSimpleModule (QuantumAffine C q) V]
    [IsSimpleModule (QuantumAffine C q) W] (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (h1 : IsTypeOne C q V) (h1' : IsTypeOne C q W) {P : I → ℂ[X]}
    (hV : HasDrinfeldTuple C q V P) (hW : HasDrinfeldTuple C q W P) :
    Nonempty (V ≃ₗ[QuantumAffine C q] W) := by
  classical
  obtain ⟨hPt, -, v, hv, -⟩ := hV
  obtain ⟨-, -, w, hw, -⟩ := hW
  set hq' := qPow_sub_inv_ne_zero (C := C) hq
  have hc : ∀ z : V × W, cHalf C q 1 • z = z := fun z => Prod.ext (h1.1 z.1) (h1'.1 z.2)
  set AV := loopAction C q V h1.1 hq'
  set A := loopAction C q (V × W) hc hq'
  obtain ⟨p, hp⟩ := exists_eigen_of_isHighestLWeightVector h1.1 hq' hv
  obtain ⟨m, -, rfl⟩ := exists_dominant_of_singular h1 hq (N := ⊥)
    ⟨fun _ _ => bot_le, fun _ _ => bot_le, fun _ => bot_le⟩ (by simpa using hv.1)
    (by simpa using hv.2.2.1) (p := p) fun y => by simp [hp y]
  have hpw : ∀ y, A.cartan y (v, w) = monomialEigen C.d q m y • (v, w) ∧
      A.cartan y (0, w) = monomialEigen C.d q m y • ((0, w) : V × W) := by
    intro y
    have key : ∀ (s : ℤˣ) (i : I) (n : ℕ), AV.cartan y v = phi C q s i ((s : ℤ) * n) • v →
        (∀ z, A.cartan y z = phi C q s i ((s : ℤ) * n) • z) →
        A.cartan y (v, w) = monomialEigen C.d q m y • (v, w) ∧
          A.cartan y (0, w) = monomialEigen C.d q m y • ((0, w) : V × W) := by
      intro s i n h1 h2
      obtain ⟨c, hcv, hcw⟩ := series_eq_of_isHighestLWeightVector hv hw s i n
      have he : c = monomialEigen C.d q m y :=
        smul_left_injective ℂ hv.1 (hcv.symm.trans (h1.symm.trans (hp y)))
      rw [h2, h2, ← he]
      exact ⟨Prod.ext hcv hcw, Prod.ext (by simp) hcw⟩
    rcases y with ⟨i, n⟩ | ⟨i, n⟩
    exacts [key 1 i n rfl fun _ => rfl, key (-1) i n rfl fun _ => rfl]
  have hd : ∀ i, (q : ℂ) ^ C.d i - ((q : ℂ) ^ C.d i)⁻¹ ≠ 0 := fun i =>
    sub_inv_pow_ne_zero hq (C.d_pos i)
  have hplus : ∀ i n, A.xPlus i n (v, w) = 0 := fun i n => Prod.ext (hv.2.2.1 i n) (hw.2.2.1 i n)
  set L := ⨆ k, A.layer (v, w) k
  have hsplit : L ≤ Submodule.span ℂ {(v, w)} ⊔ A.otherSpaces (monomialEigen C.d q m) := by
    refine iSup_le fun k => ?_
    rcases k with - | k
    · exact le_sup_left
    · exact (A.layer_succ_le_otherSpaces C.cartan_diag C.cartan_nonpos C.d_pos hq
        hC.shortStrings (fun y => (hpw y).1) k).trans le_sup_right
  have h0w : ((0, w) : V × W) ∉ L := by
    intro h
    obtain ⟨a', ha', b, hb, hab⟩ := Submodule.mem_sup.mp (hsplit h)
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp ha'
    have hmem : ∀ z : V × W, (∀ y, A.cartan y z = monomialEigen C.d q m y • z) →
        z ∈ A.lSpace (monomialEigen C.d q m) := fun z hz => (Submodule.mem_iInf _).mpr fun y =>
      End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.mpr (hz y))
    have hb' : b ∈ A.lSpace (monomialEigen C.d q m) := by
      rw [eq_sub_of_add_eq' hab]
      exact sub_mem (hmem _ fun y => (hpw y).2)
        (Submodule.smul_mem _ a (hmem _ fun y => (hpw y).1))
    rw [Submodule.disjoint_def.mp (A.iSupIndep_lSpace _) b hb' hb, add_zero, Prod.smul_mk,
      Prod.mk.injEq] at hab
    exact hw.1 (by rw [← hab.2, (smul_eq_zero.mp hab.1).resolve_right hv.1, zero_smul])
  have hstab : A.IsStable L :=
    ⟨fun i n z hz => (A.iSup_layer_stable hd (fun y => (hpw y).1) hplus i n
        (.inl (i, 0)) z hz).1,
      fun i n z hz => (A.iSup_layer_stable hd (fun y => (hpw y).1) hplus i n
        (.inl (i, 0)) z hz).2.1,
      fun y z hz => (A.iSup_layer_stable hd (fun y => (hpw y).1) hplus (y.elim Prod.fst Prod.fst) 0
        y z hz).2.2⟩
  let N : Submodule (QuantumAffine C q) (V × W) :=
    { carrier := L
      add_mem' := fun h h' => L.add_mem h h'
      zero_mem' := L.zero_mem
      smul_mem' := fun a z hz => smul_mem_of_isStable hc hq' hstab a z hz }
  have hvw : (v, w) ∈ L := le_iSup (A.layer (v, w)) 0 (Submodule.mem_span_singleton_self _)
  let f : N →ₗ[QuantumAffine C q] V := LinearMap.fst _ V W ∘ₗ N.subtype
  let g : N →ₗ[QuantumAffine C q] W := LinearMap.snd _ V W ∘ₗ N.subtype
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    by_contra hne
    have hz2 : (z : V × W).2 ≠ 0 := fun h => hne (Subtype.ext (Prod.ext hz h))
    have htop : Submodule.comap (LinearMap.inr (QuantumAffine C q) V W) N = ⊤ :=
      (eq_bot_or_eq_top _).resolve_left fun h => hz2 <| (Submodule.mem_bot (QuantumAffine C q)).mp
        (h ▸ (show ((0 : V), (z : V × W).2) ∈ N from
          (Prod.ext hz.symm rfl : ((0 : V), (z : V × W).2) = (z : V × W)) ▸ z.2))
    exact h0w (htop.symm ▸ Submodule.mem_top : w ∈ Submodule.comap (LinearMap.inr _ V W) N)
  have hfsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top]
    refine (eq_bot_or_eq_top _).resolve_left fun h => hv.1 ?_
    exact (Submodule.mem_bot (QuantumAffine C q)).mp (h ▸ LinearMap.mem_range_self f ⟨(v, w), hvw⟩)
  have hgsurj : Function.Surjective g := by
    rw [← LinearMap.range_eq_top]
    refine (eq_bot_or_eq_top _).resolve_left fun h => hw.1 ?_
    exact (Submodule.mem_bot (QuantumAffine C q)).mp (h ▸ LinearMap.mem_range_self g ⟨(v, w), hvw⟩)
  let φ := g ∘ₗ (LinearEquiv.ofBijective f ⟨hfinj, hfsurj⟩).symm.toLinearMap
  have hsur : Function.Surjective φ := hgsurj.comp (LinearEquiv.surjective _)
  refine ⟨LinearEquiv.ofBijective φ ⟨?_, hsur⟩⟩
  rw [← LinearMap.ker_eq_bot]
  refine (eq_bot_or_eq_top _).resolve_right fun h => ?_
  obtain ⟨z, hz⟩ := hsur w
  exact hw.1 (hz ▸ LinearMap.mem_ker.mp (h ▸ Submodule.mem_top))

omit [Fintype I] in
/-- Isomorphic modules have the same tuples. -/
theorem hasDrinfeldTuple_of_linearEquiv {W : Type*} [AddCommGroup W] [Module ℂ W]
    [Module (QuantumAffine C q) W] [IsScalarTower ℂ (QuantumAffine C q) W]
    (e : V ≃ₗ[QuantumAffine C q] W) {P : I → ℂ[X]} (hP : HasDrinfeldTuple C q V P) :
    HasDrinfeldTuple C q W P := by
  obtain ⟨hPt, h1, v, ⟨hv0, hc, hx, hv⟩, hspan⟩ := hP
  refine ⟨hPt, isTypeOne_of_surjective e.toLinearMap e.surjective h1, e v,
    ⟨fun h => hv0 (e.map_eq_zero_iff.mp h),
    by rw [← map_smul, hc], fun i r => by rw [← map_smul, hx, map_zero], fun i => ?_⟩, ?_⟩
  swap
  · rw [show ({e v} : Set W) = e.toLinearMap '' {v} from Set.image_singleton.symm,
      Submodule.span_image, hspan, Submodule.map_top, LinearEquiv.range]
  obtain ⟨h0, Ψ, hΨ, h⟩ := hv i
  exact ⟨h0, Ψ, fun s n => by
    rw [← map_smul, hΨ]
    exact (e.toLinearMap.restrictScalars ℂ).map_smul _ v, h⟩

end QuantumGroup.QuantumAffine
