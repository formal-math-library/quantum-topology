/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LinearAlgebra.EigenspaceProjector
import Canon.Lemmas.QuantumAffine.Lowering

/-!
# The shift of the modes of a current and its eigenspaces

The exchange with the Cartan modes at its own node makes the next mode of a lowering current a
linear function of the mode before it.  The part of the current in the generalised eigenspace of
`c` of this shift moves every eigenspace of a monomial by `A (i, c)⁻¹`.

## Main definitions

* `QuantumAffine.LoopAction.shiftMap`: the map taking a mode to the next one.
* `QuantumAffine.LoopAction.current`: the combination of nonnegative modes with the coefficients
  of a polynomial.
* `QuantumAffine.LoopAction.IsProjectorAt`: a polynomial acting as projection to an eigenspace of
  the shift.

## Main statements

* `QuantumAffine.LoopAction.current_mul_mem_lSpace`.
* `QuantumAffine.LoopAction.current_sub_current_mul_mem`.
* `QuantumAffine.LoopAction.xMinus_mem_range_current`.
-/

open Module Polynomial

namespace QuantumAffine

variable {K I V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- An element in a sum of pieces of independent subspaces which lies in the sum over `S` lies in
the sum of the pieces over `S`. -/
theorem mem_biSup_preimage {ι κ : Type*} {G : ι → Submodule K V} (hG : iSupIndep G)
    {W : κ → Submodule K V} (g : κ → ι) (hW : ∀ k, W k ≤ G (g k)) {S : Set ι} {v : V}
    (hv : v ∈ ⨆ k, W k) (hS : v ∈ ⨆ j ∈ S, G j) : v ∈ ⨆ k ∈ g ⁻¹' S, W k := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp
    (iSup_split W (fun k => g k ∈ S) ▸ hv :
      v ∈ (⨆ (k) (_ : g k ∈ S), W k) ⊔ ⨆ (k) (_ : g k ∉ S), W k)
  have ha' : a ∈ ⨆ j ∈ S, G j := (iSup₂_le fun k hk => (hW k).trans (le_biSup G hk) :
    (⨆ (k) (_ : g k ∈ S), W k) ≤ ⨆ j ∈ S, G j) ha
  have hb' : b ∈ ⨆ j ∈ Sᶜ, G j := (iSup₂_le fun k hk => (hW k).trans (le_biSup G hk) :
    (⨆ (k) (_ : g k ∉ S), W k) ≤ ⨆ j ∈ Sᶜ, G j) hb
  rw [Submodule.disjoint_def.mp (hG.disjoint_biSup_biSup disjoint_compl_right) b
    ((Submodule.add_mem_iff_right _ ha').mp hS) hb', add_zero]
  exact ha

namespace LoopAction

variable {C : I → I → ℤ} {d : I → ℕ} {q : Kˣ} (A : LoopAction C d q V)

variable (C d q) in
/-- The degree of a lowering current at its own node. -/
def ownDegree (i : I) : K :=
  ((q ^ (-((d i : ℤ) * C i i)) : Kˣ) : K)

/-- The degree at the own node is not a sign. -/
theorem ownDegree_mul_self_ne_one (hdiag : ∀ i, C i i = 2) (hd : ∀ i, 0 < d i)
    (hq : ¬ IsOfFinOrder q) (i : I) : ownDegree C d q i * ownDegree C d q i ≠ 1 := by
  intro he
  have h1 : (q ^ (-((d i : ℤ) * C i i)) * q ^ (-((d i : ℤ) * C i i)) : Kˣ) = q ^ (0 : ℤ) := by
    rw [zpow_zero]
    exact Units.ext he
  rw [← zpow_add] at h1
  have := injective_zpow_iff_not_isOfFinOrder.mpr hq h1
  rw [hdiag] at this
  have := hd i
  omega

/-- The linear map which takes each mode of the lowering current at `i` to the next one. -/
noncomputable def shiftMap (i : I) : End K (End K V) :=
  (1 - ownDegree C d q i * ownDegree C d q i)⁻¹ •
    (LinearMap.mulRight K (A.cartan (.inr (i, 0))) ∘ₗ
      (ownDegree C d q i • LinearMap.mulRight K (A.cartan (.inl (i, 1))) -
        LinearMap.mulLeft K (A.cartan (.inl (i, 1)))))

/-- The defining property of the shift. -/
theorem smul_shiftMap_mul {i : I} (ht : ownDegree C d q i * ownDegree C d q i ≠ 1)
    (Z : End K V) : (1 - ownDegree C d q i * ownDegree C d q i) •
      (A.shiftMap i Z * A.cartan (.inl (i, 0))) =
    ownDegree C d q i • (Z * A.cartan (.inl (i, 1))) - A.cartan (.inl (i, 1)) * Z := by
  have h : A.cartan (.inr (i, 0)) * A.cartan (.inl (i, 0)) = 1 := by
    rw [← (A.cartan_comm _ _).eq, A.cartan_zero_mul]
  simp only [shiftMap, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
    LinearMap.sub_apply, LinearMap.mulLeft_apply, smul_mul_assoc, smul_smul,
    mul_inv_cancel₀ (sub_ne_zero.mpr (Ne.symm ht)), one_smul, mul_assoc, h, mul_one]

/-- The shift takes each mode to the next one. -/
theorem shiftMap_xMinus {i : I} (ht : ownDegree C d q i * ownDegree C d q i ≠ 1) (n : ℤ) :
    A.shiftMap i (A.xMinus i n) = A.xMinus i (n + 1) := by
  set t := ownDegree C d q i with ht'
  have hp := (A.lowering_exchange i).plus i 0 n
  have hz := (A.lowering_exchange i).zero i (n + 1)
  simp only [zero_add, ← ownDegree.eq_def C d q i, ← ht'] at hp hz
  rw [hz] at hp
  have h : (1 - t * t) • (A.xMinus i (n + 1) * A.cartan (.inl (i, 0))) =
      t • (A.xMinus i n * A.cartan (.inl (i, 1))) - A.cartan (.inl (i, 1)) * A.xMinus i n := by
    rw [sub_smul, one_smul, ← smul_smul]
    linear_combination (norm := abel) hp
  rw [← A.smul_shiftMap_mul ht] at h
  have h' := congrArg (· * A.cartan (.inr (i, 0))) ((smul_right_injective _
    (sub_ne_zero.mpr (Ne.symm ht))) h)
  simpa only [mul_assoc, A.cartan_zero_mul, mul_one] using h'.symm

/-- The combination of the modes `x⁻ (i, n)`, `n ≥ 0`, with the coefficients of a polynomial. -/
noncomputable def current (i : I) : K[X] →ₗ[K] End K V :=
  LinearMap.applyₗ (A.xMinus i 0) ∘ₗ (aeval (A.shiftMap i)).toLinearMap

/-- The current of a product. -/
theorem current_mul (i : I) (p r : K[X]) :
    A.current i (p * r) = aeval (A.shiftMap i) p (A.current i r) := by
  simp [current]

/-- The current of a power is a mode. -/
theorem current_X_pow {i : I} (ht : ownDegree C d q i * ownDegree C d q i ≠ 1) (n : ℕ) :
    A.current i (X ^ n) = A.xMinus i n := by
  induction n with
  | zero => simp [current]
  | succ n ih =>
    rw [pow_succ', current_mul, ih, aeval_X, A.shiftMap_xMinus ht, Nat.cast_succ]

/-- The value of a current. -/
theorem current_apply {i : I} (ht : ownDegree C d q i * ownDegree C d q i ≠ 1) (p : K[X]) :
    A.current i p = p.sum fun n r => r • A.xMinus i n := by
  conv_lhs => rw [← p.sum_monomial_eq, Polynomial.sum_def, map_sum]
  exact Finset.sum_congr rfl fun n _ => by
    rw [← smul_X_eq_monomial, map_smul, A.current_X_pow ht]

/-- Every mode is a current. -/
theorem xMinus_mem_range_current [FiniteDimensional K V] {i : I}
    (ht : ownDegree C d q i * ownDegree C d q i ≠ 1) (n : ℤ) :
    A.xMinus i n ∈ LinearMap.range (A.current i) := by
  set L := A.shiftMap i
  set P := LinearMap.range (A.current i)
  set S := Submodule.span K (Set.range (A.xMinus i))
  have hPS : P ≤ S := by
    rintro _ ⟨p, rfl⟩
    rw [A.current_apply ht, Polynomial.sum_def]
    exact Submodule.sum_mem _ fun n _ => S.smul_mem _ (Submodule.subset_span ⟨n, rfl⟩)
  have hLS : ∀ Z ∈ S, L Z ∈ S := fun Z hZ => (Submodule.span_le.mpr (by
    rintro _ ⟨n, rfl⟩
    exact Submodule.subset_span ⟨n + 1, (A.shiftMap_xMinus ht n).symm⟩) : S ≤ S.comap L) hZ
  have hLP : ∀ Z ∈ P, L Z ∈ P := by
    rintro _ ⟨p, rfl⟩
    exact ⟨X * p, by rw [current_mul, aeval_X]⟩
  have hinj : ∀ Z ∈ S, ∀ Y ∈ S, L Z = L Y → Z = Y := by
    have h : Function.Injective (L.restrict hLS) := by
      refine LinearMap.injective_iff_surjective.mpr fun ⟨Z, hZ⟩ => ?_
      have : S ≤ S.map L := Submodule.span_le.mpr (by
        rintro _ ⟨n, rfl⟩
        exact ⟨A.xMinus i (n - 1), Submodule.subset_span ⟨_, rfl⟩,
          by rw [A.shiftMap_xMinus ht, sub_add_cancel]⟩)
      obtain ⟨Y, hY, hYZ⟩ := this hZ
      exact ⟨⟨Y, hY⟩, Subtype.ext hYZ⟩
    exact fun Z hZ Y hY he => congrArg Subtype.val (h (a₁ := ⟨Z, hZ⟩) (a₂ := ⟨Y, hY⟩)
      (Subtype.ext he))
  have hsurj : Function.Surjective (L.restrict hLP) :=
    LinearMap.injective_iff_surjective.mp fun a b h => Subtype.ext
      (hinj a (hPS a.2) b (hPS b.2) (congrArg Subtype.val h))
  induction n with
  | zero => exact ⟨1, by simp [current]⟩
  | succ n ih => exact A.shiftMap_xMinus ht n ▸ hLP _ ih
  | pred n ih =>
    obtain ⟨⟨Y, hY⟩, hYn⟩ := hsurj ⟨_, ih⟩
    have he : L Y = A.xMinus i (-(n : ℤ)) := congrArg Subtype.val hYn
    rwa [hinj _ (Submodule.subset_span ⟨-(n : ℤ) - 1, rfl⟩) Y (hPS hY)
      (by rw [he, A.shiftMap_xMinus ht, sub_add_cancel])]

/-- An element of the generalised eigenspace of `z` of the shift moves the generalised eigenspaces
of the first Cartan modes by an affine function of `z`. -/
theorem apply_mem_of_mem_shiftMap [FiniteDimensional K V] {i : I}
    (ht : ownDegree C d q i * ownDegree C d q i ≠ 1) {z a b : K} {Z : End K V}
    (hZ : Z ∈ (A.shiftMap i).maxGenEigenspace z) {u : V}
    (ha : u ∈ (A.cartan (.inl (i, 1))).maxGenEigenspace a)
    (hb : u ∈ (A.cartan (.inl (i, 0))).maxGenEigenspace b) :
    Z u ∈ (A.cartan (.inl (i, 1))).maxGenEigenspace
      (ownDegree C d q i * a - (1 - ownDegree C d q i * ownDegree C d q i) * z * b) := by
  set t := ownDegree C d q i with htdef
  set φ₁ := A.cartan (.inl (i, 1)) with hφ₁
  set φ₀ := A.cartan (.inl (i, 0)) with hφ₀
  set a' := t * a - (1 - t * t) * z * b
  obtain ⟨N, hN⟩ := (End.mem_maxGenEigenspace _ _ _).mp hZ
  obtain ⟨J, hJ⟩ := (End.mem_maxGenEigenspace _ _ _).mp ha
  obtain ⟨M, hM⟩ := (End.mem_maxGenEigenspace _ _ _).mp hb
  suffices H : ∀ (s N J M : ℕ) (Z : End K V) (u : V), N + J + M ≤ s →
      ((A.shiftMap i - z • 1) ^ N) Z = 0 → ((φ₁ - a • 1) ^ J) u = 0 →
      ((φ₀ - b • 1) ^ M) u = 0 → Z u ∈ φ₁.maxGenEigenspace a' from
    H _ N J M Z u le_rfl hN hJ hM
  intro s
  induction s with
  | zero =>
    intro N J M Z u h hN _ _
    obtain rfl : N = 0 := by omega
    rw [pow_zero, End.one_apply] at hN
    rw [hN]
    exact zero_mem _
  | succ s ih =>
    intro N J M Z u h hN hJ hM
    rcases N with - | N
    · rw [pow_zero, End.one_apply] at hN
      rw [hN]
      exact zero_mem _
    rcases J with - | J
    · rw [pow_zero, End.one_apply] at hJ
      rw [hJ, map_zero]
      exact zero_mem _
    rcases M with - | M
    · rw [pow_zero, End.one_apply] at hM
      rw [hM, map_zero]
      exact zero_mem _
    have hc : Commute (φ₀ - b • 1) (φ₁ - a • 1) :=
      ((A.cartan_comm _ _).sub_right ((Commute.one_right _).smul_right a)).sub_left
        ((Commute.one_left _).smul_left b)
    have e1 : Z ((φ₁ - a • 1) u) ∈ φ₁.maxGenEigenspace a' :=
      ih (N + 1) J (M + 1) Z _ (by omega) hN (by rwa [← Module.End.mul_apply, ← pow_succ])
        (by rw [← Module.End.mul_apply, (hc.pow_left _).eq, Module.End.mul_apply, hM, map_zero])
    have e2 : ((A.shiftMap i - z • 1) Z) (φ₀ u) ∈ φ₁.maxGenEigenspace a' := by
      refine ih N (J + 1) (M + 1) _ _ (by omega) (by rwa [← Module.End.mul_apply, ← pow_succ])
        ?_ ?_
      · rw [← Module.End.mul_apply, (((A.cartan_comm (.inl (i, 1)) (.inl (i, 0))).sub_left
          ((Commute.one_left _).smul_left a)).pow_left _).eq, Module.End.mul_apply, hJ, map_zero]
      · rw [← Module.End.mul_apply, (((Commute.refl φ₀).sub_left
          ((Commute.one_left _).smul_left b)).pow_left _).eq, Module.End.mul_apply, hM, map_zero]
    have e3 : Z ((φ₀ - b • 1) u) ∈ φ₁.maxGenEigenspace a' :=
      ih (N + 1) (J + 1) M Z _ (by omega) hN
        (by rw [← Module.End.mul_apply, (hc.symm.pow_left _).eq, Module.End.mul_apply, hJ,
          map_zero]) (by rwa [← Module.End.mul_apply, ← pow_succ])
    have hrel := LinearMap.congr_fun (A.smul_shiftMap_mul ht Z) u
    have key : (φ₁ - a' • 1) (Z u) ∈ φ₁.maxGenEigenspace a' := by
      have e : (φ₁ - a' • 1) (Z u) = t • Z ((φ₁ - a • 1) u) -
          (1 - t * t) • ((A.shiftMap i - z • 1) Z) (φ₀ u) -
          ((1 - t * t) * z) • Z ((φ₀ - b • 1) u) := by
        simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, ← htdef,
          ← hφ₁, ← hφ₀] at hrel
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
          map_smul, a']
        linear_combination (norm := module) hrel
      rw [e]
      exact sub_mem (sub_mem (Submodule.smul_mem _ _ e1) (Submodule.smul_mem _ _ e2))
        (Submodule.smul_mem _ _ e3)
    obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace _ _ _).mp key
    exact (End.mem_maxGenEigenspace _ _ _).mpr
      ⟨k + 1, by rwa [pow_succ, Module.End.mul_apply]⟩

/-- A polynomial which projects to the generalised eigenspace of `c` of the shift. -/
def IsProjectorAt (i : I) (c : K) (e : K[X]) : Prop :=
  ∀ Z, aeval (A.shiftMap i) e Z ∈ (A.shiftMap i).maxGenEigenspace c ∧
    Z - aeval (A.shiftMap i) e Z ∈ ⨆ z ∈ {z | z ≠ c}, (A.shiftMap i).maxGenEigenspace z

/-- Projectors exist among the multiples of a polynomial not vanishing at the point which are `1`
to a given order there. -/
theorem exists_isProjectorAt [IsAlgClosed K] [FiniteDimensional K V] (i : I) (c : K) {D : K[X]}
    (hD : D.eval c ≠ 0) (M : ℕ) :
    ∃ e, A.IsProjectorAt i c e ∧ D ∣ e ∧ (X - Polynomial.C c) ^ M ∣ e - 1 := by
  obtain ⟨N, Q, hQ, hproj⟩ := End.exists_projector_criterion (A.shiftMap i) c
  obtain ⟨e, hDe, hce⟩ := Polynomial.exists_dvd_and_dvd_sub_one (D := D * Q)
    (by rw [eval_mul]; exact mul_ne_zero hD hQ) (max M N)
  exact ⟨e, hproj e ((pow_dvd_pow _ (le_max_right M N)).trans hce)
    ((dvd_mul_left Q D).trans hDe), (dvd_mul_right D Q).trans hDe,
    (pow_dvd_pow _ (le_max_left M N)).trans hce⟩

/-- A projected current only depends on the polynomial to high order at the point. -/
theorem IsProjectorAt.current_mul_eq_zero [FiniteDimensional K V] {A : LoopAction C d q V} {i : I}
    {c : K} {e p : K[X]} (he : A.IsProjectorAt i c e)
    (hp : (X - Polynomial.C c) ^ finrank K (End K V) ∣ p) : A.current i (p * e) = 0 := by
  obtain ⟨r, rfl⟩ := hp
  rw [mul_assoc, current_mul]
  have h := (he (A.current i r)).1
  rw [End.maxGenEigenspace_eq_genEigenspace_finrank, End.mem_genEigenspace_nat,
    LinearMap.mem_ker] at h
  rw [mul_comm r, current_mul, map_pow, map_sub, aeval_X, aeval_C]
  exact h

variable [IsAlgClosed K] [FiniteDimensional K V] [Fintype I] [DecidableEq I]

omit [IsAlgClosed K] [FiniteDimensional K V] in
/-- The first two eigenvalues at `i` after removing a root exponent at `i`. -/
theorem monomialEigen_sub_rootExponent (hdiag : ∀ i, C i i = 2)
    (hoff : ∀ i j, i ≠ j → C i j ≤ 0) (r : I × Kˣ →₀ ℤ) (i : I) (c : Kˣ) :
    monomialEigen d q (r - rootExponent C d q i c) (.inl (i, 1)) =
      ownDegree C d q i * monomialEigen d q r (.inl (i, 1)) -
        (1 - ownDegree C d q i * ownDegree C d q i) * c * monomialEigen d q r (.inl (i, 0)) := by
  simp only [monomialEigen, Sum.elim_inl]
  rw [map_sub, monomialSeries_rootExponent hdiag hoff, toMul_sub, toMul_ofMul, div_eq_mul_inv,
    ← shiftSeries_inv, ← zpow_neg, Units.val_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  rw [show ((ownDegree C d q i : K)) = ((q ^ (-((d i : ℤ) * C i i)) : Kˣ) : K) from rfl]
  generalize q ^ (-((d i : ℤ) * C i i)) = T
  have hS : ((shiftSeries T c : (PowerSeries K)ˣ) : PowerSeries K) *
      (1 - PowerSeries.C ((c : K) * T) * PowerSeries.X) =
      PowerSeries.C (T : K) * (1 - PowerSeries.C ((c : K) * (T⁻¹ : Kˣ)) * PowerSeries.X) := by
    rw [← Units.val_mul, ← Units.val_mul, ← coe_linearUnit, ← coe_linearUnit, ← coe_constUnit,
      ← Units.val_mul, ← Units.val_mul, shiftSeries, inv_mul_cancel_right]
  rw [mul_sub, mul_one, ← mul_assoc, mul_comm _ (PowerSeries.C ((c : K) * T)), mul_assoc,
    mul_sub, mul_one] at hS
  have h0 := congrArg (PowerSeries.coeff 0) hS
  have h1 := congrArg (PowerSeries.coeff 1) hS
  simp only [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_mul_X,
    PowerSeries.coeff_zero_X, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_zero_C,
    mul_zero, sub_zero] at h0 h1
  rw [PowerSeries.coeff_C, if_neg one_ne_zero, h0, Units.val_inv_eq_inv_val,
    mul_left_comm, mul_inv_cancel₀ T.ne_zero, mul_one, zero_sub] at h1
  rw [h0]
  linear_combination (norm := (simp only [monomialEigen, Sum.elim_inl, zero_add]; ring))
    (monomialEigen d q r (.inl (i, 0))) * h1

/-- The values of a current on an eigenspace of a monomial. -/
theorem current_apply_mem_iSup (hdiag : ∀ i, C i i = 2) (hoff : ∀ i j, i ≠ j → C i j ≤ 0)
    (hd : ∀ i, 0 < d i) (hq : ¬ IsOfFinOrder q) {r : I × Kˣ →₀ ℤ} {i : I} (p : K[X]) {u : V}
    (hu : u ∈ A.lSpace (monomialEigen d q r)) :
    A.current i p u ∈
      ⨆ c : Kˣ, A.lSpace (monomialEigen d q (r - rootExponent C d q i c)) := by
  rw [A.current_apply (ownDegree_mul_self_ne_one hdiag hd hq i), Polynomial.sum_def,
    LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun n _ => ?_
  rw [LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ ?_
  classical
  obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp A.lSpace _).mp
    (A.iSup_lSpace.symm ▸ Submodule.mem_top : A.xMinus i n u ∈ ⨆ p, A.lSpace p)
  rw [← hsum]
  refine Submodule.sum_mem _ fun p' hp' => ?_
  have hne : A.xMinus i n u ∉ A.otherSpaces p' := by
    intro hmem
    have hrest : ∑ r ∈ f.support.erase p', f r ∈ A.otherSpaces p' :=
      Submodule.sum_mem _ fun r hr => le_biSup A.lSpace (Finset.ne_of_mem_erase hr) (hf r)
    rw [← hsum, Finsupp.sum, ← Finset.add_sum_erase _ _ hp'] at hmem
    exact Finsupp.mem_support_iff.mp hp' ((Submodule.disjoint_def.mp (A.iSupIndep_lSpace p')) _
      (hf p') ((Submodule.add_mem_iff_left _ hrest).mp hmem))
  obtain ⟨c, -, -, -, -, -, rfl⟩ := A.exists_rootExponent_of_component hdiag hoff hd hq i
    (A.lSpace (monomialEigen d q r)) le_rfl (A.mapsTo_lSpace _) ⟨n, u, hu, hne⟩
  exact le_iSup (fun c : Kˣ => A.lSpace (monomialEigen d q (r - rootExponent C d q i c))) c (hf _)

/-- The values of a combination of currents with a given eigenvalue set of the shift. -/
theorem current_apply_mem_biSup (hdiag : ∀ i, C i i = 2) (hoff : ∀ i j, i ≠ j → C i j ≤ 0)
    (hd : ∀ i, 0 < d i) (hq : ¬ IsOfFinOrder q) {r : I × Kˣ →₀ ℤ} {i : I} {p : K[X]} {S : Set K}
    (hp : A.current i p ∈ ⨆ z ∈ S, (A.shiftMap i).maxGenEigenspace z) {u : V}
    (hu : u ∈ A.lSpace (monomialEigen d q r)) :
    A.current i p u ∈ ⨆ c ∈ {c : Kˣ | (c : K) ∈ S},
      A.lSpace (monomialEigen d q (r - rootExponent C d q i c)) := by
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [map_zero]
    exact zero_mem _
  have ht := ownDegree_mul_self_ne_one hdiag hd hq i (C := C)
  set t := ownDegree C d q i with htdef
  let f : K → K := fun z => t * monomialEigen d q r (.inl (i, 1)) -
    (1 - t * t) * z * monomialEigen d q r (.inl (i, 0))
  have hmem : ∀ x, u ∈ (A.cartan x).maxGenEigenspace (monomialEigen d q r x) :=
    (Submodule.mem_iInf _).mp hu
  have hne : monomialEigen d q r (.inl (i, 0)) ≠ 0 := by
    intro h0
    have h := hmem (.inl (i, 0))
    rw [h0, End.mem_maxGenEigenspace] at h
    obtain ⟨k, hk⟩ := h
    rw [zero_smul, sub_zero] at hk
    refine hu0 ?_
    have hinj : Function.Injective (A.cartan (.inl (i, 0))) :=
      Function.LeftInverse.injective (g := A.cartan (.inr (i, 0))) fun w => by
        rw [← Module.End.mul_apply, ← (A.cartan_comm _ _).eq, A.cartan_zero_mul,
          Module.End.one_apply]
    exact (hinj.iterate k) (by rw [← Module.End.coe_pow, hk, map_zero])
  have hf : Function.Injective f := fun a b h => by
    simpa [f, sub_ne_zero.mpr (Ne.symm ht), hne] using h
  have h2 : A.current i p u ∈ ⨆ z ∈ f '' S, (A.cartan (.inl (i, 1))).maxGenEigenspace z := by
    refine (iSup₂_le fun z hz Z hZ => ?_ : (⨆ z ∈ S, (A.shiftMap i).maxGenEigenspace z) ≤
      (⨆ z ∈ f '' S, (A.cartan (.inl (i, 1))).maxGenEigenspace z).comap
        (LinearMap.applyₗ u)) hp
    exact le_biSup (fun z => (A.cartan (.inl (i, 1))).maxGenEigenspace z)
      (Set.mem_image_of_mem f hz) (A.apply_mem_of_mem_shiftMap ht hZ (hmem _) (hmem _))
  have hW : ∀ c : Kˣ, A.lSpace (monomialEigen d q (r - rootExponent C d q i c)) ≤
      (A.cartan (.inl (i, 1))).maxGenEigenspace (f c) := fun c v hv => by
    have h := (Submodule.mem_iInf _).mp hv (.inl (i, 1))
    rwa [monomialEigen_sub_rootExponent hdiag hoff] at h
  have h := mem_biSup_preimage
    (G := fun z => (A.cartan (.inl (i, 1))).maxGenEigenspace z)
    (A.cartan (.inl (i, 1))).independent_maxGenEigenspace (fun c : Kˣ => f c) hW
    (A.current_apply_mem_iSup hdiag hoff hd hq p hu) h2
  refine (iSup₂_le fun c hc => ?_ : (⨆ c ∈ (fun c : Kˣ => f c) ⁻¹' (f '' S),
    A.lSpace (monomialEigen d q (r - rootExponent C d q i c))) ≤ _) h
  have hc' : f c ∈ f '' S := hc
  exact le_biSup (fun c : Kˣ => A.lSpace (monomialEigen d q (r - rootExponent C d q i c)))
    (show c ∈ {c : Kˣ | (c : K) ∈ S} from hf.mem_set_image.mp hc')

/-- The part of a current at `c` moves an eigenspace by `A (i, c)⁻¹`. -/
theorem current_mul_mem_lSpace (hdiag : ∀ i, C i i = 2) (hoff : ∀ i j, i ≠ j → C i j ≤ 0)
    (hd : ∀ i, 0 < d i) (hq : ¬ IsOfFinOrder q) {r : I × Kˣ →₀ ℤ} {i : I} {c : Kˣ} {e : K[X]}
    (he : A.IsProjectorAt i c e) (p : K[X]) {u : V} (hu : u ∈ A.lSpace (monomialEigen d q r)) :
    A.current i (e * p) u ∈ A.lSpace (monomialEigen d q (r - rootExponent C d q i c)) := by
  have h := A.current_apply_mem_biSup hdiag hoff hd hq (S := {(c : K)}) (p := e * p) (by
    rw [current_mul, iSup_singleton]
    exact (he _).1) hu
  refine (iSup₂_le fun c' hc' => ?_ : (⨆ c' ∈ {c' : Kˣ | (c' : K) ∈ ({(c : K)} : Set K)},
    A.lSpace (monomialEigen d q (r - rootExponent C d q i c'))) ≤ _) h
  rw [Units.ext (hc' : (c' : K) = c)]

/-- The rest of a current moves an eigenspace by the other `A (i, c')⁻¹`. -/
theorem current_sub_current_mul_mem (hdiag : ∀ i, C i i = 2) (hoff : ∀ i j, i ≠ j → C i j ≤ 0)
    (hd : ∀ i, 0 < d i) (hq : ¬ IsOfFinOrder q) {r : I × Kˣ →₀ ℤ} {i : I} {c : Kˣ} {e : K[X]}
    (he : A.IsProjectorAt i c e) (p : K[X]) {u : V} (hu : u ∈ A.lSpace (monomialEigen d q r)) :
    A.current i p u - A.current i (e * p) u ∈ ⨆ c' ∈ {c' : Kˣ | c' ≠ c},
      A.lSpace (monomialEigen d q (r - rootExponent C d q i c')) := by
  rw [← LinearMap.sub_apply, ← map_sub]
  refine (iSup₂_le fun c' hc' => ?_ :
      (⨆ c' ∈ {c' : Kˣ | (c' : K) ∈ {z : K | z ≠ c}},
        A.lSpace (monomialEigen d q (r - rootExponent C d q i c'))) ≤ _)
    (A.current_apply_mem_biSup hdiag hoff hd hq
      (by rw [map_sub, current_mul]; exact (he _).2) hu)
  exact le_biSup (fun c' : Kˣ => A.lSpace (monomialEigen d q (r - rootExponent C d q i c')))
    (fun h => hc' (congrArg Units.val h) : c' ∈ {c' : Kˣ | c' ≠ c})

end LoopAction

end QuantumAffine
