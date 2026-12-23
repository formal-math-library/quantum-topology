import Canon.Other.Proofs.KnotPolynomial.ColoredJonesFunction
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomic
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.Growth
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.AdjoinRoot

/-!
# Small q-growth gives q-holonomicity

A function with values in `ℤ[q^(±1/D)]` whose image in a field, such as `ℚ(A)` with `A = q^(1/D)`,
is the restriction to natural numbers of a function of small growth is q-holonomic: as many points
as the growth space has dimensions separate its functions, so the operators modulo the recursion
ideal embed in the functions on these points.
-/

noncomputable section

open LaurentPolynomial Module

namespace Canon.QHolonomicity

/-- Laurent polynomials in `A` embed in the rational functions in `A`. -/
theorem intLaurentToRatFunc_injective : Function.Injective intLaurentToRatFunc := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  obtain ⟨m, f, hf⟩ := p.exists_T_pow
  have h : intLaurentToRatFunc (Polynomial.toLaurent f) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (f.map (Int.castRingHom ℚ)) := by
    clear hf
    rw [intLaurentToRatFunc, LaurentPolynomial.eval₂_toLaurent]
    induction f using Polynomial.induction_on' with
    | add p q hp hq => simp only [Polynomial.eval₂_add, hp, hq, Polynomial.map_add, map_add]
    | monomial n c =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      simp
  rw [hf, map_mul, hp, zero_mul, eq_comm,
    map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ),
    Polynomial.map_eq_zero_iff (RingHom.injective_int _)] at h
  rw [h, map_zero, eq_comm] at hf
  exact (mul_eq_zero.1 hf).resolve_right (isUnit_T _).ne_zero

/-- The bracket variable as a unit of `ℚ(A)`. -/
def bracketUnit : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero

theorem intLaurentToRatFunc_T (k : ℤ) :
    intLaurentToRatFunc (T k) = ((bracketUnit ^ k : (RatFunc ℚ)ˣ) : RatFunc ℚ) :=
  eval₂_T (Int.castRingHom (RatFunc ℚ)) bracketUnit k

/-- The bracket variable is no root of unity. -/
theorem bracketUnit_zpow_eq_one {k : ℤ} (h : bracketUnit ^ k = 1) : k = 0 := by
  have h1 : (T k : ℤ[T;T⁻¹]) = T 0 := intLaurentToRatFunc_injective
    ((intLaurentToRatFunc_T k).trans (by rw [h, T_zero, map_one, Units.val_one]))
  by_contra hk
  have h2 := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff k) h1
  simp only [T_apply, if_neg (Ne.symm hk)] at h2
  exact one_ne_zero h2

/-- As many points as dimensions separate the functions of a finite-dimensional space. -/
theorem exists_separating_finset {K X : Type*} [Field K] (W : Submodule K (X → K))
    [FiniteDimensional K W] :
    ∃ s : Finset X, s.card ≤ finrank K W ∧ ∀ w ∈ W, (∀ x ∈ s, w x = 0) → w = 0 := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, finrank K W = d := ⟨_, rfl⟩
  rw [hd]
  induction d using Nat.strong_induction_on generalizing W with
  | _ d ih =>
    by_cases hW : ∃ w ∈ W, w ≠ 0
    · obtain ⟨w, hw, hw0⟩ := hW
      obtain ⟨x, hx⟩ := Function.ne_iff.1 hw0
      let W' := W ⊓ LinearMap.ker (LinearMap.proj (φ := fun _ : X => K) x)
      have hlt : finrank K W' < finrank K W :=
        Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun h => hx
          (show LinearMap.proj (φ := fun _ : X => K) x w = 0 from
            LinearMap.mem_ker.1 (show w ∈ W' by rw [h]; exact hw).2))
      have : FiniteDimensional K W' := Submodule.finiteDimensional_of_le inf_le_left
      obtain ⟨s, hs, h⟩ := ih _ (hd ▸ hlt) W' rfl
      refine ⟨insert x s, (Finset.card_insert_le _ _).trans (by omega), fun v hv hv0 => ?_⟩
      exact h v ⟨hv, LinearMap.mem_ker.2 (hv0 x (Finset.mem_insert_self _ _))⟩
        fun y hy => hv0 y (Finset.mem_insert_of_mem hy)
    · push Not at hW
      exact ⟨∅, Nat.zero_le _, fun w hw _ => hW w hw⟩

theorem rootRelation_monic (D : ℕ+) : (rootRelation D).Monic :=
  Polynomial.monic_X_pow_sub_C _ D.ne_zero

instance (D : ℕ+) : Module.Free ℤ[T;T⁻¹] (RootLaurent D) :=
  .of_basis (AdjoinRoot.powerBasis' (rootRelation_monic D)).basis

instance (D : ℕ+) : Module.Finite ℤ[T;T⁻¹] (RootLaurent D) :=
  Module.Finite.of_basis (AdjoinRoot.powerBasis' (rootRelation_monic D)).basis

theorem finrank_rootLaurent (D : ℕ+) : finrank ℤ[T;T⁻¹] (RootLaurent D) = (D : ℕ) := by
  have h : finrank ℤ[T;T⁻¹] (AdjoinRoot (rootRelation D)) = (D : ℕ) :=
    (AdjoinRoot.powerBasis' (rootRelation_monic D)).finrank.trans
      (by rw [AdjoinRoot.powerBasis'_dim, rootRelation, Polynomial.natDegree_X_pow_sub_C])
  exact h

variable {D : ℕ+}

variable (D) in
/-- The embedding of `ℤ[q^(±1/D)]` in `ℚ(A)`. -/
def rootToRatFunc : RootLaurent D →+* RatFunc ℚ :=
  intLaurentToRatFunc.comp (RootLaurent.of D).symm.toRingHom

theorem rootToRatFunc_apply (x : RootLaurent D) :
    rootToRatFunc D x = intLaurentToRatFunc ((RootLaurent.of D).symm x) := rfl

theorem rootToRatFunc_injective : Function.Injective (rootToRatFunc D) :=
  intLaurentToRatFunc_injective.comp (RootLaurent.of D).symm.injective

theorem rootToRatFunc_algebraMap_T :
    rootToRatFunc D (algebraMap ℤ[T;T⁻¹] (RootLaurent D) (T 1)) =
      ((bracketUnit ^ (D : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
  rw [← RootLaurent.root_pow, ← RootLaurent.of_variable, ← map_pow, T_pow, mul_one,
    rootToRatFunc_apply, RingEquiv.symm_apply_apply, intLaurentToRatFunc_T]

/-- A function into `ℤ[q^(±1/D)]` whose image in a field is the restriction of a function of
small growth in a unit of which a power is `q` is q-holonomic. -/
theorem isQHolonomic_of_isQBounded {p : ℕ} {J : (Fin p → ℕ) → RootLaurent D}
    {K : Type*} [Field K] {φ : RootLaurent D →+* K} (hφ : Function.Injective φ)
    {g : (Fin p → ℤ) → K} {t : Kˣ} (hg : IsQBounded t g) {k : ℤ}
    (hk : φ (algebraMap ℤ[T;T⁻¹] (RootLaurent D) (T 1)) = ((t ^ k : Kˣ) : K))
    (h : ∀ n : Fin p → ℕ, φ (J n) = g fun i => (n i : ℤ)) :
    IsQHolonomic J := by
  classical
  obtain ⟨C, hC⟩ := hg
  refine ⟨(D : ℕ) * C * (k.natAbs + 2) ^ p, fun m => ?_⟩
  let R := ℤ[T;T⁻¹]
  let Ψ : QWeylAlgebra R laurentVariable p →ₗ[R] (Fin p → ℕ) → RootLaurent D :=
    { toFun := fun P => QWeylAlgebra.act laurentVariable P J
      map_add' := fun P P' => by rw [map_add, LinearMap.add_apply]
      map_smul' := fun c P => by
        induction P using SkewMonoidAlgebra.induction_on with
        | zero => simp
        | single g x =>
          ext n
          have e : ∀ y, (SkewMonoidAlgebra.single g y : QWeylAlgebra R laurentVariable p) =
              QWeylAlgebra.term laurentVariable y g.exp := fun y => by
            rw [QWeylAlgebra.term, QShift.of_exp]
          rw [SkewMonoidAlgebra.smul_single, e, e, QWeylAlgebra.act_term, RingHom.id_apply,
            Pi.smul_apply, QWeylAlgebra.act_term, MvPolynomial.smul_eval, mul_smul]
        | add x y hx hy =>
          simp only [smul_add, map_add, LinearMap.add_apply, hx, hy, RingHom.id_apply] }
  let I := (recursionIdeal laurentVariable J).restrictScalars R
  have hker : I = LinearMap.ker Ψ := rfl
  let Φ : ((Fin p → ℤ) → K) →ₗ[K] (Fin p → ℕ) → K :=
    LinearMap.funLeft _ _ fun n i => (n i : ℤ)
  let W := (growthSpace t g ((k.natAbs + 1) * (m + 1))).map Φ
  obtain ⟨s, hs, hsep⟩ := exists_separating_finset W
  have hmem : ∀ P ∈ QWeylAlgebra.filtration laurentVariable p m,
      (fun n => φ (Ψ P n)) ∈ W := by
    intro P hP
    induction hP using Submodule.span_induction with
    | mem P hP =>
      obtain ⟨a, b, hab, rfl⟩ := hP
      refine ⟨qShift t (fun i => k * (a i : ℤ)) (fun i => (b i : ℤ)) g, qShift_mem
        (mem_box.2 fun i => ?_) (mem_box.2 fun i => ?_), funext fun n => ?_⟩
      · have h1 : a i ≤ m := (Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)).trans (le_trans (Nat.le_add_right _ _) hab)
        rw [abs_mul, Int.abs_eq_natAbs, abs_of_nonneg (Int.natCast_nonneg _)]
        exact_mod_cast Nat.mul_le_mul (Nat.le_succ _) (h1.trans (Nat.le_succ _))
      · have h1 : b i ≤ m := (Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)).trans (le_trans (Nat.le_add_left _ _) hab)
        rw [abs_of_nonneg (Int.natCast_nonneg _)]
        exact_mod_cast (h1.trans (Nat.le_succ _)).trans
          (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      · have hT : ((laurentVariable : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T 1 := IsUnit.unit_spec _
        show ((t ^ _ : Kˣ) : K) * g _ = _
        rw [show Ψ (QWeylAlgebra.monomial laurentVariable a b) n = _ from
          QWeylAlgebra.act_term _ _ _ _ _, Algebra.smul_def, map_mul, h, MvPolynomial.eval_monomial,
              one_mul, Finsupp.prod_fintype _ _ (fun i => by simp)]
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply, hT, ← pow_mul,
          Finset.prod_pow_eq_pow_sum, map_pow, hk, ← Units.val_pow_eq_pow_val]
        congr 2
        rw [← zpow_natCast (t ^ k), ← zpow_mul, Nat.cast_sum, Finset.mul_sum]
        refine congrArg (t ^ ·) (Finset.sum_congr rfl fun i _ => ?_)
        push_cast
        ring
    | zero =>
      have : (fun n => φ (Ψ 0 n)) = (0 : (Fin p → ℕ) → K) := by
        ext n; simp
      rw [this]; exact zero_mem _
    | add x y _ _ hx hy =>
      have : (fun n => φ (Ψ (x + y) n)) =
          (fun n => φ (Ψ x n)) + fun n => φ (Ψ y n) := by
        ext n; simp
      rw [this]; exact add_mem hx hy
    | smul c x _ hx =>
      have : (fun n => φ (Ψ (c • x) n)) =
          φ (algebraMap R _ c) • fun n => φ (Ψ x n) := by
        ext n
        rw [map_smul, Pi.smul_apply, Algebra.smul_def, map_mul]
        rfl
      rw [this]; exact Submodule.smul_mem _ _ hx
  let S := (QWeylAlgebra.filtration laurentVariable p m).map Ψ
  let ev : S →ₗ[R] (s → RootLaurent D) :=
    (LinearMap.funLeft R (RootLaurent D) fun x : s => x.1) ∘ₗ S.subtype
  have hev : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨F, P, hP, rfl⟩ hF
    have h0 := hsep _ (hmem P hP) fun x hx => by
      rw [show Ψ P x = 0 from congrFun hF ⟨x, hx⟩, map_zero]
    exact Subtype.ext (funext fun n => hφ
      ((congrFun h0 n).trans (map_zero _).symm))
  have hdim : holonomicDimension J m = finrank R S := by
    rw [holonomicDimension]
    refine (Submodule.equivMapOfInjective (I.liftQ Ψ hker.le)
      (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ hker.ge)) _).finrank_eq.trans ?_
    rw [← Submodule.map_comp, Submodule.liftQ_mkQ]
  calc holonomicDimension J m = finrank R S := hdim
    _ ≤ finrank R (s → RootLaurent D) := LinearMap.finrank_le_finrank_of_injective hev
    _ = s.card * (D : ℕ) := by
      rw [Module.finrank_pi_fintype R, Finset.sum_const, finrank_rootLaurent, Finset.card_univ,
        Fintype.card_coe, smul_eq_mul]
    _ ≤ finrank K (growthSpace t g ((k.natAbs + 1) * (m + 1))) * (D : ℕ) :=
      Nat.mul_le_mul_right _ (hs.trans (Submodule.finrank_map_le _ _))
    _ ≤ C * ((k.natAbs + 1) * (m + 1) + 1) ^ Fintype.card (Fin p) * (D : ℕ) :=
      Nat.mul_le_mul_right _ (hC _)
    _ ≤ C * ((k.natAbs + 2) * (m + 1)) ^ p * (D : ℕ) := by
      rw [Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
        calc (k.natAbs + 1) * (m + 1) + 1 ≤ (k.natAbs + 1) * (m + 1) + (m + 1) := by omega
          _ = (k.natAbs + 2) * (m + 1) := by ring) _))
    _ = (D : ℕ) * C * (k.natAbs + 2) ^ p * (m + 1) ^ p := by rw [mul_pow]; ring

end Canon.QHolonomicity

end
