/-
Elkies' theorem on unimodular lattices without short characteristic vectors.
-/
import Canon.Lemmas.QuadraticForm.Elkies.Theta
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.RingTheory.OrzechProperty

/-!
# Elkies' theorem

A symmetric positive definite unimodular form on a free abelian group of rank `n` in which every
characteristic vector has square at least `n` is the standard form.  By `QuadraticForm.Elkies.latticeSum_eq` its
theta series is that of the sum of `n` squares, so it has at least `2n` vectors of square one; two
of these that are not opposite are orthogonal, so `n` of them form an orthonormal basis.

## Main results

* `QuadraticForm.Elkies.exists_orthonormal_basis`: Elkies' theorem.
* `QuadraticForm.Elkies.exists_basis_neg_one`: the same for negative definite forms.
-/

open Complex Filter Topology Matrix Module
open scoped Real

noncomputable section

namespace QuadraticForm.Elkies

variable {n : ℕ} {A A' : Matrix (Fin n) (Fin n) ℤ}

/-- The vectors on which the integer form takes the value one. -/
def unitVectors (A : Matrix (Fin n) (Fin n) ℤ) : Set (Fin n → ℤ) := {m | m ⬝ᵥ A *ᵥ m = 1}

/-- A positive definite form has finitely many vectors of value one. -/
theorem finite_unitVectors (hA : (realMatrix A).PosDef) : (unitVectors A).Finite := by
  have hsum := summable_exp_value hA (τ := I) (by simp) 0
  have hev := hsum.tendsto_cofinite_zero.eventually_lt_const (Real.exp_pos (-π))
  rw [eventually_cofinite] at hev
  refine hev.subset fun m hm => ?_
  have hv : value A (toReal m) = 1 := by rw [value_toReal, hm, Int.cast_one]
  simp [norm_exp_value, hv]

/-- The number of vectors of value one, read from a theta series at infinity. -/
theorem tendsto_card_unitVectors (hA : (realMatrix A).PosDef) :
    Tendsto (fun t : ℝ => (latticeSum A 0 (t * I) - 1) * cexp (π * t)) atTop
      (𝓝 (Nat.card (unitVectors A) : ℂ)) := by
  classical
  have hfin := finite_unitVectors hA
  have hpos : ∀ m, m ≠ 0 → 1 ≤ value A (toReal m) := fun m hm => by
    have h1 : 0 < value A (toReal m) := by
      have := hA.dotProduct_mulVec_pos (x := toReal m) fun h => hm <| funext fun i => by
        simpa [toReal] using congrFun h i
      simpa [value] using this
    rw [value_toReal] at h1 ⊢
    exact_mod_cast (Int.cast_pos.1 h1 : (0 : ℤ) < m ⬝ᵥ A *ᵥ m)
  obtain ⟨u, hu, hle⟩ := exists_majorant hA (t := π) Real.pi_pos 0
  set F : ℝ → (Fin n → ℤ) → ℂ := fun t m =>
    if m = 0 then 0 else cexp (π * I * (t * I) * value A (0 + toReal m)) * cexp (π * t) with hF
  have hlim : Tendsto (fun t => ∑' m, F t m) atTop
      (𝓝 (∑' m, (unitVectors A).indicator (fun _ => (1 : ℂ)) m)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun m => Real.exp π * u m)
      (hu.mul_left _) (fun m => ?_) ?_
    · by_cases h0 : m = 0
      · subst h0
        simp [hF, unitVectors]
      have hfun : ∀ t : ℝ, F t m = ((Real.exp (-(π * t * (value A (toReal m) - 1))) : ℝ) : ℂ) := by
        intro t
        simp only [hF, if_neg h0, zero_add, ← Complex.exp_add, ofReal_exp]
        congr 1
        push_cast
        linear_combination ((π : ℂ) * t * value A (toReal m)) * I_sq
      rw [funext hfun]
      by_cases h1 : m ∈ unitVectors A
      · have hv : value A (toReal m) = 1 := by rw [value_toReal, h1, Int.cast_one]
        simp [hv, h1]
      · have hv : 1 < value A (toReal m) := by
          refine (hpos m h0).lt_of_ne fun h => h1 ?_
          rw [value_toReal] at h
          exact_mod_cast h.symm
        rw [Set.indicator_of_notMem h1, ← ofReal_zero]
        exact (continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp
            ((tendsto_id.const_mul_atTop Real.pi_pos).atTop_mul_const (sub_pos.2 hv))))
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht m
      have hu0 : 0 ≤ u m := (Real.exp_pos _).le.trans (hle 0 (by simp) m)
      by_cases h0 : m = 0
      · simp only [hF, if_pos h0, norm_zero]
        positivity
      · simp only [hF, if_neg h0]
        rw [norm_mul, norm_exp_value, Complex.norm_exp]
        refine le_trans (le_of_eq (Real.exp_add _ _).symm)
          (le_trans ?_ (mul_le_mul_of_nonneg_left (hle 0 (by simp) m) (Real.exp_pos _).le))
        rw [← Real.exp_add, Real.exp_le_exp, zero_add]
        simp only [mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_re, mul_one, mul_zero, add_zero,
          sub_zero]
        nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.2 ht))
          (sub_nonneg.2 (hpos m h0))]
  have hcount : ∑' m, (unitVectors A).indicator (fun _ => (1 : ℂ)) m =
      (Nat.card (unitVectors A) : ℂ) := by
    have := hfin.fintype
    rw [← tsum_subtype (unitVectors A) (fun _ => (1 : ℂ)), tsum_fintype, Finset.sum_const,
      Finset.card_univ, nsmul_one, Nat.card_eq_fintype_card]
  rw [← hcount]
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have him : 0 < ((t : ℂ) * I).im := by simpa using ht
  rw [latticeSum, (Summable.of_norm (summable_exp_value hA him 0)).tsum_eq_add_tsum_ite 0]
  have : value A (0 + toReal (0 : Fin n → ℤ)) = 0 := by
    have h0 : toReal (0 : Fin n → ℤ) = 0 := funext fun i => by simp [toReal]
    simp [value, h0]
  simp only [this, ofReal_zero, mul_zero, Complex.exp_zero, add_sub_cancel_left, ← tsum_mul_right]
  exact tsum_congr fun m => by simp [hF, ite_mul]

/-- The standard form with the vector of ones. -/
theorem isShifted_one : IsShifted (1 : Matrix (Fin n) (Fin n) ℤ) fun _ => 1 where
  posDef := by
    rw [realMatrix, Matrix.map_one _ (map_zero _) (map_one _)]
    exact Matrix.PosDef.one
  det := det_one
  parity m := by
    simp only [one_mulVec, dotProduct, ← Finset.sum_add_distrib]
    refine Finset.even_sum _ fun i _ => ?_
    rw [mul_one, add_comm, ← mul_add_one]
    exact Int.even_mul_succ_self _
  le_value m := by
    rw [value, realMatrix, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
    have h : ∀ i : Fin n, (1 : ℝ) / 4 ≤ (1 / 2 + (m i : ℝ)) * (1 / 2 + m i) := fun i => by
      have h0 : (0 : ℤ) ≤ m i * (m i + 1) := by nlinarith [mul_self_nonneg (2 * m i + 1)]
      have h1 : (0 : ℝ) ≤ (m i : ℝ) * ((m i : ℝ) + 1) := by exact_mod_cast h0
      nlinarith
    calc (n : ℝ) / 4 = ∑ _i : Fin n, (1 : ℝ) / 4 := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => by simpa [toReal] using h i

/-- A form with the theta series of the sum of squares has at least `2n` vectors of value one. -/
theorem two_mul_le_card_unitVectors {w : Fin n → ℤ} (hA : IsShifted A w) :
    2 * n ≤ Nat.card (unitVectors A) := by
  have h1 := tendsto_card_unitVectors hA.posDef
  have h2 := tendsto_card_unitVectors (isShifted_one (n := n)).posDef
  have heq : (fun t : ℝ => (latticeSum A 0 (t * I) - 1) * cexp (π * t)) =ᶠ[atTop]
      fun t : ℝ => (latticeSum (1 : Matrix (Fin n) (Fin n) ℤ) 0 (t * I) - 1) * cexp (π * t) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [latticeSum_eq hA isShifted_one (by simpa using ht)]
  have hcard : Nat.card (unitVectors A) = Nat.card (unitVectors (1 : Matrix (Fin n) (Fin n) ℤ)) :=
    Nat.cast_injective (R := ℂ) (tendsto_nhds_unique h1 (h2.congr' heq.symm))
  rw [hcard]
  have := (finite_unitVectors (isShifted_one (n := n)).posDef).fintype
  let f : Fin n × Bool → unitVectors (1 : Matrix (Fin n) (Fin n) ℤ) := fun p =>
    ⟨if p.2 then Pi.single p.1 1 else -Pi.single p.1 1, by
      cases p.2 <;> simp [unitVectors]⟩
  have hf : Function.Injective f := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    have h' := congrFun (congrArg Subtype.val h) i
    by_cases hij : i = j
    · subst hij
      cases a <;> cases b <;> simp [f] at h' ⊢
    · cases a <;> cases b <;> simp [f, hij] at h'
  simpa [Nat.card_eq_fintype_card, mul_comm] using Fintype.card_le_of_injective f hf

section Abstract

variable {L : Type*} [AddCommGroup L] [Module.Finite ℤ L] [Module.Free ℤ L]
  {B : LinearMap.BilinForm ℤ L}

omit [Module.Finite ℤ L] [Module.Free ℤ L] in
/-- The Gram matrix of a basis computes the form. -/
theorem apply_eq_dotProduct (e : Basis (Fin n) ℤ L) (x y : L) :
    B x y = ⇑(e.repr x) ⬝ᵥ LinearMap.BilinForm.toMatrix e B *ᵥ ⇑(e.repr y) :=
  LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec e B x y

omit [Module.Finite ℤ L] [Module.Free ℤ L] in
/-- The Gram matrix of a positive definite unimodular form with a characteristic vector. -/
theorem exists_isShifted (hs : ∀ x y, B x y = B y x) (hp : ∀ x, x ≠ 0 → 0 < B x x)
    (hu : Function.Bijective B)
    (hc : ∀ w, (∀ x, Even (B w x + B x x)) → (n : ℤ) ≤ B w w) (e : Basis (Fin n) ℤ L) :
    ∃ w, IsShifted (LinearMap.BilinForm.toMatrix e B) w := by
  set A := LinearMap.BilinForm.toMatrix e B with hA
  have hq : ∀ m : Fin n → ℤ, m ⬝ᵥ A *ᵥ m = B (e.equivFun.symm m) (e.equivFun.symm m) := fun m => by
    rw [apply_eq_dotProduct e, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply, hA]
  have hnonneg : ∀ x : Fin n → ℝ, 0 ≤ value A x := by
    intro x
    have hlim : Tendsto (fun k : ℕ => value A fun i => (⌊(k : ℝ) * x i⌋ : ℝ) / k) atTop
        (𝓝 (value A x)) := by
      refine (continuous_value.tendsto x).comp (tendsto_pi_nhds.2 fun i => ?_)
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        tendsto_one_div_atTop_nhds_zero_nat
      filter_upwards [eventually_gt_atTop 0] with k hk
      have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
      have h1 := Int.floor_le ((k : ℝ) * x i)
      have h2 := Int.lt_floor_add_one ((k : ℝ) * x i)
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add', sub_le_iff_le_add', ← add_div,
          le_div_iff₀ hk']
        nlinarith
      · rw [sub_le_iff_le_add', div_le_iff₀ hk', add_mul, div_mul_cancel₀ _ hk'.ne']
        nlinarith
    refine ge_of_tendsto hlim (Eventually.of_forall fun k => ?_)
    have : value A (fun i => (⌊(k : ℝ) * x i⌋ : ℝ) / k) =
        value A (toReal fun i => ⌊(k : ℝ) * x i⌋) / ((k : ℝ) * k) := by
      simp only [value, dotProduct, mulVec, toReal, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [this, value_toReal]
    refine div_nonneg (Int.cast_nonneg ?_) (mul_self_nonneg _)
    rw [hq]
    by_cases h : (e.equivFun.symm fun i => ⌊(k : ℝ) * x i⌋) = 0
    · rw [h]; simp
    · exact (hp _ h).le
  have hsym : (realMatrix A).IsHermitian := by
    ext i j
    simp [realMatrix, hA, LinearMap.BilinForm.toMatrix_apply, hs (e i) (e j)]
  have hsd : (realMatrix A).PosSemidef :=
    PosSemidef.of_dotProduct_mulVec_nonneg hsym fun x => by simpa [value] using hnonneg x
  obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin n) (Fin n) ℤ, C * A = 1 := by
    choose y hy using fun i => hu.2 (e.coord i)
    refine ⟨Matrix.of fun i j => e.repr (y i) j, ?_⟩
    ext i j
    have h := LinearMap.congr_fun (hy i) (e j)
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h2 : B (y i) (e j) = ∑ k, e.repr (y i) k * A k j := by
      rw [apply_eq_dotProduct e, e.repr_self, ← hA]
      simp [dotProduct, mulVec, Finsupp.single_apply]
    simp only [Matrix.of_apply]
    rw [← h2, h]
    simp [Finsupp.single_apply, eq_comm]
  have hd : IsUnit A.det := IsUnit.of_mul_eq_one_right _ (by rw [← det_mul, hC, det_one])
  have hdR : (realMatrix A).det = (A.det : ℝ) := by
    rw [realMatrix, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  have hpd : (realMatrix A).PosDef :=
    hsd.posDef_iff_det_ne_zero.2 (by rw [hdR]; exact_mod_cast hd.ne_zero)
  have hdet : A.det = 1 := by
    rcases Int.isUnit_iff.1 hd with h | h
    · exact h
    · exfalso
      have := hpd.det_pos
      rw [hdR, h] at this
      norm_num at this
  obtain ⟨v, hv⟩ := hu.2 (e.constr ℤ fun i => B (e i) (e i))
  have hchar : ∀ x, Even (B v x + B x x) := by
    intro x
    let φ : L →+ ZMod 2 :=
      { toFun := fun z => ((B v z + B z z : ℤ) : ZMod 2)
        map_zero' := by simp
        map_add' := fun a b => by
          have h2 : (2 : ZMod 2) = 0 := rfl
          simp only [map_add, LinearMap.add_apply, hs b a, Int.cast_add]
          linear_combination (((B a b : ℤ) : ZMod 2)) * h2 }
    have hφ : φ.toIntLinearMap = 0 := e.ext fun i => by
      change ((B v (e i) + B (e i) (e i) : ℤ) : ZMod 2) = 0
      rw [hv, Basis.constr_basis]
      push_cast
      exact CharTwo.add_self_eq_zero _
    exact ZMod.intCast_eq_zero_iff_even.1 (LinearMap.congr_fun hφ x)
  refine ⟨⇑(e.repr v), hpd, hdet, fun m => ?_, fun m => ?_⟩
  · obtain ⟨x, rfl⟩ := e.equivFun.surjective m
    rw [dotProduct_comm, Basis.equivFun_apply, hA, ← apply_eq_dotProduct e,
      ← apply_eq_dotProduct e]
    exact hchar x
  · set z := v + (2 : ℤ) • e.equivFun.symm m with hz
    have hzc : ∀ x, Even (B z x + B x x) := fun x => by
      rw [hz, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        add_right_comm]
      exact (hchar x).add (even_two_mul _)
    have h1 := hc z hzc
    rw [apply_eq_dotProduct e, ← hA] at h1
    have h2 : toReal (⇑(e.repr z)) = (2 : ℝ) • ((fun i => (e.repr v i : ℝ) / 2) + toReal m) := by
      funext i
      simp [hz, toReal, Finsupp.single_apply]
      ring
    have h3 : (n : ℝ) ≤ value A (toReal (⇑(e.repr z))) := by
      rw [value_toReal]; exact_mod_cast h1
    rw [h2] at h3
    simp only [value, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h3 ⊢
    linarith

/-- **Elkies' theorem.**  A symmetric positive definite unimodular form in which every
characteristic vector has square at least the rank has an orthonormal basis. -/
theorem exists_orthonormal_basis (hs : ∀ x y, B x y = B y x) (hp : ∀ x, x ≠ 0 → 0 < B x x)
    (hu : Function.Bijective B)
    (hc : ∀ w, (∀ x, Even (B w x + B x x)) → (finrank ℤ L : ℤ) ≤ B w w) :
    ∃ (n : ℕ) (b : Basis (Fin n) ℤ L), ∀ i j, B (b i) (b j) = if i = j then 1 else 0 := by
  classical
  set n := finrank ℤ L
  let e : Basis (Fin n) ℤ L := Module.finBasis ℤ L
  obtain ⟨w, hw⟩ := exists_isShifted hs hp hu hc e
  set S := unitVectors (LinearMap.BilinForm.toMatrix e B) with hS
  have hSfin : S.Finite := finite_unitVectors hw.posDef
  have h2n := two_mul_le_card_unitVectors hw
  rw [← hS, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card S hSfin] at h2n
  have hmem : ∀ m, m ∈ S ↔ B (e.equivFun.symm m) (e.equivFun.symm m) = 1 := fun m => by
    rw [apply_eq_dotProduct e]
    rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    rfl
  have hneg : ∀ m ∈ S, -m ∈ S := fun m hm => by
    simp only [hmem, map_neg, LinearMap.neg_apply, neg_neg] at hm ⊢
    exact hm
  let q : (Fin n → ℤ) → Finset (Fin n → ℤ) := fun m => {m, -m}
  have hPcard : n ≤ (hSfin.toFinset.image q).card := by
    have hfib : ∀ c ∈ hSfin.toFinset.image q, (hSfin.toFinset.filter fun m => q m = c).card ≤ 2 := by
      intro c hc
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hc
      refine (Finset.card_le_card fun a ha => ?_).trans (Finset.card_le_two (a := m) (b := -m))
      change a ∈ q m
      rw [← (Finset.mem_filter.1 ha).2]
      exact Finset.mem_insert_self _ _
    have := Finset.card_le_mul_card_image _ 2 hfib
    omega
  obtain ⟨Q, hQP, hQ⟩ := Finset.exists_subset_card_eq hPcard
  let ι : Fin n ≃ Q := (Q.equivFinOfCardEq hQ).symm
  choose r hrS hrq using fun i => Finset.mem_image.1 (hQP (ι i).2)
  let u : Fin n → L := fun i => e.equivFun.symm (r i)
  have huS : ∀ i, r i ∈ S := fun i => hSfin.mem_toFinset.1 (hrS i)
  have horth : ∀ i j, B (u i) (u j) = if i = j then 1 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      exact (hmem _).1 (huS i)
    rw [if_neg hij]
    have h11 := (hmem _).1 (huS i)
    have h22 := (hmem _).1 (huS j)
    have hne : q (r i) ≠ q (r j) := fun h =>
      hij (ι.injective (Subtype.ext ((hrq i).symm.trans (h.trans (hrq j)))))
    have hsub : u i - u j ≠ 0 := fun h =>
      hne (congrArg q (e.equivFun.symm.injective (sub_eq_zero.1 h)))
    have hadd : u i + u j ≠ 0 := fun h => by
      have h' : r i = -r j := by
        refine eq_neg_of_add_eq_zero_left (e.equivFun.symm.injective ?_)
        rw [map_add, map_zero]
        exact h
      exact hne (by simp [q, h', Finset.pair_comm])
    have ha := hp _ hsub
    have hb := hp _ hadd
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, hs (u j) (u i)] at ha hb
    change B (u i) (u i) = 1 at h11
    change B (u j) (u j) = 1 at h22
    omega
  let Φ : L →ₗ[ℤ] (Fin n → ℤ) := LinearMap.pi fun i => B (u i)
  let Ψ : (Fin n → ℤ) →ₗ[ℤ] L := Fintype.linearCombination ℤ u
  have hΦΨ : ∀ c, Φ (Ψ c) = c := fun c => by
    funext i
    simp [Φ, Ψ, Fintype.linearCombination_apply, map_sum, horth]
  have hinj : Function.Injective (e.equivFun.symm.toLinearMap ∘ₗ Φ) :=
    OrzechProperty.injective_of_surjective_endomorphism _
      (e.equivFun.symm.surjective.comp fun c => ⟨Ψ c, hΦΨ c⟩)
  have hbij : Function.Bijective Φ := ⟨fun x y h => hinj (by simp [h]), fun c => ⟨Ψ c, hΦΨ c⟩⟩
  refine ⟨n, Basis.ofEquivFun (LinearEquiv.ofBijective Φ hbij), fun i j => ?_⟩
  have hbu : ∀ k, Basis.ofEquivFun (LinearEquiv.ofBijective Φ hbij) k = u k := fun k => by
    rw [Basis.coe_ofEquivFun]
    refine (LinearEquiv.ofBijective Φ hbij).injective ?_
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.ofBijective_apply]
    funext l
    simp [Φ, horth, Pi.single_apply]
  rw [hbu, hbu, horth]

/-- Elkies' theorem for negative definite forms: if every characteristic vector has square at
most minus the rank, the form is minus the standard one. -/
theorem exists_basis_neg_one (hs : ∀ x y, B x y = B y x) (hp : ∀ x, x ≠ 0 → B x x < 0)
    (hu : Function.Bijective B)
    (hc : ∀ w, (∀ x, Even (B w x + B x x)) → B w w ≤ -(finrank ℤ L : ℤ)) :
    ∃ (n : ℕ) (b : Basis (Fin n) ℤ L), ∀ i j, B (b i) (b j) = if i = j then -1 else 0 := by
  obtain ⟨n, b, hb⟩ := exists_orthonormal_basis (B := -B) (fun x y => by simp [hs x y])
    (fun x hx => by simpa using hp x hx) ((Equiv.neg _).bijective.comp hu) fun w hw => by
      have := hc w fun x => by
        have h := hw x
        simp only [LinearMap.neg_apply, ← neg_add] at h
        exact even_neg.1 h
      simp only [LinearMap.neg_apply]
      omega
  refine ⟨n, b, fun i j => ?_⟩
  have h := hb i j
  simp only [LinearMap.neg_apply] at h
  split_ifs at h ⊢ <;> omega

end Abstract

end QuadraticForm.Elkies
