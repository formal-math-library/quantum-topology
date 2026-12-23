import Canon.Models.CableModels
import Canon.Topology.Knot.Polynomial.Jones
import Canon.Topology.Knot.Khovanov.BlackboardCable
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.FieldTheory.RatFunc.Basic


namespace CableFamilyModels

open LaurentPolynomial Polynomial.Chebyshev Khovanov Khovanov.PlaneDiagram

local notation "K" => FractionRing ℤ[T;T⁻¹]

noncomputable abbrev Av : K := algebraMap ℤ[T;T⁻¹] K (LaurentPolynomial.T 1)


theorem reindex_velocity (P Q : PlaneDiagram) (σ : Fin P.n ≃ Fin Q.n)
    (h : ∀ k, P.toFun k = Q.toFun (σ k)) (k : Fin P.n) : P.velocity k = Q.velocity (σ k) := by
  funext t
  simp only [velocity, h]

theorem reindex_crossings (P Q : PlaneDiagram) (σ : Fin P.n ≃ Fin Q.n)
    (h : ∀ k, P.toFun k = Q.toFun (σ k)) : P.crossings = Q.crossings := by
  ext x
  simp only [crossings, Set.mem_ofPred_eq, h]
  exact ⟨fun ⟨i, j, s, t, hs⟩ => ⟨σ i, σ j, s, t, hs⟩, fun ⟨i, j, s, t, hs⟩ =>
    ⟨σ.symm i, σ.symm j, s, t, by simpa only [Equiv.apply_symm_apply] using hs⟩⟩

theorem reindex_image (P Q : PlaneDiagram) (σ : Fin P.n ≃ Fin Q.n)
    (h : ∀ k, P.toFun k = Q.toFun (σ k)) : P.image = Q.image := by
  ext x
  simp only [image, Set.mem_iUnion, Set.mem_range, h]
  exact ⟨fun ⟨i, t, ht⟩ => ⟨σ i, t, ht⟩, fun ⟨i, t, ht⟩ =>
    ⟨σ.symm i, t, by simpa only [Equiv.apply_symm_apply] using ht⟩⟩

theorem reindex_crossingFinset (P Q : PlaneDiagram) (σ : Fin P.n ≃ Fin Q.n)
    (h : ∀ k, P.toFun k = Q.toFun (σ k)) : P.crossingFinset = Q.crossingFinset :=
  Finset.ext fun x => by
    rw [CableModels.mem_crossingFinset, CableModels.mem_crossingFinset,
      reindex_crossings P Q σ h]

theorem reindex_isCrossing (P Q : PlaneDiagram) (σ : Fin P.n ≃ Fin Q.n)
    (h : ∀ k, P.toFun k = Q.toFun (σ k)) (x : ℝ × ℝ) (i : Fin P.n) (p : ℝ) (j : Fin P.n)
    (q : ℝ) : P.IsCrossing x i p j q ↔ Q.IsCrossing x (σ i) p (σ j) q := by
  simp only [IsCrossing, h]

theorem reindex_crossingSign (P Q : PlaneDiagram) (σ : Fin P.n ≃ Fin Q.n)
    (h : ∀ k, P.toFun k = Q.toFun (σ k)) (i : Fin P.n) (p : ℝ) (j : Fin P.n) (q : ℝ) :
    P.crossingSign i p j q = Q.crossingSign (σ i) p (σ j) q := by
  simp only [crossingSign, reindex_velocity P Q σ h]

theorem reindex_legExit (P Q : PlaneDiagram) (σ : Fin P.n ≃ Fin Q.n)
    (h : ∀ k, P.toFun k = Q.toFun (σ k)) (U : Set (ℝ × ℝ)) (i : Fin P.n) (p : ℝ) (e : SignType)
    (y : ℝ × ℝ) : P.LegExit U i p e y ↔ Q.LegExit U (σ i) p e y := by
  simp only [LegExit, h]

theorem reindex_isSmoothingAt (P Q : PlaneDiagram) (σ : Fin P.n ≃ Fin Q.n)
    (h : ∀ k, P.toFun k = Q.toFun (σ k)) (x : ℝ × ℝ) (b : Bool) (U C : Set (ℝ × ℝ)) :
    P.IsSmoothingAt x b U C ↔ Q.IsSmoothingAt x b U C := by
  unfold IsSmoothingAt
  rw [reindex_crossings P Q σ h, reindex_image P Q σ h]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, i, p, j, q, hF⟩
    refine ⟨h1, h2, h3, h4, h5, σ i, p, σ j, q, ?_⟩
    simpa only [reindex_isCrossing P Q σ h, reindex_legExit P Q σ h,
      reindex_crossingSign P Q σ h, h] using hF
  · rintro ⟨h1, h2, h3, h4, h5, i, p, j, q, hF⟩
    refine ⟨h1, h2, h3, h4, h5, σ.symm i, p, σ.symm j, q, ?_⟩
    simpa only [reindex_isCrossing P Q σ h, reindex_legExit P Q σ h,
      reindex_crossingSign P Q σ h, Equiv.apply_symm_apply, h] using hF

theorem reindex_isResolution (P Q : PlaneDiagram) (σ : Fin P.n ≃ Fin Q.n)
    (h : ∀ k, P.toFun k = Q.toFun (σ k)) (L : Finset (ℝ × ℝ)) (C : Set (ℝ × ℝ)) :
    P.IsResolution L C ↔ Q.IsResolution L C := by
  unfold IsResolution
  rw [reindex_crossings P Q σ h, reindex_image P Q σ h]
  simp only [reindex_isSmoothingAt P Q σ h]

theorem reindex_numCircles (P Q : PlaneDiagram) (σ : Fin P.n ≃ Fin Q.n)
    (h : ∀ k, P.toFun k = Q.toFun (σ k)) (L : Finset (ℝ × ℝ)) :
    P.numCircles L = Q.numCircles L := by
  have e : P.IsResolution L = Q.IsResolution L :=
    funext fun C => propext (reindex_isResolution P Q σ h L C)
  rw [numCircles, numCircles, e]

theorem reindex_kauffmanBracket (P Q : PlaneDiagram) (σ : Fin P.n ≃ Fin Q.n)
    (h : ∀ k, P.toFun k = Q.toFun (σ k)) : P.kauffmanBracket = Q.kauffmanBracket := by
  simp only [kauffmanBracket, reindex_crossingFinset P Q σ h, reindex_numCircles P Q σ h]


theorem kauffmanBracket_of_isBlackboardCable_zero (D D' : PlaneDiagram)
    (h : D.IsBlackboardCable 0 D') : D'.kauffmanBracket = 1 := by
  obtain ⟨_, _, e, _, _⟩ := h
  have hn : D'.n = 0 := by simpa using Fintype.card_congr e
  rw [reindex_kauffmanBracket D' CableModels.emptyDiagram (finCongr hn)
    (fun i => (finCongr hn i).elim0), CableModels.emptyDiagram_kauffmanBracket]

theorem kauffmanBracket_of_isBlackboardCable_one (D D' : PlaneDiagram)
    (h : D.IsBlackboardCable 1 D') : D'.kauffmanBracket = D.kauffmanBracket := by
  obtain ⟨σ, hσ⟩ := (CableModels.isBlackboardCable_one_iff D D').1 h
  exact reindex_kauffmanBracket D' D σ hσ



theorem Av_mul : Av * algebraMap ℤ[T;T⁻¹] K (T (-1)) = 1 := by
  rw [Av, ← map_mul, ← T_add, show (1 : ℤ) + -1 = 0 by norm_num, LaurentPolynomial.T_zero,
    map_one]

theorem Av_ne_zero : Av ≠ 0 := left_ne_zero_of_mul_eq_one Av_mul

theorem Av_zpow (k : ℤ) : Av ^ k = algebraMap ℤ[T;T⁻¹] K (T k) := by
  refine Int.induction_on k ?_ (fun i ih => ?_) (fun i ih => ?_)
  · rw [zpow_zero, LaurentPolynomial.T_zero, map_one]
  · rw [zpow_add_one₀ Av_ne_zero, ih, T_add, map_mul]
  · rw [zpow_sub_one₀ Av_ne_zero, ih, T_sub, map_mul, inv_eq_of_mul_eq_one_right Av_mul]

theorem Av_pow (m : ℕ) : Av ^ m = algebraMap ℤ[T;T⁻¹] K (T m) := by
  rw [← zpow_natCast, Av_zpow]

theorem Av_zpow_neg (m : ℕ) : Av ^ (-(m : ℤ)) = Av⁻¹ ^ m := by
  rw [zpow_neg, zpow_natCast, inv_pow]

noncomputable abbrev two : ℚˣ := Units.mk0 2 two_ne_zero

theorem eval_T (a : ℤ) : eval₂ (Int.castRingHom ℚ) two (T a) = (2 : ℚ) ^ a := by
  rw [eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]

theorem alg_ne_zero (p : ℤ[T;T⁻¹]) (h : eval₂ (Int.castRingHom ℚ) two p ≠ 0) :
    algebraMap ℤ[T;T⁻¹] K p ≠ 0 := by
  intro hp
  apply h
  rw [IsFractionRing.injective ℤ[T;T⁻¹] K (hp.trans (map_zero _).symm), map_zero]

theorem delta_eq : algebraMap ℤ[T;T⁻¹] K (-T 2 - T (-2)) = -Av ^ 2 - Av ^ (-2 : ℤ) := by
  rw [map_sub, map_neg, ← Av_zpow, ← Av_zpow, zpow_ofNat]

theorem delta_ne_zero : -Av ^ 2 - Av ^ (-2 : ℤ) ≠ 0 := by
  rw [← delta_eq]
  refine alg_ne_zero _ ?_
  rw [map_sub, map_neg, eval_T, eval_T]
  norm_num

theorem denom_ne_zero (n : ℕ) : Av ^ (2 * n + 2) - Av ^ (-(2 * (n : ℤ) + 2)) ≠ 0 := by
  rw [Av_pow, Av_zpow, ← map_sub]
  refine alg_ne_zero _ ?_
  rw [map_sub, eval_T, eval_T,
    show -(2 * (n : ℤ) + 2) = -((2 * n + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  have hx : (1 : ℚ) < 2 ^ (2 * n + 2) := one_lt_pow₀ (by norm_num) (by omega)
  intro h0
  have h1 : (2 : ℚ) ^ (2 * n + 2) * ((2 : ℚ) ^ (2 * n + 2))⁻¹ = 1 :=
    mul_inv_cancel₀ (by positivity)
  rw [← sub_eq_zero.1 h0] at h1
  nlinarith

theorem sign_eq (n : ℕ) : (-1 : K) ^ ((n : ℤ) - 1) = -(-1) ^ n := by
  rw [zpow_sub₀ (neg_ne_zero.2 one_ne_zero : (-1 : K) ≠ 0), zpow_natCast, zpow_one, div_neg,
    div_one]



theorem unitTHalf_zpow (k : ℤ) :
    (((LaurentPolynomial.isUnit_T (-2 : ℤ)).unit ^ k : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-2 * k) := by
  refine Int.induction_on k ?_ (fun i ih => ?_) (fun i ih => ?_)
  · rw [zpow_zero, Units.val_one, mul_zero, LaurentPolynomial.T_zero]
  · rw [zpow_add_one, Units.val_mul, ih, IsUnit.unit_spec, ← T_add]
    congr 1; ring
  · rw [zpow_sub_one, Units.val_mul, ih,
      Units.inv_eq_of_mul_eq_one_right (u := (LaurentPolynomial.isUnit_T (-2 : ℤ)).unit)
        (a := T 2) (by rw [IsUnit.unit_spec, ← T_add, show (-2 : ℤ) + 2 = 0 by norm_num,
          LaurentPolynomial.T_zero]),
      ← T_add]
    congr 1; ring

theorem evalHalf_eq_mapDomain (P : ℤ[T;T⁻¹]) :
    eval₂ (C : ℤ →+* ℤ[T;T⁻¹]) (LaurentPolynomial.isUnit_T (-2)).unit P =
      AddMonoidAlgebra.mapDomain (fun k : ℤ => -2 * k) P := by
  induction P using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, AddMonoidAlgebra.mapDomain_add]
  | C_mul_T k a =>
    rw [eval₂_C_mul_T, unitTHalf_zpow, ← single_eq_C_mul_T, ← single_eq_C_mul_T,
      AddMonoidAlgebra.mapDomain_single]

theorem substitution_half_injective :
    Function.Injective (fun P : ℤ[T;T⁻¹] => algebraMap ℤ[T;T⁻¹] K
      (LaurentPolynomial.eval₂ (LaurentPolynomial.C : ℤ →+* ℤ[T;T⁻¹])
        (LaurentPolynomial.isUnit_T (-2)).unit P)) := by
  intro P Q h
  have h' := IsFractionRing.injective ℤ[T;T⁻¹] K h
  simp only [evalHalf_eq_mapDomain] at h'
  exact AddMonoidAlgebra.mapDomain_injective (fun a b (hab : -2 * a = -2 * b) => by omega) h'


section Round

open Real

theorem circ_neg (r t : ℝ) : CableModels.circ (-r) t = CableModels.circ r (t + 1 / 2) := by
  have h : 2 * π * (t + 1 / 2) = 2 * π * t + π := by ring
  simp only [CableModels.circ, h, cos_add_pi, sin_add_pi, mul_neg, neg_mul]

theorem range_circ_abs (r : ℝ) :
    Set.range (fun t => (CableModels.circ r t).1) =
      Set.range (fun t => (CableModels.circ |r| t).1) := by
  rcases le_or_gt 0 r with hr | hr
  · rw [abs_of_nonneg hr]
  · rw [abs_of_neg hr]
    have e : ∀ t, CableModels.circ r t = CableModels.circ (-r) (t + 1 / 2) := fun t => by
      rw [← circ_neg, neg_neg]
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨t + 1 / 2, ?_⟩
      show (CableModels.circ (-r) (t + 1 / 2)).1 = (CableModels.circ r t).1
      rw [e]
    · rintro ⟨t, rfl⟩
      refine ⟨t - 1 / 2, ?_⟩
      simp only [e, sub_add_cancel]

theorem kauffmanBracket_of_round_isBlackboardCable (m : ℕ) (D' : PlaneDiagram)
    (h : CableModels.roundDiagram.IsBlackboardCable m D') :
    D'.kauffmanBracket = (-T 2 - T (-2)) ^ m := by
  obtain ⟨ε, -, e, hA, -⟩ := h
  set r : Fin D'.n → ℝ := fun k => 1 * (1 - 2 * π * (ε * ((e k).2 : ℕ))) with hr
  have hf : ∀ k, D'.toFun k = CableModels.circ (r k) := fun k => funext fun t => by
    rw [hA k t]
    exact CableModels.push_eq CableModels.roundDiagram _ 1 _ t
      (CableModels.roundDiagram_toFun _)
  have hcr : D'.crossings = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
    obtain ⟨i, j, s, t, hs, ht, hne⟩ := hx
    rw [hf i] at hs hne
    rw [hf j] at ht hne
    exact hne (Prod.ext (hs.trans ht.symm) rfl)
  have hr0 : ∀ k, r k ≠ 0 := fun k h0 => by
    have hd := D'.deriv_ne_zero k 0
    rw [hf k, CableModels.circ_velocity, h0] at hd
    simp at hd
  have hinj : Function.Injective fun k => |r k| := fun i j hij => by
    have hmem : (CableModels.circ (r i) 0).1 ∈ Set.range (fun t => (CableModels.circ (r j) t).1) :=
      by
        rw [range_circ_abs, ← show |r i| = |r j| from hij, ← range_circ_abs]
        exact ⟨0, rfl⟩
    obtain ⟨t, ht⟩ := hmem
    have heq : D'.toFun i 0 = D'.toFun j t := by
      rw [hf i, hf j]
      exact Prod.ext ht.symm rfl
    exact (D'.eq i j 0 t heq).1
  have hpos : ∀ k, 0 < |r k| := fun k => abs_pos.2 (hr0 k)
  have himage : D'.image = (CableModels.rings D'.n (fun k => |r k|) hpos hinj).image := by
    simp only [image]
    refine Set.iUnion_congr fun k => ?_
    rw [hf k]
    exact range_circ_abs (r k)
  have hn : D'.n = m := by
    have := Fintype.card_congr e
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at this
    exact this.trans (one_mul m)
  rw [CableModels.kauffmanBracket_of_crossings_eq_empty D' hcr, himage, CableModels.rings_ncomp,
    hn]

theorem Av_zpow_bridge (n : ℕ) : Av ^ (2 * (n : ℤ) + 2) = Av ^ (2 * n + 2) := by
  rw [← zpow_natCast]
  congr 1

theorem chebyshevS_identity {F : Type*} [CommRing F] (a b : F) (hab : a * b = 1) (n : ℕ) :
    (S ℤ (n : ℤ)).eval₂ (Int.castRingHom F) (-a ^ 2 - b ^ 2) * (a ^ 2 - b ^ 2) =
      (-1) ^ n * (a ^ (2 * n + 2) - b ^ (2 * n + 2)) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [Nat.cast_zero, S_zero, Polynomial.eval₂_one]; ring
  | one => rw [Nat.cast_one, S_one, Polynomial.eval₂_X]; ring
  | more n ih1 ih2 =>
    have e : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
    have e1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    rw [e1] at ih2
    rw [e, S_add_two, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X]
    linear_combination (-a ^ 2 - b ^ 2) * ih2 - ih1 +
      (-1) ^ n * (a * b + 1) * (a ^ (2 * n + 2) - b ^ (2 * n + 2)) * hab

theorem natDegree_chebyshevS_le (n : ℕ) : (S ℤ (n : ℤ)).natDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [S_zero]
  | one => simp [S_one]
  | more n ih1 ih2 =>
    have e : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
    have e1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    rw [e1] at ih2
    rw [e, S_add_two]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by omega))
    refine (Polynomial.natDegree_mul_le).trans ?_
    have := Polynomial.natDegree_X_le (R := ℤ)
    omega

theorem chebyshevS_eval_delta (n : ℕ) :
    (S ℤ (n : ℤ)).eval₂ (Int.castRingHom K) (-Av ^ 2 - Av ^ (-2 : ℤ)) *
      (Av ^ 2 - Av ^ (-2 : ℤ)) =
      (-1) ^ n * (Av ^ (2 * (n : ℤ) + 2) - Av ^ (-(2 * (n : ℤ) + 2))) := by
  rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num,
    show -(2 * (n : ℤ) + 2) = -((2 * n + 2 : ℕ) : ℤ) by push_cast; ring, Av_zpow_neg,
    Av_zpow_neg, Av_zpow_bridge]
  exact chebyshevS_identity Av Av⁻¹ (mul_inv_cancel₀ Av_ne_zero) n

end Round

end CableFamilyModels
