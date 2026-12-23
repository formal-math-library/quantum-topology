/-
The mixed Hodge–Riemann property from semidefinite forms on a set of test classes.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Induction.SplitBundle
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Semidefiniteness suffices for mixed Hodge–Riemann

Let every class of an open cone be a positive combination of test classes that span the degree
`1`.  If the forms of products of test classes are semidefinite on their primitive classes, the
mixed Hodge–Riemann property holds on the whole cone, by induction on the socle degree for all
products `C` of test classes: a class killed by slots is primitive for `C q` for each `q` in the
first slot, so each of these forms vanishes on it and hard Lefschetz follows.

The semidefiniteness can be read off the middle degree of split projective bundles: if `C x = 0`
for `C` the product of the classes `l t`, then `y = (∏ (ζ - l t) - ± C) / ζ · x` is killed by `ζ`,
and its square has degree `± deg (e x²)` for the Chern class `e` below the top one.

* `HodgeRiemann.isMixedHR_of_semidefinite`: semidefiniteness suffices.
* `HodgeRiemann.semidefinite_of_splitBundle`, `HodgeRiemann.splitBundle_of_functional`:
  semidefiniteness from split bundles.
* `HodgeRiemann.exists_rat_combination`: positive combinations from rational ones.
-/

open Polynomial

namespace HodgeRiemann

variable {A : Type*} [CommRing A] [Algebra ℝ A] {L : LefschetzAlgebra A} {K R : Set A}

/-- The mixed Hodge–Riemann property from semidefiniteness on the test classes `R`. -/
theorem isMixedHR_of_semidefinite (hK : IsOpenCone L K) (hRK : R ⊆ K) {l₁ : A} (hl₁ : l₁ ∈ R)
    (hspan : ∀ v ∈ K, ∃ (n : ℕ) (q : Fin n → A) (c : Fin n → ℝ), (∀ r, q r ∈ R) ∧
      (∀ r, 0 < c r) ∧ v = ∑ r, c r • q r ∧ L.gr 1 ≤ Submodule.span ℝ (Set.range q))
    (hsemi : ∀ i j : ℕ, 2 * i + j = L.dim → ∀ l : Fin j → A, (∀ t, l t ∈ R) → ∀ x ∈ L.gr i,
      (∏ t, l t) * l₁ * x = 0 → 0 ≤ (-1) ^ i * L.deg ((∏ t, l t) * x * x)) :
    IsMixedHR L K 1 L.dim := by
  suffices H : ∀ (e : ℕ) (l : List A), (∀ a ∈ l, a ∈ R) → l.length + e = L.dim →
      IsMixedHR L K l.prod e by
    simpa using H L.dim [] (by simp) (by simp)
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
  intro w hw hwe
  have hwmem : w.prod ∈ L.gr w.length := L.list_prod_mem fun a ha => hK.subset (hRK (hw a ha))
  refine isMixedHR_of_point hK hwmem hwe (fun i j hij l hl x hx h0 => ?_) (hRK hl₁)
    fun i j hij x hx h0 => ?_
  · cases j with
    | zero => simpa using h0
    | succ p =>
      obtain ⟨n, q, c, hq, hc, hv, hgr⟩ := hspan _ (hl 0)
      set Q := ∏ u : Fin p, l u.succ with hQ
      rw [Fin.prod_univ_succ, ← hQ] at h0
      have hr : ∀ r, 0 ≤ (-1 : ℝ) ^ i * L.deg (q r * w.prod * Q * x * x) ∧
          (L.deg (q r * w.prod * Q * x * x) = 0 → q r * w.prod * x = 0) := fun r => by
        have h := ((ih (e - 1) (by omega) (q r :: w) (List.forall_mem_cons.2 ⟨hq r, hw⟩)
          (by rw [List.length_cons]; omega)) i p (by omega) (fun u => l u.succ) (fun u => hl _)
          x hx).2 (l 0) (hl 0) (by rw [List.prod_cons, ← hQ]; linear_combination q r * h0)
        rwa [List.prod_cons, ← hQ] at h
      have hsum : ∑ r, c r * ((-1 : ℝ) ^ i * L.deg (q r * w.prod * Q * x * x)) = 0 := by
        calc _ = (-1 : ℝ) ^ i * L.deg ((∑ r, c r • q r) * (w.prod * Q * x * x)) := by
              simp only [Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, smul_eq_mul,
                Finset.mul_sum, mul_assoc, mul_left_comm (c _)]
          _ = 0 := by
            rw [← hv, show l 0 * (w.prod * Q * x * x) = w.prod * (l 0 * Q) * x * x by ring, h0,
              zero_mul, map_zero, mul_zero]
      have hq0 : ∀ r, q r * w.prod * x = 0 := fun r => (hr r).2 <| by
        have h := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => mul_nonneg (hc r).le (hr r).1).1
          hsum r (Finset.mem_univ r)
        exact (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (hc r).ne')).resolve_left
          (pow_ne_zero _ (by norm_num))
      refine L.eq_zero_of_mul_gr_one (L.mul_mem hwmem hx) (by omega) fun v hv' => ?_
      have hle : Submodule.span ℝ (Set.range q) ≤
          LinearMap.ker (LinearMap.mulLeft ℝ (w.prod * x)) := by
        rw [Submodule.span_le]
        rintro _ ⟨r, rfl⟩
        simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.mulLeft_apply]
        linear_combination hq0 r
      exact LinearMap.mem_ker.1 (hle (hgr hv'))
  · have hprod : ∏ t, (w ++ List.replicate j l₁).get t = w.prod * l₁ ^ j := by
      rw [← List.prod_ofFn, List.ofFn_get, List.prod_append, List.prod_replicate]
    have h := hsemi i (w ++ List.replicate j l₁).length
      (by rw [List.length_append, List.length_replicate]; omega)
      (w ++ List.replicate j l₁).get (fun t => ?_) x hx (by rw [hprod, h0])
    · rwa [hprod] at h
    · rcases List.mem_append.1 ((w ++ List.replicate j l₁).get_mem t) with h | h
      · exact hw _ h
      · rw [List.eq_of_mem_replicate h]
        exact hl₁

/-- If the classes killed by `ζ` in the middle degree of split bundles have semidefinite squares,
a product of classes is semidefinite on its primitive classes.  The square of `y = f x` for the
quotient `f` of `∏ (ζ - l t)` by `ζ` has the fibre integral `f₀ x²`, where `f₀` is the coefficient
at `ζ`. -/
theorem semidefinite_of_splitBundle {i j : ℕ} {l : Fin j → A} {l₀ x : A}
    (hmid : ∀ s : ℝ, 0 < s → (∃ q : ℕ, s = ((q : ℝ) + 1)⁻¹) →
      0 ≤ (-1) ^ (i + j) * L.deg
        ((∏ t : Fin (j + 1), (X - C ((Fin.cons (s • l₀) l : Fin (j + 1) → A) t))).coeff 1 *
          x * x)) :
    0 ≤ (-1) ^ i * L.deg ((∏ t, l t) * x * x) := by
  have hP : ∀ s : ℝ,
      (∏ t : Fin (j + 1), (X - C ((Fin.cons (s • l₀) l : Fin (j + 1) → A) t))).coeff 1 =
      (-1) ^ j * ∏ t, l t - s • (l₀ * (∏ t, (X - C (l t))).coeff 1) := by
    intro s
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, sub_mul, coeff_sub, coeff_X_mul,
      coeff_C_mul, smul_mul_assoc]
    simp [coeff_zero_eq_eval_zero, eval_prod, Finset.prod_neg]
  set a := (-1 : ℝ) ^ i * L.deg ((∏ t, l t) * x * x) with ha
  set b := (-1 : ℝ) ^ (i + j) * L.deg (l₀ * (∏ t, (X - C (l t))).coeff 1 * x * x) with hb
  have hab : ∀ q : ℕ, 0 ≤ a - ((q : ℝ) + 1)⁻¹ * b := fun q => by
    have h := hmid _ (by positivity) ⟨q, rfl⟩
    rw [hP, sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, map_sub, map_smul, smul_eq_mul,
      show ((-1 : A) ^ j * ∏ t, l t) * x * x = ((-1 : ℝ) ^ j) • ((∏ t, l t) * x * x) by
        rw [Algebra.smul_def, map_pow, map_neg, map_one]; ring,
      map_smul, smul_eq_mul, mul_sub] at h
    have h₁ : (-1 : ℝ) ^ (i + j) * ((-1) ^ j * L.deg ((∏ t, l t) * x * x)) = a := by
      rw [ha, pow_add, mul_assoc, ← mul_assoc ((-1 : ℝ) ^ j), ← mul_pow]
      norm_num
    rw [h₁] at h
    convert h using 1
    rw [hb]
    ring
  by_contra hlt
  obtain ⟨q, hq⟩ := exists_nat_gt (|b| / -a)
  have h := hab q
  have h₂ := (div_lt_iff₀ (neg_pos.2 (not_le.1 hlt))).1 hq
  have h₃ : ((q : ℝ) + 1) * (a - ((q : ℝ) + 1)⁻¹ * b) = ((q : ℝ) + 1) * a - b := by
    field_simp
  have h₄ := mul_nonneg (show (0 : ℝ) ≤ (q : ℝ) + 1 by positivity) h
  rw [h₃] at h₄
  nlinarith [neg_abs_le b]

/-- A functional of the algebra `A[ζ] / ∏ (ζ - l t)` with semidefinite squares of the classes of
degree `i + j` killed by `ζ` gives the hypothesis of `semidefinite_of_splitBundle`. -/
theorem splitBundle_of_functional {i j : ℕ} {l : Fin (j + 1) → A} {x : A}
    (hl : ∀ t, l t ∈ L.gr 1) (hx : x ∈ L.gr i) (h0 : (∏ t, l t) * x = 0)
    (φ : A[X] →ₗ[ℝ] ℝ) (hker : ∀ f, φ ((∏ t, (X - C (l t))) * f) = 0)
    (htop : ∀ a, φ (C a * X ^ j) = L.deg a) (hlow : ∀ k < j, ∀ a, φ (C a * X ^ k) = 0)
    (hnonneg : ∀ y : A[X], y.natDegree ≤ j → (∀ k ≤ j, y.coeff k ∈ L.gr (i + j - k)) →
      ∏ t, (X - C (l t)) ∣ X * y → 0 ≤ (-1) ^ (i + j) * φ (y * y)) :
    0 ≤ (-1) ^ (i + j) * L.deg ((∏ t, (X - C (l t))).coeff 1 * x * x) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · have h0' : (∏ t, (X - C (l t))).coeff 1 * x * x = 0 := Subsingleton.elim _ _
    rw [h0', map_zero, mul_zero]
  set P := ∏ t, (X - C (l t)) with hP
  have hdeg : P.natDegree = j + 1 := by
    rw [hP, natDegree_prod_of_monic _ _ fun t _ => monic_X_sub_C _]
    simp
  have hmonic : P.Monic := monic_prod_X_sub_C _ _
  have hP0 : P.coeff 0 * x = 0 := by
    rw [coeff_zero_eq_eval_zero, hP, eval_prod]
    simp only [eval_sub, eval_X, eval_C, zero_sub, Finset.prod_neg, mul_assoc, h0, mul_zero]
  set y := P.divX * C x with hy
  have hmul : X * y = P * C x := by
    have h := congrArg (· * C x) (X_mul_divX_add P)
    simp only [add_mul, ← C_mul, hP0, C_0, add_zero, mul_assoc] at h
    exact h
  have hcoeff : ∀ k, y.coeff k = P.coeff (k + 1) * x := fun k => by
    rw [hy, coeff_mul_C, coeff_divX]
  have hydeg : y.natDegree ≤ j := natDegree_le_iff_coeff_eq_zero.2 fun k hk => by
    rw [hcoeff, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  have h := hnonneg y hydeg (fun k hk => ?_) ⟨C x, hmul⟩
  · have hφ : ∀ a, φ (y * C a) = L.deg (y.coeff j * a) := fun a => by
      rw [y.as_sum_range' (j + 1) (by omega), Finset.sum_mul, map_sum,
        Finset.sum_eq_single_of_mem j (Finset.self_mem_range_succ j) fun k hk hkj => ?_]
      · rw [← y.as_sum_range' (j + 1) (by omega), ← C_mul_X_pow_eq_monomial, mul_right_comm,
          ← C_mul, htop]
      · rw [← C_mul_X_pow_eq_monomial, mul_right_comm, ← C_mul,
          hlow k (by simp only [Finset.mem_range] at hk; omega)]
    have hsq : φ (y * y) = L.deg (P.coeff 1 * x * x) := by
      conv_lhs => arg 2; arg 2; rw [← X_mul_divX_add y]
      rw [mul_add, map_add, ← mul_assoc, mul_comm y X, hmul, mul_assoc, hker, zero_add, hφ,
        hcoeff, hcoeff]
      rw [← hdeg, coeff_natDegree, hmonic.leadingCoeff]
      ring_nf
    rwa [hsq] at h
  · rw [hcoeff, show i + j - k = j + 1 - (k + 1) + i by omega]
    exact L.mul_mem (L.coeff_prod_X_sub_C_mem hl (k + 1)) hx

/-- A positive combination of finitely many classes is one of the rational positive combinations
`w k + η ∑ w`, which have the same span. -/
theorem exists_rat_combination {n : ℕ} (w : Fin n → A) {c : Fin n → ℝ} (hc : ∀ k, 0 < c k) :
    ∃ (η : ℚ) (δ : Fin n → ℝ), 0 < η ∧ (∀ k, 0 < δ k) ∧
      ∑ k, c k • w k = ∑ k, δ k • (w k + (η : ℝ) • ∑ k', w k') ∧
      Submodule.span ℝ (Set.range w) ≤
        Submodule.span ℝ (Set.range fun k => w k + (η : ℝ) • ∑ k', w k') := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, 0, one_pos, fun k => k.elim0, by simp, by simp⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
  have hsum : 0 < ∑ k, c k := Finset.sum_pos (fun k _ => hc k) Finset.univ_nonempty
  obtain ⟨η, hη, hη'⟩ := exists_rat_btwn (div_pos (hc k₀) hsum)
  have hm : (0 : ℝ) < 1 + n * η := by positivity
  set S := ∑ k', w k' with hSdef
  set Δ := (η : ℝ) * ((∑ k, c k) / (1 + n * η)) with hΔ
  refine ⟨η, fun k => c k - Δ, by exact_mod_cast hη, fun k => ?_, ?_, ?_⟩
  · have h₁ : Δ ≤ η * ∑ k, c k := mul_le_mul_of_nonneg_left
      (div_le_self hsum.le (le_add_of_nonneg_right (by positivity))) hη.le
    have h₂ := (lt_div_iff₀ hsum).1 hη'
    linarith [hk₀ k (Finset.mem_univ k)]
  · have h₁ : (∑ k, (c k - Δ)) * η = Δ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hΔ]
      field_simp
      ring
    calc ∑ k, c k • w k = ∑ k, (c k - Δ) • w k + Δ • S := by
          rw [hSdef, Finset.smul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by rw [← add_smul, sub_add_cancel]
      _ = ∑ k, (c k - Δ) • (w k + (η : ℝ) • S) := by
          rw [show Δ • S = ∑ k, ((c k - Δ) * η) • S by rw [← Finset.sum_smul, ← Finset.sum_mul, h₁],
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by rw [smul_add, smul_smul]
  · have hmem : ∀ k, w k + (η : ℝ) • S ∈
        Submodule.span ℝ (Set.range fun k => w k + (η : ℝ) • S) :=
      fun k => Submodule.subset_span ⟨k, rfl⟩
    have h₁ : ((1 : ℝ) + n * η) • S = ∑ k, (w k + (η : ℝ) • S) := by
      simp [hSdef, Finset.sum_add_distrib, add_smul, mul_smul, Nat.cast_smul_eq_nsmul ℝ]
    have h₂ : S ∈ Submodule.span ℝ (Set.range fun k => w k + (η : ℝ) • S) := by
      have h := Submodule.smul_mem _ ((1 : ℝ) + n * η)⁻¹
        (Submodule.sum_mem (t := Finset.univ) _ fun k _ => hmem k)
      rwa [← h₁, inv_smul_smul₀ hm.ne'] at h
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    simpa using Submodule.sub_mem _ (hmem k) (Submodule.smul_mem _ (η : ℝ) h₂)

end HodgeRiemann
