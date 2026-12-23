import Canon.Lemmas.QuantumAffine.CategoryO.Negative

/-!
# Brackets of raising currents with negative vectors

For a negative vector `y` of weight `-β` and degree `n`, the bracket `[x⁺_{p,r}, y] k_p⁻¹`,
`r ≥ 0`, is a combination, the same for every `r`, of products `a ψ_{p,r+s} b`: here
`ψ_{p,t} = φ⁺_{p,t} k_p⁻¹` and `a`, `b` are negative vectors whose weights add to `-β + α_p` and
whose degrees add to `n - s`, and `s` is at least minus the height of `β`.

## Main statements

* `QuantumGroup.QuantumAffine.CategoryO.exists_bracket_eq`: the normal form.
-/

open Module

namespace QuantumAffine

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Raising and lowering by two weight vectors commute up to their commutator. -/
theorem adRaise_adLower_of_weights {e f : A} {k K : Aˣ} {c : ℂˣ} (hk : Commute k K)
    (he : (K : A) * e = (c : ℂ) • (e * (K : A)))
    (hf : (k : A) * f = ((c⁻¹ : ℂˣ) : ℂ) • (f * (k : A))) (y : A) :
    adRaise e k (adLower f K y) - adLower f K (adRaise e k y) =
      (e * f - f * e) * y * ((k⁻¹ : Aˣ) : A) +
        ((K⁻¹ : Aˣ) : A) * y * (K : A) * (f * e - e * f) * ((k⁻¹ : Aˣ) : A) := by
  have hKe : ∀ z : A, ((K⁻¹ : Aˣ) : A) * (e * z) =
      ((c⁻¹ : ℂˣ) : ℂ) • (e * (((K⁻¹ : Aˣ) : A) * z)) := fun z => by
    rw [← mul_assoc, inv_mul_smul he, smul_mul_assoc, mul_assoc]
  have hek : ∀ z : A, e * ((K : A) * z) = ((c⁻¹ : ℂˣ) : ℂ) • ((K : A) * (e * z)) := fun z => by
    rw [← mul_assoc (K : A), he, smul_mul_assoc, smul_smul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_smul, mul_assoc]
  have hKf : ((k⁻¹ : Aˣ) : A) * ((K : A) * f) = (c : ℂ) • ((K : A) * (f * ((k⁻¹ : Aˣ) : A))) := by
    rw [← mul_assoc, ← Units.val_mul, hk.inv_left.eq, Units.val_mul, mul_assoc, inv_mul_smul hf,
      mul_smul_comm, inv_inv]
  simp only [adRaise_apply, adLower_apply, mul_sub, sub_mul, mul_assoc]
  simp only [hKe, hek, hKf, mul_smul_comm, smul_smul, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, one_smul]
  abel

end QuantumAffine

namespace QuantumGroup.QuantumAffine.CategoryO

open _root_.QuantumAffine

variable {I : Type} [DecidableEq I] {C : CartanDatum I} {q : ℂˣ} {A : Type*} [Ring A] [Algebra ℂ A]
  (π : QuantumAffine C q →ₐ[ℂ] A)

/-- The element `φ⁺_{p,t} k_p⁻¹`, zero for `t < 0`. -/
noncomputable def psi (p : I) (t : ℤ) : A :=
  π (phi C q 1 p t) * ((kImage π p)⁻¹ : Aˣ)

/-- The families `r ↦ a ψ_{p,r+s} b` that occur in the bracket with a vector of weight `-β` and
degree `n`. -/
def bracketTerms [Fintype I] (p : I) (β : I → ℕ) (n : ℕ) : Set (ℤ → A) :=
  {F | ∃ (β₁ β₂ : I → ℕ) (n₁ n₂ : ℕ) (s : ℤ) (a b : A), a ∈ negPart π β₁ n₁ ∧
    b ∈ negPart π β₂ n₂ ∧ β₁ + β₂ + Pi.single p 1 = β ∧ (n₁ : ℤ) + n₂ + s = n ∧
    -((∑ i, β i : ℕ) : ℤ) ≤ s ∧
    F = fun r => a * psi π p (r + s) * b}

variable {π}

omit [DecidableEq I] in
/-- `ψ_{p,t}` vanishes in negative degrees. -/
theorem psi_eq_zero (p : I) {t : ℤ} (ht : t < 0) : psi π p t = 0 := by
  rw [psi, phi_eq_zero p (by simpa using ht), map_zero, zero_mul]

omit [DecidableEq I] in
/-- `ψ_{p,0} = 1`. -/
@[simp]
theorem psi_zero (p : I) : psi π p 0 = 1 := by
  rw [psi, phi_zero, ← kImage_val, Units.mul_inv]

omit [DecidableEq I] in
/-- `φ⁺_{p,t} = ψ_{p,t} k_p`. -/
theorem psi_mul_kImage (p : I) (t : ℤ) : psi π p t * (kImage π p : A) = π (phi C q 1 p t) := by
  rw [psi, Units.inv_mul_cancel_right]

section

variable [Fintype I]

omit [DecidableEq I] in
/-- Heights add. -/
theorem height_add (β γ : I → ℕ) : ∑ i, (β + γ) i = (∑ i, β i) + ∑ i, γ i := by
  simp [Finset.sum_add_distrib]

/-- A simple root has height one. -/
theorem height_single (l : I) : ∑ i, (Pi.single l 1 : I → ℕ) i = 1 := by
  simp

/-- A right factor moves a family of terms. -/
theorem mul_bracketTerms_mem {p : I} {β γ : I → ℕ} {n m : ℕ} {F : ℤ → A} {z : A}
    (hF : F ∈ Submodule.span ℂ (bracketTerms π p β n)) (hz : z ∈ negPart π γ m) :
    (fun r => F r * z) ∈ Submodule.span ℂ (bracketTerms π p (β + γ) (n + m)) := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨β₁, β₂, n₁, n₂, s, a, b, ha, hb, hβ, hn, hs, rfl⟩ := hF
    refine Submodule.subset_span ⟨β₁, β₂ + γ, n₁, n₂ + m, s, a, b * z, ha, mul_mem_negPart hb hz,
      ?_, by push_cast; omega, by rw [height_add]; omega,
      by funext r; simp only [mul_assoc]⟩
    rw [← hβ]; abel
  | zero => simp only [Pi.zero_apply, zero_mul]; exact zero_mem _
  | add F G _ _ hF hG =>
    simp only [Pi.add_apply, add_mul]
    exact add_mem hF hG
  | smul c F _ hF =>
    simp only [Pi.smul_apply, smul_mul_assoc]
    exact Submodule.smul_mem _ c hF

/-- A left factor moves a family of terms. -/
theorem bracketTerms_mul_mem {p : I} {β γ : I → ℕ} {n m : ℕ} {F : ℤ → A} {y : A}
    (hy : y ∈ negPart π β n) (hF : F ∈ Submodule.span ℂ (bracketTerms π p γ m)) :
    (fun r => y * F r) ∈ Submodule.span ℂ (bracketTerms π p (β + γ) (n + m)) := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨β₁, β₂, n₁, n₂, s, a, b, ha, hb, hβ, hn, hs, rfl⟩ := hF
    refine Submodule.subset_span ⟨β + β₁, β₂, n + n₁, n₂, s, y * a, b, mul_mem_negPart hy ha, hb,
      ?_, by push_cast; omega, by rw [height_add]; omega,
      by funext r; simp only [mul_assoc]⟩
    rw [← hβ]; abel
  | zero => simp only [Pi.zero_apply, mul_zero]; exact zero_mem _
  | add F G _ _ hF hG =>
    simp only [Pi.add_apply, mul_add]
    exact add_mem hF hG
  | smul c F _ hF =>
    simp only [Pi.smul_apply, mul_smul_comm]
    exact Submodule.smul_mem _ c hF

omit [Fintype I] [DecidableEq I] in
/-- The `ψ_{p,t}` commute with the zero modes. -/
theorem psi_commute_kImage (hπ : π (cHalf C q 1) = 1) (p l : I) (t : ℤ) :
    Commute (psi π p t) (kImage π l : A) := by
  refine Commute.mul_left ?_ ?_
  · rw [kImage_val, ← phi_zero 1 l]
    exact map_phi_comm hπ _ _ _ _ _ _
  · exact ((kImage_comm π p l).inv_left).map (Units.coeHom A)

omit [Fintype I] [DecidableEq I] in
/-- **Lowering `ψ_{p,t}` shifts the degree by one.** -/
theorem adLower_psi (hπ : π (cHalf C q 1) = 1) (l p : I) (t : ℤ) :
    adLower (π (x C q (-1) l 0)) (kImage π l) (psi π p t) =
      ((qPow C q p ^ C.cartan p l : ℂˣ) : ℂ) • (π (x C q (-1) l 1) * psi π p (t - 1)) -
        ((qPow C q p ^ (-C.cartan p l) : ℂˣ) : ℂ) • (psi π p (t - 1) * π (x C q (-1) l 1)) := by
  set c : ℂˣ := qPow C q p ^ (-C.cartan p l) with hc
  have hk : ∀ r, (kImage π p : A) * π (x C q (-1) l r) =
      (c : ℂ) • (π (x C q (-1) l r) * (kImage π p : A)) := fun r => by
    rw [hc, kImage_val, ← map_mul, k_mul_x, map_smul, map_mul]
    simp
  have hex : π (phi C q 1 p t) * π (x C q (-1) l 0) -
        (c : ℂ) • (π (phi C q 1 p (t - 1)) * π (x C q (-1) l 1)) =
      (c : ℂ) • (π (x C q (-1) l 0) * π (phi C q 1 p t)) -
        π (x C q (-1) l 1) * π (phi C q 1 p (t - 1)) := by
    have h := map_phi_exchange hπ (-1) p l (t - 1) 0
    rw [sub_add_cancel, zero_add] at h
    simpa [hc] using h
  simp only [← psi_mul_kImage, mul_assoc, hk, mul_smul_comm] at hex
  have h2 := congrArg (fun z => z * (((kImage π p)⁻¹ : Aˣ) : A)) hex
  simp only [sub_mul, smul_mul_assoc, mul_assoc, Units.mul_inv, mul_one, smul_smul] at h2
  rw [adLower_apply, mul_assoc ((kImage π l)⁻¹ : Aˣ).val, ← mul_assoc (psi π p t),
    (psi_commute_kImage hπ p l t).eq, mul_assoc, Units.inv_mul_cancel_left]
  have hci : ((qPow C q p ^ C.cartan p l : ℂˣ) : ℂ) = (c : ℂ)⁻¹ := by
    rw [hc, zpow_neg, Units.val_inv_eq_inv_val, inv_inv]
  rw [hci]
  have hne : (c : ℂ) ≠ 0 := c.ne_zero
  linear_combination (norm := skip) (-(c : ℂ)⁻¹) • h2
  simp only [smul_sub, smul_smul, neg_mul, ← mul_assoc (c : ℂ)⁻¹, inv_mul_cancel₀ hne, one_mul]
  module

/-- Lowering moves a family of terms. -/
theorem adLower_bracketTerms_mem (hπ : π (cHalf C q 1) = 1) (l : I) {p : I} {β : I → ℕ} {n : ℕ}
    {F : ℤ → A} (hF : F ∈ Submodule.span ℂ (bracketTerms π p β n)) :
    (fun r => adLower (π (x C q (-1) l 0)) (kImage π l) (F r)) ∈
      Submodule.span ℂ (bracketTerms π p (β + Pi.single l 1) n) := by
  induction hF using Submodule.span_induction with
  | zero => simp only [Pi.zero_apply, map_zero]; exact zero_mem _
  | add F G _ _ hF hG =>
    simp only [Pi.add_apply, map_add]
    exact add_mem hF hG
  | smul c F _ hF =>
    simp only [Pi.smul_apply, map_smul]
    exact Submodule.smul_mem _ c hF
  | mem F hF =>
    obtain ⟨β₁, β₂, n₁, n₂, s, a, b, ha, hb, hβ, hn, hs, rfl⟩ := hF
    have hconj := inv_conj_of_mem_adWeight (negPart_le_adWeight β₁ n₁ ha) l
    have hx : π (x C q (-1) l 1) ∈ negPart π (Pi.single l 1) 1 := by
      have h := NegMonomial.gen (π := π) l 0
      simp only [zero_add, Nat.cast_one] at h
      exact Submodule.subset_span h
    have hK : ∀ t, ((kImage π l)⁻¹ : Aˣ) * psi π p t * (kImage π l : A) = psi π p t := fun t => by
      rw [mul_assoc, (psi_commute_kImage hπ p l t).eq, Units.inv_mul_cancel_left]
    set ω := ((qPow C q l ^ C.toWeight (-fun i => (β₁ i : ℤ)) l)⁻¹ : ℂˣ)
    have key : (fun r => adLower (π (x C q (-1) l 0)) (kImage π l) (a * psi π p (r + s) * b)) =
        (fun r => adLower (π (x C q (-1) l 0)) (kImage π l) a * psi π p (r + s) * b) +
        ((ω : ℂ) * ((qPow C q p ^ C.cartan p l : ℂˣ) : ℂ)) •
          (fun r => a * π (x C q (-1) l 1) * psi π p (r + (s - 1)) * b) -
        ((ω : ℂ) * ((qPow C q p ^ (-C.cartan p l) : ℂˣ) : ℂ)) •
          (fun r => a * psi π p (r + (s - 1)) * (π (x C q (-1) l 1) * b)) +
        (ω : ℂ) • (fun r => a * psi π p (r + s) *
          adLower (π (x C q (-1) l 0)) (kImage π l) b) := by
      funext r
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, ← add_sub_assoc]
      rw [adLower_mul, adLower_mul, adCartan_apply, adCartan_apply, inv_inv, adLower_psi hπ, hconj,
        show ((kImage π l)⁻¹ : Aˣ) * (a * psi π p (r + s)) * (kImage π l : A) =
          (((kImage π l)⁻¹ : Aˣ) * a * (kImage π l : A)) *
            (((kImage π l)⁻¹ : Aˣ) * psi π p (r + s) * (kImage π l : A)) by
          simp only [mul_assoc, Units.mul_inv_cancel_left],
        hconj, hK]
      simp only [add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
        mul_assoc]
      module
    rw [key]
    refine add_mem (sub_mem (add_mem ?_ ?_) ?_) ?_
    · refine Submodule.subset_span ⟨β₁ + Pi.single l 1, β₂, n₁, n₂, s, _, b,
        adLower_mem_negPart l ha, hb, ?_, hn, by rw [height_add, height_single]; omega, rfl⟩
      rw [← hβ]; abel
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨β₁ + Pi.single l 1, β₂, n₁ + 1, n₂,
        s - 1, _, b, mul_mem_negPart ha hx, hb, ?_, by push_cast; omega,
        by rw [height_add, height_single]; omega, rfl⟩)
      rw [← hβ]; abel
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨β₁, Pi.single l 1 + β₂, n₁, 1 + n₂,
        s - 1, a, _, ha, mul_mem_negPart hx hb, ?_, by push_cast; omega,
        by rw [height_add, height_single]; omega, rfl⟩)
      rw [← hβ]; abel
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨β₁, β₂ + Pi.single l 1, n₁, n₂, s, a,
        _, ha, adLower_mem_negPart l hb, ?_, hn, by rw [height_add, height_single]; omega, rfl⟩)
      rw [← hβ]; abel

omit [DecidableEq I] in
/-- The commutator of `x⁺_{p,r}`, `r ≥ 0`, and `x⁻_{p,0}` moves a weight vector into `ψ_{p,r}`. -/
theorem commutator_conj (hπ : π (cHalf C q 1) = 1) (p : I) (r : ℕ) {μ : I → ℤ} {y : A}
    (hy : y ∈ adWeight C (qPow C q) (kImage π) μ) :
    (π (x C q 1 p (r : ℤ)) * π (x C q (-1) p 0) - π (x C q (-1) p 0) * π (x C q 1 p (r : ℤ))) *
          y * (((kImage π p)⁻¹ : Aˣ) : A) +
        ((kImage π p)⁻¹ : Aˣ) * y * (kImage π p : A) *
          (π (x C q (-1) p 0) * π (x C q 1 p (r : ℤ)) -
            π (x C q 1 p (r : ℤ)) * π (x C q (-1) p 0)) * (((kImage π p)⁻¹ : Aˣ) : A) =
      ((qPow C q p : ℂ) - ((qPow C q p)⁻¹ : ℂˣ))⁻¹ •
        (((qPow C q p ^ C.toWeight μ p : ℂˣ) : ℂ) • (psi π p (r : ℤ) * y) -
          (((qPow C q p ^ C.toWeight μ p)⁻¹ : ℂˣ) : ℂ) • (y * psi π p (r : ℤ))) := by
  rw [← neg_sub (π (x C q 1 p (r : ℤ)) * π (x C q (-1) p 0)), map_x_commutator hπ, add_zero,
    inv_conj_of_mem_adWeight hy p]
  rcases r with - | r
  · simp only [Nat.cast_zero, phi_zero, psi_zero, ← kImage_inv_val, ← kImage_val, one_mul, mul_one,
      smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, sub_mul, mul_sub,
      Units.mul_inv_cancel_right,
      conj_of_mem_adWeight hy p]
    rw [inv_mul_smul (mem_adWeight.1 hy p), smul_mul_assoc, mul_assoc y]
    module
  · rw [phi_eq_zero p (s := -1) (n := ((r + 1 : ℕ) : ℤ)) (by simp; omega), map_zero, sub_zero,
      ← psi_mul_kImage]
    simp only [smul_mul_assoc, mul_smul_comm, mul_neg, neg_mul, mul_assoc]
    rw [show (kImage π p : A) * (y * (((kImage π p)⁻¹ : Aˣ) : A)) =
      ((qPow C q p ^ C.toWeight μ p : ℂˣ) : ℂ) • y by rw [← mul_assoc, conj_of_mem_adWeight hy p]]
    simp only [mul_smul_comm, Units.mul_inv, mul_one]
    module

/-- **The normal form of the bracket.** -/
theorem exists_bracket_eq (hπ : π (cHalf C q 1) = 1) (p : I) {β : I → ℕ} {n : ℕ} {y : A}
    (hy : y ∈ negPart π β n) :
    ∃ F ∈ Submodule.span ℂ (bracketTerms π p β n), ∀ r : ℕ,
      adRaise (π (x C q 1 p (r : ℤ))) (kImage π p) y = F r := by
  induction hy using Submodule.span_induction with
  | zero => exact ⟨0, zero_mem _, fun r => map_zero _⟩
  | add y z _ _ hy hz =>
    obtain ⟨F, hF, hFr⟩ := hy
    obtain ⟨G, hG, hGr⟩ := hz
    exact ⟨F + G, add_mem hF hG, fun r => by rw [map_add, hFr, hGr, Pi.add_apply]⟩
  | smul c y _ hy =>
    obtain ⟨F, hF, hFr⟩ := hy
    exact ⟨c • F, Submodule.smul_mem _ c hF, fun r => by rw [map_smul, hFr, Pi.smul_apply]⟩
  | mem y hy =>
    induction hy with
    | one => exact ⟨0, zero_mem _, fun r => by rw [adRaise_one, Pi.zero_apply]⟩
    | gen j m =>
      rcases eq_or_ne p j with rfl | hpj
      · refine ⟨((qPow C q p : ℂ) - ((qPow C q p)⁻¹ : ℂˣ))⁻¹ •
          fun r => 1 * psi π p (r + ((m + 1 : ℕ) : ℤ)) * 1,
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, 0, 0, 0, ((m + 1 : ℕ) : ℤ), 1, 1,
            Submodule.subset_span NegMonomial.one, Submodule.subset_span NegMonomial.one,
            by simp, by simp, by rw [height_single]; omega, rfl⟩), fun r => ?_⟩
        rw [adRaise_apply, map_x_commutator hπ, phi_eq_zero p (s := -1) (by simp; omega),
          map_zero, sub_zero, smul_mul_assoc, Pi.smul_apply, one_mul, mul_one, psi]
      · refine ⟨0, zero_mem _, fun r => ?_⟩
        rw [adRaise_apply, ← map_mul, ← map_mul, x_mul_x_of_ne hpj, sub_self, zero_mul,
          Pi.zero_apply]
    | @mul β γ m n y z hy hz ih ih' =>
      obtain ⟨F, hF, hFr⟩ := ih
      obtain ⟨G, hG, hGr⟩ := ih'
      refine ⟨((qPow C q p ^ C.toWeight (-fun i => (γ i : ℤ)) p : ℂˣ) : ℂ) • (fun r => F r * z) +
          fun r => y * G r, add_mem (Submodule.smul_mem _ _
            (mul_bracketTerms_mem hF (Submodule.subset_span hz)))
          (bracketTerms_mul_mem (Submodule.subset_span hy) hG), fun r => ?_⟩
      rw [adRaise_mul, adCartan_apply, conj_of_mem_adWeight hz.mem_adWeight p, hFr, hGr,
          mul_smul_comm]
      rfl
    | @down l β n y hy ih =>
      obtain ⟨F, hF, hFr⟩ := ih
      have hweight : ∀ r : ℤ, adRaise (π (x C q 1 p r)) (kImage π p)
          (adLower (π (x C q (-1) l 0)) (kImage π l) y) -
          adLower (π (x C q (-1) l 0)) (kImage π l) (adRaise (π (x C q 1 p r)) (kImage π p) y) =
          (π (x C q 1 p r) * π (x C q (-1) l 0) - π (x C q (-1) l 0) * π (x C q 1 p r)) * y *
              (((kImage π p)⁻¹ : Aˣ) : A) +
            ((kImage π l)⁻¹ : Aˣ) * y * (kImage π l : A) *
              (π (x C q (-1) l 0) * π (x C q 1 p r) - π (x C q 1 p r) * π (x C q (-1) l 0)) *
                (((kImage π p)⁻¹ : Aˣ) : A) := fun r => by
        refine adRaise_adLower_of_weights (c := qPow C q l ^ C.cartan l p) (kImage_comm π p l)
          ?_ ?_ y
        · rw [kImage_val, ← map_mul, k_mul_x, map_smul, map_mul]; simp
        · rw [kImage_val, ← map_mul, k_mul_x, map_smul, map_mul, Units.val_neg,
            Units.val_one, neg_one_mul, zpow_neg, ← qPow_zpow_cartan l p]
      rcases eq_or_ne p l with rfl | hpl
      · refine ⟨(fun r => adLower (π (x C q (-1) p 0)) (kImage π p) (F r)) +
          ((qPow C q p : ℂ) - ((qPow C q p)⁻¹ : ℂˣ))⁻¹ •
            ((((qPow C q p ^ C.toWeight (-fun i => (β i : ℤ)) p : ℂˣ) : ℂ)) •
              (fun r => 1 * psi π p (r + 0) * y) -
            ((((qPow C q p ^ C.toWeight (-fun i => (β i : ℤ)) p)⁻¹ : ℂˣ) : ℂ)) •
              (fun r => y * psi π p (r + 0) * 1)),
          add_mem (adLower_bracketTerms_mem hπ p hF) (Submodule.smul_mem _ _ (sub_mem
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, β, 0, n, 0, 1, y,
              Submodule.subset_span NegMonomial.one, Submodule.subset_span hy,
              by simp, by simp, by omega, rfl⟩))
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, 0, n, 0, 0, y, 1,
              Submodule.subset_span hy, Submodule.subset_span NegMonomial.one,
              by simp, by simp, by omega, rfl⟩)))), fun r => ?_⟩
        rw [sub_eq_iff_eq_add'.1 (hweight (r : ℤ)), hFr, commutator_conj hπ p r hy.mem_adWeight]
        simp
      · refine ⟨fun r => adLower (π (x C q (-1) l 0)) (kImage π l) (F r),
          adLower_bracketTerms_mem hπ l hF, fun r => ?_⟩
        rw [sub_eq_iff_eq_add'.1 (hweight (r : ℤ)), hFr]
        have h := congrArg π (x_mul_x_of_ne (C := C) (q := q) hpl (r : ℤ) 0)
        rw [map_mul, map_mul] at h
        simp [h]

end

end QuantumGroup.QuantumAffine.CategoryO
