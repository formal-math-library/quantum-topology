import Canon.Lemmas.QuantumAffine.AdjointIntegrable
import Canon.Lemmas.QuantumAffine.CategoryO.Relations

/-!
# The negative part of the Borel algebra

Inside an algebra with a map `π` from the quantum affine algebra at central charge one, the
products of iterated brackets of the `x⁻_{i,m}`, `m ≥ 1`, with the `x⁻_{l,0}` span a graded algebra.
It is stable under the `h_{a,r}`, `r ≥ 1`, and raising by an `x⁺_{i,0}` lands in it times the
polynomials in the `h_{a,r}`.

## Main statements

* `QuantumGroup.QuantumAffine.CategoryO.h_commutator_mem`: stability under the `h_{a,r}`.
* `QuantumGroup.QuantumAffine.CategoryO.adRaise_mem_negCartan`: the effect of raising.
-/

open Module

namespace QuantumAffine

open QuantumGroup

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The value of the conjugation. -/
theorem adCartan_apply (k : Aˣ) (y : A) : adCartan k y = (k : A) * y * ((k⁻¹ : Aˣ) : A) := rfl

/-- Lowering kills the identity. -/
theorem adLower_one (f : A) (k : Aˣ) : adLower f k 1 = 0 := by
  simp [adLower_apply]

/-- Raising kills the identity. -/
theorem adRaise_one (e : A) (k : Aˣ) : adRaise e k 1 = 0 := by
  simp [adRaise_apply]

variable {I : Type} [Fintype I] {C : CartanDatum I} {v : I → ℂˣ} {k : I → Aˣ} {μ : I → ℤ} {y : A}

/-- Conjugating a weight vector scales it. -/
theorem conj_of_mem_adWeight (hy : y ∈ adWeight C v k μ) (i : I) :
    (k i : A) * y * ((k i)⁻¹ : Aˣ) = ((v i ^ C.toWeight μ i : ℂˣ) : ℂ) • y := by
  rw [mem_adWeight.1 hy i, smul_mul_assoc, Units.mul_inv_cancel_right]

/-- Conjugating a weight vector the other way scales it by the inverse. -/
theorem inv_conj_of_mem_adWeight (hy : y ∈ adWeight C v k μ) (i : I) :
    ((k i)⁻¹ : Aˣ) * y * (k i : A) = (((v i ^ C.toWeight μ i)⁻¹ : ℂˣ) : ℂ) • y := by
  rw [inv_mul_smul (mem_adWeight.1 hy i), smul_mul_assoc, Units.inv_mul_cancel_right]

end QuantumAffine

namespace QuantumGroup.QuantumAffine.CategoryO

open _root_.QuantumAffine

variable {I : Type} [DecidableEq I] {C : CartanDatum I} {q : ℂˣ} {A : Type*} [Ring A] [Algebra ℂ A]
  (π : QuantumAffine C q →ₐ[ℂ] A)

/-- The homogeneous products of iterated brackets of the `x⁻_{i,m}`, `m ≥ 1`, with the `x⁻_{l,0}`:
`NegMonomial π β n y` says that `y` is one of weight `-β` and degree `n`. -/
inductive NegMonomial : (I → ℕ) → ℕ → A → Prop
  | one : NegMonomial 0 0 1
  | gen (i : I) (m : ℕ) : NegMonomial (Pi.single i 1) (m + 1) (π (x C q (-1) i ((m + 1 : ℕ) : ℤ)))
  | down (l : I) {β : I → ℕ} {n : ℕ} {y : A} : NegMonomial β n y →
      NegMonomial (β + Pi.single l 1) n (adLower (π (x C q (-1) l 0)) (kImage π l) y)
  | mul {β γ : I → ℕ} {m n : ℕ} {y z : A} : NegMonomial β m y → NegMonomial γ n z →
      NegMonomial (β + γ) (m + n) (y * z)

/-- The negative vectors of weight `-β` and degree `n`. -/
def negPart (β : I → ℕ) (n : ℕ) : Submodule ℂ A :=
  Submodule.span ℂ {y | NegMonomial π β n y}

/-- The negative vectors. -/
def negative : Submodule ℂ A :=
  Submodule.span ℂ {y | ∃ β n, NegMonomial π β n y}

/-- The polynomials in the `h_{a,r}`, `r ≥ 1`. -/
noncomputable def cartanZero : Subalgebra ℂ A :=
  Algebra.adjoin ℂ (Set.range fun p : I × ℕ => π (h C q p.1 ⟨((p.2 + 1 : ℕ) : ℤ), by omega⟩))

/-- The negative vectors times the polynomials in the `h_{a,r}`. -/
noncomputable def negCartan : Submodule ℂ A :=
  negative π * Subalgebra.toSubmodule (cartanZero π)

variable {π}

/-- A homogeneous part is negative. -/
theorem negPart_le (β : I → ℕ) (n : ℕ) : negPart π β n ≤ negative π :=
  Submodule.span_mono fun _ hy => ⟨β, n, hy⟩

/-- The identity is negative. -/
theorem one_mem_negative : (1 : A) ∈ negative π :=
  Submodule.subset_span ⟨_, _, NegMonomial.one⟩

/-- The homogeneous parts multiply. -/
theorem mul_mem_negPart {β γ : I → ℕ} {m n : ℕ} {y z : A} (hy : y ∈ negPart π β m)
    (hz : z ∈ negPart π γ n) : y * z ∈ negPart π (β + γ) (m + n) := by
  have h := Submodule.mul_mem_mul hy hz
  rw [negPart, negPart, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact ha.mul hb

/-- The negative vectors multiply. -/
theorem mul_mem_negative {y z : A} (hy : y ∈ negative π) (hz : z ∈ negative π) :
    y * z ∈ negative π := by
  have h := Submodule.mul_mem_mul hy hz
  rw [negative, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨a, ⟨β, m, ha⟩, b, ⟨γ, n, hb⟩, rfl⟩
  exact ⟨_, _, ha.mul hb⟩

/-- Lowering a homogeneous part. -/
theorem adLower_mem_negPart (l : I) {β : I → ℕ} {n : ℕ} {y : A} (hy : y ∈ negPart π β n) :
    adLower (π (x C q (-1) l 0)) (kImage π l) y ∈ negPart π (β + Pi.single l 1) n :=
  (Submodule.span_le.2 fun _ hz => Submodule.subset_span (NegMonomial.down l hz) :
    negPart π β n ≤ (negPart π (β + Pi.single l 1) n).comap _) hy

/-- Lowering the negative vectors. -/
theorem adLower_mem_negative (l : I) {y : A} (hy : y ∈ negative π) :
    adLower (π (x C q (-1) l 0)) (kImage π l) y ∈ negative π :=
  (Submodule.span_le.2 fun _ ⟨_, _, hz⟩ => Submodule.subset_span ⟨_, _, hz.down l⟩ :
    negative π ≤ (negative π).comap _) hy

section Weights

variable [Fintype I]

/-- A monomial has the weight `-β`. -/
theorem NegMonomial.mem_adWeight {β : I → ℕ} {n : ℕ} {y : A} (h : NegMonomial π β n y) :
    y ∈ adWeight C (qPow C q) (kImage π) (-fun i => (β i : ℤ)) := by
  induction h with
  | one =>
    rw [_root_.QuantumAffine.mem_adWeight]
    intro i
    simp [C.toWeight_zero, show (fun _ : I => (0 : ℤ)) = 0 from rfl]
  | gen i m =>
    have h := map_x_mem_adWeight π (-1) i ((m + 1 : ℕ) : ℤ)
    convert h using 2
    funext j
    rcases eq_or_ne j i with rfl | hj <;> simp [*]
  | down l _ ih =>
    convert (chevalleyTriples π).adLower_mem l ih using 2
    funext j
    rcases eq_or_ne j l with rfl | hj <;> simp [*]; ring
  | mul _ _ ih ih' =>
    convert mul_mem_adWeight ih ih' using 2
    funext j
    simp; ring

/-- A homogeneous part has the weight `-β`. -/
theorem negPart_le_adWeight (β : I → ℕ) (n : ℕ) :
    negPart π β n ≤ adWeight C (qPow C q) (kImage π) (-fun i => (β i : ℤ)) :=
  Submodule.span_le.2 fun _ h => h.mem_adWeight

/-- The negative vectors are stable under conjugation. -/
theorem inv_conj_mem_negative (i : I) {y : A} (hy : y ∈ negative π) :
    ((kImage π i)⁻¹ : Aˣ) * y * (kImage π i : A) ∈ negative π := by
  refine (Submodule.span_le.2 fun z hz => ?_ : negative π ≤ (negative π).comap
    (LinearMap.mulRight ℂ (kImage π i : A) ∘ₗ
      LinearMap.mulLeft ℂ (((kImage π i)⁻¹ : Aˣ) : A))) hy
  obtain ⟨β, n, h⟩ := hz
  show ((kImage π i)⁻¹ : Aˣ) * z * (kImage π i : A) ∈ negative π
  rw [inv_conj_of_mem_adWeight h.mem_adWeight i]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, n, h⟩)

end Weights

/-- A monomial of degree zero has weight zero and is a scalar, or is zero. -/
theorem NegMonomial.degree_zero {β : I → ℕ} {n : ℕ} {y : A} (h : NegMonomial π β n y)
    (hn : n = 0) : (β = 0 ∧ ∃ c : ℂ, y = c • 1) ∨ y = 0 := by
  induction h with
  | one => exact .inl ⟨rfl, 1, (one_smul ℂ 1).symm⟩
  | gen i m => omega
  | down l _ ih =>
    right
    rcases ih hn with ⟨-, c, rfl⟩ | rfl
    · rw [map_smul, adLower_one, smul_zero]
    · exact map_zero _
  | mul _ _ ih ih' =>
    rcases ih (by omega) with ⟨rfl, c, rfl⟩ | rfl
    · rcases ih' (by omega) with ⟨rfl, c', rfl⟩ | rfl
      · exact .inl ⟨add_zero 0, c * c', by rw [smul_one_mul, smul_smul]⟩
      · exact .inr (mul_zero _)
    · exact .inr (zero_mul _)

/-- A family plus a simple one is not zero. -/
theorem add_single_ne_zero (β : I → ℕ) (l : I) : β + Pi.single l 1 ≠ 0 := fun h => by
  simpa using congrFun h l

/-- A monomial of weight zero is the identity. -/
theorem NegMonomial.eq_one {β : I → ℕ} {n : ℕ} {y : A} (h : NegMonomial π β n y) (hβ : β = 0) :
    n = 0 ∧ y = 1 := by
  induction h with
  | one => exact ⟨rfl, rfl⟩
  | gen i m => exact absurd (congrFun hβ i) (by simp)
  | down l _ _ => exact absurd hβ (add_single_ne_zero _ l)
  | mul _ _ ih ih' =>
    obtain ⟨hβ, hγ⟩ := add_eq_zero.1 hβ
    obtain ⟨rfl, rfl⟩ := ih hβ
    obtain ⟨rfl, rfl⟩ := ih' hγ
    exact ⟨rfl, one_mul 1⟩

variable (hπ : π (cHalf C q 1) = 1)
include hπ

/-- The `h_{a,r}`, `r ≥ 1`, shift the degree by `r`. -/
theorem h_commutator_mem [Fintype I] (a : I) (r : ℕ) {β : I → ℕ} {n : ℕ} {y : A}
    (hy : y ∈ negPart π β n) :
    π (h C q a ⟨((r + 1 : ℕ) : ℤ), by omega⟩) * y -
      y * π (h C q a ⟨((r + 1 : ℕ) : ℤ), by omega⟩) ∈ negPart π β (n + (r + 1)) := by
  set H := π (h C q a ⟨((r + 1 : ℕ) : ℤ), by omega⟩) with hH
  suffices key : ∀ {β : I → ℕ} {n : ℕ} {y : A}, NegMonomial π β n y →
      H * y - y * H ∈ negPart π β (n + (r + 1)) from
    (Submodule.span_le.2 fun _ hz => key hz : negPart π β n ≤
      (negPart π β (n + (r + 1))).comap (LinearMap.mulLeft ℂ H - LinearMap.mulRight ℂ H)) hy
  intro β n y h
  induction h with
  | one => simp
  | gen i m =>
    rw [hH, map_h_commutator_x hπ]
    refine Submodule.smul_mem _ _ ?_
    rw [show ((r + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ) = ((r + m + 1 + 1 : ℕ) : ℤ) by push_cast; ring,
      show m + 1 + (r + 1) = r + m + 1 + 1 by omega]
    exact Submodule.subset_span (NegMonomial.gen i _)
  | @down l β n y hy ih =>
    set f := π (x C q (-1) l 0) with hf
    set K := kImage π l with hK
    have hk : Commute H (K : A) := by
      rw [hH, hK, kImage_val, Commute, SemiconjBy, ← map_mul, ← map_mul, k_mul_h_comm]
    have hHf : H * f - f * H =
        ((((-1 : ℤˣ) : ℤ) : ℂ) * (((r + 1 : ℕ) : ℤ) : ℂ)⁻¹ *
          qInt (qPow C q a) (((r + 1 : ℕ) : ℤ) * C.cartan a l)) •
            π (x C q (-1) l ((r + 1 : ℕ) : ℤ)) := by
      rw [hH, hf, map_h_commutator_x hπ, add_zero]
    have key : H * adLower f K y - adLower f K y * H = adLower f K (H * y - y * H) +
        ((H * f - f * H) * y - ((K⁻¹ : Aˣ) : A) * y * ((K : A) * (H * f - f * H))) := by
      have e1 : ∀ z : A, H * (((K⁻¹ : Aˣ) : A) * z) = ((K⁻¹ : Aˣ) : A) * (H * z) := fun z => by
        rw [← mul_assoc, hk.units_inv_right.eq, mul_assoc]
      have e2 : ∀ z : A, H * ((K : A) * z) = (K : A) * (H * z) := fun z => by
        rw [← mul_assoc, hk.eq, mul_assoc]
      simp only [adLower_apply, mul_sub, sub_mul, mul_assoc, e1, e2]
      abel
    rw [key]
    refine add_mem ?_ ?_
    · exact adLower_mem_negPart l ih
    · have hx : π (x C q (-1) l ((r + 1 : ℕ) : ℤ)) ∈ negPart π (Pi.single l 1) (r + 1) :=
        Submodule.subset_span (NegMonomial.gen l r)
      have hy' : y ∈ negPart π β n := Submodule.subset_span hy
      rw [← mul_assoc, inv_conj_of_mem_adWeight hy.mem_adWeight l, hHf]
      refine sub_mem ?_ ?_
      · rw [smul_mul_assoc, add_comm β, add_comm n]
        exact Submodule.smul_mem _ _ (mul_mem_negPart hx hy')
      · rw [smul_mul_assoc, mul_smul_comm]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (mul_mem_negPart hy' hx))
  | @mul β γ m n y z hy hz ih ih' =>
    rw [show H * (y * z) - y * z * H = (H * y - y * H) * z + y * (H * z - z * H) by
      simp only [mul_sub, sub_mul, mul_assoc]; abel]
    refine add_mem ?_ ?_
    · rw [show m + n + (r + 1) = m + (r + 1) + n by omega]
      exact mul_mem_negPart ih (Submodule.subset_span hz)
    · rw [show m + n + (r + 1) = m + (n + (r + 1)) by omega]
      exact mul_mem_negPart (Submodule.subset_span hy) ih'

/-- The polynomials in the `h_{a,r}` pass the negative vectors. -/
theorem cartanZero_mul_mem [Fintype I] {a y : A} (ha : a ∈ cartanZero π) (hy : y ∈ negative π) :
    a * y ∈ negCartan π := by
  suffices key : ∀ {a : A}, a ∈ cartanZero π → ∀ z ∈ negCartan π, a * z ∈ negCartan π by
    refine key ha y ?_
    simpa [negCartan] using Submodule.mul_mem_mul hy
        ((Subalgebra.mem_toSubmodule _).2 (one_mem (cartanZero π)))
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨⟨i, r⟩, rfl⟩ := ha
    intro z hz
    refine Submodule.mul_induction_on hz (fun y hy b hb => ?_)
      fun y z hy hz => by rw [mul_add]; exact add_mem hy hz
    ·
      refine (Submodule.span_le.2 fun w hw => ?_ : negative π ≤ (negCartan π).comap
        (LinearMap.mulLeft ℂ (π (h C q i ⟨((r + 1 : ℕ) : ℤ), by omega⟩)) ∘ₗ
          LinearMap.mulRight ℂ b)) hy
      obtain ⟨β, n, hw⟩ := hw
      show π (h C q i ⟨((r + 1 : ℕ) : ℤ), _⟩) * (w * b) ∈ negCartan π
      set H := π (h C q i ⟨((r + 1 : ℕ) : ℤ), by omega⟩) with hH
      rw [← mul_assoc, show H * w = (H * w - w * H) + w * H by abel, add_mul]
      refine add_mem (Submodule.mul_mem_mul (negPart_le _ _
        (h_commutator_mem hπ i r (Submodule.subset_span hw))) hb) ?_
      rw [mul_assoc]
      exact Submodule.mul_mem_mul (Submodule.subset_span ⟨β, n, hw⟩)
        ((Subalgebra.mem_toSubmodule _).2
        (mul_mem (Algebra.subset_adjoin ⟨(i, r), rfl⟩) ((Subalgebra.mem_toSubmodule _).1 hb)))
  | algebraMap c =>
    intro z hz
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hz
  | add a b _ _ iha ihb =>
    intro z hz
    rw [add_mul]
    exact add_mem (iha z hz) (ihb z hz)
  | mul a b _ _ iha ihb =>
    intro z hz
    rw [mul_assoc]
    exact iha _ (ihb z hz)

/-- The negative vectors times the polynomials in the `h_{a,r}` multiply. -/
theorem mul_mem_negCartan [Fintype I] {y z : A} (hy : y ∈ negCartan π) (hz : z ∈ negCartan π) :
    y * z ∈ negCartan π := by
  refine Submodule.mul_induction_on hy (fun y hy a ha => ?_)
    fun y y' hy hy' => by rw [add_mul]; exact add_mem hy hy'
  refine Submodule.mul_induction_on hz (fun z hz b hb => ?_)
    fun z z' hz hz' => by rw [mul_add]; exact add_mem hz hz'
  rw [show y * a * (z * b) = y * (a * z) * b by simp only [mul_assoc]]
  refine Submodule.mul_induction_on (cartanZero_mul_mem hπ ((Subalgebra.mem_toSubmodule _).1 ha) hz)
    (fun w hw c hc => ?_) fun w w' hw hw' => by rw [mul_add, add_mul]; exact add_mem hw hw'
  rw [← mul_assoc, mul_assoc (y * w)]
  exact Submodule.mul_mem_mul (mul_mem_negative hy hw) ((Subalgebra.mem_toSubmodule _).2
    (mul_mem ((Subalgebra.mem_toSubmodule _).1 hc) ((Subalgebra.mem_toSubmodule _).1 hb)))

omit hπ in
/-- A negative vector is a negative vector times `1`. -/
theorem negative_le_negCartan : negative π ≤ negCartan π := fun y hy => by
  simpa [negCartan] using Submodule.mul_mem_mul hy
    ((Subalgebra.mem_toSubmodule _).2 (one_mem (cartanZero π)))

omit hπ in
/-- The polynomials in the `h_{a,r}` are among the negative vectors times them. -/
theorem cartanZero_le_negCartan {a : A} (ha : a ∈ cartanZero π) : a ∈ negCartan π := by
  simpa [negCartan] using Submodule.mul_mem_mul one_mem_negative
    ((Subalgebra.mem_toSubmodule _).2 ha)

/-- Lowering a polynomial in the `h_{a,r}`. -/
theorem adLower_cartanZero_mem [Fintype I] (l : I) {a : A} (ha : a ∈ cartanZero π) :
    adLower (π (x C q (-1) l 0)) (kImage π l) a ∈ negCartan π := by
  suffices key : adLower (π (x C q (-1) l 0)) (kImage π l) a ∈ negCartan π ∧
      Commute a (kImage π l : A) from key.1
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨⟨i, r⟩, rfl⟩ := ha
    have hk : Commute (π (h C q i ⟨((r + 1 : ℕ) : ℤ), by omega⟩)) (kImage π l : A) := by
      rw [kImage_val, Commute, SemiconjBy, ← map_mul, ← map_mul, k_mul_h_comm]
    refine ⟨?_, hk⟩
    rw [adLower_apply, ← mul_assoc, mul_assoc (((kImage π l)⁻¹ : Aˣ) : A), hk.eq, ← mul_assoc,
      Units.inv_mul, one_mul, ← neg_sub, map_h_commutator_x hπ, add_zero]
    exact neg_mem (Submodule.smul_mem _ _ (negative_le_negCartan
      (Submodule.subset_span ⟨_, _, NegMonomial.gen l r⟩)))
  | algebraMap c =>
    refine ⟨?_, Algebra.commutes c _⟩
    rw [Algebra.algebraMap_eq_smul_one, map_smul, adLower_one, smul_zero]
    exact zero_mem _
  | add a b _ _ iha ihb => exact ⟨by rw [map_add]; exact add_mem iha.1 ihb.1, iha.2.add_left ihb.2⟩
  | mul a b ha' hb' iha ihb =>
    refine ⟨?_, iha.2.mul_left ihb.2⟩
    rw [adLower_mul, adCartan_apply, inv_inv, mul_assoc (((kImage π l)⁻¹ : Aˣ) : A), iha.2.eq,
      Units.inv_mul_cancel_left]
    exact add_mem (mul_mem_negCartan hπ iha.1 (cartanZero_le_negCartan hb'))
      (mul_mem_negCartan hπ (cartanZero_le_negCartan ha') ihb.1)

/-- Lowering the negative vectors times the polynomials in the `h_{a,r}`. -/
theorem adLower_mem_negCartan [Fintype I] (l : I) {y : A} (hy : y ∈ negCartan π) :
    adLower (π (x C q (-1) l 0)) (kImage π l) y ∈ negCartan π := by
  refine Submodule.mul_induction_on hy (fun y hy a ha => ?_)
    fun y z hy hz => by rw [map_add]; exact add_mem hy hz
  · rw [adLower_mul, adCartan_apply, inv_inv]
    exact add_mem (Submodule.mul_mem_mul (adLower_mem_negative l hy) ha)
      (mul_mem_negCartan hπ (negative_le_negCartan (inv_conj_mem_negative l hy))
        (adLower_cartanZero_mem hπ l ha))

omit [DecidableEq I] hπ in
/-- `k_i⁻¹ φ^+_{i,m}` is a polynomial in the `h_{i,r}`. -/
theorem inv_kImage_mul_phi_mem (i : I) (m : ℕ) :
    ((kImage π i)⁻¹ : Aˣ) * π (phi C q 1 i (m : ℤ)) ∈ cartanZero π := by
  rw [phi, freePhi, if_pos (by simp), map_mul, map_mul, map_expCoeff, map_expCoeff]
  rw [show π (mk C q (freeK 1 i)) = (kImage π i : A) from rfl, Units.inv_mul_cancel_left]
  refine expCoeff_mem _ (fun n => ?_) _
  rcases n with - | n
  · simp
  · rw [dif_neg n.succ_ne_zero, map_smul, map_smul]
    refine Subalgebra.smul_mem _ ?_ _
    refine Algebra.subset_adjoin ⟨(i, n), ?_⟩
    simp [h]

/-- **Raising the negative vectors.** -/
theorem adRaise_mem_negCartan [Fintype I] (i : I) {y : A} (hy : y ∈ negative π) :
    adRaise (π (x C q 1 i 0)) (kImage π i) y ∈ negCartan π := by
  suffices key : ∀ {β : I → ℕ} {n : ℕ} {y : A}, NegMonomial π β n y →
      adRaise (π (x C q 1 i 0)) (kImage π i) y ∈ negCartan π from
    (Submodule.span_le.2 fun _ ⟨_, _, hz⟩ => key hz :
      negative π ≤ (negCartan π).comap _) hy
  intro β n y h
  induction h with
  | one => rw [adRaise_one]; exact zero_mem _
  | gen j m =>
    rw [adRaise_apply]
    rcases eq_or_ne i j with rfl | hij
    · rw [map_x_commutator hπ, phi_eq_zero i (s := -1) (by simp; omega), map_zero, sub_zero,
        zero_add, smul_mul_assoc]
      refine Submodule.smul_mem _ _ (cartanZero_le_negCartan ?_)
      have hk : Commute (π (phi C q 1 i ((m + 1 : ℕ) : ℤ))) (((kImage π i)⁻¹ : Aˣ) : A) := by
        rw [kImage_inv_val, ← phi_zero (-1) i]
        exact map_phi_comm hπ _ _ _ _ _ _
      rw [hk.eq]
      exact inv_kImage_mul_phi_mem i (m + 1)
    · rw [← map_mul, ← map_mul, x_mul_x_of_ne hij, sub_self, zero_mul]
      exact zero_mem _
  | @down l β n y hy ih =>
    rw [sub_eq_iff_eq_add'.1 ((chevalleyTriples π).adRaise_adLower i l y)]
    refine add_mem (adLower_mem_negCartan hπ l ih) ?_
    rw [(chevalleyTriples π).comm i l, ← neg_sub (π (x C q 1 i 0) * π (x C q (-1) l 0)),
      (chevalleyTriples π).comm i l]
    rcases eq_or_ne i l with rfl | hil
    · rw [if_pos rfl]
      simp only [smul_mul_assoc, mul_smul_comm, mul_neg, neg_mul, sub_mul, mul_sub,
        Units.mul_inv_cancel_right, conj_of_mem_adWeight hy.mem_adWeight i]
      rw [inv_mul_smul (mem_adWeight.1 hy.mem_adWeight i)]
      simp only [smul_mul_assoc, mul_assoc _ _ (kImage π i : A), Units.inv_mul, mul_one]
      convert (negCartan π).smul_mem (((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ *
        (((qPow C q i ^ C.toWeight (-fun j => (β j : ℤ)) i : ℂˣ) : ℂ) -
          (((qPow C q i ^ C.toWeight (-fun j => (β j : ℤ)) i)⁻¹ : ℂˣ) : ℂ)))
        (negative_le_negCartan (Submodule.subset_span ⟨β, n, hy⟩)) using 1
      module
    · rw [if_neg hil]
      simp
  | @mul β γ m n y z hy hz ih ih' =>
    rw [adRaise_mul, adCartan_apply, conj_of_mem_adWeight hz.mem_adWeight i]
    refine add_mem (mul_mem_negCartan hπ ih (negative_le_negCartan
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, n, hz⟩)))) ?_
    exact mul_mem_negCartan hπ (negative_le_negCartan (Submodule.subset_span ⟨β, m, hy⟩)) ih'

end QuantumGroup.QuantumAffine.CategoryO
