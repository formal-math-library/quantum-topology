import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Base
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.RingTheory.Nakayama

/-!
# The local ring of rational functions regular at zero

The value at zero, congruences modulo `q`, sums of squares, and Nakayama's lemma over `A₀`.

## Main statements

* `Canon.CrystalLattice.regular_of_sum_sq`: a weighted sum of squares with weights congruent to
  one is regular only if every term is.
* `Canon.CrystalLattice.le_of_le_sup_qMul`: Nakayama's lemma.
-/

noncomputable section

open RatFunc

namespace Canon.CrystalLattice

/-! ### The value at zero -/

/-- The value at `q = 0` of an element of `A₀`, as a ring homomorphism. -/
def valueAtZero : regularAtZero →+* ℚ where
  toFun x := RatFunc.eval (RingHom.id ℚ) 0 (x : RatFunc ℚ)
  map_one' := by simp
  map_mul' x y := RatFunc.eval_mul _ _
    (by rw [Polynomial.eval₂_id]; exact x.2) (by rw [Polynomial.eval₂_id]; exact y.2)
  map_zero' := by simp
  map_add' x y := RatFunc.eval_add _ _
    (by rw [Polynomial.eval₂_id]; exact x.2) (by rw [Polynomial.eval₂_id]; exact y.2)

@[simp] lemma valueAtZero_qZero : valueAtZero qZero = 0 := RatFunc.eval_X _ _

@[simp] lemma valueAtZero_algebraMap (c : ℚ) :
    valueAtZero (algebraMap ℚ regularAtZero c) = c :=
  RingHom.congr_fun (RingHom.ext_rat (valueAtZero.comp (algebraMap ℚ regularAtZero))
    (RingHom.id ℚ)) c

lemma qZero_dvd_of_valueAtZero_eq_zero {x : regularAtZero} (hx : valueAtZero x = 0) :
    qZero ∣ x := by
  have h0 : (x : RatFunc ℚ).num.eval 0 = 0 := by
    have : (x : RatFunc ℚ).num.eval₂ (RingHom.id ℚ) 0 /
        (x : RatFunc ℚ).denom.eval₂ (RingHom.id ℚ) 0 = 0 := hx
    simp only [Polynomial.eval₂_id, div_eq_zero_iff] at this
    exact this.resolve_right x.2
  obtain ⟨p, hp⟩ : Polynomial.X ∣ (x : RatFunc ℚ).num := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, h0]
  have hy : algebraMap _ (RatFunc ℚ) p / algebraMap _ (RatFunc ℚ) (x : RatFunc ℚ).denom ∈
      regularAtZero := fun h => by
    obtain ⟨r, hr⟩ := RatFunc.denom_div_dvd p (x : RatFunc ℚ).denom
    exact x.2 (by rw [hr, Polynomial.eval_mul, h, zero_mul])
  refine ⟨⟨_, hy⟩, Subtype.ext ?_⟩
  conv_lhs => rw [← RatFunc.num_div_denom (x : RatFunc ℚ), hp, map_mul, RatFunc.algebraMap_X,
    mul_div_assoc]
  rfl

lemma algebraMap_mem_regularAtZero (p : Polynomial ℚ) :
    algebraMap _ (RatFunc ℚ) p ∈ regularAtZero := by
  change (algebraMap _ (RatFunc ℚ) p).denom.eval 0 ≠ 0
  simp

lemma C_mem_regularAtZero (c : ℚ) : algebraMap ℚ (RatFunc ℚ) c ∈ regularAtZero :=
  regularAtZero.algebraMap_mem c

lemma X_pow_mem_regularAtZero (k : ℕ) : (RatFunc.X : RatFunc ℚ) ^ k ∈ regularAtZero :=
  pow_mem X_mem_regularAtZero k

/-! ### Being a multiple of `q` -/

variable {x y : RatFunc ℚ}

lemma isSmall_iff : IsSmall x ↔ ∃ h : x ∈ regularAtZero, valueAtZero ⟨x, h⟩ = 0 := by
  constructor
  · intro h
    have e : x = ((qZero * ⟨_, h⟩ : regularAtZero) : RatFunc ℚ) :=
      (mul_div_cancel₀ x RatFunc.X_ne_zero).symm
    refine ⟨e ▸ Subtype.prop _, ?_⟩
    rw [show (⟨x, _⟩ : regularAtZero) = qZero * ⟨_, h⟩ from Subtype.ext e, map_mul,
      valueAtZero_qZero, zero_mul]
  · rintro ⟨h, hv⟩
    obtain ⟨z, hz⟩ := qZero_dvd_of_valueAtZero_eq_zero hv
    have e : x = RatFunc.X * (z : RatFunc ℚ) := congrArg Subtype.val hz
    change x / RatFunc.X ∈ regularAtZero
    rw [e, mul_div_cancel_left₀ _ RatFunc.X_ne_zero]
    exact z.2

lemma IsSmall.mem (h : IsSmall x) : x ∈ regularAtZero := (isSmall_iff.1 h).1

@[simp] lemma isSmall_zero : IsSmall 0 := by
  change (0 : RatFunc ℚ) / RatFunc.X ∈ regularAtZero
  rw [zero_div]
  exact zero_mem _

lemma IsSmall.add (hx : IsSmall x) (hy : IsSmall y) : IsSmall (x + y) := by
  change (x + y) / RatFunc.X ∈ regularAtZero
  rw [add_div]
  exact add_mem hx hy

lemma IsSmall.neg (hx : IsSmall x) : IsSmall (-x) := by
  change -x / RatFunc.X ∈ regularAtZero
  rw [neg_div]
  exact neg_mem hx

lemma IsSmall.sub (hx : IsSmall x) (hy : IsSmall y) : IsSmall (x - y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

lemma IsSmall.sum {σ : Type*} {s : Finset σ} {f : σ → RatFunc ℚ}
    (h : ∀ j ∈ s, IsSmall (f j)) : IsSmall (∑ j ∈ s, f j) :=
  Finset.sum_induction f IsSmall (fun _ _ => IsSmall.add) isSmall_zero h

lemma IsSmall.mul_right (hx : IsSmall x) (hy : y ∈ regularAtZero) : IsSmall (x * y) := by
  change x * y / RatFunc.X ∈ regularAtZero
  rw [mul_div_right_comm]
  exact mul_mem hx hy

lemma IsSmall.mul_left (hx : x ∈ regularAtZero) (hy : IsSmall y) : IsSmall (x * y) :=
  mul_comm y x ▸ hy.mul_right hx

lemma isSmall_X_mul (hx : x ∈ regularAtZero) : IsSmall (RatFunc.X * x) := by
  change RatFunc.X * x / RatFunc.X ∈ regularAtZero
  rwa [mul_div_cancel_left₀ _ RatFunc.X_ne_zero]

lemma isSmall_X_pow_mul {k : ℕ} (hk : 0 < k) (hx : x ∈ regularAtZero) :
    IsSmall (RatFunc.X ^ k * x) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ', mul_assoc]
  exact isSmall_X_mul (mul_mem (X_pow_mem_regularAtZero j) hx)

lemma isSmall_X_pow {k : ℕ} (hk : 0 < k) : IsSmall ((RatFunc.X : RatFunc ℚ) ^ k) :=
  mul_one ((RatFunc.X : RatFunc ℚ) ^ k) ▸ isSmall_X_pow_mul hk (one_mem _)

@[simp] lemma isSmall_algebraMap_iff {c : ℚ} : IsSmall (algebraMap ℚ (RatFunc ℚ) c) ↔ c = 0 :=
  ⟨fun h => by
    obtain ⟨hc, hv⟩ := isSmall_iff.1 h
    exact (valueAtZero_algebraMap c).symm.trans hv,
    fun h => by rw [h, map_zero]; exact isSmall_zero⟩

lemma not_isSmall_one : ¬IsSmall 1 := fun h =>
  one_ne_zero (isSmall_algebraMap_iff.1 (by rwa [map_one]))

lemma not_isSmall_of_sub_one (h : IsSmall (x - 1)) : ¬IsSmall x := fun hx =>
  not_isSmall_one (by simpa using hx.sub h)

/-- An element of `A₀` is congruent to a rational number modulo `q`. -/
lemma exists_sub_algebraMap_isSmall (hx : x ∈ regularAtZero) :
    ∃ c : ℚ, IsSmall (x - algebraMap ℚ (RatFunc ℚ) c) :=
  ⟨valueAtZero ⟨x, hx⟩, isSmall_iff.2 ⟨sub_mem hx (C_mem_regularAtZero _), by
    change valueAtZero ((⟨x, hx⟩ : regularAtZero) -
      algebraMap ℚ regularAtZero (valueAtZero ⟨x, hx⟩)) = 0
    rw [map_sub, valueAtZero_algebraMap, sub_self]⟩⟩

lemma mem_of_sub_one (h : IsSmall (x - 1)) : x ∈ regularAtZero :=
  sub_add_cancel x 1 ▸ add_mem h.mem (one_mem _)

lemma ne_zero_of_sub_one (h : IsSmall (x - 1)) : x ≠ 0 := fun e =>
  not_isSmall_of_sub_one h (e ▸ isSmall_zero)

lemma isSmall_mul_sub_one (hx : IsSmall (x - 1)) (hy : IsSmall (y - 1)) :
    IsSmall (x * y - 1) := by
  rw [show x * y - 1 = (x - 1) * y + (y - 1) by ring]
  exact (hx.mul_right (mem_of_sub_one hy)).add hy

/-- A rational function is regular at zero or its inverse is `q` times a regular one. -/
lemma mem_or_isSmall_inv (x : RatFunc ℚ) : x ∈ regularAtZero ∨ IsSmall x⁻¹ := by
  refine or_iff_not_imp_left.2 fun hx => ?_
  have hd : x.denom.eval 0 = 0 := not_not.1 hx
  have hn : x.num.eval 0 ≠ 0 := fun h => by
    obtain ⟨a, b, hab⟩ := RatFunc.isCoprime_num_denom x
    simpa [Polynomial.eval_add, Polynomial.eval_mul, h, hd] using congrArg (Polynomial.eval 0) hab
  obtain ⟨p, hp⟩ : Polynomial.X ∣ x.denom := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, hd]
  have hy : algebraMap _ (RatFunc ℚ) p / algebraMap _ (RatFunc ℚ) x.num ∈ regularAtZero :=
    fun h => by
      obtain ⟨r, hr⟩ := RatFunc.denom_div_dvd p x.num
      exact hn (by rw [hr, Polynomial.eval_mul, h, zero_mul])
  change x⁻¹ / RatFunc.X ∈ regularAtZero
  rw [show x⁻¹ = RatFunc.X * (algebraMap _ (RatFunc ℚ) p / algebraMap _ (RatFunc ℚ) x.num) by
    conv_lhs => rw [← RatFunc.num_div_denom x, inv_div, hp, map_mul, RatFunc.algebraMap_X,
      mul_div_assoc], mul_div_cancel_left₀ _ RatFunc.X_ne_zero]
  exact hy

lemma inv_mem_of_not_isSmall (h : ¬IsSmall x) : x⁻¹ ∈ regularAtZero :=
  (mem_or_isSmall_inv x⁻¹).resolve_right (by rwa [inv_inv])

lemma isSmall_inv_sub_one (h : IsSmall (x - 1)) : IsSmall (x⁻¹ - 1) := by
  have h0 := ne_zero_of_sub_one h
  rw [show x⁻¹ - 1 = -(x - 1) * x⁻¹ by field_simp; ring]
  exact h.neg.mul_right (inv_mem_of_not_isSmall (not_isSmall_of_sub_one h))

lemma isSmall_one_sub_X_pow_sub_one {k : ℕ} (hk : 0 < k) :
    IsSmall (1 - (RatFunc.X : RatFunc ℚ) ^ k - 1) := by
  rw [sub_sub_cancel_left]
  exact (isSmall_X_pow hk).neg

lemma isSmall_inv_one_sub_X_pow_sub_one {k : ℕ} (hk : 0 < k) :
    IsSmall ((1 - (RatFunc.X : RatFunc ℚ) ^ k)⁻¹ - 1) :=
  isSmall_inv_sub_one (isSmall_one_sub_X_pow_sub_one hk)

lemma isUnit_iff_valueAtZero_ne_zero (a : regularAtZero) : IsUnit a ↔ valueAtZero a ≠ 0 := by
  refine ⟨fun h => (h.map valueAtZero).ne_zero, fun h => ?_⟩
  have hs : ¬IsSmall (a : RatFunc ℚ) := fun hs => h (isSmall_iff.1 hs).2
  have h0 : (a : RatFunc ℚ) ≠ 0 := fun e => hs (e ▸ isSmall_zero)
  exact IsUnit.of_mul_eq_one ⟨_, inv_mem_of_not_isSmall hs⟩
    (Subtype.ext (mul_inv_cancel₀ h0))

/-! ### Poles -/

lemma exists_X_pow_mul_mem (x : RatFunc ℚ) : ∃ m : ℕ, RatFunc.X ^ m * x ∈ regularAtZero := by
  suffices key : ∀ p : Polynomial ℚ, p ≠ 0 →
      ∃ m : ℕ, (RatFunc.X : RatFunc ℚ) ^ m * (algebraMap _ (RatFunc ℚ) p)⁻¹ ∈ regularAtZero by
    obtain ⟨m, hm⟩ := key x.denom x.denom_ne_zero
    refine ⟨m, ?_⟩
    rw [← RatFunc.num_div_denom x, div_eq_mul_inv, mul_left_comm]
    exact mul_mem (algebraMap_mem_regularAtZero _) hm
  intro p hp
  obtain ⟨g, hg, hX⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  simp only [map_zero, sub_zero] at hg hX
  refine ⟨p.rootMultiplicity 0, ?_⟩
  generalize p.rootMultiplicity 0 = n at hg ⊢
  rw [hg, map_mul, map_pow, RatFunc.algebraMap_X, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero), one_mul]
  refine inv_mem_of_not_isSmall fun h => hX ?_
  rw [Polynomial.X_dvd_iff]
  obtain ⟨_, hv⟩ := isSmall_iff.1 h
  simpa [valueAtZero, RatFunc.eval_algebraMap] using hv

/-- A finite family is regular as soon as multiplying it by a power of `q` that makes it regular
makes it a family of multiples of `q`. -/
lemma mem_of_forall_isSmall_pow_mul {σ : Type*} {s : Finset σ} {c : σ → RatFunc ℚ}
    (h : ∀ m : ℕ, (∀ j ∈ s, RatFunc.X ^ (m + 1) * c j ∈ regularAtZero) →
      ∀ j ∈ s, IsSmall (RatFunc.X ^ (m + 1) * c j)) : ∀ j ∈ s, c j ∈ regularAtZero := by
  suffices key : ∀ m : ℕ, (∀ j ∈ s, RatFunc.X ^ m * c j ∈ regularAtZero) →
      ∀ j ∈ s, c j ∈ regularAtZero by
    choose m hm using fun j => exists_X_pow_mul_mem (c j)
    refine key (s.sup m) fun j hj => ?_
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := m) hj)
    rw [hd, add_comm, pow_add, mul_assoc]
    exact mul_mem (X_pow_mem_regularAtZero d) (hm j)
  intro m
  induction m with
  | zero => exact fun hm j hj => by simpa using hm j hj
  | succ m ih =>
    refine fun hm => ih fun j hj => ?_
    have hs : RatFunc.X ^ (m + 1) * c j / RatFunc.X ∈ regularAtZero := h m hm j hj
    rwa [pow_succ', mul_assoc, mul_div_cancel_left₀ _ RatFunc.X_ne_zero] at hs

/-- Only zero is divisible by every power of `q` in `A₀`. -/
lemma eq_zero_of_forall_pow_mul_mem
    (h : ∀ k : ℕ, ((RatFunc.X : RatFunc ℚ)⁻¹) ^ k * x ∈ regularAtZero) : x = 0 := by
  by_contra hx
  obtain ⟨m, hm⟩ := exists_X_pow_mul_mem x⁻¹
  refine not_isSmall_one ?_
  have e : (RatFunc.X : RatFunc ℚ) ^ (m + 1) * ((RatFunc.X⁻¹) ^ (m + 1) * x) * x⁻¹ = 1 := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ RatFunc.X_ne_zero, one_pow, one_mul,
      mul_inv_cancel₀ hx]
  rw [← e, show (RatFunc.X : RatFunc ℚ) ^ (m + 1) * ((RatFunc.X⁻¹) ^ (m + 1) * x) * x⁻¹ =
    RatFunc.X * (((RatFunc.X⁻¹) ^ (m + 1) * x) * (RatFunc.X ^ m * x⁻¹)) by ring]
  exact isSmall_X_mul (mul_mem (h (m + 1)) hm)

/-! ### Sums of squares -/

variable {σ : Type*} {s : Finset σ} {c x' : σ → RatFunc ℚ}

lemma isSmall_of_sum_sq_of_mem (hc : ∀ j ∈ s, IsSmall (c j - 1))
    (hx : ∀ j ∈ s, x' j ∈ regularAtZero) (h : IsSmall (∑ j ∈ s, c j * x' j ^ 2)) :
    ∀ j ∈ s, IsSmall (x' j) := by
  classical
  have h1 : IsSmall (∑ j ∈ s, x' j ^ 2) := by
    have h2 := h.sub (IsSmall.sum fun j hj => (hc j hj).mul_right (pow_mem (hx j hj) 2))
    rw [← Finset.sum_sub_distrib] at h2
    simpa [sub_mul] using h2
  intro j hj
  let y : σ → regularAtZero := fun l => if hl : l ∈ s then ⟨x' l, hx l hl⟩ else 0
  have hy : ∀ l ∈ s, ((y l : regularAtZero) : RatFunc ℚ) = x' l := fun l hl => by simp [y, hl]
  have hv : ∑ l ∈ s, valueAtZero (y l) ^ 2 = 0 := by
    obtain ⟨hm, hv⟩ := isSmall_iff.1 h1
    simp only [← map_pow, ← map_sum]
    rw [← hv]
    exact congrArg valueAtZero (Subtype.ext (by
      rw [AddSubmonoidClass.coe_finsetSum]
      exact Finset.sum_congr rfl fun l hl => by rw [SubmonoidClass.coe_pow, hy l hl]))
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => sq_nonneg _).1 hv j hj
  exact isSmall_iff.2 ⟨hx j hj, by
    rw [← pow_eq_zero_iff two_ne_zero, ← h0]
    exact congrArg (fun z => valueAtZero z ^ 2) (Subtype.ext (hy j hj).symm)⟩

/-- A weighted sum of squares with weights congruent to one is regular only if every term is. -/
lemma regular_of_sum_sq (hc : ∀ j ∈ s, IsSmall (c j - 1))
    (h : ∑ j ∈ s, c j * x' j ^ 2 ∈ regularAtZero) : ∀ j ∈ s, x' j ∈ regularAtZero :=
  mem_of_forall_isSmall_pow_mul fun m hm => isSmall_of_sum_sq_of_mem hc hm <| by
    rw [show ∑ j ∈ s, c j * (RatFunc.X ^ (m + 1) * x' j) ^ 2 =
        RatFunc.X ^ (2 * (m + 1)) * ∑ j ∈ s, c j * x' j ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
    exact isSmall_X_pow_mul (by omega) h

/-- A weighted sum of squares that is a multiple of `q` has only multiples of `q` as terms. -/
lemma isSmall_of_sum_sq (hc : ∀ j ∈ s, IsSmall (c j - 1))
    (h : IsSmall (∑ j ∈ s, c j * x' j ^ 2)) : ∀ j ∈ s, IsSmall (x' j) :=
  isSmall_of_sum_sq_of_mem hc (regular_of_sum_sq hc h.mem) h

/-! ### Multiples of `q` in a module -/

variable {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M] {L N : Submodule regularAtZero M}

lemma qMul_eq_smul (L : Submodule regularAtZero M) :
    qMul L = Ideal.span {qZero} • L := by
  ext v
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists, mem_qMul]
  refine ⟨fun h => ⟨_, h, ?_⟩, ?_⟩
  · exact smul_inv_smul₀ (RatFunc.X_ne_zero : (RatFunc.X : RatFunc ℚ) ≠ 0) v
  · rintro ⟨w, hw, rfl⟩
    rw [show qZero • w = (RatFunc.X : RatFunc ℚ) • w from rfl, inv_smul_smul₀ RatFunc.X_ne_zero]
    exact hw

lemma qMul_le (L : Submodule regularAtZero M) : qMul L ≤ L := by
  rw [qMul_eq_smul]
  exact Submodule.smul_le_right

lemma qMul_mono (h : L ≤ N) : qMul L ≤ qMul N := fun _ hv => h hv

lemma smul_mem_qMul_of_isSmall {a : RatFunc ℚ} (ha : IsSmall a) {v : M} (hv : v ∈ L) :
    a • v ∈ qMul L := by
  rw [mem_qMul, smul_smul]
  exact L.smul_mem ⟨_, show RatFunc.X⁻¹ * a ∈ regularAtZero by
    rw [mul_comm, ← div_eq_mul_inv]; exact ha⟩ hv

lemma smul_mem_of_mem {a : RatFunc ℚ} (ha : a ∈ regularAtZero) {v : M} (hv : v ∈ L) :
    a • v ∈ L :=
  L.smul_mem ⟨a, ha⟩ hv

lemma map_mem_qMul {M' : Type*} [AddCommGroup M'] [Module (RatFunc ℚ) M']
    {L' : Submodule regularAtZero M'} (f : M →ₗ[RatFunc ℚ] M') (hf : ∀ v ∈ L, f v ∈ L') {v : M}
    (hv : v ∈ qMul L) : f v ∈ qMul L' := by
  rw [mem_qMul, ← map_smul]
  exact hf _ hv

lemma reduce_eq_zero_iff {v : L} : reduce v = 0 ↔ (v : M) ∈ qMul L := by
  have e : (Ideal.span {qZero} • ⊤ : Submodule regularAtZero L).map L.subtype =
      Ideal.span {qZero} • L := by rw [Submodule.map_smul'', Submodule.map_subtype_top]
  rw [reduce, Submodule.Quotient.mk_eq_zero, qMul_eq_smul, ← e,
    show (v : M) = L.subtype v from rfl, Submodule.mem_map]
  exact ⟨fun h => ⟨v, h, rfl⟩, fun ⟨u, hu, he⟩ => by rwa [← Subtype.ext he]⟩

lemma reduce_eq_reduce_iff {v w : L} : reduce v = reduce w ↔ (v : M) - w ∈ qMul L := by
  rw [← sub_eq_zero, ← Submodule.coe_sub, ← reduce_eq_zero_iff]
  rfl

/-- Nakayama's lemma over `A₀`. -/
lemma le_of_le_sup_qMul (hN : N.FG) (h : N ≤ L ⊔ qMul N) : N ≤ L := by
  refine Submodule.le_of_le_smul_of_le_jacobson_bot hN ?_ (qMul_eq_smul N ▸ h)
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_jacobson_bot]
  intro y
  rw [isUnit_iff_valueAtZero_ne_zero]
  simp

end Canon.CrystalLattice

end
