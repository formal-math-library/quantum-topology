import Canon.Lie.NormalisedInvariantForm
import Canon.Lie.Casimir.Sanity
import Canon.QuantumGroup.DefiningForm.Sanity
import Canon.Lemmas.Lie.NormalisedCasimir
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for the normalised invariant form of a simple Lie algebra and its Casimir tensor

* The form: invariance in Mathlib's form `LinearMap.BilinForm.lieInvariant`; the values
  `B (e i) (f i) = 1 / d i` and `B (h i) (h j) = a i j / d i` for relatively prime symmetrizers
  `d i`, which the form determines.
* The tensor: it is `∑ a, x a ⊗ x' a` for every basis `x` and the family `x'` dual to it for the
  form, whatever the basis; it is the one tensor whose contraction with `B · z` is `z`; it is
  symmetric, invariant, not zero, and the form determines it.
* The scale: no other multiple of a normalised invariant form is one.
* The link with the invariant form that defines the quantum group,
  `QuantumGroup.IsDefiningForm`, which is the normalised invariant form.
* `sl₂`, over every field of characteristic zero and over `ℂ`: the trace form with the tensor
  `e ⊗ f + f ⊗ e + (1 / 2) h ⊗ h` is the pair and there is no other; other multiples of the
  form, the form zero, the form `tr (x yᵀ)`, which is not invariant, and other tensors, among
  them the Casimir tensor of the Killing form, are not.
* `sp₄`, of type `B₂ = C₂`, where the Cartan matrix is not symmetric: half the trace form is the
  normalised invariant form, with twice the Casimir tensor of the trace form; the symmetrizers
  are `(1, 2)`, so that `B (e 0) (f 0) = 1` and `B (e 1) (f 1) = 1 / 2`.
-/

namespace LieAlgebra.Basis

namespace NormalisedFormAndCasimirSanity

open scoped TensorProduct

section General

variable {ι K g : Type*} [Fintype ι] [Field K] [CharZero K] [LieRing g] [LieAlgebra K g]
  [LieAlgebra.IsSimple K g] [FiniteDimensional K g] {H : LieSubalgebra K g}
  {b : LieAlgebra.Basis ι H} {B : LinearMap.BilinForm K g} {t : g ⊗[K] g}

/-- A normalised invariant form is symmetric. -/
theorem isSymm (h : IsNormalisedFormAndCasimir b B t) : B.IsSymm :=
  h.1

/-- A normalised invariant form is nondegenerate. -/
theorem nondegenerate (h : IsNormalisedFormAndCasimir b B t) : B.Nondegenerate :=
  h.2.1

/-- A normalised invariant form is invariant in the sense of Mathlib,
`B ⁅x, y⁆ z = -B y ⁅x, z⁆`. -/
theorem lieInvariant (h : IsNormalisedFormAndCasimir b B t) : B.lieInvariant g :=
  (B.lieInvariant_iff_forall_apply_lie).2 h.2.2.1

/-- The numbers `B (e i) (f i)` of a normalised invariant form are not zero. -/
theorem apply_e_f_ne_zero (h : IsNormalisedFormAndCasimir b B t) (i : ι) :
    B (b.e i) (b.f i) ≠ 0 := by
  obtain ⟨-, -, -, ⟨d, -, -, hn⟩, -⟩ := h
  intro e
  have := hn i
  rw [e, mul_zero] at this
  exact zero_ne_one this

/-- **The symmetrizers of a normalised invariant form are determined by the form**: there is
one family of positive integers with `d i * B (e i) (f i) = 1`, and it is a family of relatively
prime integers that symmetrize the Cartan matrix. -/
theorem existsUnique_symmetrizer (h : IsNormalisedFormAndCasimir b B t) :
    ∃! d : ι → ℕ+, ∀ i, (d i : K) * B (b.e i) (b.f i) = 1 := by
  obtain ⟨-, -, -, ⟨d, -, -, hn⟩, -⟩ := id h
  refine ⟨d, hn, fun d' hn' => funext fun i => PNat.eq ?_⟩
  have h1 : ((d' i : ℕ) : K) = (d i : ℕ) :=
    mul_right_cancel₀ (apply_e_f_ne_zero h i) ((hn' i).trans (hn i).symm)
  exact_mod_cast h1

/-- The values on the coroots: `B (h i) (h j) = a j i / d i`, with `a j i = α_i (h j)` and
relatively prime symmetrizers `d i`; on the diagonal `B (h i) (h i) = 2 / d i`. -/
theorem exists_apply_h_h (h : IsNormalisedFormAndCasimir b B t) :
    ∃ d : ι → ℕ+, (∀ m : ℕ, (∀ i, m ∣ d i) → m = 1) ∧
      (∀ i j, (d i : K) * B (b.h i) (b.h j) = b.A i j) ∧
        ∀ i, (d i : K) * B (b.h i) (b.h i) = 2 := by
  obtain ⟨-, -, -, ⟨d, hd, -, hn⟩, -⟩ := id h
  have key : ∀ i j, (d i : K) * B (b.h i) (b.h j) = b.A i j := fun i j => by
    have h1 : B (b.h i) (b.h j) = (b.A i j : K) * B (b.e i) (b.f i) := by
      rw [(isSymm h).eq]
      exact QuantumGroup.DefiningFormSanity.apply_h_h_of_lieInvariant (b := b)
        (lieInvariant h) j i
    rw [h1, mul_left_comm, hn i, mul_one]
  refine ⟨d, hd, key, fun i => ?_⟩
  rw [key i i, b.cast_A_diag]

/-- **The formula of the page**: the Casimir tensor is `∑ a, x a ⊗ x' a` for every basis `x` of
the Lie algebra and the family `x'` dual to it for the form, `B (x a) (x' c) = δ a c`. -/
theorem eq_sum_tmul (h : IsNormalisedFormAndCasimir b B t) {α : Type*} [Fintype α]
    [DecidableEq α] (x : Module.Basis α K g) (x' : α → g)
    (hx : ∀ a c, B (x a) (x' c) = if a = c then 1 else 0) : t = ∑ a, x a ⊗ₜ[K] x' a := by
  rw [h.2.2.2.2]
  exact LieAlgebra.casimirTensor_eq_sum B x x' hx

/-- **The sum does not depend on the basis**: two bases with their dual families for a
normalised invariant form give the same tensor. -/
theorem sum_tmul_eq_sum_tmul (h : IsNormalisedFormAndCasimir b B t) {α β : Type*} [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β] (x : Module.Basis α K g) (x' : α → g)
    (hx : ∀ a c, B (x a) (x' c) = if a = c then 1 else 0) (y : Module.Basis β K g) (y' : β → g)
    (hy : ∀ a c, B (y a) (y' c) = if a = c then 1 else 0) :
    ∑ a, x a ⊗ₜ[K] x' a = ∑ a, y a ⊗ₜ[K] y' a :=
  (eq_sum_tmul h x x' hx).symm.trans (eq_sum_tmul h y y' hy)

/-- Every basis has its dual basis for a normalised invariant form, the dual basis of Mathlib:
the Casimir tensor is `∑ a, x a ⊗ x' a` for this basis `x'`. -/
theorem eq_sum_tmul_dualBasis (h : IsNormalisedFormAndCasimir b B t) {α : Type*} [Fintype α]
    [DecidableEq α] (x : Module.Basis α K g) :
    t = ∑ a, x a ⊗ₜ[K] B.dualBasis (nondegenerate h) x a :=
  eq_sum_tmul h x _ fun a c => by
    rw [(isSymm h).eq, LinearMap.BilinForm.apply_dualBasis_left]

/-- **The Casimir tensor is dual to the form**: the contraction of its first factor with the
linear form `B · z` is `z`. -/
theorem lid_rTensor_flip (h : IsNormalisedFormAndCasimir b B t) (z : g) :
    TensorProduct.lid K g (LinearMap.rTensor g (B.flip z) t) = z := by
  rw [h.2.2.2.2]
  exact LieAlgebra.lid_rTensor_flip_casimirTensor B
    (LieAlgebra.bijective_of_nondegenerate (nondegenerate h)) z

/-- The Casimir tensor is the only tensor whose contraction with every linear form `B · z` in
the first factor is `z`. -/
theorem eq_of_forall_lid_rTensor_flip (h : IsNormalisedFormAndCasimir b B t) {s : g ⊗[K] g}
    (hs : ∀ z, TensorProduct.lid K g (LinearMap.rTensor g (B.flip z) s) = z) : s = t :=
  LieAlgebra.tensor_ext_of_lid_rTensor_flip B
    (LieAlgebra.bijective_of_nondegenerate (nondegenerate h)) fun z => by
      rw [hs, lid_rTensor_flip h]

/-- The Casimir tensor is symmetric. -/
theorem comm_eq (h : IsNormalisedFormAndCasimir b B t) : TensorProduct.comm K g g t = t := by
  rw [h.2.2.2.2]
  exact LieAlgebra.comm_casimirTensor B (isSymm h)

/-- The Casimir tensor is invariant: `⁅x, t⁆ = 0` for the action of the Lie algebra on its
tensor square. -/
theorem lie_eq_zero (h : IsNormalisedFormAndCasimir b B t) (x : g) : ⁅x, t⁆ = 0 := by
  rw [h.2.2.2.2]
  exact LieAlgebra.lie_casimirTensor B (lieInvariant h) x

/-- The Casimir tensor is not zero. -/
theorem ne_zero (h : IsNormalisedFormAndCasimir b B t) : t ≠ 0 := by
  obtain ⟨-, -, -, ⟨d, hd, -, -⟩, -⟩ := id h
  obtain ⟨i⟩ : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    exact zero_ne_one (hd 0 fun i => isEmptyElim i)
  rintro rfl
  have h1 := lid_rTensor_flip h (b.e i)
  rw [map_zero, map_zero] at h1
  refine apply_e_f_ne_zero h i ?_
  rw [← h1, map_zero, LinearMap.zero_apply]

/-- **The form determines the tensor**: a normalised invariant form has one Casimir tensor. -/
theorem existsUnique_casimir (h : IsNormalisedFormAndCasimir b B t) :
    ∃! t' : g ⊗[K] g, IsNormalisedFormAndCasimir b B t' :=
  ⟨t, h, fun _ h' => eq_of_forall_lid_rTensor_flip h (lid_rTensor_flip h')⟩

/-- **The scale is fixed**: a multiple `c • B` of a normalised invariant form is a normalised
invariant form only for `c = 1`, and then with the same Casimir tensor. -/
theorem isNormalisedFormAndCasimir_smul_iff (h : IsNormalisedFormAndCasimir b B t) (c : K)
    (t' : g ⊗[K] g) : IsNormalisedFormAndCasimir b (c • B) t' ↔ c = 1 ∧ t' = t := by
  constructor
  · intro hc
    obtain ⟨-, -, -, ⟨d, hd, -, hn⟩, -⟩ := id h
    obtain ⟨-, -, -, ⟨d', hd', -, hn'⟩, -⟩ := id hc
    have hne := apply_e_f_ne_zero h
    have hcd : ∀ i, c * (d' i : K) = (d i : K) := fun i => by
      have h1 := hn i
      have h2 := hn' i
      rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul] at h2
      refine mul_right_cancel₀ (hne i) ?_
      linear_combination h2 - h1
    have hprop : ∀ i j, (d i : ℕ) * d' j = d j * d' i := fun i j => by
      have h1 : ((d i : ℕ) : K) * (d' j : ℕ) = (d j : ℕ) * (d' i : ℕ) := by
        rw [← hcd i, ← hcd j]
        ring
      exact_mod_cast h1
    have hdd : d = d' := PNat.eq_of_forall_mul_eq_mul d d' hd hd' hprop
    obtain ⟨i⟩ : Nonempty ι := by
      by_contra hι
      rw [not_nonempty_iff] at hι
      have h1 := hd 0 fun i => isEmptyElim i
      exact zero_ne_one h1
    have h3 := hcd i
    rw [hdd] at h3
    have h4 : ((d' i : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (d' i).pos.ne'
    have hc1 : c = 1 := mul_right_cancel₀ h4 (by rw [h3, one_mul])
    refine ⟨hc1, ?_⟩
    rw [hc1, one_smul] at hc
    exact eq_of_forall_lid_rTensor_flip h (lid_rTensor_flip hc)
  · rintro ⟨rfl, rfl⟩
    rwa [one_smul]

/-- **The invariant form that defines the quantum group is the normalised invariant form**:
the symmetrizers of its Cartan datum, one of which is `1`, are relatively prime. -/
theorem exists_isNormalisedFormAndCasimir_of_isDefiningForm {C : QuantumGroup.CartanDatum ι}
    (h : QuantumGroup.IsDefiningForm b C B) :
    ∃ t : g ⊗[K] g, IsNormalisedFormAndCasimir b B t := by
  refine ⟨_, h.2.2.1, h.2.2.2.2.1, (B.lieInvariant_iff_forall_apply_lie).1 h.2.2.2.1,
    ⟨fun i => ⟨C.d i, C.d_pos i⟩, fun m hm => ?_, fun i j => ?_, fun i => ?_⟩, rfl⟩
  · obtain ⟨i, hi⟩ := h.2.2.2.2.2.2
    have h1 : m ∣ C.d i := hm i
    rw [hi] at h1
    exact Nat.dvd_one.1 h1
  · have h1 := C.symm i j
    rw [h.1 i j, h.1 j i] at h1
    exact h1
  · rw [mul_comm]
    exact QuantumGroup.DefiningFormSanity.apply_e_f h i

/-- **The normalised invariant form is the invariant form that defines the quantum group** of
a Cartan datum with the Cartan matrix `a i j = α_j (h i)` of the generators and a symmetrizer
`1`, when the Cartan matrix is indecomposable, as the Cartan matrix of a simple Lie algebra is:
any two indices are joined by a chain along which the entries `a i j` are not zero. -/
theorem isDefiningForm_of_isNormalisedFormAndCasimir {C : QuantumGroup.CartanDatum ι}
    (h : IsNormalisedFormAndCasimir b B t) (hcart : ∀ i j, C.cartan i j = b.A j i)
    (hone : ∃ i, C.d i = 1)
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j => C.cartan i j ≠ 0) i j) :
    QuantumGroup.IsDefiningForm b C B := by
  obtain ⟨-, -, -, ⟨d, hd, hsym, hn⟩, -⟩ := id h
  have hedge : ∀ i j, C.cartan i j ≠ 0 → ((d i : ℕ) : ℤ) * C.d j = (d j : ℕ) * C.d i := by
    intro i j hij
    have h1 := C.symm i j
    have h2 := hsym i j
    rw [← hcart i j, ← hcart j i] at h2
    refine mul_right_cancel₀ hij ?_
    linear_combination (C.d j : ℤ) * h2 - ((d j : ℕ) : ℤ) * h1
  have hall : ∀ i j, ((d i : ℕ) : ℤ) * C.d j = (d j : ℕ) * C.d i := by
    intro i j
    induction hconn i j with
    | refl => rfl
    | @tail k l _ hkl ih =>
      have h1 := hedge k l hkl
      have h2 : (((d k : ℕ) : ℤ)) * C.d k ≠ 0 :=
        mul_ne_zero (Int.natCast_ne_zero.mpr (d k).pos.ne')
          (Int.natCast_ne_zero.mpr (C.d_pos k).ne')
      refine mul_right_cancel₀ h2 ?_
      linear_combination ((d k : ℕ) : ℤ) * C.d l * ih + ((d k : ℕ) : ℤ) * C.d i * h1
  obtain ⟨i₀, hi₀⟩ := hone
  have hmul : ∀ j, (d j : ℕ) = d i₀ * C.d j := fun j => by
    have h1 := hall i₀ j
    rw [hi₀] at h1
    have h2 : (((d i₀ : ℕ) * C.d j : ℕ) : ℤ) = ((d j : ℕ) : ℤ) := by
      push_cast
      linear_combination h1
    exact_mod_cast h2.symm
  have h1 : (d i₀ : ℕ) = 1 := hd _ fun j => ⟨C.d j, hmul j⟩
  have hdC : ∀ j, (d j : ℕ) = C.d j := fun j => by
    rw [hmul j, h1, one_mul]
  rw [QuantumGroup.DefiningFormSanity.isDefiningForm_iff_apply_h_h_self]
  refine ⟨hcart, isSymm h, lieInvariant h, nondegenerate h, fun i => ?_, i₀, hi₀⟩
  rw [QuantumGroup.DefiningFormSanity.apply_h_h_of_lieInvariant (b := b) (lieInvariant h) i i,
    b.cast_A_diag, ← hdC i]
  linear_combination 2 * hn i

/-- For a Cartan datum with the Cartan matrix of the generators, indecomposable, and a
symmetrizer `1`, the invariant forms that define the quantum group are the normalised invariant
forms. -/
theorem isDefiningForm_iff_exists_isNormalisedFormAndCasimir {C : QuantumGroup.CartanDatum ι}
    (hcart : ∀ i j, C.cartan i j = b.A j i) (hone : ∃ i, C.d i = 1)
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j => C.cartan i j ≠ 0) i j) :
    QuantumGroup.IsDefiningForm b C B ↔ ∃ t : g ⊗[K] g, IsNormalisedFormAndCasimir b B t :=
  ⟨exists_isNormalisedFormAndCasimir_of_isDefiningForm,
    fun ⟨_, h⟩ => isDefiningForm_of_isNormalisedFormAndCasimir h hcart hone hconn⟩

end General

section Sl2

open LieAlgebra SpecialLinear

attribute [local instance] LieRing.ofAssociativeRing

variable (K : Type*) [Field K] [CharZero K]

/-- **The normalised invariant form of `sl₂` is the trace form, and its Casimir tensor is
`e ⊗ f + f ⊗ e + (1 / 2) h ⊗ h`**; there is no other pair. -/
theorem isNormalisedFormAndCasimir_sl2_iff (B : LinearMap.BilinForm K (sl (Fin 2) K))
    (t : sl (Fin 2) K ⊗[K] sl (Fin 2) K) :
    IsNormalisedFormAndCasimir (Sl2Chevalley.basis K) B t ↔ B = Sl2Chevalley.traceForm K ∧
      t = Sl2Chevalley.e K ⊗ₜ[K] Sl2Chevalley.f K + Sl2Chevalley.f K ⊗ₜ[K] Sl2Chevalley.e K +
        (2 : K)⁻¹ • (Sl2Chevalley.h K ⊗ₜ[K] Sl2Chevalley.h K) := by
  have key : ∀ B' : LinearMap.BilinForm K (sl (Fin 2) K),
      (∃ t', IsNormalisedFormAndCasimir (Sl2Chevalley.basis K) B' t') ↔
        B' = Sl2Chevalley.traceForm K := fun B' => by
    rw [← isDefiningForm_iff_exists_isNormalisedFormAndCasimir
      (C := QuantumGroup.CartanDatum.rankOne 1 Nat.one_pos) (fun _ _ => rfl) ⟨(), rfl⟩
      (fun _ _ => Relation.ReflTransGen.refl),
      QuantumGroup.DefiningFormSanity.isDefiningForm_sl2_rankOne_iff]
    exact and_iff_right rfl
  constructor
  · intro h1
    have hB := (key B).1 ⟨t, h1⟩
    refine ⟨hB, ?_⟩
    rw [h1.2.2.2.2, hB, Sl2Chevalley.casimirTensor_traceForm]
  · rintro ⟨rfl, rfl⟩
    obtain ⟨t', ht'⟩ := (key (Sl2Chevalley.traceForm K)).2 rfl
    have h2 := ht'.2.2.2.2
    rw [Sl2Chevalley.casimirTensor_traceForm] at h2
    rwa [h2] at ht'

/-- The trace form of `sl₂` and the tensor `e ⊗ f + f ⊗ e + (1 / 2) h ⊗ h` are its normalised
invariant form and Casimir tensor. -/
theorem isNormalisedFormAndCasimir_sl2 :
    IsNormalisedFormAndCasimir (Sl2Chevalley.basis K) (Sl2Chevalley.traceForm K)
      (Sl2Chevalley.e K ⊗ₜ[K] Sl2Chevalley.f K + Sl2Chevalley.f K ⊗ₜ[K] Sl2Chevalley.e K +
        (2 : K)⁻¹ • (Sl2Chevalley.h K ⊗ₜ[K] Sl2Chevalley.h K)) :=
  (isNormalisedFormAndCasimir_sl2_iff K _ _).2 ⟨rfl, rfl⟩

/-- A multiple `c • tr` of the trace form of `sl₂`, which is symmetric and invariant, is the
normalised invariant form only for `c = 1`: not the double, not the half, not zero. -/
theorem isNormalisedFormAndCasimir_sl2_smul_iff (c : K) (t : sl (Fin 2) K ⊗[K] sl (Fin 2) K) :
    IsNormalisedFormAndCasimir (Sl2Chevalley.basis K) (c • Sl2Chevalley.traceForm K) t ↔
      c = 1 ∧
        t = Sl2Chevalley.e K ⊗ₜ[K] Sl2Chevalley.f K + Sl2Chevalley.f K ⊗ₜ[K] Sl2Chevalley.e K +
          (2 : K)⁻¹ • (Sl2Chevalley.h K ⊗ₜ[K] Sl2Chevalley.h K) :=
  isNormalisedFormAndCasimir_smul_iff (isNormalisedFormAndCasimir_sl2 K) c t

/-- The form zero of `sl₂` is not its normalised invariant form, with any tensor. -/
theorem not_isNormalisedFormAndCasimir_sl2_zero (t : sl (Fin 2) K ⊗[K] sl (Fin 2) K) :
    ¬ IsNormalisedFormAndCasimir (Sl2Chevalley.basis K)
      (0 : LinearMap.BilinForm K (sl (Fin 2) K)) t := by
  intro h1
  have h2 := (isNormalisedFormAndCasimir_sl2_smul_iff K 0 t).1 (by rwa [zero_smul])
  exact zero_ne_one h2.1

/-- The form `tr (x yᵀ)` of `sl₂`, symmetric and nondegenerate with the same value on the
coroot as the trace form, is not the normalised invariant form, with any tensor: it is not
invariant. -/
theorem not_isNormalisedFormAndCasimir_sl2_entryForm (t : sl (Fin 2) K ⊗[K] sl (Fin 2) K) :
    ¬ IsNormalisedFormAndCasimir (Sl2Chevalley.basis K) (Sl2Chevalley.entryForm K) t := by
  intro h1
  exact apply_e_f_ne_zero h1 () (Sl2Chevalley.entryForm_e_f K)

/-- **A multiple of the Casimir tensor of `sl₂` is the Casimir tensor only for the factor
`1`**: not the double, not the half of `e ⊗ f + f ⊗ e + (1 / 2) h ⊗ h`, and not zero. -/
theorem isNormalisedFormAndCasimir_sl2_smul_casimir_iff (c : K) :
    IsNormalisedFormAndCasimir (Sl2Chevalley.basis K) (Sl2Chevalley.traceForm K)
      (c • (Sl2Chevalley.e K ⊗ₜ[K] Sl2Chevalley.f K +
        Sl2Chevalley.f K ⊗ₜ[K] Sl2Chevalley.e K +
        (2 : K)⁻¹ • (Sl2Chevalley.h K ⊗ₜ[K] Sl2Chevalley.h K))) ↔ c = 1 := by
  rw [isNormalisedFormAndCasimir_sl2_iff, Sl2Chevalley.smul_casimir_eq_iff]
  exact and_iff_right rfl

/-- The tensor `e ⊗ f + f ⊗ e` of `sl₂`, which lacks the term of the Cartan subalgebra, is not
the Casimir tensor. -/
theorem not_isNormalisedFormAndCasimir_sl2_tmul_add_tmul :
    ¬ IsNormalisedFormAndCasimir (Sl2Chevalley.basis K) (Sl2Chevalley.traceForm K)
      (Sl2Chevalley.e K ⊗ₜ[K] Sl2Chevalley.f K + Sl2Chevalley.f K ⊗ₜ[K] Sl2Chevalley.e K) := by
  intro h1
  have h2 := lid_rTensor_flip h1 (Sl2Chevalley.h K)
  have he : (Sl2Chevalley.traceForm K).flip (Sl2Chevalley.h K) (Sl2Chevalley.e K) = 0 := by
    change Sl2Chevalley.traceForm K (Sl2Chevalley.e K) (Sl2Chevalley.h K) = 0
    rw [Sl2Chevalley.traceForm_apply]
    simp [Sl2Chevalley.e, Sl2Chevalley.h, val_single, val_singleSubSingle]
  have hf : (Sl2Chevalley.traceForm K).flip (Sl2Chevalley.h K) (Sl2Chevalley.f K) = 0 := by
    change Sl2Chevalley.traceForm K (Sl2Chevalley.f K) (Sl2Chevalley.h K) = 0
    rw [Sl2Chevalley.traceForm_apply]
    simp [Sl2Chevalley.f, Sl2Chevalley.h, val_single, val_singleSubSingle]
  simp only [map_add, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, he, hf, zero_smul,
    add_zero] at h2
  exact Sl2Chevalley.h_ne_zero K h2.symm

/-- **The Casimir tensor of the Killing form of `sl₂`**, which is four times the trace form, is
a quarter of `e ⊗ f + f ⊗ e + (1 / 2) h ⊗ h`; it is not the Casimir tensor of the normalised
invariant form. -/
theorem not_isNormalisedFormAndCasimir_sl2_casimirTensor_killingForm :
    ¬ IsNormalisedFormAndCasimir (Sl2Chevalley.basis K) (Sl2Chevalley.traceForm K)
      (LieAlgebra.casimirTensor (killingForm K (sl (Fin 2) K))) := by
  rw [Sl2Chevalley.casimirTensor_killingForm, isNormalisedFormAndCasimir_sl2_smul_casimir_iff]
  norm_num

/-- **Over the complex numbers**, the field of the page: the trace form of `sl₂ (ℂ)` and the
tensor `e ⊗ f + f ⊗ e + (1 / 2) h ⊗ h` are the normalised invariant form and its Casimir
tensor. -/
theorem isNormalisedFormAndCasimir_sl2_complex :
    IsNormalisedFormAndCasimir (Sl2Chevalley.basis ℂ) (Sl2Chevalley.traceForm ℂ)
      (Sl2Chevalley.e ℂ ⊗ₜ[ℂ] Sl2Chevalley.f ℂ + Sl2Chevalley.f ℂ ⊗ₜ[ℂ] Sl2Chevalley.e ℂ +
        (2 : ℂ)⁻¹ • (Sl2Chevalley.h ℂ ⊗ₜ[ℂ] Sl2Chevalley.h ℂ)) :=
  isNormalisedFormAndCasimir_sl2 ℂ

/-- Over the rational numbers: the trace form of `sl₂` and the tensor
`e ⊗ f + f ⊗ e + (1 / 2) h ⊗ h` are the normalised invariant form and its Casimir tensor. -/
theorem isNormalisedFormAndCasimir_sl2_rat :
    IsNormalisedFormAndCasimir (Sl2Chevalley.basis ℚ) (Sl2Chevalley.traceForm ℚ)
      (Sl2Chevalley.e ℚ ⊗ₜ[ℚ] Sl2Chevalley.f ℚ + Sl2Chevalley.f ℚ ⊗ₜ[ℚ] Sl2Chevalley.e ℚ +
        (2 : ℚ)⁻¹ • (Sl2Chevalley.h ℚ ⊗ₜ[ℚ] Sl2Chevalley.h ℚ)) :=
  isNormalisedFormAndCasimir_sl2 ℚ

/-- Over the rational numbers: half the trace form of `sl₂`, for which `2 * B (e) (f) = 1`,
is not its normalised invariant form, with any tensor, as the symmetrizer `2` is not relatively
prime. -/
theorem not_isNormalisedFormAndCasimir_sl2_half_rat (t : sl (Fin 2) ℚ ⊗[ℚ] sl (Fin 2) ℚ) :
    ¬ IsNormalisedFormAndCasimir (Sl2Chevalley.basis ℚ)
      ((1 / 2 : ℚ) • Sl2Chevalley.traceForm ℚ) t := by
  rw [isNormalisedFormAndCasimir_sl2_smul_iff]
  norm_num

/-- Over the rational numbers: twice the tensor `e ⊗ f + f ⊗ e + (1 / 2) h ⊗ h` is not the
Casimir tensor of the trace form of `sl₂`. -/
theorem not_isNormalisedFormAndCasimir_sl2_two_smul_rat :
    ¬ IsNormalisedFormAndCasimir (Sl2Chevalley.basis ℚ) (Sl2Chevalley.traceForm ℚ)
      ((2 : ℚ) • (Sl2Chevalley.e ℚ ⊗ₜ[ℚ] Sl2Chevalley.f ℚ +
        Sl2Chevalley.f ℚ ⊗ₜ[ℚ] Sl2Chevalley.e ℚ +
        (2 : ℚ)⁻¹ • (Sl2Chevalley.h ℚ ⊗ₜ[ℚ] Sl2Chevalley.h ℚ))) := by
  rw [isNormalisedFormAndCasimir_sl2_smul_casimir_iff]
  norm_num

/-- Over the rational numbers: the form `tr (x yᵀ)` of `sl₂` is not its normalised invariant
form, with any tensor. -/
theorem not_isNormalisedFormAndCasimir_sl2_entryForm_rat
    (t : sl (Fin 2) ℚ ⊗[ℚ] sl (Fin 2) ℚ) :
    ¬ IsNormalisedFormAndCasimir (Sl2Chevalley.basis ℚ) (Sl2Chevalley.entryForm ℚ) t :=
  not_isNormalisedFormAndCasimir_sl2_entryForm ℚ t

end Sl2

section SpFour

open LieAlgebra

attribute [local instance] LieRing.ofAssociativeRing

/-- For `sp₄` the normalised invariant forms are the invariant forms that define the quantum
group of the Cartan datum of type `B₂`. -/
theorem exists_isNormalisedFormAndCasimir_sp4_iff_isDefiningForm
    (B : LinearMap.BilinForm ℚ (LieAlgebra.Symplectic.sp (Fin 2) ℚ)) :
    (∃ t, IsNormalisedFormAndCasimir Sp4Chevalley.basis B t) ↔
      QuantumGroup.IsDefiningForm Sp4Chevalley.basis QuantumGroup.CartanDatum.typeB2 B := by
  refine (isDefiningForm_iff_exists_isNormalisedFormAndCasimir (fun i j => ?_) ⟨0, rfl⟩
    fun i j => ?_).symm
  · fin_cases i <;> fin_cases j <;> rfl
  · have h01 : QuantumGroup.CartanDatum.typeB2.cartan 0 1 ≠ 0 := by decide
    have h10 : QuantumGroup.CartanDatum.typeB2.cartan 1 0 ≠ 0 := by decide
    fin_cases i <;> fin_cases j
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single h01
    · exact Relation.ReflTransGen.single h10
    · exact Relation.ReflTransGen.refl

/-- **A normalised invariant form off `sl₂`.** For `sp₄`, of type `B₂ = C₂`, half the trace
form is the normalised invariant form, and its Casimir tensor is twice the Casimir tensor of the
trace form. -/
theorem isNormalisedFormAndCasimir_sp4 :
    IsNormalisedFormAndCasimir Sp4Chevalley.basis ((1 / 2 : ℚ) • Sp4Chevalley.traceForm)
      ((2 : ℚ) • LieAlgebra.casimirTensor Sp4Chevalley.traceForm) := by
  obtain ⟨t, ht⟩ := (exists_isNormalisedFormAndCasimir_sp4_iff_isDefiningForm _).2
    QuantumGroup.DefiningFormSanity.isDefiningForm_sp4
  have h2 := ht.2.2.2.2
  rw [LieAlgebra.casimirTensor_smul_of_ne_zero
    (LieAlgebra.bijective_of_nondegenerate Sp4Chevalley.nondegenerate_traceForm)
    (by norm_num)] at h2
  have h3 : (1 / 2 : ℚ)⁻¹ = 2 := by norm_num
  rw [h3] at h2
  rwa [h2] at ht

/-- The trace form of `sp₄` is not its normalised invariant form, with any tensor. -/
theorem not_isNormalisedFormAndCasimir_sp4_traceForm
    (t : LieAlgebra.Symplectic.sp (Fin 2) ℚ ⊗[ℚ] LieAlgebra.Symplectic.sp (Fin 2) ℚ) :
    ¬ IsNormalisedFormAndCasimir Sp4Chevalley.basis Sp4Chevalley.traceForm t := by
  intro h
  have h1 := (isNormalisedFormAndCasimir_smul_iff h (1 / 2 : ℚ) _).1
    isNormalisedFormAndCasimir_sp4
  norm_num at h1

/-- The Casimir tensor of the trace form of `sp₄` is not the Casimir tensor of its normalised
invariant form, half the trace form. -/
theorem not_isNormalisedFormAndCasimir_sp4_casimirTensor_traceForm :
    ¬ IsNormalisedFormAndCasimir Sp4Chevalley.basis ((1 / 2 : ℚ) • Sp4Chevalley.traceForm)
      (LieAlgebra.casimirTensor Sp4Chevalley.traceForm) := by
  intro h
  have h0 := ne_zero h
  have h1 := ((isNormalisedFormAndCasimir_smul_iff h 1 _).1
    (by rw [one_smul]; exact isNormalisedFormAndCasimir_sp4)).2
  refine h0 ?_
  have h2 : (2 : ℚ) • LieAlgebra.casimirTensor Sp4Chevalley.traceForm -
      LieAlgebra.casimirTensor Sp4Chevalley.traceForm = 0 := sub_eq_zero.2 h1
  rw [two_smul, add_sub_cancel_right] at h2
  exact h2

/-- **The symmetrizers of `sp₄` are `(1, 2)`**: a normalised invariant form of `sp₄` has
`B (e 0) (f 0) = 1` for the short simple root and `B (e 1) (f 1) = 1 / 2` for the long one. -/
theorem apply_e_f_sp4 {B : LinearMap.BilinForm ℚ (LieAlgebra.Symplectic.sp (Fin 2) ℚ)}
    {t : LieAlgebra.Symplectic.sp (Fin 2) ℚ ⊗[ℚ] LieAlgebra.Symplectic.sp (Fin 2) ℚ}
    (h : IsNormalisedFormAndCasimir Sp4Chevalley.basis B t) :
    B (Sp4Chevalley.e 0) (Sp4Chevalley.f 0) = 1 ∧
      B (Sp4Chevalley.e 1) (Sp4Chevalley.f 1) = 1 / 2 := by
  have hD := (exists_isNormalisedFormAndCasimir_sp4_iff_isDefiningForm B).1 ⟨t, h⟩
  have h0 : B (Sp4Chevalley.e 0) (Sp4Chevalley.f 0) *
      (QuantumGroup.CartanDatum.typeB2.d 0 : ℚ) = 1 :=
    QuantumGroup.DefiningFormSanity.apply_e_f hD 0
  have h1 : B (Sp4Chevalley.e 1) (Sp4Chevalley.f 1) *
      (QuantumGroup.CartanDatum.typeB2.d 1 : ℚ) = 1 :=
    QuantumGroup.DefiningFormSanity.apply_e_f hD 1
  have d0 : QuantumGroup.CartanDatum.typeB2.d 0 = 1 := rfl
  have d1 : QuantumGroup.CartanDatum.typeB2.d 1 = 2 := rfl
  rw [d0, Nat.cast_one, mul_one] at h0
  rw [d1] at h1
  exact ⟨h0, by linear_combination h1 / 2⟩

end SpFour

end NormalisedFormAndCasimirSanity

end LieAlgebra.Basis
