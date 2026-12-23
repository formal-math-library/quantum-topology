import Canon.Other.Proofs.LinkHomology.Soergel.StructureMaps
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.Tactic.Module

/-!
# Coordinates on `B_m ⊗ M`

Since `R` is free on `1` and `x_m` over the polynomials symmetric in `x_m, x_{m+1}`, every element
of `B_m ⊗ M` is uniquely `1 ⊗ a + x_m ⊗ b`.  We record the two coordinates, how the two actions
and the natural maps look in them, and the resulting universal property of `B_m ⊗ M`.
-/

universe u

open CategoryTheory MvPolynomial
open scoped TensorProduct

noncomputable section

namespace Canon.Lemmas.LinkHomology

open Canon.LinkHomology Canon.LinkHomology.GradedBimodule

variable {k : Type u} [CommRing k] {n : ℕ} {M N : GradedBimodule k n} {m : Fin (n - 1)}

/-- An elementary tensor in `B_m ⊗ M`. -/
def pureTensor (M : GradedBimodule k n) (m : Fin (n - 1)) (r : SoergelRing k n) (x : M.carrier) :
    (M.soergelTensor m).carrier :=
  r ⊗ₜ[↥(symmetricInvariants k n m)] x

/-- Induction along elementary tensors. -/
theorem soergelTensor_induction {P : (M.soergelTensor m).carrier → Prop}
    (t : (M.soergelTensor m).carrier) (h0 : P 0) (hp : ∀ r x, P (pureTensor M m r x))
    (hadd : ∀ s t, P s → P t → P (s + t)) : P t :=
  TensorProduct.induction_on (motive := P) t h0 hp hadd

theorem pureTensor_add (r s : SoergelRing k n) (x : M.carrier) :
    pureTensor M m (r + s) x = pureTensor M m r x + pureTensor M m s x :=
  TensorProduct.add_tmul r s x

theorem pureTensor_add_right (r : SoergelRing k n) (x y : M.carrier) :
    pureTensor M m r (x + y) = pureTensor M m r x + pureTensor M m r y :=
  TensorProduct.tmul_add r x y

@[simp]
theorem pureTensor_zero (r : SoergelRing k n) : pureTensor M m r (0 : M.carrier) = 0 :=
  TensorProduct.tmul_zero _ r

@[simp]
theorem pureTensor_zero_left (x : M.carrier) : pureTensor M m 0 x = 0 :=
  TensorProduct.zero_tmul _ x

theorem pureTensor_mul_invariant {a : SoergelRing k n} (ha : a ∈ symmetricInvariants k n m)
    (r : SoergelRing k n) (x : M.carrier) :
    pureTensor M m (r * a) x = pureTensor M m r (a • x) := by
  rw [mul_comm]
  exact TensorProduct.smul_tmul (⟨a, ha⟩ : ↥(symmetricInvariants k n m)) r x

theorem smul_pureTensor (f r : SoergelRing k n) (x : M.carrier) :
    f • pureTensor M m r x = pureTensor M m (f * r) x := by
  rw [smul_eq_tmul_one_smul, soergelTensor_smul]
  refine (soergelTensorAction_tmul M m f 1 r x).trans ?_
  rw [← Algebra.TensorProduct.one_def, one_smul]
  rfl

theorem right_smul_pureTensor (g r : SoergelRing k n) (x : M.carrier) :
    ((1 : SoergelRing k n) ⊗ₜ[k] g) • pureTensor M m r x =
      pureTensor M m r (((1 : SoergelRing k n) ⊗ₜ[k] g) • x) := by
  rw [soergelTensor_smul]
  refine (soergelTensorAction_tmul M m 1 g r x).trans ?_
  rw [one_mul]
  rfl

variable (m) in
/-- `(a, b) ↦ a + x_m b` on pairs of invariants. -/
def invariantsCombination :
    (↥(symmetricInvariants k n m) × ↥(symmetricInvariants k n m)) →ₗ[↥(symmetricInvariants k n m)]
      SoergelRing k n :=
  LinearMap.coprod (LinearMap.toSpanSingleton _ _ 1)
    (LinearMap.toSpanSingleton _ _ (X (BraidGroup.left m)))

theorem invariantsCombination_bijective :
    Function.Bijective (invariantsCombination (k := k) m) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨a, b⟩ h
    obtain ⟨ha, hb⟩ := eq_zero_of_add_mul_X (left_ne_right m) a.2 b.2
      (by simpa [invariantsCombination, Subalgebra.smul_def] using h)
    exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
  · intro r
    induction r using MvPolynomial.induction_on' with
    | monomial s c =>
      obtain ⟨a, b, ha, hb, -, -, h⟩ := exists_add_mul_X (left_ne_right m)
        (isWeightedHomogeneous_monomial (fun _ ↦ (2 : ℤ)) s c rfl)
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), by simp [invariantsCombination, h, Subalgebra.smul_def]⟩
    | add p q hp hq =>
      obtain ⟨a, rfl⟩ := hp
      obtain ⟨b, rfl⟩ := hq
      exact ⟨a + b, map_add _ _ _⟩

/-- The coefficient pair of a polynomial. -/
def invariantsPair (r : SoergelRing k n) :
    ↥(symmetricInvariants k n m) × ↥(symmetricInvariants k n m) :=
  (LinearEquiv.ofBijective _ (invariantsCombination_bijective (k := k) (m := m))).symm r

/-- The two coordinates of an element of `B_m ⊗ M`, as one map. -/
def coordinates (M : GradedBimodule k n) (m : Fin (n - 1)) :
    M.SoergelTensorCarrier m →ₗ[↥(symmetricInvariants k n m)] M.carrier × M.carrier :=
  TensorProduct.lift <| LinearMap.mk₂ _
    (fun (r : SoergelRing k n) (x : M.carrier) ↦
      ((invariantsPair (m := m) r).1 • x, (invariantsPair (m := m) r).2 • x))
    (fun r s x ↦ by simp [invariantsPair, map_add, add_smul])
    (fun a r x ↦ by simp [invariantsPair, map_smul, mul_smul])
    (fun r x y ↦ by simp [smul_add])
    (fun a r x ↦ by simp [smul_comm a])

/-- The coefficient of `1`. -/
def coord₀ (t : (M.soergelTensor m).carrier) : M.carrier := (coordinates M m t).1

/-- The coefficient of `x_m`. -/
def coord₁ (t : (M.soergelTensor m).carrier) : M.carrier := (coordinates M m t).2

@[simp]
theorem coord₀_add (s t : (M.soergelTensor m).carrier) :
    coord₀ (s + t) = coord₀ s + coord₀ t :=
  congrArg Prod.fst ((coordinates M m).map_add s t)

@[simp]
theorem coord₁_add (s t : (M.soergelTensor m).carrier) :
    coord₁ (s + t) = coord₁ s + coord₁ t :=
  congrArg Prod.snd ((coordinates M m).map_add s t)

@[simp]
theorem coord₀_zero : coord₀ (0 : (M.soergelTensor m).carrier) = 0 :=
  congrArg Prod.fst (coordinates M m).map_zero

@[simp]
theorem coord₁_zero : coord₁ (0 : (M.soergelTensor m).carrier) = 0 :=
  congrArg Prod.snd (coordinates M m).map_zero

@[simp]
theorem coord₀_neg (t : (M.soergelTensor m).carrier) : coord₀ (-t) = -coord₀ t :=
  congrArg Prod.fst ((coordinates M m).map_neg t)

@[simp]
theorem coord₁_neg (t : (M.soergelTensor m).carrier) : coord₁ (-t) = -coord₁ t :=
  congrArg Prod.snd ((coordinates M m).map_neg t)

@[simp]
theorem coord₀_sub (s t : (M.soergelTensor m).carrier) :
    coord₀ (s - t) = coord₀ s - coord₀ t :=
  congrArg Prod.fst ((coordinates M m).map_sub s t)

@[simp]
theorem coord₁_sub (s t : (M.soergelTensor m).carrier) :
    coord₁ (s - t) = coord₁ s - coord₁ t :=
  congrArg Prod.snd ((coordinates M m).map_sub s t)

theorem coord_pureTensor_combination (a b : ↥(symmetricInvariants k n m)) (x : M.carrier) :
    coord₀ (pureTensor M m
        ((a : SoergelRing k n) + (b : SoergelRing k n) * X (BraidGroup.left m)) x) = a • x ∧
      coord₁ (pureTensor M m
        ((a : SoergelRing k n) + (b : SoergelRing k n) * X (BraidGroup.left m)) x) = b • x := by
  have h : invariantsPair (m := m)
      ((a : SoergelRing k n) + (b : SoergelRing k n) * X (BraidGroup.left m)) = (a, b) := by
    rw [invariantsPair, LinearEquiv.symm_apply_eq]
    simp [invariantsCombination, Subalgebra.smul_def]
  constructor
  · change (coordinates M m
      (((a : SoergelRing k n) + (b : SoergelRing k n) * X (BraidGroup.left m)) ⊗ₜ x)).1 = _
    refine (congrArg Prod.fst (TensorProduct.lift.tmul _ x)).trans ?_
    exact congrArg (·.1 • x) h
  · change (coordinates M m
      (((a : SoergelRing k n) + (b : SoergelRing k n) * X (BraidGroup.left m)) ⊗ₜ x)).2 = _
    refine (congrArg Prod.snd (TensorProduct.lift.tmul _ x)).trans ?_
    exact congrArg (·.2 • x) h

@[simp]
theorem coord₀_pureTensor_one (x : M.carrier) : coord₀ (pureTensor M m 1 x) = x := by
  simpa using (coord_pureTensor_combination (m := m) 1 0 x).1

@[simp]
theorem coord₁_pureTensor_one (x : M.carrier) : coord₁ (pureTensor M m 1 x) = 0 := by
  simpa using (coord_pureTensor_combination (m := m) 1 0 x).2

@[simp]
theorem coord₀_pureTensor_X (x : M.carrier) :
    coord₀ (pureTensor M m (X (BraidGroup.left m)) x) = 0 := by
  simpa using (coord_pureTensor_combination (m := m) 0 1 x).1

@[simp]
theorem coord₁_pureTensor_X (x : M.carrier) :
    coord₁ (pureTensor M m (X (BraidGroup.left m)) x) = x := by
  simpa using (coord_pureTensor_combination (m := m) 0 1 x).2

theorem eq_pureTensor_coord (t : (M.soergelTensor m).carrier) :
    t = pureTensor M m 1 (coord₀ t) + pureTensor M m (X (BraidGroup.left m)) (coord₁ t) := by
  induction t using soergelTensor_induction with
  | h0 => simp
  | hp r x =>
    obtain ⟨p, rfl⟩ := (invariantsCombination_bijective (k := k) (m := m)).2 r
    have e : invariantsCombination m p =
        ((p.1 : SoergelRing k n) + (p.2 : SoergelRing k n) * X (BraidGroup.left m)) := by
      simp [invariantsCombination, Subalgebra.smul_def]
    rw [e, (coord_pureTensor_combination p.1 p.2 x).1, (coord_pureTensor_combination p.1 p.2 x).2]
    change _ = pureTensor M m 1 ((p.1 : SoergelRing k n) • x) +
      pureTensor M m (X (BraidGroup.left m)) ((p.2 : SoergelRing k n) • x)
    rw [← pureTensor_mul_invariant p.1.2, ← pureTensor_mul_invariant p.2.2, ← pureTensor_add,
      one_mul, mul_comm]
  | hadd s t hs ht =>
    conv_lhs => rw [hs, ht]
    simp only [coord₀_add, coord₁_add, pureTensor_add_right]
    abel

/-- Elements of `B_m ⊗ M` are equal if their coordinates are. -/
theorem soergelTensor_ext {s t : (M.soergelTensor m).carrier} (h₀ : coord₀ s = coord₀ t)
    (h₁ : coord₁ s = coord₁ t) : s = t := by
  rw [eq_pureTensor_coord s, eq_pureTensor_coord t, h₀, h₁]

theorem invariant_smul_pureTensor {a : SoergelRing k n} (ha : a ∈ symmetricInvariants k n m)
    (r : SoergelRing k n) (x : M.carrier) :
    a • pureTensor M m r x = pureTensor M m r (a • x) := by
  rw [smul_pureTensor, mul_comm, pureTensor_mul_invariant ha]

theorem coord₀_invariant_smul {a : SoergelRing k n} (ha : a ∈ symmetricInvariants k n m)
    (t : (M.soergelTensor m).carrier) : coord₀ (a • t) = a • coord₀ t := by
  conv_lhs => rw [eq_pureTensor_coord t]
  simp [smul_add, invariant_smul_pureTensor ha]

theorem coord₁_invariant_smul {a : SoergelRing k n} (ha : a ∈ symmetricInvariants k n m)
    (t : (M.soergelTensor m).carrier) : coord₁ (a • t) = a • coord₁ t := by
  conv_lhs => rw [eq_pureTensor_coord t]
  simp [smul_add, invariant_smul_pureTensor ha]

variable (k) in
theorem X_add_X_mem (m : Fin (n - 1)) :
    (X (BraidGroup.left m) + X (BraidGroup.right m) : SoergelRing k n) ∈
      symmetricInvariants k n m :=
  mem_symmetricInvariants.2 (rename_swap_X_add_X _ _)

variable (k) in
theorem X_mul_X_mem (m : Fin (n - 1)) :
    (X (BraidGroup.left m) * X (BraidGroup.right m) : SoergelRing k n) ∈
      symmetricInvariants k n m :=
  mem_symmetricInvariants.2 (rename_swap_X_mul_X _ _)

variable (k) in
theorem X_mem_of_ne {l : Fin n} (h₁ : l ≠ BraidGroup.left m) (h₂ : l ≠ BraidGroup.right m) :
    (X l : SoergelRing k n) ∈ symmetricInvariants k n m := by
  rw [mem_symmetricInvariants, rename_X, Equiv.swap_apply_of_ne_of_ne h₁ h₂]

/-- Left multiplication by `x_m`. -/
theorem coord₀_left_smul (t : (M.soergelTensor m).carrier) :
    coord₀ ((X (BraidGroup.left m) : SoergelRing k n) • t) =
      -((X (BraidGroup.left m) * X (BraidGroup.right m) : SoergelRing k n) • coord₁ t) ∧
    coord₁ ((X (BraidGroup.left m) : SoergelRing k n) • t) =
      coord₀ t + (X (BraidGroup.left m) + X (BraidGroup.right m) : SoergelRing k n) • coord₁ t := by
  have key : (X (BraidGroup.left m) : SoergelRing k n) • t =
      pureTensor M m (X (BraidGroup.left m))
        (coord₀ t + (X (BraidGroup.left m) + X (BraidGroup.right m) : SoergelRing k n) • coord₁ t) +
      pureTensor M m 1
        ((-(X (BraidGroup.left m) * X (BraidGroup.right m)) : SoergelRing k n) • coord₁ t) := by
    conv_lhs => rw [eq_pureTensor_coord t]
    rw [smul_add, smul_pureTensor, smul_pureTensor, mul_one, pureTensor_add_right,
      ← pureTensor_mul_invariant (X_add_X_mem k m),
      ← pureTensor_mul_invariant (neg_mem (X_mul_X_mem k m)), add_assoc, ← pureTensor_add]
    congr 2
    ring
  rw [key]
  constructor <;> simp [neg_smul]

/-- Left multiplication by `x_{m+1}`. -/
theorem coord₀_right_smul (t : (M.soergelTensor m).carrier) :
    coord₀ ((X (BraidGroup.right m) : SoergelRing k n) • t) =
      (X (BraidGroup.left m) + X (BraidGroup.right m) : SoergelRing k n) • coord₀ t +
        (X (BraidGroup.left m) * X (BraidGroup.right m) : SoergelRing k n) • coord₁ t ∧
    coord₁ ((X (BraidGroup.right m) : SoergelRing k n) • t) = -coord₀ t := by
  have key : (X (BraidGroup.right m) : SoergelRing k n) • t =
      (X (BraidGroup.left m) + X (BraidGroup.right m) : SoergelRing k n) • t -
        (X (BraidGroup.left m) : SoergelRing k n) • t := by
    rw [add_smul, add_sub_cancel_left]
  rw [key]
  simp only [coord₀_sub, coord₁_sub, coord₀_invariant_smul (X_add_X_mem k m),
    coord₁_invariant_smul (X_add_X_mem k m), (coord₀_left_smul t).1, (coord₀_left_smul t).2]
  exact ⟨sub_neg_eq_add _ _, by abel⟩

theorem coord₀_right (g : SoergelRing k n) (t : (M.soergelTensor m).carrier) :
    coord₀ (((1 : SoergelRing k n) ⊗ₜ[k] g) • t) =
      ((1 : SoergelRing k n) ⊗ₜ[k] g) • coord₀ t := by
  conv_lhs => rw [eq_pureTensor_coord t]
  simp [smul_add, right_smul_pureTensor]

theorem coord₁_right (g : SoergelRing k n) (t : (M.soergelTensor m).carrier) :
    coord₁ (((1 : SoergelRing k n) ⊗ₜ[k] g) • t) =
      ((1 : SoergelRing k n) ⊗ₜ[k] g) • coord₁ t := by
  conv_lhs => rw [eq_pureTensor_coord t]
  simp [smul_add, right_smul_pureTensor]

theorem soergelMul_pureTensor (r : SoergelRing k n) (x : M.carrier) :
    (soergelMul M m).toLinearMap (pureTensor M m r x) = r • x := rfl

theorem soergelTensorMap_pureTensor (f : M ⟶ N) (r : SoergelRing k n) (x : M.carrier) :
    (soergelTensorMap m f).toLinearMap (pureTensor M m r x) =
      pureTensor N m r (f.toLinearMap x) := rfl

theorem soergelUnitMap_apply (x : (M.shift 1).carrier) :
    (soergelUnitMap M m).toLinearMap x =
      pureTensor M m (X (BraidGroup.left m)) x -
        pureTensor M m 1 ((X (BraidGroup.right m) : SoergelRing k n) • (show M.carrier from x)) :=
  rfl

theorem soergelMul_eq (t : (M.soergelTensor m).carrier) :
    (soergelMul M m).toLinearMap t =
      coord₀ t + (X (BraidGroup.left m) : SoergelRing k n) • coord₁ t := by
  conv_lhs => rw [eq_pureTensor_coord t]
  rw [map_add, soergelMul_pureTensor, soergelMul_pureTensor, one_smul]

theorem coord_soergelTensorMap (f : M ⟶ N) (t : (M.soergelTensor m).carrier) :
    coord₀ ((soergelTensorMap m f).toLinearMap t) = f.toLinearMap (coord₀ t) ∧
    coord₁ ((soergelTensorMap m f).toLinearMap t) = f.toLinearMap (coord₁ t) := by
  have h : (soergelTensorMap m f).toLinearMap t =
      pureTensor N m 1 (f.toLinearMap (coord₀ t)) +
        pureTensor N m (X (BraidGroup.left m)) (f.toLinearMap (coord₁ t)) := by
    conv_lhs => rw [eq_pureTensor_coord t]
    rw [map_add, soergelTensorMap_pureTensor, soergelTensorMap_pureTensor]
  simp [h]

theorem coord_k_smul (c : k) (t : (M.soergelTensor m).carrier) :
    coord₀ (c • t) = c • coord₀ t ∧ coord₁ (c • t) = c • coord₁ t := by
  rw [← algebraMap_smul (SoergelRing k n) c t,
    coord₀_invariant_smul (Subalgebra.algebraMap_mem _ c),
    coord₁_invariant_smul (Subalgebra.algebraMap_mem _ c), algebraMap_smul, algebraMap_smul]
  exact ⟨rfl, rfl⟩

theorem coord_mem {d : ℤ} {t : (M.soergelTensor m).carrier}
    (ht : t ∈ (M.soergelTensor m).grading d) :
    coord₀ t ∈ M.grading (d + 1) ∧ coord₁ t ∈ M.grading (d - 1) := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨e, d', r, x, hed, hr, hx, rfl⟩ := ht
    obtain ⟨a, b, ha, hb, hae, hbe, rfl⟩ := exists_add_mul_X (left_ne_right m) hr
    obtain ⟨h₀, h₁⟩ := coord_pureTensor_combination (M := M) (m := m) ⟨a, ha⟩ ⟨b, hb⟩ x
    refine ⟨?_, ?_⟩
    · exact (show coord₀ (pureTensor M m _ x) ∈ _ from h₀ ▸
        (by rw [← hed, add_comm]; exact smul_mem_grading hae hx))
    · exact (show coord₁ (pureTensor M m _ x) ∈ _ from h₁ ▸
        (by rw [show d - 1 = d' + (e - 2) by omega]; exact smul_mem_grading hbe hx))
  | zero =>
    exact ⟨by erw [coord₀_zero]; exact Submodule.zero_mem _,
      by erw [coord₁_zero]; exact Submodule.zero_mem _⟩
  | add s t _ _ hs ht =>
    exact ⟨by erw [coord₀_add]; exact Submodule.add_mem _ hs.1 ht.1,
      by erw [coord₁_add]; exact Submodule.add_mem _ hs.2 ht.2⟩
  | smul c t _ ht =>
    exact ⟨by erw [(coord_k_smul c t).1]; exact Submodule.smul_mem _ c ht.1,
      by erw [(coord_k_smul c t).2]; exact Submodule.smul_mem _ c ht.2⟩

/-- A map `M → N` of degree `-1` that is linear for the generators of `Rˢ` on the left and for
`R` on the right. -/
structure LiftDatum (M N : GradedBimodule k n) (m : Fin (n - 1)) where
  /-- The underlying map. -/
  toFun : M.carrier →ₗ[k] N.carrier
  map_sum : ∀ x, toFun ((X (BraidGroup.left m) + X (BraidGroup.right m) : SoergelRing k n) • x) =
    (X (BraidGroup.left m) + X (BraidGroup.right m) : SoergelRing k n) • toFun x
  map_prod : ∀ x, toFun ((X (BraidGroup.left m) * X (BraidGroup.right m) : SoergelRing k n) • x) =
    (X (BraidGroup.left m) * X (BraidGroup.right m) : SoergelRing k n) • toFun x
  map_other : ∀ (l : Fin n), l ≠ BraidGroup.left m → l ≠ BraidGroup.right m → ∀ x,
    toFun ((X l : SoergelRing k n) • x) = (X l : SoergelRing k n) • toFun x
  map_right : ∀ (l : Fin n) x, toFun (rightVar (k := k) l • x) = rightVar (k := k) l • toFun x
  map_mem : ∀ {d x}, x ∈ M.grading d → toFun x ∈ N.grading (d - 1)

namespace LiftDatum

variable (φ : LiftDatum M N m)

/-- The function underlying the extension of `φ` to `B_m ⊗ M`. -/
def extendFun (t : (M.soergelTensor m).carrier) : N.carrier :=
  φ.toFun (coord₀ t) + (X (BraidGroup.left m) : SoergelRing k n) • φ.toFun (coord₁ t)

theorem extendFun_add (s t : (M.soergelTensor m).carrier) :
    φ.extendFun (s + t) = φ.extendFun s + φ.extendFun t := by
  simp only [extendFun, coord₀_add, coord₁_add, map_add, smul_add]
  abel

theorem extendFun_k_smul (c : k) (t : (M.soergelTensor m).carrier) :
    φ.extendFun (c • t) = c • φ.extendFun t := by
  rw [← algebraMap_smul (SoergelRing k n) c t, extendFun,
    coord₀_invariant_smul (Subalgebra.algebraMap_mem _ c),
    coord₁_invariant_smul (Subalgebra.algebraMap_mem _ c), algebraMap_smul, algebraMap_smul,
    map_smul, map_smul, smul_comm _ c, ← smul_add]
  rfl

theorem extendFun_X_smul (l : Fin n) (t : (M.soergelTensor m).carrier) :
    φ.extendFun ((X l : SoergelRing k n) • t) = (X l : SoergelRing k n) • φ.extendFun t := by
  by_cases h₁ : l = BraidGroup.left m
  · subst h₁
    simp only [extendFun, (coord₀_left_smul t).1, (coord₀_left_smul t).2, map_neg, map_add,
      φ.map_prod, φ.map_sum]
    module
  by_cases h₂ : l = BraidGroup.right m
  · subst h₂
    simp only [extendFun, (coord₀_right_smul t).1, (coord₀_right_smul t).2, map_neg, map_add,
      φ.map_prod, φ.map_sum]
    module
  · simp only [extendFun, coord₀_invariant_smul (X_mem_of_ne k h₁ h₂),
      coord₁_invariant_smul (X_mem_of_ne k h₁ h₂), φ.map_other l h₁ h₂]
    module

theorem extendFun_smul (f : SoergelRing k n) (t : (M.soergelTensor m).carrier) :
    φ.extendFun (f • t) = f • φ.extendFun t := by
  induction f using MvPolynomial.induction_on generalizing t with
  | C c =>
    rw [← algebraMap_eq, algebraMap_smul, algebraMap_smul, extendFun_k_smul]
  | add p q hp hq => rw [add_smul, add_smul, extendFun_add, hp, hq]
  | mul_X p l hp => rw [mul_smul, mul_smul, hp, extendFun_X_smul]

theorem extendFun_right_smul (g : SoergelRing k n) (t : (M.soergelTensor m).carrier) :
    φ.extendFun (((1 : SoergelRing k n) ⊗ₜ[k] g) • t) =
      ((1 : SoergelRing k n) ⊗ₜ[k] g) • φ.extendFun t := by
  have key : ∀ x, φ.toFun (((1 : SoergelRing k n) ⊗ₜ[k] g) • x) =
      ((1 : SoergelRing k n) ⊗ₜ[k] g) • φ.toFun x := by
    induction g using MvPolynomial.induction_on with
    | C c =>
      intro x
      rw [show ((1 : SoergelRing k n) ⊗ₜ[k] (C c : SoergelRing k n)) =
          algebraMap k (EnvelopingRing k n) c by
        rw [Algebra.TensorProduct.algebraMap_apply', algebraMap_eq],
        algebraMap_smul, algebraMap_smul, map_smul]
    | add p q hp hq => intro x; rw [TensorProduct.tmul_add, add_smul, add_smul, map_add, hp, hq]
    | mul_X p l hp =>
      intro x
      rw [show ((1 : SoergelRing k n) ⊗ₜ[k] (p * X l)) =
          ((1 : SoergelRing k n) ⊗ₜ[k] p) * rightVar (k := k) l by
        rw [rightVar, Algebra.TensorProduct.tmul_mul_tmul, one_mul],
        mul_smul, mul_smul, hp, φ.map_right]
  simp only [extendFun, coord₀_right, coord₁_right, key, smul_add]
  rw [smul_comm (X (BraidGroup.left m) : SoergelRing k n) ((1 : SoergelRing k n) ⊗ₜ[k] g)]

/-- The bimodule map `B_m ⊗ M ⟶ N` sending `r ⊗ x` to `r φ(x)`. -/
def extend : M.soergelTensor m ⟶ N where
  toLinearMap :=
    { toFun := φ.extendFun
      map_add' := φ.extendFun_add
      map_smul' := fun e t ↦ by
        simp only [RingHom.id_apply]
        induction e using TensorProduct.induction_on generalizing t with
        | zero =>
          rw [zero_smul (EnvelopingRing k n) t]
          refine Eq.trans ?_ (zero_smul (EnvelopingRing k n) (φ.extendFun t)).symm
          rw [extendFun, coord₀_zero, coord₁_zero, map_zero, smul_zero, add_zero]
        | tmul a b =>
          have h : (a ⊗ₜ[k] b) = (a ⊗ₜ[k] (1 : SoergelRing k n)) * (1 ⊗ₜ[k] b) := by simp
          rw [h, mul_smul, mul_smul, ← smul_eq_tmul_one_smul, ← smul_eq_tmul_one_smul,
            extendFun_smul, extendFun_right_smul]
        | add a b ha hb => rw [add_smul, add_smul, extendFun_add, ha, hb] }
  map_mem := by
    intro d t ht
    obtain ⟨h₀, h₁⟩ := coord_mem ht
    refine Submodule.add_mem _ (by simpa using φ.map_mem h₀) ?_
    have := smul_mem_grading (isWeightedHomogeneous_X k (fun _ ↦ (2 : ℤ)) (BraidGroup.left m))
      (φ.map_mem h₁)
    rwa [show d - 1 - 1 + 2 = d by ring] at this

theorem extend_apply (t : (M.soergelTensor m).carrier) :
    φ.extend.toLinearMap t =
      φ.toFun (coord₀ t) + (X (BraidGroup.left m) : SoergelRing k n) • φ.toFun (coord₁ t) := rfl

end LiftDatum

end Canon.Lemmas.LinkHomology
