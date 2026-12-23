import Canon.Lemmas.SharedLemmas.Switch.FiniteClusterType.RootForm

/-!
# The Euler form of an ordering of the simple roots

For an ordering of the indices of a Cartan datum, the Euler form is the triangular half of the
symmetrized form of the root lattice.
-/

open QuantumGroup

namespace SharedLemmas.ClusterType

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (C : CartanDatum ι)

/-- The symmetrized form on two elements of the root lattice. -/
theorem form_apply (x y : ι → ℤ) : (rootForm C).form x y = C.form x (C.toWeight y) := rfl

/-- The square of an element of the root lattice. -/
theorem form_self (x : ι → ℤ) : (rootForm C).form x x = C.rootNorm x := rfl

/-- The symmetrized form at a simple root on the left. -/
theorem form_single_left (i : ι) (x : ι → ℤ) :
    (rootForm C).form (Pi.single i 1) x = C.d i * C.toWeight x i := by
  rw [form_apply, C.form_single_left]
  push_cast
  rfl

/-- The simple reflection of the root lattice at the index `i`. -/
noncomputable def refl (i : ι) : (ι → ℤ) ≃ₗ[ℤ] (ι → ℤ) :=
  Module.reflection (x := (rootLatticeDatum C).simpleRoot i)
    (f := (rootLatticeDatum C).simpleCoroot i)
    ((rootLatticeDatum C).pairing_simpleCoroot_simpleRoot i i |>.trans (C.cartan_diag i))

/-- The simple reflection is that of the Cartan datum. -/
theorem refl_apply (i : ι) (x : ι → ℤ) : refl C i x = C.rootReflection i x :=
  Module.reflection_apply _ _

/-- A simple reflection is its own inverse. -/
@[simp]
theorem refl_refl (i : ι) (x : ι → ℤ) : refl C i (refl C i x) = x := by
  rw [refl_apply, refl_apply, C.rootReflection_rootReflection]

/-- A simple reflection changes the sign of its simple root. -/
theorem refl_single_self (i : ι) : refl C i (Pi.single i 1) = -Pi.single i 1 := by
  rw [refl_apply, C.rootReflection_single]

/-- A simple reflection changes only the coordinate of its index. -/
theorem refl_apply_of_ne {i j : ι} (h : j ≠ i) (x : ι → ℤ) : refl C i x j = x j := by
  simp [refl_apply, CartanDatum.rootReflection, h]

variable (r : ι → ℕ)

/-- The Euler form of the ordering `r`: on two distinct simple roots it is the symmetrized form if
the second comes first, and zero otherwise; on a simple root with itself it is half of the form. -/
noncomputable def euler : (ι → ℤ) →ₗ[ℤ] (ι → ℤ) →ₗ[ℤ] ℚ :=
  (Pi.basisFun ℤ ι).constr ℤ fun i => (Pi.basisFun ℤ ι).constr ℤ fun j =>
    if i = j then (rootForm C).form (Pi.single i 1) (Pi.single i 1) / 2
    else if r j < r i then (rootForm C).form (Pi.single i 1) (Pi.single j 1) else 0

/-- The Euler form on two simple roots. -/
theorem euler_single_single (i j : ι) :
    euler C r (Pi.single i 1) (Pi.single j 1) =
      if i = j then (C.d i : ℚ) else if r j < r i then (C.d i * C.cartan i j : ℚ) else 0 := by
  rw [← Pi.basisFun_apply, ← Pi.basisFun_apply, euler, Module.Basis.constr_basis,
    Module.Basis.constr_basis]
  simp only [form_single_left, C.toWeight_single, CartanDatum.simpleRoot, C.cartan_diag]
  split_ifs <;> push_cast <;> ring

variable {r}

/-- The Euler form is linear in the second variable. -/
theorem euler_add_smul (x y z : ι → ℤ) (t : ℤ) :
    euler C r x (y + t • z) = euler C r x y + t * euler C r x z := by
  rw [map_add, map_zsmul, zsmul_eq_mul]

/-- The Euler form is linear in the first variable. -/
theorem add_smul_euler (x y z : ι → ℤ) (t : ℤ) :
    euler C r (x + t • z) y = euler C r x y + t * euler C r z y := by
  rw [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, zsmul_eq_mul]

/-- The Euler form is odd in the first variable. -/
@[simp]
theorem neg_euler (x y : ι → ℤ) : euler C r (-x) y = -euler C r x y := by
  rw [map_neg, LinearMap.neg_apply]

/-- The symmetrization of the Euler form is the symmetrized form. -/
theorem euler_add_euler (hr : r.Injective) (x y : ι → ℤ) :
    euler C r x y + euler C r y x = (rootForm C).form x y := by
  suffices h : euler C r + (euler C r).flip = (rootForm C).form from
    LinearMap.congr_fun (LinearMap.congr_fun h x) y
  refine LinearMap.ext_basis (Pi.basisFun ℤ ι) (Pi.basisFun ℤ ι) fun i j => ?_
  have hs : (C.d i * C.cartan i j : ℚ) = C.d j * C.cartan j i := by exact_mod_cast C.symm i j
  simp only [Pi.basisFun_apply, LinearMap.add_apply, LinearMap.flip_apply, euler_single_single,
    form_single_left, C.toWeight_single, CartanDatum.simpleRoot]
  rcases eq_or_ne i j with rfl | hij
  · simp only [if_true, C.cartan_diag]
    push_cast
    ring
  · rcases (hr.ne hij).lt_or_gt with h | h
    · rw [if_neg hij, if_neg h.not_gt, if_neg hij.symm, if_pos h, zero_add, hs]
    · rw [if_neg hij, if_pos h, if_neg hij.symm, if_neg h.not_gt, add_zero]

/-- Twice the Euler form of a vector with itself is its square. -/
theorem two_mul_euler_self (hr : r.Injective) (x : ι → ℤ) :
    2 * euler C r x x = (rootForm C).form x x := by
  rw [← euler_add_euler C hr, two_mul]

/-- The Euler form only depends on the order that the ranks define. -/
theorem euler_congr {r r' : ι → ℕ} (h : ∀ i j, r i < r j ↔ r' i < r' j) :
    euler C r = euler C r' := by
  simp only [euler, h]

/-- Reversing an ordering exchanges the two variables of the Euler form. -/
theorem euler_reverse {r r' : ι → ℕ} (h : ∀ i j, r' i < r' j ↔ r j < r i) (x y : ι → ℤ) :
    euler C r' x y = euler C r y x := by
  suffices h : euler C r' = (euler C r).flip from LinearMap.congr_fun (LinearMap.congr_fun h x) y
  refine LinearMap.ext_basis (Pi.basisFun ℤ ι) (Pi.basisFun ℤ ι) fun i j => ?_
  have hs : (C.d i * C.cartan i j : ℚ) = C.d j * C.cartan j i := by exact_mod_cast C.symm i j
  rcases eq_or_ne i j with rfl | hij
  · simp [euler_single_single]
  · simp [euler_single_single, hij, hij.symm, h, hs]

/-- The reflection in the first index `i` of an ordering carries its Euler form to that of the
ordering with `i` moved to the end. -/
theorem euler_refl_rotate {r r' : ι → ℕ} {i : ι} (hfirst : ∀ j, j ≠ i → r i < r j)
    (hlast : ∀ j, j ≠ i → r' j < r' i)
    (hrest : ∀ p q, p ≠ i → q ≠ i → (r' p < r' q ↔ r p < r q)) (x y : ι → ℤ) :
    euler C r' (refl C i x) (refl C i y) = euler C r x y := by
  suffices h : (euler C r').compl₁₂ (refl C i).toLinearMap (refl C i).toLinearMap = euler C r from
    LinearMap.congr_fun (LinearMap.congr_fun h x) y
  refine LinearMap.ext_basis (Pi.basisFun ℤ ι) (Pi.basisFun ℤ ι) fun p q => ?_
  have hs : (C.d p * C.cartan p i : ℚ) = C.d i * C.cartan i p := by exact_mod_cast C.symm p i
  have hd : (C.cartan i i : ℚ) = 2 := by exact_mod_cast C.cartan_diag i
  simp only [Pi.basisFun_apply, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, refl_apply,
    CartanDatum.rootReflection, C.toWeight_single, CartanDatum.simpleRoot, map_sub, map_zsmul,
    LinearMap.sub_apply, LinearMap.smul_apply, euler_single_single, if_true]
  simp only [zsmul_eq_mul]
  by_cases hp : p = i <;> by_cases hq : q = i
  · subst hp hq
    simp only [if_true, hd]
    ring
  · subst hp
    simp only [if_true, hd, Ne.symm hq, if_false, hlast q hq, (hfirst q hq).not_gt]
    ring
  · subst hq
    simp only [if_true, hd, hp, if_false, hfirst p hp, (hlast p hp).not_gt, hs]
    ring
  · simp only [hp, Ne.symm hq, if_false, hlast q hq, (hlast p hp).not_gt, if_true, hrest q p hq hp]
    ring

/-- Against the first simple root of an ordering the Euler form reads off a coordinate. -/
theorem euler_first_left {i : ι} (hfirst : ∀ j, j ≠ i → r i < r j) (y : ι → ℤ) :
    euler C r (Pi.single i 1) y = C.d i * y i := by
  suffices h : euler C r (Pi.single i 1) =
      (C.d i : ℚ) • (Algebra.linearMap ℤ ℚ ∘ₗ LinearMap.proj i) by
    rw [h]; simp
  refine (Pi.basisFun ℤ ι).ext fun j => ?_
  rcases eq_or_ne i j with rfl | hij
  · simp [euler_single_single]
  · simp [euler_single_single, hij, (hfirst j hij.symm).not_gt]

/-- With the first simple root on the right the Euler form reads off minus a coordinate of the
reflected vector. -/
theorem euler_first_right {i : ι} (hr : r.Injective) (hfirst : ∀ j, j ≠ i → r i < r j)
    (y : ι → ℤ) : euler C r y (Pi.single i 1) = -(C.d i * refl C i y i) := by
  have h := euler_add_euler C hr (Pi.single i 1) y
  rw [euler_first_left C hfirst, form_single_left] at h
  simp only [refl_apply, CartanDatum.rootReflection, Pi.sub_apply, Pi.smul_apply,
    Pi.single_eq_same, smul_eq_mul, mul_one, Int.cast_sub]
  linarith

end SharedLemmas.ClusterType
