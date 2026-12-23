/-
The functions on the general linear group are the coefficients of its representations.
-/
import Canon.Lemmas.AlgebraicGroup.GeneralLinearHopf
import Canon.Lemmas.AlgebraicGroup.GeneralLinearSmooth
import Canon.Lemmas.FurtherTheorems.OpenCell.GlPoints
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.LowestFunctions
import Canon.Lemmas.Unicity.Density
import Canon.QuantumGroup.QuantumQuiver.Reduction.MomentSquare

/-!
# The functions on `GL_N` and the coefficients of its representations

The functions on the group of a root datum are the matrix coefficients of the finite-dimensional
representations of its Lie algebra whose weights lie in the character lattice.  For the root datum
of `GL_N` these are the polynomials in the coordinates and the inverse determinant.

The coefficients of the natural representation give a map out of the coordinate ring of `GL_N`.  It
is injective because every invertible matrix is that of a complex point.  It is surjective because
an irreducible subspace of functions is recovered from a coefficient of lowest weight, and such a
coefficient is a product of trailing minors and of the inverse determinant.

## Main results

* `QuantumGroup.ReflectionCoend.exists_bialgEquiv_classicalFunctions`: the isomorphism, which takes
  the coordinates to the coefficients of the natural representation.
* `QuantumGroup.ReflectionCoend.exists_algEquiv_classicalFunctions`: the same in the reversed basis.
-/

noncomputable section

open TensorProduct QuantumGroup.ReductiveDatum QuantumGroup.QuiverFrobenius
  QuantumGroup.ReductiveDatum.envelopingAlgebra ChainFactorization ShortProofs.GoodLocus
  FurtherTheorems.PuncturedSurface FurtherTheorems.PuncturedSurface.OpenCell
  Module.GeneralLinearBasis HopfAlgebra

namespace QuantumGroup.ReflectionCoend

section General

variable {k A H : Type*} [CommRing k] [CommRing A] [Bialgebra k A] [CommRing H] [Bialgebra k H]

/-- The image of a map of bialgebras contains the coefficients of its elements. -/
theorem lid_rTensor_comul_mem (π : A →ₐc[k] H) (ψ : H →ₗ[k] k) (g : A) :
    TensorProduct.lid k H (ψ.rTensor H (Coalgebra.comul (π g))) ∈ (π : A →ₐ[k] H).range := by
  rw [← CoalgHomClass.map_comp_comul_apply]
  generalize Coalgebra.comul (R := k) g = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add]; exact add_mem hu hv
  | tmul u v => exact ⟨ψ (π u) • v, by simp⟩

/-- The image of a map of bialgebras contains the translates of its elements. -/
theorem rid_lTensor_comul_mem (π : A →ₐc[k] H) (ψ : H →ₗ[k] k) (g : A) :
    TensorProduct.rid k H (ψ.lTensor H (Coalgebra.comul (π g))) ∈ (π : A →ₐ[k] H).range := by
  rw [← CoalgHomClass.map_comp_comul_apply]
  generalize Coalgebra.comul (R := k) g = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add]; exact add_mem hu hv
  | tmul u v => exact ⟨ψ (π v) • u, by simp⟩

end General

section Comatrix

universe u

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ} {c : Fin n → Fin n → H}

/-- A matrix of coefficients as a map out of the functions on `GL_n`. -/
theorem exists_bialgHom_of_isComatrix (hc : FDComod.IsComatrix (k := k) c) :
    ∃ π : CoordRing k n →ₐc[k] H, ∀ i j, π (GeneralLinearQuotient.entry k n i j) = c i j := by
  let f : CoordRing k n →ₐ[k] H :=
    (points k n H).symm (GeneralLinearQuotient.comatrixUnit hc)
  have hf : ∀ i j, f (GeneralLinearQuotient.entry k n i j) = c i j :=
    fun i j => points_symm_apply _ _ false i j
  refine ⟨BialgHom.ofAlgHom f ?_ ?_, hf⟩
  · exact GeneralLinearQuotient.algHom_ext fun i j ↦ by simp [HopfAlgebra.counit_entry, hf, hc.2]
  · exact GeneralLinearQuotient.algHom_ext fun i j ↦ by simp [HopfAlgebra.comul_entry, hf, hc.1]

end Comatrix

variable {N : ℕ}

/-- The value of a function at the identity. -/
theorem functional_one (f : ClassicalFunctions (gl N)) :
    functional (gl N) f 1 = Coalgebra.counit (R := ℂ) f :=
  rfl

/-- The value of the coefficients at the identity. -/
theorem counit_entry (i j : Fin N) :
    Coalgebra.counit (R := ℂ) (entry i j) = if i = j then 1 else 0 := by
  rw [← functional_one, functional_entry, map_one, Matrix.one_apply]

/-- The coordinates of `GL_N` are coefficients of the natural representation. -/
theorem exists_coordHom : ∃ π : CoordRing ℂ N →ₐc[ℂ] ClassicalFunctions (gl N),
    ∀ i j, π (GeneralLinearQuotient.entry ℂ N i j) = entry i j :=
  exists_bialgHom_of_isComatrix ⟨OpenCell.comul_entry, counit_entry⟩

variable (N) in
/-- The functions on `GL_N` as functions on the group of the root datum. -/
def coordHom : CoordRing ℂ N →ₐc[ℂ] ClassicalFunctions (gl N) :=
  exists_coordHom.choose

theorem coordHom_entry (i j : Fin N) :
    coordHom N (GeneralLinearQuotient.entry ℂ N i j) = entry i j :=
  exists_coordHom.choose_spec i j

variable (N) in
/-- The functions that are polynomials in the coordinates and the inverse determinant. -/
def coordRange : Subalgebra ℂ (ClassicalFunctions (gl N)) :=
  (coordHom N : CoordRing ℂ N →ₐ[ℂ] ClassicalFunctions (gl N)).range

theorem regularCoeff_mem (ψ : Module.Dual ℂ (ClassicalFunctions (gl N)))
    {f : ClassicalFunctions (gl N)} (hf : f ∈ coordRange N) : regularCoeff ψ f ∈ coordRange N := by
  obtain ⟨g, rfl⟩ := hf
  exact lid_rTensor_comul_mem (coordHom N) ψ g

theorem translate_mem (a : (gl N).envelopingAlgebra ℂ) {f : ClassicalFunctions (gl N)}
    (hf : f ∈ coordRange N) : translate (gl N) a f ∈ coordRange N := by
  obtain ⟨g, rfl⟩ := hf
  exact rid_lTensor_comul_mem (coordHom N) (evalAt (gl N) a) g

section Coordinates

-- the module structures of `O(G)` agree only after unfolding its ring structure
set_option backward.isDefEq.respectTransparency false

variable (N) in
/-- The matrix of the natural representation. -/
def entryMatrix : Matrix (Fin N) (Fin N) (ClassicalFunctions (gl N)) :=
  .of entry

/-- The translation on the right multiplies the matrix by that of the vector. -/
theorem map_rightDerivation (y : (gl N).lieAlgebra ℂ) :
    (entryMatrix N).map (rightDerivation y) =
      entryMatrix N * (lieVectorRep N y).map (algebraMap ℂ (ClassicalFunctions (gl N))) := by
  ext i j
  refine functional_injective _ (LinearMap.ext fun b => ?_)
  change functional (gl N) (translate (gl N) (ι (gl N) ℂ y) (entry i j)) b = _
  rw [functional_translate, functional_entry, map_mul, lift_ι, Matrix.mul_apply, Matrix.mul_apply,
    map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.map_apply, mul_comm (entryMatrix N i k), ← Algebra.smul_def, map_smul,
    LinearMap.smul_apply, smul_eq_mul, mul_comm]
  exact congrArg (_ * ·) (functional_entry i k b).symm

/-- The translation on the left multiplies the matrix by that of the vector. -/
theorem map_leftDerivation (y : (gl N).lieAlgebra ℂ) :
    (entryMatrix N).map (leftDerivation y) =
      (lieVectorRep N y).map (algebraMap ℂ (ClassicalFunctions (gl N))) * entryMatrix N := by
  ext i j
  refine functional_injective _ (LinearMap.ext fun b => ?_)
  change functional (gl N) (regularCoeff (evalAt (gl N) (ι (gl N) ℂ y)) (entry i j)) b = _
  rw [functional_regularCoeff, evalAt_apply, functional_translate, functional_entry, map_mul,
    lift_ι, Matrix.mul_apply, Matrix.mul_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.map_apply, ← Algebra.smul_def, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact congrArg (_ * ·) (functional_entry k j b).symm

/-- A block of a product, when no term of the product passes through an index outside. -/
theorem submatrix_mul_of_eq_zero {R : Type*} [NonUnitalNonAssocSemiring R] (s : Fin N → Prop)
    [DecidablePred s] {A B : Matrix (Fin N) (Fin N) R}
    (h : ∀ i k j, s i → ¬ s k → s j → A i k * B k j = 0) :
    (A * B).submatrix (Subtype.val : {i // s i} → Fin N) (Subtype.val : {i // s i} → Fin N) =
      A.submatrix (Subtype.val : {i // s i} → Fin N) (Subtype.val : {i // s i} → Fin N) *
        B.submatrix Subtype.val Subtype.val := by
  ext i j
  rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Fintype.sum_subtype_add_sum_subtype s,
    Finset.sum_eq_zero (s := (Finset.univ : Finset {k // ¬ s k})) fun k _ => h i k j i.2 k.2 j.2,
    add_zero]
  rfl

variable (N) in
/-- The block of the matrix of the natural representation with the indices from `m` on. -/
abbrev block (m : ℕ) :
    Matrix {i : Fin N // m ≤ i} {i : Fin N // m ≤ i} (ClassicalFunctions (gl N)) :=
  (entryMatrix N).submatrix Subtype.val Subtype.val

variable (N) in
/-- The trailing principal minors. -/
def minor (m : ℕ) : ClassicalFunctions (gl N) :=
  (block N m).det

/-- A lower triangular vector multiplies the trailing minors by its trace on the right. -/
theorem translate_minor {m : ℕ} {y : (gl N).lieAlgebra ℂ}
    (hy : ∀ k j : Fin N, ¬ m ≤ k → m ≤ j → lieVectorRep N y k j = 0) :
    translate (gl N) (ι (gl N) ℂ y) (minor N m) =
      (∑ i : {i : Fin N // m ≤ i}, lieVectorRep N y i i) • minor N m := by
  have h := derivation_det (rightDerivation y) (M := block N m)
    (X := ((lieVectorRep N y).map (algebraMap ℂ (ClassicalFunctions (gl N)))).submatrix
      Subtype.val Subtype.val) (by
    rw [← submatrix_mul_of_eq_zero (fun i : Fin N => m ≤ i) fun i k j _ hk hj => by
      rw [Matrix.map_apply, hy k j hk hj, map_zero, mul_zero], ← map_rightDerivation]
    rfl)
  refine h.trans ?_
  rw [Algebra.smul_def, map_sum]
  rfl

/-- A diagonal vector multiplies the trailing minors by its trace on the left. -/
theorem regularCoeff_minor {m : ℕ} {y : (gl N).lieAlgebra ℂ}
    (hy : ∀ i k : Fin N, m ≤ i → ¬ m ≤ k → lieVectorRep N y i k = 0) :
    regularCoeff (evalAt (gl N) (ι (gl N) ℂ y)) (minor N m) =
      (∑ i : {i : Fin N // m ≤ i}, lieVectorRep N y i i) • minor N m := by
  have h := derivation_det (leftDerivation y) (M := (block N m).transpose)
    (X := (((lieVectorRep N y).map (algebraMap ℂ (ClassicalFunctions (gl N)))).submatrix
      (Subtype.val : {i : Fin N // m ≤ i} → _)
      (Subtype.val : {i : Fin N // m ≤ i} → _)).transpose) (by
    rw [← Matrix.transpose_mul,
      ← submatrix_mul_of_eq_zero (fun i : Fin N => m ≤ i) fun i k j hi hk _ => by
        rw [Matrix.map_apply, hy i k hi hk, map_zero, zero_mul], ← map_leftDerivation]
    rfl)
  rw [Matrix.det_transpose, Matrix.trace_transpose] at h
  refine h.trans ?_
  rw [Algebra.smul_def, map_sum]
  rfl

variable (N) in
/-- The weight of a trailing minor. -/
def trailing (m : ℕ) : Fin N → ℤ :=
  ∑ i : {i : Fin N // m ≤ i}, Pi.single (i : Fin N) 1

theorem trailing_apply (m : ℕ) (i : Fin N) : trailing N m i = if m ≤ i then 1 else 0 := by
  rw [trailing, Finset.sum_apply]
  by_cases h : m ≤ i
  · rw [Finset.sum_eq_single (⟨i, h⟩ : {i : Fin N // m ≤ i})
      (fun j _ hj => Pi.single_eq_of_ne (fun e => hj (Subtype.ext e.symm)) _)
      (fun h => absurd (Finset.mem_univ _) h), if_pos h, Pi.single_eq_same]
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun j _ => Pi.single_eq_of_ne (fun e : i = j => h (e ▸ j.2)) _

/-- **The trailing principal minors are coefficients of lowest weight.** -/
theorem isLowestCoefficient_minor (m : ℕ) : IsLowestCoefficient (trailing N m) (minor N m) := by
  have hμ (μ : (Fin N → ℤ) →+ ℤ) :
      ∑ i : {i : Fin N // m ≤ i}, lieVectorRep N (lieAlgebra.h (gl N) ℂ μ) i i =
        (μ (trailing N m) : ℂ) := by
    simp [lieVectorRep_h, coweightMatrix, trailing]
  refine isLowestCoefficient_iff.2 ⟨?_, mem_weightSpace.2 fun μ => ?_, fun p => ?_, fun μ => ?_⟩
  · rw [functional_one]
    refine ((Bialgebra.counitAlgHom ℂ (ClassicalFunctions (gl N))).map_det _).trans ?_
    rw [← Matrix.det_one (n := {i : Fin N // m ≤ i})]
    congr 1
    ext i j
    refine (counit_entry _ _).trans ?_
    simp [Matrix.one_apply, Subtype.ext_iff]
  · rw [translate_minor, hμ]
    intro k j hk hj
    rw [lieVectorRep_h, coweightMatrix]
    exact Matrix.diagonal_apply_ne _ fun h => hk (h ▸ hj)
  · rw [translate_minor, Finset.sum_eq_zero, zero_smul]
    · intro i _
      rw [lieVectorRep_f, Matrix.single_apply_of_ne]
      rintro ⟨h₁, h₂⟩
      exact lowIndex_ne_highIndex p (h₂.trans h₁.symm)
    · intro k j hk hj
      rw [lieVectorRep_f, Matrix.single_apply_of_ne]
      rintro ⟨rfl, rfl⟩
      exact hk (hj.trans (Nat.le_succ _))
  · rw [regularCoeff_minor, hμ]
    intro i k hi hk
    rw [lieVectorRep_h, coweightMatrix]
    exact Matrix.diagonal_apply_ne _ fun h => hk (h ▸ hi)

/-- The constant function is the coefficient of weight zero. -/
theorem isLowestCoefficient_one :
    IsLowestCoefficient (0 : Fin N → ℤ) (1 : ClassicalFunctions (gl N)) :=
  isLowestCoefficient_iff.2 ⟨(functional_one _).trans Bialgebra.counit_one, one_mem_weightSpace,
    fun p => (rightDerivation (lieAlgebra.f (gl N) ℂ p)).map_one_eq_zero, fun μ =>
      (leftDerivation (lieAlgebra.h (gl N) ℂ μ)).map_one_eq_zero.trans (by simp)⟩

/-- The minors are polynomials in the coordinates. -/
theorem minor_mem (m : ℕ) : minor N m ∈ coordRange N := by
  let X : Matrix (Fin N) (Fin N) (CoordRing ℂ N) := .of (GeneralLinearQuotient.entry ℂ N)
  refine ⟨(X.submatrix (Subtype.val : {i : Fin N // m ≤ i} → Fin N) Subtype.val).det, ?_⟩
  refine (AlgHom.map_det _ _).trans (congrArg Matrix.det (Matrix.ext fun i j => ?_))
  exact coordHom_entry _ _

/-- The determinant is invertible. -/
theorem exists_minor_zero_mul_eq_one : ∃ u ∈ coordRange N, minor N 0 * u = 1 := by
  let U := points ℂ N (CoordRing ℂ N) (AlgHom.id ℂ _)
  refine ⟨_, ⟨U.inv.det, rfl⟩, ?_⟩
  have h : minor N 0 = coordHom N U.val.det := by
    refine (Matrix.det_submatrix_equiv_self
      (Equiv.subtypeUnivEquiv fun i : Fin N => Nat.zero_le i) (entryMatrix N)).trans ?_
    refine (congrArg Matrix.det (Matrix.ext fun i j => ?_)).trans
      (AlgHom.map_det (coordHom N : CoordRing ℂ N →ₐ[ℂ] ClassicalFunctions (gl N)) _).symm
    exact (coordHom_entry i j).symm
  rw [h]
  refine (map_mul (coordHom N) _ _).symm.trans ?_
  rw [← Matrix.det_mul, U.val_inv, Matrix.det_one, map_one]

/-- An increasing weight with nonnegative values is that of a product of trailing minors. -/
theorem exists_isLowestCoefficient_of_monotone {x : Fin N → ℤ} (hx : Monotone x)
    (h0 : ∀ i, 0 ≤ x i) : ∃ D ∈ coordRange N, IsLowestCoefficient x D := by
  induction hn : (∑ i, x i).toNat using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  by_cases hx0 : x = 0
  · exact ⟨1, one_mem _, hx0 ▸ isLowestCoefficient_one⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx0
  obtain ⟨m, hm, hmin⟩ := wellFounded_lt.has_min {i | x i ≠ 0} ⟨i, hi⟩
  have hm1 : 1 ≤ x m := by
    have := h0 m
    have hm' : x m ≠ 0 := hm
    omega
  have hlt : ∀ i, i < m → x i = 0 := fun i him => by
    by_contra h
    exact hmin i h him
  have hy (i : Fin N) : (x - trailing N m) i = x i - if (m : ℕ) ≤ i then 1 else 0 := by
    rw [Pi.sub_apply, trailing_apply]
  have hge : ∀ i : Fin N, (m : ℕ) ≤ i → 1 ≤ x i := fun i h => hm1.trans (hx h)
  have hle : ∀ i, (x - trailing N m) i ≤ x i := fun i => by
    rw [hy]
    split_ifs <;> omega
  suffices h : (∑ i, (x - trailing N m) i).toNat < n ∧ Monotone (x - trailing N m) ∧
      ∀ i, 0 ≤ (x - trailing N m) i by
    obtain ⟨D, hD, hD'⟩ := ih _ h.1 h.2.1 h.2.2 rfl
    refine ⟨D * minor N m, mul_mem hD (minor_mem m), ?_⟩
    rw [← sub_add_cancel x (trailing N m)]
    exact hD'.mul (isLowestCoefficient_minor m)
  refine ⟨?_, fun i j hij => ?_, fun i => ?_⟩
  · have h1 : ∑ i, (x - trailing N m) i < ∑ i, x i :=
      Finset.sum_lt_sum (fun i _ => hle i) ⟨m, Finset.mem_univ m, by rw [hy, if_pos le_rfl]; omega⟩
    have h2 : 0 < ∑ i, x i :=
      Finset.sum_pos' (fun i _ => h0 i) ⟨m, Finset.mem_univ m, by omega⟩
    omega
  · rw [hy, hy]
    have h1 := hx hij
    have hij' : (i : ℕ) ≤ j := hij
    split_ifs with h2 h3 h3
    · omega
    · omega
    · rw [hlt i (not_le.1 h2)]
      have := hge j h3
      omega
    · omega
  · rw [hy]
    split_ifs with h
    · have := hge i h
      omega
    · have := h0 i
      omega

/-- The weight of a coefficient of lowest weight is antidominant. -/
theorem coroot_nonpos_of_isLowestCoefficient {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {x : Λ}
    {c : ClassicalFunctions G} (hc : IsLowestCoefficient x c) (i : I) : G.coroot i x ≤ 0 := by
  obtain ⟨V, hV, v, φ, hv, h1, -, hbot, -⟩ := hc
  by_contra! hi
  have hx : envelopingAlgebra.weightSpace G ℂ V.ρ x ≠ ⊥ := fun h => by
    rw [h, Submodule.mem_bot] at hv
    rw [hv, map_zero] at h1
    exact zero_ne_one h1
  have h := hbot (Finsupp.single i (G.coroot i x)) (Finsupp.single_nonneg.2 hi.le)
    (Finsupp.single_ne_zero.2 hi.ne')
  rw [Finsupp.linearCombination_single] at h
  exact ShortProofs.GoodLocus.weightSpace_reflect_ne_bot V.ρ i hx h

/-- The coefficients of lowest weight on `GL_N` have increasing weights. -/
theorem monotone_of_isLowestCoefficient {x : Fin N → ℤ} {c : ClassicalFunctions (gl N)}
    (hc : IsLowestCoefficient x c) : Monotone x := by
  intro i j hij
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show (i : ℕ) ≤ j from hij)
  induction k generalizing j with
  | zero => exact (congrArg x (Fin.ext hk)).ge
  | succ k ih =>
    have hj := j.isLt
    have h : x ⟨i + k, by omega⟩ - x ⟨i + k + 1, by omega⟩ ≤ 0 :=
      coroot_nonpos_of_isLowestCoefficient hc ⟨i + k, by omega⟩
    rw [show j = ⟨i + k + 1, by omega⟩ from Fin.ext hk]
    exact (ih (j := ⟨i + k, by omega⟩) (Nat.le_add_right _ _) rfl).trans (sub_nonpos.1 h)

/-- **The coefficients of lowest weight on `GL_N`** are products of minors and of the inverse
determinant. -/
theorem mem_of_isLowestCoefficient {x : Fin N → ℤ} {c : ClassicalFunctions (gl N)}
    (hc : IsLowestCoefficient x c) : c ∈ coordRange N := by
  obtain ⟨u, hu, hu1⟩ := exists_minor_zero_mul_eq_one (N := N)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ i, 0 ≤ x i + k := ⟨∑ i, (x i).natAbs, fun i => by
    have h := Finset.single_le_sum (f := fun i => (x i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    omega⟩
  have hpow (k : ℕ) : IsLowestCoefficient (k • trailing N 0) (minor N 0 ^ k) := by
    induction k with
    | zero =>
      rw [zero_smul, pow_zero]
      exact isLowestCoefficient_one
    | succ k ih =>
      rw [succ_nsmul, pow_succ]
      exact ih.mul (isLowestCoefficient_minor 0)
  have hck := hc.mul (hpow k)
  obtain ⟨D, hD, hD'⟩ := exists_isLowestCoefficient_of_monotone
    (monotone_of_isLowestCoefficient hck) fun i => by
      rw [Pi.add_apply, Pi.smul_apply, trailing_apply, if_pos (Nat.zero_le _), nsmul_one]
      exact hk i
  have h : c = D * u ^ k := by
    rw [← hck.unique hD', mul_assoc, ← mul_pow, hu1, one_pow, mul_one]
  exact h ▸ mul_mem hD (pow_mem hu k)

/-- A representation other than zero has a coefficient of lowest weight. -/
theorem exists_isLowestCoefficient {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} (V : ClassicalRep G ℂ)
    [Module.Finite ℂ V.V] [Nontrivial V.V] : ∃ (x : Λ) (v : V.V) (φ : Module.Dual ℂ V.V),
      IsLowestCoefficient x (ClassicalFunctions.coeff V v φ) := by
  obtain ⟨h, hh⟩ := exists_height G
  let T : Set Λ := {x | envelopingAlgebra.weightSpace G ℂ V.ρ x ≠ ⊥}
  have hT : T.Finite := WellFoundedGT.finite_ne_bot_of_iSupIndep
    (envelopingAlgebra.iSupIndep_weightSpace V.ρ)
  have hT0 : T.Nonempty := by
    by_contra h0
    refine bot_ne_top (V.iSup_weightSpace ▸ (iSup_eq_bot.2 fun x => ?_).symm :
      (⊥ : Submodule ℂ V.V) = ⊤)
    by_contra hx
    exact h0 ⟨x, hx⟩
  obtain ⟨x, hx, hmin⟩ := hT.exists_minimalFor h T hT0
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hx
  obtain ⟨π, -, hπ⟩ := exists_components V.ρ V.iSup_weightSpace
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero ℂ hv0
  refine ⟨x, v, (ψ v)⁻¹ • ψ ∘ₗ π x, V, inferInstance, v, _, hv, ?_, fun y hy u hu => ?_,
    fun ν hν hν0 => ?_, rfl⟩
  · rw [LinearMap.smul_apply, LinearMap.comp_apply, (hπ x x v hv).1 rfl, smul_eq_mul,
      inv_mul_cancel₀ hψ]
  · rw [LinearMap.smul_apply, LinearMap.comp_apply, (hπ x y u hu).2 hy, map_zero, smul_zero]
  · by_contra hne
    have h1 := hmin (j := x - Finsupp.linearCombination ℤ G.root ν) hne
    have h2 := height_pos hh hν hν0
    rw [map_sub] at h1
    omega

/-- **An irreducible subspace of functions is recovered from a coefficient of lowest weight**, so it
consists of polynomials in the coordinates and the inverse determinant. -/
theorem le_coordRange_of_irreducible {M : Submodule ℂ (ClassicalFunctions (gl N))}
    [Module.Finite ℂ M] (hM : ∀ a, ∀ f ∈ M, translate (gl N) a f ∈ M) (h0 : M ≠ ⊥)
    (hirr : ∀ P ≤ M, (∀ a, ∀ f ∈ P, translate (gl N) a f ∈ P) → P = ⊥ ∨ P = M) :
    ∀ f ∈ M, f ∈ coordRange N := by
  let V : ClassicalRep (gl N) ℂ :=
    { V := M
      ρ := restrictRep (translate (gl N)) hM
      locallyFinite := fun _ =>
        ⟨⊤, Submodule.mem_top, inferInstance, fun _ _ _ => Submodule.mem_top⟩
      iSup_weightSpace := iSup_weightSpace_restrictRep (iSup_weightSpace_translate (gl N)) hM }
  have : Module.Finite ℂ V.V := inferInstanceAs (Module.Finite ℂ M)
  have : Nontrivial V.V := Submodule.nontrivial_iff_ne_bot.2 h0
  obtain ⟨x, v, φ, hc⟩ := exists_isLowestCoefficient V
  have hc0 : ClassicalFunctions.coeff V v φ ≠ 0 := fun h => by
    have h1 := (isLowestCoefficient_iff.1 hc).1
    rw [h, map_zero, LinearMap.zero_apply] at h1
    exact zero_ne_one h1
  obtain ⟨φ', hφ'⟩ := LinearMap.exists_extend (p := M) φ
  let j := regularCoeff φ'
  have hj (a : (gl N).envelopingAlgebra ℂ) (f : ClassicalFunctions (gl N)) :
      translate (gl N) a (j f) = j (translate (gl N) a f) := translate_regularCoeff φ' f a
  have hv : j v.1 = ClassicalFunctions.coeff V v φ :=
    functional_injective _ (LinearMap.ext fun a => by
      rw [functional_regularCoeff]
      exact LinearMap.congr_fun hφ' (restrictRep (translate (gl N)) hM a v))
  have hv0 : v.1 ≠ 0 := fun h => hc0 (by rw [← hv, h, map_zero])
  have hker : M ⊓ LinearMap.ker j = ⊥ := by
    refine (hirr _ inf_le_left fun a f hf => ⟨hM a f hf.1, ?_⟩).resolve_right fun h => ?_
    · change j _ = 0
      rw [← hj, show j f = 0 from hf.2, map_zero]
    · exact hc0 (hv ▸ (h.ge v.2).2)
  have hR : M ⊓ (Subalgebra.toSubmodule (coordRange N)).comap j = M := by
    refine (hirr _ inf_le_left fun a f hf => ⟨hM a f hf.1, ?_⟩).resolve_left fun h => ?_
    · have := translate_mem a (show j f ∈ coordRange N from hf.2)
      rwa [hj] at this
    · exact hv0 ((Submodule.mem_bot ℂ).1 (h.le ⟨v.2, (hv ▸ mem_of_isLowestCoefficient hc :
        j v.1 ∈ coordRange N)⟩))
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (j ∘ₗ M.subtype)
    (LinearMap.ker_eq_bot'.2 fun w hw => Subtype.ext
      ((Submodule.mem_bot ℂ).1 (hker.le ⟨w.2, hw⟩)))
  intro f hf
  have h : regularCoeff (evalAt (gl N) 1 ∘ₗ M.subtype ∘ₗ g) (j f) = f :=
    functional_injective _ (LinearMap.ext fun a => by
      rw [functional_regularCoeff, hj]
      refine (congrArg (fun w : M => evalAt (gl N) 1 w.1)
        (LinearMap.congr_fun hg ⟨_, hM a f hf⟩)).trans ?_
      change functional (gl N) (translate (gl N) a f) 1 = _
      rw [functional_translate, one_mul])
  exact h ▸ regularCoeff_mem _ (hR.ge hf).2

/-- A finite-dimensional invariant subspace of functions consists of polynomials in the coordinates
and the inverse determinant. -/
theorem le_coordRange (M : Submodule ℂ (ClassicalFunctions (gl N))) [Module.Finite ℂ M]
    (hM : ∀ a, ∀ f ∈ M, translate (gl N) a f ∈ M) :
    M ≤ Subalgebra.toSubmodule (coordRange N) := by
  induction hn : Module.finrank ℂ M using Nat.strong_induction_on generalizing M with
  | _ n ih =>
  rcases eq_or_ne M ⊥ with rfl | h0
  · exact bot_le
  by_cases hirr : ∀ P ≤ M, (∀ a, ∀ f ∈ P, translate (gl N) a f ∈ P) → P = ⊥ ∨ P = M
  · exact le_coordRange_of_irreducible hM h0 hirr
  push Not at hirr
  obtain ⟨P, hPM, hP, hP0, hP1⟩ := hirr
  obtain ⟨Q, hQ, hPQ, rfl⟩ := hasStableComplements_classicalFunctions (gl N) M P inferInstance
    ((isStable_iff_forall_translate (gl N) M).2 hM)
    ((isStable_iff_forall_translate (gl N) P).2 hP) hPM
  have hQM : Q ≠ P ⊔ Q := fun h => hP0 (by rw [← hPQ, inf_eq_left.2 (hPM.trans h.ge)])
  have := Submodule.finiteDimensional_of_le hPM
  have := Submodule.finiteDimensional_of_le (le_sup_right : Q ≤ P ⊔ Q)
  exact sup_le
    (ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt (hPM.lt_of_ne hP1)) P hP rfl)
    (ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt (le_sup_right.lt_of_ne hQM)) Q
      ((isStable_iff_forall_translate (gl N) Q).1 hQ) rfl)

/-- Every function on `GL_N` is a polynomial in the coordinates and the inverse determinant. -/
theorem surjective_coordHom : Function.Surjective (coordHom N) := fun f => by
  obtain ⟨M, hf, hfin, hM⟩ :=
    (RightComodule.self ℂ (ClassicalFunctions (gl N))).exists_finite_stable f
  exact le_coordRange M ((isStable_iff_forall_translate (gl N) M).1 hM) hf

/-- Every invertible matrix is that of a complex point. -/
theorem exists_toMatrix_eq (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.det ≠ 0) :
    ∃ y : AffineGroup.Points ℂ (ClassicalFunctions (gl N)) ℂ, toMatrix y = A := by
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun A => ∃ y : AffineGroup.Points ℂ (ClassicalFunctions (gl N)) ℂ, toMatrix y = A) A hA
    (fun D hD => ?_) (fun t => ?_) ?_
  · rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff] at hD
    obtain ⟨y, -, hy⟩ := exists_toMatrix_eq_diagonal D fun i => hD i (Finset.mem_univ i)
    exact ⟨y, hy⟩
  · rcases t.hij.lt_or_gt with h | h
    · obtain ⟨y, -, hy⟩ := exists_toMatrix_eq_upper (U := t.toMatrix)
        (Matrix.blockTriangular_transvection h.le t.c) (by simp)
      exact ⟨y, hy⟩
    · obtain ⟨y, -, hy⟩ := exists_toMatrix_eq_lower (L := t.toMatrix)
        (Matrix.blockTriangular_transvection (b := OrderDual.toDual) h.le t.c) (by simp)
      exact ⟨y, hy⟩
  · rintro _ _ - - ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x * y, toMatrix_mul x y⟩

/-- The coordinates and the inverse determinant satisfy no further relations. -/
theorem injective_coordHom : Function.Injective (coordHom N) := by
  obtain ⟨e⟩ := exists_algEquiv_away_det ℂ N
  have hdet : (Matrix.of fun i j => MvPolynomial.X (i, j) :
      Matrix (Fin N) (Fin N) (MvPolynomial (Fin N × Fin N) ℂ)).det ≠ 0 :=
    Matrix.det_mvPolynomialX_ne_zero (Fin N) ℂ
  have := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hdet)
  have : IsDomain (CoordRing ℂ N) := e.toMulEquiv.isDomain
  refine (injective_iff_map_eq_zero _).2 fun g hg => ?_
  by_contra hg0
  obtain ⟨f, hf⟩ := Unicity.exists_algHom_apply_ne_zero (k := ℂ) hg0
  obtain ⟨y, hy⟩ := exists_toMatrix_eq (points ℂ N ℂ f : Matrix (Fin N) (Fin N) ℂ)
    ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _)).ne_zero
  have h : y.hom.comp (coordHom N : CoordRing ℂ N →ₐ[ℂ] ClassicalFunctions (gl N)) = f :=
    GeneralLinearQuotient.algHom_ext fun i j => by
      change y.hom (coordHom N _) = _
      rw [coordHom_entry]
      exact congrFun (congrFun hy i) j
  refine hf ?_
  rw [← h]
  change y.hom (coordHom N g) = 0
  rw [hg, map_zero]

end Coordinates

/-- **The functions on `GL_N` are the coefficients of the representations of its root datum**: the
coordinates are the coefficients of the natural representation. -/
theorem exists_bialgEquiv_classicalFunctions :
    ∃ e : CoordRing ℂ N ≃ₐc[ℂ] ClassicalFunctions (gl N),
      ∀ i j, e (GeneralLinearQuotient.entry ℂ N i j) = entry i j :=
  ⟨BialgEquiv.ofBijective (coordHom N) ⟨injective_coordHom, surjective_coordHom⟩, coordHom_entry⟩

/-- The functions on `GL_N` in the coordinates of the reversed basis. -/
theorem exists_algEquiv_classicalFunctions :
    ∃ e : CoordRing ℂ N ≃ₐ[ℂ] ClassicalFunctions (gl N),
      ∀ i j, e (glGen N i j) = entry i.rev j.rev := by
  obtain ⟨e, he⟩ := exists_bialgEquiv_classicalFunctions (N := N)
  obtain ⟨r, hr⟩ := exists_bialgHom_of_isComatrix (k := ℂ)
    (c := fun i j : Fin N => GeneralLinearQuotient.entry ℂ N i.rev j.rev)
    ⟨fun i j => (HopfAlgebra.comul_entry _ _).trans (Equiv.sum_comp Fin.revPerm _).symm,
      fun i j => by simp [HopfAlgebra.counit_entry]⟩
  have h : (r : CoordRing ℂ N →ₐ[ℂ] CoordRing ℂ N).comp r = AlgHom.id ℂ _ :=
    GeneralLinearQuotient.algHom_ext fun i j => by simp [hr]
  exact ⟨(AlgEquiv.ofAlgHom (r : CoordRing ℂ N →ₐ[ℂ] CoordRing ℂ N) r h h).trans e,
    fun i j => (congrArg e (hr i j)).trans (he _ _)⟩

end QuantumGroup.ReflectionCoend

end
