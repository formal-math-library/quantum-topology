/-
Cyclic pointed pre-modular categories with a given twist.
-/
import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.AbelianCocycle.PairingMatrix
import Canon.Lemmas.ReshetikhinTuraev.PointedColours
import Canon.Lemmas.ReshetikhinTuraev.ProductWeight
import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.SimpleEndScalar
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.TensorCat.Invertible

/-!
# Cyclic pointed categories with twist `ξ ^ (x²)`

Let `ξ` be a scalar with `ξ ^ (2 N) = 1` and `ξ ^ (N N) = 1`.  A pre-modular category over an
algebraically closed field is a cyclic pointed category of `ξ` when its simple objects have
dimension `1` and are, up to isomorphism, a family `V` indexed by `ℤ/N` with
`V x ⊗ V y ≅ V (x + y)` and twists `ξ ^ (x²)`.

The double braiding of `V x` and `V y` is then `ξ ^ (2 x y)`, so the category is modular when
`ξ ^ 2` has order `N`, its dimension is `N`, and the invariant of a coloured closed braid with
colours `x` is `ξ ^ (xᵀ A x)` for the linking matrix `A`.

## Main results

* `TensorCat.isModular_of_cyclic`, `TensorCat.premodularDim_of_cyclic`.
* `TensorCat.endScalar_colouredTrace_of_cyclic`.
* `TensorCat.exists_cyclic`: such categories exist.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

/-- The exponent `x²` on representatives may be computed before or after reducing a sum
modulo `N`. -/
theorem zpow_val_sq_add {K : Type*} [Field K] {N : ℕ} [NeZero N] {ξ : K}
    (h₁ : ξ ^ (2 * N) = 1) (h₂ : ξ ^ (N * N) = 1) (x y : ZMod N) :
    ξ ^ ((x.val + y.val) ^ 2) = ξ ^ ((x + y).val ^ 2) := by
  obtain ⟨t, ht⟩ : ∃ t, x.val + y.val = (x + y).val + N * t :=
    ⟨(x.val + y.val) / N, by rw [ZMod.val_add]; exact (Nat.mod_add_div _ _).symm⟩
  rw [ht, show ((x + y).val + N * t) ^ 2 =
    (x + y).val ^ 2 + 2 * N * ((x + y).val * t) + N * N * t ^ 2 by ring, pow_add, pow_add,
    pow_mul ξ (2 * N), pow_mul ξ (N * N), h₁, h₂, one_pow, one_pow, mul_one, mul_one]

section Category

variable {K : Type} [Field K] [IsAlgClosed K] {N : ℕ} [NeZero N] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear K C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {V : ZMod N → C} {ξ : K}

omit [NeZero N] in
/-- In a cyclic pointed category the unit object is the member of `0`, endomorphisms of the
members are scalars, their dimensions are `1` and their twists are the scalars `ξ ^ (x²)`. -/
private theorem cyclic_facts (hP : IsPremodular K θ)
    (hd : ∀ S : C, Simple S → ribbonScalarDim K θ S = 1) (hs : ∀ x, Simple (V x))
    (hu : ∀ S : C, Simple S → ∃! x, Nonempty (S ≅ V x))
    (hadd : ∀ x y, Nonempty (V x ⊗ V y ≅ V (x + y)))
    (htw : ∀ x, twistScalar K θ (V x) = ξ ^ (x.val ^ 2)) :
    Nonempty (V 0 ≅ 𝟙_ C) ∧ (∀ x (f : V x ⟶ V x), ∃ a : K, f = a • 𝟙 (V x)) ∧
      𝟙 (𝟙_ C) ≠ 0 ∧ (∀ x, ribbonDim θ (V x) = 𝟙 (𝟙_ C)) ∧
      ∀ x, θ.hom.app (V x) = ξ ^ (x.val ^ 2) • 𝟙 (V x) := by
  have := hP.1
  have hone : Simple (𝟙_ C) := IsFusion.simple_unit K C
  have hsc := simple_end_scalar_of_isAlgClosed K (C := C)
  obtain ⟨x₀, ⟨e₀⟩, -⟩ := hu _ hone
  obtain ⟨e⟩ := hadd x₀ x₀
  have hx : x₀ + x₀ = x₀ :=
    (hu _ hone).unique ⟨(λ_ (𝟙_ C)).symm ≪≫ (e₀ ⊗ᵢ e₀) ≪≫ e⟩ ⟨e₀⟩
  obtain rfl : x₀ = 0 := add_eq_left.1 hx
  refine ⟨⟨e₀.symm⟩, fun x f => hsc (V x) (hs x) f, id_nonzero _, fun x => ?_, fun x => ?_⟩
  · obtain ⟨a, ha⟩ := hsc _ hone (ribbonDim θ (V x))
    have h : ribbonScalarDim K θ (V x) = 1 := hd _ (hs x)
    rw [ribbonScalarDim, ha, endScalar_smul_id K (id_nonzero _)] at h
    rw [ha, h, one_smul]
  · obtain ⟨a, ha⟩ := hsc _ (hs x) (θ.hom.app (V x))
    have h := htw x
    rw [twistScalar, ha] at h
    have := hs x
    have hne : 𝟙 (V x) ≠ 0 := id_nonzero _
    have h' := (endScalar_smul_id K hne a).symm.trans h
    rw [ha, h']

omit [IsAlgClosed K] in
/-- The scalar `ξ` of a cyclic pointed category is not zero. -/
private theorem ne_zero_of_pow_eq_one (h₁ : ξ ^ (2 * N) = 1) : ξ ≠ 0 := fun h => by
  rw [h, zero_pow (mul_ne_zero two_ne_zero (NeZero.ne N))] at h₁
  exact zero_ne_one h₁

/-- The double braiding of two members of a cyclic pointed category is the scalar
`ξ ^ (2 x y)`. -/
private theorem endScalar_sPairing_cyclic (hP : IsPremodular K θ)
    (hd : ∀ S : C, Simple S → ribbonScalarDim K θ S = 1) (hs : ∀ x, Simple (V x))
    (hu : ∀ S : C, Simple S → ∃! x, Nonempty (S ≅ V x))
    (hadd : ∀ x y, Nonempty (V x ⊗ V y ≅ V (x + y)))
    (htw : ∀ x, twistScalar K θ (V x) = ξ ^ (x.val ^ 2))
    (h₁ : ξ ^ (2 * N) = 1) (h₂ : ξ ^ (N * N) = 1) (x y : ZMod N) :
    endScalar K (sPairing θ (V x) (V y)) = ξ ^ (2 * (x.val * y.val)) := by
  obtain ⟨-, -, h1, hdim, hθx⟩ := cyclic_facts hP hd hs hu hadd htw
  have := hP.1
  have := IsMultitensor.monoidalPreadditiveB (k := K) (C := C)
  have := IsMultitensor.monoidalLinear (k := K) (C := C)
  obtain ⟨e⟩ := hadd x y
  have hξ := ne_zero_of_pow_eq_one h₁
  have hs' : θ.hom.app (V x ⊗ V y) = ξ ^ ((x + y).val ^ 2) • 𝟙 (V x ⊗ V y) := by
    have hn : e.hom ≫ θ.hom.app (V (x + y)) = θ.hom.app (V x ⊗ V y) ≫ e.hom :=
      θ.hom.naturality e.hom
    refine (cancel_mono e.hom).1 (hn.symm.trans ?_)
    rw [hθx]
    simp
  have h := hP.2.1 (V x) (V y)
  have ht : θ.hom.app (V x) ⊗ₘ θ.hom.app (V y) =
      (ξ ^ (x.val ^ 2) * ξ ^ (y.val ^ 2)) • 𝟙 (V x ⊗ V y) := by
    rw [hθx, hθx]
    simp [MonoidalCategory.tensorHom_def, smul_smul, mul_comm]
  rw [hs', ht, Linear.comp_smul, Linear.comp_smul, Category.comp_id,
    ← zpow_val_sq_add h₁ h₂ x y,
    show (x.val + y.val) ^ 2 = x.val ^ 2 + y.val ^ 2 + 2 * (x.val * y.val) by ring,
    pow_add, pow_add, ← smul_smul (ξ ^ (x.val ^ 2) * ξ ^ (y.val ^ 2))] at h
  have hcc := smul_right_injective (V x ⊗ V y ⟶ V x ⊗ V y)
    (mul_ne_zero (pow_ne_zero _ hξ) (pow_ne_zero _ hξ)) h
  rw [sPairing, ← hcc, ribbonTrace_smul]
  change endScalar K (ξ ^ (2 * (x.val * y.val)) • ribbonDim θ (V x ⊗ V y)) = _
  rw [ribbonDim_tensor hP.2.1, hdim, hdim, Category.comp_id]
  exact endScalar_smul_id K h1 _

omit [NeZero N] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] in
/-- The classes of simple objects of a cyclic pointed category are the elements of `ℤ/N`. -/
theorem bijective_mk_cyclic (hs : ∀ x, Simple (V x))
    (hu : ∀ S : C, Simple S → ∃! x, Nonempty (S ≅ V x)) :
    Function.Bijective fun x => SimpleClass.mk (h := hs x) (V x) := by
  refine ⟨fun x y h => ?_, fun a => ?_⟩
  · have := hs x
    have := hs y
    exact (hu _ (hs x)).unique ⟨Iso.refl _⟩ ((SimpleClass.mk_eq_mk_iff _ _).1 h)
  · obtain ⟨x, ⟨e⟩, -⟩ := hu a.out inferInstance
    have := hs x
    exact ⟨x, ((SimpleClass.mk_eq_mk_iff (V x) a.out).2 ⟨e.symm⟩).trans (SimpleClass.mk_out a)⟩

/-- **A cyclic pointed category with `ξ ^ 2` of order `N` is modular.** -/
theorem isModular_of_cyclic (hP : IsPremodular K θ)
    (hd : ∀ S : C, Simple S → ribbonScalarDim K θ S = 1) (hs : ∀ x, Simple (V x))
    (hu : ∀ S : C, Simple S → ∃! x, Nonempty (S ≅ V x))
    (hadd : ∀ x y, Nonempty (V x ⊗ V y ≅ V (x + y)))
    (htw : ∀ x, twistScalar K θ (V x) = ξ ^ (x.val ^ 2))
    (h₁ : ξ ^ (2 * N) = 1) (h₂ : ξ ^ (N * N) = 1) (hord : orderOf (ξ ^ 2) = N) :
    IsModular K θ := by
  classical
  let e : ZMod N ≃ SimpleClass C := Equiv.ofBijective _ (bijective_mk_cyclic hs hu)
  have hfin : Finite (SimpleClass C) := Finite.of_equiv _ e
  refine ⟨hP, hfin, ?_⟩
  have : Fintype (SimpleClass C) := Fintype.ofEquiv _ e
  let u : Kˣ := Units.mk0 ξ (ne_zero_of_pow_eq_one h₁)
  have hu₁ : u ^ (2 * N) = 1 := Units.ext (by simpa [u] using h₁)
  have hu₂ : u ^ (N * N) = 1 := Units.ext (by simpa [u] using h₂)
  have hordu : orderOf (u ^ 2) = N := by
    rw [← orderOf_units, Units.val_pow_eq_pow_val]
    exact hord
  have hS : sMatrix K θ =
      (PairingMatrix.matrix (k := K) fun g h : Multiplicative (ZMod N) =>
        groupCohomology.cyclicBraid u g h * groupCohomology.cyclicBraid u h g).submatrix
        (e.symm.trans Multiplicative.ofAdd) (e.symm.trans Multiplicative.ofAdd) := by
    ext a b
    obtain ⟨x, rfl⟩ := e.surjective a
    obtain ⟨y, rfl⟩ := e.surjective b
    have := hs x
    have := hs y
    obtain ⟨ex⟩ := SimpleClass.nonempty_out_mk_iso (V x)
    obtain ⟨ey⟩ := SimpleClass.nonempty_out_mk_iso (V y)
    rw [sMatrix, Matrix.submatrix_apply, Equiv.trans_apply, Equiv.trans_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, PairingMatrix.matrix_apply]
    refine (congrArg (endScalar K) (sPairing_congr θ ex ey)).trans ?_
    rw [endScalar_sPairing_cyclic hP hd hs hu hadd htw h₁ h₂,
      groupCohomology.cyclicBraid_mul_cyclicBraid]
    simp [u, ← pow_mul]
  rw [Matrix.nondegenerate_iff_det_ne_zero, hS, Matrix.det_submatrix_equiv_self]
  exact (PairingMatrix.det_matrix_ne_zero_iff _
    (groupCohomology.mulAbelianCocycles₃.cyclic u hu₁ hu₂).2.pairing_mul_left
    (groupCohomology.mulAbelianCocycles₃.cyclic u hu₁ hu₂).2.pairing_mul_right).2
    ((groupCohomology.cyclicBraid_radical_trivial_iff u hu₁).2 hordu)

omit [IsAlgClosed K] in
/-- **A cyclic pointed category has dimension `N`.** -/
theorem premodularDim_of_cyclic (hP : IsPremodular K θ)
    (hd : ∀ S : C, Simple S → ribbonScalarDim K θ S = 1) (hs : ∀ x, Simple (V x))
    (hu : ∀ S : C, Simple S → ∃! x, Nonempty (S ≅ V x)) : premodularDim K θ = N := by
  rw [premodularDim, if_pos hP, premodularDimAux,
    ← finsum_comp_equiv (Equiv.ofBijective _ (bijective_mk_cyclic hs hu))]
  simp only [hd _ (SimpleClass.simple_out _), one_pow]
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    mul_one]

/-- **The invariant of a coloured closed braid in a cyclic pointed category** is
`ξ ^ (xᵀ A x)` for the linking matrix `A` and the colours `x` read on their representatives in
`0, …, N - 1`. -/
theorem endScalar_colouredTrace_of_cyclic [HasBiproduct V] (hP : IsPremodular K θ)
    (hd : ∀ S : C, Simple S → ribbonScalarDim K θ S = 1) (hs : ∀ x, Simple (V x))
    (hu : ∀ S : C, Simple S → ∃! x, Nonempty (S ≅ V x))
    (hadd : ∀ x y, Nonempty (V x ⊗ V y ≅ V (x + y)))
    (htw : ∀ x, twistScalar K θ (V x) = ξ ^ (x.val ^ 2))
    (h₁ : ξ ^ (2 * N) = 1) (h₂ : ξ ^ (N * N) = 1) {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (col : ReshetikhinTuraev.Component w → ZMod N) :
    endScalar K (ReshetikhinTuraev.braidClosureValue.colouredTrace θ V w col) =
      ξ ^ dotProduct (fun c => ((col c).val : ℤ))
        ((ReshetikhinTuraev.linkingMatrix w).mulVec fun c => ((col c).val : ℤ)) := by
  obtain ⟨h0, hend, h1, hdim, hθx⟩ := cyclic_facts hP hd hs hu hadd htw
  have := hP.1
  have := IsMultitensor.monoidalPreadditiveB (k := K) (C := C)
  have := IsMultitensor.monoidalLinear (k := K) (C := C)
  rw [ReshetikhinTuraev.endScalar_colouredTrace_eq_zpow V hP.2.1 h0 hadd hend hdim h1
    (fun x => ξ ^ (x.val ^ 2)) hθx (ne_zero_of_pow_eq_one h₁)
    (fun x y => (x.val : ℤ) * (y.val : ℤ)) (fun x => ?_) (fun x y => ?_) w col]
  · exact congrArg (ξ ^ ·) (ReshetikhinTuraev.weightedExponent_prod_eq_dotProduct
      (fun x : ZMod N => (x.val : ℤ)) w col)
  · rw [← Nat.cast_mul, zpow_natCast, sq]
  · rw [← zpow_val_sq_add h₁ h₂ x y,
      show (x.val : ℤ) * y.val + y.val * x.val = ((2 * (x.val * y.val) : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, ← pow_add, ← pow_add]
    ring_nf

end Category

/-- **Cyclic pointed categories exist**: graded vector spaces with the cyclic abelian cocycle
of `ξ`. -/
theorem exists_cyclic {N : ℕ} [NeZero N] {ξ : ℂ} (h₁ : ξ ^ (2 * N) = 1)
    (h₂ : ξ ^ (N * N) = 1) :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C) (_ : BraidedCategory C) (_ : RightRigidCategory C)
      (_ : Limits.HasFiniteBiproducts C) (θ : 𝟭 C ≅ 𝟭 C) (V : ZMod N → C),
      IsPremodular ℂ θ ∧
        (∀ S : C, Simple S → IsInvertible S ∧ ribbonScalarDim ℂ θ S = 1) ∧
        (∀ x, Simple (V x)) ∧ (∀ S : C, Simple S → ∃! x, Nonempty (S ≅ V x)) ∧
        (∀ x y, Nonempty (V x ⊗ V y ≅ V (x + y))) ∧
        ∀ x, twistScalar ℂ θ (V x) = ξ ^ (x.val ^ 2) := by
  let u : ℂˣ := Units.mk0 ξ (ne_zero_of_pow_eq_one h₁)
  let ζ := groupCohomology.mulAbelianCocycles₃.cyclic (n := N) u
    (Units.ext (by simpa [u] using h₁)) (Units.ext (by simpa [u] using h₂))
  let ω := groupCohomology.mulAbelianCocycles₃.toCocycle ζ
  let L : ZMod N → VecG ℂ ω := fun x => VecG.single ℂ ω (Multiplicative.ofAdd x)
  have hcls : ∀ S : VecG ℂ ω, Simple S → ∃! x, Nonempty (S ≅ L x) := fun S hS => by
    obtain ⟨g, hg⟩ := (VecG.simpleClassEquiv ℂ ω).surjective (SimpleClass.mk S)
    rw [VecG.simpleClassEquiv_apply, SimpleClass.mk_eq_mk_iff] at hg
    obtain ⟨e⟩ := hg
    refine ⟨g.toAdd, ⟨e.symm⟩, fun y ⟨e'⟩ => ?_⟩
    exact (congrArg Multiplicative.toAdd (VecG.single_iso_iff.mp ⟨e ≪≫ e'⟩)).symm
  refine ⟨VecG ℂ ω, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, VecG.twist ζ, L, VecG.isPremodular_twist ζ, fun S hS => ?_,
    fun x => inferInstance, hcls, fun x y => VecG.nonempty_single_tensor_single_iso _ _,
    fun x => ?_⟩
  · obtain ⟨x, ⟨e⟩, -⟩ := hcls S hS
    constructor
    · obtain ⟨e₁⟩ := VecG.nonempty_single_tensor_single_iso (k := ℂ) (ω := ω) (Multiplicative.ofAdd x)
        (Multiplicative.ofAdd x)⁻¹
      obtain ⟨e₂⟩ := VecG.nonempty_single_tensor_single_iso (k := ℂ) (ω := ω) (Multiplicative.ofAdd x)⁻¹
        (Multiplicative.ofAdd x)
      rw [mul_inv_cancel] at e₁
      rw [inv_mul_cancel] at e₂
      obtain ⟨e₀⟩ := VecG.nonempty_unit_iso_single (k := ℂ) (ω := ω)
      exact (IsInvertible.of_tensorIso (e₁ ≪≫ e₀.symm) (e₂ ≪≫ e₀.symm)).of_iso e.symm
    · rw [ribbonScalarDim, ribbonDim_eq_of_iso (VecG.twist ζ) e]
      exact VecG.ribbonScalarDim_twist_single ζ _
  · rw [VecG.twistScalar_twist_single]
    change ((groupCohomology.cyclicBraid u _ _ : ℂˣ) : ℂ) = _
    simp [groupCohomology.cyclicBraid, u, sq]

end TensorCat
