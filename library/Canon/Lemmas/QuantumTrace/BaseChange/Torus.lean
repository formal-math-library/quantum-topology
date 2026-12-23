/-
Change of coefficients of a quantum torus along a homomorphism of commutative rings.
-/
import Canon.Lemmas.Skein.QuantumTorusLattice
import Canon.Lemmas.QuantumTrace.TorusMap

/-!
# The change of coefficients of a quantum torus

A homomorphism of commutative rings `f : R → R'` which sends the unit `q` to the unit `q'`
induces a ring homomorphism from the quantum torus over `R` at `q` to the quantum torus over `R'`
at `q'`, for the same lattice and the same form: it applies `f` to the coefficients of the basis
vectors `e a` and keeps the basis vectors.  This file constructs it and records how it behaves
with respect to the basis, the lattice subalgebras, the maps induced by homomorphisms of
lattices and the tensor product of two quantum tori.

## Main definitions and statements

* `Skein.QuantumTorus.baseChange f hq`: the ring homomorphism.
* `Skein.QuantumTorus.baseChange_e`, `Skein.QuantumTorus.baseChange_smul`,
  `Skein.QuantumTorus.coeff_baseChange`, `Skein.QuantumTorus.baseChange_eq_sum`: its values on
  the basis, semilinearity, coefficients, expansion in the basis.
* `Skein.QuantumTorus.baseChange_mem_latticeSubalgebra`: lattice subalgebras are preserved.
* `Skein.QuantumTorus.baseChange_map`: compatibility with the maps of `Skein.QuantumTorus.map`.
* `Skein.QuantumTorus.tensorBaseChange f q q' ω₁ ω₂`: the induced semilinear map between the
  tensor products of two quantum tori, with `Skein.QuantumTorus.tensorBaseChange_tmul` and
  `Skein.QuantumTorus.tensorBaseChange_mapTensor`.
-/

open scoped TensorProduct

noncomputable section

namespace Skein.QuantumTorus

variable {R R' : Type*} [CommRing R] [CommRing R'] {q : Rˣ} {q' : R'ˣ}
  {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}

/-- The change of coefficients of a quantum torus along a ring homomorphism `f : R → R'`, as an
`f`-semilinear map: it sends the combination `∑ r_a • e a` of the basis vectors over `R` to the
combination `∑ f (r_a) • e a` of the basis vectors over `R'`.  The two units `q` and `q'` are
arbitrary here; the map is multiplicative when `f q = q'` (`Skein.QuantumTorus.baseChange`). -/
def baseChangeSemilinear (f : R →+* R') (q : Rˣ) (q' : R'ˣ) (ω : Λ →+ Λ →+ ℤ) :
    QuantumTorus R q ω →ₛₗ[f] QuantumTorus R' q' ω :=
  ((basis q' ω).repr.symm : (Λ →₀ R') →ₗ[R'] QuantumTorus R' q' ω).comp
    ((Finsupp.mapRange.linearMap f.toSemilinearMap).comp
      ((basis q ω).repr : QuantumTorus R q ω →ₗ[R] (Λ →₀ R)))

/-- The change of coefficients sends a basis vector to the basis vector of the same index. -/
theorem baseChangeSemilinear_e (f : R →+* R') (q : Rˣ) (q' : R'ˣ) (ω : Λ →+ Λ →+ ℤ) (a : Λ) :
    baseChangeSemilinear f q q' ω (e q ω a) = e q' ω a := by
  have h1 : (basis q ω).repr (e q ω a) = Finsupp.single a 1 := repr_e a
  have h2 : (Finsupp.mapRange.linearMap f.toSemilinearMap) (Finsupp.single a (1 : R)) =
      Finsupp.single a (1 : R') :=
    (Finsupp.mapRange_single (f := f) (hf := map_zero f)).trans
      (congrArg (Finsupp.single a) (map_one f))
  change (basis q' ω).repr.symm ((Finsupp.mapRange.linearMap f.toSemilinearMap)
    ((basis q ω).repr (e q ω a))) = e q' ω a
  rw [h1, h2, Module.Basis.repr_symm_single_one, basis_apply]

/-- A power of the unit `q` is sent to the same power of the unit `q'`. -/
theorem map_units_zpow (f : R →+* R') (hq : f (q : R) = (q' : R')) (n : ℤ) :
    f ((q ^ n : Rˣ) : R) = ((q' ^ n : R'ˣ) : R') := by
  have h : Units.map (f : R →* R') q = q' := Units.ext hq
  rw [← h, ← map_zpow]
  rfl

/-- The change of coefficients is multiplicative when `f q = q'`. -/
theorem baseChangeSemilinear_mul (f : R →+* R') (hq : f (q : R) = (q' : R'))
    (x y : QuantumTorus R q ω) :
    baseChangeSemilinear f q q' ω (x * y) =
      baseChangeSemilinear f q q' ω x * baseChangeSemilinear f q q' ω y := by
  have hy : ∀ a : Λ, ∀ y : QuantumTorus R q ω,
      baseChangeSemilinear f q q' ω (e q ω a * y) =
        e q' ω a * baseChangeSemilinear f q q' ω y := by
    intro a
    have h : (baseChangeSemilinear f q q' ω).comp (LinearMap.mulLeft R (e q ω a)) =
        (LinearMap.mulLeft R' (e q' ω a)).comp (baseChangeSemilinear f q q' ω) := by
      refine (basis q ω).ext fun b => ?_
      rw [basis_apply]
      change baseChangeSemilinear f q q' ω (e q ω a * e q ω b) =
        e q' ω a * baseChangeSemilinear f q q' ω (e q ω b)
      rw [e_mul_e, LinearMap.map_smulₛₗ, baseChangeSemilinear_e, baseChangeSemilinear_e,
        e_mul_e, map_units_zpow f hq]
    exact fun y => LinearMap.congr_fun h y
  have h : (baseChangeSemilinear f q q' ω).comp (LinearMap.mulRight R y) =
      (LinearMap.mulRight R' (baseChangeSemilinear f q q' ω y)).comp
        (baseChangeSemilinear f q q' ω) := by
    refine (basis q ω).ext fun a => ?_
    rw [basis_apply]
    change baseChangeSemilinear f q q' ω (e q ω a * y) =
      baseChangeSemilinear f q q' ω (e q ω a) * baseChangeSemilinear f q q' ω y
    rw [hy, baseChangeSemilinear_e]
  exact LinearMap.congr_fun h x

/-- The **change of coefficients** of a quantum torus along a ring homomorphism `f : R → R'` with
`f q = q'`: the ring homomorphism from the quantum torus over `R` at `q` to the quantum torus
over `R'` at `q'`, on the same lattice with the same form, which applies `f` to the coefficients
of the basis vectors `e a`. -/
def baseChange (f : R →+* R') (hq : f (q : R) = (q' : R')) :
    QuantumTorus R q ω →+* QuantumTorus R' q' ω where
  toFun := baseChangeSemilinear f q q' ω
  map_one' := by
    rw [← e_zero (q := q) (ω := ω), baseChangeSemilinear_e, e_zero]
  map_mul' := baseChangeSemilinear_mul f hq
  map_zero' := map_zero _
  map_add' := map_add _

/-- The change of coefficients sends a basis vector to the basis vector of the same index. -/
theorem baseChange_e (f : R →+* R') (hq : f (q : R) = (q' : R')) (a : Λ) :
    baseChange (ω := ω) f hq (e q ω a) = e q' ω a :=
  baseChangeSemilinear_e f q q' ω a

/-- The change of coefficients is semilinear: a scalar goes to its image. -/
theorem baseChange_smul (f : R →+* R') (hq : f (q : R) = (q' : R')) (r : R)
    (x : QuantumTorus R q ω) :
    baseChange f hq (r • x) = f r • baseChange f hq x :=
  (baseChangeSemilinear f q q' ω).map_smulₛₗ r x

/-- The change of coefficients sends a scalar of the quantum torus to its image. -/
theorem baseChange_algebraMap (f : R →+* R') (hq : f (q : R) = (q' : R')) (r : R) :
    baseChange (ω := ω) f hq (algebraMap R (QuantumTorus R q ω) r) =
      algebraMap R' (QuantumTorus R' q' ω) (f r) := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, baseChange_smul, map_one]

/-- The coefficients of the change of coefficients are the images of the coefficients. -/
theorem coeff_baseChange (f : R →+* R') (hq : f (q : R) = (q' : R')) (x : QuantumTorus R q ω) :
    coeff q' ω (baseChange f hq x) = Finsupp.mapRange f (map_zero f) (coeff q ω x) := by
  rw [← coeff_eq_repr, ← coeff_eq_repr]
  change (basis q' ω).repr ((basis q' ω).repr.symm
    ((Finsupp.mapRange.linearMap f.toSemilinearMap) ((basis q ω).repr x))) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- The change of coefficients of an element `x` of a quantum torus, in the basis: the sum, over
the exponents `a` of `x`, of the image under `f` of the coefficient of `x` at `a` times the basis
vector `e a`. -/
theorem baseChange_eq_sum (f : R →+* R') (hq : f (q : R) = (q' : R')) (x : QuantumTorus R q ω) :
    baseChange f hq x = ∑ a ∈ (coeff q ω x).support, f (coeff q ω x a) • e q' ω a := by
  have hx : ∑ a ∈ (coeff q ω x).support, coeff q ω x a • e q ω a = x := by
    have h := (basis q ω).linearCombination_repr x
    rw [coeff_eq_repr, Finsupp.linearCombination_apply, Finsupp.sum] at h
    simpa only [basis_apply] using h
  conv_lhs => rw [← hx]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [baseChange_smul, baseChange_e]

/-- The change of coefficients carries every lattice subalgebra into the lattice subalgebra of
the same lattice. -/
theorem baseChange_mem_latticeSubalgebra (f : R →+* R') (hq : f (q : R) = (q' : R'))
    {L : AddSubmonoid Λ} {x : QuantumTorus R q ω} (hx : x ∈ latticeSubalgebra q ω L) :
    baseChange f hq x ∈ latticeSubalgebra q' ω L := by
  rw [mem_latticeSubalgebra_iff_coeff] at hx ⊢
  intro a ha
  refine hx ?_
  rw [Finset.mem_coe, Finsupp.mem_support_iff] at ha ⊢
  intro h0
  exact ha (by rw [coeff_baseChange, Finsupp.mapRange_apply, h0, map_zero])

variable {Λ' : Type*} [AddCommGroup Λ'] {ω' : Λ' →+ Λ' →+ ℤ}

/-- The change of coefficients commutes with the algebra map of quantum tori induced by a
homomorphism of lattices that respects the forms. -/
theorem baseChange_map (f : R →+* R') (hq : f (q : R) = (q' : R')) (φ : Λ →+ Λ')
    (h : ∀ a b, ω' (φ a) (φ b) = ω a b) (x : QuantumTorus R q ω) :
    baseChange f hq (map (R := R) (q := q) φ h x) =
      map (R := R') (q := q') φ h (baseChange f hq x) := by
  have key : (baseChangeSemilinear f q q' ω').comp
      ((map (R := R) (q := q) φ h).toLinearMap : QuantumTorus R q ω →ₗ[R] QuantumTorus R q ω') =
      ((map (R := R') (q := q') φ h).toLinearMap :
        QuantumTorus R' q' ω →ₗ[R'] QuantumTorus R' q' ω').comp
        (baseChangeSemilinear f q q' ω) := by
    refine (basis q ω).ext fun a => ?_
    rw [basis_apply]
    change baseChangeSemilinear f q q' ω' (map (R := R) (q := q) φ h (e q ω a)) =
      map (R := R') (q := q') φ h (baseChangeSemilinear f q q' ω (e q ω a))
    rw [map_e, baseChangeSemilinear_e, baseChangeSemilinear_e, map_e]
  exact LinearMap.congr_fun key x

variable {Λ₁ Λ₂ : Type*} [AddCommGroup Λ₁] [AddCommGroup Λ₂]
  {ω₁ : Λ₁ →+ Λ₁ →+ ℤ} {ω₂ : Λ₂ →+ Λ₂ →+ ℤ}

/-- The change of coefficients of the tensor product of two quantum tori along a ring
homomorphism `f : R → R'`, as an `f`-semilinear map: it applies `f` to the coefficients of the
basis vectors `e a ⊗ e b` of the tensor product over `R` and keeps the basis vectors.  On pure
tensors it is the tensor product of the changes of coefficients of the two factors
(`Skein.QuantumTorus.tensorBaseChange_tmul`). -/
def tensorBaseChange (f : R →+* R') (q : Rˣ) (q' : R'ˣ) (ω₁ : Λ₁ →+ Λ₁ →+ ℤ)
    (ω₂ : Λ₂ →+ Λ₂ →+ ℤ) :
    QuantumTorus R q ω₁ ⊗[R] QuantumTorus R q ω₂ →ₛₗ[f]
      QuantumTorus R' q' ω₁ ⊗[R'] QuantumTorus R' q' ω₂ :=
  (((basis q' ω₁).tensorProduct (basis q' ω₂)).repr.symm :
      (Λ₁ × Λ₂ →₀ R') →ₗ[R'] QuantumTorus R' q' ω₁ ⊗[R'] QuantumTorus R' q' ω₂).comp
    ((Finsupp.mapRange.linearMap f.toSemilinearMap).comp
      (((basis q ω₁).tensorProduct (basis q ω₂)).repr :
        QuantumTorus R q ω₁ ⊗[R] QuantumTorus R q ω₂ →ₗ[R] (Λ₁ × Λ₂ →₀ R)))

/-- The change of coefficients of the tensor product sends the tensor product of two basis
vectors to the tensor product of the basis vectors of the same indices. -/
theorem tensorBaseChange_e_tmul_e (f : R →+* R') (q : Rˣ) (q' : R'ˣ) (ω₁ : Λ₁ →+ Λ₁ →+ ℤ)
    (ω₂ : Λ₂ →+ Λ₂ →+ ℤ) (a : Λ₁) (b : Λ₂) :
    tensorBaseChange f q q' ω₁ ω₂ (e q ω₁ a ⊗ₜ[R] e q ω₂ b) = e q' ω₁ a ⊗ₜ[R'] e q' ω₂ b := by
  have h2 : (Finsupp.mapRange.linearMap f.toSemilinearMap) (Finsupp.single (a, b) (1 : R)) =
      Finsupp.single (a, b) (1 : R') :=
    (Finsupp.mapRange_single (f := f) (hf := map_zero f)).trans
      (congrArg (Finsupp.single (a, b)) (map_one f))
  change ((basis q' ω₁).tensorProduct (basis q' ω₂)).repr.symm
    ((Finsupp.mapRange.linearMap f.toSemilinearMap)
      (((basis q ω₁).tensorProduct (basis q ω₂)).repr (e q ω₁ a ⊗ₜ[R] e q ω₂ b))) = _
  rw [← tensorProduct_basis_apply, Module.Basis.repr_self, h2,
    Module.Basis.repr_symm_single_one, tensorProduct_basis_apply]

/-- On pure tensors the change of coefficients of the tensor product is the tensor product of
the changes of coefficients of the two factors. -/
theorem tensorBaseChange_tmul (f : R →+* R') (q : Rˣ) (q' : R'ˣ) (x : QuantumTorus R q ω₁)
    (y : QuantumTorus R q ω₂) :
    tensorBaseChange f q q' ω₁ ω₂ (x ⊗ₜ[R] y) =
      baseChangeSemilinear f q q' ω₁ x ⊗ₜ[R'] baseChangeSemilinear f q q' ω₂ y := by
  have hy : ∀ a : Λ₁, ∀ y : QuantumTorus R q ω₂,
      tensorBaseChange f q q' ω₁ ω₂ (e q ω₁ a ⊗ₜ[R] y) =
        e q' ω₁ a ⊗ₜ[R'] baseChangeSemilinear f q q' ω₂ y := by
    intro a
    have h : (tensorBaseChange f q q' ω₁ ω₂).comp
        (TensorProduct.mk R (QuantumTorus R q ω₁) (QuantumTorus R q ω₂) (e q ω₁ a)) =
        (TensorProduct.mk R' (QuantumTorus R' q' ω₁) (QuantumTorus R' q' ω₂) (e q' ω₁ a)).comp
          (baseChangeSemilinear f q q' ω₂) := by
      refine (basis q ω₂).ext fun b => ?_
      rw [basis_apply]
      change tensorBaseChange f q q' ω₁ ω₂ (e q ω₁ a ⊗ₜ[R] e q ω₂ b) =
        e q' ω₁ a ⊗ₜ[R'] baseChangeSemilinear f q q' ω₂ (e q ω₂ b)
      rw [tensorBaseChange_e_tmul_e, baseChangeSemilinear_e]
    exact fun y => LinearMap.congr_fun h y
  have h : (tensorBaseChange f q q' ω₁ ω₂).comp
      ((TensorProduct.mk R (QuantumTorus R q ω₁) (QuantumTorus R q ω₂)).flip y) =
      ((TensorProduct.mk R' (QuantumTorus R' q' ω₁) (QuantumTorus R' q' ω₂)).flip
        (baseChangeSemilinear f q q' ω₂ y)).comp (baseChangeSemilinear f q q' ω₁) := by
    refine (basis q ω₁).ext fun a => ?_
    rw [basis_apply]
    change tensorBaseChange f q q' ω₁ ω₂ (e q ω₁ a ⊗ₜ[R] y) =
      baseChangeSemilinear f q q' ω₁ (e q ω₁ a) ⊗ₜ[R'] baseChangeSemilinear f q q' ω₂ y
    rw [hy, baseChangeSemilinear_e]
  exact LinearMap.congr_fun h x

/-- The change of coefficients commutes with the algebra map from a quantum torus to the tensor
product of two quantum tori induced by a pair of homomorphisms of lattices. -/
theorem tensorBaseChange_mapTensor (f : R →+* R') (hq : f (q : R) = (q' : R')) (φ₁ : Λ →+ Λ₁)
    (φ₂ : Λ →+ Λ₂) (h : ∀ a b, ω₁ (φ₁ a) (φ₁ b) + ω₂ (φ₂ a) (φ₂ b) = ω a b)
    (x : QuantumTorus R q ω) :
    tensorBaseChange f q q' ω₁ ω₂ (mapTensor (R := R) (q := q) φ₁ φ₂ h x) =
      mapTensor (R := R') (q := q') φ₁ φ₂ h (baseChange f hq x) := by
  have key : (tensorBaseChange f q q' ω₁ ω₂).comp
      ((mapTensor (R := R) (q := q) φ₁ φ₂ h).toLinearMap :
        QuantumTorus R q ω →ₗ[R] QuantumTorus R q ω₁ ⊗[R] QuantumTorus R q ω₂) =
      ((mapTensor (R := R') (q := q') φ₁ φ₂ h).toLinearMap :
        QuantumTorus R' q' ω →ₗ[R'] QuantumTorus R' q' ω₁ ⊗[R'] QuantumTorus R' q' ω₂).comp
        (baseChangeSemilinear f q q' ω) := by
    refine (basis q ω).ext fun a => ?_
    rw [basis_apply]
    change tensorBaseChange f q q' ω₁ ω₂ (mapTensor (R := R) (q := q) φ₁ φ₂ h (e q ω a)) =
      mapTensor (R := R') (q := q') φ₁ φ₂ h (baseChangeSemilinear f q q' ω (e q ω a))
    rw [mapTensor_e, tensorBaseChange_e_tmul_e, baseChangeSemilinear_e, mapTensor_e]
  exact LinearMap.congr_fun key x

end Skein.QuantumTorus
