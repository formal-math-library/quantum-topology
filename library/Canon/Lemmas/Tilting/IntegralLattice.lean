/-
Base change of the lattice spanned over Lusztig's integral form by a highest weight vector.
-/
import Canon.Lemmas.QuantumGroup.Sl2Lattice
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.Tilting.BaseChange
import Canon.Lemmas.Tilting.LatticeGenerator
import Canon.QuantumGroup.Restricted

/-!
# Base change of the lattice spanned by a highest weight vector

Let `v` be a vector of a module over the quantum group `Uq k q R`, let `A` be a commutative ring
mapping to `k` with a unit `qA` that maps to `q`, and let `B` be a commutative `A`-algebra.  The
lattice spanned by `v` over Lusztig's integral form `U_A` has the base change `B ⊗_A (U_A v)`,
a module over `B ⊗_A U_A`.  The action on its generator `1 ⊗ v` is described in
`Canon.Lemmas.Tilting.LatticeGenerator`.

* In rank one, an equivalence of the module with the Weyl module of dimension `n + 1` gives
  coordinates `Sl2Weyl.specializedCoord` on the base change, in which the divided powers act by
  the matrices `Sl2Weyl.EDiv`, `Sl2Weyl.FDiv` at the image of `qA ^ d`.
* For a ring homomorphism `g : B → k` compatible with the maps from `A`, the map
  `Tilting.fiberMap`, `b ⊗ w ↦ g b • w`, from the base change back to the module; it intertwines
  `1 ⊗ u` with `u`.
* For `A = ℤ[X, X⁻¹]` inside `ℚ(X)`: at the generic parameter the specialisation is the
  inclusion.
-/

namespace Tilting

open QuantumGroup TensorProduct

section HighestWeight

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I} {R : LatticeDatum C Λ}
variable {A : Type*} [CommRing A] [Algebra A k]
variable {L : Type*} [AddCommGroup L] [Module k L] [Module (Uq k q R) L]
  [IsScalarTower k (Uq k q R) L] {v : L}

variable [Module A ↥(Submodule.span (Uq.lusztigFormOver A q R) {v})]
  [IsScalarTower A (Uq.lusztigFormOver A q R) ↥(Submodule.span (Uq.lusztigFormOver A q R) {v})]

section Fiber

variable (B : Type*) [CommRing B] [algB : Algebra A B] (g : B →+* k)
  (hg : ∀ a : A, g (algebraMap A B a) = algebraMap A k a)

/-- The map from the base change `B ⊗_A (U_A v)` of the lattice spanned by `v` back to the
module, for a ring homomorphism `g : B → k` compatible with the maps from `A`: it sends
`b ⊗ w` to `g b • w`. -/
noncomputable def fiberMap : B ⊗[A] ↥(Submodule.span (Uq.lusztigFormOver A q R) {v}) →+ L :=
  TensorProduct.liftAddHom
    { toFun := fun b =>
        { toFun := fun w => g b • (w : L)
          map_zero' := by rw [Submodule.coe_zero, smul_zero]
          map_add' := fun w w' => by rw [Submodule.coe_add, smul_add] }
      map_zero' := by
        ext w
        simp
      map_add' := fun b b' => by
        ext w
        simp [add_smul] }
    (fun a b w => by
      change g (a • b) • (w : L) =
        g b • ((a • w : ↥(Submodule.span (Uq.lusztigFormOver A q R) {v})) : L)
      rw [coe_smul_lattice, Algebra.smul_def, map_mul, hg, mul_smul, smul_comm])

theorem fiberMap_tmul (b : B) (w : ↥(Submodule.span (Uq.lusztigFormOver A q R) {v})) :
    fiberMap B g hg (b ⊗ₜ[A] w) = g b • (w : L) :=
  TensorProduct.liftAddHom_tmul _ _ _ _

/-- The map `b ⊗ w ↦ g b • w` intertwines the action of `1 ⊗ u` on the base change with the
action of `u` on the module, for `u` in the integral form. -/
theorem fiberMap_baseChangeAction_one_tmul (u : Uq.lusztigFormOver A q R)
    (w : B ⊗[A] ↥(Submodule.span (Uq.lusztigFormOver A q R) {v})) :
    fiberMap B g hg (baseChangeAction A B (Uq.lusztigFormOver A q R) _ ((1 : B) ⊗ₜ[A] u) w) =
      (u : Uq k q R) • fiberMap B g hg w := by
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, smul_zero]
  | tmul c m =>
    rw [baseChangeAction_tmul, one_mul, fiberMap_tmul, fiberMap_tmul]
    change g c • ((u : Uq k q R) • (m : L)) = _
    rw [smul_comm]
  | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add, smul_add]

end Fiber

end HighestWeight

end Tilting

namespace QuantumGroup

namespace Sl2Weyl

open Matrix TensorProduct Tilting

variable {I : Type*} [Unique I] {Λ : Type*} [AddCommGroup Λ]
variable {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ}
variable {wt : Λ →+ ℤ} {n : ℕ}
variable {hv : ((q ^ C.d default : kˣ) : k) - (((q ^ C.d default)⁻¹ : kˣ) : k) ≠ 0}
  {hwt : wt (R.root default) = (C.d default : ℤ) * (n : ℤ)}
variable {A : Type*} [CommRing A] [Algebra A k]
variable {L : Type*} [AddCommGroup L] [Module (Uq k q R) L]
variable (hinj : Function.Injective (algebraMap A k)) (qA : Aˣ)
  (hqA : Units.map (algebraMap A k : A →* k) qA = q)
  (hfact : ∀ r : ℕ, qFactorial (q ^ C.d default) r ≠ 0)
  (φ : L ≃ₗ[Uq k q R] WeylModule q R wt n hv hwt) {v : L}
  (hφ : φ v = basisVec q R wt n hv hwt 0)
variable [Module A ↥(Submodule.span (Uq.lusztigFormOver A q R) {v})]
  [IsScalarTower A (Uq.lusztigFormOver A q R) ↥(Submodule.span (Uq.lusztigFormOver A q R) {v})]

/-- The coordinates on the lattice as a linear equivalence over `A`, for an action of `A` on
the lattice that is compatible with the action of the integral form. -/
noncomputable def latticeCoordLinear :
    ↥(Submodule.span (Uq.lusztigFormOver A q R) {v}) ≃ₗ[A] (Fin (n + 1) → A) :=
  { latticeCoord hinj qA hqA hfact φ hφ with
    map_smul' := fun a w => by
      change latticeCoord hinj qA hqA hfact φ hφ (a • w) = a • latticeCoord hinj qA hqA hfact φ hφ w
      rw [← algebraMap_smul (Uq.lusztigFormOver A q R) a w]
      exact latticeCoord_algebraMap_smul hinj qA hqA hfact φ hφ a w }

theorem latticeCoordLinear_apply (w : ↥(Submodule.span (Uq.lusztigFormOver A q R) {v})) :
    latticeCoordLinear hinj qA hqA hfact φ hφ w = latticeCoord hinj qA hqA hfact φ hφ w :=
  rfl

variable (B : Type*) [CommRing B] [Algebra A B]

/-- Coordinates on the base change to `B` of the lattice spanned over Lusztig's integral form
by a vector `v`, given an equivalence with the Weyl module of a quantum group of rank one that
sends `v` to `e_0`. -/
noncomputable def specializedCoord :
    B ⊗[A] ↥(Submodule.span (Uq.lusztigFormOver A q R) {v}) ≃ₗ[B] (Fin (n + 1) → B) :=
  baseChangeCoord B (latticeCoordLinear hinj qA hqA hfact φ hφ)

/-- The generator `1 ⊗ v` has coordinates `(1, 0, …, 0)`. -/
theorem specializedCoord_generator :
    specializedCoord hinj qA hqA hfact φ hφ B
      ((1 : B) ⊗ₜ[A] (⟨v, Submodule.subset_span rfl⟩ :
        ↥(Submodule.span (Uq.lusztigFormOver A q R) {v}))) = Pi.single 0 1 := by
  funext j
  rw [specializedCoord, baseChangeCoord_tmul, latticeCoordLinear_apply, latticeCoord_generator,
    one_mul, Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp

/-- The element `1 ⊗ E ^ r / [r]!` acts on the coordinates by the matrix `Sl2Weyl.EDiv` at the
image of `qA ^ d` in `B`. -/
theorem specializedCoord_dividedPower_E (i : I) (r : ℕ)
    (w : B ⊗[A] ↥(Submodule.span (Uq.lusztigFormOver A q R) {v}))
    (ζ : Bˣ) (hζ : Units.map (algebraMap A B : A →* B) qA = ζ) :
    specializedCoord hinj qA hqA hfact φ hφ B
        (baseChangeAction A B (Uq.lusztigFormOver A q R) _
          ((1 : B) ⊗ₜ[A] (⟨dividedPowerB (q ^ C.d i) (Uq.E k q R i) r,
            Uq.dividedPower_E_mem_lusztigForm i r⟩ : Uq.lusztigFormOver A q R)) w) =
      (EDiv (ζ ^ C.d default) n r).mulVec
        (specializedCoord hinj qA hqA hfact φ hφ B w) := by
  subst hζ
  rw [specializedCoord, baseChangeCoord_baseChangeAction _
    (fun m => latticeCoord_dividedPower_E_smul hinj qA hqA hfact φ hφ i r m), one_smul, map_EDiv,
    map_pow]

/-- The element `1 ⊗ F ^ r / [r]!` acts on the coordinates by the matrix `Sl2Weyl.FDiv` at the
image of `qA ^ d` in `B`. -/
theorem specializedCoord_dividedPower_F (i : I) (r : ℕ)
    (w : B ⊗[A] ↥(Submodule.span (Uq.lusztigFormOver A q R) {v}))
    (ζ : Bˣ) (hζ : Units.map (algebraMap A B : A →* B) qA = ζ) :
    specializedCoord hinj qA hqA hfact φ hφ B
        (baseChangeAction A B (Uq.lusztigFormOver A q R) _
          ((1 : B) ⊗ₜ[A] (⟨dividedPowerB (q ^ C.d i) (Uq.F k q R i) r,
            Uq.dividedPower_F_mem_lusztigForm i r⟩ : Uq.lusztigFormOver A q R)) w) =
      (FDiv (ζ ^ C.d default) n r).mulVec
        (specializedCoord hinj qA hqA hfact φ hφ B w) := by
  subst hζ
  rw [specializedCoord, baseChangeCoord_baseChangeAction _
    (fun m => latticeCoord_dividedPower_F_smul hinj qA hqA hfact φ hφ i r m), one_smul, map_FDiv,
    map_pow]

/-- The element `1 ⊗ K μ` multiplies the `j`-th coordinate by the image in `B` of
`qA ^ (wt μ - j * pairing μ)`. -/
theorem specializedCoord_K (μ : Λ)
    (w : B ⊗[A] ↥(Submodule.span (Uq.lusztigFormOver A q R) {v})) (j : Fin (n + 1))
    (ζ : Bˣ) (hζ : Units.map (algebraMap A B : A →* B) qA = ζ) :
    specializedCoord hinj qA hqA hfact φ hφ B
        (baseChangeAction A B (Uq.lusztigFormOver A q R) _
          ((1 : B) ⊗ₜ[A] (⟨Uq.K k q R μ, Uq.K_mem_lusztigForm μ⟩ : Uq.lusztigFormOver A q R)) w) j =
      ((ζ ^
        (wt μ - ((j : ℕ) : ℤ) * R.pairing default μ) : Bˣ) : B) *
        specializedCoord hinj qA hqA hfact φ hφ B w j := by
  subst hζ
  rw [specializedCoord, baseChangeCoord_baseChangeAction _
    (fun m => latticeCoord_K_smul hinj qA hqA hfact φ hφ μ m), one_smul,
    Matrix.diagonal_map (map_zero _), Matrix.mulVec_diagonal]
  congr 1
  exact map_val_zpow qA (algebraMap A B) _

/-- The element `1 ⊗ [K_i; c choose t]` multiplies the `j`-th coordinate by the Gaussian
binomial coefficient `[n - 2 j + c choose t]`, with integer upper argument, at the image of
`qA ^ d` in `B`. -/
theorem specializedCoord_kBinom (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (c : ℤ) (t : ℕ)
    (hmem : kBinom (q ^ C.d default) (Uq.K k q R (R.root default))
      (Uq.K k q R (-R.root default)) c t ∈ Uq.lusztigFormOver A q R)
    (w : B ⊗[A] ↥(Submodule.span (Uq.lusztigFormOver A q R) {v})) (j : Fin (n + 1))
    (ζ : Bˣ) (hζ : Units.map (algebraMap A B : A →* B) qA = ζ) :
    specializedCoord hinj qA hqA hfact φ hφ B
        (baseChangeAction A B (Uq.lusztigFormOver A q R) _
          ((1 : B) ⊗ₜ[A] (⟨_, hmem⟩ : Uq.lusztigFormOver A q R)) w) j =
      (if 0 ≤ (n : ℤ) - 2 * ((j : ℕ) : ℤ) + c then
          qBinomial (ζ ^ C.d default)
            ((n : ℤ) - 2 * ((j : ℕ) : ℤ) + c).toNat t
        else (-1) ^ t *
          qBinomial (ζ ^ C.d default)
            ((-((n : ℤ) - 2 * ((j : ℕ) : ℤ) + c)).toNat + t - 1) t) *
        specializedCoord hinj qA hqA hfact φ hφ B w j := by
  subst hζ
  rw [specializedCoord, baseChangeCoord_baseChangeAction _
    (fun m => latticeCoord_kBinom_smul hinj qA hqA hfact φ hφ hq c t hmem m), one_smul,
    Matrix.diagonal_map (map_zero _), Matrix.mulVec_diagonal]
  congr 1
  split_ifs
  · rw [map_qBinomial, map_pow]
  · rw [map_mul, map_pow, map_neg, map_one, map_qBinomial, map_pow]

end Sl2Weyl

end QuantumGroup

namespace QuantumGroup

section Generic

variable (F : Type*) [Field F]

/-- No quantum factorial at a nonzero power of the generic parameter vanishes. -/
theorem qFactorial_genericParameter_pow_ne_zero {d : ℕ} (hd : d ≠ 0) (r : ℕ) :
    qFactorial (genericParameter F ^ d) r ≠ 0 :=
  qFactorial_ne_zero _ (fun n h => pow_zpow_eq_one _ (ratFuncX_zpow_eq_one (F := F)) hd n h) r

/-- For a nonzero power `v` of the generic parameter, `v - v⁻¹ ≠ 0`. -/
theorem genericParameter_pow_sub_inv_ne_zero {d : ℕ} (hd : d ≠ 0) :
    ((genericParameter F ^ d : (RatFunc F)ˣ) : RatFunc F) -
      (((genericParameter F ^ d)⁻¹ : (RatFunc F)ˣ) : RatFunc F) ≠ 0 :=
  val_sub_val_inv_ne_zero _ fun n h => pow_zpow_eq_one _ (ratFuncX_zpow_eq_one (F := F)) hd n h

end Generic

/-- At the generic parameter the specialisation `ℤ[X, X⁻¹] → ℚ(X)`, `X ↦ X`, is the
inclusion. -/
theorem algebraMap_specialization_genericParameter
    (a : laurentSubalgebra ℤ ℚ) :
    @algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ) _ _
      (specializationAlgebra (RatFunc ℚ) (genericParameter ℚ)) a = (a : RatFunc ℚ) := by
  have h1 := coe_laurentEquivAdjoin_symm (genericParameter ℚ) transcendental_int_ratFunc_X a
  refine (@adjoinUnitEval_eq ℤ (RatFunc ℚ) _ _ _ (RatFunc ℚ) _ (Ring.toIntAlgebra _)
    (genericParameter ℚ) transcendental_int_ratFunc_X (genericParameter ℚ) a _ h1).trans ?_
  refine Eq.trans ?_ h1
  exact congrArg (fun φ : ℤ →+* RatFunc ℚ => LaurentPolynomial.eval₂ φ (genericParameter ℚ)
    ((laurentEquivAdjoin (genericParameter ℚ) transcendental_int_ratFunc_X).symm a))
    (RingHom.ext_int _ _)

end QuantumGroup
