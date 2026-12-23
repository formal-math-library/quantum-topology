/-
The action of homomorphisms of the coefficients on the cohomology ring.
-/
import Canon.Lemmas.SingularCohomology.RingMap

/-!
# Change of the ring of coefficients

A homomorphism `σ` of the ring of coefficients acts on singular cochains through their values, and
so on the cohomology ring.  The action is natural in the space.

## Main definitions

* `AlgebraicTopology.coefficientMap`: the homomorphism of cohomology rings given by `σ`.
-/

universe u w

open DirectSum

namespace AlgebraicTopology

variable {R S : Type w} [CommRing R] [CommRing S] (σ : R →+* S) {X Y : Type u}
  [TopologicalSpace X] [TopologicalSpace Y]

/-- The coboundary commutes with a homomorphism of the coefficients. -/
theorem singularCoboundary_comp_ringHom (n : ℕ) (φ : singularCochain X R n) :
    singularCoboundary S X S n (fun s => σ (φ s)) =
      fun s => σ (singularCoboundary R X R n φ s) := by
  funext s
  simp only [singularCoboundary, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_zsmul]

/-- The action of a homomorphism of the coefficients on cocycles. -/
def coefficientCocycleMap (n : ℕ) : singularCocyclesB R X R n →ₛₗ[σ] singularCocyclesB S X S n where
  toFun φ := ⟨fun s => σ (φ.1 s), by
    rw [singularCocyclesB, LinearMap.mem_ker, singularCoboundary_comp_ringHom,
      LinearMap.mem_ker.1 φ.2]
    exact funext fun _ => map_zero σ⟩
  map_add' φ ψ := Subtype.ext (funext fun s => map_add σ (φ.1 s) (ψ.1 s))
  map_smul' r φ := Subtype.ext (funext fun s => map_mul σ r (φ.1 s))

/-- The action on cohomology classes of one degree. -/
noncomputable def coefficientClassMap (n : ℕ) :
    singularCohomologyB R X R n →ₛₗ[σ] singularCohomologyB S X S n :=
  Submodule.mapQ _ _ (coefficientCocycleMap σ n) fun φ hφ => by
    match n with
    | 0 =>
      have h : φ.1 = 0 := hφ
      exact (Submodule.mem_bot S).2 (funext fun s =>
        (congrArg σ (congrFun h s)).trans (map_zero σ))
    | m + 1 =>
      obtain ⟨ψ, hψ⟩ := LinearMap.mem_range.1 hφ
      refine LinearMap.mem_range.2 ⟨fun s => σ (ψ s), ?_⟩
      rw [singularCoboundary_comp_ringHom, hψ]
      rfl

/-- A homomorphism of the coefficients respects cup products. -/
theorem coefficientClassMap_cupProductB {k l : ℕ} (a : singularCohomologyB R X R k)
    (b : singularCohomologyB R X R l) :
    coefficientClassMap σ (k + l) (cupProductB (LinearMap.mul R R) a b) =
      cupProductB (LinearMap.mul S S) (coefficientClassMap σ k a) (coefficientClassMap σ l b) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun s => map_mul σ _ _))

/-- The homomorphism of cohomology rings given by a homomorphism of the coefficients. -/
noncomputable def coefficientMap :
    (⨁ n, singularCohomologyB R X R n) →+* ⨁ n, singularCohomologyB S X S n :=
  DirectSum.toSemiring
    (fun n => (DirectSum.of (fun k => singularCohomologyB S X S k) n).comp
      (coefficientClassMap σ n).toAddMonoidHom)
    (congrArg (DirectSum.of (fun k => singularCohomologyB S X S k) 0) <|
      congrArg Submodule.Quotient.mk (Subtype.ext (funext fun _ => map_one σ)))
    fun a b => (congrArg (DirectSum.of (fun k => singularCohomologyB S X S k) _)
      (coefficientClassMap_cupProductB σ a b)).trans (DirectSum.of_mul_of _ _).symm

/-- The image of a homogeneous class. -/
theorem coefficientMap_of (n : ℕ) (a : singularCohomologyB R X R n) :
    coefficientMap σ (DirectSum.of (fun k => singularCohomologyB R X R k) n a) =
      DirectSum.of (fun k => singularCohomologyB S X S k) n (coefficientClassMap σ n a) :=
  DirectSum.toSemiring_of _ _ _ n a

/-- The homomorphism is semilinear. -/
theorem coefficientMap_smul (r : R) (x : ⨁ n, singularCohomologyB R X R n) :
    coefficientMap σ (r • x) = σ r • coefficientMap σ x := by
  induction x using DirectSum.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | of n a =>
    rw [← DirectSum.lof_eq_of R, ← map_smul, DirectSum.lof_eq_of, DirectSum.lof_eq_of,
      coefficientMap_of, coefficientMap_of, map_smulₛₗ, ← DirectSum.lof_eq_of S, map_smul]
    rfl
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

/-- The homomorphism is natural in the space. -/
theorem coefficientMap_singularCohomologyRingMap (f : C(X, Y))
    (y : ⨁ n, singularCohomologyB R Y R n) :
    coefficientMap σ (singularCohomologyRingMap R f y) =
      singularCohomologyRingMap S f (coefficientMap σ y) := by
  induction y using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of n a =>
    rw [singularCohomologyRingMap_of, coefficientMap_of, coefficientMap_of,
      singularCohomologyRingMap_of]
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- An automorphism of the coefficients acts by an automorphism. -/
theorem coefficientMap_symm_apply (e : R ≃+* S) (x : ⨁ n, singularCohomologyB R X R n) :
    coefficientMap (e.symm : S →+* R) (coefficientMap (e : R →+* S) x) = x := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of n a =>
    rw [coefficientMap_of, coefficientMap_of]
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    exact congrArg _ (congrArg Submodule.Quotient.mk
      (Subtype.ext (funext fun s => e.symm_apply_apply (φ.1 s))))
  | add x y hx hy => simp only [map_add, hx, hy]

end AlgebraicTopology
