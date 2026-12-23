import Canon.AlgebraicTopology.SingularCohomology
import Canon.Lemmas.SingularSet.Basic

/-!
# First facts on singular cohomology

Lemmas on `AlgebraicTopology.singularCohomologyB` and the cochain-level maps beneath it.

* `AlgebraicTopology.singularCoboundary_sq_apply`: `δ (δ φ) = 0`, and
  `AlgebraicTopology.mem_singularCocycles_of_mem_singularCoboundaries`.
* `AlgebraicTopology.singularCoboundary_zero_apply`, `singularCoboundary_one_apply`: the
  coboundary in degrees `0` and `1`.
* `AlgebraicTopology.singularCohomologyB.mk_eq_mk_iff`, `mk_eq_zero_iff`: when two cocycles have
  the same class; `mk_zero`, `mk_add`, `mk_neg`, `mk_sub`, `mk_smul`, `mk_zsmul`: the class of a
  cocycle is additive and linear in the cocycle.  These are stated for equalities in the type
  `singularCohomologyB R X A n`, the form in which goals about cohomology classes arise.
* `AlgebraicTopology.singularCohomologyB.map_mk`, `map_id`, `map_comp`: the pull-back on classes
  and its functoriality.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] (X : Type u) [TopologicalSpace X]
  (A : Type v) [AddCommGroup A] [Module R A]

/-- The coboundary of a cochain, evaluated on a simplex, is the alternating sum of the values of
the cochain on its faces. -/
theorem singularCoboundary_apply_eq_sum (n : ℕ) (φ : singularCochain X A n)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) :
    singularCoboundary R X A n φ σ =
      ∑ i : Fin (n + 2), ((-1) ^ (i : ℕ) : ℤ) • φ ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) :=
  rfl

/-- The coboundary of a coboundary vanishes. -/
theorem singularCoboundary_sq_apply (n : ℕ) (φ : singularCochain X A n) :
    singularCoboundary R X A (n + 1) (singularCoboundary R X A n φ) = 0 := by
  funext σ
  simp only [singularCoboundary_apply_eq_sum]
  exact SSet.sum_sum_neg_one_pow_smul_δ_δ φ σ

/-- The composite of two successive coboundary maps is zero. -/
theorem singularCoboundary_comp_singularCoboundary (n : ℕ) :
    (singularCoboundary R X A (n + 1)).comp (singularCoboundary R X A n) = 0 :=
  LinearMap.ext fun φ => singularCoboundary_sq_apply R X A n φ

variable {R X A}

/-- A cochain is a cocycle when its coboundary vanishes. -/
theorem mem_singularCocycles_iff {n : ℕ} {φ : singularCochain X A n} :
    φ ∈ singularCocyclesB R X A n ↔ singularCoboundary R X A n φ = 0 :=
  LinearMap.mem_ker

/-- In degree `0` only the zero cochain is a coboundary. -/
theorem mem_singularCoboundaries_zero_iff {φ : singularCochain X A 0} :
    φ ∈ singularCoboundariesB R X A 0 ↔ φ = 0 :=
  Submodule.mem_bot R

/-- In degree `n + 1` a cochain is a coboundary when it is the coboundary of an `n`-cochain. -/
theorem mem_singularCoboundaries_succ_iff {n : ℕ} {φ : singularCochain X A (n + 1)} :
    φ ∈ singularCoboundariesB R X A (n + 1) ↔ ∃ ψ, singularCoboundary R X A n ψ = φ :=
  LinearMap.mem_range

variable (R X A)

/-- Every coboundary is a cocycle. -/
theorem mem_singularCocycles_of_mem_singularCoboundaries (n : ℕ) {φ : singularCochain X A n}
    (hφ : φ ∈ singularCoboundariesB R X A n) : φ ∈ singularCocyclesB R X A n := by
  cases n with
  | zero =>
    rw [mem_singularCoboundaries_zero_iff.1 hφ]
    exact Submodule.zero_mem _
  | succ m =>
    obtain ⟨ψ, rfl⟩ := mem_singularCoboundaries_succ_iff.1 hφ
    exact mem_singularCocycles_iff.2 (singularCoboundary_sq_apply R X A m ψ)

/-- The coboundary of a `0`-cochain on a singular `1`-simplex: the value at the end point (the
face opposite to vertex `0`) minus the value at the starting point. -/
theorem singularCoboundary_zero_apply (φ : singularCochain X A 0)
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) :
    singularCoboundary R X A 0 φ s =
      φ ((TopCat.toSSet.obj (TopCat.of X)).δ 0 s) -
        φ ((TopCat.toSSet.obj (TopCat.of X)).δ 1 s) := by
  simp [singularCoboundary_apply_eq_sum, Fin.sum_univ_two, sub_eq_add_neg]

/-- The coboundary of a `1`-cochain on a singular `2`-simplex. -/
theorem singularCoboundary_one_apply (φ : singularCochain X A 1)
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌) :
    singularCoboundary R X A 1 φ s =
      φ ((TopCat.toSSet.obj (TopCat.of X)).δ 0 s) -
        φ ((TopCat.toSSet.obj (TopCat.of X)).δ 1 s) +
          φ ((TopCat.toSSet.obj (TopCat.of X)).δ 2 s) := by
  simp [singularCoboundary_apply_eq_sum, Fin.sum_univ_three, sub_eq_add_neg]

variable {R X A}

/-- Two cocycles have the same cohomology class exactly when they differ by a coboundary. -/
theorem singularCohomologyB.mk_eq_mk_iff {n : ℕ} {φ ψ : singularCocyclesB R X A n} :
    @Eq (singularCohomologyB R X A n) (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) ↔
      (φ : singularCochain X A n) - ψ ∈ singularCoboundariesB R X A n :=
  (Submodule.Quotient.eq _).trans Iff.rfl

/-- The cohomology class of a cocycle vanishes exactly when the cocycle is a coboundary. -/
theorem singularCohomologyB.mk_eq_zero_iff {n : ℕ} {φ : singularCocyclesB R X A n} :
    @Eq (singularCohomologyB R X A n) (Submodule.Quotient.mk φ) 0 ↔
      (φ : singularCochain X A n) ∈ singularCoboundariesB R X A n :=
  (Submodule.Quotient.mk_eq_zero _).trans Iff.rfl

/-- Every cohomology class is the class of a cocycle. -/
theorem singularCohomologyB.exists_mk_eq {n : ℕ} (c : singularCohomologyB R X A n) :
    ∃ φ : singularCocyclesB R X A n, Submodule.Quotient.mk φ = c :=
  Submodule.Quotient.mk_surjective _ c

/-- The class of the zero cocycle is zero. -/
theorem singularCohomologyB.mk_zero {n : ℕ} :
    @Eq (singularCohomologyB R X A n) (Submodule.Quotient.mk (0 : singularCocyclesB R X A n)) 0 :=
  rfl

/-- The class of a sum of cocycles is the sum of their classes. -/
theorem singularCohomologyB.mk_add {n : ℕ} (φ ψ : singularCocyclesB R X A n) :
    @Eq (singularCohomologyB R X A n) (Submodule.Quotient.mk (φ + ψ))
      (@HAdd.hAdd (singularCohomologyB R X A n) (singularCohomologyB R X A n) _ instHAdd
        (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ)) :=
  rfl

/-- The class of the negative of a cocycle is the negative of its class. -/
theorem singularCohomologyB.mk_neg {n : ℕ} (φ : singularCocyclesB R X A n) :
    @Eq (singularCohomologyB R X A n) (Submodule.Quotient.mk (-φ))
      (@Neg.neg (singularCohomologyB R X A n) _ (Submodule.Quotient.mk φ)) :=
  rfl

/-- The class of a difference of cocycles is the difference of their classes. -/
theorem singularCohomologyB.mk_sub {n : ℕ} (φ ψ : singularCocyclesB R X A n) :
    @Eq (singularCohomologyB R X A n) (Submodule.Quotient.mk (φ - ψ))
      (@HSub.hSub (singularCohomologyB R X A n) (singularCohomologyB R X A n) _ instHSub
        (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ)) :=
  rfl

/-- The class of a scalar multiple of a cocycle is the scalar multiple of its class. -/
theorem singularCohomologyB.mk_smul {n : ℕ} (r : R) (φ : singularCocyclesB R X A n) :
    @Eq (singularCohomologyB R X A n) (Submodule.Quotient.mk (r • φ))
      (@HSMul.hSMul R (singularCohomologyB R X A n) _ instHSMul r (Submodule.Quotient.mk φ)) :=
  rfl

/-- The class of an integer multiple of a cocycle is the integer multiple of its class. -/
theorem singularCohomologyB.mk_zsmul {n : ℕ} (k : ℤ) (φ : singularCocyclesB R X A n) :
    @Eq (singularCohomologyB R X A n) (Submodule.Quotient.mk (k • φ))
      (@HSMul.hSMul ℤ (singularCohomologyB R X A n) _ instHSMul k (Submodule.Quotient.mk φ)) :=
  rfl

variable {Y : Type u} [TopologicalSpace Y] {Z : Type u} [TopologicalSpace Z]

variable (R A) in
/-- The pull-back of a cochain `φ` along `f`, evaluated on a simplex `σ`, is the value of `φ` on
the simplex `f ∘ σ`. -/
theorem singularCochainMap_apply (n : ℕ) (f : C(X, Y)) (φ : singularCochain Y A n)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    singularCochainMap R A n f φ σ = φ ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌) σ) :=
  rfl

variable (R A) in
/-- The pull-back of cochains along the identity is the identity. -/
theorem singularCochainMap_id (n : ℕ) :
    singularCochainMap R A n (ContinuousMap.id X) = LinearMap.id := by
  ext φ σ
  simp [singularCochainMap_apply]

variable (R A) in
/-- The pull-back of cochains along a composite is the composite of the pull-backs, in the
opposite order. -/
theorem singularCochainMap_comp (n : ℕ) (g : C(Y, Z)) (f : C(X, Y)) :
    singularCochainMap R A n (g.comp f) =
      (singularCochainMap R A n f).comp (singularCochainMap R A n g) := by
  ext φ σ
  simp [singularCochainMap_apply]

variable (R A) in
/-- The cochain underlying the pull-back of a cocycle. -/
theorem coe_singularCocycleMap (n : ℕ) (f : C(X, Y)) (φ : singularCocyclesB R Y A n) :
    (singularCocycleMap R A n f φ : singularCochain X A n) = singularCochainMap R A n f φ :=
  rfl

variable (R A) in
/-- The pull-back of the class of a cocycle is the class of the pulled back cocycle. -/
theorem singularCohomologyB.map_mk (n : ℕ) (f : C(X, Y)) (φ : singularCocyclesB R Y A n) :
    singularCohomologyB.map R A n f (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk (singularCocycleMap R A n f φ) :=
  rfl

variable (R A) in
/-- The pull-back along the identity is the identity of `H^n(X; A)`. -/
theorem singularCohomologyB.map_id (n : ℕ) :
    singularCohomologyB.map R A n (ContinuousMap.id X) = LinearMap.id := by
  refine LinearMap.ext fun c => ?_
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
  rfl

variable (R A) in
/-- The pull-back along a composite is the composite of the pull-backs, in the opposite order:
`(g ∘ f)^* = f^* ∘ g^*`. -/
theorem singularCohomologyB.map_comp (n : ℕ) (g : C(Y, Z)) (f : C(X, Y)) :
    singularCohomologyB.map R A n (g.comp f) =
      (singularCohomologyB.map R A n f).comp (singularCohomologyB.map R A n g) := by
  refine LinearMap.ext fun c => ?_
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
  rfl

end AlgebraicTopology
