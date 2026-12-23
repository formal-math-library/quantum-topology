/-
Base change of modules of the restricted quantum group along a homomorphism of the base rings,
and the product formula for the R-matrix.
-/
import Canon.Lemmas.QuantumGroup.RestrictedWordField
import Canon.Lemmas.QuantumGroup.WeightBraidingSemilinear

/-!
# Base change of modules of the restricted quantum group

Let `φ : B₀ →+* B` be a homomorphism of commutative rings, `ζ₀` a unit of `B₀` and `ζ` its
image.  The restricted quantum groups at `ζ₀` and at `ζ` are the base changes `B₀ ⊗ U_A` and
`B ⊗ U_A` of Lusztig's integral form `U_A`.  A module `ρ` over `B` with a basis `b` is a *base
change* of a module `ρ₀` over `B₀` with a basis `b₀`, indexed by the same finite type, when the
matrix of `1 ⊗ u` on `ρ` is the image under `φ` of the matrix of `1 ⊗ u` on `ρ₀`, for all `u`
in `U_A`.

* `comp_specializationHom`: specialisation of the parameter commutes with `φ`.
* `mapMatrixRep`, `baseChangeRep`: every matrix representation, and every module with a finite
  basis, has a base change along `φ` (`mapMatrixRep_ofLusztigForm`,
  `toMatrixAlgEquiv_baseChangeRep`).
* `toMatrixAlgEquiv_ofLusztigForm_of_generators`: it is enough to compare the matrices of the
  divided powers `E_i^(n)`, `F_i^(n)` and of the `K_μ`.
* `coordMap`: the semilinear map `V₀ → V` that applies `φ` to the coordinates.  It sends weight
  vectors to weight vectors (`coordMap_mem_weightSpace`); hence a base change of a module of
  type 1 is of type 1 (`isTypeOne_of_baseChange`), and the matrices of its weight projections
  are the images of those of the module (`toMatrixAlgEquiv_weightProj_of_baseChange`).
* `mapMatrixTensor_rMatrixAlong`: the product formula for the R-matrix commutes with base
  change, along every word.
* `eq_zero_of_baseChange_eq_zero`, `support_weightProj_subset_of_baseChange`: for injective `φ`
  the vanishing of an element, or of a weight projection, descends from the base change.

All of this holds at every unit, roots of unity included.
-/

namespace QuantumGroup

namespace RestrictedUq

open TensorProduct Module

section Specialization

variable {B₀ B : Type*} [CommRing B₀] [CommRing B] (φ : B₀ →+* B)

/-- Specialisation of the parameter commutes with ring homomorphisms: the composite of the
specialisation `ℤ[X, X⁻¹] → B₀` at `ζ₀` with `φ : B₀ →+* B` is the specialisation at the image
of `ζ₀`. -/
theorem comp_specializationHom (ζ₀ : B₀ˣ) :
    φ.comp (specializationHom B₀ ζ₀) = specializationHom B (Units.map (φ : B₀ →* B) ζ₀) := by
  have key : ∀ f : LaurentPolynomial ℤ,
      φ (laurentAEval ζ₀ f) = laurentAEval (Units.map (φ : B₀ →* B) ζ₀) f := by
    intro f
    induction f using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | C_mul_T n a =>
      rw [map_mul, map_mul, map_mul, laurentAEval_C, laurentAEval_C, laurentAEval_T,
        laurentAEval_T, map_val_zpow, eq_intCast, eq_intCast, map_intCast]
  ext a
  exact key _

end Specialization

section MatrixRep

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  {B₀ B : Type*} [CommRing B₀] [CommRing B] (φ : B₀ →+* B) {ζ₀ : B₀ˣ} {ζ : Bˣ}
  (hζ : Units.map (φ : B₀ →* B) ζ₀ = ζ) {ι : Type*} [Fintype ι] [DecidableEq ι]

include hζ in
/-- The image under `φ` of the matrix of a scalar of `ℤ[X, X⁻¹]`, seen in the integral form, in
a matrix representation over `B₀`, is the scalar matrix of its specialisation at `ζ`. -/
theorem map_ofLusztigForm_algebraMap (m₀ : RestrictedUq R B₀ ζ₀ →ₐ[B₀] Matrix ι ι B₀)
    (a : laurentSubalgebra ℤ ℚ) :
    (m₀ (ofLusztigForm R B₀ ζ₀ (algebraMap (laurentSubalgebra ℤ ℚ) (Uq.lusztigForm ℤ ℚ R) a))).map
        φ = Matrix.diagonal fun _ => specializationHom B ζ a := by
  rw [Algebra.algebraMap_eq_smul_one, ofLusztigForm_smul, map_one, map_smul, map_one,
    ← hζ, ← comp_specializationHom]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]

/-- The base change along a ring homomorphism `φ : B₀ →+* B` of a matrix representation over
`B₀` of the restricted quantum group at `ζ₀`: the matrix representation over `B` of the
restricted quantum group at the image `ζ` of `ζ₀` that sends `1 ⊗ u`, for `u` in the integral
form, to the image under `φ` of the matrix of `1 ⊗ u`. -/
noncomputable def mapMatrixRep (m₀ : RestrictedUq R B₀ ζ₀ →ₐ[B₀] Matrix ι ι B₀) :
    RestrictedUq R B ζ →ₐ[B] Matrix ι ι B :=
  letI := specializationAlgebra B ζ
  (Algebra.TensorProduct.lift (Algebra.ofId B (Matrix ι ι B))
    ({ toRingHom := φ.mapMatrix.comp
        ((m₀ : RestrictedUq R B₀ ζ₀ →+* Matrix ι ι B₀).comp (ofLusztigForm R B₀ ζ₀))
       commutes' := fun a => map_ofLusztigForm_algebraMap R φ hζ m₀ a } :
      Uq.lusztigForm ℤ ℚ R →ₐ[laurentSubalgebra ℤ ℚ] Matrix ι ι B)
    (fun b _ => Algebra.commute_algebraMap_left b _) :
    B ⊗[laurentSubalgebra ℤ ℚ] (Uq.lusztigForm ℤ ℚ R) →ₐ[B] Matrix ι ι B)

/-- The base change of a matrix representation sends `1 ⊗ u` to the image under `φ` of the
matrix of `1 ⊗ u`. -/
theorem mapMatrixRep_ofLusztigForm (m₀ : RestrictedUq R B₀ ζ₀ →ₐ[B₀] Matrix ι ι B₀)
    (u : Uq.lusztigForm ℤ ℚ R) :
    mapMatrixRep R φ hζ m₀ (ofLusztigForm R B ζ u) = (m₀ (ofLusztigForm R B₀ ζ₀ u)).map φ := by
  let _ := specializationAlgebra B ζ
  have h := Algebra.TensorProduct.lift_tmul (Algebra.ofId B (Matrix ι ι B))
    ({ toRingHom := φ.mapMatrix.comp
        ((m₀ : RestrictedUq R B₀ ζ₀ →+* Matrix ι ι B₀).comp (ofLusztigForm R B₀ ζ₀))
       commutes' := fun a => map_ofLusztigForm_algebraMap R φ hζ m₀ a } :
      Uq.lusztigForm ℤ ℚ R →ₐ[laurentSubalgebra ℤ ℚ] Matrix ι ι B)
    (fun b _ => Algebra.commute_algebraMap_left b _) 1 u
  refine h.trans ?_
  rw [map_one, one_mul]
  rfl

end MatrixRep

section CoordMap

variable {B₀ B : Type*} [CommRing B₀] [CommRing B] (φ : B₀ →+* B)
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V₀ V : Type*} [AddCommGroup V₀] [Module B₀ V₀] [AddCommGroup V] [Module B V]
  (b₀ : Basis ι B₀ V₀) (b : Basis ι B V)

/-- The additive map `V₀ → V` between a module over `B₀` and a module over `B` that applies a
ring homomorphism `φ : B₀ →+* B` to the coordinates, in bases `b₀` and `b` with the same index
set. -/
noncomputable def coordMap : V₀ →+ V :=
  b.equivFun.symm.toLinearMap.toAddMonoidHom.comp
    (((φ.compLeft ι : (ι → B₀) →+* (ι → B)) : (ι → B₀) →+ (ι → B)).comp
      b₀.equivFun.toLinearMap.toAddMonoidHom)

omit [DecidableEq ι] in
/-- The coordinates of the image under `coordMap` are the images of the coordinates. -/
theorem equivFun_coordMap (v₀ : V₀) :
    b.equivFun (coordMap φ b₀ b v₀) = fun j => φ (b₀.equivFun v₀ j) :=
  b.equivFun.apply_symm_apply _

omit [DecidableEq ι] in
/-- The map `coordMap` is semilinear over `φ`. -/
theorem coordMap_smul (c : B₀) (v₀ : V₀) :
    coordMap φ b₀ b (c • v₀) = φ c • coordMap φ b₀ b v₀ := by
  apply b.equivFun.injective
  rw [equivFun_coordMap, map_smul b.equivFun, equivFun_coordMap, map_smul]
  funext j
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]

/-- The map `coordMap` sends the basis `b₀` to the basis `b`. -/
theorem coordMap_basis (j : ι) : coordMap φ b₀ b (b₀ j) = b j := by
  apply b.equivFun.injective
  rw [equivFun_coordMap]
  funext i
  rw [Basis.equivFun_self, Basis.equivFun_self]
  split_ifs
  · exact map_one φ
  · exact map_zero φ

/-- The image of `coordMap` spans the module `V`. -/
theorem span_range_coordMap : Submodule.span B (Set.range (coordMap φ b₀ b)) = ⊤ := by
  refine eq_top_iff.2 ?_
  rw [← b.span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨j, rfl⟩
  exact ⟨b₀ j, coordMap_basis φ b₀ b j⟩

variable {φ b₀ b}

/-- If the matrix of an endomorphism `a` of `V` is the image under `φ` of the matrix of an
endomorphism `a₀` of `V₀`, then `coordMap` intertwines `a₀` and `a`. -/
theorem apply_coordMap {a₀ : Module.End B₀ V₀} {a : Module.End B V}
    (h : LinearMap.toMatrixAlgEquiv b a = (LinearMap.toMatrixAlgEquiv b₀ a₀).map φ) (v₀ : V₀) :
    a (coordMap φ b₀ b v₀) = coordMap φ b₀ b (a₀ v₀) := by
  apply b.equivFun.injective
  rw [← toMatrixAlgEquiv_mulVec_equivFun b a, h, equivFun_coordMap, equivFun_coordMap,
    ← toMatrixAlgEquiv_mulVec_equivFun b₀ a₀]
  funext i
  exact (RingHom.map_mulVec φ (LinearMap.toMatrixAlgEquiv b₀ a₀) (b₀.equivFun v₀) i).symm

/-- Two endomorphisms of `V` that agree on the image of `coordMap` are equal. -/
theorem ext_coordMap {a a' : Module.End B V}
    (h : ∀ v₀ : V₀, a (coordMap φ b₀ b v₀) = a' (coordMap φ b₀ b v₀)) : a = a' :=
  LinearMap.ext_on (span_range_coordMap φ b₀ b) (by rintro _ ⟨v₀, rfl⟩; exact h v₀)

end CoordMap

section Weights

variable {I : Type*} {C : CartanDatum I}
  {B₀ B : Type*} [CommRing B₀] [CommRing B] {φ : B₀ →+* B} {ζ₀ : B₀ˣ} {ζ : Bˣ}
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V₀ V : Type*} [AddCommGroup V₀] [Module B₀ V₀] [AddCommGroup V] [Module B V]
  {ρ₀ : RestrictedUq (RootDatum.rootLattice C) B₀ ζ₀ →ₐ[B₀] Module.End B₀ V₀}
  {ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V}
  {b₀ : Basis ι B₀ V₀} {b : Basis ι B V}

/-- Let the module `ρ` over `B` be a base change of the module `ρ₀` over `B₀` along `φ`, in the
bases `b₀` and `b`.  Then `coordMap` sends vectors of weight `x` to vectors of weight `x`. -/
theorem coordMap_mem_weightSpace (hζ : Units.map (φ : B₀ →* B) ζ₀ = ζ)
    (hρ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv b (ρ (ofLusztigForm _ B ζ u)) =
        (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (ofLusztigForm _ B₀ ζ₀ u))).map φ)
    {x : I → ℤ} {v₀ : V₀} (hv₀ : v₀ ∈ weightSpace ρ₀ x) :
    coordMap φ b₀ b v₀ ∈ weightSpace ρ x := by
  have hu : ∀ i : I, Units.map (φ : B₀ →* B) (ζ₀ ^ C.d i) = ζ ^ C.d i := by
    intro i
    rw [map_pow, hζ]
  intro i
  refine ⟨?_, fun t => ?_⟩
  · have hK : LinearMap.toMatrixAlgEquiv b (ρ (K (RootDatum.rootLattice C) B ζ
          ((RootDatum.rootLattice C).root i))) =
        (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (K (RootDatum.rootLattice C) B₀ ζ₀
          ((RootDatum.rootLattice C).root i)))).map φ :=
      hρ ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
        ((RootDatum.rootLattice C).root i), Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)⟩
    rw [apply_coordMap hK, (hv₀ i).1, coordMap_smul, map_val_zpow, hu]
  · have hb : LinearMap.toMatrixAlgEquiv b (ρ (kBinomial (RootDatum.rootLattice C) B ζ i 0 t)) =
        (LinearMap.toMatrixAlgEquiv b₀
          (ρ₀ (kBinomial (RootDatum.rootLattice C) B₀ ζ₀ i 0 t))).map φ :=
      hρ ⟨kBinom ((genericParameter ℚ) ^ C.d i)
          (Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
            ((RootDatum.rootLattice C).root i))
          (Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
            (-(RootDatum.rootLattice C).root i)) 0 t,
        Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) (RootDatum.rootLattice C) ℤ i
          (Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (C.d_pos i).ne') 0 t⟩
    rw [apply_coordMap hb, (hv₀ i).2 t, coordMap_smul, map_qBinomialInt, hu]

/-- A base change of a module of type 1 is of type 1. -/
theorem isTypeOne_of_baseChange (hζ : Units.map (φ : B₀ →* B) ζ₀ = ζ)
    (hρ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv b (ρ (ofLusztigForm _ B ζ u)) =
        (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (ofLusztigForm _ B₀ ζ₀ u))).map φ)
    (hρ₀ : IsTypeOne ρ₀) : IsTypeOne ρ := by
  refine eq_top_iff.2 ?_
  rw [← span_range_coordMap φ b₀ b]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨v₀, rfl⟩
  refine hρ₀.induction (p := fun v₀ => coordMap φ b₀ b v₀ ∈ ⨆ x, weightSpace ρ x) ?_
    (fun a a' ha ha' => ?_) (fun x v hv => ?_) v₀
  · rw [map_zero]
    exact Submodule.zero_mem _
  · rw [map_add]
    exact Submodule.add_mem _ ha ha'
  · exact Submodule.mem_iSup_of_mem x (coordMap_mem_weightSpace hζ hρ hv)

/-- The matrix of a weight projection of a base change of a module of type 1 is the image under
`φ` of the matrix of the weight projection of the module. -/
theorem toMatrixAlgEquiv_weightProj_of_baseChange (hζ : Units.map (φ : B₀ →* B) ζ₀ = ζ)
    (hρ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv b (ρ (ofLusztigForm _ B ζ u)) =
        (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (ofLusztigForm _ B₀ ζ₀ u))).map φ)
    (hρ₀ : IsTypeOne ρ₀) (x : I → ℤ) :
    LinearMap.toMatrixAlgEquiv b (weightProj ρ x) =
      (LinearMap.toMatrixAlgEquiv b₀ (weightProj ρ₀ x)).map φ := by
  classical
  have hρ₁ : IsTypeOne ρ := isTypeOne_of_baseChange hζ hρ hρ₀
  have hP : LinearMap.toMatrixAlgEquiv b ((LinearMap.toMatrixAlgEquiv b).symm
        ((LinearMap.toMatrixAlgEquiv b₀ (weightProj ρ₀ x)).map φ)) =
      (LinearMap.toMatrixAlgEquiv b₀ (weightProj ρ₀ x)).map φ :=
    AlgEquiv.apply_symm_apply _ _
  refine (congrArg (LinearMap.toMatrixAlgEquiv b) ?_).trans hP
  refine ext_coordMap (φ := φ) (b₀ := b₀) (b := b) fun v₀ => ?_
  refine hρ₀.induction (p := fun v₀ => weightProj ρ x (coordMap φ b₀ b v₀) =
      (LinearMap.toMatrixAlgEquiv b).symm ((LinearMap.toMatrixAlgEquiv b₀ (weightProj ρ₀ x)).map φ)
        (coordMap φ b₀ b v₀)) ?_ (fun a a' ha ha' => ?_) (fun y v hv => ?_) v₀
  · rw [map_zero, map_zero, map_zero]
  · rw [map_add, map_add, map_add, ha, ha']
  · rw [apply_coordMap hP, hρ₀.weightProj_apply_eq_ite hv x,
      hρ₁.weightProj_apply_eq_ite (coordMap_mem_weightSpace hζ hρ hv) x]
    split_ifs
    · rfl
    · rw [map_zero]

end Weights

section Generators

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  {B₀ B : Type*} [CommRing B₀] [CommRing B] (φ : B₀ →+* B) {ζ₀ : B₀ˣ} {ζ : Bˣ}
  (hζ : Units.map (φ : B₀ →* B) ζ₀ = ζ) {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V₀ V : Type*} [AddCommGroup V₀] [Module B₀ V₀] [AddCommGroup V] [Module B V]
  {ρ₀ : RestrictedUq R B₀ ζ₀ →ₐ[B₀] Module.End B₀ V₀}
  {ρ : RestrictedUq R B ζ →ₐ[B] Module.End B V} {b₀ : Basis ι B₀ V₀} {b : Basis ι B V}

include hζ in
/-- If the matrices of the divided powers `E_i^(n)`, `F_i^(n)` and of the `K_μ` on a module `ρ`
over `B` are the images under `φ` of their matrices on a module `ρ₀` over `B₀`, then the same
holds for the image `1 ⊗ u` of every element `u` of the integral form: `ρ` is a base change of
`ρ₀` along `φ`, in the bases `b₀` and `b`. -/
theorem toMatrixAlgEquiv_ofLusztigForm_of_generators
    (hE : ∀ i n, LinearMap.toMatrixAlgEquiv b (ρ (E R B ζ i n)) =
      (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (E R B₀ ζ₀ i n))).map φ)
    (hF : ∀ i n, LinearMap.toMatrixAlgEquiv b (ρ (F R B ζ i n)) =
      (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (F R B₀ ζ₀ i n))).map φ)
    (hK : ∀ μ, LinearMap.toMatrixAlgEquiv b (ρ (K R B ζ μ)) =
      (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (K R B₀ ζ₀ μ))).map φ)
    (u : Uq.lusztigForm ℤ ℚ R) :
    LinearMap.toMatrixAlgEquiv b (ρ (ofLusztigForm R B ζ u)) =
      (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (ofLusztigForm R B₀ ζ₀ u))).map φ := by
  have h : (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp ρ =
      mapMatrixRep R φ hζ ((LinearMap.toMatrixAlgEquiv b₀).toAlgHom.comp ρ₀) := by
    refine algHom_ext R B ζ (fun i n => ?_) (fun i n => ?_) (fun μ => ?_)
    · exact (hE i n).trans (mapMatrixRep_ofLusztigForm R φ hζ
        ((LinearMap.toMatrixAlgEquiv b₀).toAlgHom.comp ρ₀)
        ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))⟩).symm
    · exact (hF i n).trans (mapMatrixRep_ofLusztigForm R φ hζ
        ((LinearMap.toMatrixAlgEquiv b₀).toAlgHom.comp ρ₀)
        ⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))⟩).symm
    · exact (hK μ).trans (mapMatrixRep_ofLusztigForm R φ hζ
        ((LinearMap.toMatrixAlgEquiv b₀).toAlgHom.comp ρ₀)
        ⟨_, Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)⟩).symm
  exact (AlgHom.congr_fun h (ofLusztigForm R B ζ u)).trans
    (mapMatrixRep_ofLusztigForm R φ hζ _ u)

/-- The base change along a ring homomorphism `φ : B₀ →+* B` of a module `ρ₀` over `B₀` of the
restricted quantum group at `ζ₀`, with a finite basis `b₀`: the module over `B` of the
restricted quantum group at the image `ζ` of `ζ₀`, on the coordinate vectors `ι → B`, in which
`1 ⊗ u` acts by the image under `φ` of its matrix on `ρ₀`. -/
noncomputable def baseChangeRep (ρ₀ : RestrictedUq R B₀ ζ₀ →ₐ[B₀] Module.End B₀ V₀)
    (b₀ : Basis ι B₀ V₀) : RestrictedUq R B ζ →ₐ[B] Module.End B (ι → B) :=
  (Matrix.toLinAlgEquiv (Pi.basisFun B ι)).toAlgHom.comp
    (mapMatrixRep R φ hζ ((LinearMap.toMatrixAlgEquiv b₀).toAlgHom.comp ρ₀))

/-- In the base change of a module, `1 ⊗ u` acts by the image under `φ` of its matrix on the
module. -/
theorem toMatrixAlgEquiv_baseChangeRep (ρ₀ : RestrictedUq R B₀ ζ₀ →ₐ[B₀] Module.End B₀ V₀)
    (b₀ : Basis ι B₀ V₀) (u : Uq.lusztigForm ℤ ℚ R) :
    LinearMap.toMatrixAlgEquiv (Pi.basisFun B ι)
        (baseChangeRep R φ hζ ρ₀ b₀ (ofLusztigForm R B ζ u)) =
      (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (ofLusztigForm R B₀ ζ₀ u))).map φ := by
  change LinearMap.toMatrixAlgEquiv (Pi.basisFun B ι) (Matrix.toLinAlgEquiv (Pi.basisFun B ι)
    (mapMatrixRep R φ hζ ((LinearMap.toMatrixAlgEquiv b₀).toAlgHom.comp ρ₀)
      (ofLusztigForm R B ζ u))) = _
  rw [LinearMap.toMatrixAlgEquiv_toLinAlgEquiv, mapMatrixRep_ofLusztigForm]
  rfl

end Generators

section Transport

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
  {B₀ B : Type*} [CommRing B₀] [CommRing B] {φ : B₀ →+* B} {s₀ : B₀ˣ} {s : Bˣ}
  {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {V₀ V W₀ W : Type*} [AddCommGroup V₀] [Module B₀ V₀] [AddCommGroup V] [Module B V]
  [AddCommGroup W₀] [Module B₀ W₀] [AddCommGroup W] [Module B W]
  {ρ₀ : RestrictedUq (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) →ₐ[B₀] Module.End B₀ V₀}
  {ρ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B V}
  {σ₀ : RestrictedUq (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) →ₐ[B₀] Module.End B₀ W₀}
  {σ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B W}
  {b₀ : Basis ι B₀ V₀} {b : Basis ι B V} {c₀ : Basis ι' B₀ W₀} {c : Basis ι' B W}

/-- **The product formula commutes with base change.**  Let `ρ₀` and `σ₀` be modules of type 1
of the restricted quantum group over `B₀`, with finite bases, finitely many weights and divided
powers that vanish from some index on, and let `ρ` and `σ` be base changes of them along
`φ : B₀ →+* B`.  The matrices of the product formula `rMatrixAlong` of `ρ` and `σ`, along any
word, are the images under `φ` of the matrices of the product formula of `ρ₀` and `σ₀`. -/
theorem mapMatrixTensor_rMatrixAlong (hs : Units.map (φ : B₀ →* B) s₀ = s)
    (hρ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv b (ρ (ofLusztigForm _ B (s ^ C.index) u)) =
        (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (ofLusztigForm _ B₀ (s₀ ^ C.index) u))).map φ)
    (hσ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv c (σ (ofLusztigForm _ B (s ^ C.index) u)) =
        (LinearMap.toMatrixAlgEquiv c₀ (σ₀ (ofLusztigForm _ B₀ (s₀ ^ C.index) u))).map φ)
    (hρ₀ : IsTypeOne ρ₀) (hσ₀ : IsTypeOne σ₀) (N : ℕ)
    (hNρ : ∀ i t, N ≤ t → ρ₀ (E (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) i t) = 0 ∧
      ρ₀ (F (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) i t) = 0)
    (hNσ : ∀ i t, N ≤ t → σ₀ (E (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) i t) = 0 ∧
      σ₀ (F (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) i t) = 0)
    (hfρ : (Function.support (weightProj ρ₀)).Finite)
    (hfσ : (Function.support (weightProj σ₀)).Finite) (w : List I) :
    mapMatrixTensor φ (Algebra.TensorProduct.congr (LinearMap.toMatrixAlgEquiv b₀)
        (LinearMap.toMatrixAlgEquiv c₀) (rMatrixAlong C s₀ ρ₀ σ₀ w)) =
      Algebra.TensorProduct.congr (LinearMap.toMatrixAlgEquiv b) (LinearMap.toMatrixAlgEquiv c)
        (rMatrixAlong C s ρ σ w) := by
  subst hs
  have hζ : Units.map (φ : B₀ →* B) (s₀ ^ C.index) = Units.map (φ : B₀ →* B) s₀ ^ C.index :=
    map_zpow _ _ _
  have hsemi : ∀ (a : B₀) (M : Matrix ι ι B₀), φ.mapMatrix (a • M) = φ a • φ.mapMatrix M := by
    intro a M
    ext i j
    simp
  have hsemi' : ∀ (a : B₀) (M : Matrix ι' ι' B₀),
      φ.mapMatrix (a • M) = φ a • φ.mapMatrix M := by
    intro a M
    ext i j
    simp
  have hEρ : ∀ i n, LinearMap.toMatrixAlgEquiv b (ρ (E (RootDatum.rootLattice C) B _ i n)) =
      φ.mapMatrix (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (E (RootDatum.rootLattice C) B₀ _ i n))) :=
    fun i n => hρ ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))⟩
  have hFρ : ∀ i n, LinearMap.toMatrixAlgEquiv b (ρ (F (RootDatum.rootLattice C) B _ i n)) =
      φ.mapMatrix (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (F (RootDatum.rootLattice C) B₀ _ i n))) :=
    fun i n => hρ ⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))⟩
  have hEσ : ∀ i n, LinearMap.toMatrixAlgEquiv c (σ (E (RootDatum.rootLattice C) B _ i n)) =
      φ.mapMatrix (LinearMap.toMatrixAlgEquiv c₀ (σ₀ (E (RootDatum.rootLattice C) B₀ _ i n))) :=
    fun i n => hσ ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))⟩
  have hFσ : ∀ i n, LinearMap.toMatrixAlgEquiv c (σ (F (RootDatum.rootLattice C) B _ i n)) =
      φ.mapMatrix (LinearMap.toMatrixAlgEquiv c₀ (σ₀ (F (RootDatum.rootLattice C) B₀ _ i n))) :=
    fun i n => hσ ⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))⟩
  have hPρ : ∀ x, LinearMap.toMatrixAlgEquiv b (weightProj ρ x) =
      φ.mapMatrix (LinearMap.toMatrixAlgEquiv b₀ (weightProj ρ₀ x)) :=
    toMatrixAlgEquiv_weightProj_of_baseChange hζ hρ hρ₀
  have hPσ : ∀ x, LinearMap.toMatrixAlgEquiv c (weightProj σ x) =
      φ.mapMatrix (LinearMap.toMatrixAlgEquiv c₀ (weightProj σ₀ x)) :=
    toMatrixAlgEquiv_weightProj_of_baseChange hζ hσ hσ₀
  have key := ringHom_map_rMatrix (φ := φ) φ.mapMatrix hsemi φ.mapMatrix hsemi'
    (mapMatrixTensor φ) (mapMatrixTensor_tmul φ)
    (fun x y => ((s₀ ^ C.scaledWeightForm x y : B₀ˣ) : B₀)) (fun i => (s₀ ^ C.index) ^ C.d i)
    (fun i n => LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (E (RootDatum.rootLattice C) B₀ _ i n)))
    (fun i n => LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (F (RootDatum.rootLattice C) B₀ _ i n)))
    (fun μ => LinearMap.toMatrixAlgEquiv b₀ (weightProj ρ₀ μ))
    (fun i n => LinearMap.toMatrixAlgEquiv c₀ (σ₀ (E (RootDatum.rootLattice C) B₀ _ i n)))
    (fun i n => LinearMap.toMatrixAlgEquiv c₀ (σ₀ (F (RootDatum.rootLattice C) B₀ _ i n)))
    (fun μ => LinearMap.toMatrixAlgEquiv c₀ (weightProj σ₀ μ)) N
    (fun i n hn => by rw [(hNρ i n hn).1, map_zero])
    (fun i n hn => by rw [(hNρ i n hn).2, map_zero])
    (fun i n hn => by rw [(hNσ i n hn).1, map_zero])
    (fun i n hn => by rw [(hNσ i n hn).2, map_zero])
    (hfρ.subset fun x hx h0 => hx
      (show LinearMap.toMatrixAlgEquiv b₀ (weightProj ρ₀ x) = 0 by rw [h0, map_zero]))
    (hfσ.subset fun x hx h0 => hx
      (show LinearMap.toMatrixAlgEquiv c₀ (weightProj σ₀ x) = 0 by rw [h0, map_zero])) w
  rw [rMatrixAlong_eq_rMatrix, rMatrixAlong_eq_rMatrix, map_rMatrix, map_rMatrix]
  refine key.trans ?_
  simp only [hEρ, hFρ, hEσ, hFσ, hPρ, hPσ, map_val_zpow, map_pow, map_zpow]

end Transport

section Injective

variable {I : Type*} {C : CartanDatum I}
  {B₀ B : Type*} [CommRing B₀] [CommRing B] {φ : B₀ →+* B} {ζ₀ : B₀ˣ} {ζ : Bˣ}
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V₀ V : Type*} [AddCommGroup V₀] [Module B₀ V₀] [AddCommGroup V] [Module B V]
  {ρ₀ : RestrictedUq (RootDatum.rootLattice C) B₀ ζ₀ →ₐ[B₀] Module.End B₀ V₀}
  {ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V}
  {b₀ : Basis ι B₀ V₀} {b : Basis ι B V}

/-- An element of the integral form that acts by zero on a base change along an injective ring
homomorphism acts by zero on the module. -/
theorem eq_zero_of_baseChange_eq_zero (hφ : Function.Injective φ)
    (hρ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv b (ρ (ofLusztigForm _ B ζ u)) =
        (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (ofLusztigForm _ B₀ ζ₀ u))).map φ)
    {u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)}
    (h : ρ (ofLusztigForm _ B ζ u) = 0) : ρ₀ (ofLusztigForm _ B₀ ζ₀ u) = 0 := by
  have h1 := hρ u
  rw [h, map_zero] at h1
  have h2 : (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (ofLusztigForm _ B₀ ζ₀ u))).map φ =
      (0 : Matrix ι ι B₀).map φ := by
    rw [← h1, Matrix.map_zero _ (map_zero φ)]
  exact (LinearMap.toMatrixAlgEquiv b₀).injective
    ((Matrix.map_injective hφ h2).trans (map_zero _).symm)

/-- The weights of a module of type 1 are weights of its base changes along injective ring
homomorphisms: a weight projection that vanishes on the base change vanishes on the module. -/
theorem support_weightProj_subset_of_baseChange (hφ : Function.Injective φ)
    (hζ : Units.map (φ : B₀ →* B) ζ₀ = ζ)
    (hρ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv b (ρ (ofLusztigForm _ B ζ u)) =
        (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (ofLusztigForm _ B₀ ζ₀ u))).map φ)
    (hρ₀ : IsTypeOne ρ₀) :
    Function.support (weightProj ρ₀) ⊆ Function.support (weightProj ρ) := by
  intro x hx h0
  have h1 := toMatrixAlgEquiv_weightProj_of_baseChange hζ hρ hρ₀ x
  rw [h0, map_zero] at h1
  have h2 : (LinearMap.toMatrixAlgEquiv b₀ (weightProj ρ₀ x)).map φ =
      (0 : Matrix ι ι B₀).map φ := by
    rw [← h1, Matrix.map_zero _ (map_zero φ)]
  exact hx ((LinearMap.toMatrixAlgEquiv b₀).injective
    ((Matrix.map_injective hφ h2).trans (map_zero _).symm))

end Injective

end RestrictedUq

end QuantumGroup
