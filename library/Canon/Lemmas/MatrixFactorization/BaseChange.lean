import Canon.MatrixFactorization.Functors
import Canon.Lemmas.MatrixFactorization.Degree

/-!
# Base change of graded factorizations along a change of variables

A homomorphism `ψ : ℚ[x_i : i ∈ ι] → ℚ[x_j : j ∈ κ]` of polynomial algebras that takes every
variable to a homogeneous polynomial of degree `2` turns a graded factorization `M` of `w` into a
graded factorization of `ψ w`: the free module on the basis of `M`, with the same parities and
degrees, whose differential has the matrix of the differential of `M` with `ψ` applied to every
entry.  This is the base change `M ⊗ ℚ[x_j]`, written in coordinates.  Renaming the variables
along a map `f : ι → κ` is the case `ψ = MvPolynomial.rename f`; substituting a polynomial of
degree `2` for a variable is another.

## Main definitions

* `MatrixFactorization.baseChangeCoordinates`: the coordinates of an element after the change of
  variables, a map semilinear along `ψ`.
* `MatrixFactorization.baseChangeLinearMap`: the linear map induced by a linear map of free
  modules.
* `MatrixFactorization.GradedFactorization.baseChange`, `baseChangeMap`: the base change of a
  graded factorization and of a homomorphism.
* `MatrixFactorization.baseChangeFunctor`: base change as an additive functor.
-/

open CategoryTheory

namespace MatrixFactorization

variable {ι κ : Type}

/-- A homomorphism of polynomial algebras that takes every variable to a homogeneous polynomial
of degree `2` preserves homogeneity and the degree. -/
theorem HasDegree.map_algHom (ψ : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial κ ℚ)
    (hψ : ∀ i, HasDegree (ψ (MvPolynomial.X i)) 2) {p : MvPolynomial ι ℚ} {k : ℤ}
    (hp : HasDegree p k) : HasDegree (ψ p) k := by
  classical
  have hmon : ∀ d : ι →₀ ℕ, HasDegree (ψ (MvPolynomial.monomial d (1 : ℚ)))
      (Finsupp.weight (fun _ : ι => (2 : ℤ)) d) := by
    intro d
    rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod, map_prod,
      Finsupp.weight_apply, Finsupp.sum]
    refine MvPolynomial.IsWeightedHomogeneous.prod _ _ _ fun i _ => ?_
    rw [map_pow]
    have := (hψ i).pow (d i)
    simpa [HasDegree, nsmul_eq_mul] using this
  rw [p.as_sum, map_sum]
  refine HasDegree.sum _ _ _ fun d hd => ?_
  have e : MvPolynomial.monomial d (MvPolynomial.coeff d p)
      = MvPolynomial.C (MvPolynomial.coeff d p) * MvPolynomial.monomial d (1 : ℚ) := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [e, map_mul, MvPolynomial.algHom_C]
  have h := (HasDegree.C (ι := κ) (MvPolynomial.coeff d p)).mul (hmon d)
  rw [zero_add] at h
  exact h.congr (hp (MvPolynomial.mem_support_iff.1 hd))


section LinearMap

variable (ψ : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial κ ℚ)
  {M N P : Type} [AddCommGroup M] [Module (MvPolynomial ι ℚ) M] [AddCommGroup N]
  [Module (MvPolynomial ι ℚ) N] [AddCommGroup P] [Module (MvPolynomial ι ℚ) P] {G H K : Type}

/-- The coordinates of an element of a free module after the change of variables `ψ`: the images
under `ψ` of its coordinates in the basis `b`.  This map is semilinear along `ψ`. -/
noncomputable def baseChangeCoordinates (b : Module.Basis G (MvPolynomial ι ℚ) M) :
    M →ₛₗ[ψ.toRingHom] (G →₀ MvPolynomial κ ℚ) where
  toFun x := (b.repr x).mapRange ψ (map_zero ψ)
  map_add' x y := by
    rw [map_add, Finsupp.mapRange_add (map_add ψ)]
  map_smul' p x := by
    ext g
    simp

/-- The coordinate of an element after the change of variables. -/
@[simp]
theorem baseChangeCoordinates_apply (b : Module.Basis G (MvPolynomial ι ℚ) M) (x : M) (g : G) :
    baseChangeCoordinates ψ b x g = ψ (b.repr x g) :=
  rfl

/-- A basis element has the coordinates of a basis element after the change of variables. -/
theorem baseChangeCoordinates_basis (b : Module.Basis G (MvPolynomial ι ℚ) M) (g : G) :
    baseChangeCoordinates ψ b (b g) = Finsupp.single g 1 := by
  classical
  ext g'
  rw [baseChangeCoordinates_apply, Module.Basis.repr_self, Finsupp.single_apply,
    Finsupp.single_apply]
  split_ifs <;> simp

/-- The coordinates after the change of variables of a multiple of an element. -/
theorem baseChangeCoordinates_smul (b : Module.Basis G (MvPolynomial ι ℚ) M)
    (p : MvPolynomial ι ℚ) (x : M) :
    baseChangeCoordinates ψ b (p • x) = ψ p • baseChangeCoordinates ψ b x :=
  (baseChangeCoordinates ψ b).map_smulₛₗ p x

/-- The linear map induced by a linear map of free modules after the change of variables `ψ`:
in the bases `b` and `c`, its matrix is the image under `ψ` of the matrix of the given map. -/
noncomputable def baseChangeLinearMap (b : Module.Basis G (MvPolynomial ι ℚ) M)
    (c : Module.Basis H (MvPolynomial ι ℚ) N) (h : M →ₗ[MvPolynomial ι ℚ] N) :
    (G →₀ MvPolynomial κ ℚ) →ₗ[MvPolynomial κ ℚ] (H →₀ MvPolynomial κ ℚ) :=
  Finsupp.linearCombination (MvPolynomial κ ℚ) fun g => baseChangeCoordinates ψ c (h (b g))

variable {ψ} {b : Module.Basis G (MvPolynomial ι ℚ) M} {c : Module.Basis H (MvPolynomial ι ℚ) N}
  {e : Module.Basis K (MvPolynomial ι ℚ) P}

/-- The induced map on a basis element. -/
theorem baseChangeLinearMap_single (h : M →ₗ[MvPolynomial ι ℚ] N) (g : G) :
    baseChangeLinearMap ψ b c h (Finsupp.single g 1) = baseChangeCoordinates ψ c (h (b g)) := by
  rw [baseChangeLinearMap, Finsupp.linearCombination_single, one_smul]

/-- The induced map commutes with the passage to the coordinates after the change of
variables. -/
theorem baseChangeLinearMap_coordinates (h : M →ₗ[MvPolynomial ι ℚ] N) (x : M) :
    baseChangeLinearMap ψ b c h (baseChangeCoordinates ψ b x)
      = baseChangeCoordinates ψ c (h x) := by
  have hx : h x = (b.repr x).sum fun g p => p • h (b g) := by
    conv_lhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply,
      map_finsuppSum]
    simp only [map_smul]
  rw [hx, map_finsuppSum, baseChangeLinearMap, Finsupp.linearCombination_apply]
  show ((b.repr x).mapRange ψ (map_zero ψ)).sum _ = _
  rw [Finsupp.sum_mapRange_index
    (h := fun i a => a • baseChangeCoordinates ψ c (h (b i))) (fun g => zero_smul _ _)]
  refine Finsupp.sum_congr fun g _ => ?_
  rw [baseChangeCoordinates_smul]

/-- The map induced by a composite is the composite of the induced maps. -/
theorem baseChangeLinearMap_comp (h : M →ₗ[MvPolynomial ι ℚ] N)
    (h' : N →ₗ[MvPolynomial ι ℚ] P) :
    baseChangeLinearMap ψ b e (h' ∘ₗ h)
      = baseChangeLinearMap ψ c e h' ∘ₗ baseChangeLinearMap ψ b c h := by
  refine Finsupp.lhom_ext' fun g => LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply]
  rw [baseChangeLinearMap_single, baseChangeLinearMap_single, baseChangeLinearMap_coordinates]
  rfl

/-- The map induced by the identity is the identity. -/
theorem baseChangeLinearMap_id :
    baseChangeLinearMap ψ b b LinearMap.id = LinearMap.id := by
  refine Finsupp.lhom_ext' fun g => LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply]
  rw [baseChangeLinearMap_single, LinearMap.id_apply, baseChangeCoordinates_basis]
  rfl

/-- The map induced by a sum is the sum of the induced maps. -/
theorem baseChangeLinearMap_add (h h' : M →ₗ[MvPolynomial ι ℚ] N) :
    baseChangeLinearMap ψ b c (h + h')
      = baseChangeLinearMap ψ b c h + baseChangeLinearMap ψ b c h' := by
  refine Finsupp.lhom_ext' fun g => LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    LinearMap.add_apply]
  rw [baseChangeLinearMap_single, baseChangeLinearMap_single, baseChangeLinearMap_single,
    LinearMap.add_apply, map_add]

/-- The map induced by a difference is the difference of the induced maps. -/
theorem baseChangeLinearMap_sub (h h' : M →ₗ[MvPolynomial ι ℚ] N) :
    baseChangeLinearMap ψ b c (h - h')
      = baseChangeLinearMap ψ b c h - baseChangeLinearMap ψ b c h' := by
  refine Finsupp.lhom_ext' fun g => LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    LinearMap.sub_apply]
  rw [baseChangeLinearMap_single, baseChangeLinearMap_single, baseChangeLinearMap_single,
    LinearMap.sub_apply, map_sub]

/-- The map induced by a multiple of a map is the multiple, by the image of the scalar, of the
induced map. -/
theorem baseChangeLinearMap_smul (p : MvPolynomial ι ℚ) (h : M →ₗ[MvPolynomial ι ℚ] N) :
    baseChangeLinearMap ψ b c (p • h) = ψ p • baseChangeLinearMap ψ b c h := by
  refine Finsupp.lhom_ext' fun g => LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    LinearMap.smul_apply]
  rw [baseChangeLinearMap_single, baseChangeLinearMap_single, LinearMap.smul_apply,
    baseChangeCoordinates_smul]

/-- The map induced by a graded map is graded, of the same parity shift and degree, when the
change of variables takes every variable to a homogeneous polynomial of degree `2`. -/
theorem IsGradedMap.baseChange (hψ : ∀ i, HasDegree (ψ (MvPolynomial.X i)) 2)
    {pb : G → ZMod 2} {db : G → ℤ} {pc : H → ZMod 2} {dc : H → ℤ}
    {h : M →ₗ[MvPolynomial ι ℚ] N} {ε : ZMod 2} {k : ℤ}
    (hh : IsGradedMap b pb db c pc dc h ε k) :
    IsGradedMap (Finsupp.basisSingleOne (R := MvPolynomial κ ℚ) (ι := G)) pb db
      (Finsupp.basisSingleOne (R := MvPolynomial κ ℚ) (ι := H)) pc dc
      (baseChangeLinearMap ψ b c h) ε k := by
  intro g g'
  have e1 : (Finsupp.basisSingleOne (R := MvPolynomial κ ℚ) (ι := H)).repr
      (baseChangeLinearMap ψ b c h ((Finsupp.basisSingleOne (R := MvPolynomial κ ℚ) (ι := G)) g))
        g' = ψ (c.repr (h (b g)) g') := by
    rw [Finsupp.coe_basisSingleOne, baseChangeLinearMap_single, Finsupp.basisSingleOne_repr]
    rfl
  rw [e1]
  exact ⟨fun hne => by rw [(hh g g').1 hne, map_zero], (hh g g').2.map_algHom ψ hψ⟩

end LinearMap

namespace GradedFactorization

variable {n : ℕ} {w : MvPolynomial ι ℚ} (ψ : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial κ ℚ)
  (hψ : ∀ i, HasDegree (ψ (MvPolynomial.X i)) 2)

/-- The base change `M ⊗ ℚ[x_j : j ∈ κ]` of a graded factorization `M` of `w` along a
homomorphism `ψ` of polynomial algebras that takes every variable to a homogeneous polynomial of
degree `2`: the free module on the basis of `M`, with the same parities and degrees, and the
differential whose matrix is the image under `ψ` of the matrix of the differential of `M`.  It is
a graded factorization of `ψ w`. -/
noncomputable def baseChange (M : GradedFactorization ι n w) : GradedFactorization κ n (ψ w) where
  carrier := M.Gen →₀ MvPolynomial κ ℚ
  Gen := M.Gen
  basis := Finsupp.basisSingleOne
  parity := M.parity
  deg := M.deg
  d := baseChangeLinearMap ψ M.basis M.basis M.d
  d_graded := M.d_graded.baseChange hψ
  d_sq m := by
    have h : M.d ∘ₗ M.d = w • LinearMap.id := LinearMap.ext fun x => M.d_sq x
    have h' := congrArg (baseChangeLinearMap ψ M.basis M.basis) h
    rw [baseChangeLinearMap_comp (c := M.basis), baseChangeLinearMap_smul,
      baseChangeLinearMap_id] at h'
    exact LinearMap.congr_fun h' m

/-- The differential of a base change on the coordinates of an element. -/
theorem baseChange_d_coordinates (M : GradedFactorization ι n w) (x : M.carrier) :
    (M.baseChange ψ hψ).d (baseChangeCoordinates ψ M.basis x)
      = baseChangeCoordinates ψ M.basis (M.d x) :=
  baseChangeLinearMap_coordinates M.d x

/-- The matrix of the differential of a base change is the image of the matrix of the
differential. -/
theorem baseChange_repr_d (M : GradedFactorization ι n w) (g g' : M.Gen) :
    (M.baseChange ψ hψ).basis.repr ((M.baseChange ψ hψ).d ((M.baseChange ψ hψ).basis g)) g'
      = ψ (M.basis.repr (M.d (M.basis g)) g') := by
  show (Finsupp.basisSingleOne (R := MvPolynomial κ ℚ) (ι := M.Gen)).repr
      (baseChangeLinearMap ψ M.basis M.basis M.d
        ((Finsupp.basisSingleOne (R := MvPolynomial κ ℚ) (ι := M.Gen)) g)) g' = _
  rw [Finsupp.coe_basisSingleOne, baseChangeLinearMap_single, Finsupp.basisSingleOne_repr]
  rfl

/-- The homomorphism of base changes induced by a homomorphism of graded factorizations. -/
noncomputable def baseChangeMap {M N : GradedFactorization ι n w} (φ : M ⟶ N) :
    M.baseChange ψ hψ ⟶ N.baseChange ψ hψ :=
  ⟨baseChangeLinearMap ψ M.basis N.basis φ.1, φ.2.1.baseChange hψ, by
    show baseChangeLinearMap ψ M.basis N.basis φ.1 ∘ₗ baseChangeLinearMap ψ M.basis M.basis M.d
      = baseChangeLinearMap ψ N.basis N.basis N.d ∘ₗ baseChangeLinearMap ψ M.basis N.basis φ.1
    rw [← baseChangeLinearMap_comp, ← baseChangeLinearMap_comp, φ.2.2]⟩

/-- The induced homomorphism of base changes on the coordinates of an element. -/
theorem baseChangeMap_coordinates {M N : GradedFactorization ι n w} (φ : M ⟶ N)
    (x : M.carrier) :
    (baseChangeMap ψ hψ φ).1 (baseChangeCoordinates ψ M.basis x)
      = baseChangeCoordinates ψ N.basis (φ.1 x) :=
  baseChangeLinearMap_coordinates φ.1 x

/-- Base changes of homotopic homomorphisms are homotopic. -/
theorem Homotopic.baseChange {M N : GradedFactorization ι n w} {φ χ : M ⟶ N}
    (h : Homotopic φ χ) : Homotopic (baseChangeMap ψ hψ φ) (baseChangeMap ψ hψ χ) := by
  obtain ⟨h, hh, e⟩ := h
  refine ⟨baseChangeLinearMap ψ M.basis N.basis h, hh.baseChange hψ, ?_⟩
  show baseChangeLinearMap ψ M.basis N.basis φ.1 - baseChangeLinearMap ψ M.basis N.basis χ.1
    = baseChangeLinearMap ψ M.basis N.basis h ∘ₗ baseChangeLinearMap ψ M.basis M.basis M.d
      + baseChangeLinearMap ψ N.basis N.basis N.d ∘ₗ baseChangeLinearMap ψ M.basis N.basis h
  rw [← baseChangeLinearMap_sub, e, baseChangeLinearMap_add, baseChangeLinearMap_comp,
    baseChangeLinearMap_comp]

end GradedFactorization

/-- Base change along a homomorphism `ψ` of polynomial algebras that takes every variable to a
homogeneous polynomial of degree `2`, as a functor from the graded factorizations of `w` to the
graded factorizations of `ψ w`. -/
noncomputable def baseChangeFunctor (ψ : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial κ ℚ)
    (hψ : ∀ i, HasDegree (ψ (MvPolynomial.X i)) 2) (n : ℕ) (w : MvPolynomial ι ℚ) :
    GradedFactorization ι n w ⥤ GradedFactorization κ n (ψ w) where
  obj M := M.baseChange ψ hψ
  map φ := GradedFactorization.baseChangeMap ψ hψ φ
  map_id _ := Subtype.ext baseChangeLinearMap_id
  map_comp φ χ := Subtype.ext (baseChangeLinearMap_comp φ.1 χ.1)

instance (ψ : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial κ ℚ)
    (hψ : ∀ i, HasDegree (ψ (MvPolynomial.X i)) 2) (n : ℕ) (w : MvPolynomial ι ℚ) :
    (baseChangeFunctor ψ hψ n w).Additive where
  map_add {_ _ φ χ} := Subtype.ext (baseChangeLinearMap_add φ.1 χ.1)

end MatrixFactorization
