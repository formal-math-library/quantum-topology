/-
Change of coefficients for a free module modulo relators, and the universal coefficient property of
the Kauffman bracket skein module.
-/
import Canon.Skein.Module
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Change of coefficients for the Kauffman bracket skein module

Let `R → R'` be a homomorphism of commutative rings, `X` a type (in the applications: isotopy
classes of links or tangles) and `S` a set of relators in the free `R`-module `X →₀ R`.  Applying
the homomorphism to every coefficient sends `S` to a set of relators in `X →₀ R'`, and the
quotient of `X →₀ R'` by the span of these is the base change to `R'` of the quotient of
`X →₀ R` by the span of `S`.  This is the universal coefficient property of skein modules.

In particular, for a homomorphism of commutative rings `R → R'` sending the unit `A` to `A'`, the
skein module of `M` over `R'` at `A'` is the base change to `R'` of the skein module over `R` at
`A`, by an isomorphism which is the identity on framed links.

## Main definitions and results

* `Skein.BaseChange.coeffMap`: the map `(X →₀ R) →ₗ[R] (X →₀ R')` applied to every coefficient.
* `Skein.BaseChange.quotientMap`: the map it induces on the quotients by the spans of relators.
* `Skein.BaseChange.equiv`: the `R'`-linear equivalence
  `R' ⊗[R] ((X →₀ R) ⧸ span R S) ≃ₗ[R'] (X →₀ R') ⧸ span R' S'`, for any set `S'` with the same
  `R'`-span as the image of `S`.
* `Skein.SkeinModule.coeffMap_image_skeinRelators`: the relators over `R'` are the relators over
  `R` with the homomorphism applied to every coefficient.
* `Skein.SkeinModule.baseChangeEquiv`: the `R'`-linear equivalence
  `R' ⊗[R] SkeinModule o R A ≃ₗ[R'] SkeinModule o R' A'`.
* `Skein.SkeinModule.baseChangeEquiv_tmul_mk`: it sends `r ⊗ [L]` to `r • [L]`.
-/

open TensorProduct

namespace Skein.BaseChange

variable {R : Type*} [CommRing R] {R' : Type*} [CommRing R'] [Algebra R R'] {X : Type*}

variable (R R' X) in
/-- The map from the free `R`-module on `X` to the free `R'`-module on `X` that applies the
structure map `R → R'` to every coefficient. -/
noncomputable def coeffMap : (X →₀ R) →ₗ[R] (X →₀ R') :=
  Finsupp.mapRange.linearMap (Algebra.linearMap R R')

/-- The coefficientwise map applies the structure map `R → R'` to the coefficient at each `x`. -/
@[simp]
lemma coeffMap_apply (v : X →₀ R) (x : X) : coeffMap R R' X v x = algebraMap R R' (v x) := rfl

/-- The coefficientwise map sends `r` times the basis vector at `x` to the image of `r` in `R'`
times the basis vector at `x`. -/
@[simp]
lemma coeffMap_single (x : X) (r : R) :
    coeffMap R R' X (Finsupp.single x r) = Finsupp.single x (algebraMap R R' r) := by
  simp [coeffMap]

/-- An `R`-linear map `g` from the free `R`-module on `X` to an `R'`-module `Q` and the
`R'`-linear map on the free `R'`-module with the same values on the basis vectors agree along
the coefficientwise map. -/
lemma lift_coeffMap {Q : Type*} [AddCommMonoid Q] [Module R Q] [Module R' Q]
    [IsScalarTower R R' Q] (g : (X →₀ R) →ₗ[R] Q) (v : X →₀ R) :
    Finsupp.lift Q R' X (fun x => g (Finsupp.single x 1)) (coeffMap R R' X v) = g v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | single x r =>
    rw [coeffMap_single, Finsupp.lift_apply, Finsupp.sum_single_index (by simp),
      algebraMap_smul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

variable (S : Set (X →₀ R)) (S' : Set (X →₀ R'))

/-- The `R`-linear map from `(X →₀ R) ⧸ span R S` to `(X →₀ R') ⧸ span R' S'` induced by the
coefficientwise map, when the latter sends the relators in `S` into the span of `S'`. -/
noncomputable def quotientMap (h : ∀ s ∈ S, coeffMap R R' X s ∈ Submodule.span R' S') :
    ((X →₀ R) ⧸ Submodule.span R S) →ₗ[R] ((X →₀ R') ⧸ Submodule.span R' S') :=
  (Submodule.span R S).liftQ
    (((Submodule.span R' S').mkQ.restrictScalars R).comp (coeffMap R R' X)) <| by
      rw [Submodule.span_le]
      intro s hs
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply,
        LinearMap.restrictScalars_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact h s hs

/-- The induced map on the quotients sends the class of `v` to the class of its coefficientwise
image. -/
@[simp]
lemma quotientMap_mk (h : ∀ s ∈ S, coeffMap R R' X s ∈ Submodule.span R' S') (v : X →₀ R) :
    quotientMap S S' h (Submodule.Quotient.mk v) = Submodule.Quotient.mk (coeffMap R R' X v) :=
  rfl

variable (R') in
/-- The `R'`-linear map from the free `R'`-module on `X` to the base change of
`(X →₀ R) ⧸ span R S` that sends the basis vector at `x` to `1 ⊗ [x]`. -/
noncomputable def invAux : (X →₀ R') →ₗ[R'] R' ⊗[R] ((X →₀ R) ⧸ Submodule.span R S) :=
  Finsupp.lift _ R' X fun x =>
    (1 : R') ⊗ₜ[R] (Submodule.Quotient.mk (Finsupp.single x (1 : R)) :
      (X →₀ R) ⧸ Submodule.span R S)

/-- The map `invAux` sends `r` times the basis vector at `x` to `r ⊗ [x]`. -/
lemma invAux_single (x : X) (r : R') :
    invAux R' S (Finsupp.single x r) =
      r ⊗ₜ[R] Submodule.Quotient.mk (Finsupp.single x (1 : R)) := by
  rw [invAux, Finsupp.lift_apply, Finsupp.sum_single_index (by simp), smul_tmul', smul_eq_mul,
    mul_one]

/-- The map `invAux` sends the coefficientwise image of `v` to `1 ⊗ [v]`. -/
lemma invAux_coeffMap (v : X →₀ R) :
    invAux R' S (coeffMap R R' X v) = (1 : R') ⊗ₜ[R] Submodule.Quotient.mk v :=
  lift_coeffMap (R' := R')
    ((TensorProduct.mk R R' ((X →₀ R) ⧸ Submodule.span R S) 1).comp (Submodule.span R S).mkQ) v

/-- The map `invAux` vanishes on the `R'`-span of the coefficientwise image of the relators `S`. -/
lemma invAux_eq_zero {v : X →₀ R'} (hv : v ∈ Submodule.span R' (coeffMap R R' X '' S)) :
    invAux R' S v = 0 := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨s, hs, rfl⟩ := hv
    rw [invAux_coeffMap, (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span hs),
      tmul_zero]
  | zero => simp
  | add v w _ _ hv hw => rw [map_add, hv, hw, add_zero]
  | smul r v _ hv => rw [map_smul, hv, smul_zero]

/-- The `R'`-linear map from `(X →₀ R') ⧸ span R' S'` to the base change of
`(X →₀ R) ⧸ span R S` that sends the class of the basis vector at `x` to `1 ⊗ [x]`, when `S'`
lies in the `R'`-span of the coefficientwise image of `S`. -/
noncomputable def invMap (h : S' ⊆ Submodule.span R' (coeffMap R R' X '' S)) :
    ((X →₀ R') ⧸ Submodule.span R' S') →ₗ[R'] R' ⊗[R] ((X →₀ R) ⧸ Submodule.span R S) :=
  (Submodule.span R' S').liftQ (invAux R' S) <| by
    rw [Submodule.span_le]
    intro s' hs'
    exact invAux_eq_zero S (h hs')

/-- The map `invMap` sends the class of `v` to `invAux v`. -/
lemma invMap_mk (h : S' ⊆ Submodule.span R' (coeffMap R R' X '' S)) (v : X →₀ R') :
    invMap S S' h (Submodule.Quotient.mk v) = invAux R' S v := rfl

variable {S S'}

/-- **Universal coefficient property**: if the relators `S'` over `R'` have the same span as the
coefficientwise image of the relators `S` over `R`, then the quotient of the free `R'`-module by
`S'` is the base change of the quotient of the free `R`-module by `S`. -/
noncomputable def equiv
    (h : Submodule.span R' S' = Submodule.span R' (coeffMap R R' X '' S)) :
    R' ⊗[R] ((X →₀ R) ⧸ Submodule.span R S) ≃ₗ[R'] (X →₀ R') ⧸ Submodule.span R' S' :=
  LinearEquiv.ofLinearMap
    ((quotientMap S S' fun _ hs =>
      h ▸ Submodule.subset_span (Set.mem_image_of_mem _ hs)).liftBaseChange R')
    (invMap S S' (h ▸ Submodule.subset_span))
    (by
      refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_)
      simp [invMap_mk, invAux_single])
    (by
      ext x
      simp [invMap_mk, invAux_single])

/-- The equivalence of the universal coefficient property sends `r ⊗ [v]` to `r` times the class of
the coefficientwise image of `v`. -/
@[simp]
lemma equiv_tmul_mk (h : Submodule.span R' S' = Submodule.span R' (coeffMap R R' X '' S))
    (r : R') (v : X →₀ R) :
    equiv h (r ⊗ₜ[R] Submodule.Quotient.mk v) =
      r • (Submodule.Quotient.mk (coeffMap R R' X v) : (X →₀ R') ⧸ Submodule.span R' S') :=
  rfl

/-- The equivalence of the universal coefficient property sends `r ⊗ [x]` to `r • [x]`, for the
classes of the basis vectors at `x`. -/
lemma equiv_tmul_mk_single
    (h : Submodule.span R' S' = Submodule.span R' (coeffMap R R' X '' S)) (r : R') (x : X) :
    equiv h (r ⊗ₜ[R] Submodule.Quotient.mk (Finsupp.single x (1 : R))) =
      r • (Submodule.Quotient.mk (Finsupp.single x (1 : R')) :
        (X →₀ R') ⧸ Submodule.span R' S') := by
  rw [equiv_tmul_mk, coeffMap_single, map_one]

/-- The inverse of the equivalence of the universal coefficient property sends the class of `r`
times the basis vector at `x` to `r ⊗ [x]`. -/
lemma equiv_symm_mk_single
    (h : Submodule.span R' S' = Submodule.span R' (coeffMap R R' X '' S)) (x : X) (r : R') :
    (equiv h).symm (Submodule.Quotient.mk (Finsupp.single x r)) =
      r ⊗ₜ[R] Submodule.Quotient.mk (Finsupp.single x (1 : R)) :=
  invAux_single S x r

end Skein.BaseChange

open scoped Manifold ContDiff
open TensorProduct

noncomputable section

namespace Skein.SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M)
  (R : Type*) [CommRing R] (A : Rˣ) (R' : Type*) [CommRing R'] [Algebra R R']

omit [IsManifold I ∞ M] in
/-- The coefficientwise image of a skein expression `a - A b - A⁻¹ c` over `R` is the same
expression over `R'` at the image of `A`. -/
lemma coeffMap_skeinExpression (a b c : LinkClass I M) :
    BaseChange.coeffMap R R' (LinkClass I M)
        (Finsupp.single a 1 - (A : R) • Finsupp.single b 1 -
          ((A⁻¹ : Rˣ) : R) • Finsupp.single c 1) =
      Finsupp.single a 1 -
        ((Units.map (algebraMap R R' : R →* R') A : R'ˣ) : R') • Finsupp.single b 1 -
        (((Units.map (algebraMap R R' : R →* R') A)⁻¹ : R'ˣ) : R') • Finsupp.single c 1 := by
  simp only [map_sub, Finsupp.smul_single, smul_eq_mul, mul_one, BaseChange.coeffMap_single,
    map_one, ← map_inv, Units.coe_map, MonoidHom.coe_coe]

omit [IsManifold I ∞ M] in
/-- The coefficientwise image of an expression `a + (A² + A⁻²) b` over `R` is the same
expression over `R'` at the image of `A`. -/
lemma coeffMap_trivialExpression (a b : LinkClass I M) :
    BaseChange.coeffMap R R' (LinkClass I M)
        (Finsupp.single a 1 +
          ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • Finsupp.single b 1) =
      Finsupp.single a 1 +
        (((Units.map (algebraMap R R' : R →* R') A : R'ˣ) : R') *
            ((Units.map (algebraMap R R' : R →* R') A : R'ˣ) : R') +
          (((Units.map (algebraMap R R' : R →* R') A)⁻¹ : R'ˣ) : R') *
            (((Units.map (algebraMap R R' : R →* R') A)⁻¹ : R'ˣ) : R')) •
          Finsupp.single b 1 := by
  simp only [map_add, map_mul, Finsupp.smul_single, smul_eq_mul, mul_one,
    BaseChange.coeffMap_single, map_one, ← map_inv, Units.coe_map, MonoidHom.coe_coe]

/-- The skein relators over `R'` at the image of `A` are the skein relators over `R` at `A` with
the structure map `R → R'` applied to every coefficient. -/
theorem coeffMap_image_skeinRelators :
    BaseChange.coeffMap R R' (LinkClass I M) '' skeinRelators o R A =
      skeinRelators o R' (Units.map (algebraMap R R' : R →* R') A) := by
  ext x
  simp only [skeinRelators, Set.mem_image, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, (⟨Lp, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩), rfl⟩
    · exact Or.inl ⟨Lp, L0, Li, h, coeffMap_skeinExpression R A R' _ _ _⟩
    · exact Or.inr ⟨L, L', h, coeffMap_trivialExpression R A R' _ _⟩
  · rintro (⟨Lp, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩)
    · exact ⟨_, Or.inl ⟨Lp, L0, Li, h, rfl⟩, coeffMap_skeinExpression R A R' _ _ _⟩
    · exact ⟨_, Or.inr ⟨L, L', h, rfl⟩, coeffMap_trivialExpression R A R' _ _⟩

/-- **Universal coefficient property** of the Kauffman bracket skein module: for a homomorphism
of commutative rings `R → R'`, the skein module of `M` over `R'` at the image of `A` is the base
change to `R'` of the skein module of `M` over `R` at `A`. -/
def baseChangeEquiv :
    R' ⊗[R] SkeinModule o R A ≃ₗ[R']
      SkeinModule o R' (Units.map (algebraMap R R' : R →* R') A) :=
  BaseChange.equiv (congrArg (Submodule.span R') (coeffMap_image_skeinRelators o R A R').symm)

/-- The change of coefficients is the identity on framed links: it sends `r ⊗ [L]` to
`r • [L]`. -/
@[simp]
theorem baseChangeEquiv_tmul_mk (r : R') (L : FramedLink I M) :
    baseChangeEquiv o R A R' (r ⊗ₜ[R] mk o R A L) =
      r • mk o R' (Units.map (algebraMap R R' : R →* R') A) L :=
  BaseChange.equiv_tmul_mk_single
    (congrArg (Submodule.span R') (coeffMap_image_skeinRelators o R A R').symm) r _

/-- The inverse of the change of coefficients sends `[L]` to `1 ⊗ [L]`. -/
theorem baseChangeEquiv_symm_mk (L : FramedLink I M) :
    (baseChangeEquiv o R A R').symm (mk o R' (Units.map (algebraMap R R' : R →* R') A) L) =
      (1 : R') ⊗ₜ[R] mk o R A L := by
  rw [LinearEquiv.symm_apply_eq, baseChangeEquiv_tmul_mk, one_smul]

end Skein.SkeinModule
