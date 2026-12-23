import Canon.Lemmas.SingularHomology.PathChain
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Coset.Card
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.Sphere

section

/-!
# The homology class of a loop: naturality and independence of the base point

This file continues `Canon.Lemmas.SingularHomology.PathChain`.  For a space `X`, a commutative
ring `R` and a free `R`-module of rank one `A₀` with a linear equivalence `φ : A₀ ≃ₗ[R] R`, it
defines the additive map

`Hurewicz.loopClass φ x : Additive (FundamentalGroup X x) →+ H₁(X; A₀)`

that sends the class of a loop based at `x` to the homology class of the singular `1`-simplex of
the loop (with coefficient the generator `φ.symm 1`), and proves:

* `Hurewicz.loopClass_map`: for a continuous map `f : X → Y`, the map induced by `f` on first
  singular homology sends the class of a loop to the class of its image;
* `Hurewicz.loopClass_fundamentalGroupMulEquivOfPath`: the class of a loop does not change under
  a change of base point along a path;
* `Hurewicz.toHomology_tmul`: the Hurewicz homomorphism `R ⊗ π₁(X, x)ᵃᵇ ⟶ H₁(X; A₀)` sends
  `r ⊗ [p]` to `r • loopClass φ x p`.

Here `H₁(X; A₀)` is Mathlib's
`((AlgebraicTopology.singularHomologyFunctor (ModuleCat R) 1).obj A₀).obj (TopCat.of X)`.

The coefficient module `A₀` is an implicit argument that cannot be recovered from the
equivalence `φ` alone: when the expected type does not fix it, give it by name, as in
`Hurewicz.loopClass (A₀ := ModuleCat.of R R) (LinearEquiv.refl R R) x`.
-/

universe v u

open CategoryTheory Limits Simplicial TensorProduct

namespace Hurewicz

variable {R : Type v} [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The singular `1`-simplex of the image of a path under a continuous map is the image of the
singular `1`-simplex of the path. -/
lemma map_pathSimplex (f : C(X, Y)) {a b : X} (γ : Path a b) :
    (TopCat.toSSet.map (TopCat.ofHom f)).app _ (pathSimplex γ) =
      pathSimplex (γ.map f.continuous) :=
  rfl

section Chains

variable {C : Type*} [Category C] [HasCoproducts.{u} C] [Preadditive C]
  [CategoryWithHomology C] (A : C)

/-- The chain map induced by a continuous map sends the class of a path modulo boundaries to
the class of the image path. -/
lemma pathClass_opcyclesMap (f : C(X, Y)) {a b : X} (γ : Path a b) :
    pathClass A γ ≫ HomologicalComplex.opcyclesMap
        (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) A) 1 =
      pathClass A (γ.map f.continuous) := by
  unfold pathClass simplexClass
  rw [Category.assoc, HomologicalComplex.p_opcyclesMap, ← Category.assoc,
    SSet.ι_chainComplexMap_f, map_pathSimplex]

end Chains

variable {A₀ : ModuleCat.{max u v} R} (φ : A₀ ≃ₗ[R] R)

section Naturality

variable (R) in
/-- The map induced by a continuous map on abelianised fundamental groups tensored with `R`. -/
noncomputable def abMap (f : C(X, Y)) (x : X) : abModule R X x ⟶ abModule R Y (f x) :=
  ModuleCat.ofHom (LinearMap.baseChange R
    (MonoidHom.toAdditive (Abelianization.map (FundamentalGroup.map f x))).toIntLinearMap)

/-- The induced map on abelianised fundamental groups sends the class of a loop to the class
of its image. -/
lemma abMap_tClass (f : C(X, Y)) {x : X} (γ : Path x x) :
    (abMap R f x).hom (tClass R γ) = tClass R (γ.map f.continuous) :=
  rfl

/-- Naturality of the Hurewicz map with values in chains modulo boundaries. -/
lemma toOpcycles_opcyclesMap (f : C(X, Y)) (x : X) :
    toOpcycles X φ x ≫ HomologicalComplex.opcyclesMap
        (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) A₀) 1 =
      abMap R f x ≫ toOpcycles Y φ (f x) := by
  apply abModule_hom_ext
  intro γ
  apply gen_injective φ
  rw [← gen_comp, ← gen_comp, ← Category.assoc, gen_tClass_toOpcycles, pathClass_opcyclesMap,
    ← Category.assoc, gen_comp _ _ (abMap R f x), abMap_tClass, gen_tClass_toOpcycles]

/-- **Naturality of the Hurewicz homomorphism**: for a continuous map `f : X → Y`, the
Hurewicz homomorphism of `X` at `x` followed by the map induced by `f` on first singular
homology is the map induced by `f` on abelianised fundamental groups followed by the Hurewicz
homomorphism of `Y` at `f x`. -/
lemma toHomology_homologyMap (f : C(X, Y)) (x : X) :
    toHomology X φ x ≫ HomologicalComplex.homologyMap
        (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) A₀) 1 =
      abMap R f x ≫ toHomology Y φ (f x) := by
  rw [← cancel_mono ((chains Y A₀).homologyι 1), Category.assoc, Category.assoc, toHomology_ι,
    HomologicalComplex.homologyι_naturality, ← Category.assoc, toHomology_ι,
    toOpcycles_opcyclesMap]

/-- Naturality of the Hurewicz homomorphism, with the induced map written through Mathlib's
singular homology functor. -/
lemma toHomology_map (f : C(X, Y)) (x : X) :
    toHomology X φ x ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max u v} R) 1).obj A₀).map
          (TopCat.ofHom f) =
      abMap R f x ≫ toHomology Y φ (f x) :=
  toHomology_homologyMap φ f x

end Naturality

section BasePoint

variable (R) in
/-- The map induced on abelianised fundamental groups tensored with `R` by the change of base
point along a path. -/
noncomputable def abConj {x y : X} (δ : Path x y) : abModule R X x ⟶ abModule R X y :=
  ModuleCat.ofHom (LinearMap.baseChange R
    (MonoidHom.toAdditive (Abelianization.map
      (FundamentalGroup.fundamentalGroupMulEquivOfPath δ).toMonoidHom)).toIntLinearMap)

/-- The change of base point along `δ` sends the class of a loop `γ` to the class of the loop
that runs back along `δ`, then along `γ`, then along `δ`. -/
lemma abConj_tClass {x y : X} (δ : Path x y) (γ : Path x x) :
    (abConj R δ).hom (tClass R γ) = tClass R (δ.symm.trans (γ.trans δ)) :=
  rfl

/-- The Hurewicz map with values in chains modulo boundaries is compatible with changes of
base point. -/
lemma abConj_toOpcycles {x y : X} (δ : Path x y) :
    abConj R δ ≫ toOpcycles X φ y = toOpcycles X φ x := by
  apply abModule_hom_ext
  intro γ
  apply gen_injective φ
  rw [← gen_comp, ← gen_comp, ← Category.assoc, gen_comp _ _ (abConj R δ), abConj_tClass,
    gen_tClass_toOpcycles, gen_tClass_toOpcycles, pathClass_trans, pathClass_trans,
    pathClass_symm]
  abel

/-- **The Hurewicz homomorphism does not depend on the base point**: it is compatible with the
change of base point along any path. -/
lemma abConj_toHomology {x y : X} (δ : Path x y) :
    abConj R δ ≫ toHomology X φ y = toHomology X φ x := by
  rw [← cancel_mono ((chains X A₀).homologyι 1), Category.assoc, toHomology_ι, toHomology_ι,
    abConj_toOpcycles]

end BasePoint

section LoopClass

/-- The **homology class of a based loop**, as an additive map from the fundamental group
(written additively) to the first singular homology with coefficients in the free module of
rank one `A₀`: the class of a loop `γ` is sent to the homology class of the singular
`1`-simplex of `γ` with coefficient the generator `φ.symm 1`. -/
noncomputable def loopClass (x : X) :
    Additive (FundamentalGroup X x) →+
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max u v} R) 1).obj A₀).obj
        (TopCat.of X) :=
  (toHomology X φ x).hom.toAddMonoidHom.comp
    ((TensorProduct.mk ℤ R
        (Additive (Abelianization (FundamentalGroup X x))) 1).toAddMonoidHom.comp
      (MonoidHom.toAdditive Abelianization.of))

/-- The homology class of the class of a loop is the value of the Hurewicz homomorphism on the
class of the loop in the abelianised fundamental group. -/
lemma loopClass_mk {x : X} (γ : Path x x) :
    loopClass φ x (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
      (toHomology X φ x).hom (tClass R γ) :=
  rfl

/-- The homology class of a loop, seen in the singular `1`-chains modulo boundaries, is the
class of the singular `1`-simplex of the loop with coefficient the generator.  As homology
embeds in the chains modulo boundaries, this determines the homology class. -/
lemma homologyι_loopClass_mk {x : X} (γ : Path x x) :
    ((chains X A₀).homologyι 1).hom
        (loopClass φ x
          (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) =
      ((chains X A₀).pOpcycles 1).hom
        (((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := A₀) (pathSimplex γ)).hom
          (φ.symm 1)) := by
  rw [loopClass_mk, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, toHomology_ι,
    toOpcycles_tClass]
  rfl

/-- The Hurewicz homomorphism sends `r ⊗ [p]` to `r` times the homology class of `p`. -/
lemma toHomology_tmul (x : X) (r : R) (p : FundamentalGroup X x) :
    (toHomology X φ x).hom (r ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of p)) =
      r • loopClass φ x (Additive.ofMul p) := by
  have h : r ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of p) =
      r • ((1 : R) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of p)) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h, map_smul]
  rfl

/-- **The homology class of a loop is natural**: for a continuous map `f : X → Y`, the map
induced by `f` on first singular homology sends the homology class of an element of the
fundamental group of `X` at `x` to the homology class of its image in the fundamental group of
`Y` at `f x`. -/
theorem loopClass_map (f : C(X, Y)) (x : X) (p : Additive (FundamentalGroup X x)) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max u v} R) 1).obj A₀).map
        (TopCat.ofHom f)).hom (loopClass φ x p) =
      loopClass φ (f x) (Additive.ofMul (FundamentalGroup.map f x p.toMul)) := by
  induction p using Additive.rec with | ofMul p =>
  induction p using Path.Homotopic.Quotient.ind with | mk γ =>
  exact congrArg (fun g => g.hom (tClass R γ)) (toHomology_homologyMap φ f x)

/-- **The homology class of a loop does not depend on the base point**: carrying an element of
the fundamental group at `x` to the base point `y` along a path does not change its homology
class. -/
theorem loopClass_fundamentalGroupMulEquivOfPath {x y : X} (δ : Path x y)
    (p : Additive (FundamentalGroup X x)) :
    loopClass φ y
        (Additive.ofMul (FundamentalGroup.fundamentalGroupMulEquivOfPath δ p.toMul)) =
      loopClass φ x p := by
  induction p using Additive.rec with | ofMul p =>
  induction p using Path.Homotopic.Quotient.ind with | mk γ =>
  exact congrArg (fun g => g.hom (tClass R γ)) (abConj_toHomology φ δ)

/-- Conjugate elements of the fundamental group have the same homology class. -/
theorem loopClass_conj (x : X) (g p : FundamentalGroup X x) :
    loopClass φ x (Additive.ofMul (g * p * g⁻¹)) = loopClass φ x (Additive.ofMul p) := by
  rw [ofMul_mul, ofMul_mul, map_add, map_add, ofMul_inv, map_neg]
  abel

end LoopClass

end Hurewicz


end

section

/-!
# The Hurewicz theorem in degree one: equivalences and consequences

This file restates the Hurewicz isomorphism of `Canon.Lemmas.SingularHomology.PathChain` for
Mathlib's singular homology functor, in terms of linear and additive equivalences, and draws
its first consequences.  Throughout, `H₁(X; A₀)` is
`((AlgebraicTopology.singularHomologyFunctor (ModuleCat R) 1).obj A₀).obj (TopCat.of X)` for a
free `R`-module of rank one `A₀` given with a linear equivalence `φ : A₀ ≃ₗ[R] R`.

* `Hurewicz.hurewiczLinearEquiv φ x : R ⊗[ℤ] π₁(X, x)ᵃᵇ ≃ₗ[R] H₁(X; A₀)` for a path-connected
  space `X`, sending `r ⊗ [p]` to `r • loopClass φ x p`.
* `Hurewicz.hurewiczAddEquiv ψ x : π₁(X, x)ᵃᵇ ≃+ H₁(X; B₀)` for integer coefficients.
* `Hurewicz.loopClass_surjective`, `Hurewicz.loopClass_eq_iff`,
  `Hurewicz.loopClass_eq_zero_iff`: over the integers every class of degree one is the class of
  a loop, and a loop is null-homologous exactly when its class lies in the commutator subgroup.
* `Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace`,
  `Hurewicz.subsingleton_homology_one_iff_commutator`: vanishing of `H₁`.
* `Hurewicz.subsingleton_tensorProduct_of_isUnit_card`,
  `Hurewicz.subsingleton_homology_one_of_isUnit_card`,
  `Hurewicz.subsingleton_homology_one_rat_of_finite`: if the fundamental group is finite and its
  order is invertible in `R`, then `R ⊗ π₁(X, x)ᵃᵇ` and `H₁(X; R)` vanish; in particular the
  first rational homology of a path-connected space with finite fundamental group is trivial.
-/

universe v u

open CategoryTheory Limits Simplicial TensorProduct

namespace Hurewicz

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]

section PathConnected

variable {A₀ : ModuleCat.{max u v} R} (φ : A₀ ≃ₗ[R] R) [PathConnectedSpace X]

/-- **Hurewicz theorem in degree one**, as a linear equivalence: for a path-connected space
`X`, the abelianised fundamental group tensored with `R` is the first singular homology of `X`
with coefficients in the free `R`-module of rank one `A₀`. -/
noncomputable def hurewiczLinearEquiv (x : X) :
    (R ⊗[ℤ] Additive (Abelianization (FundamentalGroup X x))) ≃ₗ[R]
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max u v} R) 1).obj A₀).obj
        (TopCat.of X) :=
  (hurewiczIso X φ x).toLinearEquiv

/-- The Hurewicz equivalence sends `r ⊗ [p]` to `r` times the homology class of `p`. -/
lemma hurewiczLinearEquiv_tmul (x : X) (r : R) (p : FundamentalGroup X x) :
    hurewiczLinearEquiv φ x (r ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of p)) =
      r • loopClass φ x (Additive.ofMul p) :=
  toHomology_tmul φ x r p

/-- For a path-connected space, the Hurewicz homomorphism `R ⊗ π₁(X, x)ᵃᵇ → H₁(X; A₀)` is
bijective. -/
theorem toHomology_bijective (x : X) : Function.Bijective (toHomology X φ x).hom :=
  (hurewiczLinearEquiv φ x).bijective

end PathConnected

section Int

variable {B₀ : ModuleCat.{u} ℤ} (ψ : B₀ ≃ₗ[ℤ] ℤ) [PathConnectedSpace X]

/-- **Hurewicz theorem in degree one** for integer coefficients: for a path-connected space
`X`, the abelianised fundamental group is the first singular homology group of `X` with
coefficients in the infinite cyclic group `B₀`. -/
noncomputable def hurewiczAddEquiv (x : X) :
    Additive (Abelianization (FundamentalGroup X x)) ≃+
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj B₀).obj
        (TopCat.of X) :=
  (TensorProduct.lid ℤ (Additive (Abelianization (FundamentalGroup X x)))).symm.toAddEquiv.trans
    (hurewiczLinearEquiv ψ x).toAddEquiv

/-- The Hurewicz equivalence sends the class of an element of the fundamental group to its
homology class. -/
lemma hurewiczAddEquiv_apply (x : X) (p : FundamentalGroup X x) :
    hurewiczAddEquiv ψ x (Additive.ofMul (Abelianization.of p)) =
      loopClass ψ x (Additive.ofMul p) := by
  change hurewiczLinearEquiv ψ x ((TensorProduct.lid ℤ _).symm _) = _
  rw [TensorProduct.lid_symm_apply, hurewiczLinearEquiv_tmul]
  exact @one_smul ℤ _ _
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj B₀).obj
      (TopCat.of X)).isModule.toMulAction _

/-- For a path-connected space, every integral homology class of degree one is the class of a
loop. -/
theorem loopClass_surjective (x : X) : Function.Surjective (loopClass ψ x) := by
  intro c
  obtain ⟨a, rfl⟩ := (hurewiczAddEquiv ψ x).surjective c
  induction a using Additive.rec with | ofMul a =>
  obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective a
  exact ⟨Additive.ofMul p, (hurewiczAddEquiv_apply ψ x p).symm⟩

/-- For a path-connected space, two elements of the fundamental group have the same integral
homology class if and only if they have the same image in the abelianised fundamental group. -/
theorem loopClass_eq_iff (x : X) (p q : FundamentalGroup X x) :
    loopClass ψ x (Additive.ofMul p) = loopClass ψ x (Additive.ofMul q) ↔
      Abelianization.of p = Abelianization.of q := by
  rw [← hurewiczAddEquiv_apply, ← hurewiczAddEquiv_apply, (hurewiczAddEquiv ψ x).injective.eq_iff]
  exact Additive.ofMul.injective.eq_iff

/-- For a path-connected space, an element of the fundamental group is null-homologous if and
only if it lies in the commutator subgroup. -/
theorem loopClass_eq_zero_iff (x : X) (p : FundamentalGroup X x) :
    loopClass ψ x (Additive.ofMul p) = 0 ↔ p ∈ commutator (FundamentalGroup X x) := by
  have h := loopClass_eq_iff ψ x p 1
  rw [ofMul_one, map_zero, map_one] at h
  rw [h]
  exact QuotientGroup.eq_one_iff p

end Int


section Vanishing

variable {A₀ : ModuleCat.{max u v} R}

/-- If the abelianised fundamental group of a path-connected space is trivial, then its first
singular homology with coefficients in a free module of rank one over any commutative ring is
trivial. -/
theorem subsingleton_homology_one_of_abelianization (φ : A₀ ≃ₗ[R] R) [PathConnectedSpace X]
    (x : X)
    [Subsingleton (Abelianization (FundamentalGroup X x))] :
    Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max u v} R) 1).obj
      A₀).obj (TopCat.of X)) := by
  have : Subsingleton (Additive (Abelianization (FundamentalGroup X x))) :=
    Additive.ofMul.symm.subsingleton
  exact (hurewiczLinearEquiv φ x).symm.subsingleton

/-- The first singular homology of a simply connected space, with coefficients in a free
module of rank one over any commutative ring, is trivial. -/
theorem subsingleton_homology_one_of_simplyConnectedSpace (φ : A₀ ≃ₗ[R] R)
    [SimplyConnectedSpace X] :
    Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max u v} R) 1).obj
      A₀).obj (TopCat.of X)) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have : Subsingleton (Abelianization (FundamentalGroup X x)) :=
    (QuotientGroup.mk_surjective (s := commutator (FundamentalGroup X x))).subsingleton
  exact subsingleton_homology_one_of_abelianization φ x

/-- For a path-connected space, the first singular homology group with integer coefficients is
trivial if and only if the abelianised fundamental group is trivial. -/
theorem subsingleton_homology_one_iff {B₀ : ModuleCat.{u} ℤ} (ψ : B₀ ≃ₗ[ℤ] ℤ)
    [PathConnectedSpace X] (x : X) :
    Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        B₀).obj (TopCat.of X)) ↔
      Subsingleton (Abelianization (FundamentalGroup X x)) :=
  ((hurewiczAddEquiv ψ x).symm.toEquiv.trans Additive.toMul).subsingleton_congr

/-- For a path-connected space, the first singular homology group with integer coefficients is
trivial if and only if the fundamental group is perfect, that is, equal to its commutator
subgroup. -/
theorem subsingleton_homology_one_iff_commutator {B₀ : ModuleCat.{u} ℤ} (ψ : B₀ ≃ₗ[ℤ] ℤ)
    [PathConnectedSpace X] (x : X) :
    Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        B₀).obj (TopCat.of X)) ↔
      commutator (FundamentalGroup X x) = ⊤ := by
  rw [subsingleton_homology_one_iff ψ x]
  constructor
  · intro h
    exact QuotientGroup.subgroup_eq_top_of_subsingleton _ h
  · intro h
    unfold Abelianization
    rw [h]
    exact QuotientGroup.subsingleton_quotient_top

end Vanishing

/-! ### Spaces with a finite fundamental group -/

section Finite

/-- The tensor product of a commutative ring `R` with a finite abelian group whose order is
invertible in `R` is trivial. -/
theorem subsingleton_tensorProduct_of_isUnit_card (A : Type*) [AddCommGroup A] [Finite A]
    (hR : IsUnit ((Nat.card A : ℕ) : R)) : Subsingleton (R ⊗[ℤ] A) := by
  refine ⟨fun s t => ?_⟩
  have key : ∀ u : R ⊗[ℤ] A, u = 0 := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => rfl
    | tmul r a =>
      obtain ⟨c, hc⟩ := hR.exists_right_inv
      have h1 : r = (Nat.card A : ℤ) • (c * r) := by
        rw [zsmul_eq_mul, Int.cast_natCast, ← mul_assoc, hc, one_mul]
      have h2 : (Nat.card A : ℤ) • a = 0 := by
        rw [natCast_zsmul]
        exact card_nsmul_eq_zero'
      rw [h1, TensorProduct.smul_tmul, h2, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  rw [key s, key t]

variable {A₀ : ModuleCat.{max u v} R}

/-- The first singular homology of a path-connected space whose fundamental group is finite of
order invertible in the coefficient ring is trivial. -/
theorem subsingleton_homology_one_of_isUnit_card (φ : A₀ ≃ₗ[R] R) [PathConnectedSpace X]
    (x : X) [Finite (FundamentalGroup X x)]
    (hR : IsUnit ((Nat.card (FundamentalGroup X x) : ℕ) : R)) :
    Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max u v} R) 1).obj
      A₀).obj (TopCat.of X)) := by
  have hfin : Finite (Abelianization (FundamentalGroup X x)) :=
    Finite.of_surjective _ (QuotientGroup.mk_surjective (s := commutator (FundamentalGroup X x)))
  have hfin' : Finite (Additive (Abelianization (FundamentalGroup X x))) :=
    Finite.of_equiv _ Additive.ofMul
  have hdvd : Nat.card (Additive (Abelianization (FundamentalGroup X x))) ∣
      Nat.card (FundamentalGroup X x) := by
    rw [Nat.card_congr (Additive.ofMul (α := Abelianization (FundamentalGroup X x))).symm]
    exact Subgroup.card_quotient_dvd_card (commutator (FundamentalGroup X x))
  have hR' : IsUnit ((Nat.card (Additive (Abelianization (FundamentalGroup X x))) : ℕ) : R) := by
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, Nat.cast_mul] at hR
    exact isUnit_of_mul_isUnit_left hR
  have := subsingleton_tensorProduct_of_isUnit_card (R := R)
    (Additive (Abelianization (FundamentalGroup X x))) hR'
  exact (hurewiczLinearEquiv φ x).symm.subsingleton

/-- The first rational singular homology of a path-connected space with finite fundamental
group is trivial. -/
theorem subsingleton_homology_one_rat_of_finite {X : Type u} [TopologicalSpace X]
    {A₀ : ModuleCat.{u} ℚ} (φ : A₀ ≃ₗ[ℚ] ℚ) [PathConnectedSpace X] (x : X)
    [Finite (FundamentalGroup X x)] :
    Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℚ) 1).obj
      A₀).obj (TopCat.of X)) := by
  refine subsingleton_homology_one_of_isUnit_card φ x ?_
  exact (Nat.cast_ne_zero.2 Nat.card_pos.ne').isUnit

end Finite

end Hurewicz


end

section

/-!
# First homology of a covering space and the action of the deck transformations

Let `p : E → X` be a quotient covering map for the action of a group `G` on `E` (Mathlib's
`IsQuotientCoveringMap`, or `IsAddQuotientCoveringMap` for an additive group), with `E`
path-connected, and let `e` be a point of `E`.  The covering map identifies the fundamental
group of `E` at `e` with the kernel `N` of the monodromy homomorphism of the fundamental group
of `X` at `p e`.  By the Hurewicz theorem the first singular homology of `E` with coefficients
in a commutative ring `R` is `R ⊗ Nᵃᵇ`, and this file proves that the deck transformation
`y ↦ g • y` acts on it through the conjugation of `N` by an element `γ` of the fundamental
group of `X` whose lift starting at `e` ends at `g • e`.

For `G = ℤ` and a space `X` whose abelianised fundamental group is infinite cyclic this is the
identification of the first homology of the infinite cyclic covering with the abelianised
commutator subgroup, the generating deck transformation acting by conjugation by an element
that maps to a generator.

## Main results

* `Hurewicz.loopClass_map_trans`: the image of the homology class of a loop under a continuous
  map, computed at another base point.
* `Hurewicz.loopClass_smul_of_map_eq`, `Hurewicz.loopClass_vadd_of_map_eq`: a deck
  transformation sends the homology class of `a` to that of `b` when `p(b) = γ⁻¹ * p(a) * γ`.
* `Hurewicz.range_map_eq_ker`, `Hurewicz.rangeEquiv`: the fundamental group of `E` is the kernel
  of the monodromy homomorphism.
* `Hurewicz.coveringHomologyEquiv`: `H₁(E; A₀) ≃ₗ[R] R ⊗[ℤ] Nᵃᵇ`, and
  `Hurewicz.coveringHomologyEquiv_smul`, `Hurewicz.coveringHomologyEquiv_vadd`: the deck
  transformations act by conjugation.
* `Hurewicz.exists_coveringHomologyEquiv_int`: the case of an infinite cyclic covering.

Products in the fundamental group follow Mathlib: `x * y` is the class of the loop `y` followed
by the loop `x`, so that `γ⁻¹ * x * γ` is the class of `γ`, then `x`, then `γ` backwards.
-/

universe v u

open CategoryTheory TensorProduct

namespace Hurewicz

variable {R : Type v} [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {A₀ : ModuleCat.{max u v} R} (φ : A₀ ≃ₗ[R] R)

/-- The map induced by a continuous map `f : X → Y` on first singular homology sends the
homology class of a loop `α` at `x` to the homology class, at any base point `y` joined to
`f x` by a path `Γ`, of the loop that runs along `Γ`, around the image of `α`, and back along
`Γ`. -/
theorem loopClass_map_trans (f : C(X, Y)) {x : X} {y : Y} (Γ : Path y (f x)) (α : Path x x) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max u v} R) 1).obj A₀).map
        (TopCat.ofHom f)).hom
        (loopClass φ x
          (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α)))) =
      loopClass φ y (Additive.ofMul (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (Γ.trans ((α.map f.continuous).trans Γ.symm))))) := by
  rw [loopClass_map]
  have h := loopClass_fundamentalGroupMulEquivOfPath φ Γ.symm
    (Additive.ofMul (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (α.map f.continuous))))
  have h3 : FundamentalGroup.fundamentalGroupMulEquivOfPath Γ.symm
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (α.map f.continuous))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (Γ.symm.symm.trans ((α.map f.continuous).trans Γ.symm))) := rfl
  rw [Path.symm_symm] at h3
  exact h.symm.trans (congrArg (fun q => loopClass φ y (Additive.ofMul q)) h3)


/-- The homomorphism induced by `f` with respect to the trivial identification of base points
is the homomorphism induced by `f`. -/
lemma mapOfEq_rfl (f : C(X, Y)) (x : X) :
    FundamentalGroup.mapOfEq f (rfl : f x = f x) = FundamentalGroup.map f x := by
  ext a
  rw [FundamentalGroup.mapOfEq_apply]
  induction a using Path.Homotopic.Quotient.ind with | mk α =>
  rfl

section Covering

variable {E : Type u} [TopologicalSpace E] {G : Type*} [Group G] [MulAction G E] {p : E → X}
  (hp : IsQuotientCoveringMap p G)

include hp in
/-- For a quotient covering map `p : E → X` by a group `G`, a lift `Γ` from `e` to `g • e` of a
loop `c` at `p e`, and a loop `α` at `e`: the loop that runs along `Γ`, around the translate of
`α` by `g`, and back along `Γ` projects to the loop that runs along `c`, around the image of
`α`, and back along `c`. -/
lemma map_trans_smul_trans (g : G) {e : E} (c : Path (p e) (p e)) (Γ : Path e (g • e))
    (hΓ : ∀ t, p (Γ t) = c t) (α : Path e e) :
    (Γ.trans ((α.map (hp.continuous_const_smul g)).trans Γ.symm)).map hp.continuous =
      c.trans ((α.map hp.continuous).trans c.symm) := by
  ext t
  simp only [Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply]
  split_ifs <;> simp only [hΓ, hp.map_smul]

/-- **Deck transformations act on first homology by conjugation.**  Let `p : E → X` be a
quotient covering map by a group `G`, let `e` be a point of `E` and `g` an element of `G`, and
let `γ` be an element of the fundamental group of `X` at `p e` whose lift starting at `e` ends
at `g • e`.  If `a` and `b` are elements of the fundamental group of `E` at `e` such that the
image of `b` in the fundamental group of `X` is the conjugate `γ⁻¹ * p(a) * γ` of the image of
`a` (the loop `γ`, then `p(a)`, then `γ` backwards), then the map induced on first singular
homology by the translation by `g` sends the homology class of `a` to the homology class of
`b`. -/
theorem loopClass_smul_of_map_eq (g : G) (e : E) (γ : FundamentalGroup X (p e))
    (hγ : hp.fundamentalGroupToMulOpposite ⟨e, rfl⟩ γ = MulOpposite.op g)
    (a b : FundamentalGroup E e)
    (hab : FundamentalGroup.map ⟨p, hp.continuous⟩ e b =
      γ⁻¹ * FundamentalGroup.map ⟨p, hp.continuous⟩ e a * γ) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max u v} R) 1).obj A₀).map
        (TopCat.ofHom ⟨fun y : E => g • y, hp.continuous_const_smul g⟩)).hom
        (loopClass φ e (Additive.ofMul a)) =
      loopClass φ e (Additive.ofMul b) := by
  induction γ using Path.Homotopic.Quotient.ind with | mk c =>
  induction a using Path.Homotopic.Quotient.ind with | mk α =>
  have h1 := hp.fundamentalGroupToMulOpposite_apply_eq_Iff.1 hγ
  have hΓ1 : hp.isCoveringMap.liftPath c e c.source 1 = g • e := h1.symm
  let Γ : Path e (g • e) :=
    ⟨hp.isCoveringMap.liftPath c e c.source, hp.isCoveringMap.liftPath_zero _ _ _, hΓ1⟩
  have hΓ : ∀ t, p (Γ t) = c t := fun t =>
    congrFun (hp.isCoveringMap.liftPath_lifts c e c.source) t
  have hb : b = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (Γ.trans ((α.map (hp.continuous_const_smul g)).trans Γ.symm))) := by
    apply hp.isCoveringMap.injective_path_homotopic_map e e
    change FundamentalGroup.map ⟨p, hp.continuous⟩ e b = _
    rw [hab]
    change _ = Path.Homotopic.Quotient.mk
      ((Γ.trans ((α.map (hp.continuous_const_smul g)).trans Γ.symm)).map hp.continuous)
    rw [map_trans_smul_trans hp g c Γ hΓ α]
    rfl
  rw [hb]
  exact loopClass_map_trans φ ⟨fun y : E => g • y, hp.continuous_const_smul g⟩ Γ α

include hp in
/-- A quotient covering map induces an injective homomorphism of fundamental groups. -/
lemma map_injective (e : E) :
    Function.Injective (FundamentalGroup.map ⟨p, hp.continuous⟩ e) :=
  hp.isCoveringMap.injective_path_homotopic_map e e

/-- The image of the fundamental group of the total space of a quotient covering map is the
kernel of the monodromy homomorphism to the (opposite of the) group of the covering. -/
lemma range_map_eq_ker (e : E) :
    (FundamentalGroup.map ⟨p, hp.continuous⟩ e).range =
      (hp.fundamentalGroupToMulOpposite ⟨e, rfl⟩).ker := by
  rw [hp.ker_fundamentalGroupToMulOpposite, hp.ker_monodromyPerm ⟨e, rfl⟩]
  exact congrArg MonoidHom.range (mapOfEq_rfl ⟨p, hp.continuous⟩ e).symm

/-- The fundamental group of the total space of a quotient covering map, identified with a
subgroup `N` of the fundamental group of the base that equals its image. -/
noncomputable def rangeEquiv (e : E) (N : Subgroup (FundamentalGroup X (p e)))
    (hN : (FundamentalGroup.map ⟨p, hp.continuous⟩ e).range = N) :
    FundamentalGroup E e ≃* N :=
  (MonoidHom.ofInjective (map_injective hp e)).trans (MulEquiv.subgroupCongr hN)

/-- The identification of the fundamental group of the total space with the subgroup `N` of
the fundamental group of the base is induced by the covering map. -/
lemma coe_rangeEquiv (e : E) (N : Subgroup (FundamentalGroup X (p e)))
    (hN : (FundamentalGroup.map ⟨p, hp.continuous⟩ e).range = N) (a : FundamentalGroup E e) :
    (rangeEquiv hp e N hN a : FundamentalGroup X (p e)) =
      FundamentalGroup.map ⟨p, hp.continuous⟩ e a :=
  rfl

section Homology

variable [PathConnectedSpace E]

/-- **First homology of a covering space.**  For a quotient covering map `p : E → X` with
path-connected total space, the first singular homology of `E` with coefficients in a free
`R`-module of rank one is `R ⊗ Nᵃᵇ`, where `N` is the image of the fundamental group of `E` in
the fundamental group of `X` (the kernel of the monodromy homomorphism). -/
noncomputable def coveringHomologyEquiv (e : E) (N : Subgroup (FundamentalGroup X (p e)))
    (hN : (FundamentalGroup.map ⟨p, hp.continuous⟩ e).range = N) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max u v} R) 1).obj A₀).obj
      (TopCat.of E)) ≃ₗ[R] R ⊗[ℤ] Additive (Abelianization N) :=
  (hurewiczLinearEquiv φ e).symm.trans
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R R)
      (MulEquiv.toAdditive (rangeEquiv hp e N hN).abelianizationCongr).toIntLinearEquiv)

/-- The identification of the first homology of a covering space with `R ⊗ Nᵃᵇ` sends the
homology class of an element of the fundamental group to `1 ⊗` the class of its image. -/
lemma coveringHomologyEquiv_loopClass (e : E) (N : Subgroup (FundamentalGroup X (p e)))
    (hN : (FundamentalGroup.map ⟨p, hp.continuous⟩ e).range = N) (a : FundamentalGroup E e) :
    coveringHomologyEquiv φ hp e N hN (loopClass φ e (Additive.ofMul a)) =
      (1 : R) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of (rangeEquiv hp e N hN a)) := by
  have h : loopClass φ e (Additive.ofMul a) =
      hurewiczLinearEquiv φ e ((1 : R) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of a)) := by
    rw [hurewiczLinearEquiv_tmul, one_smul]
  rw [h]
  unfold coveringHomologyEquiv
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

/-- **Deck transformations act on the first homology of a covering space by conjugation.**
Under the identification of the first homology of the total space `E` of a quotient covering
map with `R ⊗ Nᵃᵇ`, the map induced by the translation by `g` is the map induced by the
conjugation `n ↦ γ⁻¹ * n * γ` of `N`, for any `γ` in the fundamental group of the base whose
lift starting at `e` ends at `g • e`. -/
theorem coveringHomologyEquiv_smul (e : E) (N : Subgroup (FundamentalGroup X (p e))) [N.Normal]
    (hN : (FundamentalGroup.map ⟨p, hp.continuous⟩ e).range = N) (g : G)
    (γ : FundamentalGroup X (p e))
    (hγ : hp.fundamentalGroupToMulOpposite ⟨e, rfl⟩ γ = MulOpposite.op g)
    (h : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max u v} R) 1).obj A₀).obj
      (TopCat.of E)) :
    coveringHomologyEquiv φ hp e N hN
        ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max u v} R) 1).obj A₀).map
          (TopCat.ofHom ⟨fun y : E => g • y, hp.continuous_const_smul g⟩)).hom h) =
      LinearMap.baseChange R
        (MonoidHom.toAdditive (Abelianization.map
          (MulAut.conjNormal γ⁻¹ : MulAut N).toMonoidHom)).toIntLinearMap
        (coveringHomologyEquiv φ hp e N hN h) := by
  obtain ⟨t, rfl⟩ := (hurewiczLinearEquiv φ e).surjective h
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r m =>
    induction m using Additive.rec with | ofMul m =>
    have hsurj : ∀ m : Abelianization (FundamentalGroup E e), ∃ a, Abelianization.of a = m :=
      fun m => QuotientGroup.mk_surjective m
    obtain ⟨a, rfl⟩ := hsurj m
    have hr : hurewiczLinearEquiv φ e (r ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of a)) =
        r • loopClass φ e (Additive.ofMul a) := hurewiczLinearEquiv_tmul φ e r a
    rw [hr]
    simp only [map_smul]
    congr 1
    have hab : FundamentalGroup.map ⟨p, hp.continuous⟩ e ((rangeEquiv hp e N hN).symm
        ((MulAut.conjNormal γ⁻¹ : MulAut N) (rangeEquiv hp e N hN a))) =
        γ⁻¹ * FundamentalGroup.map ⟨p, hp.continuous⟩ e a * γ := by
      rw [← coe_rangeEquiv hp e N hN, MulEquiv.apply_symm_apply, MulAut.conjNormal_apply,
        coe_rangeEquiv, inv_inv]
    rw [loopClass_smul_of_map_eq φ hp g e γ hγ a _ hab, coveringHomologyEquiv_loopClass,
      coveringHomologyEquiv_loopClass, LinearMap.baseChange_tmul, MulEquiv.apply_symm_apply]
    rfl

end Homology

end Covering

section AddCovering

variable {E : Type u} [TopologicalSpace E] {G : Type*} [AddGroup G] [AddAction G E] {p : E → X}
  (hp : IsAddQuotientCoveringMap p G)

/-- Additive form of `Hurewicz.loopClass_smul_of_map_eq`: for a quotient covering map by an
additive group `G`, the translation by `g` sends the homology class of `a` to the homology
class of `b` whenever the image of `b` is the conjugate `γ⁻¹ * p(a) * γ` of the image of `a`
by an element `γ` whose lift starting at `e` ends at `g +ᵥ e`. -/
theorem loopClass_vadd_of_map_eq (g : G) (e : E) (γ : FundamentalGroup X (p e))
    (hγ : hp.fundamentalGroupToMulOpposite ⟨e, rfl⟩ γ = MulOpposite.op (Multiplicative.ofAdd g))
    (a b : FundamentalGroup E e)
    (hab : FundamentalGroup.map ⟨p, hp.continuous⟩ e b =
      γ⁻¹ * FundamentalGroup.map ⟨p, hp.continuous⟩ e a * γ) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max u v} R) 1).obj A₀).map
        (TopCat.ofHom ⟨fun y : E => g +ᵥ y, hp.continuous_const_vadd g⟩)).hom
        (loopClass φ e (Additive.ofMul a)) =
      loopClass φ e (Additive.ofMul b) :=
  loopClass_smul_of_map_eq φ hp.toMultiplicative (Multiplicative.ofAdd g) e γ hγ a b hab

/-- Additive form of `Hurewicz.coveringHomologyEquiv_smul`: under the identification of the
first homology of the total space with `R ⊗ Nᵃᵇ`, the translation by `g` acts as the
conjugation `n ↦ γ⁻¹ * n * γ`, for any `γ` whose lift starting at `e` ends at `g +ᵥ e`. -/
theorem coveringHomologyEquiv_vadd [PathConnectedSpace E] (e : E)
    (N : Subgroup (FundamentalGroup X (p e))) [N.Normal]
    (hN : (FundamentalGroup.map ⟨p, hp.continuous⟩ e).range = N) (g : G)
    (γ : FundamentalGroup X (p e))
    (hγ : hp.fundamentalGroupToMulOpposite ⟨e, rfl⟩ γ = MulOpposite.op (Multiplicative.ofAdd g))
    (h : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max u v} R) 1).obj A₀).obj
      (TopCat.of E)) :
    coveringHomologyEquiv φ hp.toMultiplicative e N hN
        ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max u v} R) 1).obj A₀).map
          (TopCat.ofHom ⟨fun y : E => g +ᵥ y, hp.continuous_const_vadd g⟩)).hom h) =
      LinearMap.baseChange R
        (MonoidHom.toAdditive (Abelianization.map
          (MulAut.conjNormal γ⁻¹ : MulAut N).toMonoidHom)).toIntLinearMap
        (coveringHomologyEquiv φ hp.toMultiplicative e N hN h) :=
  coveringHomologyEquiv_smul φ hp.toMultiplicative e N hN (Multiplicative.ofAdd g) γ hγ h

end AddCovering

section Int

/-- Two surjective homomorphisms from a group onto the infinite cyclic group, one of which has
the commutator subgroup as its kernel, agree up to the sign of the generator. -/
lemma eq_or_eq_inv_of_surjective_int {P : Type*} [Group P] (ψ m : P →* Multiplicative ℤ)
    (hψ : Function.Surjective ψ) (hm : Function.Surjective m) (hker : ψ.ker = commutator P) :
    (∀ x, m x = ψ x) ∨ (∀ x, m x = (ψ x)⁻¹) := by
  have hle : ψ.ker ≤ m.ker := hker ▸ Abelianization.commutator_subset_ker m
  obtain ⟨t, ht⟩ := hψ (Multiplicative.ofAdd 1)
  have key : ∀ x, m x = m t ^ (Multiplicative.toAdd (ψ x)) := by
    intro x
    have hx : x * (t ^ (Multiplicative.toAdd (ψ x)))⁻¹ ∈ ψ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, ht]
      have : (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd (ψ x)) = ψ x := by
        rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
        rfl
      rw [this, mul_inv_cancel]
    have hx' := hle hx
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, mul_inv_eq_one] at hx'
    exact hx'
  obtain ⟨y, hy⟩ := hm (Multiplicative.ofAdd 1)
  have h1 : Multiplicative.toAdd (m t) * Multiplicative.toAdd (ψ y) = 1 := by
    have := congrArg Multiplicative.toAdd ((key y).symm.trans hy)
    rw [toAdd_zpow, smul_eq_mul, mul_comm] at this
    exact this
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with h | h
  · left
    intro x
    rw [key x]
    have : m t = Multiplicative.ofAdd 1 := congrArg Multiplicative.ofAdd h
    rw [this, ← ofAdd_zsmul, smul_eq_mul, mul_one]
    rfl
  · right
    intro x
    rw [key x]
    have : m t = Multiplicative.ofAdd (-1) := congrArg Multiplicative.ofAdd h
    rw [this, ← ofAdd_zsmul, smul_eq_mul, mul_neg, mul_one, ofAdd_neg]
    rfl

variable {E : Type u} [TopologicalSpace E] [AddAction ℤ E] {p : E → X}
  (hp : IsAddQuotientCoveringMap p ℤ)

/-- The monodromy character of an infinite cyclic covering: an element of the fundamental
group of the base whose lift starting at `e` ends at `k +ᵥ e` is sent to `k`. -/
noncomputable def monodromyInt (e : E) : FundamentalGroup X (p e) →* Multiplicative ℤ :=
  (MulOpposite.opMulEquiv (M := Multiplicative ℤ)).symm.toMonoidHom.comp
    (hp.fundamentalGroupToMulOpposite ⟨e, rfl⟩)

/-- The value of the monodromy character in terms of Mathlib's monodromy homomorphism. -/
lemma monodromyInt_eq_iff (e : E) (γ : FundamentalGroup X (p e)) (k : ℤ) :
    monodromyInt hp e γ = Multiplicative.ofAdd k ↔
      hp.fundamentalGroupToMulOpposite ⟨e, rfl⟩ γ = MulOpposite.op (Multiplicative.ofAdd k) := by
  constructor
  · intro h
    exact MulOpposite.unop_injective h
  · intro h
    exact congrArg MulOpposite.unop h

/-- The monodromy character of an infinite cyclic covering with path-connected total space is
surjective. -/
lemma monodromyInt_surjective [PathConnectedSpace E] (e : E) :
    Function.Surjective (monodromyInt hp e) := by
  intro k
  obtain ⟨γ, hγ⟩ := hp.fundamentalGroupToMulOpposite_surjective ⟨e, rfl⟩ (MulOpposite.op k)
  exact ⟨γ, congrArg MulOpposite.unop hγ⟩

/-- The kernel of the monodromy character is the image of the fundamental group of the total
space. -/
lemma ker_monodromyInt (e : E) :
    (monodromyInt hp e).ker = (FundamentalGroup.map ⟨p, hp.continuous⟩ e).range := by
  rw [range_map_eq_ker hp.toMultiplicative e]
  ext γ
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  constructor
  · intro h
    exact MulOpposite.unop_injective h
  · intro h
    exact congrArg MulOpposite.unop h

include φ in
/-- **First homology of an infinite cyclic covering.**  Let `p : E → X` be a quotient covering
map by the group of integers with path-connected total space, let `e` be a point of `E`, and
let `ψ` be a surjective homomorphism from the fundamental group of `X` at `p e` onto the
infinite cyclic group whose kernel is the commutator subgroup.  Then the first singular
homology of `E` with coefficients in a free `R`-module of rank one is `R ⊗ (ker ψ)ᵃᵇ`, in such a
way that the map induced by the generating deck transformation `y ↦ 1 +ᵥ y` is the map induced
by the conjugation `n ↦ γ * n * γ⁻¹` of `ker ψ`, for an element `γ` with `ψ γ = ±1`. -/
theorem exists_coveringHomologyEquiv_int [PathConnectedSpace E] (e : E)
    (ψ : FundamentalGroup X (p e) →* Multiplicative ℤ) (hψ : Function.Surjective ψ)
    (hker : ψ.ker = commutator (FundamentalGroup X (p e))) :
    ∃ (Ψ : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max u v} R) 1).obj A₀).obj
        (TopCat.of E)) ≃ₗ[R] R ⊗[ℤ] Additive (Abelianization ψ.ker))
      (γ : FundamentalGroup X (p e)),
      (ψ γ = Multiplicative.ofAdd 1 ∨ ψ γ = Multiplicative.ofAdd (-1)) ∧
      ∀ h, Ψ ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max u v} R) 1).obj
          A₀).map (TopCat.ofHom ⟨fun y : E => (1 : ℤ) +ᵥ y, hp.continuous_const_vadd 1⟩)).hom h) =
        LinearMap.baseChange R
          (MonoidHom.toAdditive (Abelianization.map
            (MulAut.conjNormal γ : MulAut ψ.ker).toMonoidHom)).toIntLinearMap (Ψ h) := by
  have hm := eq_or_eq_inv_of_surjective_int ψ (monodromyInt hp e) hψ
    (monodromyInt_surjective hp e) hker
  have hN : (FundamentalGroup.map ⟨p, hp.continuous⟩ e).range = ψ.ker := by
    rw [← ker_monodromyInt hp e]
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    rcases hm with h | h
    · rw [h x]
    · rw [h x, inv_eq_one]
  obtain ⟨γ₀, hγ₀⟩ := monodromyInt_surjective hp e (Multiplicative.ofAdd 1)
  refine ⟨coveringHomologyEquiv φ hp.toMultiplicative e ψ.ker hN, γ₀⁻¹, ?_, ?_⟩
  · rcases hm with h | h
    · right
      rw [map_inv, ← h γ₀, hγ₀]
      rfl
    · left
      rw [map_inv, ← h γ₀, hγ₀]
  · intro h
    have := coveringHomologyEquiv_vadd φ hp e ψ.ker hN 1 γ₀
      ((monodromyInt_eq_iff hp e γ₀ 1).1 hγ₀) h
    rw [this]

end Int

end Hurewicz


end

section

/-!
# First homology of spaces with a known fundamental group

Consequences of the Hurewicz theorem in degree one for Mathlib's singular homology
`H₁(X; A₀) = ((AlgebraicTopology.singularHomologyFunctor (ModuleCat R) 1).obj A₀).obj
(TopCat.of X)`, where `A₀` is a free `R`-module of rank one given with `φ : A₀ ≃ₗ[R] R`.

* `Hurewicz.homologyOneEquivOfMulEquiv`: if the fundamental group of a path-connected space
  is isomorphic to a commutative group `M`, then `H₁(X; A₀) ≃ₗ[R] R ⊗[ℤ] M`.
* `Hurewicz.homologyOneEquivOfMulEquivInt`: if it is infinite cyclic, `H₁(X; A₀) ≃ₗ[R] R`.
* `Hurewicz.circleHomologyOneEquiv`, `Hurewicz.addCircleHomologyOneEquiv`: the first homology
  of the circle is free of rank one, the class of a loop corresponding to its winding number.
* `Hurewicz.subsingleton_homology_one_sphere`: the first homology of the sphere `S^n`,
  `n ≥ 2`, is trivial.

For integer coefficients, `Canon.Lemmas.SingularHomology.HurewiczCircle` gives the
corresponding equivalences `H₁(X; ℤ) ≃ₗ[ℤ] Additive G` and the values for the torus; the
present file works over any commutative ring `R` and records the images of the classes of
loops.
-/

universe v u

open CategoryTheory Limits Simplicial TensorProduct

namespace Hurewicz

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]

section Commutative

variable {A₀ : ModuleCat.{max u v} R} (φ : A₀ ≃ₗ[R] R) [PathConnectedSpace X]

/-- The first singular homology of a path-connected space whose fundamental group is
isomorphic to the commutative group `M` (written additively): it is `R ⊗ M`. -/
noncomputable def homologyOneEquivOfMulEquiv (x : X) {M : Type*} [AddCommGroup M]
    (e : FundamentalGroup X x ≃* Multiplicative M) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max u v} R) 1).obj A₀).obj
      (TopCat.of X)) ≃ₗ[R] R ⊗[ℤ] M :=
  (hurewiczLinearEquiv φ x).symm.trans
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R R)
      (MulEquiv.toAdditiveLeft
        (e.abelianizationCongr.trans Abelianization.equivOfComm.symm)).toIntLinearEquiv)

/-- The identification of the first homology with `R ⊗ M` sends the homology class of an
element of the fundamental group to `1 ⊗ m`, where `m` is the corresponding element of `M`. -/
lemma homologyOneEquivOfMulEquiv_loopClass (x : X) {M : Type*} [AddCommGroup M]
    (e : FundamentalGroup X x ≃* Multiplicative M) (p : FundamentalGroup X x) :
    homologyOneEquivOfMulEquiv φ x e (loopClass φ x (Additive.ofMul p)) =
      (1 : R) ⊗ₜ[ℤ] (e p).toAdd := by
  have h : loopClass φ x (Additive.ofMul p) =
      hurewiczLinearEquiv φ x ((1 : R) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of p)) := by
    rw [hurewiczLinearEquiv_tmul, one_smul]
  rw [h]
  unfold homologyOneEquivOfMulEquiv
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

/-- The first singular homology of a path-connected space with infinite cyclic fundamental
group is free of rank one. -/
noncomputable def homologyOneEquivOfMulEquivInt (x : X)
    (e : FundamentalGroup X x ≃* Multiplicative ℤ) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max u v} R) 1).obj A₀).obj
      (TopCat.of X)) ≃ₗ[R] R :=
  (homologyOneEquivOfMulEquiv φ x e).trans (TensorProduct.AlgebraTensorModule.rid ℤ R R)

/-- The identification of the first homology with `R`, for an infinite cyclic fundamental
group, sends the homology class of an element of the fundamental group to the corresponding
integer. -/
lemma homologyOneEquivOfMulEquivInt_loopClass (x : X)
    (e : FundamentalGroup X x ≃* Multiplicative ℤ) (p : FundamentalGroup X x) :
    homologyOneEquivOfMulEquivInt φ x e (loopClass φ x (Additive.ofMul p)) =
      (((e p).toAdd : ℤ) : R) := by
  unfold homologyOneEquivOfMulEquivInt
  rw [LinearEquiv.trans_apply, homologyOneEquivOfMulEquiv_loopClass,
    TensorProduct.AlgebraTensorModule.rid_tmul, zsmul_one]

end Commutative

section Circle

variable {A₀ : ModuleCat.{v} R} (φ : A₀ ≃ₗ[R] R)

/-- The first singular homology of the circle with coefficients in a free module of rank one
over `R` is free of rank one. -/
noncomputable def circleHomologyOneEquiv :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{v} R) 1).obj A₀).obj
      (TopCat.of Circle)) ≃ₗ[R] R :=
  homologyOneEquivOfMulEquivInt φ (1 : Circle) (Circle.fundamentalGroupEquiv 1)

/-- The identification of the first homology of the circle with `R` sends the homology class
of an element of the fundamental group, at any base point, to its winding number. -/
lemma circleHomologyOneEquiv_loopClass (z : Circle) (p : FundamentalGroup Circle z) :
    circleHomologyOneEquiv φ (loopClass φ z (Additive.ofMul p)) =
      (((Circle.fundamentalGroupEquiv z p).toAdd : ℤ) : R) := by
  obtain ⟨q⟩ := PathConnectedSpace.joined z (1 : Circle)
  have h := loopClass_fundamentalGroupMulEquivOfPath φ q (Additive.ofMul p)
  rw [← h]
  unfold circleHomologyOneEquiv
  rw [homologyOneEquivOfMulEquivInt_loopClass]
  exact congrArg (fun m : Multiplicative ℤ => ((m.toAdd : ℤ) : R))
    (Circle.fundamentalGroupEquiv_mulEquivOfPath q p)

/-- The homology class of the loop that runs `k` times counterclockwise around the circle
corresponds to `k`. -/
lemma circleHomologyOneEquiv_loop (a : ℝ) (k : ℤ) :
    circleHomologyOneEquiv φ (loopClass φ (Circle.exp a) (Additive.ofMul
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop a k))))) = (k : R) := by
  rw [circleHomologyOneEquiv_loopClass, Circle.fundamentalGroupEquiv_loop]
  rfl

end Circle

section AddCircle

variable {A₀ : ModuleCat.{v} R} (φ : A₀ ≃ₗ[R] R) (p : ℝ) [Fact (0 < p)]

/-- The first singular homology of the additive circle `ℝ / ℤ p` with coefficients in a free
module of rank one over `R` is free of rank one. -/
noncomputable def addCircleHomologyOneEquiv :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{v} R) 1).obj A₀).obj
      (TopCat.of (AddCircle p))) ≃ₗ[R] R :=
  homologyOneEquivOfMulEquivInt φ (0 : AddCircle p) (AddCircle.fundamentalGroupEquiv p 0)

/-- The identification of the first homology of the additive circle with `R` sends the
homology class of an element of the fundamental group, at any base point, to its winding
number. -/
lemma addCircleHomologyOneEquiv_loopClass (x : AddCircle p)
    (g : FundamentalGroup (AddCircle p) x) :
    addCircleHomologyOneEquiv φ p (loopClass φ x (Additive.ofMul g)) =
      (((AddCircle.fundamentalGroupEquiv p x g).toAdd : ℤ) : R) := by
  obtain ⟨q⟩ := PathConnectedSpace.joined x (0 : AddCircle p)
  have h := loopClass_fundamentalGroupMulEquivOfPath φ q (Additive.ofMul g)
  rw [← h]
  unfold addCircleHomologyOneEquiv
  rw [homologyOneEquivOfMulEquivInt_loopClass]
  exact congrArg (fun m : Multiplicative ℤ => ((m.toAdd : ℤ) : R))
    (AddCircle.fundamentalGroupEquiv_mulEquivOfPath p q g)

/-- The homology class of the loop that runs `k` times around the additive circle corresponds
to `k`. -/
lemma addCircleHomologyOneEquiv_loop (a : ℝ) (k : ℤ) :
    addCircleHomologyOneEquiv φ p (loopClass φ (a : AddCircle p) (Additive.ofMul
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (AddCircle.loop p a k))))) =
      (k : R) := by
  rw [addCircleHomologyOneEquiv_loopClass, AddCircle.fundamentalGroupEquiv_loop]
  rfl

end AddCircle

section Sphere

/-- The first singular homology of the unit sphere `S^n` in Euclidean space, `n ≥ 2`, with
coefficients in a free module of rank one over any commutative ring, is trivial. -/
theorem subsingleton_homology_one_sphere {A₀ : ModuleCat.{v} R} (φ : A₀ ≃ₗ[R] R) {n : ℕ}
    (hn : 2 ≤ n) :
    Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{v} R) 1).obj A₀).obj
      (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))) := by
  have := EuclideanSpace.simplyConnectedSpace_sphere hn
  exact subsingleton_homology_one_of_simplyConnectedSpace φ

end Sphere

end Hurewicz


end
