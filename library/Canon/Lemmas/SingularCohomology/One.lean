import Canon.AlgebraicTopology.SingularCohomology
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.SingularCohomology.Basic
import Canon.Lemmas.SingularCohomology.Values

/-!
# Singular cohomology in degree one

The singular `1`-cocycles and `1`-coboundaries of `AlgebraicTopology.singularCohomologyB` are the
submodules `SingularCochain.oneCocyclesSubmodule` and `SingularCochain.oneCoboundariesSubmodule`
of the cochain-level study of degree one, so that its results apply to `H^1(X; A)`.

* `AlgebraicTopology.singularCohomologyOneEquivHom R X A x`: for a path-connected space `X`,
  `H^1(X; A) ≃ₗ[R] (Additive (FundamentalGroup X x) →+ A)`, the class of a cocycle `φ` going to
  the homomorphism whose value on the class of a loop is `φ` of the simplex of the loop.
* `AlgebraicTopology.singularCohomologyOneCircle R A`: `H^1(S^1; A) ≃ₗ[R] A`, evaluation on the
  loop that runs once counterclockwise around the circle.
* `AlgebraicTopology.subsingleton_singularCohomology_one`: `H^1(X; A) = 0` for a simply
  connected space.
* `AlgebraicTopology.singularCohomologyOneEquivHom_map`: the identification is natural, the
  pull-back along `f` being composition with the map induced by `f` on fundamental groups.
* `AlgebraicTopology.singularCohomologyOneCircle_map_zpow`: the power map `z ↦ z ^ n` of the
  circle acts on `H^1(S¹; A) = A` as multiplication by `n`.
* `AlgebraicTopology.singularCohomologyOneProdEquiv`: `H^1(X × Y; A)` is the product of
  `H^1(X; A)` and `H^1(Y; A)` for path-connected `X` and `Y`, through
  `(a, b) ↦ pr₁^* a + pr₂^* b`; hence the first cohomology of the torus and of the 3-torus.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] (X : Type u) [TopologicalSpace X]
  (A : Type v) [AddCommGroup A] [Module R A]

/-- The singular `1`-cocycles are the cochains `φ` with `φ (d₁ s) = φ (d₂ s) + φ (d₀ s)` for
every singular `2`-simplex `s`. -/
theorem singularCocycles_one_eq :
    singularCocyclesB R X A 1 = SingularCochain.oneCocyclesSubmodule R X A := by
  ext φ
  rw [singularCocyclesB, LinearMap.mem_ker, SingularCochain.mem_oneCocyclesSubmodule,
    SingularCochain.mem_oneCocycles, funext_iff]
  refine forall_congr' fun s => ?_
  simp [singularCoboundary, Fin.sum_univ_three, sub_eq_add_neg]

/-- The singular `1`-coboundaries are the cochains `e ↦ ψ (d₀ e) - ψ (d₁ e)` for a function `ψ`
on the singular `0`-simplices. -/
theorem singularCoboundaries_one_eq :
    singularCoboundariesB R X A 1 = SingularCochain.oneCoboundariesSubmodule R X A := by
  ext φ
  rw [singularCoboundariesB, LinearMap.mem_range, SingularCochain.mem_oneCoboundariesSubmodule,
    SingularCochain.mem_oneCoboundaries]
  refine exists_congr fun ψ => ?_
  rw [funext_iff]
  refine forall_congr' fun e => ?_
  simp [singularCoboundary, Fin.sum_univ_two, sub_eq_add_neg, eq_comm]

/-- The first singular cohomology of a path-connected space `X` with coefficients in `A` is the
module of homomorphisms from the fundamental group of `X` to `A`. -/
noncomputable def singularCohomologyOneEquivHom [PathConnectedSpace X] (x : X) :
    singularCohomologyB R X A 1 ≃ₗ[R] (Additive (FundamentalGroup X x) →+ A) :=
  SingularCochain.firstCohomologyLinearEquivHomOfEq R A x _ _
    (singularCocycles_one_eq R X A) (singularCoboundaries_one_eq R X A)

variable {R X A} in
/-- The homomorphism attached to the class of a `1`-cocycle `φ` sends the class of a loop `γ`
to the value of `φ` on the singular simplex of `γ`. -/
theorem singularCohomologyOneEquivHom_mk [PathConnectedSpace X] (x : X)
    (φ : singularCocyclesB R X A 1) (γ : Path x x) :
    singularCohomologyOneEquivHom R X A x (Submodule.Quotient.mk φ)
        (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
      (φ : singularCochain X A 1) (SingularSimplex.ofPath γ) :=
  rfl

/-- The first singular cohomology of the circle with coefficients in `A` is `A`. -/
noncomputable def singularCohomologyOneCircle :
    singularCohomologyB R Circle A 1 ≃ₗ[R] A :=
  SingularCochain.circleFirstCohomologyLinearEquiv R _ _
    (singularCocycles_one_eq R Circle A) (singularCoboundaries_one_eq R Circle A)

variable {R A} in
/-- The element of `A` attached to the class of a `1`-cocycle `φ` of the circle is the value of
`φ` on the loop that runs once counterclockwise around the circle. -/
theorem singularCohomologyOneCircle_mk (φ : singularCocyclesB R Circle A 1) :
    singularCohomologyOneCircle R A (Submodule.Quotient.mk φ) =
      (φ : singularCochain Circle A 1) (SingularSimplex.ofPath (Circle.loop 0 1)) :=
  SingularCochain.circleFirstCohomologyLinearEquiv_mk R _ _
    (singularCocycles_one_eq R Circle A) (singularCoboundaries_one_eq R Circle A) φ

/-- The first singular cohomology of a simply connected space vanishes. -/
theorem subsingleton_singularCohomology_one [SimplyConnectedSpace X] :
    Subsingleton (singularCohomologyB R X A 1) :=
  SingularCochain.subsingleton_firstCohomology_of_simplyConnected R _ _
    (singularCocycles_one_eq R X A) (singularCoboundaries_one_eq R X A)

end AlgebraicTopology

namespace SingularSimplex

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The image of the simplex of a path under a continuous map is the simplex of the image
path. -/
theorem toSSet_map_ofPath (f : C(X, Y)) {a b : X} (γ : Path a b) :
    (TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋1⦌) (ofPath γ) = ofPath (γ.map f.continuous) := by
  refine ext_toMap fun z => ?_
  change f (toMap (ofPath γ) z) = _
  rw [toMap_ofPath, toMap_ofPath]
  rfl

end SingularSimplex

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] (X : Type u) [TopologicalSpace X]
  (A : Type v) [AddCommGroup A] [Module R A]

variable {X} in
/-- **Naturality.**  Under the identification of first cohomology with homomorphisms out of the
fundamental group, the pull-back along a continuous map `f` is composition with the homomorphism
that `f` induces on fundamental groups. -/
theorem singularCohomologyOneEquivHom_map {Y : Type u} [TopologicalSpace Y] [PathConnectedSpace X]
    [PathConnectedSpace Y] (f : C(X, Y)) (x : X) (c : singularCohomologyB R Y A 1) :
    singularCohomologyOneEquivHom R X A x (singularCohomologyB.map R A 1 f c) =
      (singularCohomologyOneEquivHom R Y A (f x) c).comp
        (MonoidHom.toAdditive (FundamentalGroup.map f x)) := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
  refine AddMonoidHom.ext fun p => ?_
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep (FundamentalGroup.toPath p.toMul)
  have hp : p = Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := by
    change p = Additive.ofMul (FundamentalGroup.fromPath (Quotient.mk _ γ))
    rw [hγ]
    rfl
  have hmap : MonoidHom.toAdditive (FundamentalGroup.map f x) p =
      Additive.ofMul (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (γ.map f.continuous))) := by
    rw [hp]
    rfl
  rw [AddMonoidHom.comp_apply, hmap, singularCohomologyOneEquivHom_mk, hp,
    singularCohomologyB.map_mk, singularCohomologyOneEquivHom_mk, ← SingularSimplex.toSSet_map_ofPath]
  rfl

/-- The isomorphism of the first cohomology of the circle with `A`, in terms of the fundamental
group: a class goes to the value of its homomorphism on the generator of winding number one. -/
theorem singularCohomologyOneCircle_apply (c : singularCohomologyB R Circle A 1) :
    singularCohomologyOneCircle R A c =
      singularCohomologyOneEquivHom R Circle A (Circle.exp 0) c
        (Additive.ofMul ((Circle.fundamentalGroupEquiv (Circle.exp 0)).symm
          (Multiplicative.ofAdd 1))) :=
  rfl

/-- The value of the homomorphism of a class on the loop class of winding number `k` does not
depend on the way the base point is written. -/
theorem singularCohomologyOneEquivHom_circle_congr (c : singularCohomologyB R Circle A 1)
    {z w : Circle} (h : z = w) (k : ℤ) :
    singularCohomologyOneEquivHom R Circle A z c
        (Additive.ofMul ((Circle.fundamentalGroupEquiv z).symm (Multiplicative.ofAdd k))) =
      singularCohomologyOneEquivHom R Circle A w c
        (Additive.ofMul ((Circle.fundamentalGroupEquiv w).symm (Multiplicative.ofAdd k))) := by
  subst h
  rfl

/-- **The power maps of the circle in first cohomology.**  The pull-back along `z ↦ z ^ n` acts
on the first cohomology of the circle, identified with `A`, as multiplication by `n`. -/
theorem singularCohomologyOneCircle_map_zpow (n : ℤ) (c : singularCohomologyB R Circle A 1) :
    singularCohomologyOneCircle R A (singularCohomologyB.map R A 1 (Circle.zpowMap n) c) =
      n • singularCohomologyOneCircle R A c := by
  have hbase : Circle.zpowMap n (Circle.exp 0) = Circle.exp 0 := by
    change Circle.exp 0 ^ n = Circle.exp 0
    rw [Circle.exp_zero, one_zpow]
  have hgen : FundamentalGroup.map (Circle.zpowMap n) (Circle.exp 0)
      ((Circle.fundamentalGroupEquiv (Circle.exp 0)).symm (Multiplicative.ofAdd 1)) =
      (Circle.fundamentalGroupEquiv (Circle.zpowMap n (Circle.exp 0))).symm
        (Multiplicative.ofAdd n) := by
    rw [MulEquiv.eq_symm_apply]
    have h := Circle.fundamentalGroupEquiv_map_zpow n (Circle.exp 0)
      ((Circle.fundamentalGroupEquiv (Circle.exp 0)).symm (Multiplicative.ofAdd 1))
    rw [MulEquiv.apply_symm_apply] at h
    refine h.trans ?_
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
  have hpow : (Circle.fundamentalGroupEquiv (Circle.exp 0)).symm (Multiplicative.ofAdd n) =
      ((Circle.fundamentalGroupEquiv (Circle.exp 0)).symm (Multiplicative.ofAdd 1)) ^ n := by
    rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  rw [singularCohomologyOneCircle_apply, singularCohomologyOneCircle_apply,
    singularCohomologyOneEquivHom_map, AddMonoidHom.comp_apply]
  change singularCohomologyOneEquivHom R Circle A (Circle.zpowMap n (Circle.exp 0)) c
    (Additive.ofMul (FundamentalGroup.map (Circle.zpowMap n) (Circle.exp 0)
      ((Circle.fundamentalGroupEquiv (Circle.exp 0)).symm (Multiplicative.ofAdd 1)))) = _
  rw [hgen, singularCohomologyOneEquivHom_circle_congr R A c hbase n, hpow, ofMul_zpow, map_zsmul]

/-- The first singular cohomology of the sphere `S^n`, `n ≥ 2`, vanishes. -/
theorem subsingleton_singularCohomology_one_sphere {n : ℕ} (hn : 2 ≤ n) :
    Subsingleton
      (singularCohomologyB R (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) A 1) :=
  have := EuclideanSpace.simplyConnectedSpace_sphere hn
  subsingleton_singularCohomology_one R _ A

section Product

variable {X} {Y : Type u} [TopologicalSpace Y]

/-- The map `(a, b) ↦ pr₁^* a + pr₂^* b` from the first cohomologies of two spaces to the first
cohomology of their product. -/
noncomputable def singularCohomologyOneProdMap :
    (singularCohomologyB R X A 1 × singularCohomologyB R Y A 1) →ₗ[R]
      singularCohomologyB R (X × Y) A 1 :=
  (singularCohomologyB.map R A 1 (ContinuousMap.fst : C(X × Y, X))).coprod
    (singularCohomologyB.map R A 1 (ContinuousMap.snd : C(X × Y, Y)))

/-- The homomorphism out of the fundamental group of a product that belongs to
`pr₁^* a + pr₂^* b` is the sum of the homomorphisms of `a` and `b` on the two components of a
loop class. -/
theorem singularCohomologyOneEquivHom_prodMap [PathConnectedSpace X] [PathConnectedSpace Y]
    (x : X) (y : Y) (a : singularCohomologyB R X A 1) (b : singularCohomologyB R Y A 1)
    (α : FundamentalGroup (X × Y) (x, y)) :
    singularCohomologyOneEquivHom R (X × Y) A (x, y) (singularCohomologyOneProdMap R A (a, b))
        (Additive.ofMul α) =
      singularCohomologyOneEquivHom R X A x a
          (Additive.ofMul (FundamentalGroup.prodMulEquiv x y α).1) +
        singularCohomologyOneEquivHom R Y A y b
          (Additive.ofMul (FundamentalGroup.prodMulEquiv x y α).2) := by
  rw [singularCohomologyOneProdMap, LinearMap.coprod_apply, map_add, AddMonoidHom.add_apply,
    singularCohomologyOneEquivHom_map, singularCohomologyOneEquivHom_map]
  rfl

/-- The map `(a, b) ↦ pr₁^* a + pr₂^* b` is bijective for path-connected spaces. -/
theorem singularCohomologyOneProdMap_bijective [PathConnectedSpace X] [PathConnectedSpace Y] :
    Function.Bijective (singularCohomologyOneProdMap R A (X := X) (Y := Y)) := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨a, b⟩ hab
    have key : ∀ α : FundamentalGroup (X × Y) (x, y),
        singularCohomologyOneEquivHom R X A x a
            (Additive.ofMul (FundamentalGroup.prodMulEquiv x y α).1) +
          singularCohomologyOneEquivHom R Y A y b
            (Additive.ofMul (FundamentalGroup.prodMulEquiv x y α).2) = 0 := by
      intro α
      rw [← singularCohomologyOneEquivHom_prodMap, hab, map_zero]
      rfl
    have ha : a = 0 := by
      rw [← LinearEquiv.map_eq_zero_iff (singularCohomologyOneEquivHom R X A x)]
      refine AddMonoidHom.ext fun p => ?_
      have h := key ((FundamentalGroup.prodMulEquiv x y).symm (p.toMul, 1))
      rw [MulEquiv.apply_symm_apply] at h
      change singularCohomologyOneEquivHom R X A x a p +
        singularCohomologyOneEquivHom R Y A y b 0 = 0 at h
      rw [map_zero, add_zero] at h
      exact h
    have hb : b = 0 := by
      rw [← LinearEquiv.map_eq_zero_iff (singularCohomologyOneEquivHom R Y A y)]
      refine AddMonoidHom.ext fun p => ?_
      have h := key ((FundamentalGroup.prodMulEquiv x y).symm (1, p.toMul))
      rw [MulEquiv.apply_symm_apply] at h
      change singularCohomologyOneEquivHom R X A x a 0 +
        singularCohomologyOneEquivHom R Y A y b p = 0 at h
      rw [map_zero, zero_add] at h
      exact h
    rw [ha, hb]
    rfl
  · intro c
    refine ⟨((singularCohomologyOneEquivHom R X A x).symm
        ((singularCohomologyOneEquivHom R (X × Y) A (x, y) c).comp
          (MonoidHom.toAdditive ((FundamentalGroup.prodMulEquiv x y).symm.toMonoidHom.comp
            (MonoidHom.inl _ _)))),
      (singularCohomologyOneEquivHom R Y A y).symm
        ((singularCohomologyOneEquivHom R (X × Y) A (x, y) c).comp
          (MonoidHom.toAdditive ((FundamentalGroup.prodMulEquiv x y).symm.toMonoidHom.comp
            (MonoidHom.inr _ _))))), ?_⟩
    apply (singularCohomologyOneEquivHom R (X × Y) A (x, y)).injective
    refine AddMonoidHom.ext fun p => ?_
    obtain ⟨α, rfl⟩ : ∃ α : FundamentalGroup (X × Y) (x, y), Additive.ofMul α = p :=
      ⟨p.toMul, rfl⟩
    rw [singularCohomologyOneEquivHom_prodMap, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
    change singularCohomologyOneEquivHom R (X × Y) A (x, y) c
        (Additive.ofMul ((FundamentalGroup.prodMulEquiv x y).symm
          ((FundamentalGroup.prodMulEquiv x y α).1, 1))) +
      singularCohomologyOneEquivHom R (X × Y) A (x, y) c
        (Additive.ofMul ((FundamentalGroup.prodMulEquiv x y).symm
          (1, (FundamentalGroup.prodMulEquiv x y α).2))) = _
    rw [← map_add, ← ofMul_mul, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul, Prod.mk.eta,
      MulEquiv.symm_apply_apply]

/-- **First cohomology of a product.**  For path-connected spaces `X` and `Y` the first
cohomology of `X × Y` is the product of the first cohomologies of `X` and of `Y`, through
`(a, b) ↦ pr₁^* a + pr₂^* b`. -/
noncomputable def singularCohomologyOneProdEquiv [PathConnectedSpace X] [PathConnectedSpace Y] :
    (singularCohomologyB R X A 1 × singularCohomologyB R Y A 1) ≃ₗ[R]
      singularCohomologyB R (X × Y) A 1 :=
  LinearEquiv.ofBijective (singularCohomologyOneProdMap R A)
    (singularCohomologyOneProdMap_bijective R A)

end Product

/-- The first cohomology of the torus `S¹ × S¹` with coefficients in `A` is `A × A`. -/
noncomputable def singularCohomologyOneTorusEquiv :
    singularCohomologyB R (Circle × Circle) A 1 ≃ₗ[R] A × A :=
  (singularCohomologyOneProdEquiv R A).symm.trans
    ((singularCohomologyOneCircle R A).prodCongr (singularCohomologyOneCircle R A))

/-- The first cohomology of the 3-torus `(S¹ × S¹) × S¹` with coefficients in `A` is
`(A × A) × A`. -/
noncomputable def singularCohomologyOneTorusThreeEquiv :
    singularCohomologyB R ((Circle × Circle) × Circle) A 1 ≃ₗ[R] (A × A) × A :=
  (singularCohomologyOneProdEquiv R A).symm.trans
    ((singularCohomologyOneTorusEquiv R A).prodCongr (singularCohomologyOneCircle R A))

/-- The first integral cohomology of the 3-torus is not zero. -/
theorem nontrivial_singularCohomology_one_torusThree :
    Nontrivial (singularCohomologyB ℤ ((Circle × Circle) × Circle) ℤ 1) :=
  (singularCohomologyOneTorusThreeEquiv ℤ ℤ).toEquiv.nontrivial

/-- The first integral cohomology of the 3-torus is free of rank three. -/
theorem finrank_singularCohomology_one_torusThree :
    Module.finrank ℤ (singularCohomologyB ℤ ((Circle × Circle) × Circle) ℤ 1) = 3 := by
  rw [(singularCohomologyOneTorusThreeEquiv ℤ ℤ).finrank_eq]
  simp

end AlgebraicTopology
