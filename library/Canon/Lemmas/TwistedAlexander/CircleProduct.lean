/-
Twisted homology of the product of the circle with a simply connected space, for a representation
of rank one over the Laurent polynomials; the products of the circle with spheres.
-/
import Canon.Lemmas.TwistedAlexander.CoveringWang
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.SingularHomology.SphereHomology
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Maps.OpenQuotient

/-!
# Twisted homology of `S¹ × F` for a simply connected space `F`

Let `F` be a simply connected space.  The map `ℝ × F → S¹ × F`, `(t, y) ↦ (exp(it), y)`, is the
quotient by the translations of the first factor by the integer multiples of `2π`
(`AlgebraicTopology.exists_isQuotientCoveringMap_exp_prodMap_id`), the space `ℝ × F` is simply
connected and the translations are homotopic to the identity.  So the fundamental group of
`S¹ × F` is infinite cyclic
(`AlgebraicTopology.nonempty_fundamentalGroup_circle_prod_mulEquiv`), and the Wang
sequence of `Canon.Lemmas.TwistedAlexander.CoveringWang` applies.

Let `z` be a generator of `π₁(S¹ × F, x₀)`, let `φ : π₁(S¹ × F, x₀) → ℤ` be a homomorphism with
`d = φ(z) ≠ 0`, and let `A` be a representation of the fundamental group on a free module of
rank one over `R[T;T⁻¹]` in which `g` acts as multiplication by `T ^ φ(g)`.  Twisted homology is
the homology of `(universalCoverChains R[T;T⁻¹] (S¹ × F) x₀).coinvariantsTensorObj A`, and
`H_*(F)` is the singular homology of `F` with coefficients in `R[T;T⁻¹]`.

* `AlgebraicTopology.subsingleton_twistedHomology_succ_circle_prod`: the twisted homology of
  `S¹ × F` vanishes in degree `n + 1` if `H_{n+1}(F) = 0` and `T ^ d - 1` is injective on
  `H_n(F)`.
* `AlgebraicTopology.nonempty_twistedHomology_succ_circle_prod_linearEquiv`: it is
  `R[T;T⁻¹] / (T ^ d - 1)` in degree `n + 1` if `H_{n+1}(F)` is free of rank one and `T ^ d - 1`
  is injective on `H_n(F)`.

## Spheres

For the sphere `F = S^m`, `m ≥ 2`, this gives the twisted homology of `S¹ × S^m` in all positive
degrees:

* `AlgebraicTopology.nonempty_twistedHomology_circle_prod_sphere_linearEquiv`: in degree `m` it
  is `R[T;T⁻¹] / (T ^ d - 1)`;
* `AlgebraicTopology.subsingleton_twistedHomology_circle_prod_sphere`: it vanishes in the
  degrees other than `0` and `m`.

In particular the closed 3-manifold `S¹ × S²` has second twisted Alexander polynomial
`T ^ d - 1` and first twisted Alexander polynomial `1` for the trivial representation, while its
fundamental group, the infinite cyclic group, has no homology in degree `2`: in degree `2` the
twisted homology of the space is not that of its group.
-/

open Topology Set CategoryTheory

/-- The action of a monoid on a product through its action on the first factor. -/
@[reducible]
def MulAction.prodLeft (G E F : Type*) [Monoid G] [MulAction G E] : MulAction G (E × F) where
  smul g x := (g • x.1, x.2)
  one_smul x := Prod.ext (one_smul G x.1) rfl
  mul_smul g h x := Prod.ext (mul_smul g h x.1) rfl

/-- The product of a quotient covering map with the identity of a space `F` is a quotient
covering map, for the action of the group on the first factor. -/
theorem IsQuotientCoveringMap.prodMap_id {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [Group G] [MulAction G E] {p : E → X} (hq : IsQuotientCoveringMap p G) (F : Type*)
    [TopologicalSpace F] :
    @IsQuotientCoveringMap (E × F) (X × F) _ _ (Prod.map p id) G _ (MulAction.prodLeft G E F) := by
  let _ := MulAction.prodLeft G E F
  have := hq.toContinuousConstSMul
  exact
    { toIsQuotientMap := (hq.isOpenQuotientMap.prodMap IsOpenQuotientMap.id).isQuotientMap
      continuous_const_smul := fun g =>
        ((continuous_const_smul g).comp continuous_fst).prodMk continuous_snd
      apply_eq_iff_mem_orbit := by
        rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
        rw [Prod.map_apply, Prod.map_apply, Prod.ext_iff]
        constructor
        · rintro ⟨h1, h2⟩
          obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.1 h1
          exact ⟨g, Prod.ext hg (id h2).symm⟩
        · rintro ⟨g, hg⟩
          exact ⟨hq.apply_eq_iff_mem_orbit.2 ⟨g, congrArg Prod.fst hg⟩,
            (congrArg Prod.snd hg).symm⟩
      disjoint := by
        rintro ⟨e, f⟩
        obtain ⟨U, hU, hd⟩ := hq.disjoint e
        refine ⟨U ×ˢ univ, prod_mem_nhds hU Filter.univ_mem, ?_⟩
        rintro g ⟨_, ⟨⟨u, v⟩, hu, rfl⟩, hu'⟩
        exact hd g ⟨_, ⟨u, hu.1, rfl⟩, hu'.1⟩ }

namespace AlgebraicTopology

open scoped LaurentPolynomial

open LaurentPolynomial

variable (F : Type) [TopologicalSpace F]

/-- A translation of the first factor of `ℝ × F` is homotopic to the identity. -/
theorem homotopic_add_left_prod_id (c : ℝ) :
    (⟨fun x : ℝ × F => (c + x.1, x.2), by fun_prop⟩ : C(ℝ × F, ℝ × F)).Homotopic
      (ContinuousMap.id _) := by
  refine ⟨{ toFun := fun x : unitInterval × (ℝ × F) => ((1 - (x.1 : ℝ)) * c + x.2.1, x.2.2)
            continuous_toFun := by fun_prop
            map_zero_left := fun x => ?_
            map_one_left := fun x => ?_ }⟩
  · refine Prod.ext ?_ rfl
    change (1 - ((0 : unitInterval) : ℝ)) * c + x.1 = c + x.1
    simp
  · refine Prod.ext ?_ rfl
    change (1 - ((1 : unitInterval) : ℝ)) * c + x.1 = x.1
    simp

/-- The map `ℝ × F → S¹ × F`, `(t, y) ↦ (exp(it), y)`, is the quotient by an infinite cyclic
group acting on `ℝ × F` by maps homotopic to the identity: the translations of the first factor
by the integer multiples of `2π`. -/
theorem exists_isQuotientCoveringMap_exp_prodMap_id :
    ∃ (G : Type) (_ : Group G) (_ : MulAction G (ℝ × F)) (_ : ContinuousConstSMul G (ℝ × F)),
      IsQuotientCoveringMap (Prod.map Circle.exp id : ℝ × F → Circle × F) G ∧ Infinite G ∧
      (∃ z : G, ∀ g, g ∈ Subgroup.zpowers z) ∧
      ∀ g : G, (⟨(g • ·), continuous_const_smul g⟩ : C(ℝ × F, ℝ × F)).Homotopic
        (ContinuousMap.id _) := by
  let _ := MulAction.prodLeft (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi))) ℝ F
  have hq : IsQuotientCoveringMap (Prod.map Circle.exp id : ℝ × F → Circle × F)
      (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi))) :=
    (Circle.isAddQuotientCoveringMap_exp.toMultiplicative _).prodMap_id F
  have := hq.toContinuousConstSMul
  refine ⟨_, inferInstance, inferInstance, inferInstance, hq, ?_, ⟨Multiplicative.ofAdd
    ⟨2 * Real.pi, AddSubgroup.mem_zmultiples _⟩, fun g => ?_⟩, fun g => ?_⟩
  · have h2 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have : Infinite (AddSubgroup.zmultiples (2 * Real.pi)) :=
      Set.infinite_coe_iff.2
        (infinite_zmultiples.2 (not_isOfFinAddOrder_of_isAddTorsionFree h2))
    exact Multiplicative.ofAdd.infinite_iff.1 this
  · obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (Multiplicative.toAdd g).2
    refine ⟨m, ?_⟩
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    simpa using hm
  · exact homotopic_add_left_prod_id F ((Multiplicative.toAdd g : AddSubgroup.zmultiples
      (2 * Real.pi)) : ℝ)

/-- A generator of a group goes to a generator under the inverse of an isomorphism. -/
theorem _root_.MulEquiv.forall_mem_zpowers_symm {G H : Type*} [Group G] [Group H] (f : G ≃* H)
    {z : H} (hz : ∀ h, h ∈ Subgroup.zpowers z) (g : G) : g ∈ Subgroup.zpowers (f.symm z) := by
  obtain ⟨m, hm⟩ := hz (f g)
  refine ⟨m, ?_⟩
  change f.symm z ^ m = g
  rw [← map_zpow, MulEquiv.symm_apply_eq]
  exact hm

/-- The projection `ℝ × F → F` is a homotopy equivalence. -/
theorem nonempty_homotopyEquiv_real_prod : Nonempty (ContinuousMap.HomotopyEquiv (ℝ × F) F) := by
  obtain ⟨h⟩ := ContractibleSpace.hequiv ℝ Unit
  exact ⟨(h.prodCongr (ContinuousMap.HomotopyEquiv.refl F)).trans
    (Homeomorph.punitProd F).toHomotopyEquiv⟩

section Circle

variable [SimplyConnectedSpace F] {R : Type} [CommRing R] {x₀ : Circle × F}
  (A : Rep.{0} R[T;T⁻¹] (FundamentalGroup (Circle × F) x₀))
  (φ : FundamentalGroup (Circle × F) x₀ →* Multiplicative ℤ)
  (hA : ∀ g a, A.ρ g a = (T (φ g).toAdd : R[T;T⁻¹]) • a) (e : A.V ≃ₗ[R[T;T⁻¹]] R[T;T⁻¹])
  {z : FundamentalGroup (Circle × F) x₀} (hz : ∀ g, g ∈ Subgroup.zpowers z) (hd : φ z ≠ 1)

include hA e hz hd in
/-- **Twisted homology of `S¹ × F`, vanishing.**  Let `F` be simply connected, `z` a generator
of `π₁(S¹ × F)`, `φ` a homomorphism to the integers with `d = φ(z) ≠ 0` and `A` a representation
on a free module of rank one over `R[T;T⁻¹]` in which `g` acts as multiplication by `T ^ φ(g)`.
If `T ^ d - 1` is injective on `H_n(F; R[T;T⁻¹])` and `H_{n+1}(F; R[T;T⁻¹]) = 0`, the homology of
`S¹ × F` twisted by `A` vanishes in degree `n + 1`. -/
theorem subsingleton_twistedHomology_succ_circle_prod (n : ℕ)
    (h₀ : Function.Injective fun x : ((singularHomologyFunctor (ModuleCat.{0} R[T;T⁻¹]) n).obj
      (ModuleCat.of R[T;T⁻¹] R[T;T⁻¹])).obj (TopCat.of F) =>
        (T (φ z).toAdd - 1 : R[T;T⁻¹]) • x)
    (h₁ : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} R[T;T⁻¹]) (n + 1)).obj
      (ModuleCat.of R[T;T⁻¹] R[T;T⁻¹])).obj (TopCat.of F))) :
    Subsingleton (((universalCoverChains R[T;T⁻¹] (Circle × F) x₀).coinvariantsTensorObj
      A).homology (n + 1)) := by
  obtain ⟨G, _, _, _, hq, -, -, hhtpy⟩ := exists_isQuotientCoveringMap_exp_prodMap_id F
  have : SimplyConnectedSpace (ℝ × F) := SimplyConnectedSpace.prod
  obtain ⟨e₀, rfl⟩ : ∃ e₀ : ℝ × F, Prod.map Circle.exp id e₀ = x₀ :=
    Function.Surjective.prodMap Circle.exp_surjective Function.surjective_id x₀
  obtain ⟨eE⟩ := nonempty_homotopyEquiv_real_prod F
  have hd' : φ (deckEquiv hq e₀ ((deckEquiv hq e₀).symm z)) ≠ 1 := by
    rw [MulEquiv.apply_symm_apply]
    exact hd
  refine subsingleton_twistedHomology_succ_of_isQuotientCoveringMap hq e₀ A φ hA e
    ((deckEquiv hq e₀).forall_mem_zpowers_symm hz) hd' (hhtpy _) n ?_ ?_
  · rw [MulEquiv.apply_symm_apply]
    intro x y hxy
    apply (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of R[T;T⁻¹] R[T;T⁻¹]) n
      eE).injective
    apply h₀
    change (T (φ z).toAdd - 1 : R[T;T⁻¹]) • _ = (T (φ z).toAdd - 1 : R[T;T⁻¹]) • _
    rw [← map_smul, ← map_smul]
    exact congrArg _ hxy
  · exact (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of R[T;T⁻¹] R[T;T⁻¹]) (n + 1)
      eE).toEquiv.subsingleton

include hA e hz hd in
/-- **Twisted homology of `S¹ × F`, the quotient.**  Let `F` be simply connected, `z` a
generator of `π₁(S¹ × F)`, `φ` a homomorphism to the integers with `d = φ(z) ≠ 0` and `A` a
representation on a free module of rank one over `R[T;T⁻¹]` in which `g` acts as multiplication
by `T ^ φ(g)`.  If `T ^ d - 1` is injective on `H_n(F; R[T;T⁻¹])` and `H_{n+1}(F; R[T;T⁻¹])` is
free of rank one, the homology of `S¹ × F` twisted by `A` in degree `n + 1` is
`R[T;T⁻¹] / (T ^ d - 1)`. -/
theorem nonempty_twistedHomology_succ_circle_prod_linearEquiv (n : ℕ)
    (h₀ : Function.Injective fun x : ((singularHomologyFunctor (ModuleCat.{0} R[T;T⁻¹]) n).obj
      (ModuleCat.of R[T;T⁻¹] R[T;T⁻¹])).obj (TopCat.of F) =>
        (T (φ z).toAdd - 1 : R[T;T⁻¹]) • x)
    (ε : ((singularHomologyFunctor (ModuleCat.{0} R[T;T⁻¹]) (n + 1)).obj
      (ModuleCat.of R[T;T⁻¹] R[T;T⁻¹])).obj (TopCat.of F) ≃ₗ[R[T;T⁻¹]] R[T;T⁻¹]) :
    Nonempty (((universalCoverChains R[T;T⁻¹] (Circle × F) x₀).coinvariantsTensorObj
      A).homology (n + 1) ≃ₗ[R[T;T⁻¹]]
        R[T;T⁻¹] ⧸ Ideal.span {(T (φ z).toAdd - 1 : R[T;T⁻¹])}) := by
  obtain ⟨G, _, _, _, hq, -, -, hhtpy⟩ := exists_isQuotientCoveringMap_exp_prodMap_id F
  have : SimplyConnectedSpace (ℝ × F) := SimplyConnectedSpace.prod
  obtain ⟨e₀, rfl⟩ : ∃ e₀ : ℝ × F, Prod.map Circle.exp id e₀ = x₀ :=
    Function.Surjective.prodMap Circle.exp_surjective Function.surjective_id x₀
  obtain ⟨eE⟩ := nonempty_homotopyEquiv_real_prod F
  have hd' : φ (deckEquiv hq e₀ ((deckEquiv hq e₀).symm z)) ≠ 1 := by
    rw [MulEquiv.apply_symm_apply]
    exact hd
  have key := nonempty_twistedHomology_succ_linearEquiv_of_isQuotientCoveringMap hq e₀ A φ hA e
    ((deckEquiv hq e₀).forall_mem_zpowers_symm hz) hd' (hhtpy _) n
  rw [MulEquiv.apply_symm_apply] at key
  refine key ?_ ((singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of R[T;T⁻¹] R[T;T⁻¹])
    (n + 1) eE).trans ε)
  intro x y hxy
  apply (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of R[T;T⁻¹] R[T;T⁻¹]) n
    eE).injective
  apply h₀
  change (T (φ z).toAdd - 1 : R[T;T⁻¹]) • _ = (T (φ z).toAdd - 1 : R[T;T⁻¹]) • _
  rw [← map_smul, ← map_smul]
  exact congrArg _ hxy

/-- The fundamental group of `S¹ × F` is cyclic when `F` is simply connected. -/
theorem exists_forall_mem_zpowers_fundamentalGroup_circle_prod (x₀ : Circle × F) :
    ∃ z : FundamentalGroup (Circle × F) x₀, ∀ g, g ∈ Subgroup.zpowers z := by
  obtain ⟨G, _, _, _, hq, -, ⟨z, hz⟩, -⟩ := exists_isQuotientCoveringMap_exp_prodMap_id F
  have : SimplyConnectedSpace (ℝ × F) := SimplyConnectedSpace.prod
  obtain ⟨e₀, rfl⟩ : ∃ e₀ : ℝ × F, Prod.map Circle.exp id e₀ = x₀ :=
    Function.Surjective.prodMap Circle.exp_surjective Function.surjective_id x₀
  exact ⟨deckEquiv hq e₀ z, fun g => by
    simpa using (deckEquiv hq e₀).symm.forall_mem_zpowers_symm hz g⟩

/-- For a simply connected space `F`, the fundamental group of `S¹ × F` is infinite cyclic. -/
theorem nonempty_fundamentalGroup_circle_prod_mulEquiv (x₀ : Circle × F) :
    Nonempty (FundamentalGroup (Circle × F) x₀ ≃* Multiplicative ℤ) := by
  obtain ⟨G, _, _, _, hq, hinf, ⟨z, hz⟩, -⟩ := exists_isQuotientCoveringMap_exp_prodMap_id F
  have : SimplyConnectedSpace (ℝ × F) := SimplyConnectedSpace.prod
  obtain ⟨e₀, rfl⟩ : ∃ e₀ : ℝ × F, Prod.map Circle.exp id e₀ = x₀ :=
    Function.Surjective.prodMap Circle.exp_surjective Function.surjective_id x₀
  have htop : Subgroup.zpowers z = ⊤ := (Subgroup.eq_top_iff' _).2 hz
  exact ⟨(deckEquiv hq e₀).symm.trans (intEquivOfZPowersEqTop z htop).symm⟩

/-- For a simply connected space `F`, the fundamental group of `S¹ × F` has a generator `z` and
a homomorphism to the integers with the value `1` on `z`. -/
theorem exists_generator_and_hom_fundamentalGroup_circle_prod (x₀ : Circle × F) :
    ∃ (z : FundamentalGroup (Circle × F) x₀)
      (φ : FundamentalGroup (Circle × F) x₀ →* Multiplicative ℤ),
      (∀ g, g ∈ Subgroup.zpowers z) ∧ φ z = Multiplicative.ofAdd 1 := by
  obtain ⟨f⟩ := nonempty_fundamentalGroup_circle_prod_mulEquiv F x₀
  refine ⟨f.symm (Multiplicative.ofAdd 1), f.toMonoidHom, fun g => ?_, f.apply_symm_apply _⟩
  exact f.forall_mem_zpowers_symm (fun h => ⟨Multiplicative.toAdd h, by
    change Multiplicative.ofAdd 1 ^ Multiplicative.toAdd h = h
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
    rfl⟩) g

end Circle

section Sphere

variable {m : ℕ} {R : Type} [CommRing R]
  {x₀ : Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1}
  (A : Rep.{0} R[T;T⁻¹]
    (FundamentalGroup (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) x₀))
  (φ : FundamentalGroup (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) x₀ →*
    Multiplicative ℤ)
  (hA : ∀ g a, A.ρ g a = (T (φ g).toAdd : R[T;T⁻¹]) • a) (e : A.V ≃ₗ[R[T;T⁻¹]] R[T;T⁻¹])
  {z : FundamentalGroup (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) x₀}
  (hz : ∀ g, g ∈ Subgroup.zpowers z) (hd : φ z ≠ 1)

include hA e hz hd

/-- **Twisted homology of `S¹ × S^m` in degree `m`.**  Let `m ≥ 2`, let `z` be a generator of
`π₁(S¹ × S^m)`, `φ` a homomorphism to the integers with `d = φ(z) ≠ 0` and `A` a representation
on a free module of rank one over `R[T;T⁻¹]` in which `g` acts as multiplication by `T ^ φ(g)`.
Then the homology of `S¹ × S^m` twisted by `A` in degree `m` is `R[T;T⁻¹] / (T ^ d - 1)`.  For
`m = 2` this is the second twisted Alexander module of the 3-manifold `S¹ × S²`. -/
theorem nonempty_twistedHomology_circle_prod_sphere_linearEquiv (hm : 2 ≤ m) :
    Nonempty (((universalCoverChains R[T;T⁻¹]
      (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) x₀).coinvariantsTensorObj
        A).homology m ≃ₗ[R[T;T⁻¹]]
          R[T;T⁻¹] ⧸ Ideal.span {(T (φ z).toAdd - 1 : R[T;T⁻¹])}) := by
  have := EuclideanSpace.simplyConnectedSpace_sphere hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨ε⟩ := nonempty_singularHomology_sphere_linearEquiv
    (ModuleCat.of R[T;T⁻¹] R[T;T⁻¹]) (d := n + 1) (by omega)
  have h₁ := subsingleton_singularHomology_sphere (M := ModuleCat.of R[T;T⁻¹] R[T;T⁻¹])
    (k := n) (d := n + 1) (by omega) (by omega)
  exact nonempty_twistedHomology_succ_circle_prod_linearEquiv _ A φ hA e hz hd n
    (Function.injective_of_subsingleton _) ε

/-- **Twisted homology of `S¹ × S^m`, vanishing.**  Let `m ≥ 2`, let `z` be a generator of
`π₁(S¹ × S^m)`, `φ` a homomorphism to the integers with `φ(z) ≠ 0` and `A` a representation on a
free module of rank one over `R[T;T⁻¹]` in which `g` acts as multiplication by `T ^ φ(g)`.  Then
the homology of `S¹ × S^m` twisted by `A` vanishes in every degree other than `0` and `m`. -/
theorem subsingleton_twistedHomology_circle_prod_sphere (hm : 2 ≤ m) {j : ℕ} (hj : j ≠ 0)
    (hjm : j ≠ m) :
    Subsingleton (((universalCoverChains R[T;T⁻¹]
      (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) x₀).coinvariantsTensorObj
        A).homology j) := by
  have := EuclideanSpace.simplyConnectedSpace_sphere hm
  have hd' : (φ z).toAdd ≠ 0 := fun h => hd (by simpa using congrArg Multiplicative.ofAdd h)
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have h₁ := subsingleton_singularHomology_sphere (M := ModuleCat.of R[T;T⁻¹] R[T;T⁻¹])
    (k := n + 1) (d := m) (by omega) hjm
  refine subsingleton_twistedHomology_succ_circle_prod _ A φ hA e hz hd n ?_ h₁
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨ε⟩ := nonempty_singularHomology_zero_sphere_linearEquiv
      (ModuleCat.of R[T;T⁻¹] R[T;T⁻¹]) (d := m) (by omega)
    exact smul_T_sub_one_injective ε hd'
  · rcases eq_or_ne n m with rfl | hnm
    · obtain ⟨ε⟩ := nonempty_singularHomology_sphere_linearEquiv
        (ModuleCat.of R[T;T⁻¹] R[T;T⁻¹]) (d := n) (by omega)
      exact smul_T_sub_one_injective ε hd'
    · have h₀ := subsingleton_singularHomology_sphere (M := ModuleCat.of R[T;T⁻¹] R[T;T⁻¹])
        (k := n) (d := m) (by omega) hnm
      exact Function.injective_of_subsingleton _

end Sphere

end AlgebraicTopology
