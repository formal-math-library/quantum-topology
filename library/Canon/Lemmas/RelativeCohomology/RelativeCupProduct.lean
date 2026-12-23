/-
Properties of the relative cup product.
-/
import Canon.AlgebraicTopology.CupProduct
import Canon.AlgebraicTopology.RelativeCupProduct
import Canon.Lemmas.RelativeCohomology.EvalChain
import Canon.Lemmas.RelativeCohomology.UnitClass

/-!
# Properties of the relative cup product

* `AlgebraicTopology.triadCupProduct_mk`: the product of the classes of `φ` and `ψ` is the
  class of every relative cocycle of `(X, S ∪ T)` that differs from `φ ⌣ ψ` by the coboundary of
  a cochain vanishing on `S` and on `T`.
* `AlgebraicTopology.triadCupProduct_mk_of_mem`: it is the class of `φ ⌣ ψ` when this cochain
  vanishes on `S ∪ T`.
* `AlgebraicTopology.evalChain_triadCupProduct_mk`: its value on a chain whose boundary is the
  sum of a chain carried by `S` and a chain carried by `T`.
* `AlgebraicTopology.forget_triadCupProduct`: in absolute cohomology it is the cup product.
* `AlgebraicTopology.map_triadCupProduct`: naturality.
* `AlgebraicTopology.triadCupProduct_unitClass_right`,
  `AlgebraicTopology.triadCupProduct_unitClass_left`: the unit class is a unit.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X]
  {A B C : Type v} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]

variable (m : A →ₗ[R] B →ₗ[R] C) {S T : Set X}
  (hS : IsOpen (Subtype.val ⁻¹' S : Set ↥(S ∪ T)))
  (hT : IsOpen (Subtype.val ⁻¹' T : Set ↥(S ∪ T))) {p q : ℕ}

/-- The relative cup product of the classes of relative cocycles `φ` of `(X, S)` and `ψ` of
`(X, T)` is the class of every relative cocycle `χ` of `(X, S ∪ T)` that differs from the cup
product `φ ⌣ ψ` by the coboundary of a cochain vanishing on `S` and on `T`. -/
theorem triadCupProduct_mk (φ : relativeCocycles R X A S p) (ψ : relativeCocycles R X B T q)
    {χ : singularCochain X C (p + q)} (hχ : χ ∈ relativeCocycles R X C (S ∪ T) (p + q))
    {θ : singularCochain X C (p + q - 1)}
    (hθ : θ ∈ relativeCochains R X C S (p + q - 1) ⊓ relativeCochains R X C T (p + q - 1))
    (h : singularCoboundaryTo R X C (p + q) θ = χ - cochainCup m p q φ.1 ψ.1) :
    triadCupProduct m hS hT (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
      Submodule.Quotient.mk ⟨χ, hχ⟩ := by
  have key : (Submodule.Quotient.mk (Submodule.inclusion
      (relativeCocycles_union_le_triadCocycles (p + q)) ⟨χ, hχ⟩) :
        triadCohomology R X C S T (p + q)) =
      Submodule.Quotient.mk ⟨cochainCup m p q φ.1 ψ.1, cochainCup_mem_triadCocycles m φ.2 ψ.2⟩ :=
    (Submodule.Quotient.eq _).2 (mem_triadCoboundaries_iff.2 ⟨θ, hθ, h⟩)
  rw [triadCupProduct, LinearMap.compr₂_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_eq]
  exact key.symm

/-- Every relative cup product of classes is the class of such a relative cocycle. -/
theorem exists_triadCupProduct_mk (φ : relativeCocycles R X A S p)
    (ψ : relativeCocycles R X B T q) :
    ∃ (χ : singularCochain X C (p + q)) (hχ : χ ∈ relativeCocycles R X C (S ∪ T) (p + q)),
      (∃ θ ∈ relativeCochains R X C S (p + q - 1) ⊓ relativeCochains R X C T (p + q - 1),
        singularCoboundaryTo R X C (p + q) θ = χ - cochainCup m p q φ.1 ψ.1) ∧
      triadCupProduct m hS hT (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
        Submodule.Quotient.mk ⟨χ, hχ⟩ := by
  obtain ⟨χ, hχ, θ, hθ, h⟩ := exists_relativeCocycles_union_sub_eq_coboundaryTo hS hT
    (cochainCup_mem_relativeCochains_inf m φ.2.1 ψ.2.1)
    (cochainCup_mem_singularCocycles m φ.2.2 ψ.2.2)
  exact ⟨χ, hχ, ⟨θ, hθ, h⟩, triadCupProduct_mk m hS hT φ ψ hχ hθ h⟩

/-- When the cup product `φ ⌣ ψ` of the cocycles vanishes on `S ∪ T`, the relative cup product
of their classes is its class. -/
theorem triadCupProduct_mk_of_mem (φ : relativeCocycles R X A S p)
    (ψ : relativeCocycles R X B T q)
    (h : cochainCup m p q φ.1 ψ.1 ∈ relativeCochains R X C (S ∪ T) (p + q)) :
    triadCupProduct m hS hT (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
      Submodule.Quotient.mk
        ⟨cochainCup m p q φ.1 ψ.1, cochainCup_mem_relativeCocycles_union m φ.2 ψ.2 h⟩ :=
  triadCupProduct_mk m hS hT φ ψ _ (θ := 0) (Submodule.zero_mem _)
    (by rw [map_zero, sub_self])

/-- The value of a relative cup product on a chain whose boundary is the sum of a chain carried
by `S` and a chain carried by `T` is the value of the cup product of the cocycles. -/
theorem evalChain_triadCupProduct_mk (φ : relativeCocycles R X A S p)
    (ψ : relativeCocycles R X B T q) (z : singularChain X (p + q))
    (hz : singularChainBoundary X (p + q) z ∈
      singularChainsIn X S (p + q - 1) ⊔ singularChainsIn X T (p + q - 1)) :
    relativeCohomology.evalChain R C z (singularChainsIn_sup_le_union S T _ hz)
        (triadCupProduct m hS hT (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ)) =
      Finsupp.linearCombination ℤ (cochainCup m p q φ.1 ψ.1) z := by
  obtain ⟨χ, hχ, ⟨θ, hθ, h⟩, hval⟩ :=
    exists_relativeCocycles_union_linearCombination_eq m hS hT φ.2 ψ.2
  rw [triadCupProduct_mk m hS hT φ ψ hχ hθ h, relativeCohomology.evalChain_mk]
  exact hval z hz

/-- The value of the pull-back of a relative cup product along a map `f` on a chain `z`, when
every pulled-back cochain has on `z` the value of the cochain on a chain `z'` whose boundary is
the sum of a chain carried by `S` and a chain carried by `T`: the value of the cup product of
the cocycles on `z'`. -/
theorem evalChain_map_triadCupProduct_mk {X' : Type u} [TopologicalSpace X'] (f : C(X', X))
    {U : Set X'} (hf : Set.MapsTo f U (S ∪ T)) (φ : relativeCocycles R X A S p)
    (ψ : relativeCocycles R X B T q) (z : singularChain X' (p + q))
    (hz : singularChainBoundary X' (p + q) z ∈ singularChainsIn X' U (p + q - 1))
    (z' : singularChain X (p + q))
    (hz' : singularChainBoundary X (p + q) z' ∈
      singularChainsIn X S (p + q - 1) ⊔ singularChainsIn X T (p + q - 1))
    (hzz' : ∀ χ : singularCochain X C (p + q),
      Finsupp.linearCombination ℤ (singularCochainMap R C (p + q) f χ) z =
        Finsupp.linearCombination ℤ χ z') :
    relativeCohomology.evalChain R C z hz (relativeCohomology.map R C (p + q) f hf
        (triadCupProduct m hS hT (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ))) =
      Finsupp.linearCombination ℤ (cochainCup m p q φ.1 ψ.1) z' := by
  obtain ⟨χ, hχ, ⟨θ, hθ, h⟩, hprod⟩ := exists_triadCupProduct_mk m hS hT φ ψ
  rw [hprod, relativeCohomology.map_mk, relativeCohomology.evalChain_mk]
  change Finsupp.linearCombination ℤ (singularCochainMap R C (p + q) f χ) z = _
  rw [hzz' χ]
  exact linearCombination_eq_of_coboundaryTo_eq_sub hθ h hz'

/-- The relative cup product lifts the cup product: forgetting the subsets sends the relative
cup product of two classes to the cup product of their images in the cohomology of `X`. -/
theorem forget_triadCupProduct (a : relativeCohomology R X A S p)
    (b : relativeCohomology R X B T q) :
    relativeCohomology.forget R X C (S ∪ T) (p + q) (triadCupProduct m hS hT a b) =
      cupProductB m (relativeCohomology.forget R X A S p a)
        (relativeCohomology.forget R X B T q b) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  obtain ⟨χ, hχ, ⟨θ, -, h⟩, hprod⟩ := exists_triadCupProduct_mk m hS hT φ ψ
  have hb : ∀ (n : ℕ) (η : singularCochain X C (n - 1)),
      singularCoboundaryTo R X C n η ∈ singularCoboundariesB R X C n := by
    intro n η
    cases n with
    | zero => exact Submodule.zero_mem _
    | succ k => exact ⟨η, rfl⟩
  rw [hprod]
  refine (Submodule.Quotient.eq _).2 ?_
  change χ - cochainCup m p q φ.1 ψ.1 ∈ singularCoboundariesB R X C (p + q)
  rw [← h]
  exact hb _ θ

/-- **Naturality of the relative cup product.**  For a continuous map `f : X' → X` that maps
`S'` into `S` and `T'` into `T`, the pull-back of a relative cup product is the relative cup
product of the pull-backs. -/
theorem map_triadCupProduct {X' : Type u} [TopologicalSpace X'] {S' T' : Set X'}
    (hS' : IsOpen (Subtype.val ⁻¹' S' : Set ↥(S' ∪ T')))
    (hT' : IsOpen (Subtype.val ⁻¹' T' : Set ↥(S' ∪ T'))) (f : C(X', X))
    (hfS : Set.MapsTo f S' S) (hfT : Set.MapsTo f T' T) (a : relativeCohomology R X A S p)
    (b : relativeCohomology R X B T q) :
    relativeCohomology.map R C (p + q) f (hfS.union_union hfT)
        (triadCupProduct m hS hT a b) =
      triadCupProduct m hS' hT' (relativeCohomology.map R A p f hfS a)
        (relativeCohomology.map R B q f hfT b) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  obtain ⟨χ, hχ, ⟨θ, hθ, h⟩, hprod⟩ := exists_triadCupProduct_mk m hS hT φ ψ
  have hnat : ∀ (n : ℕ) (η : singularCochain X C (n - 1)),
      singularCochainMap R C n f (singularCoboundaryTo R X C n η) =
        singularCoboundaryTo R X' C n (singularCochainMap R C (n - 1) f η) := by
    intro n η
    cases n with
    | zero => exact map_zero _
    | succ k => rfl
  rw [hprod, relativeCohomology.map_mk, relativeCohomology.map_mk, relativeCohomology.map_mk]
  refine (triadCupProduct_mk m hS' hT' _ _
    (relativeCocycleMap R C (p + q) f (hfS.union_union hfT) ⟨χ, hχ⟩).2
    (θ := singularCochainMap R C (p + q - 1) f θ)
    ⟨singularCochainMap_mem_relativeCochains_of_mapsTo R C _ f hfS hθ.1,
      singularCochainMap_mem_relativeCochains_of_mapsTo R C _ f hfT hθ.2⟩ ?_).symm
  rw [← hnat, h, map_sub, singularCochainMap_cochainCup]
  rfl

/-- **The unit class is a right unit** for the relative cup product: the product of a class of
`(X, S)` with the unit class is the class itself, read as a class of `(X, S ∪ T)` for the empty
subset `T`. -/
theorem triadCupProduct_unitClass_right {S T : Set X} (hT0 : T = ∅)
    (hS : IsOpen (Subtype.val ⁻¹' S : Set ↥(S ∪ T)))
    (hT : IsOpen (Subtype.val ⁻¹' T : Set ↥(S ∪ T))) {p : ℕ}
    (a : relativeCohomology R X R S p) :
    triadCupProduct (LinearMap.mul R R) hS hT a (relativeCohomology.unitClass R hT0) =
      relativeCohomology.map R R p (ContinuousMap.id X)
        (mapsTo_id_union_of_eq_empty_right S hT0) a := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  have hcup : cochainCup (LinearMap.mul R R) p 0 φ.1 (functionCochain R fun _ : X => (1 : R)) =
      φ.1 := by
    funext s
    exact (cochainCup_const_right (LinearMap.mul R R) p φ.1 1 s).trans (mul_one _)
  have hmem : cochainCup (LinearMap.mul R R) p 0 φ.1 (functionCochain R fun _ : X => (1 : R)) ∈
      relativeCochains R X R (S ∪ T) (p + 0) := by
    rw [hcup, hT0, Set.union_empty]
    exact φ.2.1
  rw [relativeCohomology.unitClass, triadCupProduct_mk_of_mem _ hS hT φ _ hmem,
    relativeCohomology.map_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change _ = singularCochainMap R R p (ContinuousMap.id X) φ.1
  rw [singularCochainMap_id, LinearMap.id_apply]
  exact hcup

/-- **The unit class is a left unit** for the relative cup product, in degree `1`: the product
of the unit class with a class of `(X, T)` of degree `1` is the class itself, read as a class of
`(X, S ∪ T)` for the empty subset `S`. -/
theorem triadCupProduct_unitClass_left {S T : Set X} (hS0 : S = ∅)
    (hS : IsOpen (Subtype.val ⁻¹' S : Set ↥(S ∪ T)))
    (hT : IsOpen (Subtype.val ⁻¹' T : Set ↥(S ∪ T)))
    (b : relativeCohomology R X R T 1) :
    triadCupProduct (LinearMap.mul R R) hS hT (relativeCohomology.unitClass R hS0) b =
      relativeCohomology.map R R 1 (ContinuousMap.id X)
        (mapsTo_id_union_of_eq_empty_left hS0 T) b := by
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  have hcup : cochainCup (LinearMap.mul R R) 0 1 (functionCochain R fun _ : X => (1 : R)) ψ.1 =
      ψ.1 := by
    funext s
    exact (cochainCup_const_left (LinearMap.mul R R) 1 1 ψ.1 s).trans (one_mul _)
  have hmem : cochainCup (LinearMap.mul R R) 0 1 (functionCochain R fun _ : X => (1 : R)) ψ.1 ∈
      relativeCochains R X R (S ∪ T) (0 + 1) := by
    rw [hcup, hS0, Set.empty_union]
    exact ψ.2.1
  rw [relativeCohomology.unitClass, triadCupProduct_mk_of_mem _ hS hT _ ψ hmem,
    relativeCohomology.map_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change _ = singularCochainMap R R 1 (ContinuousMap.id X) ψ.1
  rw [singularCochainMap_id, LinearMap.id_apply]
  exact hcup

end AlgebraicTopology
