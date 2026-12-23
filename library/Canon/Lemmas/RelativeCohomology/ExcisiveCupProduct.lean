/-
Properties of the relative cup product for an excisive pair.
-/
import Canon.AlgebraicTopology.RelativeCupProduct.Excisive
import Canon.Lemmas.RelativeCohomology.RelativeCupProduct

/-!
# Properties of the relative cup product for an excisive pair

* `AlgebraicTopology.excisiveCupProduct_mk`: the product of the classes of `φ` and `ψ` is the class
  of every relative cocycle of `(X, S ∪ T)` that differs from `φ ⌣ ψ` by the coboundary of a cochain
  vanishing on `S` and on `T`; `AlgebraicTopology.exists_excisiveCupProduct_mk`: there is one.
* `AlgebraicTopology.evalChain_excisiveCupProduct_mk`: its value on a chain whose boundary is the
  sum of a chain carried by `S` and a chain carried by `T`.
* `AlgebraicTopology.forget_excisiveCupProduct`: in absolute cohomology it is the cup product.
* `AlgebraicTopology.map_excisiveCupProduct`: naturality.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X]
  {A B C : Type v} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]

variable (m : A →ₗ[R] B →ₗ[R] C) {S T : Set X} (h : TopCat.IsExcisiveCouple S T) {p q : ℕ}

/-- The product of the classes of relative cocycles `φ` of `(X, S)` and `ψ` of `(X, T)` is the class
of every relative cocycle `χ` of `(X, S ∪ T)` that differs from the cup product `φ ⌣ ψ` by the
coboundary of a cochain vanishing on `S` and on `T`. -/
theorem excisiveCupProduct_mk (φ : relativeCocycles R X A S p) (ψ : relativeCocycles R X B T q)
    {χ : singularCochain X C (p + q)} (hχ : χ ∈ relativeCocycles R X C (S ∪ T) (p + q))
    {θ : singularCochain X C (p + q - 1)}
    (hθ : θ ∈ relativeCochains R X C S (p + q - 1) ⊓ relativeCochains R X C T (p + q - 1))
    (hd : singularCoboundaryTo R X C (p + q) θ = χ - cochainCup m p q φ.1 ψ.1) :
    excisiveCupProduct m h (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
      Submodule.Quotient.mk ⟨χ, hχ⟩ := by
  have key : (Submodule.Quotient.mk (Submodule.inclusion
      (relativeCocycles_union_le_triadCocycles (p + q)) ⟨χ, hχ⟩) :
        triadCohomology R X C S T (p + q)) =
      Submodule.Quotient.mk ⟨cochainCup m p q φ.1 ψ.1, cochainCup_mem_triadCocycles m φ.2 ψ.2⟩ :=
    (Submodule.Quotient.eq _).2 (mem_triadCoboundaries_iff.2 ⟨θ, hθ, hd⟩)
  rw [excisiveCupProduct, LinearMap.compr₂_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_eq]
  exact key.symm

/-- Every such product is the class of such a relative cocycle. -/
theorem exists_excisiveCupProduct_mk (φ : relativeCocycles R X A S p)
    (ψ : relativeCocycles R X B T q) :
    ∃ (χ : singularCochain X C (p + q)) (hχ : χ ∈ relativeCocycles R X C (S ∪ T) (p + q)),
      (∃ θ ∈ relativeCochains R X C S (p + q - 1) ⊓ relativeCochains R X C T (p + q - 1),
        singularCoboundaryTo R X C (p + q) θ = χ - cochainCup m p q φ.1 ψ.1) ∧
      excisiveCupProduct m h (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
        Submodule.Quotient.mk ⟨χ, hχ⟩ := by
  obtain ⟨c, hc⟩ := (triadCohomology.bijective_ofUnion_of_isExcisiveCouple h (p + q)).2
    (Submodule.Quotient.mk ⟨cochainCup m p q φ.1 ψ.1, cochainCup_mem_triadCocycles m φ.2 ψ.2⟩ :
      triadCohomology R X C S T (p + q))
  obtain ⟨χ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨θ, hθ, hd⟩ := mem_triadCoboundaries_iff.1 ((Submodule.Quotient.eq _).1 hc)
  exact ⟨χ, χ.2, ⟨θ, hθ, hd⟩, excisiveCupProduct_mk m h φ ψ χ.2 hθ hd⟩

/-- The value of the product on a chain whose boundary is the sum of a chain carried by `S` and a
chain carried by `T` is the value of the cup product of the cocycles. -/
theorem evalChain_excisiveCupProduct_mk (φ : relativeCocycles R X A S p)
    (ψ : relativeCocycles R X B T q) (z : singularChain X (p + q))
    (hz : singularChainBoundary X (p + q) z ∈
      singularChainsIn X S (p + q - 1) ⊔ singularChainsIn X T (p + q - 1)) :
    relativeCohomology.evalChain R C z (singularChainsIn_sup_le_union S T _ hz)
        (excisiveCupProduct m h (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ)) =
      Finsupp.linearCombination ℤ (cochainCup m p q φ.1 ψ.1) z := by
  obtain ⟨χ, hχ, ⟨θ, hθ, hd⟩, hprod⟩ := exists_excisiveCupProduct_mk m h φ ψ
  rw [hprod, relativeCohomology.evalChain_mk]
  exact linearCombination_eq_of_coboundaryTo_eq_sub hθ hd hz

/-- Forgetting the subsets sends the relative cup product of two classes to the cup product of their
images in the cohomology of `X`. -/
theorem forget_excisiveCupProduct (a : relativeCohomology R X A S p)
    (b : relativeCohomology R X B T q) :
    relativeCohomology.forget R X C (S ∪ T) (p + q) (excisiveCupProduct m h a b) =
      cupProductB m (relativeCohomology.forget R X A S p a)
        (relativeCohomology.forget R X B T q b) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  obtain ⟨χ, hχ, ⟨θ, -, hd⟩, hprod⟩ := exists_excisiveCupProduct_mk m h φ ψ
  have hb : ∀ (n : ℕ) (η : singularCochain X C (n - 1)),
      singularCoboundaryTo R X C n η ∈ singularCoboundariesB R X C n := by
    intro n η
    cases n with
    | zero => exact Submodule.zero_mem _
    | succ k => exact ⟨η, rfl⟩
  rw [hprod]
  refine (Submodule.Quotient.eq _).2 ?_
  change χ - cochainCup m p q φ.1 ψ.1 ∈ singularCoboundariesB R X C (p + q)
  rw [← hd]
  exact hb _ θ

/-- **Naturality.**  For a continuous map `f : X' → X` that maps `S'` into `S` and `T'` into `T`,
the pull-back of a relative cup product is the relative cup product of the pull-backs. -/
theorem map_excisiveCupProduct {X' : Type u} [TopologicalSpace X'] {S' T' : Set X'}
    (h' : TopCat.IsExcisiveCouple S' T') (f : C(X', X)) (hfS : Set.MapsTo f S' S)
    (hfT : Set.MapsTo f T' T) (a : relativeCohomology R X A S p)
    (b : relativeCohomology R X B T q) :
    relativeCohomology.map R C (p + q) f (hfS.union_union hfT) (excisiveCupProduct m h a b) =
      excisiveCupProduct m h' (relativeCohomology.map R A p f hfS a)
        (relativeCohomology.map R B q f hfT b) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  obtain ⟨χ, hχ, ⟨θ, hθ, hd⟩, hprod⟩ := exists_excisiveCupProduct_mk m h φ ψ
  have hnat : ∀ (n : ℕ) (η : singularCochain X C (n - 1)),
      singularCochainMap R C n f (singularCoboundaryTo R X C n η) =
        singularCoboundaryTo R X' C n (singularCochainMap R C (n - 1) f η) := by
    intro n η
    cases n with
    | zero => exact map_zero _
    | succ k => rfl
  rw [hprod, relativeCohomology.map_mk, relativeCohomology.map_mk, relativeCohomology.map_mk]
  refine (excisiveCupProduct_mk m h' _ _
    (relativeCocycleMap R C (p + q) f (hfS.union_union hfT) ⟨χ, hχ⟩).2
    (θ := singularCochainMap R C (p + q - 1) f θ)
    ⟨singularCochainMap_mem_relativeCochains_of_mapsTo R C _ f hfS hθ.1,
      singularCochainMap_mem_relativeCochains_of_mapsTo R C _ f hfT hθ.2⟩ ?_).symm
  rw [← hnat, hd, map_sub, singularCochainMap_cochainCup]
  rfl

end AlgebraicTopology
