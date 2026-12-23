/-
Tests for the relative cap product.
-/
import Canon.AlgebraicTopology.CapProduct
import Canon.Lemmas.AlgebraicTopology.CapPush
import Canon.Lemmas.AlgebraicTopology.RelChainClassMap
import Canon.Lemmas.ComparisonTheorems.ThurstonNorm.Annulus
import Canon.Lemmas.FurtherTheory.Lasagna.BoundaryClass
import Canon.Lemmas.FurtherTheory.Lasagna.RelativeEmpty
import Canon.Lemmas.Links2.FundamentalChain
import Canon.Lemmas.RelativeCohomology.CapCycle
import Canon.Manifold3.ThurstonSeminorm.RelativeCapProduct

/-!
# Tests for the relative cap product

* the cap product of the classes of a cocycle `α` and of a chain `μ` with boundary in `A` is the
  class of `α ∩ μ`, so that it exists, is unique and is additive in both variables;
* the unit class fixes every class, a relative cocycle `ψ` takes on `α ∩ μ` the value of `ψ ⌣ α` on
  `μ`, and the cap product is natural for maps of pairs;
* modulo the empty set it is the cap product of absolute classes, and it is compatible with the map
  to relative homology and with the boundary;
* on the annulus modulo its boundary, the winding number and the class of the annulus have the class
  of an arc from the inner to the outer circle as cap product, with this sign.
-/

namespace ComparisonTheorems.ThurstonNorm.RelativeCapProductSanity

open AlgebraicTopology CategoryTheory Set

universe u

variable {X : Type u} [TopologicalSpace X] {A : Set X} {p q : ℕ}
  {γ γ' : singularCohomologyB ℤ X ℤ q}
  {w w' : relativeHomology ℤ (univ : Set X) A (subset_univ A) (p + q)}
  {y y' : relativeHomology ℤ (univ : Set X) A (subset_univ A) p}

/-- The cap product with a chain carried by `A` is carried by `A`. -/
theorem capChain_mem (α : singularCochain X ℤ q) {n : ℕ} {c : singularChain X n}
    (hc : c ∈ singularChainsIn X A n) : capChain p q n α c ∈ singularChainsIn X A p := by
  rw [capChain, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun σ hσ => Submodule.smul_mem _ _ ?_
  refine single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) _
  rw [SingularSimplex.toMap_map_op_apply]
  exact (mem_singularChainsIn_iff c).1 hc σ hσ _

/-- The cap product of a cocycle with a cycle modulo `A` is a cycle modulo `A`. -/
theorem boundary_capChain_mem {α : singularCochain X ℤ q} (hα : singularCoboundary ℤ X ℤ q α = 0)
    {μ : singularChain X (p + q)}
    (hμ : singularChainBoundary X (p + q) μ ∈ singularChainsIn X A (p + q - 1)) :
    singularChainBoundary X p (capChain p q (p + q) α μ) ∈ singularChainsIn X A (p - 1) := by
  cases p with
  | zero => exact Submodule.zero_mem _
  | succ p =>
    rw [singularChainBoundary_capChain p q _ (by omega) α μ, hα, capChain_zero_left, smul_zero,
      add_zero]
    exact capChain_mem α hμ

/-- Cohomologous cocycles and cycles modulo `A` with one class have cap products with one
class. -/
theorem relChainClass_capChain_eq {α α' : singularCochain X ℤ q}
    (hα : singularCoboundary ℤ X ℤ q α = 0) (hα' : singularCoboundary ℤ X ℤ q α' = 0)
    (h : α - α' ∈ singularCoboundariesB ℤ X ℤ q) {μ μ' : singularChain X (p + q)}
    (hμ : singularChainBoundary X (p + q) μ ∈ singularChainsIn X A (p + q - 1))
    (hμ' : singularChainBoundary X (p + q) μ' ∈ singularChainsIn X A (p + q - 1))
    (hw : relChainClass A (p + q) μ = relChainClass A (p + q) μ') :
    relChainClass A p (capChain p q (p + q) α μ) =
      relChainClass A p (capChain p q (p + q) α' μ') := by
  refine relChainClass_eq_of_homologousRel (boundary_capChain_mem hα hμ) ?_
  have h1 : HomologousRel A (capChain p q (p + q) α' μ) (capChain p q (p + q) α' μ') := by
    obtain ⟨v, u, hu, hv⟩ :=
      Published2.FundamentalChain.homologousRel_of_relChainClass_eq (n := p + q) hμ hμ' hw
    refine ⟨capChain (p + 1) q (p + q + 1) α' v, capChain p q (p + q) α' u, capChain_mem α' hu, ?_⟩
    rw [← capChain_singularChainBoundary p q (p + q + 1) (by omega) α' hα' v, ← map_sub, ← map_sub]
    exact congrArg _ hv
  refine HomologousRel.trans ?_ h1
  cases q with
  | zero =>
    rw [sub_eq_zero.1 (mem_singularCoboundaries_zero.1 h)]
    exact HomologousRel.refl _ _
  | succ r =>
    obtain ⟨m, hm⟩ := mem_singularCoboundaries_succ.1 h
    have h2 := singularChainBoundary_capChain p r (p + (r + 1)) rfl m μ
    rw [hm, capChain_sub_left] at h2
    refine ⟨(-1 : ℤ) ^ p • capChain (p + 1) r (p + (r + 1)) m μ,
      -((-1 : ℤ) ^ p • capChain p r (p + (r + 1) - 1) m
        (singularChainBoundary X (p + (r + 1)) μ)),
      Submodule.neg_mem _ (Submodule.smul_mem _ _ (capChain_mem m hμ)), ?_⟩
    have h3 : (-1 : ℤ) ^ (p + (p + 1)) = -1 := Odd.neg_one_pow ⟨p, by ring⟩
    rw [map_smul, h2, smul_add, smul_smul, ← pow_add, h3]
    module

/-- **The cap product of classes is that of any representatives**: a cocycle `α` and a chain `μ`
with boundary in `A`. -/
theorem isRelativeCapProduct_mk_iff (α : singularCocyclesB ℤ X ℤ q) {μ : singularChain X (p + q)}
    (hμ : singularChainBoundary X (p + q) μ ∈ singularChainsIn X A (p + q - 1)) :
    IsRelativeCapProduct (Submodule.Quotient.mk α) (relChainClass A (p + q) μ) y ↔
      relChainClass A p (capChain p q (p + q) (α : singularCochain X ℤ q) μ) = y := by
  refine ⟨?_, fun h => ⟨α, μ, rfl, hμ, rfl, h⟩⟩
  rintro ⟨α', μ', hα, hμ', hw, rfl⟩
  exact relChainClass_capChain_eq (mem_singularCocycles.1 α.2) (mem_singularCocycles.1 α'.2)
    (singularCohomologyB.mk_eq_mk_iff.1 hα.symm) hμ hμ' hw.symm

/-- Any two classes have exactly one cap product. -/
theorem existsUnique_isRelativeCapProduct (γ : singularCohomologyB ℤ X ℤ q)
    (w : relativeHomology ℤ (univ : Set X) A (subset_univ A) (p + q)) :
    ∃! y : relativeHomology ℤ (univ : Set X) A (subset_univ A) p, IsRelativeCapProduct γ w y := by
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ γ
  obtain ⟨μ, hμ, rfl⟩ := Published2.FundamentalChain.exists_relChainClass_eq A (p + q) w
  exact ⟨_, (isRelativeCapProduct_mk_iff α hμ).2 rfl,
    fun _ h => ((isRelativeCapProduct_mk_iff α hμ).1 h).symm⟩

/-- Additivity in the cohomology class. -/
theorem isRelativeCapProduct_add_left (h : IsRelativeCapProduct γ w y)
    (h' : IsRelativeCapProduct γ' w y') : IsRelativeCapProduct (γ + γ') w (y + y') := by
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ γ
  obtain ⟨α', rfl⟩ := Submodule.Quotient.mk_surjective _ γ'
  obtain ⟨μ, hμ, rfl⟩ := Published2.FundamentalChain.exists_relChainClass_eq A (p + q) w
  rw [isRelativeCapProduct_mk_iff α hμ] at h
  rw [isRelativeCapProduct_mk_iff α' hμ] at h'
  refine (isRelativeCapProduct_mk_iff (α + α') hμ).2 ?_
  rw [← h, ← h', ← relChainClass_add (boundary_capChain_mem (mem_singularCocycles.1 α.2) hμ)
    (boundary_capChain_mem (mem_singularCocycles.1 α'.2) hμ), ← capChain_add_left]
  rfl

/-- Additivity in the homology class. -/
theorem isRelativeCapProduct_add_right (h : IsRelativeCapProduct γ w y)
    (h' : IsRelativeCapProduct γ w' y') : IsRelativeCapProduct γ (w + w') (y + y') := by
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ γ
  obtain ⟨μ, hμ, rfl⟩ := Published2.FundamentalChain.exists_relChainClass_eq A (p + q) w
  obtain ⟨μ', hμ', rfl⟩ := Published2.FundamentalChain.exists_relChainClass_eq A (p + q) w'
  rw [isRelativeCapProduct_mk_iff α hμ] at h
  rw [isRelativeCapProduct_mk_iff α hμ'] at h'
  have hs : singularChainBoundary X (p + q) (μ + μ') ∈ singularChainsIn X A (p + q - 1) := by
    rw [map_add]
    exact Submodule.add_mem _ hμ hμ'
  rw [← relChainClass_add hμ hμ', isRelativeCapProduct_mk_iff α hs, map_add,
    relChainClass_add (boundary_capChain_mem (mem_singularCocycles.1 α.2) hμ)
      (boundary_capChain_mem (mem_singularCocycles.1 α.2) hμ'), h, h']

/-- The unit class fixes every class. -/
theorem isRelativeCapProduct_one_iff {d : ℕ} (h1 : (fun _ => (1 : ℤ)) ∈ singularCocyclesB ℤ X ℤ 0)
    {w y : relativeHomology ℤ (univ : Set X) A (subset_univ A) d} :
    IsRelativeCapProduct (q := 0) (Submodule.Quotient.mk ⟨fun _ => 1, h1⟩) w y ↔ w = y := by
  obtain ⟨μ, hμ, rfl⟩ := Published2.FundamentalChain.exists_relChainClass_eq A d w
  refine (isRelativeCapProduct_mk_iff (q := 0) _ hμ).trans ?_
  rw [show capChain d 0 (d + 0) (fun _ => (1 : ℤ)) μ = μ from capChain_const_one d μ]

/-- The cap product is adjoint to the cup product: a relative cocycle `ψ` takes on `α ∩ μ` the value
of `ψ ⌣ α` on `μ`. -/
theorem linearCombination_eq_of_isRelativeCapProduct (α : singularCocyclesB ℤ X ℤ q)
    {μ : singularChain X (p + q)}
    (hμ : singularChainBoundary X (p + q) μ ∈ singularChainsIn X A (p + q - 1))
    {ν : singularChain X p} (hν : singularChainBoundary X p ν ∈ singularChainsIn X A (p - 1))
    (h : IsRelativeCapProduct (Submodule.Quotient.mk α) (relChainClass A (p + q) μ)
      (relChainClass A p ν)) (ψ : relativeCocycles ℤ X ℤ A p) :
    Finsupp.linearCombination ℤ (ψ : singularCochain X ℤ p) ν =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) p q
        (ψ : singularCochain X ℤ p) (α : singularCochain X ℤ q)) μ := by
  obtain ⟨v, u, hu, hv⟩ := Published2.FundamentalChain.homologousRel_of_relChainClass_eq
    (boundary_capChain_mem (mem_singularCocycles.1 α.2) hμ) hν
    ((isRelativeCapProduct_mk_iff α hμ).1 h)
  rw [linearCombination_eq_of_mem_relativeCocycles ψ.2 hu hv,
    linearCombination_capChain_eq_cochainCupAux, cochainCup_eq_cochainCupAux]

/-- Naturality for a map of pairs `f`: `f_* (f^* γ ∩ w) = γ ∩ f_* w`. -/
theorem isRelativeCapProduct_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X}
    {B : Set Y} (f : C(X, Y)) (hf : MapsTo f A B) {γ : singularCohomologyB ℤ Y ℤ q}
    {w : relativeHomology ℤ (univ : Set X) A (subset_univ A) (p + q)}
    {y : relativeHomology ℤ (univ : Set X) A (subset_univ A) p}
    (h : IsRelativeCapProduct (singularCohomologyB.map ℤ ℤ q f γ) w y) :
    IsRelativeCapProduct γ
      ((relativeHomology.map ℤ f (subset_univ A) (subset_univ B) (mapsTo_univ f univ) hf
        (p + q)).hom w)
      ((relativeHomology.map ℤ f (subset_univ A) (subset_univ B) (mapsTo_univ f univ) hf
        p).hom y) := by
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ γ
  obtain ⟨μ, hμ, rfl⟩ := Published2.FundamentalChain.exists_relChainClass_eq A (p + q) w
  have hα := mem_singularCocycles.1 (singularCocycleMap ℤ ℤ q f α).2
  obtain rfl := (isRelativeCapProduct_mk_iff (singularCocycleMap ℤ ℤ q f α) hμ).1 h
  rw [map_relChainClass f hf hμ, map_relChainClass f hf (boundary_capChain_mem hα hμ)]
  refine (isRelativeCapProduct_mk_iff α ?_).2
    (congrArg _ (capChain_singularChainPush p q (p + q) f α μ))
  rw [singularChainBoundary_singularChainPush]
  exact singularChainPush_mem_singularChainsIn _ f hf hμ

section Absolute

variable {X : Type} [TopologicalSpace X] {A : Set X} {γ : singularCohomologyB ℤ X ℤ q}
  {w : (singularHomologyB ℤ (p + q)).obj (TopCat.of X)}
  {y : (singularHomologyB ℤ p).obj (TopCat.of X)}

/-- A cycle of the singular chain complex has no boundary as a finite chain. -/
theorem boundary_iCycles {n : ℕ} (c : (singularChainComplexB ℤ X).cycles n) :
    singularChainBoundary X n (singularChainLinearEquivFinsupp ℤ X n
      (((singularChainComplexB ℤ X).iCycles n).hom c)) = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    refine (LinearMap.congr_fun
      (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := X) n) _).trans ?_
    show singularChainLinearEquivFinsupp ℤ X n _ = 0
    refine (congrArg _ ?_).trans (map_zero _)
    exact congrArg (fun f => f.hom c) ((singularChainComplexB ℤ X).iCycles_d (n + 1) n)

/-- The class of a cycle, taken modulo `A`, is the class of its chain modulo `A`. -/
theorem toRelative_cycleClass {n : ℕ} {z : singularChain X n}
    (hz : singularChainBoundary X n z = 0) :
    (ZeroSetChart.toRelative ℤ A n).hom (cycleClass ℤ (singularChainComplexB ℤ X) n
      ((singularChainLinearEquivFinsupp ℤ X n).symm z)) = relChainClass A n z := by
  have h := isCycle_singularChainLinearEquivFinsupp_symm z hz
  rw [ZeroSetChart.toRelative, ModuleCat.hom_comp, LinearMap.comp_apply,
    homologyMap_cycleClass ℤ _ _ _ h,
    relativeHomology.fromAbsolute_cycleClass ℤ _ _ _ _ _ (isCycle_map ℤ _ _ _ h)]
  rfl

/-- The class of a cycle is that of its chain. -/
theorem homologyπ_eq {n : ℕ} (c : (singularChainComplexB ℤ X).cycles n) :
    ((singularChainComplexB ℤ X).homologyπ n).hom c = cycleClass ℤ (singularChainComplexB ℤ X) n
      (((singularChainComplexB ℤ X).iCycles n).hom c) := by
  have h : IsCycle ℤ (singularChainComplexB ℤ X) n
      (((singularChainComplexB ℤ X).iCycles n).hom c) := by
    have h2 := (singularChainComplexB ℤ X).iCycles_d n ((ComplexShape.down ℕ).next n)
    exact congrArg (fun f => f.hom c) h2
  rw [cycleClass_of_isCycle ℤ n _ h]
  congr 1
  apply (ModuleCat.mono_iff_injective ((singularChainComplexB ℤ X).iCycles n)).1 inferInstance
  rw [iCycles_moduleCatCyclesIso_inv]

/-- The cap product of absolute classes, taken modulo `A`. -/
theorem isRelativeCapProduct_toRelative (h : IsCapProduct γ w y) :
    IsRelativeCapProduct γ ((ZeroSetChart.toRelative ℤ A (p + q)).hom w)
      ((ZeroSetChart.toRelative ℤ A p).hom y) := by
  obtain ⟨α, c, rfl, rfl, rfl⟩ := h
  have h1 := boundary_iCycles c
  set μ := singularChainLinearEquivFinsupp ℤ X (p + q)
    (((singularChainComplexB ℤ X).iCycles (p + q)).hom c) with hμ
  have h2 := singularChainBoundary_capChain_eq_zero p q (p + q) rfl
    (α : singularCochain X ℤ q) (mem_singularCocycles.1 α.2) μ h1
  rw [toRelative_cycleClass h2, homologyπ_eq, ← (singularChainLinearEquivFinsupp ℤ X
    (p + q)).symm_apply_apply (((singularChainComplexB ℤ X).iCycles (p + q)).hom c), ← hμ,
    toRelative_cycleClass h1]
  exact ⟨α, μ, rfl, h1 ▸ Submodule.zero_mem _, rfl, rfl⟩

/-- Modulo the empty set the relative cap product is the absolute one. -/
theorem isRelativeCapProduct_empty_iff :
    IsRelativeCapProduct γ ((ZeroSetChart.toRelative ℤ (∅ : Set X) (p + q)).hom w)
      ((ZeroSetChart.toRelative ℤ (∅ : Set X) p).hom y) ↔ IsCapProduct γ w y := by
  refine ⟨fun h => ?_, isRelativeCapProduct_toRelative⟩
  obtain ⟨α, hα⟩ := Submodule.Quotient.mk_surjective _ γ
  obtain ⟨c, hc⟩ := (ModuleCat.epi_iff_surjective _).1
    (inferInstance : Epi ((singularChainComplexB ℤ X).homologyπ (p + q))) w
  have h1 : IsCapProduct γ w _ := ⟨α, c, hα, hc, rfl⟩
  have h2 := (existsUnique_isRelativeCapProduct γ _).unique h (isRelativeCapProduct_toRelative h1)
  rwa [ZeroSetChart.injective_toRelative p h2]

/-- The boundary of a cap product, in the degrees of a class of degree one and a 3-manifold modulo
its boundary: `∂(γ ∩ w) = γ|_A ∩ ∂w`. -/
theorem isCapProduct_boundary {γ : singularCohomologyB ℤ X ℤ 1}
    {w : relativeHomology ℤ (univ : Set X) A (subset_univ A) 3}
    {y : relativeHomology ℤ (univ : Set X) A (subset_univ A) 2}
    (h : IsRelativeCapProduct (p := 2) (q := 1) γ w y) :
    IsCapProduct (p := 1) (q := 1)
      (singularCohomologyB.map ℤ ℤ 1 (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) γ)
      ((relativeHomology.boundary ℤ univ A (subset_univ A) 2).hom w)
      ((relativeHomology.boundary ℤ univ A (subset_univ A) 1).hom y) := by
  obtain ⟨α, μ, rfl, ⟨b, hb⟩, rfl, rfl⟩ := h
  have hb' : singularChainBoundary X 3 μ =
      singularChainPush 2 (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) b := hb.symm
  have h0 : singularChainBoundary A 2 b = 0 := by
    apply singularChainPush_injective 1 (f := (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)))
      Subtype.val_injective
    rw [map_zero]
    refine (singularChainBoundary_singularChainPush 2 _ b).symm.trans ?_
    rw [← hb']
    exact singularChainBoundary_singularChainBoundary 1 μ
  have h1 : singularChainBoundary X 2 (capChain 2 1 3 (α : singularCochain X ℤ 1) μ) =
      singularChainPush 1 (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X))
        (capChain 1 1 2 (singularCochainMap ℤ ℤ 1 ⟨Subtype.val, continuous_subtype_val⟩
          (α : singularCochain X ℤ 1)) b) := by
    rw [← capChain_singularChainPush, ← hb']
    exact (capChain_singularChainBoundary 1 1 3 rfl _ (mem_singularCocycles.1 α.2) μ).symm
  have h2 := boundary_relChainClass hb'
  have h3 := boundary_relChainClass h1
  obtain ⟨c, hc, hcl⟩ := exists_cycles_iCycles_eq_symm b h0
  refine ⟨singularCocycleMap ℤ ℤ 1 ⟨Subtype.val, continuous_subtype_val⟩ α, c, rfl,
    hcl.trans h2.symm, h3.trans ?_⟩
  rw [hc, LinearEquiv.apply_symm_apply]
  rfl

end Absolute

section Annulus

open Annulus SingularSimplex

/-- **The annulus modulo its boundary.**  The cap product of the winding number around the annulus
with the class of the annulus is the class of an arc from the inner to the outer circle, and not
that of another multiple of the arc. -/
theorem isRelativeCapProduct_annulus_iff (a : ℤ) :
    IsRelativeCapProduct (p := 1) (q := 1) (Submodule.Quotient.mk winding)
      (relChainClass ends 2 chain) (relChainClass ends 1 (Finsupp.single (ofPath arc) a)) ↔
        a = 1 := by
  refine (isRelativeCapProduct_mk_iff (p := 1) (q := 1) winding boundary_chain_mem).trans ?_
  rw [capChain_winding_chain]
  exact ⟨fun h => (eq_of_relChainClass_arc h).symm, fun h => h ▸ rfl⟩

end Annulus

end ComparisonTheorems.ThurstonNorm.RelativeCapProductSanity
