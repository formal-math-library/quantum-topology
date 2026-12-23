import Canon.Lemmas.Tilting.Ribbon.RootBraiding
import Canon.Tilting.RibbonStructure

/-!
# The ribbon structure at a root of the parameter

Let `L (x, y)` be an integer for all weights `x`, `y`, and let `s` be a unit of a field `k`.  The
braiding of the R-matrix at `q = s ^ L` is defined over the algebraic closure of `k`
(`Tilting.IsRibbonStructure.IsBraiding`).  This file describes it over `k` itself.

## Main results

* `Tilting.IsRibbonStructure.isBraiding_iff_crossingMap`, `hom_eq_crossingMap`: it is the product
  formula for the R-matrix with the scalars `q^(x, y) = s ^ (L (x, y))`, followed by the exchange of
  the factors.
* `Tilting.IsRibbonStructure.IsBraiding.apply_tmul_of_maximal`: its value on a vector of maximal
  weight.
* `Tilting.IsRibbonStructure.isBraiding_index_iff`, `hom_val`: for the determinant `L = D` of the
  Cartan matrix it is `QuantumGroup.RestrictedUq.braiding`.
* `Tilting.IsRibbonStructure.index_iff`: the ribbon structure for `L = D`.
-/

universe v u

namespace Tilting.IsRibbonStructure

open QuantumGroup CategoryTheory MonoidalCategory

section Braiding

open TensorProduct

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k] {s : kˣ}
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [Module.Finite k V]
  [Module.Finite k W]

/-- **The braiding of the R-matrix at a root of the parameter.**  Let `L (x, y)` be an integer for
all weights `x`, `y`.  A linear map between the tensor products of two finite-dimensional
representations of type 1 at `q = s ^ L` is the braiding of the R-matrix exactly when it is the
product formula with the scalars `q^(x, y) = s ^ (L (x, y))`, followed by the exchange of the
factors. -/
theorem isBraiding_iff_crossingMap {L : ℤ}
    {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ L) →ₐ[k] Module.End k V}
    {σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ L) →ₐ[k] Module.End k W}
    (hC : C.IsFiniteType) (hρ : RestrictedUq.IsTypeOne ρ) (hσ : RestrictedUq.IsTypeOne σ)
    (hL : ∀ x y, C.index ∣ L * C.scaledWeightForm x y) {w : List I} (hw : C.IsLongestWord w)
    {f : V ⊗[k] W →ₗ[k] W ⊗[k] V} :
    IsBraiding s ρ σ w f ↔
      f = Export.crossingMap (fun x y => ((s ^ (L * C.scaledWeightForm x y / C.index) : kˣ) : k))
        (fun i => (s ^ L) ^ C.d i) ρ σ w :=
  forall_distrib_comp_baseChange_eq_iff hC hρ hσ hL hw

/-- The braiding of the R-matrix at `q = s ^ L` sends `m ⊗ u` to `q^(x, y) u ⊗ m = s ^ n u ⊗ m`,
where `n = L (x, y)`, for `m` of a weight `x` with no other weight of its representation above it
and `u` of weight `y`. -/
theorem IsBraiding.apply_tmul_of_maximal {L : ℤ}
    {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ L) →ₐ[k] Module.End k V}
    {σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ L) →ₐ[k] Module.End k W} {w : List I}
    {f : V ⊗[k] W →ₗ[k] W ⊗[k] V} (hf : IsBraiding s ρ σ w f) (hC : C.IsFiniteType)
    (hρ : RestrictedUq.IsTypeOne ρ) (hσ : RestrictedUq.IsTypeOne σ) (hw : C.IsLongestWord w)
    {x y : I → ℤ} {n : ℤ} (hn : C.index * n = L * C.scaledWeightForm x y) {m : V} {u : W}
    (hm : m ∈ RestrictedUq.weightSpace ρ x) (hu : u ∈ RestrictedUq.weightSpace σ y)
    (hmax : ∀ z : I → ℤ, RestrictedUq.weightSpace ρ z ≠ ⊥ →
      z - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → z = x) :
    f (m ⊗ₜ[k] u) = ((s ^ n : kˣ) : k) • (u ⊗ₜ[k] m) := by
  let K := AlgebraicClosure k
  obtain ⟨t, ht⟩ := exists_zpow_index_eq (C := C) hC (Units.map (algebraMap k K : k →* K) s)
  have e : AlgebraTensorModule.distribBaseChange k K W V ((1 : K) ⊗ₜ[k] f (m ⊗ₜ[k] u)) =
      (((t ^ L) ^ C.scaledWeightForm x y : Kˣ) : K) •
        ((1 : K) ⊗ₜ[k] u) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] m) :=
    (LinearMap.congr_fun (hf t ht) ((1 : K) ⊗ₜ[k] (m ⊗ₜ[k] u))).trans
      (braiding_apply_tmul_of_maximal hC (isTypeOne_extendScalars K (map_zpow_eq ht L) hρ)
        (isTypeOne_extendScalars K (map_zpow_eq ht L) hσ) hw
        (one_tmul_mem_weightSpace_extendScalars K (map_zpow_eq ht L) hm)
        (one_tmul_mem_weightSpace_extendScalars K (map_zpow_eq ht L) hu)
        fun z hz => hmax z (weightSpace_ne_bot_of_extendScalars K _ hρ hz))
  have e1 : (((t ^ L) ^ C.scaledWeightForm x y : Kˣ) : K) = algebraMap k K ((s ^ n : kˣ) : k) := by
    refine congrArg Units.val (?_ : (t ^ L) ^ C.scaledWeightForm x y =
      Units.map (algebraMap k K : k →* K) (s ^ n))
    rw [map_zpow, ← ht, ← zpow_mul, ← zpow_mul, hn]
  refine Module.FaithfullyFlat.tensorProduct_mk_injective (A := k) (B := K) _
    ((AlgebraTensorModule.distribBaseChange k K W V).injective (e.trans ?_))
  rw [e1, TensorProduct.mk_apply, TensorProduct.tmul_smul,
    ← algebraMap_smul K ((s ^ n : kˣ) : k) ((1 : K) ⊗ₜ[k] (u ⊗ₜ[k] m)), map_smul]
  rfl

/-- At `q = s ^ D`, `D` the determinant of the Cartan matrix, the braiding of the R-matrix is
`QuantumGroup.RestrictedUq.braiding`. -/
theorem isBraiding_index_iff
    {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V}
    {σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k W}
    (hC : C.IsFiniteType) (hρ : RestrictedUq.IsTypeOne ρ) (hσ : RestrictedUq.IsTypeOne σ)
    {w : List I} (hw : C.IsLongestWord w) {f : V ⊗[k] W →ₗ[k] W ⊗[k] V} :
    IsBraiding s ρ σ w f ↔ f = RestrictedUq.braiding C s ρ σ w :=
  forall_distrib_comp_baseChange_index_iff hC hρ hσ hw

end Braiding

-- The scalars of a representation are those of the Hopf algebra structure.
attribute [local instance 2000] Bialgebra.toAlgebra

variable {I : Type v} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  [hC : Fact C.IsFiniteType]

section Root

variable {s : kˣ} {L : ℤ} [H : HopfAlgebra k (RestrictedUq (RootDatum.rootLattice C) k (s ^ L))]
  [hH : Fact (H =
    RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k (s ^ L) Fact.out)]
  {T : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ L)))}
  [hT : Fact (T = tiltingModules C (s ^ L))]
  {c : ∀ X Y : T.FullSubcategory, X ⊗ Y ≅ Y ⊗ X} {θ : 𝟭 T.FullSubcategory ≅ 𝟭 T.FullSubcategory}

omit [DecidableEq I] in
/-- A tilting module is of type 1. -/
theorem isTypeOne_action (X : T.FullSubcategory) : RestrictedUq.IsTypeOne (action X.obj) :=
  ((congrFun hT.out X.obj).mp X.property).1

/-- The isomorphisms of the ribbon structure at `q = s ^ L` are the product formula for the R-matrix
with the scalars `q^(x, y) = s ^ (L (x, y))`, followed by the exchange of the factors. -/
theorem hom_eq_crossingMap (h : IsRibbonStructure C s c θ) {w : List I} (hw : C.IsLongestWord w)
    (X Y : T.FullSubcategory) :
    (c X Y).hom.hom.1 =
      Export.crossingMap (fun x y => ((s ^ (L * C.scaledWeightForm x y / C.index) : kˣ) : k))
        (fun i => (s ^ L) ^ C.d i) (action X.obj) (action Y.obj) w :=
  (isBraiding_iff_crossingMap hC.out (isTypeOne_action X) (isTypeOne_action Y) h.1.1.2 hw).1
    (h.1.2 w hw X Y)

end Root

section Index

variable {s : kˣ} [H : HopfAlgebra k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))]
  [hH : Fact (H =
    RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k (s ^ C.index) Fact.out)]
  {T : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index)))}
  [hT : Fact (T = tiltingModules C (s ^ C.index))]
  {c : ∀ X Y : T.FullSubcategory, X ⊗ Y ≅ Y ⊗ X} {θ : 𝟭 T.FullSubcategory ≅ 𝟭 T.FullSubcategory}

/-- At `q = s ^ D` the isomorphisms of the ribbon structure are the braiding of the restricted
quantum group. -/
theorem hom_val (h : IsRibbonStructure C s c θ) {w : List I} (hw : C.IsLongestWord w)
    (X Y : T.FullSubcategory) :
    (c X Y).hom.hom.1 = RestrictedUq.braiding C s (action X.obj) (action Y.obj) w :=
  (isBraiding_index_iff hC.out (isTypeOne_action X) (isTypeOne_action Y) hw).1 (h.1.2 w hw X Y)

/-- **The ribbon structure for the determinant of the Cartan matrix.**  At `q = s ^ D` isomorphisms
`c X Y` and an automorphism `θ` of the identity functor are the ribbon structure exactly when
`c X Y` is the braiding of the restricted quantum group along every reduced word of the longest
element and `θ` is the curl of `c`. -/
theorem index_iff :
    letI := Hopf.FDRep.pivotalCategory
      (FurtherTheory.isPivotalElem_K_twoRho_of_eq (C := C) Fact.out hH.out)
    IsRibbonStructure C s c θ ↔
      (∀ w : List I, C.IsLongestWord w → ∀ X Y : T.FullSubcategory, (c X Y).hom.hom.1 =
        RestrictedUq.braiding C s (action X.obj) (action Y.obj) w) ∧
      ∀ X : T.FullSubcategory, θ.hom.app X = ObjectProperty.homMk
        ((ρ_ X.obj).inv ≫ X.obj ◁ η_ X.obj X.objᘁ ≫ (α_ X.obj X.obj X.objᘁ).inv ≫
          (c X X).hom.hom ▷ X.objᘁ ≫ (α_ X.obj X.obj X.objᘁ).hom ≫
          X.obj ◁ ((PivotalCategoryB.pivotalIso X.obj).hom ▷ X.objᘁ ≫ ε_ X.objᘁ (X.objᘁ)ᘁ) ≫
            (ρ_ X.obj).hom) :=
  ⟨fun h => ⟨fun _ hw X Y => h.hom_val hw X Y, h.2⟩, fun h =>
    ⟨⟨⟨C.index_pos hC.out, fun _ _ => dvd_mul_right _ _⟩, fun w hw X Y =>
      (isBraiding_index_iff hC.out (isTypeOne_action X) (isTypeOne_action Y) hw).2 (h.1 w hw X Y)⟩,
      h.2⟩⟩

end Index

end Tilting.IsRibbonStructure
