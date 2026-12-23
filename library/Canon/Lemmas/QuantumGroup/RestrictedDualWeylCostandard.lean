/-
Dual Weyl modules of the restricted quantum group as duals of Weyl modules.
-/
import Canon.Lemmas.QuantumGroup.RestrictedDualWeylBound
import Canon.Lemmas.QuantumGroup.RestrictedDualWeylDominant
import Canon.Lemmas.QuantumGroup.RestrictedTypeOneSubmodule
import Canon.Lemmas.Tilting.General.Costandard
import Canon.Tilting.Basic

/-!
# Dual Weyl modules are duals of Weyl modules

Let `U` be the restricted quantum group of a Cartan datum of finite type at a unit `ζ` of a field
`k` of characteristic zero, `I(x)` the module coinduced from the character `x` of the negative
quantum Borel subalgebra, `∇(x)` the dual Weyl module inside it, and `Δ(y)` the Weyl module of
highest weight `y`, whose dual `Δ(y)*` is a `U`-module through the antipode.

* `CoinducedModule.ofDualWeylModule`: a vector `u` of `Δ(y)` of weight `-x` that the divided
  powers `F_i^(r)`, `r ≠ 0`, kill gives the homomorphism `φ ↦ (a ↦ (a • φ) u)` from `Δ(y)*` to
  `I(x)`; it is injective when `u` generates `Δ(y)`
  (`CoinducedModule.ofDualWeylModule_injective`), and its image lies in `∇(x)`.
* `dualWeylModule_eq_range`: when moreover `Δ(x)` and `Δ(y)` have the same dimension, its
  image is `∇(x)`, by comparison of dimensions.
* `exists_linearEquiv_dualWeylModule`: for a dominant weight `x`, the dual Weyl module `∇(x)` is
  isomorphic to `Δ(y)*` for the dominant weight `y` with `Δ(y) ≅ Δ(x)^ω`, where `ω` is the
  Chevalley involution.
* `exists_mem_dualWeylModule_eval_eq_one`: for a dominant weight `x`, a map of `∇(x)` takes
  the value `1` at `1`.
* `finrank_dualWeylModule`: `∇(x)` has the dimension of `Δ(x)`.
* `finite_dualWeylModule`, `isTypeOne_dualWeylModule`: `∇(x)` is finite-dimensional and of
  type 1, for every weight `x`.
-/

namespace QuantumGroup

namespace RestrictedUq

open DualWeylModule

open Tilting

namespace DualWeylModule.CoinducedModule

section Def

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] [Algebra ℚ k] {ζ : kˣ}
  {x : I → ℤ}

/-- Let `V` be a finite-dimensional representation of type 1 and `u` a vector of `V` of weight
`-x` that the divided powers `F_i^(r)`, `r ≠ 0`, kill.  The linear map from the dual of `V` to
the module coinduced from the character `x` that sends a functional `φ` to the map
`a ↦ (a • φ) u = φ (S a • u)`, where `S` is the antipode. -/
noncomputable def ofDualRep {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V} (hρ : IsTypeOne ρ)
    {u : V} (hu : u ∈ weightSpace ρ (-x))
    (hF : ∀ i (r : ℕ), r ≠ 0 → ρ (F (RootDatum.rootLattice C) k ζ i r) u = 0) :
    Module.Dual k V →ₗ[k] CoinducedModule C k ζ x :=
  liftRep (Hopf.dualRep ρ) (LinearMap.applyₗ u)
    (fun i r hr φ => by
      change φ (ρ (HopfAlgebra.antipode k (F (RootDatum.rootLattice C) k ζ i r)) u) = 0
      rw [antipode_F, map_smul, LinearMap.smul_apply, map_mul, Module.End.mul_apply, hF i r hr,
        map_zero, smul_zero, map_zero])
    (hρ.dualRep.apply_K_apply_of_forall_ne fun z hz φ hφ =>
      show φ u = 0 from apply_eq_zero_of_mem_weightSpace_dualRep hφ hu (by rwa [neg_neg]))
    (hρ.dualRep.apply_kBinomial_apply_of_forall_ne fun z hz φ hφ =>
      show φ u = 0 from apply_eq_zero_of_mem_weightSpace_dualRep hφ hu (by rwa [neg_neg]))

section Rep

variable {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V} (hρ : IsTypeOne ρ)
  {u : V} (hu : u ∈ weightSpace ρ (-x))
  (hF : ∀ i (r : ℕ), r ≠ 0 → ρ (F (RootDatum.rootLattice C) k ζ i r) u = 0)

/-- The function `ofDualRep hρ hu hF φ` of the coinduced module sends `a` to the value of `φ` at `ρ
(S a) u`, where `S` is the antipode. -/
theorem ofDualRep_apply_apply (φ : Module.Dual k V)
    (a : RestrictedUq (RootDatum.rootLattice C) k ζ) :
    (ofDualRep hρ hu hF φ).1 a = φ (ρ (HopfAlgebra.antipode k a) u) :=
  rfl

/-- The map from the dual of a representation to the coinduced module is a homomorphism of
representations. -/
theorem isRepHom_ofDualRep :
    Hopf.IsRepHom (Hopf.dualRep ρ) (Algebra.lsmul k k (CoinducedModule C k ζ x) :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (CoinducedModule C k ζ x))
      (ofDualRep hρ hu hF) :=
  isRepHom_liftRep _ _ _ _ _

end Rep

variable {y : I → ℤ} [Module.Finite k (WeylModule C k ζ y)] {u : WeylModule C k ζ y}

/-- A vector `u` of weight `-x` of the Weyl module `Δ(y)` that the divided powers `F_i^(r)`,
`r ≠ 0`, kill gives a homomorphism from the dual of `Δ(y)` to the module coinduced from the
character `x`: it sends a functional `φ` to the map `a ↦ (a • φ) u`. -/
noncomputable def ofDualWeylModule
    (hu : u ∈ weightSpace (WeylModule.action C k ζ y) (-x))
    (hF : ∀ i (r : ℕ), r ≠ 0 →
      WeylModule.action C k ζ y (F (RootDatum.rootLattice C) k ζ i r) u = 0) :
    Tilting.DualWeylModule C k ζ y →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ]
      CoinducedModule C k ζ x where
  toFun φ := ofDualRep (WeylModule.isTypeOne C k ζ y) hu hF φ
  map_add' φ ψ := map_add (ofDualRep (WeylModule.isTypeOne C k ζ y) hu hF) φ ψ
  map_smul' a φ := LinearMap.congr_fun
    (isRepHom_ofDualRep (WeylModule.isTypeOne C k ζ y) hu hF a) φ

variable (hu : u ∈ weightSpace (WeylModule.action C k ζ y) (-x))
  (hF : ∀ i (r : ℕ), r ≠ 0 →
    WeylModule.action C k ζ y (F (RootDatum.rootLattice C) k ζ i r) u = 0)

/-- The value at `a` of the image of a functional `φ` is the value at `u` of `a • φ`, that is,
`φ (S a • u)` for the antipode `S`. -/
theorem ofDualWeylModule_apply_apply (φ : Module.Dual k (WeylModule C k ζ y))
    (a : RestrictedUq (RootDatum.rootLattice C) k ζ) :
    (ofDualWeylModule hu hF φ).1 a =
      φ (WeylModule.action C k ζ y (HopfAlgebra.antipode k a) u) :=
  rfl

/-- The image of the homomorphism from the dual of a Weyl module lies in the dual Weyl
module. -/
theorem range_ofDualWeylModule_le :
    LinearMap.range (ofDualWeylModule hu hF) ≤ DualWeylModule C k ζ x := by
  have hfinD : Module.Finite k (Tilting.DualWeylModule C k ζ y) := by
    delta Tilting.DualWeylModule
    infer_instance
  have hD : IsTypeOne (C := C) (ζ := ζ) (Algebra.lsmul k k (Tilting.DualWeylModule C k ζ y)) :=
    IsTypeOne.dualRep (WeylModule.isTypeOne C k ζ y)
  exact range_le_dualWeylModule hD _

end Def

section Injective

variable {I : Type*} [Fintype I] {C : CartanDatum I} {k : Type*} [Field k] [Algebra ℚ k]
  {ζ : kˣ} {x y : I → ℤ} [Module.Finite k (WeylModule C k ζ y)] {u : WeylModule C k ζ y}
  (hu : u ∈ weightSpace (WeylModule.action C k ζ y) (-x))
  (hF : ∀ i (r : ℕ), r ≠ 0 →
    WeylModule.action C k ζ y (F (RootDatum.rootLattice C) k ζ i r) u = 0)

/-- In finite type, the homomorphism from the dual of a Weyl module to the coinduced module is
injective when the vector `u` generates the Weyl module: the antipode is surjective. -/
theorem ofDualWeylModule_injective (hC : C.IsFiniteType)
    (hgen : ∀ w : WeylModule C k ζ y, ∃ a, WeylModule.action C k ζ y a u = w) :
    Function.Injective (ofDualWeylModule hu hF) := by
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  refine LinearMap.ext fun w => ?_
  obtain ⟨a, rfl⟩ := hgen w
  obtain ⟨c, rfl⟩ := antipode_surjective C ζ hC a
  exact (ofDualWeylModule_apply_apply hu hF φ c).symm.trans
    (congrArg (fun f : CoinducedModule C k ζ x => f.1 c) hφ)

end Injective

end DualWeylModule.CoinducedModule

section FiniteType

variable {I : Type*} [Fintype I] {C : CartanDatum I} {k : Type*} [Field k] [Algebra ℚ k]
  {ζ : kˣ} {x y : I → ℤ}

/-- In finite type over a field of characteristic zero: if a vector `u` of weight `-x` that the
divided powers `F_i^(r)`, `r ≠ 0`, kill generates the Weyl module `Δ(y)`, and `Δ(y)` has the
dimension of `Δ(x)`, then the dual Weyl module `∇(x)` is the image of the dual of `Δ(y)`. -/
theorem dualWeylModule_eq_range (hC : C.IsFiniteType) [Module.Finite k (WeylModule C k ζ y)]
    {u : WeylModule C k ζ y} (hu : u ∈ weightSpace (WeylModule.action C k ζ y) (-x))
    (hF : ∀ i (r : ℕ), r ≠ 0 →
      WeylModule.action C k ζ y (F (RootDatum.rootLattice C) k ζ i r) u = 0)
    (hgen : ∀ w : WeylModule C k ζ y, ∃ a, WeylModule.action C k ζ y a u = w)
    (hxy : Module.finrank k (WeylModule C k ζ x) = Module.finrank k (WeylModule C k ζ y)) :
    DualWeylModule C k ζ x = LinearMap.range (CoinducedModule.ofDualWeylModule hu hF) := by
  have hfinD : Module.Finite k (Tilting.DualWeylModule C k ζ y) := by
    delta Tilting.DualWeylModule
    infer_instance
  have hD : IsTypeOne (C := C) (ζ := ζ) (Algebra.lsmul k k (Tilting.DualWeylModule C k ζ y)) :=
    IsTypeOne.dualRep (WeylModule.isTypeOne C k ζ y)
  have hinj := CoinducedModule.ofDualWeylModule_injective hu hF hC hgen
  set Ψ := CoinducedModule.ofDualWeylModule hu hF with hΨ
  have hfinR : Module.Finite k (LinearMap.range Ψ) := finite_range Ψ
  have hrank : Module.finrank k (LinearMap.range Ψ) =
      Module.finrank k (WeylModule C k ζ y) := by
    rw [← LinearEquiv.finrank_eq
      ((LinearEquiv.ofInjective Ψ hinj).restrictScalars k)]
    exact Subspace.dual_finrank_eq
  refine le_antisymm (dualWeylModule_le fun N hfin h1 => ?_)
    (CoinducedModule.range_ofDualWeylModule_le hu hF)
  -- the sum of `N` and the image is finite-dimensional and of type 1
  have hfinS : Module.Finite k ↥(N ⊔ LinearMap.range Ψ) := finite_sup hfin hfinR
  have hle := finrank_le_finrank_weylModule hC (isTypeOne_sup h1 (isTypeOne_range hD Ψ))
  rw [hxy, ← hrank] at hle
  -- so it is the image
  let ι : LinearMap.range Ψ →ₗ[k] ↥(N ⊔ LinearMap.range Ψ) :=
    (Submodule.inclusion
      (le_sup_right : LinearMap.range Ψ ≤ N ⊔ LinearMap.range Ψ)).restrictScalars k
  have hι : Function.Injective ι :=
    Submodule.inclusion_injective (le_sup_right : LinearMap.range Ψ ≤ N ⊔ LinearMap.range Ψ)
  have hsurj : Function.Surjective ι :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm (LinearMap.finrank_le_finrank_of_injective hι) hle)).1 hι
  intro n hn
  obtain ⟨r, hr⟩ := hsurj ⟨n, (le_sup_left : N ≤ N ⊔ LinearMap.range Ψ) hn⟩
  have hrn : (r : CoinducedModule C k ζ x) = n := congrArg Subtype.val hr
  rw [← hrn]
  exact r.2

/-- In finite type over a field of characteristic zero, for a dominant weight `x` there are a
dominant weight `y`, an isomorphism from the Weyl module `Δ(y)` to the twist of `Δ(x)` by the
Chevalley involution, and a nonzero vector `u` of `Δ(y)` of weight `-x` that generates `Δ(y)`
and that the divided powers `F_i^(r)`, `r ≠ 0`, kill: the vector that the isomorphism sends to
the highest weight vector of `Δ(x)`. -/
theorem exists_lowestWeightVector_weylModule_comp_chevalley (hC : C.IsFiniteType)
    (hx : C.IsDominant x) :
    ∃ (y : I → ℤ) (e : WeylModule C k ζ y ≃ₗ[k] WeylModule C k ζ x) (u : WeylModule C k ζ y),
      C.IsDominant y ∧
      Hopf.IsRepHom (WeylModule.action C k ζ y)
        ((WeylModule.action C k ζ x).comp (chevalley (RootDatum.rootLattice C) k ζ))
        e.toLinearMap ∧
      e u = WeylModule.highestWeightVector C k ζ x ∧ u ≠ 0 ∧
      u ∈ weightSpace (WeylModule.action C k ζ y) (-x) ∧
      (∀ i (r : ℕ), r ≠ 0 →
        WeylModule.action C k ζ y (F (RootDatum.rootLattice C) k ζ i r) u = 0) ∧
      ∀ w : WeylModule C k ζ y, ∃ a, WeylModule.action C k ζ y a u = w := by
  obtain ⟨y, hy, e, he⟩ := exists_linearEquiv_weylModule_comp_chevalley C ζ hC hx
  refine ⟨y, e, e.symm (WeylModule.highestWeightVector C k ζ x), hy, he,
    e.apply_symm_apply _, ?_, ?_, ?_, ?_⟩
  · intro h0
    refine WeylModule.highestWeightVector_ne_zero_of_isDominant C ζ hC hx ?_
    rw [← e.apply_symm_apply (WeylModule.highestWeightVector C k ζ x), h0, map_zero]
  · have h1 := map_weightSpace_le he.symm (-x)
    rw [weightSpace_comp_chevalley, neg_neg] at h1
    exact h1 ⟨_, WeylModule.highestWeightVector_mem_weightSpace C k ζ x, rfl⟩
  · intro i r hr
    refine e.injective ?_
    have h1 := he.apply (F (RootDatum.rootLattice C) k ζ i r)
      (e.symm (WeylModule.highestWeightVector C k ζ x))
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, AlgHom.comp_apply,
      chevalley_F] at h1
    rw [h1, map_zero]
    exact WeylModule.E_smul_highestWeightVector C k ζ x i hr
  · intro w
    have hw : e w ∈ Submodule.span (RestrictedUq (RootDatum.rootLattice C) k ζ)
        {WeylModule.highestWeightVector C k ζ x} := by
      rw [WeylModule.span_highestWeightVector]
      exact Submodule.mem_top
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hw
    refine ⟨chevalley (RootDatum.rootLattice C) k ζ a, e.injective ?_⟩
    have h1 := he.apply (chevalley (RootDatum.rootLattice C) k ζ a)
      (e.symm (WeylModule.highestWeightVector C k ζ x))
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, AlgHom.comp_apply,
      chevalley_chevalley] at h1
    rw [h1, ← ha]
    rfl

/-- In finite type over a field of characteristic zero, the dual Weyl module `∇(x)` of a
dominant weight `x` is the dual of a Weyl module: it is isomorphic to the dual `Δ(y)*` of the
Weyl module of the dominant weight `y` for which `Δ(y)` is the twist of `Δ(x)` by the Chevalley
involution. -/
theorem exists_linearEquiv_dualWeylModule (hC : C.IsFiniteType) (hx : C.IsDominant x) :
    ∃ y : I → ℤ, C.IsDominant y ∧
      (∃ e : WeylModule C k ζ y ≃ₗ[k] WeylModule C k ζ x,
        Hopf.IsRepHom (WeylModule.action C k ζ y)
          ((WeylModule.action C k ζ x).comp (chevalley (RootDatum.rootLattice C) k ζ))
          e.toLinearMap) ∧
      Nonempty (Tilting.DualWeylModule C k ζ y ≃ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ]
        DualWeylModule C k ζ x) := by
  obtain ⟨y, e, u, hy, he, -, -, hu, hF, hgen⟩ :=
    exists_lowestWeightVector_weylModule_comp_chevalley (k := k) (ζ := ζ) hC hx
  have hfin := finite_weylModule C hC ζ hy
  have heq := dualWeylModule_eq_range hC hu hF hgen (LinearEquiv.finrank_eq e).symm
  exact ⟨y, hy, ⟨e, he⟩,
    ⟨(LinearEquiv.ofInjective _
      (CoinducedModule.ofDualWeylModule_injective hu hF hC hgen)).trans
      (LinearEquiv.ofEq _ _ heq.symm)⟩⟩

/-- In finite type over a field of characteristic zero, the dual Weyl module of a dominant
weight `x` contains a map with the value `1` at `1`. -/
theorem exists_mem_dualWeylModule_eval_eq_one (hC : C.IsFiniteType) (hx : C.IsDominant x) :
    ∃ f ∈ DualWeylModule C k ζ x, CoinducedModule.eval C k ζ x f = 1 := by
  obtain ⟨y, e, u, hy, -, -, hu0, hu, hF, -⟩ :=
    exists_lowestWeightVector_weylModule_comp_chevalley (k := k) (ζ := ζ) hC hx
  have hfin := finite_weylModule C hC ζ hy
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hu0
  refine ⟨CoinducedModule.ofDualWeylModule hu hF ((φ u)⁻¹ • φ),
    CoinducedModule.range_ofDualWeylModule_le hu hF ⟨_, rfl⟩, ?_⟩
  rw [CoinducedModule.eval_apply, CoinducedModule.ofDualWeylModule_apply_apply,
    HopfAlgebra.antipode_one, map_one, Module.End.one_apply, LinearMap.smul_apply, smul_eq_mul,
    inv_mul_cancel₀ hφ]

/-- In finite type over a field of characteristic zero, the dual Weyl module of a dominant
weight `x` has the dimension of the Weyl module of highest weight `x`. -/
theorem finrank_dualWeylModule (hC : C.IsFiniteType) (hx : C.IsDominant x) :
    Module.finrank k (DualWeylModule C k ζ x) = Module.finrank k (WeylModule C k ζ x) := by
  obtain ⟨y, hy, ⟨e, -⟩, ⟨g⟩⟩ := exists_linearEquiv_dualWeylModule (k := k) (ζ := ζ) hC hx
  have := finite_weylModule C hC ζ hy
  rw [← LinearEquiv.finrank_eq (g.restrictScalars k), ← LinearEquiv.finrank_eq e]
  exact Subspace.dual_finrank_eq

/-- In finite type over a field of characteristic zero, the dual Weyl module of a weight that
is not dominant has one element. -/
theorem subsingleton_dualWeylModule_of_not_isDominant (hC : C.IsFiniteType)
    (hx : ¬ C.IsDominant x) : Subsingleton (DualWeylModule C k ζ x) :=
  ⟨fun f g => Subtype.ext (by
    have hf := (dualWeylModule_eq_bot_of_not_isDominant hC hx).le f.2
    have hg := (dualWeylModule_eq_bot_of_not_isDominant hC hx).le g.2
    rw [Submodule.mem_bot] at hf hg
    rw [hf, hg])⟩

/-- In finite type over a field of characteristic zero, the dual Weyl modules are
finite-dimensional. -/
theorem finite_dualWeylModule (hC : C.IsFiniteType) (x : I → ℤ) :
    Module.Finite k (DualWeylModule C k ζ x) := by
  by_cases hx : C.IsDominant x
  · obtain ⟨y, hy, -, ⟨g⟩⟩ := exists_linearEquiv_dualWeylModule (k := k) (ζ := ζ) hC hx
    have := finite_weylModule C hC ζ hy
    have : Module.Finite k (Tilting.DualWeylModule C k ζ y) := by
      delta Tilting.DualWeylModule
      infer_instance
    exact Module.Finite.equiv (g.restrictScalars k)
  · have := subsingleton_dualWeylModule_of_not_isDominant (k := k) (ζ := ζ) hC hx
    infer_instance

/-- In finite type over a field of characteristic zero, the dual Weyl modules are of
type 1. -/
theorem isTypeOne_dualWeylModule (hC : C.IsFiniteType) (x : I → ℤ) :
    IsTypeOne (Algebra.lsmul k k (DualWeylModule C k ζ x) :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k]
        Module.End k (DualWeylModule C k ζ x)) := by
  by_cases hx : C.IsDominant x
  · obtain ⟨y, hy, -, ⟨g⟩⟩ := exists_linearEquiv_dualWeylModule (k := k) (ζ := ζ) hC hx
    have := finite_weylModule C hC ζ hy
    have hD : IsTypeOne (C := C) (ζ := ζ)
        (Algebra.lsmul k k (Tilting.DualWeylModule C k ζ y)) :=
      IsTypeOne.dualRep (WeylModule.isTypeOne C k ζ y)
    exact IsTypeOne.of_surjective (f := (g.restrictScalars k).toLinearMap)
      (fun a => LinearMap.ext fun v => map_smul g a v) g.surjective hD
  · have := subsingleton_dualWeylModule_of_not_isDominant (k := k) (ζ := ζ) hC hx
    exact Subsingleton.elim _ _

end FiniteType

end RestrictedUq

end QuantumGroup
