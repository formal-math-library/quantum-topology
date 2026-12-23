/-
Indecomposable tilting modules of the restricted quantum group of a Cartan datum of finite type.
-/
import Canon.Lemmas.Hopf.FDRepSemisimple
import Canon.Lemmas.Tilting.ExtensionPushout
import Canon.Lemmas.Tilting.General.ExtensionVanishing
import Canon.Lemmas.Tilting.General.Summand
import Canon.Lemmas.Tilting.General.WeylNontrivial
import Canon.Lemmas.Tilting.IndecomposableEnd
import Canon.Lemmas.Tilting.TiltingIso
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.RingTheory.Henselian

/-!
# Indecomposable tilting modules, for a Cartan datum of finite type

Let `U` be the restricted quantum group of a Cartan datum `C` of finite type at a unit `ζ` of a
field `k` of characteristic zero, and write `y ≤ x` for two weights when `x - y` is a sum of
simple roots.  The modules are finite-dimensional of type 1.

* `Tilting.exists_comp_eq_of_hasWeylFiltration_quotient_of_isFiniteType`: a homomorphism to a
  module with a dual Weyl filtration extends along an injection whose cokernel has a Weyl
  filtration.
* `Tilting.mem_span_of_maximal_weight_of_indecomposable`: in a tilting module whose only
  idempotent endomorphisms are `0` and `1`, all vectors of maximal weights are proportional.
* `Tilting.exists_isIndecomposableTilting_of_isFiniteType`: such a module, if it is not zero, is
  an indecomposable tilting module of highest weight `x` for a dominant weight `x`, of
  multiplicity one.
* `Tilting.nonempty_iso_of_isIndecomposableTilting_of_isFiniteType`: two indecomposable tilting
  modules of the same highest weight are isomorphic.
* `Tilting.exists_isRepHom_weylModule_of_isIndecomposableTilting`: the Weyl module of the
  highest weight `x` of an indecomposable tilting module embeds in it, and the cokernel has a
  filtration by Weyl modules of dominant highest weights strictly below `x`.
* `Tilting.isTilting_induction_of_isFiniteType`: every tilting module is a direct sum of
  indecomposable tilting modules, as an induction principle.

The proofs follow those of rank one (`Canon.Lemmas.Tilting.RankOneUnique`), with the order of
the weights by sums of simple roots in the place of the order of the integers.
-/

universe u

namespace Hopf.FDRep

open CategoryTheory

variable {k : Type u} {A : Type*} [Field k] [Ring A] [Algebra k A]

/-- If the only idempotent endomorphisms of a finite-dimensional representation of an algebra
`A` are `0` and the identity, then the only idempotent endomorphisms of its `A`-module are `0`
and the identity. -/
theorem eq_zero_or_eq_id_of_comp_self {M : FDRep k A}
    (hind : ∀ e : M ⟶ M, e ≫ e = e → e = 0 ∨ e = 𝟙 M) :
    letI : Module A M.V := Module.compHom M.V M.ρ.toRingHom
    ∀ e : M.V →ₗ[A] M.V, e ∘ₗ e = e → e = 0 ∨ e = LinearMap.id := by
  let _ : Module A M.V := Module.compHom M.V M.ρ.toRingHom
  have : IsScalarTower k A M.V :=
    ⟨fun c a v => by
      change M.ρ (c • a) v = c • M.ρ a v
      rw [map_smul, LinearMap.smul_apply]⟩
  exact fun e hee =>
    (hind ⟨e.restrictScalars k, fun a => LinearMap.ext fun v => e.map_smul a v⟩
      (hom_ext (LinearMap.ext fun v => LinearMap.congr_fun hee v))).imp
      (fun h0 => LinearMap.ext fun v => LinearMap.congr_fun (congrArg Subtype.val h0) v)
      fun h1 => LinearMap.ext fun v => LinearMap.congr_fun (congrArg Subtype.val h1) v

end Hopf.FDRep

namespace Tilting

open QuantumGroup

section Module

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ)

section Extend

variable {W : Type*} [AddCommGroup W] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) W]
variable {Q S : Type u} [AddCommGroup Q] [Module k Q]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) Q]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) Q] [Module.Finite k Q]
  [AddCommGroup S] [Module k S] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) S]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) S] [Module.Finite k S]

/-- For a Cartan datum of finite type, let `f : W → Q` be an injective homomorphism into a
finite-dimensional module of type 1 whose cokernel has a Weyl filtration, and let `S` be a
finite-dimensional module of type 1 with a dual Weyl filtration.  Then every homomorphism
`W → S` extends to `Q`. -/
theorem exists_comp_eq_of_hasWeylFiltration_quotient_of_isFiniteType (hC : C.IsFiniteType)
    (hQ : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k Q : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k Q))
    (hS : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k S : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k S))
    (f : W →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Q) (hf : Function.Injective f)
    (hN : HasWeylFiltration C k ζ (Q ⧸ LinearMap.range f))
    (hSd : HasDualWeylFiltration C k ζ S)
    (g : W →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] S) :
    ∃ g' : Q →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] S, g' ∘ₗ f = g :=
  exists_comp_eq_of_extensionsSplit C ζ hQ hS f hf
    (fun _ _ _ _ _ _ hB i p hi hp hip =>
      exists_section_of_hasWeylFiltration_of_hasDualWeylFiltration_of_isFiniteType C ζ hC hB hN
        hSd i p hi hp hip) g

end Extend

variable {X : Type u} [AddCommGroup X] [Module k X]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) X]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) X] [Module.Finite k X]

omit [Algebra ℚ k] [Module.Finite k X] in
/-- For a Cartan datum of finite type, in a module of type 1 the highest weight of a Weyl module
of dominant highest weight that is a subquotient of the module is a weight of the module. -/
theorem weightSpace_ne_bot_of_linearEquiv_weylModule (hC : C.IsFiniteType)
    (hX : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k X : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X))
    {N N' : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) X} {μ : I → ℤ}
    (hμ : C.IsDominant μ)
    (e : (N' ⧸ N.submoduleOf N') ≃ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ]
      WeylModule C k ζ μ) :
    RestrictedUq.weightSpace (Algebra.lsmul k k X :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X) μ ≠ ⊥ := by
  let π : N' →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] WeylModule C k ζ μ :=
    e.toLinearMap ∘ₗ (N.submoduleOf N').mkQ
  have hπ : Function.Surjective π := e.surjective.comp (Submodule.mkQ_surjective _)
  have hN' : RestrictedUq.IsTypeOne (Algebra.lsmul k k N' :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k N') :=
    RestrictedUq.IsTypeOne.of_injective (f := N'.subtype.restrictScalars k)
      (fun a => LinearMap.ext fun w => rfl) N'.injective_subtype hX
  have h1 : RestrictedUq.weightSpace (Algebra.lsmul k k N' :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k N') μ ≠ ⊥ :=
    RestrictedUq.weightSpace_ne_bot_of_surjective (f := π.restrictScalars k)
      (σ := WeylModule.action C k ζ μ) (fun a => LinearMap.ext fun u => π.map_smul a u) hπ hN'
      ((Submodule.ne_bot_iff _).2 ⟨_, WeylModule.highestWeightVector_mem_weightSpace C k ζ μ,
        WeylModule.highestWeightVector_ne_zero_of_isDominant C ζ hC hμ⟩)
  exact RestrictedUq.weightSpace_ne_bot_of_injective (f := N'.subtype.restrictScalars k)
    (fun a => LinearMap.ext fun u => rfl) N'.injective_subtype h1

/-- For a Cartan datum of finite type, let `X` be a finite-dimensional tilting module of type 1
whose only idempotent endomorphisms are `0` and the identity.  If `v` is a nonzero vector of a
maximal weight of `X` and `v'` is a vector of a maximal weight, then `v'` is a multiple of `v`.
Otherwise the two Weyl modules that `v` and `v'` generate would form a direct sum inside `X`
with a cokernel that has a Weyl filtration, and the projection of the sum onto the first of them
would extend to an endomorphism of `X` that fixes `v` and kills `v'`. -/
theorem mem_span_of_maximal_weight_of_indecomposable (hC : C.IsFiniteType)
    (hX : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k X : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X))
    (hT : IsTilting C k ζ X)
    (hind : ∀ e : X →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] X,
      e ∘ₗ e = e → e = 0 ∨ e = LinearMap.id)
    {x x' : I → ℤ} {v v' : X}
    (hv : v ∈ RestrictedUq.weightSpace (Algebra.lsmul k k X :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X) x) (hv0 : v ≠ 0)
    (hmax : ∀ z : I → ℤ, RestrictedUq.weightSpace (Algebra.lsmul k k X :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X) z ≠ ⊥ →
      z - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → z = x)
    (hv' : v' ∈ RestrictedUq.weightSpace (Algebra.lsmul k k X :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X) x')
    (hmax' : ∀ z : I → ℤ, RestrictedUq.weightSpace (Algebra.lsmul k k X :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X) z ≠ ⊥ →
      z - x' ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → z = x') :
    v' ∈ Submodule.span k {v} := by
  by_contra hnot
  have hv'0 : v' ≠ 0 := fun h => hnot (h ▸ Submodule.zero_mem _)
  obtain ⟨-, f, hf⟩ :=
    exists_linearMap_weylModule_of_maximal_of_isFiniteType C ζ hC hv hmax hv0
  obtain ⟨-, f', hf'⟩ :=
    exists_linearMap_weylModule_of_maximal_of_isFiniteType C ζ hC hv' hmax' hv'0
  have hfne : f ≠ 0 := by
    rintro rfl
    exact hv0 hf.symm
  obtain ⟨hinj, hN⟩ :=
    hasWeylFiltration_quotient_range_of_isFiniteType C ζ hC hX hmax f hfne hT.1
  -- `v'` is not in the image of `f`
  have hv'f : v' ∉ LinearMap.range f := by
    rintro ⟨w, hw⟩
    have hw' : w ∈ RestrictedUq.weightSpace (WeylModule.action C k ζ x) x' :=
      RestrictedUq.mem_weightSpace_of_injective (f := f.restrictScalars k)
        (σ := (Algebra.lsmul k k X :
          RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X))
        (fun a => LinearMap.ext fun u => f.map_smul a u) hinj
        (by rw [LinearMap.restrictScalars_apply, hw]; exact hv')
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact hv'0 (by rw [← hw, map_zero])
    have hxx' : x = x' := hmax' x ((Submodule.ne_bot_iff _).2 ⟨v, hv, hv0⟩)
      (WeylModule.sub_mem_closure_of_weightSpace_ne_bot C ζ
        ((Submodule.ne_bot_iff _).2 ⟨w, hw', hw0⟩))
    subst hxx'
    rw [WeylModule.weightSpace_self_eq_span C ζ hC x] at hw'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw'
    refine hnot (Submodule.mem_span_singleton.2 ⟨c, ?_⟩)
    rw [← hw, ← hf]
    exact ((f.restrictScalars k).map_smul c _).symm
  -- the quotient by the image of `f`, in which the image of `v'` has a maximal weight
  have hπ : Function.Surjective (LinearMap.range f).mkQ := Submodule.mkQ_surjective _
  have hπrep : Hopf.IsRepHom
      (Algebra.lsmul k k X : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X)
      (Algebra.lsmul k k (X ⧸ LinearMap.range f) :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (X ⧸ LinearMap.range f))
      ((LinearMap.range f).mkQ.restrictScalars k) := fun a => LinearMap.ext fun w => rfl
  have hfinY : Module.Finite k (X ⧸ LinearMap.range f) :=
    Module.Finite.of_surjective ((LinearMap.range f).mkQ.restrictScalars k) hπ
  have hY : RestrictedUq.IsTypeOne (Algebra.lsmul k k (X ⧸ LinearMap.range f) :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k]
        Module.End k (X ⧸ LinearMap.range f)) :=
    RestrictedUq.IsTypeOne.of_surjective hπrep hπ hX
  have hπf : ∀ w, (LinearMap.range f).mkQ (f w) = 0 := fun w =>
    (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self f w)
  have hπv'0 : (LinearMap.range f).mkQ v' ≠ 0 := fun h =>
    hv'f ((Submodule.Quotient.mk_eq_zero _).1 h)
  have hf''ne : (LinearMap.range f).mkQ ∘ₗ f' ≠ 0 := fun h =>
    hπv'0 (by rw [← hf', ← LinearMap.comp_apply, h, LinearMap.zero_apply])
  obtain ⟨hinj'', hN''⟩ := hasWeylFiltration_quotient_range_of_isFiniteType C ζ hC hY
    (fun z hz hzx => hmax' z (RestrictedUq.weightSpace_ne_bot_of_surjective hπrep hπ hX hz) hzx)
    ((LinearMap.range f).mkQ ∘ₗ f') hf''ne hN
  -- the two Weyl modules form a direct sum in `X` whose cokernel has a Weyl filtration
  have hFinj : Function.Injective (f.coprod f') := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    rw [LinearMap.coprod_apply] at hp
    have h2 : ((LinearMap.range f).mkQ ∘ₗ f') p.2 = 0 := by
      have h3 := congrArg (LinearMap.range f).mkQ hp
      rwa [map_add, map_zero, hπf, zero_add] at h3
    have h4 : p.2 = 0 := hinj'' (by rw [h2, map_zero])
    rw [h4, map_zero, add_zero] at hp
    exact Prod.ext (hinj (hp.trans (map_zero f).symm)) h4
  have hq : Function.Surjective
      ((LinearMap.range ((LinearMap.range f).mkQ ∘ₗ f')).mkQ ∘ₗ (LinearMap.range f).mkQ) :=
    (Submodule.mkQ_surjective _).comp hπ
  have hker : LinearMap.ker
      ((LinearMap.range ((LinearMap.range f).mkQ ∘ₗ f')).mkQ ∘ₗ (LinearMap.range f).mkQ) =
      LinearMap.range (f.coprod f') := by
    ext y
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨w', hw'⟩
      obtain ⟨w, hw⟩ : y - f' w' ∈ LinearMap.range f := by
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
        exact sub_eq_zero.2 hw'.symm
      exact ⟨(w, w'), by rw [LinearMap.coprod_apply, hw, sub_add_cancel]⟩
    · rintro ⟨p, rfl⟩
      refine ⟨p.2, ?_⟩
      rw [LinearMap.coprod_apply, map_add, hπf, zero_add]
      rfl
  have hNF : HasWeylFiltration C k ζ (X ⧸ LinearMap.range (f.coprod f')) :=
    HasFiltration.of_linearEquiv ((Submodule.quotEquivOfEq _ _ hker.symm).trans
      (LinearMap.quotKerEquivOfSurjective _ hq)).symm hN''
  -- the endomorphism of `X` that extends the projection onto the first Weyl module
  obtain ⟨h, hh⟩ := exists_comp_eq_of_hasWeylFiltration_quotient_of_isFiniteType C ζ hC hX hX
    (f.coprod f') hFinj hNF hT.2 (f ∘ₗ LinearMap.fst _ _ _)
  have hhv : h v = v := by
    have h1 := LinearMap.congr_fun hh (WeylModule.highestWeightVector C k ζ x, 0)
    rwa [LinearMap.comp_apply, LinearMap.coprod_apply, map_zero, add_zero, hf,
      LinearMap.comp_apply, LinearMap.fst_apply, hf] at h1
  have hhv' : h v' = 0 := by
    have h1 := LinearMap.congr_fun hh (0, WeylModule.highestWeightVector C k ζ x')
    rwa [LinearMap.comp_apply, LinearMap.coprod_apply, map_zero, zero_add, hf',
      LinearMap.comp_apply, LinearMap.fst_apply, map_zero] at h1
  have : IsNoetherian (RestrictedUq (RootDatum.rootLattice C) k ζ) X :=
    isNoetherian_of_tower k inferInstance
  have : IsArtinian (RestrictedUq (RootDatum.rootLattice C) k ζ) X :=
    isArtinian_of_tower k inferInstance
  exact hv'0 ((bijective_of_apply_eq_of_indecomposable hind h hv0 hhv).1
    (by rw [hhv', map_zero]))

/-- For a Cartan datum of finite type, a nonzero finite-dimensional tilting module of type 1
whose only idempotent endomorphisms are `0` and the identity has a highest weight: a dominant
weight `x` of multiplicity one such that every weight of the module is `x` minus a sum of simple
roots. -/
theorem exists_highest_weight_of_indecomposable_of_isTilting (hC : C.IsFiniteType)
    [Nontrivial X]
    (hX : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k X : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X))
    (hT : IsTilting C k ζ X)
    (hind : ∀ e : X →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] X,
      e ∘ₗ e = e → e = 0 ∨ e = LinearMap.id) :
    ∃ x : I → ℤ, C.IsDominant x ∧
      Module.finrank k (RestrictedUq.weightSpace (Algebra.lsmul k k X :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X) x) = 1 ∧
      ∀ y : I → ℤ, RestrictedUq.weightSpace (Algebra.lsmul k k X :
          RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X) y ≠ ⊥ →
        x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot) := by
  obtain ⟨y₀, hy₀⟩ := hX.exists_weightSpace_ne_bot
  obtain ⟨x, hx, -, hmax⟩ := RestrictedUq.exists_maximal_weight_ge hC _ hy₀
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hx
  obtain ⟨hdom, -⟩ :=
    exists_linearMap_weylModule_of_maximal_of_isFiniteType C ζ hC hv hmax hv0
  have hspan : RestrictedUq.weightSpace (Algebra.lsmul k k X :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X) x =
      Submodule.span k {v} :=
    le_antisymm
      (fun w hw => mem_span_of_maximal_weight_of_indecomposable C ζ hC hX hT hind hv hv0 hmax
        hw hmax)
      ((Submodule.span_singleton_le_iff_mem _ _).2 hv)
  refine ⟨x, hdom, by rw [hspan]; exact finrank_span_singleton hv0, fun y hy => ?_⟩
  obtain ⟨x', hx', hle, hmax'⟩ := RestrictedUq.exists_maximal_weight_ge hC _ hy
  obtain ⟨v', hv', hv'0⟩ := (Submodule.ne_bot_iff _).1 hx'
  have hmem := mem_span_of_maximal_weight_of_indecomposable C ζ hC hX hT hind hv hv0 hmax hv'
    hmax'
  rw [← hspan] at hmem
  rw [← RestrictedUq.eq_of_mem_weightSpace_of_mem_weightSpace hv' hmem hv'0]
  exact hle

/-- For a Cartan datum of finite type, let `X` be a finite-dimensional tilting module of type 1
whose only idempotent endomorphisms are `0` and the identity, and let `x` be a weight of `X`
such that every weight of `X` is `x` minus a sum of simple roots.  Then the Weyl module of
highest weight `x` embeds in `X`, and the cokernel has a filtration by Weyl modules whose
highest weights are dominant, different from `x`, and equal to `x` minus a sum of simple
roots. -/
theorem exists_linearMap_weylModule_of_indecomposable_of_isTilting (hC : C.IsFiniteType)
    (hX : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k X : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X))
    (hT : IsTilting C k ζ X)
    (hind : ∀ e : X →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] X,
      e ∘ₗ e = e → e = 0 ∨ e = LinearMap.id)
    {x : I → ℤ}
    (hx : RestrictedUq.weightSpace (Algebra.lsmul k k X :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X) x ≠ ⊥)
    (hgr : ∀ y : I → ℤ, RestrictedUq.weightSpace (Algebra.lsmul k k X :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X) y ≠ ⊥ →
      x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot)) :
    ∃ f : WeylModule C k ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] X,
      Function.Injective f ∧
      HasFiltration (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (fun y : {y : I → ℤ // C.IsDominant y ∧ y ≠ x ∧
            x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot)} => WeylModule C k ζ y.1)
        (X ⧸ LinearMap.range f) := by
  have hmax : ∀ z : I → ℤ, RestrictedUq.weightSpace (Algebra.lsmul k k X :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X) z ≠ ⊥ →
      z - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → z = x := fun z hz hzx =>
    hC.eq_of_sub_mem_closure hzx (hgr z hz)
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hx
  obtain ⟨-, f, hf⟩ :=
    exists_linearMap_weylModule_of_maximal_of_isFiniteType C ζ hC hv hmax hv0
  have hfne : f ≠ 0 := by
    rintro rfl
    exact hv0 hf.symm
  obtain ⟨hinj, hN⟩ :=
    hasWeylFiltration_quotient_range_of_isFiniteType C ζ hC hX hmax f hfne hT.1
  have hπ : Function.Surjective (LinearMap.range f).mkQ := Submodule.mkQ_surjective _
  have hπrep : Hopf.IsRepHom
      (Algebra.lsmul k k X : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X)
      (Algebra.lsmul k k (X ⧸ LinearMap.range f) :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (X ⧸ LinearMap.range f))
      ((LinearMap.range f).mkQ.restrictScalars k) := fun a => LinearMap.ext fun w => rfl
  have hY : RestrictedUq.IsTypeOne (Algebra.lsmul k k (X ⧸ LinearMap.range f) :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k]
        Module.End k (X ⧸ LinearMap.range f)) :=
    RestrictedUq.IsTypeOne.of_surjective hπrep hπ hX
  -- the weight `x` does not occur in the cokernel
  have hYx : RestrictedUq.weightSpace (Algebra.lsmul k k (X ⧸ LinearMap.range f) :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k]
        Module.End k (X ⧸ LinearMap.range f)) x = ⊥ := by
    rw [← hX.map_weightSpace_eq hπrep hπ x]
    refine (Submodule.eq_bot_iff _).2 ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1
      (mem_span_of_maximal_weight_of_indecomposable C ζ hC hX hT hind hv hv0 hmax hw hmax)
    rw [LinearMap.restrictScalars_apply, ← hf]
    exact (Submodule.Quotient.mk_eq_zero _).2
      ⟨c • WeylModule.highestWeightVector C k ζ x, (f.restrictScalars k).map_smul c _⟩
  refine ⟨f, hinj, HasFiltration.of_forall_exists_linearEquiv hN ?_⟩
  rintro μ ⟨N, N', ⟨e⟩⟩
  have hμY := weightSpace_ne_bot_of_linearEquiv_weylModule C ζ hC hY μ.2 e
  exact ⟨⟨μ.1, μ.2, fun hμx => hμY (hμx ▸ hYx),
    hgr μ.1 (RestrictedUq.weightSpace_ne_bot_of_surjective hπrep hπ hX hμY)⟩,
    ⟨LinearEquiv.refl _ _⟩⟩

variable {X' : Type u} [AddCommGroup X'] [Module k X']
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) X']
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) X'] [Module.Finite k X']

/-- For a Cartan datum of finite type, two finite-dimensional tilting modules of type 1 whose
only idempotent endomorphisms are `0` and the identity, and that have vectors of the same
maximal weight `x`, are isomorphic.  The Weyl module of highest weight `x` embeds in both with
cokernels that have Weyl filtrations, so each embedding extends to a homomorphism from the other
module; the two composites fix a vector of weight `x`, hence are bijective. -/
theorem nonempty_linearEquiv_of_indecomposable_of_isTilting_of_isFiniteType
    (hC : C.IsFiniteType)
    (hX : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k X : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X))
    (hX' : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k X' : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X'))
    (hT : IsTilting C k ζ X) (hT' : IsTilting C k ζ X')
    (hind : ∀ e : X →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] X,
      e ∘ₗ e = e → e = 0 ∨ e = LinearMap.id)
    (hind' : ∀ e : X' →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] X',
      e ∘ₗ e = e → e = 0 ∨ e = LinearMap.id)
    {x : I → ℤ}
    (hx : RestrictedUq.weightSpace (Algebra.lsmul k k X :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X) x ≠ ⊥)
    (hx' : RestrictedUq.weightSpace (Algebra.lsmul k k X' :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X') x ≠ ⊥)
    (hmax : ∀ z : I → ℤ, RestrictedUq.weightSpace (Algebra.lsmul k k X :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X) z ≠ ⊥ →
      z - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → z = x)
    (hmax' : ∀ z : I → ℤ, RestrictedUq.weightSpace (Algebra.lsmul k k X' :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X') z ≠ ⊥ →
      z - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → z = x) :
    Nonempty (X ≃ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] X') := by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hx
  obtain ⟨v', hv', hv'0⟩ := (Submodule.ne_bot_iff _).1 hx'
  obtain ⟨-, f, hf⟩ :=
    exists_linearMap_weylModule_of_maximal_of_isFiniteType C ζ hC hv hmax hv0
  obtain ⟨-, f', hf'⟩ :=
    exists_linearMap_weylModule_of_maximal_of_isFiniteType C ζ hC hv' hmax' hv'0
  have hfne : f ≠ 0 := by
    rintro rfl
    exact hv0 hf.symm
  have hfne' : f' ≠ 0 := by
    rintro rfl
    exact hv'0 hf'.symm
  obtain ⟨hinj, hN⟩ :=
    hasWeylFiltration_quotient_range_of_isFiniteType C ζ hC hX hmax f hfne hT.1
  obtain ⟨hinj', hN'⟩ :=
    hasWeylFiltration_quotient_range_of_isFiniteType C ζ hC hX' hmax' f' hfne' hT'.1
  obtain ⟨g, hg⟩ := exists_comp_eq_of_hasWeylFiltration_quotient_of_isFiniteType C ζ hC hX hX'
    f hinj hN hT'.2 f'
  obtain ⟨g', hg'⟩ := exists_comp_eq_of_hasWeylFiltration_quotient_of_isFiniteType C ζ hC hX'
    hX f' hinj' hN' hT.2 f
  have hgv : g v = v' := by
    rw [← hf, ← hf']
    exact LinearMap.congr_fun hg _
  have hgv' : g' v' = v := by
    rw [← hf, ← hf']
    exact LinearMap.congr_fun hg' _
  have : IsNoetherian (RestrictedUq (RootDatum.rootLattice C) k ζ) X :=
    isNoetherian_of_tower k inferInstance
  have : IsArtinian (RestrictedUq (RootDatum.rootLattice C) k ζ) X :=
    isArtinian_of_tower k inferInstance
  have : IsNoetherian (RestrictedUq (RootDatum.rootLattice C) k ζ) X' :=
    isNoetherian_of_tower k inferInstance
  have : IsArtinian (RestrictedUq (RootDatum.rootLattice C) k ζ) X' :=
    isArtinian_of_tower k inferInstance
  have h1 := bijective_of_apply_eq_of_indecomposable hind (g' ∘ₗ g) hv0
    (by rw [LinearMap.comp_apply, hgv, hgv'])
  have h2 := bijective_of_apply_eq_of_indecomposable hind' (g ∘ₗ g') hv'0
    (by rw [LinearMap.comp_apply, hgv', hgv])
  exact ⟨LinearEquiv.ofBijective g
    ⟨Function.Injective.of_comp (f := g') h1.1, Function.Surjective.of_comp (g := g') h2.2⟩⟩

end Module

section FDRep

open CategoryTheory

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ)

/-- For a Cartan datum of finite type, over a field of characteristic zero and at every value
of the parameter, a nonzero tilting module whose only idempotent endomorphisms are `0` and the
identity is an indecomposable tilting module of highest weight `x` for a dominant weight `x`,
which has multiplicity one: a maximal weight of the module is its greatest weight. -/
theorem exists_isIndecomposableTilting_of_isFiniteType (hC : C.IsFiniteType)
    {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)} (hM : isTilting C ζ M)
    (hnt : Nontrivial M.V) (hind : ∀ e : M ⟶ M, e ≫ e = e → e = 0 ∨ e = 𝟙 M) :
    ∃ x : I → ℤ, IsIndecomposableTilting C ζ x M ∧ C.IsDominant x ∧
      Module.finrank k (RestrictedUq.weightSpace M.ρ x) = 1 := by
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
    Module.compHom M.V M.ρ.toRingHom
  have : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
    ⟨fun c a v => by
      change M.ρ (c • a) v = c • M.ρ a v
      rw [map_smul, LinearMap.smul_apply]⟩
  obtain ⟨x, hdom, hone, hgr⟩ := exists_highest_weight_of_indecomposable_of_isTilting C ζ hC
    (X := M.V) hM.1 hM.2 (Hopf.FDRep.eq_zero_or_eq_id_of_comp_self hind)
  refine ⟨x, ⟨hM, ⟨hnt, hind⟩, fun h0 => ?_, hgr⟩, hdom, hone⟩
  have h1 : Module.finrank k (RestrictedUq.weightSpace M.ρ x) = 1 := hone
  rw [h0, finrank_bot] at h1
  exact zero_ne_one h1

/-- For a Cartan datum of finite type, over a field of characteristic zero and at every value
of the parameter, two indecomposable tilting modules of the same highest weight are
isomorphic. -/
theorem nonempty_iso_of_isIndecomposableTilting_of_isFiniteType (hC : C.IsFiniteType)
    {x : I → ℤ} {M M' : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (h : IsIndecomposableTilting C ζ x M) (h' : IsIndecomposableTilting C ζ x M') :
    Nonempty (M ≅ M') := by
  obtain ⟨⟨hT1, hT2⟩, ⟨-, hind⟩, hx, hgr⟩ := h
  obtain ⟨⟨hT1', hT2'⟩, ⟨-, hind'⟩, hx', hgr'⟩ := h'
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
    Module.compHom M.V M.ρ.toRingHom
  have : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
    ⟨fun c a v => by
      change M.ρ (c • a) v = c • M.ρ a v
      rw [map_smul, LinearMap.smul_apply]⟩
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M'.V :=
    Module.compHom M'.V M'.ρ.toRingHom
  have : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) M'.V :=
    ⟨fun c a v => by
      change M'.ρ (c • a) v = c • M'.ρ a v
      rw [map_smul, LinearMap.smul_apply]⟩
  obtain ⟨e⟩ := nonempty_linearEquiv_of_indecomposable_of_isTilting_of_isFiniteType C ζ hC
    (X := M.V) (X' := M'.V) hT1 hT1' hT2 hT2' (Hopf.FDRep.eq_zero_or_eq_id_of_comp_self hind)
    (Hopf.FDRep.eq_zero_or_eq_id_of_comp_self hind') hx hx'
    (fun z hz hzx => hC.eq_of_sub_mem_closure hzx (hgr z hz))
    (fun z hz hzx => hC.eq_of_sub_mem_closure hzx (hgr' z hz))
  exact ⟨Hopf.FDRep.isoOfLinearEquiv (e.restrictScalars k)
    (fun a => LinearMap.ext fun v => e.map_smul a v)⟩

/-- For a Cartan datum of finite type, the Weyl module of the highest weight `x` of an
indecomposable tilting module embeds in it, and the cokernel has a filtration by Weyl modules
of dominant highest weights strictly below `x`: different from `x` and equal to `x` minus a sum
of simple roots. -/
theorem exists_isRepHom_weylModule_of_isIndecomposableTilting (hC : C.IsFiniteType)
    {x : I → ℤ} {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (h : IsIndecomposableTilting C ζ x M) :
    letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
      Module.compHom M.V M.ρ.toRingHom
    ∃ f : WeylModule C k ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] M.V,
      Function.Injective f ∧
      HasFiltration (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (fun y : {y : I → ℤ // C.IsDominant y ∧ y ≠ x ∧
            x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot)} => WeylModule C k ζ y.1)
        (M.V ⧸ LinearMap.range f) := by
  obtain ⟨⟨hT1, hT2⟩, ⟨-, hind⟩, hx, hgr⟩ := h
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
    Module.compHom M.V M.ρ.toRingHom
  have : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
    ⟨fun c a v => by
      change M.ρ (c • a) v = c • M.ρ a v
      rw [map_smul, LinearMap.smul_apply]⟩
  exact exists_linearMap_weylModule_of_indecomposable_of_isTilting C ζ hC (X := M.V) hT1 hT2
    (Hopf.FDRep.eq_zero_or_eq_id_of_comp_self hind) hx hgr

/-- For a Cartan datum of finite type every tilting module is a direct sum of indecomposable
tilting modules: a property of finite-dimensional representations that holds for the zero
representations and for the indecomposable tilting modules, and that passes to direct sums and
to isomorphic representations, holds for every tilting module.  A nonzero tilting module with an
idempotent endomorphism other than `0` and `1` is the direct sum of its range and its kernel,
which are tilting modules of smaller dimension. -/
theorem isTilting_induction_of_isFiniteType (hC : C.IsFiniteType)
    (P : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ) → Prop)
    (h0 : ∀ M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ),
      Subsingleton M.V → P M)
    (hT : ∀ (x : I → ℤ) (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)),
      IsIndecomposableTilting C ζ x M → P M)
    (hprod : ∀ M N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ),
      P M → P N → P (Hopf.FDRep.prod M N))
    (hiso : ∀ M N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ),
      Nonempty (M ≅ N) → P M → P N)
    (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) (hM : isTilting C ζ M) :
    P M := by
  suffices H : ∀ (d : ℕ) (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)),
      Module.finrank k M.V = d → isTilting C ζ M → P M from H _ M rfl hM
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro M hd hM
    by_cases hs : Subsingleton M.V
    · exact h0 M hs
    have hnt : Nontrivial M.V := not_subsingleton_iff_nontrivial.1 hs
    by_cases hind : ∀ e : M ⟶ M, e ≫ e = e → e = 0 ∨ e = 𝟙 M
    · obtain ⟨x, hx, -⟩ := exists_isIndecomposableTilting_of_isFiniteType C ζ hC hM hnt hind
      exact hT x M hx
    · push Not at hind
      obtain ⟨e, he, he0, he1⟩ := hind
      have hE : IsIdempotentElem e.1 := congrArg Subtype.val he
      have hEv : ∀ v, e.1 (e.1 v) = e.1 v := fun v => LinearMap.congr_fun hE v
      have hc := LinearMap.IsIdempotentElem.isCompl hE
      have iso : Hopf.FDRep.prod
          (Hopf.FDRep.sub M (LinearMap.range e.1) (Hopf.FDRep.isStable_range e))
          (Hopf.FDRep.sub M (LinearMap.ker e.1) (Hopf.FDRep.isStable_ker e)) ≅ M :=
        Hopf.FDRep.isoOfLinearEquiv (Submodule.prodEquivOfIsCompl _ _ hc)
          (fun a => LinearMap.ext fun p => (map_add (M.ρ a) p.1.1 p.2.1).symm)
      obtain ⟨hT1, hT2⟩ := isTilting_of_prod C ζ hC (isTilting_of_iso C ζ iso.symm hM)
      have hdim : Module.finrank k (LinearMap.range e.1) + Module.finrank k (LinearMap.ker e.1) =
          d := by
        rw [← hd, ← (Submodule.prodEquivOfIsCompl _ _ hc).finrank_eq, Module.finrank_prod]
      have h1 : 0 < Module.finrank k (LinearMap.range e.1) := by
        obtain ⟨v, hv⟩ : ∃ v, e.1 v ≠ 0 := by
          by_contra hcon
          push Not at hcon
          exact he0 (Hopf.FDRep.hom_ext (LinearMap.ext hcon))
        exact Module.finrank_pos_iff_exists_ne_zero.2
          ⟨⟨e.1 v, v, rfl⟩, fun h => hv (congrArg Subtype.val h)⟩
      have h2 : 0 < Module.finrank k (LinearMap.ker e.1) := by
        obtain ⟨v, hv⟩ : ∃ v, e.1 v ≠ v := by
          by_contra hcon
          push Not at hcon
          exact he1 (Hopf.FDRep.hom_ext (LinearMap.ext hcon))
        exact Module.finrank_pos_iff_exists_ne_zero.2
          ⟨⟨v - e.1 v, by rw [LinearMap.mem_ker, map_sub, hEv, sub_self]⟩,
            fun h => hv (sub_eq_zero.1 (congrArg Subtype.val h)).symm⟩
      exact hiso _ _ ⟨iso⟩ (hprod _ _
        (ih (Module.finrank k (LinearMap.range e.1)) (by omega) _ rfl hT1)
        (ih (Module.finrank k (LinearMap.ker e.1)) (by omega) _ rfl hT2))

end FDRep

end Tilting
