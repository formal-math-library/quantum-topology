/-
Homomorphisms from a Weyl module of maximal highest weight into a module with a Weyl filtration,
in finite type.
-/
import Canon.Lemmas.Tilting.FiltrationPeel
import Canon.Lemmas.Tilting.General.WeylWeights

/-!
# Weyl modules of maximal highest weight inside a module with a Weyl filtration

Let `U` be the restricted quantum group of a Cartan datum of finite type at a unit `ζ` of a
field, and write `y ≤ x` for two weights when `x - y` is a sum of simple roots.  The modules are
of type 1.

* `QuantumGroup.RestrictedUq.IsTypeOne.map_weightSpace_eq`: a surjective homomorphism maps every
  weight space onto the weight space of the same weight.
* `Tilting.disjoint_and_sup_eq_of_isFiltrationStep_of_isFiniteType`: let `f` be a homomorphism
  from the Weyl module of highest weight `x` to a module `X` none of whose weights is strictly
  above `x`.  At the step `N ≤ N'` of a Weyl filtration of `X` at which the image of `f`
  enters, `N'` is the direct sum of `N` and the image, and `f` is injective.
* `Tilting.hasWeylFiltration_quotient_range_of_isFiniteType`: hence the quotient of `X` by the
  image of `f` has a Weyl filtration, and `f` is injective unless it is zero.
-/

namespace QuantumGroup.RestrictedUq

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ}
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V}
  {σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k W}

/-- Over a field, a surjective homomorphism from a representation of type 1 of the restricted
quantum group maps every weight space onto the weight space of the same weight. -/
theorem IsTypeOne.map_weightSpace_eq (h : IsTypeOne ρ) {f : V →ₗ[k] W}
    (hf : Hopf.IsRepHom ρ σ f) (hs : Function.Surjective f) (x : I → ℤ) :
    (weightSpace ρ x).map f = weightSpace σ x := by
  classical
  refine le_antisymm (map_weightSpace_le hf x) fun w hw => ?_
  obtain ⟨v, rfl⟩ := hs w
  have hv : v ∈ ⨆ y : I → ℤ, weightSpace ρ y := by rw [h]; exact Submodule.mem_top
  obtain ⟨c, hc, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hv
  have hfc : ∀ y, f (c y) ∈ weightSpace σ y := fun y =>
    map_weightSpace_le hf y ⟨c y, hc y, rfl⟩
  have hfv : f v = ∑ y ∈ c.support, f (c y) := by
    rw [← hsum, Finsupp.sum, map_sum]
  have hmem : ∀ y ∈ c.support, f (c y) ∈ weightSpace σ x := by
    refine mem_of_sum_weightSpace_mem σ (weightSpace σ x) (fun j u hu => ?_) c.support
      (fun y => f (c y)) (fun y _ => hfc y) (by rw [← hfv]; exact hw)
    rw [(mem_weightSpace_iff_cartanOperator σ x u).1 hu j]
    exact Submodule.smul_mem _ _ hu
  have hzero : ∀ y ∈ c.support, y ≠ x → f (c y) = 0 := fun y hy hyx =>
    (Submodule.mem_bot k).1
      (((iSupIndep_weightSpace σ).pairwiseDisjoint hyx).le_bot ⟨hfc y, hmem y hy⟩)
  refine ⟨c x, hc x, ?_⟩
  rw [hfv]
  by_cases hx : x ∈ c.support
  · rw [Finset.sum_eq_single_of_mem x hx fun y hy hyx => hzero y hy hyx]
  · rw [Finset.sum_eq_zero fun y hy => hzero y hy fun hyx => hx (hyx ▸ hy),
      Finsupp.notMem_support_iff.1 hx, map_zero]

end QuantumGroup.RestrictedUq

namespace Tilting

open QuantumGroup Module

section Step

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type*} [Field k] (ζ : kˣ)
variable {X : Type*} [AddCommGroup X] [Module k X]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) X]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) X]

/-- In finite type, let `X` be a module of type 1 none of whose weights is strictly above `x`,
and let `f` be a homomorphism from the Weyl module of highest weight `x` to `X`.  If `N ≤ N'`
are submodules with `N' / N` a Weyl module of dominant highest weight, and the image of `f`
lies in `N'` but not in `N`, then `N'` is the direct sum of the image of `f` and `N`, and `f`
is injective. -/
theorem disjoint_and_sup_eq_of_isFiltrationStep_of_isFiniteType (hC : C.IsFiniteType)
    (hX : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k X : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X))
    {x : I → ℤ}
    (hmax : ∀ z : I → ℤ, RestrictedUq.weightSpace (Algebra.lsmul k k X :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X) z ≠ ⊥ →
      z - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → z = x)
    (f : WeylModule C k ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] X)
    {N N' : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) X}
    (hstep : IsFiltrationStep
      (fun y : {y : I → ℤ // C.IsDominant y} => WeylModule C k ζ y.1) N N')
    (hD : LinearMap.range f ≤ N') (hDN : ¬ LinearMap.range f ≤ N) :
    Disjoint (LinearMap.range f) N ∧ LinearMap.range f ⊔ N = N' ∧ Function.Injective f := by
  obtain ⟨hle, ⟨μ, hμ⟩, ⟨e⟩⟩ := hstep
  have e' : (N' ⧸ N.submoduleOf N') ≃ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ]
      WeylModule C k ζ μ := e
  clear e
  let π : N' →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] WeylModule C k ζ μ :=
    e'.toLinearMap ∘ₗ (N.submoduleOf N').mkQ
  have hπker : ∀ p : N', π p = 0 ↔ (p : X) ∈ N := by
    intro p
    change e' ((N.submoduleOf N').mkQ p) = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl
  have hπsurj : Function.Surjective π := e'.surjective.comp (Submodule.mkQ_surjective _)
  let g : WeylModule C k ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] N' :=
    f.codRestrict N' (fun w => hD ⟨w, rfl⟩)
  let φ : WeylModule C k ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] WeylModule C k ζ μ :=
    π ∘ₗ g
  have hφ0 : φ (WeylModule.highestWeightVector C k ζ x) ≠ 0 := by
    intro h0
    apply hDN
    have hφ : φ = 0 := by
      refine LinearMap.ext_on (WeylModule.span_highestWeightVector C k ζ x) ?_
      intro w hw
      rw [Set.mem_singleton_iff] at hw
      rw [hw, h0, LinearMap.zero_apply]
    rintro _ ⟨w, rfl⟩
    exact (hπker (g w)).1 (LinearMap.congr_fun hφ w)
  have hrep : Hopf.IsRepHom (WeylModule.action C k ζ x) (WeylModule.action C k ζ μ)
      (φ.restrictScalars k) := fun a => LinearMap.ext fun w => φ.map_smul a w
  have hmem : φ (WeylModule.highestWeightVector C k ζ x) ∈
      RestrictedUq.weightSpace (WeylModule.action C k ζ μ) x :=
    RestrictedUq.map_weightSpace_le hrep x
      ⟨_, WeylModule.highestWeightVector_mem_weightSpace C k ζ x, rfl⟩
  -- the weight `x` of the Weyl module of highest weight `μ` lies below `μ`
  have hxμ : μ - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) :=
    WeylModule.sub_mem_closure_of_weightSpace_ne_bot C ζ
      ((Submodule.ne_bot_iff _).2 ⟨_, hmem, hφ0⟩)
  -- `μ` is a weight of `N'`, hence of `X`
  have hN' : RestrictedUq.IsTypeOne (Algebra.lsmul k k N' :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k N') :=
    RestrictedUq.IsTypeOne.of_injective (f := N'.subtype.restrictScalars k)
      (fun a => LinearMap.ext fun w => rfl) N'.injective_subtype hX
  have hπrep : Hopf.IsRepHom (Algebra.lsmul k k N' :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k N')
      (WeylModule.action C k ζ μ) (π.restrictScalars k) :=
    fun a => LinearMap.ext fun u => π.map_smul a u
  have hvμ : WeylModule.highestWeightVector C k ζ μ ≠ 0 := by
    intro h0
    apply hφ0
    have htop : (⊤ : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (WeylModule C k ζ μ)) = ⊥ := by
      rw [← WeylModule.span_highestWeightVector C k ζ μ, h0, Submodule.span_zero_singleton]
    exact (Submodule.mem_bot _).1 (htop ▸ Submodule.mem_top)
  have hμX : RestrictedUq.weightSpace (Algebra.lsmul k k X :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X) μ ≠ ⊥ := by
    have hv : WeylModule.highestWeightVector C k ζ μ ∈
        (RestrictedUq.weightSpace (Algebra.lsmul k k N' :
          RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k N') μ).map
            (π.restrictScalars k) := by
      rw [RestrictedUq.IsTypeOne.map_weightSpace_eq hN' hπrep hπsurj μ]
      exact WeylModule.highestWeightVector_mem_weightSpace C k ζ μ
    obtain ⟨w, hw, hwv⟩ := hv
    refine (Submodule.ne_bot_iff _).2 ⟨(w : X), ?_, fun h0 => hvμ ?_⟩
    · exact RestrictedUq.map_weightSpace_le (f := N'.subtype.restrictScalars k)
        (fun a => LinearMap.ext fun u => rfl) μ ⟨w, hw, rfl⟩
    · rw [← hwv, show w = 0 from Subtype.ext h0, map_zero]
  obtain rfl : μ = x := hmax μ hμX hxμ
  -- an endomorphism of the Weyl module is a scalar
  obtain ⟨c, hc⟩ : ∃ c : k, c • WeylModule.highestWeightVector C k ζ μ =
      φ (WeylModule.highestWeightVector C k ζ μ) := by
    rw [WeylModule.weightSpace_self_eq_span C ζ hC μ] at hmem
    exact Submodule.mem_span_singleton.1 hmem
  have hφw : ∀ u, φ u = c • u := by
    intro u
    have hu : u ∈ Submodule.span (RestrictedUq (RootDatum.rootLattice C) k ζ)
        {WeylModule.highestWeightVector C k ζ μ} := by
      rw [WeylModule.span_highestWeightVector]
      exact Submodule.mem_top
    induction hu using Submodule.span_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff.1 hy]
      exact hc.symm
    | zero => rw [map_zero, smul_zero]
    | add a b _ _ ha hb => rw [map_add, ha, hb, smul_add]
    | smul a y _ hy => rw [map_smul, hy, smul_algebra_smul_comm]
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hφ0 (by rw [hφw, zero_smul])
  have hφf : ∀ u, φ u = 0 → u = 0 := fun u hu => by
    rw [hφw] at hu
    exact (smul_eq_zero.1 hu).resolve_left hc0
  refine ⟨Submodule.disjoint_def.2 ?_, le_antisymm (sup_le hD hle) ?_,
    (injective_iff_map_eq_zero f).2 fun u hu => hφf u ?_⟩
  · rintro _ ⟨u, rfl⟩ hyN
    rw [hφf u ((hπker (g u)).2 hyN), map_zero]
  · intro y hy
    have hker : π (⟨y, hy⟩ - g (c⁻¹ • π ⟨y, hy⟩)) = 0 := by
      rw [map_sub]
      change π ⟨y, hy⟩ - φ (c⁻¹ • π ⟨y, hy⟩) = 0
      rw [hφw, smul_smul, mul_inv_cancel₀ hc0, one_smul, sub_self]
    have hmemN : y - f (c⁻¹ • π ⟨y, hy⟩) ∈ N := (hπker _).1 hker
    exact Submodule.mem_sup.2 ⟨f (c⁻¹ • π ⟨y, hy⟩), ⟨_, rfl⟩, _, hmemN, by abel⟩
  · have : g u = 0 := Subtype.ext hu
    change π (g u) = 0
    rw [this, map_zero]

/-- In finite type, let `X` be a module of type 1 with a Weyl filtration, none of whose weights
is strictly above `x`, and let `f` be a nonzero homomorphism from the Weyl module of highest
weight `x` to `X`.  Then `f` is injective, and the quotient of `X` by the image of `f` has a
Weyl filtration. -/
theorem hasWeylFiltration_quotient_range_of_isFiniteType (hC : C.IsFiniteType)
    (hX : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k X : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X))
    {x : I → ℤ}
    (hmax : ∀ z : I → ℤ, RestrictedUq.weightSpace (Algebra.lsmul k k X :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X) z ≠ ⊥ →
      z - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → z = x)
    (f : WeylModule C k ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] X) (hf : f ≠ 0)
    (h : HasWeylFiltration C k ζ X) :
    Function.Injective f ∧ HasWeylFiltration C k ζ (X ⧸ LinearMap.range f) := by
  have hchain := (hasFiltration_iff_reflTransGen
    (fun y : {y : I → ℤ // C.IsDominant y} => WeylModule C k ζ y.1)).1 h
  obtain ⟨h1, h2⟩ := reflTransGen_isFiltrationStep_peel (LinearMap.range f)
    (Function.Injective f)
    (fun N N' hstep hD hDN =>
      disjoint_and_sup_eq_of_isFiltrationStep_of_isFiniteType C ζ hC hX hmax f hstep hD hDN)
    hchain le_top
  refine ⟨h2 fun hbot => hf ?_, hasFiltration_quotient_of_reflTransGen h1⟩
  exact LinearMap.range_eq_bot.1 hbot

end Step

end Tilting
