/-
Direct summands of modules with a Weyl filtration over the restricted quantum group of rank one.
-/
import Canon.Lemmas.Tilting.RankOneHighest
import Canon.Lemmas.Tilting.FiltrationPeel

/-!
# Direct summands of modules with a Weyl filtration, in rank one

Let `U` be the restricted quantum group of a Cartan datum of rank one at a unit `ζ` of a field.

* `Tilting.disjoint_and_sup_eq_of_isFiltrationStep`: let `f` be a homomorphism from the Weyl
  module of highest weight `x` to a finite-dimensional module `X` of type 1 none of whose
  weights is greater than `x`.  At the step `N ≤ N'` of a Weyl filtration of `X` at which the
  image of `f` enters, `N'` is the direct sum of `N` and the image, and `f` is injective.
* `Tilting.hasWeylFiltration_quotient_range`: hence the quotient of `X` by the image of `f` has a
  Weyl filtration, and `f` is injective unless it is zero.
-/

namespace Tilting

open QuantumGroup Module

section Step

variable {I : Type*} [Unique I] (C : CartanDatum I) {k : Type*} [Field k] (ζ : kˣ)
variable {X : Type*} [AddCommGroup X] [Module k X]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) X]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) X]

/-- In rank one, let `X` be a finite-dimensional module of type 1 none of whose weights is
greater than `x`, and let `f` be a homomorphism from the Weyl module of highest weight `x` to
`X`.  If `N ≤ N'` are submodules with `N' / N` a Weyl module of dominant highest weight, and
the image of `f` lies in `N'` but not in `N`, then `N'` is the direct sum of the image of `f`
and `N`, and `f` is injective. -/
theorem disjoint_and_sup_eq_of_isFiltrationStep [Module.Finite k X]
    (hX : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k X : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X))
    {x : I → ℤ}
    (hmax : ∀ z : I → ℤ, x default < z default →
      RestrictedUq.weightSpace (Algebra.lsmul k k X :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X) z = ⊥)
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
  have hm : μ default = ((μ default).toNat : ℤ) := (Int.toNat_of_nonneg (hμ default)).symm
  obtain ⟨j, hj⟩ := exists_eq_of_weightSpace_weylModule_ne_bot C k ζ μ (μ default).toNat hm
    (y := x) ((Submodule.ne_bot_iff _).2 ⟨_, hmem, hφ0⟩)
  have hN' : RestrictedUq.IsTypeOne (Algebra.lsmul k k N' :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k N') :=
    RestrictedUq.IsTypeOne.of_injective (f := N'.subtype.restrictScalars k)
      (fun a => LinearMap.ext fun w => rfl) N'.injective_subtype hX
  obtain ⟨p, hp⟩ := hπsurj (WeylModule.highestWeightVector C k ζ μ)
  let ℓ : N' →ₗ[k] k := LinearMap.proj (0 : Fin ((μ default).toNat + 1)) ∘ₗ
    (WeylModule.rankOneCoord C k ζ μ (μ default).toNat hm).toLinearMap ∘ₗ π.restrictScalars k
  have hℓp : ℓ p = 1 := by
    change WeylModule.rankOneCoord C k ζ μ (μ default).toNat hm (π p) 0 = 1
    rw [hp, WeylModule.rankOneCoord_highestWeightVector, Pi.single_eq_same]
  have hex : ∃ z : I → ℤ, ∃ w ∈ RestrictedUq.weightSpace (Algebra.lsmul k k N' :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k N') z, ℓ w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hker : (⨆ z : I → ℤ, RestrictedUq.weightSpace (Algebra.lsmul k k N' :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k N') z) ≤
          LinearMap.ker ℓ :=
      iSup_le fun z w hw => LinearMap.mem_ker.2 (hcon z w hw)
    unfold RestrictedUq.IsTypeOne at hN'
    rw [hN'] at hker
    have h1 := LinearMap.mem_ker.1 (hker (Submodule.mem_top : p ∈ ⊤))
    rw [hℓp] at h1
    exact one_ne_zero h1
  obtain ⟨z, w, hw, hℓw⟩ := hex
  have hπw : π w ∈ RestrictedUq.weightSpace (WeylModule.action C k ζ μ) z :=
    RestrictedUq.map_weightSpace_le (f := π.restrictScalars k)
      (fun a => LinearMap.ext fun u => π.map_smul a u) z ⟨w, hw, rfl⟩
  have hz : z default = ((μ default).toNat : ℤ) := by
    by_contra hne
    refine hℓw (rankOneCoord_eq_zero_of_mem_weightSpace C k ζ μ (μ default).toNat hm hπw 0 ?_)
    rw [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero]
    exact hne
  have hwX : (w : X) ∈ RestrictedUq.weightSpace (Algebra.lsmul k k X :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X) z :=
    RestrictedUq.map_weightSpace_le (f := N'.subtype.restrictScalars k)
      (fun a => LinearMap.ext fun u => rfl) z ⟨w, hw, rfl⟩
  have hw0 : (w : X) ≠ 0 := by
    intro h
    apply hℓw
    rw [show w = 0 from Subtype.ext h, map_zero]
  have hnlt : ¬ x default < z default := by
    intro hlt
    rw [hmax z hlt] at hwX
    exact hw0 ((Submodule.mem_bot k).1 hwX)
  have hxμ : μ default = x default := by omega
  obtain rfl : μ = x := funext fun i => by rw [Unique.eq_default i, hxμ]
  obtain ⟨c, hc⟩ := exists_eq_smul_of_isRepHom_weylModule C k ζ μ (μ default).toNat hm hrep
  have hφw : ∀ u, φ u = c • u := fun u => LinearMap.congr_fun hc u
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

/-- In rank one, let `X` be a finite-dimensional module of type 1 with a Weyl filtration, none
of whose weights is greater than `x`, and let `f` be a nonzero homomorphism from the Weyl
module of highest weight `x` to `X`.  Then `f` is injective, and the quotient of `X` by the
image of `f` has a Weyl filtration. -/
theorem hasWeylFiltration_quotient_range [Module.Finite k X]
    (hX : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k X : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X))
    {x : I → ℤ}
    (hmax : ∀ z : I → ℤ, x default < z default →
      RestrictedUq.weightSpace (Algebra.lsmul k k X :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X) z = ⊥)
    (f : WeylModule C k ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] X) (hf : f ≠ 0)
    (h : HasWeylFiltration C k ζ X) :
    Function.Injective f ∧ HasWeylFiltration C k ζ (X ⧸ LinearMap.range f) := by
  have hchain := (hasFiltration_iff_reflTransGen
    (fun y : {y : I → ℤ // C.IsDominant y} => WeylModule C k ζ y.1)).1 h
  obtain ⟨h1, h2⟩ := reflTransGen_isFiltrationStep_peel (LinearMap.range f)
    (Function.Injective f)
    (fun N N' hstep hD hDN =>
      disjoint_and_sup_eq_of_isFiltrationStep C ζ hX hmax f hstep hD hDN) hchain le_top
  refine ⟨h2 fun hbot => hf ?_, hasFiltration_quotient_of_reflTransGen h1⟩
  exact LinearMap.range_eq_bot.1 hbot

end Step

section Summand

universe u

variable {I : Type*} [Unique I] (C : CartanDatum I) {k : Type*} [Field k] (ζ : kˣ)

/-- The quotient of a finite-dimensional module over an algebra by a nonzero submodule has
smaller dimension. -/
theorem finrank_quotient_lt_of_ne_bot {A : Type*} [Ring A] [Algebra k A] {V : Type*}
    [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V] [Module.Finite k V]
    {D : Submodule A V} (hD : D ≠ ⊥) : finrank k (V ⧸ D) < finrank k V := by
  have h1 := Submodule.finrank_quotient_add_finrank (D.restrictScalars k)
  have h2 : finrank k (V ⧸ D.restrictScalars k) = finrank k (V ⧸ D) :=
    (Submodule.Quotient.restrictScalarsEquiv k D).finrank_eq
  obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).1 hD
  have h3 : 0 < finrank k (D.restrictScalars k) :=
    Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨a, ha⟩, fun h => ha0 (congrArg Subtype.val h)⟩
  omega

variable {V V' : Type u} [AddCommGroup V] [Module k V]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V]
  [AddCommGroup V'] [Module k V'] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V']
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V']

omit [Unique I] in
/-- The direct sum of two modules of type 1 is of type 1. -/
theorem isTypeOne_prod
    (hV : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k V : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V))
    (hV' : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k V' : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V')) :
    RestrictedUq.IsTypeOne (Algebra.lsmul k k (V × V') :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (V × V')) := by
  have e : (Algebra.lsmul k k (V × V') :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (V × V')) =
      Hopf.prodRep (Algebra.lsmul k k V) (Algebra.lsmul k k V') :=
    AlgHom.ext fun a => LinearMap.ext fun p => Prod.ext rfl rfl
  rw [e]
  exact RestrictedUq.IsTypeOne.prod hV hV'

/-- In rank one, let `V × V'` be a finite-dimensional module of type 1 with a Weyl filtration
and let `a` be a nonzero vector of `V` of a weight `x` such that no weight of `V` or of `V'` is
greater than `x`.  Then `V` has a nonzero submodule `D` with a Weyl filtration such that
`(V / D) × V'` has a Weyl filtration. -/
theorem exists_submodule_hasWeylFiltration_of_prod [Module.Finite k V] [Module.Finite k V']
    (hV : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k V : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V))
    (hV' : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k V' : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V'))
    {x : I → ℤ} {a : V}
    (ha : a ∈ RestrictedUq.weightSpace (Algebra.lsmul k k V :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V) x) (ha0 : a ≠ 0)
    (hmax : ∀ z : I → ℤ, x default < z default →
      RestrictedUq.weightSpace (Algebra.lsmul k k V :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V) z = ⊥ ∧
      RestrictedUq.weightSpace (Algebra.lsmul k k V' :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V') z = ⊥)
    (h : HasWeylFiltration C k ζ (V × V')) :
    ∃ D : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) V, D ≠ ⊥ ∧
      HasWeylFiltration C k ζ D ∧ HasWeylFiltration C k ζ ((V ⧸ D) × V') := by
  have hX := isTypeOne_prod C ζ hV hV'
  have hmaxX : ∀ z : I → ℤ, x default < z default →
      RestrictedUq.weightSpace (Algebra.lsmul k k (V × V') :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (V × V')) z = ⊥ := by
    intro z hz
    refine (Submodule.eq_bot_iff _).2 fun p hp => ?_
    have h1 : p.1 ∈ RestrictedUq.weightSpace (Algebra.lsmul k k V :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V) z :=
      RestrictedUq.map_weightSpace_le (f := LinearMap.fst k V V')
        (fun a => LinearMap.ext fun u => rfl) z ⟨p, hp, rfl⟩
    have h2 : p.2 ∈ RestrictedUq.weightSpace (Algebra.lsmul k k V' :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V') z :=
      RestrictedUq.map_weightSpace_le (f := LinearMap.snd k V V')
        (fun a => LinearMap.ext fun u => rfl) z ⟨p, hp, rfl⟩
    rw [(hmax z hz).1] at h1
    rw [(hmax z hz).2] at h2
    exact Prod.ext ((Submodule.mem_bot k).1 h1) ((Submodule.mem_bot k).1 h2)
  have hv : ((a, 0) : V × V') ∈ RestrictedUq.weightSpace (Algebra.lsmul k k (V × V') :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (V × V')) x :=
    RestrictedUq.map_weightSpace_le (f := LinearMap.inl k V V')
      (fun u => LinearMap.ext fun w => Prod.ext rfl (smul_zero u).symm) x ⟨a, ha, rfl⟩
  have hv0 : ((a, 0) : V × V') ≠ 0 := fun h0 => ha0 (congrArg Prod.fst h0)
  obtain ⟨hdom, f, hf⟩ := exists_linearMap_weylModule_of_maximal C ζ hv hmaxX hv0
  have hfne : f ≠ 0 := by
    rintro rfl
    exact hv0 hf.symm
  obtain ⟨hinj, hQ⟩ := hasWeylFiltration_quotient_range C ζ hX hmaxX f hfne h
  have hsnd : ∀ u, (f u).2 = 0 := by
    have h0 : LinearMap.snd (RestrictedUq (RootDatum.rootLattice C) k ζ) V V' ∘ₗ f = 0 := by
      refine LinearMap.ext_on (WeylModule.span_highestWeightVector C k ζ x) ?_
      intro w hw
      rw [Set.mem_singleton_iff] at hw
      rw [hw, LinearMap.comp_apply, hf]
      rfl
    exact fun u => LinearMap.congr_fun h0 u
  let f₁ : WeylModule C k ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] V :=
    LinearMap.fst (RestrictedUq (RootDatum.rootLattice C) k ζ) V V' ∘ₗ f
  have hinj₁ : Function.Injective f₁ := by
    refine (injective_iff_map_eq_zero f₁).2 fun u hu => hinj ?_
    rw [map_zero]
    exact Prod.ext hu (hsnd u)
  refine ⟨LinearMap.range f₁, ?_, ?_, ?_⟩
  · intro hbot
    have : a ∈ LinearMap.range f₁ := ⟨_, congrArg Prod.fst hf⟩
    rw [hbot] at this
    exact ha0 ((Submodule.mem_bot _).1 this)
  · exact hasFiltration_of_linearEquiv_apply
      (fun y : {y : I → ℤ // C.IsDominant y} => WeylModule C k ζ y.1) (i := ⟨x, hdom⟩)
      (LinearEquiv.ofInjective f₁ hinj₁).symm
  · let q : V × V' →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ]
        (V ⧸ LinearMap.range f₁) × V' :=
      LinearMap.prodMap (LinearMap.range f₁).mkQ LinearMap.id
    have hq : Function.Surjective q := by
      rintro ⟨y, b⟩
      obtain ⟨a', rfl⟩ := Submodule.mkQ_surjective _ y
      exact ⟨(a', b), rfl⟩
    have hker : LinearMap.ker q = LinearMap.range f := by
      ext p
      rw [LinearMap.mem_ker]
      constructor
      · intro hp
        have h1 : p.1 ∈ LinearMap.range f₁ :=
          (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.fst hp)
        have h2 : p.2 = 0 := congrArg Prod.snd hp
        obtain ⟨u, hu⟩ := h1
        exact ⟨u, Prod.ext hu ((hsnd u).trans h2.symm)⟩
      · rintro ⟨u, rfl⟩
        exact Prod.ext ((Submodule.Quotient.mk_eq_zero _).2 ⟨u, rfl⟩) (hsnd u)
    exact HasFiltration.of_linearEquiv
      ((Submodule.quotEquivOfEq _ _ hker.symm).trans (q.quotKerEquivOfSurjective hq)) hQ

omit [AddCommGroup V] [Module k V] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V] [AddCommGroup V']
  [Module k V'] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V']
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V'] in
/-- In rank one, if the direct sum of two finite-dimensional modules of type 1 has a Weyl
filtration, then both summands have Weyl filtrations; by induction on the dimension of the
sum. -/
theorem hasWeylFiltration_of_prod_aux (d : ℕ) :
    ∀ (V V' : Type u) [AddCommGroup V] [Module k V]
      [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V]
      [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V] [Module.Finite k V]
      [AddCommGroup V'] [Module k V'] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V']
      [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V'] [Module.Finite k V'],
      RestrictedUq.IsTypeOne (Algebra.lsmul k k V :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V) →
      RestrictedUq.IsTypeOne (Algebra.lsmul k k V' :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V') →
      finrank k V + finrank k V' = d → HasWeylFiltration C k ζ (V × V') →
      HasWeylFiltration C k ζ V ∧ HasWeylFiltration C k ζ V' := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro V V' _ _ _ _ _ _ _ _ _ _ hV hV' hd h
    rcases Nat.eq_zero_or_pos d with h0 | hpos
    · have hV0 : finrank k V = 0 := by omega
      have hV'0 : finrank k V' = 0 := by omega
      have : Subsingleton V := (Module.finrank_zero_iff (R := k)).1 hV0
      have : Subsingleton V' := (Module.finrank_zero_iff (R := k)).1 hV'0
      exact ⟨hasFiltration_of_subsingleton _, hasFiltration_of_subsingleton _⟩
    · have hX := isTypeOne_prod C ζ hV hV'
      have : Nontrivial (V × V') :=
        Module.nontrivial_of_finrank_pos (R := k) (by rw [Module.finrank_prod, hd]; exact hpos)
      obtain ⟨x, hx, hmax⟩ := exists_maximal_weight C ζ hX
      obtain ⟨p, hp, hp0⟩ := (Submodule.ne_bot_iff _).1 hx
      have hmax' : ∀ z : I → ℤ, x default < z default →
          RestrictedUq.weightSpace (Algebra.lsmul k k V :
            RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V) z = ⊥ ∧
          RestrictedUq.weightSpace (Algebra.lsmul k k V' :
            RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V') z = ⊥ := by
        intro z hz
        constructor
        · refine (Submodule.eq_bot_iff _).2 fun w hw => ?_
          have hmem : ((w, 0) : V × V') ∈ RestrictedUq.weightSpace (Algebra.lsmul k k (V × V') :
              RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (V × V')) z :=
            RestrictedUq.map_weightSpace_le (f := LinearMap.inl k V V')
              (fun u => LinearMap.ext fun w => Prod.ext rfl (smul_zero u).symm) z ⟨w, hw, rfl⟩
          rw [hmax z hz] at hmem
          exact congrArg Prod.fst ((Submodule.mem_bot k).1 hmem)
        · refine (Submodule.eq_bot_iff _).2 fun w hw => ?_
          have hmem : ((0, w) : V × V') ∈ RestrictedUq.weightSpace (Algebra.lsmul k k (V × V') :
              RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (V × V')) z :=
            RestrictedUq.map_weightSpace_le (f := LinearMap.inr k V V')
              (fun u => LinearMap.ext fun w => Prod.ext (smul_zero u).symm rfl) z ⟨w, hw, rfl⟩
          rw [hmax z hz] at hmem
          exact congrArg Prod.snd ((Submodule.mem_bot k).1 hmem)
      have hp1 : p.1 ∈ RestrictedUq.weightSpace (Algebra.lsmul k k V :
          RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V) x :=
        RestrictedUq.map_weightSpace_le (f := LinearMap.fst k V V')
          (fun a => LinearMap.ext fun u => rfl) x ⟨p, hp, rfl⟩
      have hp2 : p.2 ∈ RestrictedUq.weightSpace (Algebra.lsmul k k V' :
          RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V') x :=
        RestrictedUq.map_weightSpace_le (f := LinearMap.snd k V V')
          (fun a => LinearMap.ext fun u => rfl) x ⟨p, hp, rfl⟩
      by_cases ha : p.1 = 0
      · have hb : p.2 ≠ 0 := fun hb => hp0 (Prod.ext ha hb)
        obtain ⟨D, hD, hDW, hQ⟩ := exists_submodule_hasWeylFiltration_of_prod C ζ hV' hV hp2 hb
          (fun z hz => (hmax' z hz).symm)
          (HasFiltration.of_linearEquiv
            (LinearEquiv.prodComm (RestrictedUq (RootDatum.rootLattice C) k ζ) V V') h)
        have : Module.Finite k (V' ⧸ D) :=
          Module.Finite.of_surjective (D.mkQ.restrictScalars k) (Submodule.mkQ_surjective D)
        have hT : RestrictedUq.IsTypeOne (Algebra.lsmul k k (V' ⧸ D) :
            RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (V' ⧸ D)) :=
          RestrictedUq.IsTypeOne.of_surjective (f := D.mkQ.restrictScalars k)
            (fun a => LinearMap.ext fun w => rfl) (Submodule.mkQ_surjective D) hV'
        have hlt := finrank_quotient_lt_of_ne_bot (k := k) hD
        obtain ⟨h1, h2⟩ := ih (finrank k (V' ⧸ D) + finrank k V) (by omega) (V' ⧸ D) V hT hV
          rfl hQ
        exact ⟨h2, HasFiltration.of_submodule_quotient D hDW h1⟩
      · obtain ⟨D, hD, hDW, hQ⟩ := exists_submodule_hasWeylFiltration_of_prod C ζ hV hV' hp1 ha
          hmax' h
        have : Module.Finite k (V ⧸ D) :=
          Module.Finite.of_surjective (D.mkQ.restrictScalars k) (Submodule.mkQ_surjective D)
        have hT : RestrictedUq.IsTypeOne (Algebra.lsmul k k (V ⧸ D) :
            RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (V ⧸ D)) :=
          RestrictedUq.IsTypeOne.of_surjective (f := D.mkQ.restrictScalars k)
            (fun a => LinearMap.ext fun w => rfl) (Submodule.mkQ_surjective D) hV
        have hlt := finrank_quotient_lt_of_ne_bot (k := k) hD
        obtain ⟨h1, h2⟩ := ih (finrank k (V ⧸ D) + finrank k V') (by omega) (V ⧸ D) V' hT hV'
          rfl hQ
        exact ⟨HasFiltration.of_submodule_quotient D hDW h1, h2⟩

/-- In rank one, over a field, at every value of the parameter: the direct sum of two
finite-dimensional modules of type 1 has a Weyl filtration if and only if both summands have
Weyl filtrations. -/
theorem hasWeylFiltration_prod_iff [Module.Finite k V] [Module.Finite k V']
    (hV : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k V : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V))
    (hV' : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k V' : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V')) :
    HasWeylFiltration C k ζ (V × V') ↔ HasWeylFiltration C k ζ V ∧ HasWeylFiltration C k ζ V' :=
  ⟨hasWeylFiltration_of_prod_aux C ζ _ V V' hV hV' rfl,
    fun h => HasFiltration.prod h.1 h.2⟩

end Summand

section Rep

universe u

variable {I : Type*} [Unique I] (C : CartanDatum I) {k : Type*} [Field k] (ζ : kˣ)
variable {V V' : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup V'] [Module k V'] [Module.Finite k V']
  (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)
  (σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V')

/-- In rank one, over a field, at every value of the parameter: the direct sum of two
finite-dimensional representations of type 1 has a Weyl filtration if and only if both summands
have Weyl filtrations. -/
theorem hasWeylFiltration_prodRep_iff (hρ : RestrictedUq.IsTypeOne ρ)
    (hσ : RestrictedUq.IsTypeOne σ) :
    (letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (V × V') :=
        Module.compHom _ (Hopf.prodRep ρ σ).toRingHom;
      HasWeylFiltration C k ζ (V × V')) ↔
    (letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V :=
        Module.compHom V ρ.toRingHom;
      HasWeylFiltration C k ζ V) ∧
    (letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V' :=
        Module.compHom V' σ.toRingHom;
      HasWeylFiltration C k ζ V') := by
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V := Module.compHom V ρ.toRingHom
  have : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V :=
    ⟨fun c a v => by
      change ρ (c • a) v = c • ρ a v
      rw [map_smul, LinearMap.smul_apply]⟩
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V' :=
    Module.compHom V' σ.toRingHom
  have : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V' :=
    ⟨fun c a v => by
      change σ (c • a) v = c • σ a v
      rw [map_smul, LinearMap.smul_apply]⟩
  exact hasWeylFiltration_prod_iff C ζ (V := V) (V' := V') hρ hσ

end Rep

end Tilting
