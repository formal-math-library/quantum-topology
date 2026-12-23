/-
Indecomposable tilting modules of the restricted quantum group of rank one are determined by
their highest weight.
-/
import Canon.Lemmas.Hopf.FDRepSemisimple
import Canon.Lemmas.Tilting.IndecomposableEnd
import Canon.Lemmas.Tilting.RankOneExt
import Canon.Lemmas.Tilting.RankOneParity
import Canon.Lemmas.Tilting.RankOneSummand
import Canon.Lemmas.Tilting.RankOneSummandDual
import Canon.Lemmas.Tilting.TiltingIso
import Mathlib.RingTheory.Artinian.Module

/-!
# Uniqueness of indecomposable tilting modules, in rank one

Let `U` be the restricted quantum group of a Cartan datum of rank one at a unit `ζ` of a field
`k` of characteristic zero.

* `Tilting.bijective_of_apply_eq_of_indecomposable`: an endomorphism of a module of finite
  length whose only idempotent endomorphisms are `0` and `1` is bijective as soon as it fixes a
  nonzero vector (Fitting's lemma).
* `Tilting.exists_comp_eq_of_hasWeylFiltration_quotient`: a homomorphism to a module with a
  dual Weyl filtration extends along an injection whose cokernel has a Weyl filtration.
* `Tilting.nonempty_linearEquiv_of_indecomposable_of_isTilting`: two indecomposable tilting
  modules with vectors of the same maximal weight are isomorphic.
* `Tilting.nonempty_iso_of_isIndecomposableTilting`: two indecomposable tilting modules of the
  same highest weight are isomorphic objects of the category of representations.
* `Tilting.exists_comp_eq_id_of_isTilting`: in the category of representations, a short exact
  sequence of a representation of type 1 between two tilting modules splits.
* `Tilting.exists_isIndecomposableTilting`: a nonzero tilting module whose only idempotent
  endomorphisms are `0` and `1` is an indecomposable tilting module of some highest weight.
* `Tilting.isTilting_induction`: every tilting module is a direct sum of indecomposable tilting
  modules, as an induction principle.
-/

namespace Tilting

open QuantumGroup

section RankOne

universe u

variable {I : Type*} [Unique I] (C : CartanDatum I) {k : Type*} [Field k] [Algebra ℚ k] (ζ : kˣ)
variable {W : Type*} [AddCommGroup W] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) W]
variable {Q S : Type u} [AddCommGroup Q] [Module k Q]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) Q]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) Q] [Module.Finite k Q]
  [AddCommGroup S] [Module k S] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) S]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) S] [Module.Finite k S]

/-- In rank one, let `f : W → Q` be an injective homomorphism into a finite-dimensional module
of type 1 whose cokernel has a Weyl filtration, and let `S` be a finite-dimensional module of
type 1 with a dual Weyl filtration.  Then every homomorphism `W → S` extends to `Q`: the
pushout of the two maps is an extension of the cokernel by `S`, which splits. -/
theorem exists_comp_eq_of_hasWeylFiltration_quotient
    (hQ : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k Q : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k Q))
    (hS : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k S : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k S))
    (f : W →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Q) (hf : Function.Injective f)
    (hN : HasWeylFiltration C k ζ (Q ⧸ LinearMap.range f))
    (hSd : HasDualWeylFiltration C k ζ S)
    (g : W →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] S) :
    ∃ g' : Q →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] S, g' ∘ₗ f = g := by
  let D : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) (S × Q) :=
    LinearMap.range (LinearMap.prod g (-f))
  have hfinB : Module.Finite k ((S × Q) ⧸ D) :=
    Module.Finite.of_surjective (D.mkQ.restrictScalars k) (Submodule.mkQ_surjective D)
  have hB : RestrictedUq.IsTypeOne (Algebra.lsmul k k ((S × Q) ⧸ D) :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k ((S × Q) ⧸ D)) :=
    RestrictedUq.IsTypeOne.of_surjective (f := D.mkQ.restrictScalars k)
      (fun a => LinearMap.ext fun w => rfl) (Submodule.mkQ_surjective D)
      (isTypeOne_prod C ζ hS hQ)
  let i : S →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] (S × Q) ⧸ D :=
    D.mkQ ∘ₗ LinearMap.inl _ S Q
  let p : (S × Q) ⧸ D →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Q ⧸ LinearMap.range f :=
    D.liftQ ((LinearMap.range f).mkQ ∘ₗ LinearMap.snd _ S Q) (by
      rintro _ ⟨w, rfl⟩
      rw [LinearMap.mem_ker]
      change (LinearMap.range f).mkQ (-(f w)) = 0
      rw [map_neg, neg_eq_zero]
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨w, rfl⟩)
  have hi : Function.Injective i := by
    refine (injective_iff_map_eq_zero i).2 fun s hs => ?_
    obtain ⟨w, hw⟩ : ((s, 0) : S × Q) ∈ D := (Submodule.Quotient.mk_eq_zero D).1 hs
    have h1 : g w = s := congrArg Prod.fst hw
    have h2 : -(f w) = 0 := congrArg Prod.snd hw
    have h3 : w = 0 := hf (by rw [map_zero]; exact neg_eq_zero.1 h2)
    rw [← h1, h3, map_zero]
  have hp : Function.Surjective p := by
    intro y
    obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective _ y
    exact ⟨D.mkQ (0, q), rfl⟩
  have hip : Function.Exact i p := by
    intro y
    obtain ⟨⟨s, q⟩, rfl⟩ := Submodule.mkQ_surjective D y
    constructor
    · intro h0
      obtain ⟨w, hw⟩ : q ∈ LinearMap.range f := (Submodule.Quotient.mk_eq_zero _).1 h0
      refine ⟨s + g w, ?_⟩
      change D.mkQ (s + g w, 0) = D.mkQ (s, q)
      rw [← sub_eq_zero, ← map_sub]
      refine (Submodule.Quotient.mk_eq_zero D).2 ⟨w, ?_⟩
      rw [← hw]
      exact Prod.ext (by simp) (by simp)
    · rintro ⟨s', hs'⟩
      rw [← hs']
      change (LinearMap.range f).mkQ (0 : Q) = 0
      exact map_zero _
  obtain ⟨sec, hsec⟩ := exists_section_of_hasWeylFiltration_of_hasDualWeylFiltration C ζ hB hN
    hSd i p hi hp hip
  have hr : ∃ r : (S × Q) ⧸ D →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] S,
      r ∘ₗ i = LinearMap.id :=
    ((hip.split_tfae hi hp).out 0 1 rfl rfl).1 ⟨sec, hsec⟩
  obtain ⟨r, hr⟩ := hr
  refine ⟨r ∘ₗ D.mkQ ∘ₗ LinearMap.inr _ S Q, LinearMap.ext fun w => ?_⟩
  have h1 : D.mkQ ((0, f w) : S × Q) = i (g w) := by
    change D.mkQ (0, f w) = D.mkQ (g w, 0)
    rw [← sub_eq_zero, ← map_sub]
    refine (Submodule.Quotient.mk_eq_zero D).2 ⟨-w, ?_⟩
    exact Prod.ext (by simp) (by simp)
  change r (D.mkQ (0, f w)) = g w
  rw [h1]
  exact LinearMap.congr_fun hr (g w)

variable {X X' : Type u} [AddCommGroup X] [Module k X]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) X]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) X] [Module.Finite k X]
  [AddCommGroup X'] [Module k X'] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) X']
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) X'] [Module.Finite k X']

/-- In rank one two indecomposable tilting modules, finite-dimensional of type 1, that have
vectors of the same maximal weight `x` are isomorphic.  The Weyl module of highest weight `x`
embeds in both with cokernels that have Weyl filtrations, so each embedding extends to a
homomorphism from the other module; the two composites fix a vector of weight `x`, hence are
bijective. -/
theorem nonempty_linearEquiv_of_indecomposable_of_isTilting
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
    (hmax : ∀ z : I → ℤ, x default < z default →
      RestrictedUq.weightSpace (Algebra.lsmul k k X :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X) z = ⊥)
    (hmax' : ∀ z : I → ℤ, x default < z default →
      RestrictedUq.weightSpace (Algebra.lsmul k k X' :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X') z = ⊥) :
    Nonempty (X ≃ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] X') := by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hx
  obtain ⟨v', hv', hv'0⟩ := (Submodule.ne_bot_iff _).1 hx'
  obtain ⟨-, f, hf⟩ := exists_linearMap_weylModule_of_maximal C ζ hv hmax hv0
  obtain ⟨-, f', hf'⟩ := exists_linearMap_weylModule_of_maximal C ζ hv' hmax' hv'0
  have hfne : f ≠ 0 := by
    rintro rfl
    exact hv0 hf.symm
  have hfne' : f' ≠ 0 := by
    rintro rfl
    exact hv'0 hf'.symm
  obtain ⟨hinj, hN⟩ := hasWeylFiltration_quotient_range C ζ hX hmax f hfne hT.1
  obtain ⟨hinj', hN'⟩ := hasWeylFiltration_quotient_range C ζ hX' hmax' f' hfne' hT'.1
  obtain ⟨g, hg⟩ := exists_comp_eq_of_hasWeylFiltration_quotient C ζ hX hX' f hinj hN hT'.2 f'
  obtain ⟨g', hg'⟩ := exists_comp_eq_of_hasWeylFiltration_quotient C ζ hX' hX f' hinj' hN' hT.2 f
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

end RankOne

section FDRep

universe u

open CategoryTheory

variable {I : Type*} [Unique I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ)

/-- In rank one, over a field of characteristic zero and at every value of the parameter, two
indecomposable tilting modules of the same highest weight are isomorphic. -/
theorem nonempty_iso_of_isIndecomposableTilting {x : I → ℤ}
    {M M' : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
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
  have hmax : ∀ z : I → ℤ, x default < z default → RestrictedUq.weightSpace M.ρ z = ⊥ := by
    intro z hz
    by_contra hne
    have h0 := nonneg_of_mem_closure_simpleRoot C (hgr z hne)
    rw [Pi.sub_apply] at h0
    omega
  have hmax' : ∀ z : I → ℤ, x default < z default → RestrictedUq.weightSpace M'.ρ z = ⊥ := by
    intro z hz
    by_contra hne
    have h0 := nonneg_of_mem_closure_simpleRoot C (hgr' z hne)
    rw [Pi.sub_apply] at h0
    omega
  obtain ⟨e⟩ := nonempty_linearEquiv_of_indecomposable_of_isTilting C ζ (X := M.V) (X' := M'.V)
    hT1 hT1' hT2 hT2'
    (fun e hee => (hind ⟨e.restrictScalars k, fun a => LinearMap.ext fun v => e.map_smul a v⟩
      (Hopf.FDRep.hom_ext (LinearMap.ext fun v => LinearMap.congr_fun hee v))).imp
      (fun h0 => LinearMap.ext fun v => LinearMap.congr_fun (congrArg Subtype.val h0) v)
      fun h1 => LinearMap.ext fun v => LinearMap.congr_fun (congrArg Subtype.val h1) v)
    (fun e hee => (hind' ⟨e.restrictScalars k, fun a => LinearMap.ext fun v => e.map_smul a v⟩
      (Hopf.FDRep.hom_ext (LinearMap.ext fun v => LinearMap.congr_fun hee v))).imp
      (fun h0 => LinearMap.ext fun v => LinearMap.congr_fun (congrArg Subtype.val h0) v)
      fun h1 => LinearMap.ext fun v => LinearMap.congr_fun (congrArg Subtype.val h1) v)
    hx hx' hmax hmax'
  exact ⟨Hopf.FDRep.isoOfLinearEquiv (e.restrictScalars k)
    (fun a => LinearMap.ext fun v => e.map_smul a v)⟩

/-- In rank one, over a field of characteristic zero and at every value of the parameter, the
first extension group of a tilting module by a tilting module vanishes: for a short exact
sequence `0 → N → B → M → 0` of finite-dimensional representations in which `M` and `N` are
tilting modules and `B` is of type 1, the epimorphism `B → M` has a section. -/
theorem exists_comp_eq_id_of_isTilting
    {M N B : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (hM : isTilting C ζ M) (hN : isTilting C ζ N) (hB : RestrictedUq.IsTypeOne B.ρ)
    (i : N ⟶ B) (p : B ⟶ M) (hi : Function.Injective i) (hp : Function.Surjective p)
    (hip : Function.Exact i p) : ∃ s : M ⟶ B, s ≫ p = 𝟙 M := by
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
    Module.compHom M.V M.ρ.toRingHom
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) N.V :=
    Module.compHom N.V N.ρ.toRingHom
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) B.V :=
    Module.compHom B.V B.ρ.toRingHom
  have : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) B.V :=
    ⟨fun c a v => by
      change B.ρ (c • a) v = c • B.ρ a v
      rw [map_smul, LinearMap.smul_apply]⟩
  obtain ⟨s, hs⟩ := exists_section_of_hasWeylFiltration_of_hasDualWeylFiltration C ζ
    (Q := M.V) (S := N.V) (B := B.V) hB hM.2.1 hN.2.2
    { i.1 with map_smul' := fun a v => LinearMap.congr_fun (i.2 a) v }
    { p.1 with map_smul' := fun a v => LinearMap.congr_fun (p.2 a) v } hi hp hip
  have hsk : ∀ (c : k) (v : M.V), s (c • v) = c • s v := fun c v => by
    have h1 : c • v = (c • (1 : RestrictedUq (RootDatum.rootLattice C) k ζ)) • v := by
      change c • v = M.ρ (c • (1 : RestrictedUq (RootDatum.rootLattice C) k ζ)) v
      rw [map_smul, map_one, LinearMap.smul_apply, Module.End.one_apply]
    rw [h1, s.map_smul, smul_assoc, one_smul]
  exact ⟨⟨{ toFun := s, map_add' := s.map_add, map_smul' := hsk },
      fun a => LinearMap.ext fun v => s.map_smul a v⟩,
    Hopf.FDRep.hom_ext (LinearMap.ext fun v => LinearMap.congr_fun hs v)⟩

/-- In rank one a nonzero tilting module whose only idempotent endomorphisms are `0` and the
identity is an indecomposable tilting module of highest weight `x` for some `x`: a weight with
no greater weight is the greatest weight. -/
theorem exists_isIndecomposableTilting
    {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)} (hM : isTilting C ζ M)
    (hnt : Nontrivial M.V) (hind : ∀ e : M ⟶ M, e ≫ e = e → e = 0 ∨ e = 𝟙 M) :
    ∃ x : I → ℤ, IsIndecomposableTilting C ζ x M := by
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
    Module.compHom M.V M.ρ.toRingHom
  have : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
    ⟨fun c a v => by
      change M.ρ (c • a) v = c • M.ρ a v
      rw [map_smul, LinearMap.smul_apply]⟩
  obtain ⟨x, hx, hmax⟩ := exists_maximal_weight C ζ (X := M.V) hM.1
  refine ⟨x, hM, ⟨hnt, hind⟩, hx, fun y hy => ?_⟩
  refine sub_mem_closure_simpleRoot_of_maximal hM.1
    (fun e he hee => (hind ⟨e, he⟩ (Hopf.FDRep.hom_ext hee)).imp
      (fun h => congrArg Subtype.val h) fun h => congrArg Subtype.val h) hx
    (fun z hz hzx => ?_) hy
  have h0 := nonneg_of_mem_closure_simpleRoot C hzx
  rw [Pi.sub_apply] at h0
  by_contra hne
  have hne' : x default ≠ z default := fun h =>
    hne (funext fun i => by rw [Unique.eq_default i, h])
  exact hz (hmax z (by omega))

/-- In rank one every tilting module is a direct sum of indecomposable tilting modules: a
property of finite-dimensional representations that holds for the zero representations and for
the indecomposable tilting modules, and that passes to direct sums and to isomorphic
representations, holds for every tilting module.  A nonzero tilting module with an idempotent
endomorphism other than `0` and `1` is the direct sum of its range and its kernel, which are
tilting modules of smaller dimension. -/
theorem isTilting_induction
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
    · obtain ⟨x, hx⟩ := exists_isIndecomposableTilting C ζ hM hnt hind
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
      obtain ⟨hT1, hT2⟩ := (isTilting_prod_iff C ζ _ _).1 (isTilting_of_iso C ζ iso.symm hM)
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
