/-
The formal character is additive on short exact sequences and on filtrations.
-/
import Canon.Lemmas.Tilting.Character.Basic
import Canon.Lemmas.Tilting.FiltrationChain
import Canon.RootSystem.Multiplicity
import Canon.Tilting.Category

/-!
# Formal characters of extensions and of filtered modules

A surjective homomorphism from a representation of type 1 of the restricted quantum group is
surjective on every weight space, because the weight spaces of the target are independent.
Hence the dimensions of the weight spaces, and with them the formal characters, are additive on
short exact sequences, and the formal character of a module with a finite filtration is the sum
of the formal characters of the subquotients.

* `QuantumGroup.RestrictedUq.IsTypeOne.finrank_weightSpace_eq_add`: the dimensions of the weight
  spaces are additive on short exact sequences.
* `QuantumGroup.RestrictedUq.character_eq_add_of_exact`: the formal character is additive on
  short exact sequences.
* `Tilting.HasFiltration.exists_character_eq_sum`: the formal character of a filtered module is
  the sum of the formal characters of the subquotients.
* `Tilting.exists_character_eq_sum_of_hasFiltration_of`: the formal character of a module with a
  filtration by Weyl modules is a sum of formal characters of Weyl modules.
-/

namespace QuantumGroup.RestrictedUq

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ}
  {V U U' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]
  [AddCommGroup U'] [Module k U']
  {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V}
  {ρ₁ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k U}
  {ρ₂ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k U'}

/-- A surjective homomorphism from a representation of type 1 is surjective on every weight
space: a vector of weight `μ` of the target is the image of a vector of weight `μ`. -/
theorem IsTypeOne.exists_mem_weightSpace_of_surjective (hρ : IsTypeOne ρ) {g : V →ₗ[k] U'}
    (hg : Hopf.IsRepHom ρ ρ₂ g) (hs : Function.Surjective g) {μ : I → ℤ} {w : U'}
    (hw : w ∈ weightSpace ρ₂ μ) : ∃ v ∈ weightSpace ρ μ, g v = w := by
  classical
  obtain ⟨v, rfl⟩ := hs w
  have hv : v ∈ ⨆ x : I → ℤ, weightSpace ρ x := by rw [hρ]; exact Submodule.mem_top
  obtain ⟨c, hc, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hv
  have hsum' : ∑ y ∈ insert μ c.support, c y = v := by
    rw [← hsum]
    exact (Finset.sum_subset (Finset.subset_insert μ c.support)
      fun y _ hy => Finsupp.notMem_support_iff.1 hy).symm
  have hmem : ∀ y, g (c y) ∈ weightSpace ρ₂ y := fun y =>
    map_weightSpace_le hg y ⟨c y, hc y, rfl⟩
  have key := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 (iSupIndep_weightSpace ρ₂)
    (insert μ c.support) (fun y => g (c y) - if y = μ then g v else 0) (fun y _ => ?_) ?_ μ
    (Finset.mem_insert_self _ _)
  · refine ⟨c μ, hc μ, ?_⟩
    rw [if_pos rfl] at key
    exact sub_eq_zero.1 key
  · by_cases hy : y = μ
    · rw [if_pos hy]
      exact Submodule.sub_mem _ (hmem y) (hy ▸ hw)
    · rw [if_neg hy, sub_zero]
      exact hmem y
  · rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' (insert μ c.support) μ fun _ => g v,
      if_pos (Finset.mem_insert_self _ _), ← map_sum, hsum', sub_self]

/-- The dimensions of the weight spaces are additive on short exact sequences of
representations whose middle term is of type 1. -/
theorem IsTypeOne.finrank_weightSpace_eq_add [Module.Finite k V] (hρ : IsTypeOne ρ)
    {f : U →ₗ[k] V} {g : V →ₗ[k] U'} (hf : Hopf.IsRepHom ρ₁ ρ f) (hg : Hopf.IsRepHom ρ ρ₂ g)
    (hinj : Function.Injective f) (hsurj : Function.Surjective g)
    (hex : LinearMap.range f = LinearMap.ker g) (μ : I → ℤ) :
    Module.finrank k (weightSpace ρ μ) =
      Module.finrank k (weightSpace ρ₁ μ) + Module.finrank k (weightSpace ρ₂ μ) := by
  have h1 : (weightSpace ρ μ).map g = weightSpace ρ₂ μ := by
    refine le_antisymm (map_weightSpace_le hg μ) fun w hw => ?_
    obtain ⟨v, hv, rfl⟩ := hρ.exists_mem_weightSpace_of_surjective hg hsurj hw
    exact ⟨v, hv, rfl⟩
  have h2 : weightSpace ρ μ ⊓ LinearMap.ker g = (weightSpace ρ₁ μ).map f := by
    ext v
    constructor
    · rintro ⟨hv, hgv⟩
      rw [SetLike.mem_coe, ← hex] at hgv
      obtain ⟨u, rfl⟩ := hgv
      exact ⟨u, mem_weightSpace_of_injective hf hinj hv, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨map_weightSpace_le hf μ ⟨u, hu, rfl⟩, ?_⟩
      rw [SetLike.mem_coe, ← hex]
      exact ⟨u, rfl⟩
  have h3 := LinearMap.finrank_range_add_finrank_ker (g.domRestrict (weightSpace ρ μ))
  rw [LinearMap.range_domRestrict, h1, LinearMap.ker_domRestrict] at h3
  have h4 : Module.finrank k ((LinearMap.ker g).comap (weightSpace ρ μ).subtype) =
      Module.finrank k (weightSpace ρ₁ μ) := by
    rw [(Submodule.equivMapOfInjective (weightSpace ρ μ).subtype
      (weightSpace ρ μ).injective_subtype
      ((LinearMap.ker g).comap (weightSpace ρ μ).subtype)).finrank_eq,
      Submodule.map_comap_subtype, h2, ← (Submodule.equivMapOfInjective f hinj _).finrank_eq]
  rw [← h3, h4, add_comm]

/-- The formal character of the zero representation is zero. -/
theorem character_eq_zero_of_subsingleton [Subsingleton V]
    (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V) : character ρ = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun μ => ?_
  rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, AddMonoidAlgebra.single_zero]

/-- The formal character is additive on short exact sequences of representations of type 1. -/
theorem character_eq_add_of_exact
    (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V) [Module.Finite k V]
    (hρ : IsTypeOne ρ) {U : Type*} [AddCommGroup U] [Module k U] {U' : Type*} [AddCommGroup U']
    [Module k U'] (ρ₁ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k U)
    (ρ₂ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k U')
    (f : U →ₗ[k] V) (g : V →ₗ[k] U') (hf : Hopf.IsRepHom ρ₁ ρ f) (hg : Hopf.IsRepHom ρ ρ₂ g)
    (hinj : Function.Injective f) (hsurj : Function.Surjective g)
    (hex : LinearMap.range f = LinearMap.ker g) :
    character ρ = character ρ₁ + character ρ₂ := by
  have hU : Module.Finite k U := Module.Finite.of_injective f hinj
  have hU' : Module.Finite k U' := Module.Finite.of_surjective g hsurj
  apply AddMonoidAlgebra.coeff_injective
  ext μ
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_character, coeff_character,
    coeff_character, hρ.finrank_weightSpace_eq_add hf hg hinj hsurj hex μ, Nat.cast_add]

end QuantumGroup.RestrictedUq

namespace Tilting

open QuantumGroup

section Filtration

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ}
variable {ι : Type*} {W : ι → Type*} [∀ i, AddCommGroup (W i)]
  [∀ i, Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (W i)] [∀ i, Module k (W i)]
  [∀ i, IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) (W i)]
variable {V : Type*} [AddCommGroup V] [Module k V]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V] [Module.Finite k V]

/-- The formal character of a finite-dimensional module of type 1 over the restricted quantum
group that has a filtration with subquotients in a family of modules is the sum of the formal
characters of the subquotients of the filtration. -/
theorem HasFiltration.exists_character_eq_sum
    (hV : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k V : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V))
    (h : HasFiltration (RestrictedUq (RootDatum.rootLattice C) k ζ) W V) :
    ∃ (n : ℕ) (i : Fin n → ι),
      RestrictedUq.character
          (Algebra.lsmul k k V : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V) =
        ∑ j, RestrictedUq.character (Algebra.lsmul k k (W (i j)) :
          RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (W (i j))) := by
  rw [hasFiltration_iff_reflTransGen] at h
  have key : ∀ N : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) V,
      Relation.ReflTransGen (IsFiltrationStep W) ⊥ N → ∃ (n : ℕ) (i : Fin n → ι),
        RestrictedUq.character (Algebra.lsmul k k N :
            RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k N) =
          ∑ j, RestrictedUq.character (Algebra.lsmul k k (W (i j)) :
            RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (W (i j))) := by
    intro N hN
    induction hN with
    | refl =>
      refine ⟨0, Fin.elim0, ?_⟩
      rw [Finset.univ_eq_empty, Finset.sum_empty]
      exact RestrictedUq.character_eq_zero_of_subsingleton _
    | @tail N N' _ hstep ih =>
      obtain ⟨n, i, hi⟩ := ih
      obtain ⟨hle, i₀, ⟨e⟩⟩ := hstep
      have hfin : Module.Finite k N' := finite_submodule N'
      have hN' : RestrictedUq.IsTypeOne (Algebra.lsmul k k N' :
          RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k N') :=
        RestrictedUq.IsTypeOne.of_injective (f := N'.subtype.restrictScalars k)
          (fun a => LinearMap.ext fun w => rfl) N'.injective_subtype hV
      have hex := RestrictedUq.character_eq_add_of_exact
        (Algebra.lsmul k k N' :
          RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k N') hN'
        (Algebra.lsmul k k N :
          RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k N)
        (Algebra.lsmul k k (W i₀) :
          RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (W i₀))
        ((Submodule.inclusion hle).restrictScalars k)
        ((e.toLinearMap ∘ₗ (N.submoduleOf N').mkQ).restrictScalars k)
        (fun a => LinearMap.ext fun w => rfl)
        (fun a => LinearMap.ext fun w => (e.toLinearMap ∘ₗ (N.submoduleOf N').mkQ).map_smul a w)
        (Submodule.inclusion_injective hle) (e.surjective.comp (Submodule.mkQ_surjective _)) ?_
      · have hsum : ∀ F : ι → AddMonoidAlgebra ℤ (I → ℤ),
            ∑ j : Fin (n + 1), F (Fin.snoc (α := fun _ => ι) i i₀ j) = ∑ j, F (i j) + F i₀ :=
          fun F => by
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
        refine ⟨n + 1, Fin.snoc i i₀, ?_⟩
        rw [hex, hi]
        exact (hsum fun i => RestrictedUq.character (Algebra.lsmul k k (W i) :
          RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (W i))).symm
      · ext y
        change y ∈ LinearMap.range ((Submodule.inclusion hle).restrictScalars k) ↔
          e ((N.submoduleOf N').mkQ y) = 0
        rw [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        constructor
        · rintro ⟨x, rfl⟩
          exact x.2
        · intro hy
          exact ⟨⟨y.1, hy⟩, rfl⟩
  obtain ⟨n, i, hi⟩ := key ⊤ h
  refine ⟨n, i, ?_⟩
  rw [← hi]
  exact (RestrictedUq.character_eq_of_isRepHom
    (ρ := (Algebra.lsmul k k (⊤ : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) V) :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k _))
    (σ := (Algebra.lsmul k k V :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V))
    ((Submodule.topEquiv (R := RestrictedUq (RootDatum.rootLattice C) k ζ)
      (M := V)).restrictScalars k) fun a => LinearMap.ext fun w => rfl).symm

end Filtration

section Weyl

variable {I : Type*} (C : CartanDatum I) {k : Type*} [Field k] (ζ : kˣ)

/-- The formal character of a representation of type 1 with a filtration by Weyl modules of
highest weights in a set `p` is the sum of the Weyl characters of a finite family of weights
in `p`, the highest weights of the factors, provided that the formal characters of the Weyl
modules of highest weights in `p` are the Weyl characters. -/
theorem exists_character_eq_sum_of_hasFiltration_of (p : (I → ℤ) → Prop)
    (hW : ∀ y, p y → RestrictedUq.character (WeylModule.action C k ζ y) = C.weylCharacter y)
    (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ))
    (hM : RestrictedUq.IsTypeOne M.ρ)
    (h : letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
        Module.compHom M.V M.ρ.toRingHom
      HasFiltration (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (fun y : {y : I → ℤ // p y} => WeylModule C k ζ y.1) M.V) :
    ∃ (n : ℕ) (y : Fin n → I → ℤ), (∀ j, p (y j)) ∧
      RestrictedUq.character M.ρ = ∑ j, C.weylCharacter (y j) := by
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
    Module.compHom M.V M.ρ.toRingHom
  have : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
    ⟨fun c a v => by
      change M.ρ (c • a) v = c • M.ρ a v
      rw [map_smul, LinearMap.smul_apply]⟩
  have hρ : (Algebra.lsmul k k M.V :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k M.V) = M.ρ :=
    AlgHom.ext fun a => LinearMap.ext fun v => rfl
  have hact : ∀ y : I → ℤ, (Algebra.lsmul k k (WeylModule C k ζ y) :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (WeylModule C k ζ y)) =
      WeylModule.action C k ζ y := fun y => AlgHom.ext fun a => LinearMap.ext fun v => rfl
  obtain ⟨n, i, hi⟩ := HasFiltration.exists_character_eq_sum (by rw [hρ]; exact hM) h
  refine ⟨n, fun j => (i j).1, fun j => (i j).2, ?_⟩
  rw [← hρ, hi]
  exact Finset.sum_congr rfl fun j _ => by rw [hact, hW _ (i j).2]

end Weyl

end Tilting
