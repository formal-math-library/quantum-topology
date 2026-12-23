import Canon.Lemmas.Subfactor.BimodulePowers
import Canon.Lemmas.Subfactor.HasDualsIn
import Canon.Lemmas.Subfactor.SubalgebraPairing
import Canon.Lemmas.Subfactor.EvenPartSemisimple
import Canon.Lemmas.Subfactor.TensorPowerIterate
import Canon.Lemmas.Subfactor.TensorPowerRank
import Canon.Lemmas.SemisimpleAbelian.FullSubcategory
import Canon.Lemmas.TensorCat.ModuleLength
import Canon.Subfactor.PrincipalGraph
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.Simple

/-!
# Classes of bimodules inside the direct summands of the tensor powers of an algebra

Let `N` be a subalgebra of a complex algebra `M`, and let `P` be a class of bimodules over `N`
each of which is a direct summand of a finite direct sum of tensor powers of the bimodule `M`
over `N` (`Subfactor.SummandOfPowers`). If the tensor powers `M ⊗_N ⋯ ⊗_N M` are finitely
generated semisimple bimodules whose simple sub-bimodules have only scalar endomorphisms, then
the bimodules of `P` are finite direct sums of simple bimodules, which belong to `P` when `P` is
closed under direct summands, and the simple ones are the simple sub-bimodules of the tensor
powers, with finite-dimensional spaces of maps. If moreover `P` contains `M` and the unit
bimodule and is closed under tensor products and finite direct sums, `M` has a map onto `N` of
bimodules with a finite dual basis, and the centre of `N` is `ℂ`, then the full subcategory on
`P` is a semisimple tensor category, which is a fusion category when `N` has finite depth in
`M`.

These are the algebraic facts behind the even part of a subfactor of finite index, stated for a
class `P` given by its closure properties.

## Main statements

* `Subfactor.simple_bimodClass_iff`: in a class of semisimple bimodules closed under direct
  summands, the simple objects of the full subcategory are the simple bimodules.
* `Subfactor.exists_bicone_simple_of_le_summandOfPowers`: decomposition into simple bimodules.
* `Subfactor.exists_linearEquiv_submodule_of_simple_of_summandOfPowers`: the simple ones lie in
  the tensor powers.
* `Subfactor.bijective_algebraMap_end_unit`: the endomorphisms of the unit bimodule.
* `Subfactor.nonempty_rigidCategory_bimodClass`: duals.
* `Subfactor.isTensor_isSemisimple_bimodClass`, `Subfactor.isFusion_bimodClass`: the tensor
  category and the fusion category.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct MulOpposite
  ModuleCat.Algebra

universe w u

namespace Subfactor

/-! ### Simple objects of a class of semisimple bimodules -/

section SimpleObjects

variable {k : Type w} [CommRing k] {A : Type u} [Ring A] [Algebra k A]
  (P : ObjectProperty (BimodCatB k A)) [P.IsStableUnderRetracts]

/-- A sub-bimodule of a semisimple bimodule of a class closed under direct summands belongs to
the class: it is a direct summand. -/
theorem prop_of_mono_of_isSemisimpleModule {X Y : BimodCatB k A} (f : X ⟶ Y) [Mono f]
    (hss : IsSemisimpleModule (A ⊗[k] Aᵐᵒᵖ) Y.toModuleCat) (hY : P Y) : P X := by
  have hs : IsSplitMono f :=
    @isSplitMono_of_isSemisimpleModule (A ⊗[k] Aᵐᵒᵖ) _ _ _ hss f ‹Mono f›
  exact P.prop_of_retract ⟨f, retraction f, IsSplitMono.id f⟩ hY

variable (hP : ∀ X : BimodCatB k A, P X → IsSemisimpleModule (A ⊗[k] Aᵐᵒᵖ) X.toModuleCat)

include hP

/-- In the full subcategory on a class of semisimple bimodules closed under direct summands, a
monomorphism is a monomorphism of bimodules: its kernel is a direct summand of a bimodule of
the class, hence in the class, and its inclusion is killed by the monomorphism. -/
theorem mono_hom_of_mono_bimodClass {X Y : P.FullSubcategory} (f : X ⟶ Y) [Mono f] :
    Mono f.hom := by
  have hK : P (kernel f.hom) :=
    prop_of_mono_of_isSemisimpleModule P (kernel.ι f.hom) (hP _ X.property) X.property
  let K : P.FullSubcategory := ⟨kernel f.hom, hK⟩
  let κ : K ⟶ X := ObjectProperty.homMk (kernel.ι f.hom)
  have hk : κ ≫ f = 0 ≫ f := by
    rw [zero_comp]
    exact ObjectProperty.hom_ext _ (kernel.condition f.hom)
  have hk0 : κ = 0 := (cancel_mono f).1 hk
  exact Preadditive.mono_of_kernel_zero (congrArg (fun g : K ⟶ X => g.hom) hk0)

/-- In the full subcategory on a class of semisimple bimodules closed under direct summands, an
object is simple exactly when it is a simple object of the category of all bimodules. -/
theorem simple_bimodClass_iff_simple (X : P.FullSubcategory) : Simple X ↔ Simple X.obj := by
  constructor
  · intro hX
    have hsemi : IsSemisimpleModule (A ⊗[k] Aᵐᵒᵖ) X.obj.toModuleCat := hP _ X.property
    have hnt : Nontrivial X.obj.toModuleCat := by
      by_contra hnt
      rw [not_nontrivial_iff_subsingleton] at hnt
      have h0 : 𝟙 X.obj.toModuleCat = 0 :=
        ModuleCat.hom_ext (LinearMap.ext fun x => Subsingleton.elim _ _)
      exact id_nonzero X (ObjectProperty.hom_ext _ h0)
    obtain ⟨S, hS⟩ := IsSemisimpleModule.exists_simple_submodule (A ⊗[k] Aᵐᵒᵖ)
      X.obj.toModuleCat
    have hSnt : Nontrivial S := IsSimpleModule.nontrivial (A ⊗[k] Aᵐᵒᵖ) S
    let Y₀ : BimodCatB k A := ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) S
    let g : Y₀ ⟶ X.obj := ModuleCat.ofHom (Y := X.obj.toModuleCat) S.subtype
    have hg : Mono g :=
      (ModuleCat.mono_iff_injective (X := Y₀.toModuleCat) (Y := X.obj.toModuleCat) g).2
        S.injective_subtype
    let Y : P.FullSubcategory := ⟨Y₀, prop_of_mono_of_isSemisimpleModule P g hsemi X.property⟩
    let g' : Y ⟶ X := ObjectProperty.homMk g
    have hg' : Mono g' := P.ι.mono_of_mono_map hg
    have hne : g' ≠ 0 := by
      intro h0
      have hg0 : g = 0 := congrArg (fun φ : Y ⟶ X => φ.hom) h0
      obtain ⟨x, hx⟩ := exists_ne (0 : S)
      refine hx (S.injective_subtype ?_)
      have h1 : S.subtype x = 0 :=
        congrArg (fun φ : Y₀ ⟶ X.obj =>
          (@ModuleCat.Hom.hom (A ⊗[k] Aᵐᵒᵖ) _ Y₀.toModuleCat X.obj.toModuleCat φ) x) hg0
      exact h1.trans (map_zero S.subtype).symm
    have hiso : IsIso g' := (Simple.mono_isIso_iff_nonzero g').2 hne
    have hiso' : IsIso g := (ObjectProperty.isIso_hom_iff g').2 hiso
    have hY₀ : Simple Y₀ := (simple_iff_isSimpleModule' Y₀.toModuleCat).2 hS
    exact Simple.of_iso (asIso g).symm
  · intro hX
    refine ⟨fun {Y} f _ => ?_⟩
    have hmono : Mono f.hom := mono_hom_of_mono_bimodClass P hP f
    exact ((ObjectProperty.isIso_hom_iff f).symm.trans
      (Simple.mono_isIso_iff_nonzero f.hom)).trans
        (not_congr ⟨fun h => ObjectProperty.hom_ext _ h,
          fun h => congrArg (fun φ : Y ⟶ X => φ.hom) h⟩)

/-- In the full subcategory on a class of semisimple bimodules closed under direct summands, an
object is simple exactly when its bimodule is a simple bimodule. -/
theorem simple_bimodClass_iff (X : P.FullSubcategory) :
    Simple X ↔ IsSimpleModule (A ⊗[k] Aᵐᵒᵖ) X.obj.toModuleCat :=
  (simple_bimodClass_iff_simple P hP X).trans (simple_iff_isSimpleModule' X.obj.toModuleCat)

end SimpleObjects

variable {M : Type u} [Ring M] [Algebra ℂ M] (N : Subalgebra ℂ M)

attribute [local instance] Abelian.hasFiniteBiproducts

/-! ### Direct summands of sums of tensor powers are finitely generated semisimple modules -/

section Semisimple

variable (hss : ∀ j : ℕ, IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N j))
  (hfg : ∀ j : ℕ, Module.Finite (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N j))

include hss hfg in
/-- If the tensor powers are finitely generated semisimple bimodules over `N`, then so are all
the iterated tensor products over `N` of copies of the bimodule `M`, the unit bimodule
included. -/
theorem powerBimod.finite_iterate (a : ℕ) :
    Module.Finite (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ)
      ((fun Y : BimodCatB ℂ N => subalgebraBimod N ⊗ Y)^[a] (𝟙_ (BimodCatB ℂ N))).toModuleCat := by
  obtain ⟨j, g, hg⟩ := powerBimod.exists_mono_iterate N a
  have h1 : IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (powerBimod N j).toModuleCat := hss j
  have h2 : Module.Finite (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (powerBimod N j).toModuleCat := hfg j
  have hs : IsSplitMono g :=
    @isSplitMono_of_isSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) _ _ _ h1 g hg
  let r : (powerBimod N j).toModuleCat →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ]
      ((fun Y : BimodCatB ℂ N => subalgebraBimod N ⊗ Y)^[a] (𝟙_ (BimodCatB ℂ N))).toModuleCat :=
    @ModuleCat.Hom.hom _ _ (powerBimod N j).toModuleCat _ (retraction g)
  exact Module.Finite.of_surjective r fun x =>
    ⟨ModuleCat.Hom.hom g x, congrArg (fun f => ModuleCat.Hom.hom f x) (IsSplitMono.id g)⟩

include hss hfg in
/-- If the tensor powers are finitely generated semisimple bimodules over `N`, then every direct
summand of a finite direct sum of tensor powers of `M` over `N` is a finitely generated
semisimple module over the enveloping algebra of `N`. -/
theorem isSemisimpleModule_and_finite_of_summandOfPowers {X : BimodCatB ℂ N}
    (hX : SummandOfPowers (subalgebraBimod N) X) :
    IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) X.toModuleCat ∧
      Module.Finite (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) X.toModuleCat := by
  obtain ⟨ι, _, a, ⟨r⟩⟩ := hX
  let F : ι → ModuleCat.{u} (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) := fun i =>
    ((fun Y : BimodCatB ℂ N => subalgebraBimod N ⊗ Y)^[a i] (𝟙_ (BimodCatB ℂ N))).toModuleCat
  have hF1 : ∀ i, IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (F i) := fun i =>
    powerBimod.isSemisimpleModule_iterate N hss (a i)
  have hF2 : ∀ i, Module.Finite (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (F i) := fun i =>
    powerBimod.finite_iterate N hss hfg (a i)
  have h1 : IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (⨁ F : ModuleCat.{u} (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ)) :=
    isSemisimpleModule_biproduct F hF1
  have h2 : Module.Finite (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (⨁ F : ModuleCat.{u} (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ)) :=
    Module.Finite.equiv (ModuleCat.biproductIsoPi F).toLinearEquiv.symm
  let i : X.toModuleCat →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] (⨁ F : ModuleCat.{u} (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ)) :=
    @ModuleCat.Hom.hom _ _ X.toModuleCat (⨁ F) r.i
  let p : (⨁ F : ModuleCat.{u} (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ)) →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] X.toModuleCat :=
    @ModuleCat.Hom.hom _ _ (⨁ F) X.toModuleCat r.r
  have hpi : ∀ x, p (i x) = x := fun x =>
    congrArg (fun f => @ModuleCat.Hom.hom _ _ X.toModuleCat X.toModuleCat f x) r.retract
  exact ⟨IsSemisimpleModule.of_injective i (Function.LeftInverse.injective hpi),
    Module.Finite.of_surjective p fun x => ⟨i x, hpi x⟩⟩

include hss hfg in
/-- If the tensor powers are finitely generated semisimple bimodules over `N`, then every
bimodule of a class `P` of direct summands of finite direct sums of tensor powers, closed under
direct summands, is a direct sum of finitely many simple bimodules of `P`. -/
theorem exists_bicone_simple_of_le_summandOfPowers (P : ObjectProperty (BimodCatB ℂ N))
    [P.IsStableUnderRetracts] (hP : P ≤ SummandOfPowers (subalgebraBimod N))
    {X : BimodCatB ℂ N} (hX : P X) :
    ∃ (n : ℕ) (S : Fin n → BimodCatB ℂ N) (b : Bicone S),
      (∀ i, Simple (S i) ∧ P (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
  obtain ⟨h1, h2⟩ := isSemisimpleModule_and_finite_of_summandOfPowers N hss hfg (hP X hX)
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨φ⟩⟩ :=
    TensorCat.moduleCat_exists_bicone_simple (R := ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) X.toModuleCat
  have hr : ∀ i, b.ι i ≫ φ.inv ≫ φ.hom ≫ b.π i = 𝟙 (S i) := fun i => by
    rw [Iso.inv_hom_id_assoc]
    exact bicone_ι_π_self b i
  refine ⟨n, S, b, fun i => ⟨hS i, ?_⟩, ⟨hb⟩, ⟨φ⟩⟩
  exact P.prop_of_retract
    (⟨b.ι i ≫ φ.inv, φ.hom ≫ b.π i, (Category.assoc _ _ _).trans (hr i)⟩ : Retract (S i) X) hX

/-- Every simple direct summand of a finite direct sum of tensor powers of `M` over `N` is
isomorphic to a simple sub-bimodule of one of the tensor powers: it has a non-zero map to one of
the summands, which is injective. -/
theorem exists_linearEquiv_submodule_of_simple_of_summandOfPowers {X : BimodCatB ℂ N}
    (hX : SummandOfPowers (subalgebraBimod N) X) (hs : Simple X) :
    ∃ (j : ℕ) (S : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N j)),
      IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) S ∧
        Nonempty (S ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] X.toModuleCat) := by
  obtain ⟨ι, _, a, ⟨r⟩⟩ := hX
  have hne : ∃ i, r.i ≫ biproduct.π _ i ≠ 0 := by
    by_contra hall
    have h0 : r.i = 0 := biproduct.hom_ext _ _ fun i => by
      rw [zero_comp]
      exact not_not.1 fun hi => hall ⟨i, hi⟩
    have h1 : 𝟙 X = 0 := by rw [← r.retract, h0, zero_comp]
    exact Simple.not_isZero X ((IsZero.iff_id_eq_zero X).2 h1)
  obtain ⟨i, hi⟩ := hne
  have hm1 : Mono (r.i ≫ biproduct.π _ i) := mono_of_nonzero_from_simple hi
  obtain ⟨j, g, hg⟩ := powerBimod.exists_mono_iterate N (a i)
  let h : X ⟶ powerBimod N j := (r.i ≫ biproduct.π _ i) ≫ g
  have hm : Mono h := mono_comp' hm1 hg
  let φ : X.toModuleCat →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] TensorPowerSucc N j :=
    @ModuleCat.Hom.hom _ _ X.toModuleCat (powerBimod N j).toModuleCat h
  have hinj : Function.Injective φ :=
    (ModuleCat.mono_iff_injective (X := X.toModuleCat) (Y := (powerBimod N j).toModuleCat) h).1 hm
  have hsm : IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) X.toModuleCat :=
    (simple_iff_isSimpleModule' X.toModuleCat).1 hs
  exact ⟨j, LinearMap.range φ, IsSimpleModule.congr (LinearEquiv.ofInjective φ hinj).symm,
    ⟨(LinearEquiv.ofInjective φ hinj).symm⟩⟩

end Semisimple

/-! ### The simple direct summands -/

section Schur

variable (hsch : ∀ (j : ℕ) (S : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N j)),
  IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) S →
    ∀ f : S →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] S, ∃ z : ℂ, f = z • LinearMap.id)

include hsch in
/-- If the simple sub-bimodules of the tensor powers have only scalar endomorphisms, then so
have the simple direct summands of the finite direct sums of tensor powers. -/
theorem exists_eq_smul_id_of_simple_of_summandOfPowers {X : BimodCatB ℂ N}
    (hX : SummandOfPowers (subalgebraBimod N) X) (hs : Simple X) (f : X ⟶ X) :
    ∃ z : ℂ, f = z • 𝟙 X := by
  obtain ⟨j, S, hS, ⟨e⟩⟩ := exists_linearEquiv_submodule_of_simple_of_summandOfPowers N hX hs
  obtain ⟨z, hz⟩ := exists_eq_smul_id_of_linearEquiv (R := ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (X := ↥S)
    (Z := X.toModuleCat) e (hsch j S hS) (@ModuleCat.Hom.hom _ _ X.toModuleCat X.toModuleCat f)
  exact ⟨z, ModuleCat.hom_ext hz⟩

include hsch in
/-- If the simple sub-bimodules of the tensor powers have only scalar endomorphisms, then the
space of maps from a simple direct summand of a finite direct sum of tensor powers to a simple
bimodule is finite dimensional: it is zero or spanned by an isomorphism. -/
theorem finite_hom_of_simple_of_summandOfPowers {S T : BimodCatB ℂ N} (hS : Simple S)
    (hS' : SummandOfPowers (subalgebraBimod N) S) (hT : Simple T) :
    Module.Finite ℂ (S ⟶ T) := by
  by_cases h : ∀ t : S ⟶ T, t = 0
  · have : Subsingleton (S ⟶ T) := ⟨fun a b => (h a).trans (h b).symm⟩
    infer_instance
  · obtain ⟨t, ht⟩ := not_forall.1 h
    have hiso : IsIso t := isIso_of_hom_simple ht
    refine Module.Finite.of_surjective (LinearMap.toSpanSingleton ℂ (S ⟶ T) t) fun f => ?_
    obtain ⟨z, hz⟩ := exists_eq_smul_id_of_simple_of_summandOfPowers N hsch hS' hS (f ≫ inv t)
    refine ⟨z, ?_⟩
    rw [LinearMap.toSpanSingleton_apply]
    calc z • t = (z • 𝟙 S) ≫ t := by rw [Linear.smul_comp, Category.id_comp]
      _ = (f ≫ inv t) ≫ t := by rw [hz]
      _ = f := by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- At finite depth there are finitely many simple direct summands of the finite direct sums of
tensor powers up to isomorphism: each is isomorphic to the bimodule that labels a vertex of the
principal graph. -/
theorem exists_list_simple_of_isFiniteDepth_of_summandOfPowers (hfd : IsFiniteDepth N) :
    ∃ (m : ℕ) (R : Fin m → BimodCatB ℂ N), ∀ A : BimodCatB ℂ N, Simple A →
      SummandOfPowers (subalgebraBimod N) A → ∃ j, Nonempty (A ≅ R j) := by
  obtain ⟨V, hV, Γ, -, L, hL, -⟩ := hfd
  have hY : ∀ v, ∃ Y : BimodCatB ℂ N, ∀ T : SubBimodule N N N, L v = Sum.inl T →
      Nonempty (Y.toModuleCat ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] T.2) := by
    intro v
    cases hT : L v with
    | inl T =>
      exact ⟨ModuleCat.of (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) T.2, fun T' hT' => by
        cases hT'
        exact ⟨LinearEquiv.refl _ _⟩⟩
    | inr T => exact ⟨𝟙_ _, fun T' hT' => by cases hT'⟩
  choose Y hY using hY
  refine ⟨Nat.card V, fun i => Y ((Finite.equivFin V).symm i), fun A hA hA' => ?_⟩
  obtain ⟨j, S, hS, ⟨e⟩⟩ := exists_linearEquiv_submodule_of_simple_of_summandOfPowers N hA' hA
  obtain ⟨v, hv⟩ := hL.2.2.1 (Sum.inl ⟨j.succPNat, S⟩) hS
  cases hT : L v with
  | inl T =>
    rw [hT] at hv
    obtain ⟨e'⟩ := hv
    obtain ⟨e''⟩ := hY v T hT
    refine ⟨Finite.equivFin V v, ?_⟩
    show Nonempty (A ≅ Y ((Finite.equivFin V).symm (Finite.equivFin V v)))
    rw [Equiv.symm_apply_apply]
    exact ⟨(e.symm.trans (e'.trans e''.symm)).toModuleIso⟩
  | inr T =>
    rw [hT] at hv
    exact hv.elim

end Schur

/-! ### The unit bimodule -/

section Unit

/-- If the centre of `N` is `ℂ`, then the endomorphisms of the unit bimodule `N` are the
scalars: an endomorphism `f` is the multiplication by the central element `f 1`. -/
theorem bijective_algebraMap_end_unit [Nontrivial M]
    (hc : ∀ z : ↥N, (∀ a : ↥N, a * z = z * a) → ∃ c : ℂ, z = c • (1 : ↥N)) :
    Function.Bijective (algebraMap ℂ (End (𝟙_ (BimodCatB ℂ N)))) := by
  have hval : ∀ (c : ℂ) (a : ↥N),
      @ModuleCat.Hom.hom _ _ (regularBimod ℂ N) (regularBimod ℂ N)
        (algebraMap ℂ (End (𝟙_ (BimodCatB ℂ N))) c) (regularBimod.equiv ℂ N a) =
      regularBimod.equiv ℂ N (c • a) := fun c a => by
    rw [Algebra.algebraMap_eq_smul_one]
    apply (regularBimod.equiv ℂ N).symm.injective
    rw [AddEquiv.symm_apply_apply]
    exact (regularBimod.equiv_symm_base_smul c (regularBimod.equiv ℂ N a)).trans
      (by rw [AddEquiv.symm_apply_apply])
  constructor
  · intro c c' h
    have h1 := (hval c 1).symm.trans ((congrArg (fun g : End (𝟙_ (BimodCatB ℂ N)) =>
      @ModuleCat.Hom.hom _ _ (regularBimod ℂ N) (regularBimod ℂ N) g
        (regularBimod.equiv ℂ N 1)) h).trans (hval c' 1))
    have h2 : c • (1 : ↥N) = c' • (1 : ↥N) := (regularBimod.equiv ℂ N).injective h1
    have h3 : (1 : ↥N) ≠ 0 := fun h0 => one_ne_zero (congrArg Subtype.val h0 : (1 : M) = 0)
    exact smul_left_injective ℂ h3 h2
  · intro f
    let g : regularBimod ℂ N →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] regularBimod ℂ N :=
      @ModuleCat.Hom.hom _ _ (regularBimod ℂ N) (regularBimod ℂ N) f
    let z : ↥N := (regularBimod.equiv ℂ N).symm (g (regularBimod.equiv ℂ N 1))
    have hl : ∀ a : ↥N, g (regularBimod.equiv ℂ N a) = regularBimod.equiv ℂ N (a * z) := fun a => by
      have h1 : regularBimod.equiv ℂ N a =
          (a ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • regularBimod.equiv ℂ N 1 := by
        rw [regularBimod.smul_equiv, mul_one, MulOpposite.unop_one, mul_one]
      rw [h1, map_smul]
      apply (regularBimod.equiv ℂ N).symm.injective
      rw [regularBimod.equiv_symm_smul, AddEquiv.symm_apply_apply, MulOpposite.unop_one, mul_one]
    have hr : ∀ a : ↥N, g (regularBimod.equiv ℂ N a) = regularBimod.equiv ℂ N (z * a) := fun a => by
      have h1 : regularBimod.equiv ℂ N a =
          ((1 : ↥N) ⊗ₜ[ℂ] op a) • regularBimod.equiv ℂ N 1 := by
        rw [regularBimod.smul_equiv, mul_one, MulOpposite.unop_op, one_mul]
      rw [h1, map_smul]
      apply (regularBimod.equiv ℂ N).symm.injective
      rw [regularBimod.equiv_symm_smul, AddEquiv.symm_apply_apply, MulOpposite.unop_op, one_mul]
    obtain ⟨c, hcz⟩ := hc z fun a => (regularBimod.equiv ℂ N).injective ((hl a).symm.trans (hr a))
    refine ⟨c, ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
    obtain ⟨a, rfl⟩ := (regularBimod.equiv ℂ N).surjective x
    refine (hval c a).trans ?_
    rw [hl a, hcz, mul_smul_comm, mul_one]

end Unit

/-! ### The full subcategory on a class of direct summands of sums of tensor powers -/

section Category

variable (P : ObjectProperty (BimodCatB ℂ N)) [P.IsMonoidal] [P.IsClosedUnderFiniteProducts]
  [P.IsStableUnderRetracts] (hP : P ≤ SummandOfPowers (subalgebraBimod N))
  (hM : P (subalgebraBimod N))
  {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)
  (hEl : ∀ a ∈ N, ∀ x, E (a * x) = a * E x) (hEr : ∀ a ∈ N, ∀ x, E (x * a) = E x * a)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)

include hP hM hEN hEl hEr hb hbs in
/-- **Duals.** Let `P` be a class of direct summands of finite direct sums of tensor powers of
`M` over `N` that contains `M` and is closed under tensor products, finite direct sums and
direct summands. For a map `E : M → N` of bimodules over `N` and a finite dual basis of `M` over
`N`, every object of the full subcategory on `P` has a right dual and a left dual. -/
theorem nonempty_rigidCategory_bimodClass : Nonempty (RigidCategory P.FullSubcategory) := by
  have hG : HasDualsIn P (subalgebraBimod N) :=
    ⟨⟨_, hM, ⟨subalgebraBimod.exactPairing N hEN hEl hEr b bs hb hbs⟩⟩,
      ⟨_, hM, ⟨subalgebraBimod.exactPairing N hEN hEl hEr b bs hb hbs⟩⟩⟩
  exact nonempty_rigidCategory_fullSubcategory P fun X hX =>
    hasDualsIn_of_summandOfPowers P hG (hP X hX)

variable [Nontrivial M] (hNN : TensorPowerSucc.IsSchurSemisimple N N N)
  (hc : ∀ z : ↥N, (∀ a : ↥N, a * z = z * a) → ∃ c : ℂ, z = c • (1 : ↥N))

include hP hM hEN hEl hEr hb hbs hNN hc in
/-- **A semisimple tensor category of bimodules.** Let `N` be a subalgebra of a non-zero complex
algebra `M` such that

* the tensor powers `M ⊗_N ⋯ ⊗_N M` are finitely generated semisimple bimodules over `N`, and
  their simple sub-bimodules have only scalar endomorphisms;
* there are a map `E : M → N` of bimodules over `N` and a finite dual basis `b`, `bs` of `M`
  over `N`;
* the centre of `N` is `ℂ`;

and let `P` be a class of direct summands of finite direct sums of tensor powers of `M` over `N`
that contains `M` and is closed under tensor products, finite direct sums and direct summands.
Then the full subcategory on `P` is a tensor category over `ℂ`, and it is semisimple. No
finiteness of the set of simple bimodules is asked. -/
theorem isTensor_isSemisimple_bimodClass :
    TensorCat.IsTensor ℂ P.FullSubcategory ∧ TensorCat.IsSemisimple P.FullSubcategory := by
  have schur : ∀ {S T : BimodCatB ℂ N}, Simple S ∧ P S → Simple T ∧ P T →
      ∀ t : S ⟶ T, t ≠ 0 → IsIso t := fun hS hT t ht => by
    have := hS.1
    have := hT.1
    exact isIso_of_hom_simple ht
  have hfin : ∀ S T : BimodCatB ℂ N, Simple S ∧ P S → Simple T ∧ P T →
      Module.Finite ℂ (S ⟶ T) := fun S T hS hT =>
    finite_hom_of_simple_of_summandOfPowers N (fun j => (hNN j).2.2) hS.1 (hP S hS.2) hT.1
  have hdec : ∀ X : BimodCatB ℂ N, P X →
      ∃ (n : ℕ) (S : Fin n → BimodCatB ℂ N) (b : Bicone S),
        (∀ a, Simple (S a) ∧ P (S a)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) :=
    fun X hX => exists_bicone_simple_of_le_summandOfPowers N (fun j => (hNN j).1)
      (fun j => (hNN j).2.1) P hP hX
  have h1 : TensorCat.IsLocallyFinite ℂ P.FullSubcategory :=
    SemisimpleAbelian.isLocallyFinite_fullSubcategory_of_schur ℂ P (fun X => Simple X ∧ P X)
      schur hfin hdec
  have h2 : TensorCat.IsSemisimple P.FullSubcategory :=
    SemisimpleAbelian.isSemisimple_fullSubcategory_of_schur P (fun X => Simple X ∧ P X)
      schur hdec
  exact
    ⟨{ toIsLocallyFinite := h1
       rigid := nonempty_rigidCategory_bimodClass N P hP hM hEN hEl hEr b bs hb hbs
       monoidalPreadditiveB := inferInstance
       monoidalLinear := inferInstance
       unit_end := SemisimpleAbelian.bijective_algebraMap_end_fullSubcategory ℂ P
         (𝟙_ P.FullSubcategory) (bijective_algebraMap_end_unit N hc) }, h2⟩

include hP hM hEN hEl hEr hb hbs hNN hc in
/-- **A fusion category of bimodules.** In the situation of
`Subfactor.isTensor_isSemisimple_bimodClass`, if `N` has finite depth in `M`, the full
subcategory on `P` is a fusion category over `ℂ`: the simple bimodules of `P` are simple
sub-bimodules of the tensor powers, which label the finitely many vertices of the principal
graph. -/
theorem isFusion_bimodClass (hfd : IsFiniteDepth N) : TensorCat.IsFusion ℂ P.FullSubcategory := by
  have schur : ∀ {S T : BimodCatB ℂ N}, Simple S ∧ P S → Simple T ∧ P T →
      ∀ t : S ⟶ T, t ≠ 0 → IsIso t := fun hS hT t ht => by
    have := hS.1
    have := hT.1
    exact isIso_of_hom_simple ht
  have hfin : ∀ S T : BimodCatB ℂ N, Simple S ∧ P S → Simple T ∧ P T →
      Module.Finite ℂ (S ⟶ T) := fun S T hS hT =>
    finite_hom_of_simple_of_summandOfPowers N (fun j => (hNN j).2.2) hS.1 (hP S hS.2) hT.1
  have hdec : ∀ X : BimodCatB ℂ N, P X →
      ∃ (n : ℕ) (S : Fin n → BimodCatB ℂ N) (b : Bicone S),
        (∀ a, Simple (S a) ∧ P (S a)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) :=
    fun X hX => exists_bicone_simple_of_le_summandOfPowers N (fun j => (hNN j).1)
      (fun j => (hNN j).2.1) P hP hX
  obtain ⟨m, R, hR⟩ := exists_list_simple_of_isFiniteDepth_of_summandOfPowers N hfd
  have h1 : TensorCat.IsFiniteAbelian ℂ P.FullSubcategory :=
    SemisimpleAbelian.isFiniteAbelian_fullSubcategory_of_schur ℂ P (fun X => Simple X ∧ P X)
      schur hfin hdec R fun A hA => Or.inr (hR A hA.1 (hP A hA.2))
  have h2 := isTensor_isSemisimple_bimodClass N P hP hM hEN hEl hEr b bs hb hbs hNN hc
  exact
    { toIsLocallyFinite := h1.toIsLocallyFinite
      rigid := h2.1.rigid
      monoidalPreadditiveB := inferInstance
      monoidalLinear := inferInstance
      toIsSemisimple := h2.2
      enoughProjectives := h1.enoughProjectives
      finite_simples := h1.finite_simples
      unit_end := h2.1.unit_end }

end Category

end Subfactor
