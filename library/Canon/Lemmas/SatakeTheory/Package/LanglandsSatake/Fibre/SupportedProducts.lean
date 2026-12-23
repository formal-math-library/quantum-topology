import Canon.Lemmas.ClassicalLanglands.SixOperations.ExtendFromPart
import Canon.Lemmas.Homology.ExtExternalProduct
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.OpenPiece
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SupportedClasses

/-!
# Products of supported classes are supported

A complex whose cohomology lives on a closed subset is its own extension by zero from there, so a
map between complexes supported on two closed subsets factors through one supported on their
intersection. Exact functors that move the supports of modules move those of classes, and so the
product of a class supported off one open and a class supported off another is supported off both.

## Main results

* `LanglandsSatake.supportOutside_of_isZero_stalkAb_homology`
* `LanglandsSatake.exists_factor_sup`: maps between complexes supported on two closed subsets.
* `LanglandsSatake.factorsOutside_comp_sup`, `LanglandsSatake.factorsOutside_mapExactFunctor`
* `LanglandsSatake.factorsOutside_pairing`: products of supported classes.
-/

noncomputable section

universe t w w₀ w' w'' w₁ w₂ u

open CategoryTheory Limits Abelian TopologicalSpace Opposite ClassicalLanglands LanglandsStatement
  DerivedCategory

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] SheafOfModules.hasExt

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  [HasDerivedCategory.{w} (SheafOfModules.{u} R)]

section Union

variable {U : Opens X} [HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing U R))]

/-- A complex whose cohomology has zero stalks on `U` vanishes on `U`. -/
theorem supportOutside_of_isZero_stalkAb_homology {K : DerivedCategory (SheafOfModules.{u} R)}
    (h : ∀ i, ∀ x ∈ U, IsZero ((SheafOfModules.stalkAb R x).obj ((homologyFunctor _ i).obj K))) :
    supportOutside U R K := by
  refine isZero_of_isZero_homology fun i => IsZero.of_iso ?_
    (((restrictModules U R).mapDerivedHomologyIso i).app K)
  refine SheafOfModules.isZero_of_stalkAb _ fun x => ?_
  have := AddCommGrpCat.subsingleton_of_isZero (h i x.1 x.2)
  have hsub := (SixOperations.SheafRightQuotient.bijective_restrictStalkHom U
    ((homologyFunctor _ i).obj K) x).1.subsingleton
  exact @AddCommGrpCat.isZero_of_subsingleton _ hsub

/-- The stalks on `U` of the cohomology of a complex vanishing there are zero. -/
theorem isZero_stalkAb_homology_of_mem {K : DerivedCategory (SheafOfModules.{u} R)}
    (hK : supportOutside U R K) (i : ℤ) {x : X} (hx : x ∈ U) :
    IsZero ((SheafOfModules.stalkAb R x).obj ((homologyFunctor _ i).obj K)) :=
  RelativeBimodule.isZero_stalkAb_homology_of_supportOutside
    (f := TopCat.ofHom ⟨(Subtype.val : ((U : Set X)ᶜ : Set X) → X), continuous_subtype_val⟩)
    (by ext; simp) hK i (by simpa using hx)

variable {U₁ U₂ : Opens X} [HasDerivedCategory.{w₁} (SheafOfModules.{u} (restrictSheafRing U₁ R))]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} (restrictSheafRing U₂ R))]

/-- **A map between complexes supported on two closed subsets factors through one supported on
both.** -/
theorem exists_factor_sup {N N' : DerivedCategory (SheafOfModules.{u} R)}
    (hN : supportOutside U₁ R N) (hN' : supportOutside U₂ R N') (h : N ⟶ N')
    (hU : U ≤ U₁ ⊔ U₂) : FactorsOutside U h := by
  have hZ : IsClosed (U₂ : Set X)ᶜ := U₂.isOpen.isClosed_compl
  let E := extendByZero (R := R) hZ.isLocallyClosed
  obtain ⟨_, _⟩ := preservesFiniteLimits_and_colimits_extendByZero (R := R) hZ.isLocallyClosed
  let η : 𝟭 (SheafOfModules.{u} R) ⟶ E :=
    { app := fun M => restrictToClosed M hZ
      naturality := fun _ _ f => restrictToClosed_naturality f hZ }
  let e := mapDerivedCategoryIdIso (𝟭 (SheafOfModules.{u} R)) (Iso.refl _)
  let τ := e.inv ≫ NatTrans.mapDerived η
  let F : ComposableArrows (SheafOfModules.{u} R ⥤ SheafOfModules.{u} R) 1 := ComposableArrows.mk₁ η
  have : ∀ c, (F.obj c).Additive := fun c => by
    fin_cases c
    · exact inferInstanceAs (𝟭 (SheafOfModules.{u} R)).Additive
    · exact inferInstanceAs E.Additive
  have : ∀ c, PreservesFiniteLimits (F.obj c) := fun c => by
    fin_cases c
    · exact inferInstanceAs (PreservesFiniteLimits (𝟭 (SheafOfModules.{u} R)))
    · exact inferInstanceAs (PreservesFiniteLimits E)
  have : ∀ c, PreservesFiniteColimits (F.obj c) := fun c => by
    fin_cases c
    · exact inferInstanceAs (PreservesFiniteColimits (𝟭 (SheafOfModules.{u} R)))
    · exact inferInstanceAs (PreservesFiniteColimits E)
  have hτ : IsIso (τ.app N') := by
    have hd : IsIso ((NatTrans.mapDerived η).app N') := by
      refine (DerivedCategory.isIso_iff _ _).2 fun i => ?_
      have hn := mapDerivedHomologyIso_hom_naturality F (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
        i N'
      have : IsIso ((F.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).app
          ((homologyFunctor _ i).obj N')) :=
        isIso_restrictToClosed hZ fun x hx =>
          isZero_stalkAb_homology_of_mem hN' i (by simpa using hx)
      have hc := IsIso.comp_isIso' (((F.obj 0).mapDerivedHomologyIso i).app N').isIso_hom this
      refine @IsIso.of_isIso_comp_right _ _ _ _ _ _ _
        (((F.obj 1).mapDerivedHomologyIso i).app N').isIso_hom
            (Eq.subst (motive := fun f => IsIso f) hn.symm hc)
    rw [NatTrans.comp_app]
    infer_instance
  refine ⟨E.mapDerivedCategory.obj N, τ.app N, E.mapDerivedCategory.map h ≫ inv (τ.app N'), ?_, ?_⟩
  · refine supportOutside_of_isZero_stalkAb_homology fun i x hx => ?_
    refine IsZero.of_iso ?_
      ((SheafOfModules.stalkAb R x).mapIso ((E.mapDerivedHomologyIso i).app N))
    by_cases hx₂ : x ∈ ((U₂ : Set X)ᶜ : Set X)
    · have hx₁ : x ∈ U₁ := (hU hx).resolve_right hx₂
      exact (stalkExtendByZeroIso hZ.isLocallyClosed _ hx₂).isZero_iff.2
        (isZero_stalkAb_homology_of_mem hN i hx₁)
    · exact isZero_stalkAb_extendByZero _ _ hx₂
  · have hn : h ≫ τ.app N' = τ.app N ≫ E.mapDerivedCategory.map h := τ.naturality h
    rw [← Category.assoc, ← hn, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- **A composite of maps supported off two opens is supported off their union.** -/
theorem factorsOutside_comp_sup {A B C : DerivedCategory (SheafOfModules.{u} R)} {f : A ⟶ B}
    {g : B ⟶ C} (hf : FactorsOutside U₁ f) (hg : FactorsOutside U₂ g) (hU : U ≤ U₁ ⊔ U₂) :
    FactorsOutside U (f ≫ g) := by
  obtain ⟨N, u, v, hN, rfl⟩ := hf
  obtain ⟨N', u', v', hN', rfl⟩ := hg
  have key := ((exists_factor_sup (U := U) hN hN' (v ≫ u') hU).comp v').precomp u
  simpa only [Category.assoc] using key

end Union

section Functor

variable {Y : TopCat.{u}} {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  [HasDerivedCategory.{w''} (SheafOfModules.{u} S)] {U : Opens X} {V : Opens Y}
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing U R))]
  [HasDerivedCategory.{w₀} (SheafOfModules.{u} (restrictSheafRing V S))]
  (F : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S) [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F]

/-- An exact functor moving the supports of modules moves the supports of classes. -/
theorem factorsOutside_mapExactFunctor
    (hF : ∀ M, (∀ x ∈ U, IsZero ((SheafOfModules.stalkAb R x).obj M)) →
      ∀ y ∈ V, IsZero ((SheafOfModules.stalkAb S y).obj (F.obj M)))
    {O M : SheafOfModules.{u} R} {m : ℕ} {a : Ext O M m} (ha : FactorsOutside U a.hom) :
    FactorsOutside V (a.mapExactFunctor F).hom := by
  obtain ⟨N, u, v, hN, huv⟩ := ha
  have h : FactorsOutside V (F.mapDerivedCategory.map a.hom) := by
    refine ⟨F.mapDerivedCategory.obj N, F.mapDerivedCategory.map u, F.mapDerivedCategory.map v,
      supportOutside_of_isZero_stalkAb_homology fun i y hy => ?_, by rw [← Functor.map_comp, huv]⟩
    exact IsZero.of_iso (hF _ (fun x hx => isZero_stalkAb_homology_of_mem hN i hx) y hy)
      ((SheafOfModules.stalkAb S y).mapIso ((F.mapDerivedHomologyIso i).app N))
  rw [Ext.mapExactFunctor_hom, ShiftedHom.map]
  exact (((h.comp _).comp _).precomp _)

end Functor

end SatakePackage.LanglandsSatake

namespace SatakePackage.LanglandsSatake

open SatakePackage

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {U₁ U₂ U : Opens X}

/-- Composites of classes supported off two opens are supported off their union. -/
theorem factorsOutside_comp {A B C : SheafOfModules.{u} R} {p q n : ℕ} {a : Ext A B p}
    {b : Ext B C q} (h : p + q = n) (ha : FactorsOutside U₁ a.hom) (hb : FactorsOutside U₂ b.hom)
    (hU : U ≤ U₁ ⊔ U₂) : FactorsOutside U (a.comp b h).hom := by
  rw [Ext.comp_hom, ShiftedHom.comp, ← Category.assoc]
  exact (factorsOutside_comp_sup ha (hb.shift (p : ℤ)) hU).comp _

variable {k : Type t} [Field k] {X₁ X₂ : TopCat.{u}}
  {R₁ : Sheaf (Opens.grothendieckTopology X₁) RingCat.{u}}
  {R₂ : Sheaf (Opens.grothendieckTopology X₂) RingCat.{u}}
  [Linear k (SheafOfModules.{u} R)] [Linear k (SheafOfModules.{u} R₁)]
  [Linear k (SheafOfModules.{u} R₂)]
  (B : SheafOfModules.{u} R₁ ⥤ SheafOfModules.{u} R₂ ⥤ SheafOfModules.{u} R)
  [∀ M, (B.obj M).Additive] [∀ M, (B.obj M).Linear k]
  [∀ M, PreservesFiniteLimits (B.obj M)] [∀ M, PreservesFiniteColimits (B.obj M)]
  [∀ N, (B.flip.obj N).Additive] [∀ N, (B.flip.obj N).Linear k]
  [∀ N, PreservesFiniteLimits (B.flip.obj N)] [∀ N, PreservesFiniteColimits (B.flip.obj N)]
  {V₁ : Opens X₁} {V₂ : Opens X₂}

/-- **Products of supported classes are supported.** -/
theorem factorsOutside_pairing
    (hB₁ : ∀ M N, (∀ x ∈ V₁, IsZero ((SheafOfModules.stalkAb R₁ x).obj M)) →
      ∀ y ∈ U₁, IsZero ((SheafOfModules.stalkAb R y).obj ((B.obj M).obj N)))
    (hB₂ : ∀ M N, (∀ x ∈ V₂, IsZero ((SheafOfModules.stalkAb R₂ x).obj N)) →
      ∀ y ∈ U₂, IsZero ((SheafOfModules.stalkAb R y).obj ((B.obj M).obj N)))
    {M M' : SheafOfModules.{u} R₁} {N N' : SheafOfModules.{u} R₂} {p q n : ℕ} (h : p + q = n)
    {a : Ext M M' p} {b : Ext N N' q} (ha : FactorsOutside V₁ a.hom)
    (hb : FactorsOutside V₂ b.hom) (hU : U ≤ U₁ ⊔ U₂) :
    FactorsOutside U (ExtExternal.pairing (k := k) B h a b).hom := by
  rw [ExtExternal.pairing_apply]
  exact factorsOutside_comp h
    (factorsOutside_mapExactFunctor (B.flip.obj N) (fun L hL => hB₁ L N hL) ha)
    (factorsOutside_mapExactFunctor (B.obj M') (hB₂ M') hb) hU

end SatakePackage.LanglandsSatake

end
