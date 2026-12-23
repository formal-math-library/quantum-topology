import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.Proper.HolonomicSupport
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SupportedProducts

/-!
# Classes with supports as maps into supported parts

Restriction `M ⟶ M_Z` to a closed subset is bijective on maps into complexes supported on it. A
holonomic complex has a part supported away from an open, holonomic and universal among all
complexes of modules. So the maps out of `M_Z` are the maps out of `M` into that part, and if `N`
is supported on `Z` and `x_Z` extends `x : M ⟶ N`, composites with `x_Z` give every map out of
`M_Z` as soon as composites with `x` give every map into that part, and conversely.

## Main results

* `SatakeTheory.bijective_map_restrictToClosed_comp`
* `SatakeTheory.exists_holonomic_supportedPart`
* `SatakeTheory.bijective_restrictToClosed_lift`, `SatakeTheory.surjective_comp_iff_of_supportedPart`
-/

noncomputable section

universe w w' u u₁ v₁

open CategoryTheory Limits Abelian TopologicalSpace Opposite ClassicalLanglands LanglandsStatement
  DerivedCategory LanglandsSatake SatakePackage.LanglandsSatake

namespace SatakePackage.SatakeTheory

/-- A transformation of exact functors out of the identity is invertible on the complexes on
whose cohomology it is. -/
theorem exists_natTrans_isIso_of_homology {A : Type u₁} [Category.{v₁} A] [Abelian A]
    [HasDerivedCategory.{w} A] (E : A ⥤ A) [E.Additive] [PreservesFiniteLimits E]
    [PreservesFiniteColimits E] (η : 𝟭 A ⟶ E) :
    ∃ τ : 𝟭 (DerivedCategory A) ⟶ E.mapDerivedCategory, ∀ K : DerivedCategory A,
      (∀ i, IsIso (η.app ((homologyFunctor A i).obj K))) → IsIso (τ.app K) := by
  let F : ComposableArrows (A ⥤ A) 1 := ComposableArrows.mk₁ η
  have : ∀ c, (F.obj c).Additive := fun c => by
    fin_cases c
    · exact inferInstanceAs (𝟭 A).Additive
    · exact inferInstanceAs E.Additive
  have : ∀ c, PreservesFiniteLimits (F.obj c) := fun c => by
    fin_cases c
    · exact inferInstanceAs (PreservesFiniteLimits (𝟭 A))
    · exact inferInstanceAs (PreservesFiniteLimits E)
  have : ∀ c, PreservesFiniteColimits (F.obj c) := fun c => by
    fin_cases c
    · exact inferInstanceAs (PreservesFiniteColimits (𝟭 A))
    · exact inferInstanceAs (PreservesFiniteColimits E)
  let f : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
  refine ⟨(mapDerivedCategoryIdIso (𝟭 A) (Iso.refl _)).inv ≫ NatTrans.mapDerived η, fun K hK => ?_⟩
  suffices IsIso ((NatTrans.mapDerived η).app K) by
    rw [NatTrans.comp_app]
    infer_instance
  refine (DerivedCategory.isIso_iff _ _).2 fun i => ?_
  have : IsIso ((F.map f).app ((homologyFunctor A i).obj K)) := hK i
  have h := IsIso.comp_isIso' (((F.obj 0).mapDerivedHomologyIso i).app K).isIso_hom this
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _
    (((F.obj 1).mapDerivedHomologyIso i).app K).isIso_hom
    (Eq.subst (motive := fun g => IsIso g) (mapDerivedHomologyIso_hom_naturality F f i K).symm h)

section Sheaves

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  [HasDerivedCategory.{w} (SheafOfModules.{u} R)] {Z : Set X} (hZ : IsClosed Z) {U : Opens X}
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing U R))]

omit [HasDerivedCategory.{w} (SheafOfModules.{u} R)] in
/-- Extension by zero inverts restriction to the closed subset. -/
theorem isIso_map_restrictToClosed (M : SheafOfModules.{u} R) :
    IsIso ((extendByZero hZ.isLocallyClosed).map (restrictToClosed M hZ)) := by
  let E := extendByZero (R := R) hZ.isLocallyClosed
  suffices E.map (restrictToClosed M hZ) = restrictToClosed (E.obj M) hZ from
    this.symm ▸ isIso_restrictToClosed hZ fun _ hx => isZero_stalkAb_extendByZero _ M hx
  refine SheafOfModules.hom_ext_stalkAb fun x => ?_
  by_cases hx : x ∈ Z
  · have : IsIso ((SheafOfModules.stalkAb R x).map (restrictToClosed M hZ)) := by
      have : IsIso ((SheafOfModules.stalkAb R x).map (restrictToClosed M hZ) ≫
          (stalkExtendByZeroIso hZ.isLocallyClosed M hx).hom) := by
        rw [restrictToClosed_stalk hZ hx]
        infer_instance
      exact IsIso.of_isIso_comp_right _ (stalkExtendByZeroIso hZ.isLocallyClosed M hx).hom
    rw [← cancel_epi ((SheafOfModules.stalkAb R x).map (restrictToClosed M hZ)),
      ← Functor.map_comp, ← Functor.map_comp, restrictToClosed_naturality (restrictToClosed M hZ)
          hZ]
  · exact (isZero_stalkAb_extendByZero hZ.isLocallyClosed _ hx).eq_of_tgt _ _

variable (hU : (U : Set X) = Zᶜ)

include hU in
/-- **Restriction to a closed subset is bijective on maps into complexes supported on it.** -/
theorem bijective_map_restrictToClosed_comp (M : SheafOfModules.{u} R)
    {K : DerivedCategory (SheafOfModules.{u} R)} (hK : supportOutside U R K) :
    Function.Bijective fun a : (singleFunctor _ 0).obj ((extendByZero hZ.isLocallyClosed).obj M) ⟶ K
      => (singleFunctor _ 0).map (restrictToClosed M hZ) ≫ a := by
  let E := extendByZero (R := R) hZ.isLocallyClosed
  obtain ⟨_, _⟩ := preservesFiniteLimits_and_colimits_extendByZero (R := R) hZ.isLocallyClosed
  obtain ⟨τ, hτ⟩ := exists_natTrans_isIso_of_homology E
    { app := fun M => restrictToClosed M hZ
      naturality := fun _ _ f => restrictToClosed_naturality f hZ }
  have hsupp : ∀ {L : DerivedCategory (SheafOfModules.{u} R)}, supportOutside U R L →
      IsIso (τ.app L) := fun hL => hτ _ fun i => isIso_restrictToClosed hZ fun x hx =>
        isZero_stalkAb_homology_of_mem hL i (hU.ge hx)
  let a := (singleFunctor (SheafOfModules.{u} R) 0).map (restrictToClosed M hZ)
  have hA : supportOutside U R ((singleFunctor _ 0).obj (E.obj M)) :=
    supportOutside_single_of_isZero_stalkAb fun x hx =>
      isZero_stalkAb_extendByZero _ M fun h => hU.le hx h
  have := hsupp hA
  have := hsupp hK
  have hEa : IsIso (E.mapDerivedCategory.map a) :=
    haveI := isIso_map_restrictToClosed hZ M
    haveI : IsIso ((singleFunctor (SheafOfModules.{u} R) 0).map
      (E.map (restrictToClosed M hZ))) := inferInstance
    (NatIso.isIso_map_iff (E.mapDerivedCategorySingleFunctor 0) (restrictToClosed M hZ)).2
      this
  have hn : ∀ {P Q : DerivedCategory (SheafOfModules.{u} R)} (g : P ⟶ Q),
      g ≫ τ.app Q = τ.app P ≫ E.mapDerivedCategory.map g := fun g => τ.naturality g
  refine ⟨fun p q h => ?_, fun g => ?_⟩
  · have hE : E.mapDerivedCategory.map p = E.mapDerivedCategory.map q := by
      have := @IsIso.epi_of_iso _ _ _ _ _ hEa
      exact (cancel_epi (E.mapDerivedCategory.map a)).1
        ((E.mapDerivedCategory.map_comp a p).symm.trans
          ((congrArg E.mapDerivedCategory.map h).trans (E.mapDerivedCategory.map_comp a q)))
    refine (cancel_mono (τ.app K)).1 ?_
    exact (hn p).trans ((congrArg (τ.app _ ≫ ·) hE).trans (hn q).symm)
  · refine ⟨τ.app _ ≫ @inv _ _ _ _ _ hEa ≫ E.mapDerivedCategory.map g ≫
      inv (τ.app K), ?_⟩
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hn a)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (τ.app _ ≫ ·)
      (@IsIso.hom_inv_id_assoc _ _ _ _ _ hEa _ _)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ inv (τ.app K)) (hn g).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (IsIso.hom_inv_id _)).trans
        (Category.comp_id g))))

variable {M : SheafOfModules.{u} R} {T G : DerivedCategory (SheafOfModules.{u} R)} {ε : G ⟶ T}
  (hG : supportOutside U R G)
  (hε : ∀ K, supportOutside U R K → Function.Bijective fun a : K ⟶ G => a ≫ ε)

include hU hG hε in
/-- **The maps out of `M_Z` are the maps out of `M` into the supported part.** -/
theorem bijective_restrictToClosed_lift :
    ∃ Φ : ((singleFunctor _ 0).obj M ⟶ G) ≃
        ((singleFunctor _ 0).obj ((extendByZero hZ.isLocallyClosed).obj M) ⟶ T),
      ∀ a : (singleFunctor _ 0).obj ((extendByZero hZ.isLocallyClosed).obj M) ⟶ G,
        Φ ((singleFunctor _ 0).map (restrictToClosed M hZ) ≫ a) = a ≫ ε := by
  have h₁ := bijective_map_restrictToClosed_comp hZ hU M hG
  have h₂ := hε _ (supportOutside_single_of_isZero_stalkAb (M := (extendByZero
    hZ.isLocallyClosed).obj M) fun x hx => isZero_stalkAb_extendByZero _ M fun h => hU.le hx h)
  refine ⟨(Equiv.ofBijective _ h₁).symm.trans (Equiv.ofBijective _ h₂), fun a => ?_⟩
  exact congrArg (fun b => b ≫ ε) ((Equiv.ofBijective _ h₁).symm_apply_apply a)

include hU hG hε in
/-- **Composites with an extended class give every map out of `M_Z` if and only if composites
with the class give every map into the supported part.** -/
theorem surjective_comp_iff_of_supportedPart {N : DerivedCategory (SheafOfModules.{u} R)}
    (hN : supportOutside U R N) (x : (singleFunctor _ 0).obj M ⟶ N)
    (xZ : (singleFunctor _ 0).obj ((extendByZero hZ.isLocallyClosed).obj M) ⟶ N)
    (hx : (singleFunctor _ 0).map (restrictToClosed M hZ) ≫ xZ = x) :
    (Function.Surjective fun b : N ⟶ T => xZ ≫ b) ↔
      Function.Surjective fun b : N ⟶ G => x ≫ b := by
  obtain ⟨Φ, hΦ⟩ := bijective_restrictToClosed_lift hZ hU hG hε (M := M)
  have key : ∀ b : N ⟶ G, Φ (x ≫ b) = xZ ≫ b ≫ ε := fun b => by
    rw [← hx, Category.assoc, hΦ, Category.assoc]
  refine ⟨fun h d => ?_, fun h d => ?_⟩
  · obtain ⟨b, hb⟩ := h (Φ d)
    obtain ⟨b', rfl⟩ := (hε N hN).2 b
    exact ⟨b', Φ.injective ((key b').trans hb)⟩
  · obtain ⟨b, hb⟩ := h (Φ.symm d)
    exact ⟨b ≫ ε, (key b).symm.trans ((congrArg Φ hb).trans (Φ.apply_symm_apply d))⟩

end Sheaves

section Holonomic

open AlgebraicGeometry DerivedGeometry ClassicalLanglands.ProperComparison
  _root_.ClassicalLanglands.ProperComparison

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **The supported part of a holonomic complex is holonomic and universal among all complexes of
modules**, so it is also the supported part among holonomic complexes. -/
theorem exists_holonomic_supportedPart (P : HolonomicPreservation.{w} k) (X : SmoothVariety k)
    (U : X.obj.left.Opens)
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing U (differentialOperatorSheaf X.obj)))]
    (M : Hol.{w} X) :
    ∃ (G : Hol.{w} X) (ε : G ⟶ M),
      (P.holPull (openInclusion X U)).kernel G ∧
      supportOutside U (differentialOperatorSheaf X.obj) G.obj ∧
      (∀ K, supportOutside U (differentialOperatorSheaf X.obj) K →
        Function.Bijective fun a : K ⟶ G.obj => a ≫ ε.hom) ∧
      ∀ K : Hol.{w} X, (P.holPull (openInclusion X U)).kernel K →
        Function.Bijective fun a : K ⟶ G => a ≫ ε := by
  have := X.property.1
  have := X.property.2.1
  have := X.property.2.2
  have := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  have : CompactSpace X.obj.left := QuasiCompact.compactSpace_of_compactSpace X.obj.hom
  have : AlgebraicGeometry.IsNoetherian X.obj.left := {}
  have : X.obj.left.IsSeparated := ⟨by
    rw [← terminal.comp_from X.obj.hom]
    infer_instance⟩
  obtain ⟨J, adj, Γ, adj', -, -, hT⟩ :=
    exists_supportOutside_adjunction U (differentialOperatorSheaf X.obj)
  let G : Hol.{w} X := ⟨(Γ.obj M.obj).obj, boundedHomologyIn_of_distTriang_unit U adj
    (NoetherianSpace.isCompact _) (hT M.obj).choose_spec M.property⟩
  have hiff : ∀ K : Hol.{w} X, (P.holPull (openInclusion X U)).kernel K ↔
      supportOutside U (differentialOperatorSheaf X.obj) K.obj := fun K =>
    ⟨fun h => (isZero_shriekPullback_openInclusion_iff X U K.property).1
        ((holonomicComplexes _).ι.map_isZero h),
      fun h => IsZero.of_full_of_faithful_of_isZero (holonomicComplexes _).ι _
        ((isZero_shriekPullback_openInclusion_iff X U K.property).2 h)⟩
  have hbij : ∀ K, supportOutside U (differentialOperatorSheaf X.obj) K →
      Function.Bijective fun a : K ⟶ G.obj => a ≫ adj'.counit.app M.obj := fun K hK => by
    have := (adj'.homEquiv ⟨K, hK⟩ M.obj).symm.bijective.comp
      ((supportOutside U (differentialOperatorSheaf X.obj)).fullyFaithfulι.homEquiv
        (X := ⟨K, hK⟩) (Y := Γ.obj M.obj)).symm.bijective
    exact this
  refine ⟨G, ObjectProperty.homMk (adj'.counit.app M.obj), (hiff G).2 (Γ.obj M.obj).property,
    (Γ.obj M.obj).property, hbij, fun K hK => ?_⟩
  refine ⟨fun a b h => (holonomicComplexes _).ι.map_injective ((hbij _ ((hiff K).1 hK)).1
    (congrArg (fun c : K ⟶ M => c.hom) h)), fun b => ?_⟩
  obtain ⟨a, ha⟩ := (hbij _ ((hiff K).1 hK)).2 b.hom
  exact ⟨ObjectProperty.homMk a, ObjectProperty.hom_ext _ ha⟩

end Holonomic

end SatakePackage.SatakeTheory

end
