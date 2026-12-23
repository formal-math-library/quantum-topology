import Canon.LanglandsSatake.PullbackComparison
import Canon.Lemmas.LanglandsSatake.Convolution.UniversalFamilyNatural
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.PartBound
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.PartTotal
import Mathlib.Tactic.Clean

/-!
# The lowest direct image represents the classes by codimension

Let `f : X ⟶ Y` be a smooth map of smooth varieties, `N` a module on `X` with `f_* N` bounded and
in degrees at least `-δ`, and `V ≅ H^{-δ} f_* N`. Then there is a family `ψ` of classes
`f^* V ⟶ N` graded by codimension such that `g ↦ ψ ∘ f^* g` is a bijection from the maps `W ⟶ V`
to the families graded by codimension `f^* W ⟶ N`, for every module `W`.

## Main results

* `LanglandsSatake.exists_natural_universal_functorialPartsClasses`: for any functorial parts.
* `LanglandsSatake.exists_natural_universal_codimensionClasses`: naturally in `N`.
* `LanglandsSatake.exists_universal_codimensionClasses`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedCategory ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt HasFiniteBiproducts.of_hasFiniteProducts

/-- Natural isomorphisms with the shifted lowest cohomology give natural ones with `H^0`. -/
theorem exists_natural_iso_homology_zero {J B D : Type*} [Category J] [Category B] [Category D]
    {V : J ⥤ B} (K : J ⥤ D) {K' : J → D} (m : ∀ {A A' : J}, (A ⟶ A') → (K' A ⟶ K' A'))
    (S : D ⥤ D) {H H' : D ⥤ B} (sh : S ⋙ H ≅ H') (e : V ≅ K ⋙ H')
    (E : ∀ A, K' A ≅ S.obj (K.obj A))
    (hE : ∀ {A A' : J} (g : A ⟶ A'), m g ≫ (E A').hom = (E A).hom ≫ S.map (K.map g)) :
    ∃ e' : ∀ A, V.obj A ≅ H.obj (K' A),
      ∀ {A A' : J} (g : A ⟶ A'), V.map g ≫ (e' A').hom = (e' A).hom ≫ H.map (m g) := by
  refine ⟨fun A => e.app A ≪≫ (sh.app (K.obj A)).symm ≪≫ H.mapIso (E A).symm, fun {A A'} g => ?_⟩
  have h : S.map (K.map g) ≫ (E A').inv = (E A).inv ≫ m g := by
    rw [Iso.comp_inv_eq, Category.assoc, hE g, Iso.inv_hom_id_assoc]
  have h1 := e.hom.naturality g
  have h2 := sh.inv.naturality (K.map g)
  simp only [Functor.comp_map] at h1 h2
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Functor.mapIso_hom,
    Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, ← Functor.map_comp, h, Functor.map_comp]

section Parts

universe e

variable {C : Type*} [Category C] [Abelian C] [HasExt.{e} C] [HasDerivedCategory C]
  {B : Type*} [Category B] [Abelian B] [HasDerivedCategory B] (F : B ⥤ C)
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {R : DerivedCategory C ⥤ DerivedCategory B} [R.Additive] [R.CommShift ℤ]
  (adj : F.mapDerivedCategory ⊣ R) {κ : Type} [Fintype κ] (Q : κ → C ⥤ C)
  (r : κ → ℤ) (δ : ℤ) (G : DerivedCategory C ⥤ DerivedCategory B) [G.Additive]

open scoped Classical in
include adj in
/-- **Families graded by functorial parts are represented by `H^{-δ} G`**, naturally, when `R`
carries each part to `G` of it shifted by minus the degree of the part. -/
theorem exists_natural_universal_functorialPartsClasses
    (bC : ∀ M, Bicone fun a => (Q a).obj M) (hbC : ∀ M, (bC M).IsBilimit)
    (p : ∀ a, 𝟭 C ⟶ Q a) (s : ∀ a, Q a ⟶ 𝟭 C)
    (hsp : ∀ M a b, (s a).app M ≫ (p b).app M =
      if h : a = b then eqToHom (congrArg (fun c => (Q c).obj M) h) else 0)
    (htot : ∀ M, ∑ a, (p a).app M ≫ (s a).app M = 𝟙 M)
    (g : ∀ {M M' : C}, (M ⟶ M') → ((bC M).pt ⟶ (bC M').pt))
    (hg : ∀ {M M' : C} (u : M ⟶ M') a, g u ≫ (bC M').π a = (bC M).π a ≫ (Q a).map u)
    (π : ∀ a, Q a ⋙ singleFunctor C 0 ⋙ R ≅
      Q a ⋙ singleFunctor C 0 ⋙ G ⋙ shiftFunctor _ (-r a))
    {J : Type*} [Category J] (N : J ⥤ C) (V : J ⥤ B)
    (hge : ∀ A, (G.obj ((singleFunctor _ 0).obj (N.obj A))).IsGE (-δ))
    (hle : ∀ A, ∃ b, (G.obj ((singleFunctor _ 0).obj (N.obj A))).IsLE b)
    (e : V ≅ N ⋙ singleFunctor _ 0 ⋙ G ⋙ homologyFunctor _ (-δ)) :
    ∃ ψ : ∀ A n, Abelian.Ext (F.obj (V.obj A)) (bC (N.obj A)).pt n,
      (∀ A, ψ A ∈ partsClasses (bC (N.obj A)) (fun a => r a - δ) (F.obj (V.obj A))) ∧
      (∀ A W, Set.BijOn (fun v : W ⟶ V.obj A => gradedPre (F.map v) (ψ A)) Set.univ
        (partsClasses (bC (N.obj A)) (fun a => r a - δ) (F.obj W) : Set _)) ∧
      ∀ {A A' : J} (v : A ⟶ A'),
        gradedPre (F.map (V.map v)) (ψ A') = gradedPost (ψ A) (g (N.map v)) := by
  obtain ⟨E, hE⟩ :=
    exists_natural_iso_of_shifted_parts (singleFunctor C 0) R G Q r δ p s hsp htot π
  choose b hb using hle
  have hge' : ∀ A, (R.obj (⨁ fun a => ((singleFunctor _ 0).obj
      ((N ⋙ Q a).obj A))⟦r a - δ⟧)).IsGE 0 := fun A =>
    have := hge A
    have : ((G.obj ((singleFunctor _ 0).obj (N.obj A)))⟦-δ⟧).IsGE 0 :=
      TStructure.t.isGE_shift _ (-δ) (-δ) 0 (by omega)
    TStructure.t.isGE_of_iso (E (N.obj A)).symm 0
  have hle' : ∀ A, (R.obj (⨁ fun a => ((singleFunctor _ 0).obj
      ((N ⋙ Q a).obj A))⟦r a - δ⟧)).IsLE (b A + δ) := fun A =>
    have := hb A
    have : ((G.obj ((singleFunctor _ 0).obj (N.obj A)))⟦-δ⟧).IsLE (b A + δ) :=
      TStructure.t.isLE_shift _ (b A) (-δ) (b A + δ) (by omega)
    TStructure.t.isLE_of_iso (E (N.obj A)).symm _
  obtain ⟨e', he'⟩ := exists_natural_iso_homology_zero (N ⋙ singleFunctor _ 0 ⋙ G)
    (K' := fun A => R.obj (⨁ fun a => ((singleFunctor _ 0).obj
      ((N ⋙ Q a).obj A))⟦r a - δ⟧))
    (fun g => R.map (biproduct.map fun a =>
      ((singleFunctor _ 0).map ((N ⋙ Q a).map g))⟦r a - δ⟧' ))
    (shiftFunctor _ (-δ)) ((homologyFunctor B 0).shiftIso (-δ) 0 (-δ) (by omega)) e
    (fun A => E (N.obj A)) fun g => hE (N.map g)
  obtain ⟨ψ, hψ, hiso, hnat⟩ := exists_natural_universal_partsClasses F adj (fun a => r a - δ) V
    (fun a => N ⋙ Q a) (fun A => bC (N.obj A)) (fun A => hbC (N.obj A))
    (fun v => g (N.map v)) (fun v a => hg (N.map v) a) (b := fun A => b A + δ) e' he'
  refine ⟨ψ, hψ, fun A W => ?_, hnat⟩
  have : (R.obj (⨁ fun a => ((singleFunctor _ 0).obj
      ((Q a).obj (N.obj A)))⟦r a - δ⟧)).IsGE 0 := hge' A
  have : (R.obj (⨁ fun a => ((singleFunctor _ 0).obj
      ((Q a).obj (N.obj A)))⟦r a - δ⟧)).IsLE (b A + δ) := hle' A
  exact bijOn_gradedPre_partsClasses F adj (hbC (N.obj A))
    (fun a => r a - δ) (ψ A) (hψ A) (b := b A + δ) (hiso A) W

end Parts

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] [CompactSpace X.left]
  (f : X ⟶ Y) [Smooth f.left]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

/-- **`H^{-δ} f_* N` represents the families of classes graded by codimension**, naturally in
`N`. -/
theorem exists_natural_universal_codimensionClasses (δ : ℕ) {J : Type*} [Category J]
    (N : J ⥤ SheafOfModules.{u} (differentialOperatorSheaf X))
    (V : J ⥤ SheafOfModules.{u} (differentialOperatorSheaf Y))
    (hge : ∀ A, ((directImage f).obj ((singleFunctor _ 0).obj (N.obj A))).IsGE (-(δ : ℤ)))
    (hle : ∀ A, ∃ b, ((directImage f).obj ((singleFunctor _ 0).obj (N.obj A))).IsLE b)
    (e : V ≅ N ⋙ singleFunctor _ 0 ⋙ directImage f ⋙ homologyFunctor _ (-(δ : ℤ))) :
    ∃ ψ : ∀ A n, Abelian.Ext ((modulePullback f).obj (V.obj A)) (N.obj A) n,
      (∀ A, ψ A ∈ codimensionClasses f δ (V.obj A) (N.obj A)) ∧
      (∀ A W, Set.BijOn (fun g : W ⟶ V.obj A => gradedPre ((modulePullback f).map g) (ψ A))
        Set.univ (codimensionClasses f δ W (N.obj A) : Set _)) ∧
      ∀ {A A' : J} (g : A ⟶ A'),
        gradedPre ((modulePullback f).map (V.map g)) (ψ A') = gradedPost (ψ A) (N.map g) :=
            zeta% clean% by
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf X)
  have hflat := isStalkFlat_transferBimodule f
  have := hflat.preservesFiniteLimits_sheafTensorOnSheaves
  have := hflat.preservesFiniteColimits_sheafTensorOnSheaves
  let : Fintype {r : ℤ // relativeDimensionPart f r ≠ ⊥} :=
    (finite_relativeDimensionPart_ne_bot f).fintype
  let adj : (transferBimodule f).sheafTensorOnSheaves ⊣ (transferBimodule f).sheafHom :=
    (transferBimodule f).sheafTensorAdjunction
  have hc : ⨆ a : {r : ℤ // relativeDimensionPart f r ≠ ⊥}, relativeDimensionPart f a.1 = ⊤ :=
    eq_top_iff.2 fun y hy => by
      obtain ⟨r, hr⟩ := TopologicalSpace.Opens.mem_iSup.1 ((iSup_relativeDimensionPart f).ge hy)
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨r, fun e => Set.notMem_empty y
        ((TopologicalSpace.Opens.coe_bot (α := X.left)) ▸ e ▸ hr)⟩, hr⟩
  let := kInjectiveDerivedCommShift (transferBimodule f).sheafHom
  let U := isClosed_relativeDimensionIndex f
  let d := pairwise_disjoint_relativeDimensionIndex f
  obtain ⟨ψ, hψ, hbij, hnat⟩ := exists_natural_universal_functorialPartsClasses
    (transferBimodule f).sheafTensorOnSheaves adj.mapDerivedCategory
    (fun a : {r : ℤ // relativeDimensionPart f r ≠ ⊥} =>
      extendFromOpen (relativeDimensionPart f a.1) (differentialOperatorSheaf X))
    Subtype.val (δ : ℤ) (directImage f) (fun M => partBicone U d M)
    (fun M => isBilimitPartBicone U d hc M) (fun a => extendFromOpenUnit _ _)
    (fun a => { app := fun M => extendFromClopenSection _ (U a) M
                naturality := fun _ _ g => extendFromClopenSection_naturality _ (U a) g })
    (fun M => (partBicone U d M).ι_π)
    (fun M => IsBilimit.total (isBilimitPartBicone U d hc M)) (fun g => g)
    (fun g a => (extendFromOpenUnit (relativeDimensionPart f a.1)
      (differentialOperatorSheaf X)).naturality g)
    (fun a => Classical.choice (nonempty_kInjectiveDerived_part_iso f a.1)) N V hge hle e
  refine ⟨ψ, fun A => (mem_codimensionClasses_iff_partsClasses (f := f) (δ := δ)
    (M := V.obj A) (N := N.obj A) (x := ψ A)).2 (hψ A), fun A W => ?_, hnat⟩
  exact ⟨fun g hg => (mem_codimensionClasses_iff_partsClasses (f := f) (δ := δ) (M := W)
      (N := N.obj A) (x := gradedPre ((modulePullback f).map g) (ψ A))).2
        ((hbij A W).mapsTo hg), (hbij A W).injOn,
    fun x hx => (hbij A W).surjOn ((mem_codimensionClasses_iff_partsClasses (f := f) (δ := δ)
      (M := W) (N := N.obj A) (x := x)).1 hx)⟩

/-- **`H^{-δ} f_* N` represents the families of classes graded by codimension.** -/
theorem exists_universal_codimensionClasses (δ : ℕ)
    (N : SheafOfModules.{u} (differentialOperatorSheaf X))
    (V : SheafOfModules.{u} (differentialOperatorSheaf Y))
    [((directImage f).obj ((singleFunctor _ 0).obj N)).IsGE (-(δ : ℤ))] {b : ℤ}
    [((directImage f).obj ((singleFunctor _ 0).obj N)).IsLE b]
    (e : V ≅ (homologyFunctor _ (-(δ : ℤ))).obj
      ((directImage f).obj ((singleFunctor _ 0).obj N))) :
    ∃ ψ ∈ codimensionClasses f δ V N, ∀ W,
      Set.BijOn (fun g : W ⟶ V => gradedPre ((modulePullback f).map g) ψ) Set.univ
        (codimensionClasses f δ W N : Set _) := by
  obtain ⟨ψ, hψ, hbij, -⟩ := exists_natural_universal_codimensionClasses f δ
    ((Functor.const (Discrete PUnit.{1})).obj N) ((Functor.const (Discrete PUnit.{1})).obj V)
    (fun _ => ‹_›) (fun _ => ⟨b, ‹_›⟩) (Discrete.natIso fun _ => e)
  exact ⟨ψ ⟨⟨⟩⟩, hψ ⟨⟨⟩⟩, hbij ⟨⟨⟩⟩⟩

end SatakePackage.LanglandsSatake

end
