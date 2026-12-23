/-
The transforms preserve objects with bounded stalks.
-/
import Canon.Lemmas.MicrolocalSheaf.Amplitude
import Canon.Lemmas.MicrolocalSheaf.Assembly.Transport
import Canon.Lemmas.MicrolocalSheaf.LocalModel
import Canon.Lemmas.MicrolocalSheaf.Transform.MicroSupport
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Bounded stalks of the transforms

An object with bounded stalks is bounded below. The exact functors in the transforms do not
enlarge the range of degrees of the stalks, and a direct image along a projection with compact
support in the fibre direction enlarges it by at most the dimension of the fibre.

## Main statements

* `MicrolocalSheaf.HasBoundedStalks.exists_plus`.
* `MicrolocalSheaf.hasBoundedStalks_directImagePlus_sndMap`.
* `MicrolocalSheaf.Transform.hasBoundedStalks_quantization`,
  `MicrolocalSheaf.Transform.hasBoundedStalks_inverseQuantization`.
-/

universe w u

open CategoryTheory Limits TopologicalSpace Set
open TopCat.Sheaf.Microlocal TopCat.SheafComplex

noncomputable section

namespace TopCat.SheafComplex

variable {R : Type u} [Ring R] {X : TopCat.{u}}
  [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]

/-- The stalk of a complex is exact in a degree when the stalk of its cohomology there vanishes. -/
theorem exactAt_stalk_iff_isZero (J : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ) (x : X)
    (n : ℤ) :
    (((moduleStalk R x).mapHomologicalComplex (ComplexShape.up ℤ)).obj J).ExactAt n ↔
      IsZero ((moduleStalk R x).obj
        ((DerivedCategory.homologyFunctor _ n).obj (DerivedCategory.Q.obj J))) := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact Iso.isZero_iff ((J.sc n).mapHomologyIso (moduleStalk R x) ≪≫
    (moduleStalk R x).mapIso ((DerivedCategory.homologyFunctorFactors _ n).symm.app J))

end TopCat.SheafComplex

namespace MicrolocalSheaf

variable {R : Type u} [Ring R]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]

/-- An object with bounded stalks is bounded below. -/
theorem HasBoundedStalks.exists_plus {X : TopCat.{u}}
    {F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} R) X)} (h : HasBoundedStalks F) :
    ∃ G : DPlus R X, Nonempty (DerivedCategory.Plus.ι.obj G ≅ F) := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨⟨F, a, isGE_of_forall_isZero_stalk F fun x i hi => hab x i (Or.inl hi)⟩, ⟨Iso.refl _⟩⟩

/-- An exact functor that shrinks stalks keeps them bounded. -/
theorem HasBoundedStalks.mapDerivedPlus {X : TopCat.{u}}
    (G : TopCat.Sheaf (ModuleCat.{u} R) X ⥤ TopCat.Sheaf (ModuleCat.{u} R) X) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (hG : ∀ (H : TopCat.Sheaf (ModuleCat.{u} R) X) (x : X), IsZero ((moduleStalk R x).obj H) →
      IsZero ((moduleStalk R x).obj (G.obj H)))
    {F : DPlus R X} (h : HasBoundedStalks (DerivedCategory.Plus.ι.obj F)) :
    HasBoundedStalks (DerivedCategory.Plus.ι.obj (G.mapDerivedPlus.obj F)) := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨a, b, fun x i hi => (hG _ x (hab x i hi)).of_iso
    ((moduleStalk R x).mapIso ((G.mapDerivedPlusHomologyIso i).app F))⟩

/-- An open cut keeps stalks bounded. -/
theorem HasBoundedStalks.cutOpenPlus {X : TopCat.{u}} (U : Opens X) {F : DPlus R X}
    (h : HasBoundedStalks (DerivedCategory.Plus.ι.obj F)) :
    HasBoundedStalks (DerivedCategory.Plus.ι.obj ((cutOpenPlus R U).obj F)) := by
  refine h.mapDerivedPlus _ fun H x hx => ?_
  by_cases hxU : x ∈ U
  · have := isIso_stalk_cutOpenMap U hxU H
    exact hx.of_iso (asIso ((moduleStalk R x).map ((cutOpenMap R U).app H)))
  · exact isSupportedIn_cutOpen U H x hxU

/-- A closed cut keeps stalks bounded. -/
theorem HasBoundedStalks.cutClosedPlus {X : TopCat.{u}} (C : Closeds X) {F : DPlus R X}
    (h : HasBoundedStalks (DerivedCategory.Plus.ι.obj F)) :
    HasBoundedStalks (DerivedCategory.Plus.ι.obj ((cutClosedPlus R C).obj F)) := by
  refine h.mapDerivedPlus _ fun H x hx => ?_
  by_cases hxC : x ∈ C
  · have := isIso_stalk_cutClosedMap C hxC H
    exact hx.of_iso (asIso ((moduleStalk R x).map ((cutClosedMap R C).app H))).symm
  · exact isSupportedIn_cutClosed C H x hxC

/-- The direct image along a projection keeps stalks bounded when the support is compact in the
fibre direction. -/
theorem hasBoundedStalks_directImagePlus_sndMap {V N : Type u} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace N] [T2Space N] {B : Set V}
    (hB : IsCompact B) {G : DPlus R (TopCat.of (V × N))}
    (hG : ∀ (n : ℤ) (p : V × N), p.1 ∉ B → IsZero ((moduleStalk R (p : TopCat.of (V × N))).obj
      ((DerivedCategory.Plus.homologyFunctor _ n).obj G)))
    (h : HasBoundedStalks (DerivedCategory.Plus.ι.obj G)) :
    HasBoundedStalks
      (DerivedCategory.Plus.ι.obj ((directImagePlus R (sndMap V N)).obj G)) := by
  have : T2Space (TopCat.of (V × N)) := inferInstanceAs (T2Space (V × N))
  obtain ⟨a, b, hb⟩ := h
  let L := (DerivedCategory.Plus.modelFunctor _).objPreimage G
  let e := (DerivedCategory.Plus.modelFunctor _).objObjPreimageIso G
  let M := (InjectiveObject.ι _).mapHomotopyCategoryPlus.obj L
  let I : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) (TopCat.of (V × N))) ℤ := M.1.as
  obtain ⟨m, hm⟩ : ∃ m, CochainComplex.IsStrictlyGE M.1.as m :=
    (HomotopyCategory.plus_quotient_obj_iff _).1 M.2
  have : ∀ i, Injective (I.X i) := fun i => (L.1.as.X i).2
  have hbI : ∀ i < m, IsZero (I.X i) := fun i hi =>
    CochainComplex.isZero_of_isStrictlyGE M.1.as m i hi
  let eI : DerivedCategory.Q.obj I ≅ DerivedCategory.Plus.ι.obj G :=
    ((DerivedCategory.quotientCompQhIso _).app M.1.as).symm ≪≫ DerivedCategory.Plus.ι.mapIso e
  let f : TopCat.of (V × N) ⟶ TopCat.of N := sndMap V N
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R) f
  let P := ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).mapHomologicalComplex _).obj I
  let eP : DerivedCategory.Q.obj P ≅
      DerivedCategory.Plus.ι.obj ((directImagePlus R f).obj G) :=
    ((DerivedCategory.quotientCompQhIso _).app P).symm ≪≫
      DerivedCategory.Plus.ι.mapIso ((adj.rightDerivedOnInjectivesIso.app L).symm ≪≫
        (directImagePlus R f).mapIso e)
  have hoff : ∀ z ∉ (B ×ˢ (univ : Set N)), ∀ k,
      (((moduleStalk R (z : TopCat.of (V × N))).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I).ExactAt k := fun z hz k =>
    (exactAt_stalk_iff_isZero I z k).2 ((hG k z fun hh => hz ⟨hh, True.intro⟩).of_iso
      ((moduleStalk R (z : TopCat.of (V × N))).mapIso
        ((DerivedCategory.homologyFunctor _ k).mapIso eI)))
  have hbd : ∀ z ∈ (B ×ˢ (univ : Set N)), ∀ k, b < k →
      (((moduleStalk R (z : TopCat.of (V × N))).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I).ExactAt k := fun z _ k hk =>
    (exactAt_stalk_iff_isZero I z k).2 ((hb z k (Or.inr hk)).of_iso
      ((moduleStalk R (z : TopCat.of (V × N))).mapIso
        ((DerivedCategory.homologyFunctor _ k).mapIso eI)))
  have hclosed : IsClosedMap ((B ×ˢ (univ : Set N)).domRestrict f) := by
    have : CompactSpace B := isCompact_iff_compactSpace.1 hB
    let c : (B ×ˢ (univ : Set N) : Set (V × N)) ≃ₜ B × (univ : Set N) := Homeomorph.Set.prod B univ
    exact ((Homeomorph.Set.univ N).isClosedMap.comp
      isClosedMap_snd_of_compactSpace).comp c.isClosedMap
  let π₀ : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) := (Module.finBasis ℝ V).equivFunL
  let π : C(TopCat.of (V × N), Fin (Module.finrank ℝ V) → ℝ) :=
    ⟨fun z => π₀ z.1, π₀.continuous.comp continuous_fst⟩
  refine ⟨m, b + Module.finrank ℝ V, fun y k hk => ?_⟩
  refine IsZero.of_iso ?_ ((moduleStalk R y).mapIso
    ((DerivedCategory.homologyFunctor _ k).mapIso eP.symm))
  refine (exactAt_stalk_iff_isZero P y k).1 ?_
  obtain hk | hk := hk
  · refine HomologicalComplex.ExactAt.of_isZero ?_
    exact (moduleStalk R y).map_isZero
      (Functor.map_isZero (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f) (hbI k hk))
  · refine exactAt_stalk_pushforward_of_injOn (fun i => isFlasque_of_injective (I.X i)) hbI
      (hB.isClosed.prod isClosed_univ) hclosed hoff hbd ?_ π ?_ hk
    · have : f ⁻¹' {y} ∩ B ×ˢ (univ : Set N) = B ×ˢ {(y : N)} := by
        ext ⟨v, z⟩
        exact ⟨fun hz => ⟨hz.2.1, hz.1⟩, fun hz => ⟨hz.2, hz.1, True.intro⟩⟩
      rw [this]
      exact hB.prod isCompact_singleton
    · rintro ⟨v, z⟩ hvz ⟨v', z'⟩ hvz' heq
      have h1 : z = y := hvz.1
      have h2 : z' = y := hvz'.1
      exact Prod.ext (π₀.injective heq) (h1.trans h2.symm)

namespace Transform

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type u} [TopologicalSpace P] [T2Space P] {ψ : C(P × E × E, ℝ)} (hψ : ∀ v, ψ v ≤ 1)
include hψ

/-- The forward transform keeps stalks bounded. -/
theorem hasBoundedStalks_forwardTransform {F : DPlus R (base E P)}
    (h : HasBoundedStalks (DerivedCategory.Plus.ι.obj F)) :
    HasBoundedStalks (DerivedCategory.Plus.ι.obj ((forwardTransform R ψ).obj F)) :=
  hasBoundedStalks_directImagePlus_sndMap (isCompact_closedBall (0 : E) 2)
    (fun n _ hv => isZero_stalk_cutOpenPlus _ _ n fun hmem => hv (openRegion_subset hψ hmem).1)
    (HasBoundedStalks.cutOpenPlus (openRegion ψ)
      (F := (inverseImagePlus R (backwardShiftMap E P)).obj F)
      (h.derivedPullback (backwardShiftMap E P)))

/-- The backward transform keeps stalks bounded. -/
theorem hasBoundedStalks_backwardTransform {F : DPlus R (base E P)}
    (h : HasBoundedStalks (DerivedCategory.Plus.ι.obj F)) :
    HasBoundedStalks (DerivedCategory.Plus.ι.obj ((backwardTransform R ψ).obj F)) :=
  hasBoundedStalks_directImagePlus_sndMap (isCompact_closedBall (0 : E) 2)
    (fun n _ hv => isZero_stalk_cutClosedPlus _ _ n fun hmem => hv (closedRegion_subset hψ hmem).1)
    (HasBoundedStalks.cutClosedPlus (closedRegion ψ)
      (F := (inverseImagePlus R (forwardShiftMap E P)).obj F)
      (h.derivedPullback (forwardShiftMap E P)))

/-- The quantisation keeps stalks bounded. -/
theorem hasBoundedStalks_quantization {F : DPlus R (base E P)}
    (h : HasBoundedStalks (DerivedCategory.Plus.ι.obj F)) :
    HasBoundedStalks (DerivedCategory.Plus.ι.obj ((quantization R ψ).obj F)) :=
  hasBoundedStalks_backwardTransform (fun _ => by simp)
    (hasBoundedStalks_forwardTransform hψ h)

/-- The quantisation of the inverse keeps stalks bounded. -/
theorem hasBoundedStalks_inverseQuantization {F : DPlus R (base E P)}
    (h : HasBoundedStalks (DerivedCategory.Plus.ι.obj F)) :
    HasBoundedStalks (DerivedCategory.Plus.ι.obj ((inverseQuantization R ψ).obj F)) :=
  hasBoundedStalks_backwardTransform hψ
    (hasBoundedStalks_forwardTransform (fun _ => by simp) h)

end Transform

end MicrolocalSheaf
