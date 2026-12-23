import Canon.Lemmas.LanglandsTheory.Tori.SatakeSourceFibration
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.GlobalPairs

/-!
# The unit colour acts as the projection, for families

If the Hecke functors of some colours of the sources of a map of colours are pullback along the
projection, then so is the action of their images on any family of objects of the automorphic
family with that colour.

## Main results

* `SatakeTheory.ModuleFibre.carries_projectionMap_of_isUnitalAt`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat Limits
  AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
  LanglandsStatement.HeckeActionOperad LanglandsTheory LanglandsSpectral

namespace SatakeTheory.ModuleFibre

/-- A family of objects whose colours are the image of one source, as a family over this source. -/
theorem exists_sourceFamily {A B R T K : SSet.{u}} (q : A ⟶ T) (s : T _⦋0⦌) (colours : A ⟶ B)
    (S : R ⟶ B) (v : R _⦋0⦌) (g : K ⟶ (fibre q s : SSet.{u}))
    (hg : g ≫ (fibre q s).ι ≫ colours = SSet.const (S.app _ v)) :
    ∃ d : K ⟶ (fibre ((fibre (pullback.fst colours S ≫ q) s).ι ≫ pullback.snd colours S) v :
      SSet.{u}), d ≫ (fibre _ v).ι ≫
        fibreMap (p := pullback.fst colours S ≫ q) (pullback.fst colours S) rfl s = g := by
  let w : K ⟶ pullback colours S := pullback.lift (g ≫ (fibre q s).ι) (SSet.const v) (by
    rw [Category.assoc, hg, const_comp])
  let i : K ⟶ (fibre (pullback.fst colours S ≫ q) s : SSet.{u}) :=
    Subcomplex.lift w (range_le_fibre _ _ _ (by
      rw [pullback.lift_fst_assoc, Category.assoc, fibre_ι_comp, comp_const]))
  refine ⟨Subcomplex.lift i (range_le_fibre _ _ _ (by
    rw [Subcomplex.lift_ι_assoc, pullback.lift_snd])), ?_⟩
  rw [← cancel_mono (fibre q s).ι, Subcomplex.lift_ι_assoc, Category.assoc, fibreMap,
    Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, pullback.lift_fst]

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  {K : SSet.{u + 1}}

variable (hχ S) in
/-- Over a tuple, forgetting the source of the colours. -/
noncomputable abbrev forgetSource (Y : HeckeActionOperad.{u + 1}) :
    (fibre (satakeFamily.proj hχ S) (nerveEquiv.symm Y) : SSet) ⟶
      fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm Y) :=
  fibreMap (p := satakeFamily.proj hχ S) (pullback.fst _ S) rfl (nerveEquiv.symm Y)

theorem forgetSource_ι (Y : HeckeActionOperad.{u + 1}) :
    forgetSource hχ S Y ≫ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm Y)).ι =
      (fibre (satakeFamily.proj hχ S) (nerveEquiv.symm Y)).ι ≫ pullback.fst _ S :=
  Subcomplex.lift_ι _ _

include hS hG hL hA

/-- The component in the automorphic family of a coCartesian edge over the sources of `S`. -/
theorem isCoCartesianEdge_fst_satakeFamily (e : (satakeFamily hχ S) _⦋1⦌)
    (he : IsCoCartesianEdge (satakeFamily.proj hχ S) e) :
    IsCoCartesianEdge (globalAutomorphicFamily.proj χ hχ) ((pullback.fst _ S).app _ e) :=
  have := innerFibration_keepColours_of_leftFibrations χ hχ hG hL
  isCoCartesianEdge_fst_colourPullback (globalAutomorphicFamily.keepColours_proj χ hχ) hS.choose
    hA (isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA)
    (isCoCartesianFibration_representationFamily X BG)
    (isLocallyCoCartesianEdge_keepColours χ hχ) (isLocallyCoCartesianEdge_map_representation hS)
    (isIsofibration_fibreMap_keepColours_of_leftFibrations χ hχ hG hL) e he

/-- A transport over the sources of `S` of the objects with a fixed colour carries the families of
objects of the automorphic family that come from them. -/
theorem carries_of_isTransportAlong {Y Z : HeckeActionOperad.{u + 1}} {f : Y ⟶ Z} {D : SSet.{u + 1}}
    {i : D ⟶ (fibre (satakeFamily.proj hχ S) (nerveEquiv.symm Y) : SSet)}
    {F : D ⟶ (fibre (satakeFamily.proj hχ S) (nerveEquiv.symm Z) : SSet)}
    (h : IsTransportAlong (satakeFamily.proj hχ S) (i ≫ (fibre _ _).ι) (ComposableArrows.mk₁ f) F) :
    Carries (globalAutomorphicFamily.proj χ hχ) f
      (i ≫ forgetSource hχ S Y) (F ≫ forgetSource hχ S Z) := by
  obtain ⟨h, hp, hc, h₀, h₁⟩ := h
  refine ⟨h ≫ pullback.fst _ S, ⟨(Category.assoc _ _ _).trans hp, fun x => ?_⟩, ?_, ?_⟩
  · rw [← Category.assoc, yonedaEquiv_comp]
    exact isCoCartesianEdge_fst_satakeFamily hS hG hL hA _
      ((isCoCartesianEdge_iff_isLocallyCoCartesianEdge
        (isCoCartesianFibration_satakeFamily hχ hS hG hL hA) _).2 (hc x))
  · rw [← Category.assoc, h₀, Category.assoc, Category.assoc, forgetSource_ι]
  · rw [← Category.assoc, h₁, Category.assoc, Category.assoc, forgetSource_ι]

/-- **A unit colour acts as the projection** on every family of objects with this colour. -/
theorem carries_projectionMap_of_isUnitalAt {U : ℕ → (representationFamily X BG) _⦋0⦌ → Prop}
    (hU : IsUnitalAt (satakeFamily.proj hχ S)
      (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) U)
    {n : ℕ} {v : (representationFamily X BG) _⦋0⦌} (hv : U n v)
    {c : (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (heckeObject n).points) :
      SSet.{u + 1}) _⦋0⦌} (hc : c.1 = S.app _ v)
    {g : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm (heckeObject n)) : SSet)}
    (hg : AreNaturallyEquivalent
      (g ≫ coloursAt (globalAutomorphicFamily.keepColours_proj χ hχ) (heckeObject n))
      (SSet.const c))
    {b : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm (moduleObject (n + 1))) :
      SSet)}
    (h : Carries (globalAutomorphicFamily.proj χ hχ) (heckeMap n) g b) :
    Carries (globalAutomorphicFamily.proj χ hχ) (projectionMap n) g b := by
  have := hA.1
  obtain ⟨η, h₀, h₁, hη⟩ := hg
  obtain ⟨ζ, hζ₀, hζ, hζi⟩ := (isIsofibration_colourMap
    (globalAutomorphicFamily.keepColours_proj χ hχ)
    (isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA)
    (isIsofibration_fibreMap_keepColours_of_leftFibrations χ hχ hG hL)
    (nerveEquiv.symm (heckeObject n))).exists_lift_transformation g η h₀.symm hη
  -- the family with the colour fixed
  let g₁ := ι₁ ≫ ζ
  have hg₁ : AreNaturallyEquivalent g g₁ := ⟨ζ, hζ₀, rfl, hζi⟩
  have hc₁ : g₁ ≫ coloursAt (globalAutomorphicFamily.keepColours_proj χ hχ) (heckeObject n) =
      SSet.const c := (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hζ).trans h₁)
  obtain ⟨d, hd⟩ := exists_sourceFamily (globalAutomorphicFamily.proj χ hχ) _
    (globalAutomorphicFamily.keepColours χ hχ) S v g₁ ((congrArg (g₁ ≫ ·) (coloursAt_ι
      (globalAutomorphicFamily.keepColours_proj χ hχ) (heckeObject n)).symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (fibre _ _).ι) hc₁).trans
          ((const_comp _ _).trans (congrArg SSet.const hc)))))
  obtain ⟨F, F', hF, hF', e⟩ := hU n v hv
  have hF₁ : Carries _ (heckeMap n) g₁ (d ≫ F ≫ forgetSource hχ S _) :=
    (congrArg (fun a => Carries _ (heckeMap n) a _) hd).mp
      ((carries_of_isTransportAlong hS hG hL hA hF).precomp d)
  have hF₂ : Carries _ (projectionMap n) g₁ (d ≫ F' ≫ forgetSource hχ S _) :=
    (congrArg (fun a => Carries _ (projectionMap n) a _) hd).mp
      ((carries_of_isTransportAlong hS hG hL hA hF').precomp d)
  have := (isCoCartesianFibration_satakeFamily hχ hS hG hL hA).1
  have : Quasicategory (fibre (satakeFamily.proj hχ S)
      (ComposableArrows.mk₀ (moduleObject.{u + 1} (n + 1))) : SSet.{u + 1}) :=
    InfinityCat.quasicategory_fibre _ _
  have : Quasicategory (fibre (globalAutomorphicFamily.proj χ hχ)
      (nerveEquiv.symm (moduleObject.{u + 1} (n + 1))) : SSet.{u + 1}) :=
    InfinityCat.quasicategory_fibre _ _
  exact (hF₂.of_source hg₁).of_target
    (((e.symm.comp_right (forgetSource hχ S _)).comp_left d).trans
      ((hF₁.of_source hg₁).unique hA h))

end SatakeTheory.ModuleFibre
