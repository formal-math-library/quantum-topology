import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.ColourCrystal
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.LatticeCrystal
import Canon.Lemmas.SatakeTheory.OpenWindow.Proofs.WindowPoints
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ColourLabels
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.OpenTwists

/-!
# The sheaf of a colour at modifications of a framed bundle

Let the sheaf of a colour on discs be the product of a crystal on the curve and one with the windows
of a weight.  At a modification of a framed bundle by a loop it is, smooth locally, the product of
the first crystal at the point of the curve and the crystal of the weight at the lattice of the
inverse loop.

## Main results

* `SatakeTheory.HeckeSlices.nonempty_latticeCrystal_iso`: crystals with the windows of a weight.
* `SatakeTheory.HeckeSlices.exists_latticeCrystal_iso`: their restrictions to modifications.
* `SatakeTheory.HeckeSlices.exists_colourCrystal_iso`: the sheaf of the colour.
-/

noncomputable section

universe w u

open ClassicalLanglands hiding schemePrestack
open CategoryTheory AlgebraicGeometry Limits SSet InfinityCat LanglandsStatement LanglandsTheory
  DerivedGeometry SatakeTheory.Tori MonoidalCategory HopfAlgebra SatakeTheory.CoarseFunctor
  SatakeTheory.Transforms SatakeTheory.OpenWindow
open LanglandsStatement.PuncturedDiscData
open LanglandsStatement.FactorisationOperation (identity)
open SatakeTheory.OneLabel (IsLoopClass classWindow ambientSmooth)
open SatakeTheory.LocalHecke (localFibre stepPoint)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (pullbackClass sheafClass)

namespace SatakeTheory.HeckeSlices

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

/-- Smoothness and the primes reached do not change along an equality of algebras. -/
theorem exists_smooth_comp {k : Type u} [CommRing k] {A A' : CommAlgCat.{u} k} {ψ : A ⟶ A'}
    (h : ∃ h, ψ = eqToHom h) (p : PrimeSpectrum A) : ∃ p' : PrimeSpectrum A',
      ∀ {B : CommAlgCat.{u} k} {n : A' ⟶ B}, n.hom.toRingHom.Smooth →
        p' ∈ Set.range (PrimeSpectrum.comap n.hom.toRingHom) →
          (ψ ≫ n).hom.toRingHom.Smooth ∧
            p ∈ Set.range (PrimeSpectrum.comap (ψ ≫ n).hom.toRingHom) := by
  obtain ⟨h, rfl⟩ := h
  subst h
  refine ⟨p, fun hn hp => ?_⟩
  rw [eqToHom_refl, Category.id_comp]
  exact ⟨hn, hp⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
    automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  {hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀}
  {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}
  {hH : IsReductive k H} {𝒜 : HalfFormAtlas X} {F : AdjointForm k H}
  {hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ}
  {ρ : MatrixRealisation k H} {hρ : IsSelfDual ρ} {N : ℕ}
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    HoCrystals (schemePrestack X.obj)}

variable {J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))} {l : Λ →+ ℤ}
  (hJ : HasWeightWindows hV hs hH 𝒜 F hL T hρ E J l) {I : DModule (ambientSmooth ρ N).obj}
  (hI : ρ.IsIntersectionCohomology T N l I.obj)

include hJ hI

/-- **A crystal with the windows of a weight** is that of the lattices on the window of a level. -/
theorem nonempty_latticeCrystal_iso : Nonempty
    ((Crystals.pull (windowChains hV hs hH 𝒜 F T hL hρ N)).obj ((Crystals.ofStable _).obj J) ≅
      (Crystals.pull ((openSchemeWindow hV hs hH 𝒜 F T hρ N).toScheme.comp
        (schemeMap (prod.snd : openAmbient V ρ N ⟶ _)))).obj (latticeCrystal N E I)) := by
  obtain ⟨i⟩ := hJ.nonempty_iso hI
  let q : (schemePoints (openAmbient V ρ N)).toBasedCategory ⥤ᵇ
    (schemePoints (ρ.latticeAmbient N k)).toBasedCategory := schemeMap prod.snd
  let K := (E (ambientSmooth ρ N)).obj
    ((DerivedCategory.singleFunctor _ (OneLabel.levelDegree ρ N)).obj I)
  let p := (openSchemeWindow hV hs hH 𝒜 F T hρ N).toScheme
  exact ⟨(Crystals.pullIso (windowChains hV hs hH 𝒜 F T hL hρ N)).app J ≪≫
    (Crystals.ofStable _).mapIso i ≪≫ ((Crystals.pullIso p).app ((hoPullback q).obj K)).symm ≪≫
      (Crystals.pull p).mapIso ((Crystals.pullIso q).app K).symm ≪≫
        eqToIso (congrArg (fun R => R.obj ((Crystals.ofStable _).obj K))
          (Crystals.pull_comp p q).symm)⟩

variable {C : HoCrystals (schemePrestack X)}
  (hC : sheafClass (discSheaf hL hv₀) =
    pullbackClass (deRhamMap (stepPoint hL)) (sheafClass C.as.as) * sheafClass J.as.as)
  {e : (squareRootGerbe L).obj}
  {x : specOver (BunPoint.algebra ((squareRootGerbeProj L).obj e)) ⟶ X} {hx : ⊤ ≤ x.left ⁻¹ᵁ V}
  (σ : DiscFrame hV hs hx (bundleAt e).torsor)

variable (hG) in
/-- **A crystal with the windows of a weight at a modification by a loop.** -/
theorem exists_latticeCrystal_iso (z : (chainsTo e x).obj)
    {g : LoopGroup k H ((chainsTo e x).p.obj z)}
    (hg : loopTorsorClass k H _ g = (sliceClass σ).cls ((chainsToSlice e x).obj z))
    (hg' : IsLoopClass ρ N (loopTorsorClass k H _ g⁻¹))
    (p : PrimeSpectrum ((chainsTo e x).p.obj z)) :
    ∃ (z' : (chainsTo e x).obj) (φ : z ⟶ z'), ((chainsTo e x).p.map φ).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap ((chainsTo e x).p.map φ).hom.toRingHom) ∧
      Nonempty ((atPoint (chainsDisc hG hL e x) z').obj ((Crystals.ofStable _).obj J) ≅
        (Crystals.pull (schemeMap (testHom ((chainsTo e x).p.map φ) ≫ classWindow hg'))).obj
          (latticeCrystal N E I)) := by
  obtain ⟨s₀, hs₀, hA, hcl, -⟩ := exists_openClass_colourDisc hG σ z hg
  let A₀ : RootedGrassmannianPoint k H X 0 :=
    ⟨(colourDisc hG z.1).point, colourDisc_operation hG z.1, s₀, hs₀⟩
  let A : (openGrassmannian H V).obj :=
    ⟨⟨A₀, LanglandsTheory.Grassmannian.hasBaseChanges_point hH A₀⟩, hA⟩
  let ψ : (chainsTo e x).p.obj z ⟶ (openGrassmannian H V).p.obj A := (crossDisc hG z.1).chain.map
  have hψ : ∃ h, ψ = eqToHom h := exists_map_crossDisc hG z.1
  have hA' : IsLoopClass ρ N (openClass hV hs A.property) := hcl ▸ hg'.map _
  obtain ⟨p', hp'⟩ := exists_smooth_comp hψ p
  obtain ⟨c, m, hm, hp⟩ := exists_smooth_openSchemeWindow hV hs hH 𝒜 F T hρ N A hA' p'
  obtain ⟨hψs, q, hq⟩ := hp' hm hp
  obtain ⟨z', φ, e', hφ, hφs, hφp⟩ := OneLabel.exists_smooth_map (X := chainsTo e x) z
    (ψ ≫ (openGrassmannian H V).p.map m) hψs q
  refine ⟨z', φ, hφs, hq ▸ hφp, ?_⟩
  obtain ⟨j⟩ := nonempty_latticeCrystal_iso hJ hI
  let a : (chainsDisc hG hL e x).obj z ⟶ (windowChains hV hs hH 𝒜 F T hL hρ N).obj c :=
    (LocalHecke.grassmannianChains hL 0).map ((openGrassmannianι H V).map m)
  have ha : ClassicalPrestack.imageMap (chainsDisc hG hL e x) ((chainsDisc hG hL e x).map φ) =
      ClassicalPrestack.imageMap (windowChains hV hs hH 𝒜 F T hL hρ N) a ≫ eqToHom e' := by
    have h₁ : eqToHom ((chainsDisc hG hL e x).w_obj z) ≫ ψ = 𝟙 _ := by
      obtain ⟨h, hψ⟩ := hψ
      rw [hψ]
      exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)
    have h₂ : ClassicalPrestack.imageMap (chainsDisc hG hL e x) ((chainsDisc hG hL e x).map φ) =
        eqToHom ((chainsDisc hG hL e x).w_obj z) ≫ (chainsTo e x).p.map φ := by
      simp [ClassicalPrestack.imageMap, ClassicalPrestack.map_map_eq]
    have h₃ : ClassicalPrestack.imageMap (windowChains hV hs hH 𝒜 F T hL hρ N) a =
        (openGrassmannian H V).p.map m := Category.comp_id _
    refine (h₂.trans (congrArg (_ ≫ ·) hφ)).trans
      (Eq.trans ?_ (congrArg (· ≫ eqToHom e') h₃).symm)
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ eqToHom e') ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans (Category.id_comp _))
  have hc : testHom (eqToHom e') ≫ ((openSchemeWindow hV hs hH 𝒜 F T hρ N).toScheme.obj c).2 ≫
      prod.snd = testHom ((chainsTo e x).p.map φ) ≫ classWindow hg' := by
    rw [hφ]
    refine Eq.trans (congrArg (testHom (eqToHom e') ≫ ·) ?_) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ classWindow hg') (testHom_comp _ (eqToHom e')).symm))
    refine (prod.lift_snd _ _).trans (Eq.trans ((OneLabel.classWindow_eq_iff _ _).2 ?_)
      (OneLabel.map_classWindow hg' (ψ ≫ (openGrassmannian H V).p.map m)).symm)
    refine ((movingClass hV hs).map_cls m).symm.trans ((congrArg _ hcl).trans ?_)
    exact (CategoryTheory.Functor.map_comp_apply (torsorGrassmannian (hopfGroup k H)) ψ
      ((openGrassmannian H V).p.map m) (loopTorsorClass k H ((chainsTo e x).p.obj z) g⁻¹)).symm
  refine nonempty_atPoint_obj_iso j a ((chainsDisc hG hL e x).map φ) ha
    (G := schemeMap _) ⟨eqToHom e', hc.trans (Category.id_comp _).symm⟩ ?_
  exact (Category.comp_id _).trans (Category.id_comp _).symm

include hC

/-- **The sheaf of a colour at a modification by a loop.** -/
theorem exists_colourCrystal_iso (z : (chainsTo e x).obj)
    {g : LoopGroup k H ((chainsTo e x).p.obj z)}
    (hg : loopTorsorClass k H _ g = (sliceClass σ).cls ((chainsToSlice e x).obj z))
    (hg' : IsLoopClass ρ N (loopTorsorClass k H _ g⁻¹))
    (p : PrimeSpectrum ((chainsTo e x).p.obj z)) :
    ∃ (z' : (chainsTo e x).obj) (φ : z ⟶ z'), ((chainsTo e x).p.map φ).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap ((chainsTo e x).p.map φ).hom.toRingHom) ∧
      Nonempty ((atPoint (chainsToι e x) z').obj (colourCrystal hG hv₀) ≅
        (Crystals.pull (schemeMap (testHom ((chainsTo e x).p.map φ) ≫
          testHom (Hecke.paramHom ((chainsToSlice e x).obj z)) ≫ x))).obj
            ((Crystals.ofStable _).obj C) ⊗
          (Crystals.pull (schemeMap (testHom ((chainsTo e x).p.map φ) ≫ classWindow hg'))).obj
            (latticeCrystal N E I)) := by
  obtain ⟨z', φ, hφ, hp, ⟨i₂⟩⟩ := exists_latticeCrystal_iso hG hJ hI σ z hg hg' p
  obtain ⟨i⟩ := nonempty_atPoint_colourCrystal_iso hG hv₀ hL hC z'
  have h : testHom (Hecke.paramHom ((chainsToSlice e x).obj z')) ≫ x =
      testHom ((chainsTo e x).p.map φ) ≫
        testHom (Hecke.paramHom ((chainsToSlice e x).obj z)) ≫ x := by
    have h₁ : Hecke.paramHom ((chainsToSlice e x).obj z) ≫ (chainsTo e x).p.map φ =
        Hecke.paramHom ((chainsToSlice e x).obj z') :=
      congrArg BunPoint.Hom.map (Hecke.bundleHom_comp ((chainsToSlice e x).map φ))
    rw [← h₁]
    exact (congrArg (· ≫ x) (testHom_comp _ _)).trans (Category.assoc _ _ _)
  rw [h] at i
  exact ⟨z', φ, hφ, hp, ⟨i ≪≫ (Iso.refl _ ⊗ᵢ i₂)⟩⟩

end SatakeTheory.HeckeSlices

end
