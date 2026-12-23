import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.PointVanishing
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.ColourWindow
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.LatticeLevels
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.LoopLattices
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.ReachedPoints
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.TypeCrystals
import Canon.Lemmas.SatakeTheory.PointWindow.LevelExhaustion

/-!
# The support of values of colours on modifications

A crystal on the modifications of a bundle at one point whose inverse image on chains is a multiple
of the sheaf of a colour of a weight vanishes at the modifications whose lattice does not lie in the
variety of the opposite weight.

## Main results

* `SatakeTheory.HeckeSlices.zeroOver_avoiding_level`
* `SatakeTheory.HeckeSlices.isZero_atPoint_of_not_isTypeIn`
-/

noncomputable section

universe w u

open ClassicalLanglands hiding schemePrestack
open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits SSet InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke DerivedGeometry
  SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori MonoidalCategory HopfAlgebra
  CartesianMonoidalCategory LanglandsStatement.HeckeActionOperad SatakeTheory.CoarseFunctor
  SatakeTheory.Transforms SatakeTheory.OpenWindow
open LanglandsStatement.PuncturedDiscData
open LanglandsStatement.FactorisationOperation (identity)
open SatakeTheory.OneLabel (ZeroOver ambientSmooth HoldsSmoothLocally IsLoopClass windowPoint)
open SatakeTheory.LocalHecke (localFibre stepPoint)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (pullbackClass sheafClass)

namespace SatakeTheory.HeckeSlices

section Chains

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (e : (squareRootGerbe L).obj)
  (x : specOver (BunPoint.algebra ((squareRootGerbeProj L).obj e)) ⟶ X)

/-- **Modifications of a bundle come from chains**, smooth locally. -/
theorem holdsSmoothLocally_chainsToSlice :
    HoldsSmoothLocally (reached (chainsToSlice e x)) := fun z p => by
  obtain ⟨_, m, ⟨Q, rfl⟩, hm⟩ := holdsSmoothLocally_squareRoot (L.pullback (stepSource
    (ρ := ModuleFibre.mapOperation (ModuleFibre.colourAction.{u + 1} 0
      (id : Fin (0 + 1) → Fin (0 + 1)))) (l := fun _ : PUnit.{u + 1} => (0 : Fin (0 + 1)))
        e fun _ => x)) z p
  obtain ⟨c, φ, -⟩ :=
    (isPointEquivalence_chainGerbe (b := e) (h := isStep_id) (x := fun _ => x)).2 Q
  exact ⟨_, m, ⟨c, ⟨(squareRootGerbeProj _).map φ⟩⟩, hm⟩

variable {e x}

/-- Over an algebraically closed field modifications of a bundle come from chains. -/
theorem exists_isIso_chainsToSlice {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K]
    {z : (Hecke.targetSlice (bundleAt e) (oneTuple x)).obj}
    (hK : (Hecke.heckePt z).algebra = .of k K) :
    ∃ (c : (chainsTo e x).obj) (θ : (chainsToSlice e x).obj c ⟶ z),
      (chainsTo e x).p.obj c = .of k K ∧ IsIso θ := by
  have hK' : (Hecke.targetSlice (bundleAt e) (oneTuple x)).p.obj z = .of k K := hK
  have : Nontrivial ((Hecke.targetSlice (bundleAt e) (oneTuple x)).p.obj z) := by
    rw [hK']
    exact inferInstanceAs (Nontrivial K)
  obtain ⟨p⟩ := PrimeSpectrum.nonempty_iff_nontrivial.2 this
  obtain ⟨b, m, ⟨c₀, ⟨n⟩⟩, hm, q, -⟩ := holdsSmoothLocally_chainsToSlice e x z p
  have : Nontrivial ((Hecke.targetSlice (bundleAt e) (oneTuple x)).p.obj b) :=
    PrimeSpectrum.nonempty_iff_nontrivial.1 ⟨q⟩
  obtain ⟨f⟩ := nonempty_hom_of_smooth hK' m hm
  obtain ⟨c, -, θ, hθ, -⟩ :=
    Kashiwara.CutOut.exists_hom_map_lift (chainsToSlice e x) (n ≫ f)
  exact ⟨c, θ,
    (IsHomLift.domain_eq (Hecke.targetSlice (bundleAt e) (oneTuple x)).p (𝟙 _) θ).trans hK',
    BunPicard.isIso_of_isHomLift_id _ θ
      (R := (Hecke.targetSlice (bundleAt e) (oneTuple x)).p.obj z)⟩

end Chains

section Values

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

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
  {J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))} {l : Λ →+ ℤ}
  (hJ : HasWeightWindows hV hs hH 𝒜 F hL T hρ E J l) {I : DModule (ambientSmooth ρ N).obj}
  (hI : ρ.IsIntersectionCohomology T N l I.obj) {C : HoCrystals (schemePrestack X)}
  (hC : sheafClass (discSheaf hL hv₀) =
    pullbackClass (deRhamMap (stepPoint hL)) (sheafClass C.as.as) * sheafClass J.as.as)
  {e : (squareRootGerbe L).obj}
  {x : specOver (BunPoint.algebra ((squareRootGerbeProj L).obj e)) ⟶ X} {hx : ⊤ ≤ x.left ⁻¹ᵁ V}
  (σ : DiscFrame hV hs hx (bundleAt e).torsor)
  {P : Transforms.Crystals (Hecke.targetSlice (bundleAt e) (oneTuple x))}
  {R : Transforms.Crystals (chainsTo e x)}
  (i : (Crystals.pull (chainsToSlice e x)).obj P ≅
    (Crystals.pull (chainsToι e x)).obj (colourCrystal hG hv₀) ⊗ R)

omit [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)] in
include i in
/-- The crystal vanishes at a chain if that of the colour does. -/
theorem isZero_atPoint_chainsToSlice {c : (chainsTo e x).obj}
    (h : IsZero ((atPoint (chainsToι e x) c).obj (colourCrystal hG hv₀))) :
    IsZero ((atPoint (chainsToSlice e x) c).obj P) := by
  rw [atPoint, Crystals.pull_comp] at h ⊢
  let G := Crystals.pull (ClassicalPrestack.pointFunctor (chainsTo e x)
    (𝟙 (ClassicalPrestack.pointSpec c)))
  exact (((tensorRight (G.obj R)).map_isZero h).of_iso
    (Functor.Monoidal.μIso G _ _).symm).of_iso (G.mapIso i)

include hJ hI hC i

/-- **The crystal vanishes off the level.** -/
theorem zeroOver_avoiding_level (hE : AreComparisons E) :
    ZeroOver (Kashiwara.avoiding _ {z | (sliceClass σ).level ρ N z})
      ((Crystals.toStable _).obj P) := by
  refine zeroOver_of_reached (fun {a b} f (h : a ∈ Kashiwara.avoiding _ _) c m => h c (f ≫ m))
    fun z hz hr p => ?_
  obtain ⟨c, m, ⟨g, hg⟩, hm, p, rfl⟩ := exists_hom_obj_of_reached IsLoopModification.map
    (holdsSmoothLocally_isLoopModification σ) (holdsSmoothLocally_chainsToSlice e x) z p
  obtain ⟨c', n, hn, hp, hc'⟩ := exists_hom_obj_comp (chainsToSlice e x) m hm p
    (Q := fun c' => IsZero ((atPoint (chainsToSlice e x) c').obj P)) fun p => by
      obtain ⟨M₀, hM₀⟩ := OneLabel.exists_hasLevel ρ g
      have hg₁ := isLoopClass_inv
        (isLoopClass_loopTorsorClass.2 (hM₀ (max N M₀) (le_max_right _ _)))
      obtain ⟨I', hI'⟩ := exists_isIntersectionCohomology_of_le T hH hI (le_max_left N M₀)
      obtain ⟨c', φ, hφ, hp, ⟨j⟩⟩ :=
        exists_colourCrystal_iso (hχ := hχ) (hG := hG) hJ hI' hC σ c hg hg₁ p
      refine ⟨c', φ, hφ, hp, isZero_atPoint_chainsToSlice i
        (((MonoidalCategory.tensorLeft _).map_isZero
          (isZero_pull_latticeCrystal hE hI' _ ?_)).of_iso j)⟩
      exact Set.disjoint_of_subset_left
        (range_comp_classWindow_subset (isLoopClass_loopTorsorClass.1 hg₁) hg₁ _)
        (disjoint_windowPoint_of_avoiding T hH (sliceClass σ) (fun b n => hz b (m ≫ n)) hg hI.1
          (le_max_left N M₀) _)
  exact ⟨_, n, hn, hp, isZero_atPoint_of_hom (F := chainsToSlice e x) (G := BasedFunctor.id _)
    (w := c') (𝟙 _) hc'⟩

/-- **The crystal vanishes off the variety of the opposite weight.** -/
theorem isZero_atPoint_of_not_isTypeIn (hE : AreComparisons E) {K : Type u} [Field K]
    [IsAlgClosed K] [Algebra k K] {z : (Hecke.targetSlice (bundleAt e) (oneTuple x)).obj}
    (hK : (Hecke.heckePt z).algebra = .of k K) (hz : (sliceClass σ).level ρ N z)
    (hz' : ¬ IsTypeIn σ (schubertι T ρ N (-l)) ⊤ z) :
    IsZero ((atPoint (BasedFunctor.id _) z).obj P) := by
  obtain ⟨c, θ, hc, hθ⟩ := exists_isIso_chainsToSlice hK
  obtain ⟨g, hg, hgc⟩ := (sliceClass σ).level_of_hom (inv θ) hz
  have hg₁ : IsLoopClass ρ N (loopTorsorClass k H _ g) := ⟨g, hg, rfl⟩
  have hg' := isLoopClass_inv hg₁
  have hg₂ := isLoopClass_loopTorsorClass.1 hg'
  have : Nontrivial ((chainsTo e x).p.obj c) := by
    rw [hc]
    exact inferInstanceAs (Nontrivial K)
  obtain ⟨p⟩ := PrimeSpectrum.nonempty_iff_nontrivial.2 this
  obtain ⟨c', φ, hφ, ⟨q, -⟩, ⟨j⟩⟩ := exists_colourCrystal_iso hJ hI hC σ c hgc hg' p
  have : Nontrivial ((chainsTo e x).p.obj c') := PrimeSpectrum.nonempty_iff_nontrivial.1 ⟨q⟩
  obtain ⟨f⟩ := nonempty_hom_of_smooth hc φ hφ
  refine isZero_atPoint_of_hom (F := chainsToSlice e x) (w := c') ((chainsToSlice e x).map f ≫ θ)
    (isZero_atPoint_chainsToSlice i ?_)
  refine ((MonoidalCategory.tensorLeft _).map_isZero
    (isZero_pull_latticeCrystal hE hI _ ?_)).of_iso j
  refine Set.disjoint_of_subset_left ?_ (disjoint_windowPoint_inv hc hg hg₂ hH hI.1 fun h => hz' ?_)
  · exact range_comp_classWindow_subset hg₂ hg' _
  · have hl : (sliceClass σ).level ρ N ((chainsToSlice e x).obj c) := ⟨g, hg, hgc⟩
    have hr : _root_.IsReduced ((chainsTo e x).p.obj c) := by
      rw [hc]
      exact inferInstanceAs (_root_.IsReduced K)
    exact IsTypeIn.map θ ⟨hl, exists_comp_schubertι_eq hg hr hl hgc h⟩

end Values

end SatakeTheory.HeckeSlices

end
