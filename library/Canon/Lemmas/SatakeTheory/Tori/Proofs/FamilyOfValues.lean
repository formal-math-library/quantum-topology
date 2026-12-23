import Canon.Lemmas.SatakeTheory.Tori.Proofs.CharacterCoefficient
import Canon.Lemmas.SatakeTheory.Tori.Proofs.FamilyOfTorus
import Canon.Lemmas.SatakeTheory.Tori.Proofs.ImageOfValues
import Canon.Lemmas.SatakeTheory.Tori.Proofs.ModuleEquivalence
import Canon.Lemmas.SatakeTheory.Tori.Proofs.ScalarsAsColours
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.ScalarMap

/-!
# The map of families of a torus from values of characters

Let the family over the sources of a Satake map of a torus and the spectral family embed in the
sections of colours with the same values at characters.  Then a map of the first family to the
second one makes the functor on half-twisted crystals on bundles a Langlands functor that is an
equivalence.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.Tori.exists_familyMap_of_values`: the map of families.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsTheory HopfAlgebra DerivedGeometry.Prestack LanglandsTheory.ModuleLabels
  LanglandsTheory.BunPicard AlgebraicGeometry.TrivialisedTorsor LanglandsSpectral.RankOne
  InfinityCat.SymmetricMonoidalInfinityCategory
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.Tori

/-- Functors into the source of two isomorphisms, compared in the target. -/
theorem areNaturallyEquivalent_of_isIso {K N A B C : SSet.{u}} {v : A ⟶ B} (hv : IsIso v)
    {w : B ⟶ C} (hw : IsIso w) {d : K ⟶ N} {i : N ⟶ A} {i' : K ⟶ A} {c : N ⟶ C} {e : K ⟶ B}
    (h₁ : i ≫ v ≫ w = c) (h₂ : i' ≫ v = e) (h : AreNaturallyEquivalent (d ≫ c) (e ≫ w)) :
    AreNaturallyEquivalent (d ≫ i) i' := by
  subst h₁ h₂
  simpa using h.comp_right (inv w ≫ inv v)

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ}
  {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)} {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **The map of families of a torus**, from embeddings in the sections of colours with the same
values at characters. -/
theorem exists_familyMap_of_values (hG : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η)
    (hT : Function.Injective P.torus) (hTd : Function.Injective Pd.torus) (hL : IsDetLine L)
    (hS : IsSatakeMap P Pd η S)
    -- the data of the torus
    [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}
    {Z : Prestack k} {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
    (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ) {M : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    {O : OffDiagonal X (ClassicalLanglands.ClassifyingStack.multiplicativeGroup k)}
    (hO : Scheme.LineClass.mk _ O.torsor.isInvertible_characterLine =
      (Autoduality.graphIdealClass (𝟙 X))⁻¹)
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : HasTensorValues m) (hm' : IsGroupTensorMap m)
    {Q : (QCoh (prod (localSystems X Z) (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌}
    (hQ : HasPoincareLaws M (O.pointFunctor.comp (bunLineMap X)) m Q)
    (hW : IsPerfectArtinStack (localSystems X Z)) (hQ' : IsTransformKernel hq Q) {r : ℕ}
    (b : Module.Basis (Fin r) ℤ Λ) {f : Fin r → (BG ⟶ Z)}
    (hf : ∀ i, IsInducedClassifyingMap (coordinate (torusCoordinates hTd b.dualBasis) i) η ζ (f i))
    {g : (SheafClasses Z)ˣ} (hg : g.val = sheafClass M)
    {ψ : Multiplicative (Module.Dual ℤ Λ) →* (SheafClasses BG)ˣ}
    (hψ : ∀ l, ψ (.ofAdd l) =
      ∏ i, Units.map (pullbackClass (f i)) (g ^ b.dualBasis.equivFun l i))
    (hψw : HasWeights BG fun l : Module.Dual ℤ Λ => (ψ (.ofAdd l)).val)
    (hψc : ∀ l, (ψ l).val ∈ connectiveClasses BG)
    -- the two embeddings
    {D : ∀ n, (QCoh (localSystemsWithTuples X BG (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
      fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (HeckeActionOperad.moduleObject n))}
    (hD : ∀ n, IsEquivalence (D n))
    (hDc : ∀ {m n} (f : HeckeActionOperad.moduleObject m ⟶ HeckeActionOperad.moduleObject n),
      Carries (satakeFamily.proj hχ S) f (D m) (underlyingPullback
        (tupleChange X BG fun i : ULift.{u} (Fin m) => ULift.up (f.label i.down)) ≫ D n))
    (hDe : ∀ n, ActsByExteriorProducts (satakeFamily_colours_proj hχ hS.1) (D (n + 1)))
    {YA : ColourEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S)}
    (hV : HasCharacterValues ψ D YA)
    {YB : ColourEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ spectralFamily.keepColours X BG)}
    (hff : ∀ s, InfinityCat.IsFullyFaithful (InfinityCat.fibreMap YB.map YB.map_proj s))
    (hVB : HasRestrictionValues (fromTupleSheaves X BG) YB)
    (hYA : ∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) e →
      IsCoCartesianEdge (SectionFamily.proj _ _) (YA.map.app _ e))
    (hYB : ∀ e, IsCoCartesianEdge (plainProj (spectralFamily.proj X BG)) e →
      IsCoCartesianEdge (SectionFamily.proj _ _) (YB.map.app _ e))
    -- half-twisted crystals on bundles and their coefficient
    {d : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ (halfTwisted L : SSet.{u + 1})}
    (hd : IsEquivalence d)
    (hdD : AreNaturallyEquivalent (d ≫ globalAutomorphicFamily.fromBunSheaves χ hχ)
      ((underlyingPullback (forgetTuple X BG (ULift.{u} (Fin 0))) ≫ D 0) ≫
        ModuleFibre.forgetSource hχ S _))
    {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    {Γ : underlyingQCat (qcohMonoidal hq (localSystems X BG)) ⟶
      underlyingQCat (qcohMonoidal hq (point k))}
    (adj : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (point k))
      (D := qcohMonoidal hq (localSystems X BG))
      (isSymMonFunctor_pullback hq (toPoint (localSystems X BG)))) Γ)
    (hcoeff : AreNaturallyEquivalent (d ≫ coeff) Γ.hom) :
    ∃ (Φ : satakeFamily hχ S ⟶ spectralFamily X BG)
      (hq : Φ ≫ spectralFamily.proj X BG = satakeFamily.proj hχ S),
      PreservesLocallyCoCartesianEdges (satakeFamily.proj hχ S) (spectralFamily.proj X BG) Φ ∧
      (∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Φ hq s)) ∧
      AreNaturallyEquivalentOver (scalarFamily.proj k) (Φ ≫ spectralFamily.keepScalars X BG)
        (pullback.fst _ S ≫ globalAutomorphicFamily.keepScalars χ hχ) ∧
      AreNaturallyEquivalentOver (representationFamily.proj X BG)
        (Φ ≫ spectralFamily.keepColours X BG) (pullback.snd _ S) ∧
      ∀ e : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (satakeFamily.proj hχ S) moduleVertex,
        e ≫ (fibre (satakeFamily.proj hχ S) moduleVertex).ι ≫ pullback.fst _ S =
          globalAutomorphicFamily.fromBunSheaves χ hχ ≫
            (fibre (globalAutomorphicFamily.proj χ hχ) moduleVertex).ι →
        ∃ c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG), IsEquivalence c ∧
          AreNaturallyEquivalent (e ≫ InfinityCat.fibreMap Φ hq moduleVertex)
            (c ≫ spectralFamily.fromSheaves X BG) ∧
          IsRightAdjointOn (underlyingPullback (toPoint (localSystems X BG))) c coeff := by
  obtain ⟨hlocal, hglobal⟩ := leftFibrations_chains (X := X) hG
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hQf := isCoCartesianFibration_satakeFamily hχ hS.1 (hglobal L χ hχ) hlocal hA
  have hDB := isEquivalence_fromTupleSheaves X BG
  have hLS := isPerfectArtinStack_localSystems X hη (torusCoordinates hTd b.dualBasis)
  obtain ⟨x₀⟩ := nonempty_tuplePoint X (Labels.{u} 0)
  obtain ⟨i, hi⟩ := exists_fromBunSheaves_plain (hχ := hχ) hS.1.choose
  obtain ⟨i', hie, hi'⟩ := exists_moduleSheaves hD
  obtain ⟨j, hje, hj⟩ := exists_moduleSheaves hDB
  have hdi : AreNaturallyEquivalent (d ≫ i) i' := by
    obtain ⟨a, ha⟩ := exists_plainFibre_iso (QA := satakeFamily.proj hχ S) moduleVertex_eq
    refine areNaturallyEquivalent_of_isIso a.isIso_hom
      (isIso_fibreMap_moduleVertex (hχ := hχ) hS.1.choose) ?_ ?_ hdD
    · have h : InfinityCat.fibreMap (p := satakeFamily.proj hχ S) (pullback.fst _ S) rfl
          moduleVertex ≫ (fibre (globalAutomorphicFamily.proj χ hχ) moduleVertex).ι =
            (fibre (satakeFamily.proj hχ S) moduleVertex).ι ≫ pullback.fst _ S :=
        Subcomplex.lift_ι _ _
      refine (cancel_mono (fibre (globalAutomorphicFamily.proj χ hχ) moduleVertex).ι).1 ?_
      rw [Category.assoc, Category.assoc, h, reassoc_of% ha]
      exact hi
    · exact (cancel_mono (fibre (satakeFamily.proj hχ S) moduleVertex).ι).1
        ((Category.assoc _ _ _).trans ((congrArg (i' ≫ ·) ha).trans hi'))
  obtain ⟨m', hm''⟩ := exists_movesScalars (χ := χ) (hχ := hχ) hG
  obtain ⟨ε, σ, hσ, τ, hτ, hα, hβ⟩ := exists_scalarMaps hG hS.1 hS.2.1 hm'' hi
  obtain ⟨Φ, hΦ, h₁, h₂, h₃, h₄, h⟩ := exists_familyMap_of_orbits
    (Q := fun c => IsEquivalence c ∧
      IsRightAdjointOn (underlyingPullback (toPoint (localSystems X BG))) c coeff)
    hG hS YA YB hYA hYB hff
    (map_mem_fibrewiseImage_of_values hG hGd hη hT hL hS hψw hψc (torusCoordinates hTd b.dualBasis)
      hLS hD hDc hV hff hVB hYA hYB x₀)
    (fun Φ hΦ hcc hY s => preservesSmallColimits_fibreMap_of_values (hglobal L χ hχ) hS.1
      hlocal hA YA YB hΦ hcc hY (fun n => hff _) hη hGd hLS hψw
      (fun {s m} l {E} hE => hVB.exists_values hDB l hE)
      (fun {s m} l {E} hE _ hq {T} hT c {O} hO => hV.exists_equivalence hD hDB
        (hVB.hasCharacterValues hDB) l hE hq hT c hO) s)
    hi ε hσ hτ hα hβ hje (hj.trans (by rw [← fromSheaves_eq])) fun Φ hΦ hY hΦc hΦl c hc =>
      ⟨have := hie.2.1;
        hje.of_comp_right (((hd.of_comp_left (hie.of_areNaturallyEquivalent hdi.symm)).comp
          (isEquivalence_fibreMap_of_values hG hGd hη hT hTd hS hζ hO hm hm' hQ hW hQ' b hf hg hψ
            hψw hψc hD hDc hDe hV hff hVB hΦ hY hΦc hΦl)).of_areNaturallyEquivalent hc),
        hV.isRightAdjointOn hη hGd hψw hLS x₀ hQf hD hDc hVB hd hi' hdi adj hcoeff hΦ hY hj hc⟩
  exact ⟨Φ, hΦ, h₁, h₂, h₃, h₄, fun e he =>
    let ⟨c, hc, hce, hcc⟩ := h e he
    ⟨c, hce, hc, hcc⟩⟩

end SatakeTheory.Tori
