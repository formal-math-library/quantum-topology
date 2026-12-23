import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColourClasses
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColourCrystal

/-!
# The crystal of a value of a colour along loops

The value of a Hecke colour at a half-twisted crystal is, over the affine scheme of a bundle with a
section on the disc, the direct image of a crystal on the lattice ambient.  The sheaf of the colour
is the product of a kernel with a line on the curve, and a twist removes the line.  Then the crystal
is at each loop the kernel at the inverse loop, multiplied with the half-twisted crystal.

## Main result

* `SatakeTheory.MainEquivalence.exists_crystal_of_loops`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Simplicial
open ClassicalLanglands LanglandsStatement LanglandsStatement.ModuleOperation
open LanglandsSpectral InfinityCat DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke
open LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack (deRhamMap ofFunctorMap pointSpec)
open DerivedGeometry.Prestack (SheafClasses sheafClass pullbackClass isStableCategory_qcoh)
open LanglandsStatement.FactorisationOperation (identity)
open LanglandsTheory.Kashiwara (avoiding zeroCrystals)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori SatakeTheory.CoarseFunctor
open SatakeTheory.OpenWindow SatakeTheory.OneLabel SatakeTheory.LocalHecke
open SatakeTheory.CoarseFunctor.Joint (chartRestriction)

namespace SatakeTheory.MainEquivalence

/-- Actions of algebras on the values of crystals at points. -/
theorem exists_restrictedAction {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}
    (c : X.obj) {F : StableHomotopy (isStableCategory_qcoh X.deRham)} {A : Type*} [CommRing A]
    [Algebra k A] (β : A →ₐ[k] End F) : ∃ β' : A →ₐ[k] End ((chartRestriction c).obj F),
      ∀ r, (β' r : _ ⟶ _) = (chartRestriction c).map (β r : F ⟶ F) := by
  let f := hoPull (deRhamMap (X.pointFunctor (𝟙 (pointSpec c))))
  let β' := (f.mapEndAlgHom F).comp β
  exact ⟨β', fun _ => rfl⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {BG : Prestack k} {L : StackLine (bunStack X (hopfGroup k H))}
  {b : (Prestack.QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  (hH : HopfAlgebra.IsReductive k H) (hb : IsColourValue hS hG b)
  (O : (Prestack.QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌)
  {v₀ : partPoints (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
    automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (Limits.pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀)
  (h₀ : ((fibreMap S hS.choose _).app _ ((fromSpreadSheaves X BG 0).app _ O)).1.1 = ⟨_, v₀, hv₀⟩)
  {F : StableHomotopy (isStableCategory_halfTwisted L)}
  {A : Type u} [CommRing A] [Algebra k A] (α : A →ₐ[k] End ((ofHalfTwisted L).obj F))
  (β : A →ₐ[k] End ((valuesAlong b O).obj F))
  (hαβ : ∀ (a : A) (f : F ⟶ F), (ofHalfTwisted L).map f = α a → β a = (valuesAlong b O).map f)
  {v : (rootedCurveFibre L (identityOperation (moduleObject.{u + 1} 1))).obj}
  {a : Fin (besideColour.{u + 1} 1).points.index.card}
  (ha : actingInputs (mapOperation (colourAction.{u + 1} 0 id)) = {a})
  {x : testScheme (stepBundle ((forgetCurveRoots L _).obj v)).algebra ⟶ X}
  [Nonempty (StepLabel (endNode (colourAction.{u + 1} 0 id) a) ((forgetCurveRoots L _).obj v))]
  (hy : ∀ i, stepPoints (endNode (colourAction.{u + 1} 0 id) a) ((forgetCurveRoots L _).obj v) i
    = x)
  (σ : PointSection (stepBundle ((forgetCurveRoots L _).obj v)) x)
  {V : X.left.Opens} {t : Γ(X.left, V)} (hV : IsAffineOpen V) (ht : IsCoordinate X.hom t)
  (hx : ⊤ ≤ x.left ⁻¹ᵁ V)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (T : HopfAlgebra.BorelTorus k H Λ) {ρ : MatrixRealisation k H} {N : ℕ}

include hH hb h₀ hαβ T

/-- **The crystal of a value of a colour**, twisted by a line: at a chain it is the sheaf of the
colour there, multiplied with the line and with the value at the first bundle. -/
theorem exists_twistedColourCrystal
    (hM : ∀ (c : (actionFibre L id).obj)
      (n : v ⟶ (lastChain L (colourAction.{u + 1} 0 id)).obj
        ((toRootedTarget (toEnd (colourAction.{u + 1} 0 id))).obj c))
      {g : LoopGroup k H ((actionFibre L id).p.obj c)},
      (lastClass ha hy σ hV ht hx).cls (lastPoint c n) = loopTorsorClass k H _ g →
        lastPoint c n ∈ avoiding (lastSlice (colourAction.{u + 1} 0 id) v)
            {y | (lastClass ha hy σ hV ht hx).level ρ N y} →
          IsZero ((chartRestriction c).obj (hoObj (chainSheaf hG hv₀ (e := id)))))
    (l : (SheafClasses (LanglandsStatement.schemeDeRham (testScheme ((rootedCurveFibre L
      (identityOperation (moduleObject.{u + 1} 1))).p.obj v))))ˣ) :
    let R := (rootedCurveFibre L (identityOperation (moduleObject.{u + 1} 1))).p.obj v
    ∃ (M : SchemeCrystals (testScheme R)) (β' : A →ₐ[k] End M)
      (E : SchemeCrystals (ρ.latticeAmbient N k ⊗ testScheme R)) (γ : A →ₐ[k] End E)
      (ε : E ⟶ (schemeInverse (snd _ _)).obj M),
      IsMultipleBy (ObjectProperty.ι fun N => IsUnit (toSkeleton N))
        (fun r => (toSheafColours _).map (β' r))
        (fun r => (toSheafColours _).map ((bundleRestriction v).map
          (β r : (valuesAlong b O).obj F ⟶ (valuesAlong b O).obj F))) ∧
      (schemeInverse (snd _ _)).IsUniversalArrowTo ε ∧
      (∀ r, (γ r : E ⟶ E) ≫ ε = ε ≫ (schemeInverse (snd _ _)).map (β' r : M ⟶ M)) ∧
      vanishesOff _ (loopClosed (testScheme R) ρ N) E ∧
      ∀ (c : (actionFibre L id).obj)
        (n : v ⟶ (lastChain L (colourAction.{u + 1} 0 id)).obj
          ((toRootedTarget (toEnd (colourAction.{u + 1} 0 id))).obj c))
        {g : LoopGroup k H ((actionFibre L id).p.obj c)} (hg : OneLabel.HasLevel ρ N g),
        (lastClass ha hy σ hV ht hx).cls (lastPoint c n) = loopTorsorClass k H _ g →
          ∀ {f : pointSpec c ⟶ ρ.latticeAmbient N k}, loopPointOver hg = f →
            let z : pointSpec c ⟶ testScheme R := testHom (sliceParam ha (lastPoint c n))
            let s := toSheafColours (LanglandsStatement.schemeDeRham (pointSpec c))
            let q := chartRestriction (X := squareRootGerbe L) ((firstRoot L id).obj c)
            ∀ {D}, toSkeleton (s.obj ((chartRestriction c).obj (hoObj
                (chainSheaf hG hv₀ (e := id))))) * inverseClass z (l : SheafClasses _) =
                  toSkeleton D →
              ∃ i : s.obj ((schemeInverse (lift f z)).obj E) ≅
                  D ⊗ s.obj (q.obj ((ofHalfTwisted L).obj F)),
                ∀ r, s.map ((schemeInverse (lift f z)).map (γ r)) ≫ i.hom =
                  i.hom ≫ D ◁ s.map (q.map (α r)) := by
  intro R
  obtain ⟨E, γ, ε, h₁, h₂, h₃, h₄⟩ := exists_colourCrystal hH hb O hv₀ h₀ α β hαβ ha hy σ hV ht hx
    T (ρ := ρ) (N := N) hM
  obtain ⟨β₀, hβ₀⟩ := exists_restrictedAction (X := rootedTuples L 1)
    ((idleTuple L (moduleObject.{u + 1} 1)).obj v) β
  have h₃' : ∀ r, (γ r : E ⟶ E) ≫ ε = ε ≫ (schemeInverse (snd _ _)).map (β₀ r : _ ⟶ _) :=
    fun r => (h₃ r).trans (congrArg (fun q => ε ≫ (schemeInverse (snd _ _)).map q) (hβ₀ r).symm)
  obtain ⟨M', β', E', γ', θ, h₅, h₆, h₇, h₈, h₉⟩ := exists_twistedCrystal
    (snd (ρ.latticeAmbient N k) (testScheme R)) l γ β₀ h₂ h₃'
  refine ⟨M', β', E', γ', θ, (congrArg (IsMultipleBy _ _) (funext fun r =>
    congrArg (toSheafColours _).map (hβ₀ r))).mp h₅, h₆, h₇, h₈ _ h₁, ?_⟩
  rintro c n g hg hc _ rfl z s q D hD
  refine h₉ (lift (loopPointOver hg) z) ?_ (h₄ c n hg hc)
  rw [lift_snd]
  exact hD

variable
  [Algebra.Smooth k ((rootedCurveFibre L (identityOperation (moduleObject.{u + 1} 1))).p.obj v)]
  (hρ : IsSelfDual ρ) (𝒜 : HalfFormAtlas X) (F' : AdjointForm k H)
  {J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))}
  (K : SchemeCrystals (ρ.latticeAmbient N k))
  (i : (hoPullback (windowChains hV ht hH 𝒜 F' T hL hρ N)).obj J ≅
    (hoPullback (openSchemeWindow hV ht hH 𝒜 F' T hρ N).toScheme).obj
      ((hoPullback (ofFunctorMap ((Scheme.schemePoints (.of k)).map
        (prod.snd : openAmbient V ρ N ⟶ _)))).obj K))
  (hJ : ((hoPullback (openChains hL hH 𝒜 F')).obj ((hoPullback (chainsInι hL V)).obj J)).as.as ∈
    zeroCrystals _ (avoiding _ {a | (chartedMovingClass hV ht hH 𝒜 F').level ρ N a}))
  (l : (SheafClasses (LanglandsStatement.schemeDeRham X))ˣ)
  (hl : sheafClass (discSheaf hL hv₀) = pullbackClass (deRhamMap (stepPoint hL))
    (l : SheafClasses (LanglandsStatement.schemeDeRham X)) * sheafClass J.as.as)

include i hJ hl

/-- **The crystal of a value of a colour**, given along loops. -/
theorem exists_crystal_of_loops :
    let R := (rootedCurveFibre L (identityOperation (moduleObject.{u + 1} 1))).p.obj v
    ∃ (M : SchemeCrystals (testScheme R)) (β' : A →ₐ[k] End M)
      (E : SchemeCrystals (ρ.latticeAmbient N k ⊗ testScheme R)) (γ : A →ₐ[k] End E)
      (ε : E ⟶ (schemeInverse (snd _ _)).obj M),
      IsMultipleBy (ObjectProperty.ι fun N => IsUnit (toSkeleton N))
        (fun r => (toSheafColours _).map (β' r))
        (fun r => (toSheafColours _).map ((bundleRestriction v).map
          (β r : (valuesAlong b O).obj F ⟶ (valuesAlong b O).obj F))) ∧
      (schemeInverse (snd _ _)).IsUniversalArrowTo ε ∧
      (∀ r, (γ r : E ⟶ E) ≫ ε = ε ≫ (schemeInverse (snd _ _)).map (β' r : M ⟶ M)) ∧
      vanishesOff _ (loopClosed (testScheme R) ρ N) E ∧
      ∀ {B : CommAlgCat.{u} k} [_root_.IsReduced B] (g : LoopGroup k H B)
        (hg : OneLabel.HasLevel ρ N g) (hg' : OneLabel.HasLevel ρ N g⁻¹) {K' : Type u} [Field K']
        [IsAlgClosed K'] [Algebra k K'] (t₀ : B ⟶ .of k K') (z₀ : R ⟶ .of k K'),
        ∃ (c : (actionFibre L id).obj)
          (n : v ⟶ (lastChain L (colourAction.{u + 1} 0 id)).obj
            ((toRootedTarget (toEnd (colourAction.{u + 1} 0 id))).obj c))
          (ρ' : B ⟶ (lastSlice (colourAction.{u + 1} 0 id) v).p.obj (lastPoint c n)) (u : _),
          IsLoopAt ha hy σ hV ht hx g t₀ z₀ (lastPoint c n) ρ' u ∧
          ∃ i : (toSheafColours _).obj ((schemeInverse (lift (testHom ρ' ≫ loopPointOver hg)
              (testHom (sliceParam ha (lastPoint c n))))).obj E) ≅
            (colourPullback ((Prestack.schemeDeRham k).map (testHom ρ'))).obj
              ((toSheafColours _).obj ((schemeInverse (loopPointOver hg')).obj K)) ⊗
            (toSheafColours _).obj ((chartRestriction (X := squareRootGerbe L)
              ((firstRoot L id).obj c)).obj ((ofHalfTwisted L).obj F)),
            ∀ r, (toSheafColours _).map ((schemeInverse (lift (testHom ρ' ≫ loopPointOver hg)
                (testHom (sliceParam ha (lastPoint c n))))).map (γ r)) ≫ i.hom =
              i.hom ≫ _ ◁ (toSheafColours _).map ((chartRestriction (X := squareRootGerbe L)
                ((firstRoot L id).obj c)).map (α r)) := by
  intro R
  obtain ⟨M, β', E, γ, ε, h₁, h₂, h₃, h₄, h₅⟩ := exists_twistedColourCrystal hH hb O hv₀ h₀ α β hαβ
    ha hy σ hV ht hx T (ρ := ρ) (N := N) (fun c n g hc hn =>
      isZero_chainSheaf_slicePoint hL hG hH 𝒜 F' ha n σ hy hV ht hx hc hl hJ hn)
    (Units.map (inverseClass x) l⁻¹)
  refine ⟨M, β', E, γ, ε, h₁, h₂, h₃, h₄, fun {B} _ g hg hg' K' _ _ _ t₀ z₀ => ?_⟩
  obtain ⟨c, n, ρ', u, hu, hc⟩ := exists_isLoopAt_chainSheaf hL hG hH ha hy σ hV ht hx K 𝒜 F' T hρ g
    t₀ z₀ hl i hg'
  have hg₁ : OneLabel.HasLevel ρ N ((loopGroupPresheaf k H).map ρ' g) :=
    OneLabel.HasLevel.map hg ρ'.hom
  exact ⟨c, n, ρ', u, hu, h₅ c n hg₁ hu.cls_eq (testHom_comp_loopPointOver ρ' hg hg₁ rfl).symm hc⟩

end SatakeTheory.MainEquivalence

end
