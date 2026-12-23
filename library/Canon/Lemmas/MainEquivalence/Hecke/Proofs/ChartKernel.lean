import Canon.Lemmas.MainEquivalence.Hecke.Proofs.BundleChains
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LoopCrystal
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LoopValues

/-!
# Crystals of values of a colour at charts

The value of a Hecke colour at a half-twisted crystal is a crystal on pairs of a bundle with a root
and a point of the curve.  At a chart of such pairs, with a section of the bundle on the disc at the
point, it is the direct image of a crystal on the lattice ambient, up to a line.  This crystal is
given along loops by the kernel of the colour and by the half-twisted crystal.

## Main result

* `SatakeTheory.MainEquivalence.exists_hasLoopValues`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Simplicial DerivedGeometry InfinityCat
open LanglandsStatement SSet
open ClassicalLanglands LanglandsTheory LanglandsSpectral MonoidalCategory CartesianMonoidalCategory
open LanglandsTheory.Hecke LanglandsStatement.ModuleOperation LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack (deRhamMap ofFunctorMap pointSpec)
open DerivedGeometry.Prestack (SheafClasses sheafClass pullbackClass isStableCategory_qcoh)
open LanglandsStatement.FactorisationOperation (identity)
open LanglandsTheory.Kashiwara (avoiding zeroCrystals)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori SatakeTheory.CoarseFunctor
open SatakeTheory.OpenWindow SatakeTheory.OneLabel SatakeTheory.LocalHecke
open SatakeTheory.CoarseFunctor.Joint (chartRestriction)

namespace SatakeTheory.MainEquivalence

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
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (T : HopfAlgebra.BorelTorus k H Λ) {ρ : MatrixRealisation k H} {N : ℕ}
  (hρ : IsSelfDual ρ) (𝒜 : HalfFormAtlas X) (F' : AdjointForm k H)
  {J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))}
  (K : SchemeCrystals (ρ.latticeAmbient N k))
  {V : X.left.Opens} {t : Γ(X.left, V)} (hV : IsAffineOpen V) (ht : IsCoordinate X.hom t)
  (i : (hoPullback (windowChains hV ht hH 𝒜 F' T hL hρ N)).obj J ≅
    (hoPullback (openSchemeWindow hV ht hH 𝒜 F' T hρ N).toScheme).obj
      ((hoPullback (ofFunctorMap ((Scheme.schemePoints (.of k)).map
        (prod.snd : openAmbient V ρ N ⟶ _)))).obj K))
  (hJ : ((hoPullback (openChains hL hH 𝒜 F')).obj ((hoPullback (chainsInι hL V)).obj J)).as.as ∈
    zeroCrystals _ (avoiding _ {a | (chartedMovingClass hV ht hH 𝒜 F').level ρ N a}))
  (l : (SheafClasses (LanglandsStatement.schemeDeRham X))ˣ)
  (hl : sheafClass (discSheaf hL hv₀) = pullbackClass (deRhamMap (stepPoint hL))
    (l : SheafClasses (LanglandsStatement.schemeDeRham X)) * sheafClass J.as.as)

include hH hb h₀ hαβ T i hJ hl

/-- **The value of a colour at a chart** is the direct image of a crystal given along loops, up to a
line. -/
theorem exists_hasLoopValues (Q : SquareRootPoint L) (hQ : Algebra.Smooth k Q.point.algebra)
    (x : testScheme Q.point.algebra ⟶ X) (hx : ⊤ ≤ x.left ⁻¹ᵁ V) (σ : PointSection Q.point x) :
    ∃ (M : SchemeCrystals (testScheme Q.point.algebra)) (β' : A →ₐ[k] End M)
      (E : SchemeCrystals (ρ.latticeAmbient N k ⊗ testScheme Q.point.algebra)) (γ : A →ₐ[k] End E)
      (ε : E ⟶ (schemeInverse (snd _ _)).obj M),
      IsMultipleBy (ObjectProperty.ι fun N => IsUnit (toSkeleton N))
        (fun r => (toSheafColours _).map (β' r))
        (fun r => (toSheafColours _).map ((chartRestriction (rootWithPoint Q x)).map (β r))) ∧
      (schemeInverse (snd _ _)).IsUniversalArrowTo ε ∧
      (∀ r, (γ r : E ⟶ E) ≫ ε = ε ≫ (schemeInverse (snd _ _)).map (β' r : M ⟶ M)) ∧
      vanishesOff _ (loopClosed (testScheme Q.point.algebra) ρ N) E ∧
      HasLoopValues σ hV ht hx K γ α := by
  let a : Fin (besideColour.{u + 1} 1).points.index.card := (0 : Fin 1)
  have ha : actingInputs (mapOperation (colourAction.{u + 1} 0 id)) = {a} :=
    (acting_colourAction.{u + 1} (id : Fin (0 + 1) → Fin (0 + 1))).1
  induction Q, x, σ using bundleChain_induction (k := k) (L := L) (a := a)
    with | h v B N' hN' sq hs x σ θ σ' hσ hy hi
  have : Nonempty (StepLabel (endNode (colourAction.{u + 1} 0 id) a)
    ((forgetCurveRoots L _).obj v)) := ⟨⟨_, mem_punctured_endNode ha⟩⟩
  obtain ⟨j⟩ := hi
  obtain ⟨M, β', E, γ, ε, h₁, h₂, h₃, h₄, h₅⟩ := exists_crystal_of_loops hL hH hb O hv₀ h₀ α β hαβ
    ha hy σ' hV ht hx T hρ 𝒜 F' K i hJ l hl
  refine ⟨M, β', E, γ, ε, h₁.of_iso_right ((toSheafColours _).mapIso (j.app _)) fun r => ?_, h₂, h₃,
    h₄, fun {B₁} _ g hg hg' K' _ _ _ t₀ z₀ => ?_⟩
  · exact (Functor.map_comp _ _ _).symm.trans ((congrArg (toSheafColours _).map
      (j.hom.naturality (β r))).trans (Functor.map_comp _ _ _))
  · obtain ⟨c, n, ρ', u, hu, e⟩ := h₅ g hg hg' t₀ z₀
    exact ⟨(firstRoot L id).obj c, ρ', sliceParam ha (lastPoint c n), u, hu.comp_left,
      hu.comp_right, hu.smooth, isChangedBy_lastPoint ha hy hV ht hx θ hσ c n hu.cls_eq, e⟩

end SatakeTheory.MainEquivalence

end
