import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.LatticeMorphisms
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.LevelPush
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.SliceSupport
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.TuplePoints
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.TypedValues
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.VersalBundles
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.VersalModifications
import Canon.Lemmas.SatakeTheory.HeckeSlices.RootLifts

/-!
# Values of colours at a versal bundle are described by modifications

The value of the colour of a weight at a versal bundle with a frame on the disc is, up to a line
bundle with a connection, the direct image of a crystal on the product of the parameters and the
variety of lattices of the opposite weight.  This crystal is given, over the parts of the variety
with a loop, by the modifications of the bundle.

## Main result

* `SatakeTheory.HeckeSlices.exists_isModified`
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
open SatakeTheory.OneLabel (ZeroOver ambientSmooth)
open SatakeTheory.LocalHecke (localFibre stepPoint)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.ClassicalPrestack (deRhamMap pointSpec pointFunctor)
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh pullbackClass sheafClass)

namespace SatakeTheory.HeckeSlices

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

section Actions

variable {k : Type u} [Field k] [CharZero k] {A : Type u} [CommRing A] [Algebra k A]
  {W V S E Y B : ClassicalPrestack k} {g : S.toBasedCategory ⥤ᵇ Y.toBasedCategory}
  {r : S.toBasedCategory ⥤ᵇ E.toBasedCategory} {m : E.toBasedCategory ⥤ᵇ B.toBasedCategory}
  {v : W.toBasedCategory ⥤ᵇ V.toBasedCategory} {q : V.toBasedCategory ⥤ᵇ S.toBasedCategory}
  {P : Transforms.Crystals Y} {π : A →ₐ[k] End P} {P' : Transforms.Crystals B}
  {π' : A →ₐ[k] End P'} {C K M : Transforms.Crystals W} {ν : A →ₐ[k] End M}

/-- A factor of an inverse image cancels with its inverse. -/
theorem actionIso_of_inverse
    (h : ActionIso (mapAction (Crystals.pull g) π) (mapAction (Crystals.pull (r.comp m)) π'))
    (h' : ActionIso (mapAction (Crystals.pull (v.comp (q.comp g))) π) (tensorAction (C ⊗ K) ν))
    (D : Transforms.Crystals B)
    (i : (Crystals.pull (v.comp (q.comp r))).obj ((Crystals.pull m).obj D) ⊗ C ≅ 𝟙_ _) :
    ActionIso (mapAction (Crystals.pull (v.comp (q.comp r)))
      (mapAction (Crystals.pull m) (tensorAction D π'))) (tensorAction K ν) := by
  have h₁ : ActionIso (mapAction (Crystals.pull (v.comp (q.comp r)))
      (mapAction (Crystals.pull m) π')) (mapAction (Crystals.pull (v.comp (q.comp g))) π) :=
    (actionIso_of_iso π' (eqToIso (Crystals.pull_comp (v.comp (q.comp r)) m).symm)).trans
      ((actionIso_of_iso π' (eqToIso (Crystals.pull_comp (v.comp q) (r.comp m)))).trans
        ((h.symm.map (Crystals.pull (v.comp q))).trans
          (actionIso_of_iso π (eqToIso (Crystals.pull_comp (v.comp q) g).symm))))
  exact ((actionIso_pull_tensor m D π').map _).trans ((actionIso_pull_tensor _ _ _).trans
    (((h₁.trans h').tensor (.refl _)).trans ((actionIso_tensor_tensor _ _ _).trans
      ((ActionIso.refl ν).tensor ((α_ _ _ _).symm ≪≫ whiskerRightIso i K ≪≫ λ_ K)))))

end Actions

section Lifts

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V}
  {hs : IsCoordinate X.hom s} {ρ : MatrixRealisation k H} {N : ℕ}
  {Γ : Over (Spec (CommRingCat.of k))} (i : Γ ⟶ ρ.latticeAmbient N k) [IsClosedImmersion i.left]
  (U : Γ.left.Opens) (L : StackLine (bunStack X (hopfGroup k H)))

/-- **Modifications of a versal bundle with a root** lift along thickenings. -/
theorem isFormallySmooth_typedRoots {c : FramedPoint hV hs (squareRootGerbeProj L)}
    (hc : c.IsVersal (2 * N)) (hU : HasLoop i U) :
    ClassicalPrestack.IsFormallySmooth (ClassicalPrestack.prodLift (typedResult c.frame i U L)
      ((typedRootForget c.frame i U L).comp (schemeMap prod.snd))) :=
  (isFormallySmooth_typedSlice i U hc.bundle hU).squareRootGerbeMap L

variable {b : BunPoint X (hopfGroup k H)} {x : specOver b.algebra ⟶ X} {hx : ⊤ ≤ x.left ⁻¹ᵁ V}
  (σ : DiscFrame hV hs hx b.torsor)

/-- **Modifications with a root are determined** by their lattices. -/
theorem isDetermined_typedRoots : ClassicalPrestack.IsDetermined (typedResult σ i U L)
    (typedRootForget σ i U L) :=
  (isDetermined_typedSlice i U σ).squareRootGerbeMap L

end Lifts

/-- The projection from the product with a variety of lattices has direct images. -/
theorem hasDirectImages_fst {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (T : BorelTorus k H Λ) (ρ : MatrixRealisation k H) (N : ℕ) (l : Λ →+ ℤ) (R : CommAlgCat.{u} k)
    [Algebra.FiniteType k R] :
    HasDirectImages (schemeMap (prod.fst : testScheme R ⨯ schubertScheme T ρ N l ⟶ _)) := by
  have h : IsProper (schubertScheme T ρ N l).hom := inferInstance
  have : IsProper (prod.fst : testScheme R ⨯ schubertScheme T ρ N l ⟶ _).left :=
    MorphismProperty.of_isPullback
      (Over.isPullback_of_binaryFan_isLimit _ (limit.isLimit (pair _ _))).flip h
  have := locallyOfFiniteType_algSpec R
  exact hasDirectImages_schemeMap _

/-- Inverse sheaves pull back to inverse sheaves. -/
theorem nonempty_pull_tensor_iso {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} {C C' : HoCrystals (schemePrestack X)}
    (h : sheafClass C.as.as * sheafClass C'.as.as = 1) {W : ClassicalPrestack k}
    {R P P' : Over (Spec (CommRingCat.of k))} (x : R ⟶ X) (f : P ⟶ R) (m : P' ⟶ P)
    (g : W.toBasedCategory ⥤ᵇ (schemePoints P').toBasedCategory) {f' : P' ⟶ R} (hf : m ≫ f = f') :
    Nonempty ((Crystals.pull g).obj ((Crystals.pull (schemeMap m)).obj ((Crystals.pull
      (schemeMap f)).obj ((Crystals.pull (schemeMap x)).obj ((Crystals.ofStable _).obj C')))) ⊗
      (Crystals.pull (g.comp (schemeMap (f' ≫ x)))).obj ((Crystals.ofStable _).obj C) ≅ 𝟙_ _) := by
  have h' : Nonempty ((Crystals.ofStable _).obj C ⊗ (Crystals.ofStable _).obj C' ≅
      𝟙_ (Transforms.Crystals (schemePrestack X))) := Prestack.sheafClass_mul_eq_one_iff.1 h
  obtain ⟨i⟩ := h'
  have e : Crystals.pull (g.comp (schemeMap (f' ≫ x))) = Crystals.pull (schemeMap x) ⋙
      Crystals.pull (schemeMap f) ⋙ Crystals.pull (schemeMap m) ⋙ Crystals.pull g := by
    rw [← hf, ← schemeMap_comp, ← schemeMap_comp, Crystals.pull_comp, Crystals.pull_comp,
      Crystals.pull_comp]
    rfl
  exact ⟨whiskerRightIso (eqToIso (Functor.congr_obj e.symm _)) _ ≪≫
    Functor.Monoidal.μIso (Crystals.pull _) _ _ ≪≫ (Crystals.pull _).mapIso (β_ _ _ ≪≫ i) ≪≫
      (Functor.Monoidal.εIso (Crystals.pull _)).symm⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  (O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌) (hb : IsColourValue hS hG b)
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
    automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  {hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀}
  (h₀ : ((fibreMap S hS.choose _).app _ ((fromSpreadSheaves X BG 0).app _ O)).1.1 = ⟨_, v₀, hv₀⟩)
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
  {C' : HoCrystals (schemePrestack X)} (hC' : sheafClass C.as.as * sheafClass C'.as.as = 1)
  (hE : AreComparisons E) (c : FramedPoint hV hs (squareRootGerbeProj L))

include hb h₀ hJ hI hC hC' hE

/-- **Values of colours at a versal bundle** are described by modifications. -/
theorem exists_isModified (hc : c.IsVersal (2 * N))
    (hc' : Algebra.Smooth k (BunPoint.algebra ((squareRootGerbeProj L).obj c.point)))
    {F : HoHalfTwisted L} {A : Type u} [CommRing A] [Algebra k A]
    (α : A →ₐ[k] End ((StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (squareRootGerbe L).deRham) (halfTwisted L).ι).obj F))
    (β : A →ₐ[k] End ((StableHomotopy.map (isStableCategory_halfTwistedProd L _)
      (isStableCategory_qcoh ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).deRham)
      (halfTwistedProd L _).ι).obj ((StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_halfTwistedProd L _) (lift (SSet.const O) (𝟙 _) ≫ b)).obj F)))
    (h : ∀ a, ∃ f : F ⟶ F, (StableHomotopy.map _ _ (halfTwisted L).ι).map f = α a ∧
      (StableHomotopy.map (isStableCategory_halfTwistedProd L _) (isStableCategory_qcoh _)
        (halfTwistedProd L _).ι).map ((StableHomotopy.map (isStableCategory_halfTwisted L)
          (isStableCategory_halfTwistedProd L _) (lift (SSet.const O) (𝟙 _) ≫ b)).map f) = β a) :
    let β' := mapAction (Crystals.pull (tupleFunctor c.point c.position))
      (mapAction (Crystals.ofStable _) β)
    ∃ (P : Transforms.Crystals (schemePoints (testScheme (bundleAt c.point).algebra ⨯
        schubertScheme T ρ N (-l)))) (π : A →ₐ[k] End P),
      IsPushed (schemeMap prod.fst) π (tensorAction ((Crystals.pull (schemeMap c.position)).obj
        ((Crystals.ofStable _).obj C')) β') ∧
      ∀ U (hU : HasLoop (schubertι T ρ N (-l)) U),
        IsModified (typedRootForget c.frame (schubertι T ρ N (-l)) U L) (schemeMap prod.snd)
          (typedResult c.frame (schubertι T ρ N (-l)) U L) (typeCrystal E I hU)
          (mapAction (Crystals.ofStable _) α)
          (mapAction (Crystals.pull (typedInclusion (bundleAt c.point).algebra U)) π) := by
  intro β'
  have hr : _root_.IsReduced (bundleAt c.point).algebra :=
    SatakeTheory.isReduced_of_smooth k (bundleAt c.point).algebra
  obtain ⟨P₁, π₁, h₁, j, hj⟩ :=
    exists_isPushed_slice O hH hb hv₀ h₀ inferInstance hr c.position α β h
  have h₁' : IsPushed (sliceBase (bundleAt c.point) c.position) π₁ β' := h₁
  obtain ⟨P₂, π₂, h₂, hP⟩ := exists_isPushed_types c.frame hH T hc' (schubertι T ρ N (-l))
    (zeroOver_avoiding_level hJ hI hC c.frame j hE)
    (fun K _ _ _ z hK hz hz' => isZero_atPoint_of_not_isTypeIn hJ hI hC c.frame j hE hK hz hz') h₁'
  refine ⟨_, _, h₂.tensor (hasDirectImages_fst T ρ N (-l) _) _, fun U hU =>
    ⟨isFormallySmooth_typedRoots _ U L hc hU, isDetermined_typedRoots _ U L c.frame,
      fun e₀ _ p => ?_⟩⟩
  obtain ⟨w, f, hf, hp, hw⟩ := exists_typedRoot_iso hJ hI hC c.frame j hj hU e₀ p
  obtain ⟨i⟩ := nonempty_pull_tensor_iso hC' c.position prod.fst (prod.map (𝟙 _) (openPartι U))
    ((pointFunctor _ (𝟙 (pointSpec w))).comp (typedRootForget c.frame (schubertι T ρ N (-l)) U L))
    ((prod.map_fst _ _).trans (Category.comp_id _))
  obtain ⟨i, hi⟩ := actionIso_of_inverse (hP U) hw ((Crystals.pull (schemeMap prod.fst)).obj
    ((Crystals.pull (schemeMap c.position)).obj ((Crystals.ofStable _).obj C'))) i
  refine ⟨w, f, hf, hp, ?_⟩
  with_reducible exact ⟨i, hi⟩

end SatakeTheory.HeckeSlices

end
