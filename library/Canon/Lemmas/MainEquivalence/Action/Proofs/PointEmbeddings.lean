import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.EmbeddedFunctors
import Canon.Lemmas.MainEquivalence.TensorLinear.LinearFunctors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves

/-!
# Linear functors at a point of the curve

Exterior products with the skyscraper sheaf at a point of the curve embed the half-twisted crystals
on the stack of bundles into those on its product with the curve.  On them a functor with labels,
followed by the restriction to the point, is the functor on bundles.  So if it carries the action of
colours over the curve to tensor products, compatibly with products and duals of colours, then it
does so at the point.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4 and 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.IsLabelledFunctor.exists_isLinearOver_point`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.MainEquivalence
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.ClassicalPrestack (deRhamMap)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {η : classifyingPoints k Hd ⟶ BG.obj} {hS : IsSatakeMap P Pd η S}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  {c₁ : (halfTwistedProd L (pointsStack X (Labels.{u} 0)) : SSet.{u + 1}) ⟶
    QCoh (localSystemsWithTuples X BG (Labels.{u} 0))} (hc : IsLabelledFunctor hS.1 hG c c₁)
  (hb : IsColourValue hS.1 hG b) {x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)}
  {z : point k ⟶ tuplesDeRham X (Labels.{u} 0)}
  (hz : deRhamMap (withConstant x (squareRootGerbe L)) ≫ Tori.tuplePart (squareRootGerbe L) _ =
    toPoint _ ≫ z) {s : localSystems X BG ⟶ localSystemsWithTuples X BG (Labels.{u} 0)}
  (hs : s ≫ forgetTuple X BG _ = 𝟙 _) (hs' : s ≫ prod.snd _ _ = toPoint _ ≫ z)

include hH hc hb hz hs hs'

/-- **Functors with labels are linear at a point** of the curve, if they are so over the curve. -/
theorem IsLabelledFunctor.exists_isLinearOver_point [Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)} {ℛ : Type*} [Category* ℛ] [MonoidalCategory ℛ]
    {T : ℛ ⥤ ColoursQCoh hm (localSystemsWithTuples X BG (Labels.{u} 0))} [T.Monoidal]
    {O : ℛ → (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    {a : ℛ → ((halfTwistedProd L (pointsStack X (Labels.{u} 0)) : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} 0)))}
    (ha : ∀ V, IsSheafAction hS.1 hG (O V) (a V))
    {w : ∀ V, StableHomotopy.map (isStableCategory_halfTwistedProd L _) _ (a V) ⋙
        StableHomotopy.map _ (isStableCategory_qcoh _) c₁ ⋙ toColours hm _ ≅
      (StableHomotopy.map (isStableCategory_halfTwistedProd L _) (isStableCategory_qcoh _) c₁ ⋙
        toColours hm _) ⋙ tensorLeft (T.obj V)}
    (h : IsLinearOver T (StableHomotopy.map _ _ c₁ ⋙ toColours hm _) w) :
    ∃ w' : ∀ V, hoActionAtPoint b x (O V) ⋙ StableHomotopy.map _ (isStableCategory_qcoh _) c ⋙
        toColours hm _ ≅ (StableHomotopy.map (isStableCategory_halfTwisted L)
          (isStableCategory_qcoh _) c ⋙ toColours hm _) ⋙
            tensorLeft ((T ⋙ pullbackColourMap hm s).obj V),
      IsLinearOver (T ⋙ pullbackColourMap hm s) (StableHomotopy.map _ _ c ⋙ toColours hm _) w' := by
  obtain ⟨E⟩ := nonempty_pointEmbedding L z
  obtain ⟨_, _⟩ := E.full_faithful hz
  obtain ⟨γ⟩ := E.nonempty_labelled_iso (hS := hS) hH hc hs hs'
  obtain ⟨_, h'⟩ := h.exists_comp fun V => E.nonempty_action_iso (hS := hS) hH hb hz (ha V)
  obtain ⟨_, h''⟩ := h'.exists_comp_monoidal (pullbackColourMap hm s)
  exact h''.exists_of_iso (Functor.isoWhiskerRight γ _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft E.functor (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
      (toColoursPull hm s) ≪≫ (Functor.associator _ _ _).symm) ≪≫ (Functor.associator _ _ _).symm)

end SatakeTheory.CoarseFunctor

end
