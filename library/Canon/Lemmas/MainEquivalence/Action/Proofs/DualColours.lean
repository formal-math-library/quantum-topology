import Canon.Lemmas.InfinityCat.Operators.TensorComm
import Canon.Lemmas.MainEquivalence.Action.Proofs.LabelledFunctor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualisableClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ColourActions

/-!
# Left adjoints of Langlands functors and the action of colours

A functor with labels takes the action of a colour to the tensor product with its restriction to
local systems.  A dualisable colour acts by a left adjoint of the action of its dual, and so does
its restriction.  So the left adjoint of the functor with labels takes tensor products with the
restriction to the action of the colour.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.IsLabelledFunctor.nonempty_action_comp_iso`
* `SatakeTheory.CoarseFunctor.IsLabelledFunctor.nonempty_tensorClass_comp_iso`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.ModuleFibre
  InfinityCat.SymmetricMonoidalInfinityCategory
open LanglandsTheory.RanTuples (Labels)
open LanglandsStatement.HeckeActionOperad (moduleObject)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {m : ℕ}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  {c₁ : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
    QCoh (localSystemsWithTuples X BG (Labels.{u} m))} (hc : IsLabelledFunctor hS hG c c₁)
  {O : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
  {a : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
    halfTwistedProd L (pointsStack X (Labels.{u} m))} (ha : IsSheafAction hS hG O a)

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
include hc ha in
/-- **Functors with labels take actions of colours to tensor products.** -/
theorem IsLabelledFunctor.nonempty_action_comp_iso :
    Nonempty (StableHomotopy.map (isStableCategory_halfTwistedProd L _)
        (isStableCategory_halfTwistedProd L _) a ⋙
      StableHomotopy.map (isStableCategory_halfTwistedProd L _) (isStableCategory_qcoh _) c₁ ≅
        StableHomotopy.map (isStableCategory_halfTwistedProd L _) (isStableCategory_qcoh _) c₁ ⋙
          Tori.tensorClass (pullbackClass (restrictToTuple X BG _) (sheafClass O))) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have := quasicategory_qcoh (localSystemsWithTuples X BG (Labels.{u} m))
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hm (localSystemsWithTuples X BG (Labels.{u} m)))
  let O₁ := (underlyingPullback (restrictToTuple X BG (Labels.{u} m))).app _ O
  have h := (hc.action_comp hT (V := SSet.const O) (N := 𝟙 _) (N' := a) ha).trans
    (Operators.areNaturallyEquivalent_tensor_comm hT _ _)
  have e : lift (𝟙 _ ≫ c₁) (SSet.const O ≫ underlyingPullback (restrictToTuple X BG _)) ≫ T =
      c₁ ≫ lift (𝟙 _) (SSet.const O₁) ≫ T := by
    rw [← Category.assoc, comp_lift, Category.comp_id, Category.id_comp, SSet.const_comp,
      SSet.comp_const]
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_halfTwistedProd L _)
    (hD := isStableCategory_qcoh _) ((congrArg (AreNaturallyEquivalent _) e).mp h)
  obtain ⟨j⟩ := Tori.nonempty_twist_iso_tensorClass hm hT O₁
  rw [pullbackClass_sheafClass]
  exact ⟨eqToIso (StableHomotopy.map_comp (hD := isStableCategory_halfTwistedProd L _) a c₁).symm ≪≫
    i ≪≫ eqToIso (StableHomotopy.map_comp (hD := isStableCategory_qcoh _) c₁ _) ≪≫
      Functor.isoWhiskerLeft _ j⟩

variable (hH : HopfAlgebra.IsReductive k H) (hone : ∀ {s : ℕ} (e : Fin (0 + 1) → Fin s)
  {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}, sheafClass O = 1 →
    ∀ N : Δ[0] ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
      (nerveEquiv.symm (moduleObject s)) : SSet.{u + 1}), IsAction χ hχ e
        (SSet.const O ≫ fromSpreadSheaves X BG 0 ≫ fibreMap S hS.choose _) N N)

include hc ha hH hone in
/-- **Left adjoints of functors with labels** take tensor products with the restriction of a
dualisable colour to its action. -/
theorem IsLabelledFunctor.nonempty_tensorClass_comp_iso (j : Labels.{u} m) (V A : sheafColours BG)
    [ExactPairing V A] (hO : sheafClass O = pullbackClass (Tori.entryValue X BG j) (toSkeleton V))
    {e : StableHomotopy (isStableCategory_qcoh (localSystemsWithTuples X BG (Labels.{u} m))) ⥤
      StableHomotopy (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} m)))}
    (adj : e ⊣ StableHomotopy.map _ _ c₁) :
    Nonempty (Tori.tensorClass (pullbackClass (restrictToTuple X BG _) (sheafClass O)) ⋙ e ≅
      e ⋙ StableHomotopy.map _ _ a) := by
  obtain ⟨O', hO'⟩ := exists_sheafClass_eq (pullbackClass (Tori.entryValue X BG j) (toSkeleton A))
  obtain ⟨b, hb⟩ := exists_isSheafAction hS hG (leftFibrations_chains (X := X) hH).1
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ) O'
  obtain ⟨i⟩ := hc.nonempty_action_comp_iso hb
  obtain ⟨adj₁⟩ := nonempty_dualAdjunction hH hone j V A hO hO' ha hb
  let F := colourPullback (Tori.entryValue X BG j)
  let F' := colourPullback (restrictToTuple X BG (Labels.{u} m))
  let _ : ExactPairing (F.obj V) (F.obj A) := Functor.Monoidal.mapExactPairing F V A
  let _ : ExactPairing (F'.obj (F.obj V)) (F'.obj (F.obj A)) :=
    Functor.Monoidal.mapExactPairing F' _ _
  obtain ⟨adj₂⟩ := nonempty_adjunction_tensorClass (F'.obj (F.obj V)) (F'.obj (F.obj A))
  rw [Tori.toSkeleton_colourPullback, Tori.toSkeleton_colourPullback,
    Tori.toSkeleton_colourPullback, Tori.toSkeleton_colourPullback, ← hO, ← hO'] at adj₂
  exact ⟨(adj₂.comp adj).leftAdjointUniq ((adj.comp adj₁).ofNatIsoRight i)⟩

end SatakeTheory.CoarseFunctor

end
