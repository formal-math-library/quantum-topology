import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.StableProduct
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ColourValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.CommutingActions
import Canon.Lemmas.SatakeTheory.Tori.Fibres.EquivalenceCancel

/-!
# Values of two colours on half-twisted crystals

The value of a colour on a half-twisted crystal on the stack of bundles is a crystal on the bundles
with a tuple of points.  A second colour acts on it at further labels.  On pullbacks from bundles a
colour acts at any labels by its values, and two colours act in either order.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `SatakeTheory.CoarseFunctor.isAction_comp_labelPullback`: values at further labels are pullbacks.
* `SatakeTheory.CoarseFunctor.IsColourValue.exchange`: two colours act in either order.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.ModuleFibre
  LanglandsStatement.HeckeActionOperad
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))}

/-- Pullbacks of half-twisted crystals to tuples of points do not depend on the labels. -/
theorem halfTwistedFst_comp_labelPullback (L : StackLine (bunStack X (hopfGroup k H))) {m n : ℕ}
    (φ : Fin m → Fin n) : halfTwistedFst L (pointsStack X (ULift.{u} (Fin m))) ≫ labelPullback L φ =
      halfTwistedFst L (pointsStack X (ULift.{u} (Fin n))) := by
  refine (cancel_mono (halfTwistedProd L _).ι).1 ?_
  rw [Category.assoc, labelPullback_ι, reassoc_of% halfTwistedFst_ι, ← dmodPullback_comp_eq]
  exact (halfTwistedFst_ι L _).symm

variable [Algebra.FiniteType k H] [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {K : SSet.{u + 1}} {m t : ℕ}
  {ψ : Fin (m + 1) → Fin (t + 1)}
  {c : K ⟶ (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (heckeObject m).points) :
    SSet.{u + 1})}

/-- Colours act on half-twisted crystals after a change of the parameters. -/
theorem isAction_comp {M N : K ⟶ halfTwistedProd L (pointsStack X (Labels.{u} t))}
    (h : IsAction χ hχ ψ c (M ≫ crystalsToFibre hG (t + 1)) (N ≫ crystalsToFibre hG (t + 1)))
    {K' : SSet.{u + 1}} (g : K' ⟶ K)
    {c' : K' ⟶ (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (heckeObject m).points) :
      SSet.{u + 1})} (hc : g ≫ c = c')
    {M' : K' ⟶ halfTwistedProd L (pointsStack X (Labels.{u} t))} (hM : g ≫ M = M') :
    IsAction χ hχ ψ c' (M' ≫ crystalsToFibre hG (t + 1))
      ((g ≫ N) ≫ crystalsToFibre hG (t + 1)) := by
  subst hc hM
  exact (congrArg₂ (IsAction χ hχ ψ _) (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm).mp
    (h.precomp g)

variable
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))

include hL hA

/-- **Values of colours at further labels** are pullbacks of their values. -/
theorem isAction_comp_labelPullback {M : K ⟶ halfTwisted L}
    {N : K ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))}
    (hN : IsAction χ hχ id c ((M ≫ halfTwistedFst L _) ≫ crystalsToFibre hG (m + 1))
      (N ≫ crystalsToFibre hG (m + 1))) (ψ : Fin (m + 1) → Fin (t + 1)) :
    IsAction χ hχ ψ c ((M ≫ halfTwistedFst L _) ≫ crystalsToFibre hG (t + 1))
      ((N ≫ labelPullback L ψ) ≫ crystalsToFibre hG (t + 1)) := by
  have h {n : ℕ} (P : K ⟶ halfTwistedProd L (pointsStack X (Labels.{u} n)))
      (l : Fin (n + 1) → Fin (t + 1)) :
      Carries (globalAutomorphicFamily.proj χ hχ) (relabelModule _ l)
        (P ≫ crystalsToFibre hG (n + 1)) ((P ≫ labelPullback L l) ≫ crystalsToFibre hG (t + 1)) :=
    carries_crystalsToFibre hG hA (relabelModule _ l) ((congrArg (AreNaturallyEquivalent _)
      ((Category.assoc _ _ _).trans (congrArg (P ≫ ·) (labelPullback_ι L l)))).mpr
        (areNaturallyEquivalent_refl _))
  refine hN.relabel hG hL hA (l := ψ) ?_ (h N ψ)
  exact (congrArg (fun f => Carries (globalAutomorphicFamily.proj χ hχ) (relabelModule _ ψ) _
    (f ≫ crystalsToFibre hG (t + 1))) ((Category.assoc _ _ _).trans
      (congrArg (M ≫ ·) (halfTwistedFst_comp_labelPullback L ψ)))).mp (h _ ψ)

variable {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S} {r : ℕ} {φ : Fin (r + 1) → Fin (t + 1)}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} r)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} r))}
  (hb : IsColourValue hS hG b)
  {Z : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
  {b' : (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))}
  (hb' : IsAction χ hχ id (SSet.const Z ≫ fromSpreadSheaves X BG m ≫ fibreMap S hS.choose _)
    (halfTwistedFst L _ ≫ crystalsToFibre hG (m + 1)) (b' ≫ crystalsToFibre hG (m + 1)))
  {a : (halfTwistedProd L (pointsStack X (Labels.{u} r)) : SSet.{u + 1}) ⟶
    halfTwistedProd L (pointsStack X (Labels.{u} t))}
  (ha : IsAction χ hχ ψ (SSet.const Z ≫ fromSpreadSheaves X BG m ≫ fibreMap S hS.choose _)
    (labelPullback L φ ≫ crystalsToFibre hG (t + 1)) (a ≫ crystalsToFibre hG (t + 1)))
  {a' : (QCoh (spreadPrestack X BG (Labels.{u} r)) : SSet.{u + 1}) ⊗
    (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} t))}
  (ha' : IsAction χ hχ φ (fst _ _ ≫ fromSpreadSheaves X BG r ≫ fibreMap S hS.choose _)
    ((snd _ _ ≫ labelPullback L ψ) ≫ crystalsToFibre hG (t + 1)) (a' ≫ crystalsToFibre hG (t + 1)))

include hb hb' ha ha'

/-- **Two colours act in either order** on half-twisted crystals: a colour acts on crystals with
further labels, pulled back from the bundles, by its values, and the two actions commute. -/
theorem IsColourValue.exchange :
    AreNaturallyEquivalent (halfTwistedFst L _ ≫ a) (b' ≫ labelPullback L ψ) ∧
      AreNaturallyEquivalent (_ ◁ halfTwistedFst L _ ≫ a') (b ≫ labelPullback L φ) ∧
        AreNaturallyEquivalent (b ≫ a) (_ ◁ b' ≫ a') := by
  have := (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} t))).quasicategory
  have cancel {K : SSet.{u + 1}} {f g : K ⟶ halfTwistedProd L (pointsStack X (Labels.{u} t))} :=
    (isEquivalence_crystalsToFibre (hχ := hχ) hG (t + 1)).cancel_right (f := f) (g := g)
  have hr := isAction_comp_labelPullback hL hA (M := snd _ _) (N := b)
    ((congrArg (IsAction χ hχ id _ · _) (Category.assoc _ _ _).symm).mp hb) φ
  have hZ {J K : SSet.{u + 1}} (f : J ⟶ K) : f ≫ SSet.const Z ≫ fromSpreadSheaves X BG m ≫
      fibreMap S hS.choose _ = SSet.const Z ≫ fromSpreadSheaves X BG m ≫ fibreMap S hS.choose _ :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (comp_const _ _))
  have hm {K : SSet.{u + 1}} (f : K ⟶ halfTwisted L) := isAction_comp_labelPullback hL hA
    (M := f) (N := f ≫ b') (isAction_comp hb' f (hZ f) rfl) ψ
  have h₁ := isAction_comp ha (halfTwistedFst L _) (hZ _) (halfTwistedFst_comp_labelPullback L φ)
  have h₂ {D : SSet.{u + 1}} (g : D ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))) :=
    isAction_comp ha' (_ ◁ g) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (whiskerLeft_fst _ _))) ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ labelPullback L ψ) (whiskerLeft_snd _ g)))
  refine ⟨cancel (h₁.unique hG hL hA ?_), cancel (((congrArg (IsAction χ hχ φ _ · _) ?_).mp
    (h₂ (halfTwistedFst L _))).unique hG hL hA hr), cancel (areNaturallyEquivalent_of_isAction hS
      hG hL hA hr (isAction_comp ha b (hZ b) rfl) (hm (snd _ _)) (h₂ b'))⟩
  · exact Category.id_comp b' ▸ Category.id_comp (halfTwistedFst L _) ▸ hm (𝟙 _)
  · exact congrArg (· ≫ crystalsToFibre hG (t + 1)) ((Category.assoc _ _ _).trans
      (congrArg (snd _ _ ≫ ·) (halfTwistedFst_comp_labelPullback L ψ)))

end SatakeTheory.CoarseFunctor
