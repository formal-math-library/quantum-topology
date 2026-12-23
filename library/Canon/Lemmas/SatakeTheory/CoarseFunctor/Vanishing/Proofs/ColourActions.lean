import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.DualActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.TensorCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.TwoVariables

/-!
# Values of colours as actions of sheaves

The values of a colour on half-twisted crystals on the stack of bundles are the action of the colour
on their pullbacks.  A crystal on the tuples of points acts by tensor products, before or after the
action of another sheaf.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `SatakeTheory.CoarseFunctor.IsColourValue.areNaturallyEquivalent_action`: values as actions.
* `SatakeTheory.CoarseFunctor.IsColourValue.nonempty_iso_action_tensor`,
  `SatakeTheory.CoarseFunctor.IsColourValue.nonempty_iso_tensor_action`: tensor products with crystals
  on the tuples.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands LanglandsTheory
  LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.ModuleFibre
  InfinityCat.SymmetricMonoidalInfinityCategory
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {m : ℕ}

section Actions

variable (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))

include hL hA

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
variable (hS hG) in
/-- Sheaves act on half-twisted crystals by functors. -/
theorem exists_isSheafAction (O : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌) :
    ∃ a, IsSheafAction hS hG O a := by
  obtain ⟨a, ha⟩ := exists_crystalAction hG hL hA id (SSet.const O ≫ fromSpreadSheaves X BG m ≫
    fibreMap S hS.choose _) (𝟙 _)
  exact ⟨a, (congrArg (IsAction χ hχ id _ · _) (Category.id_comp _)).mp ha⟩

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- **Values of a colour are the action of the sheaf** on pullbacks of half-twisted crystals. -/
theorem IsColourValue.areNaturallyEquivalent_action
    {b : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))}
    (hb : IsColourValue hS hG b) {O a} (ha : IsSheafAction hS hG O a) :
    AreNaturallyEquivalent (lift (SSet.const O) (𝟙 (halfTwisted L : SSet.{u + 1})) ≫ b)
      (halfTwistedFst L _ ≫ a) := by
  let f := halfTwistedFst L (pointsStack X (Labels.{u} m))
  let F := fromSpreadSheaves X BG m ≫ fibreMap S hS.choose _
  have h : IsAction χ hχ id (SSet.const O ≫ F) (crystalsToFibre hG (m + 1))
    (a ≫ crystalsToFibre hG (m + 1)) := ha
  have e : f ≫ SSet.const O ≫ F = SSet.const O ≫ F :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ F) (SSet.comp_const _ _))
  have h₁ := (congrArg₂ (fun c a => IsAction χ hχ id c (f ≫ crystalsToFibre hG (m + 1)) a) e
    (Category.assoc f a (crystalsToFibre hG (m + 1))).symm).mp (h.precomp f)
  have := (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} m))).quasicategory
  exact (isEquivalence_crystalsToFibre hG (m + 1)).cancel_right
    ((hb.isAction O).unique hG hL hA h₁)

end Actions

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))}
  (hb : IsColourValue hS hG b) (hI : IsIdentityOnTuples S) {T₀} (hT₀ : (qcohMonoidal hm
      ((squareRootGerbe L).prod (pointsStack X (Labels.{u} m))).deRham).IsTensorProduct T₀)
  {N : (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
  {e : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
    halfTwistedProd L (pointsStack X (Labels.{u} m))}
  (he : e ≫ (halfTwistedProd L _).ι = lift (halfTwistedProd L _).ι (SSet.const
    ((underlyingPullback (Tori.tuplePart (squareRootGerbe L) (Labels.{u} m))).app _ N)) ≫ T₀)
  {O O' : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
  (hO : sheafClass O = pullbackClass (spreadProj X BG _) (sheafClass N) * sheafClass O')
  {a : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
    halfTwistedProd L (pointsStack X (Labels.{u} m))} (ha : IsSheafAction hS hG O' a)

include hH hb hI hT₀ he hO ha

/-- The value of a tensor product with a crystal on the tuples of points is the tensor product of
the action of the other factor with this crystal. -/
theorem IsColourValue.nonempty_iso_action_tensor :
    Nonempty ((StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
        (isStableCategory_halfTwistedProd L _) b).obj (hoObj O) ≅
      (hoHalfTwistedFst L _ ⋙ StableHomotopy.map _ (isStableCategory_halfTwistedProd L _) a) ⋙
        StableHomotopy.map _ _ e) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hC := isStableCategory_halfTwisted L
  have hD := isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} m))
  have := hD.quasicategory
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := hC) (hD := hD)
    ((hb.areNaturallyEquivalent_tensor hI hL hA hT₀ he hO).trans
      ((hb.areNaturallyEquivalent_action hL hA ha).comp_right e))
  exact ⟨eqToIso (StableHomotopy.map₂_obj b O) ≪≫ i ≪≫ eqToIso ((StableHomotopy.map_comp
    (hD := hD) _ e).trans (congrArg (· ⋙ StableHomotopy.map hD hD e)
      (StableHomotopy.map_comp (hD := hD) _ a)))⟩

variable (hone : ∀ {s : ℕ} (e : Fin (0 + 1) → Fin s)
  {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}, sheafClass O = 1 →
    ∀ N : Δ[0] ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
      (nerveEquiv.symm (HeckeActionOperad.moduleObject s)) : SSet.{u + 1}), IsAction χ hχ e
        (SSet.const O ≫ fromSpreadSheaves X BG 0 ≫ fibreMap S hS.choose _) N N)

include hone

/-- The value of a tensor product with a crystal on the tuples of points is the action of the other
factor on the tensor product with this crystal. -/
theorem IsColourValue.nonempty_iso_tensor_action :
    Nonempty ((StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
        (isStableCategory_halfTwistedProd L _) b).obj (hoObj O) ≅
      (hoHalfTwistedFst L _ ⋙ StableHomotopy.map _ (isStableCategory_halfTwistedProd L _) e) ⋙
        StableHomotopy.map _ _ a) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  obtain ⟨O₁, h₁⟩ := exists_sheafClass_eq (1 : SheafClasses (spreadPrestack X BG (Labels.{u} m)))
  obtain ⟨N₁, hN₁⟩ := exists_sheafClass_eq (pullbackClass (spreadProj X BG (Labels.{u} m))
    (sheafClass N))
  obtain ⟨a₁, ha₁⟩ := exists_isSheafAction hS hG hL hA O₁
  obtain ⟨n, hn⟩ := exists_isSheafAction hS hG hL hA N₁
  obtain ⟨c, hc⟩ := exists_isSheafAction hS hG hL hA O
  obtain ⟨i₁⟩ := nonempty_action_iso_id hH hone h₁ ha₁
  obtain ⟨i₂⟩ := nonempty_action_comp_iso hH (by rw [hO, hN₁]) hn ha hc
  obtain ⟨i₃⟩ := hb.nonempty_iso_action_tensor hH hI hT₀ he (by rw [hN₁, h₁, mul_one]) ha₁
  have hC := isStableCategory_halfTwisted L
  have hD := isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} m))
  obtain ⟨i₄⟩ := StableHomotopy.nonempty_iso (hC := hC) (hD := hD)
    (hb.areNaturallyEquivalent_action hL hA hn)
  obtain ⟨i₅⟩ := StableHomotopy.nonempty_iso (hC := hC) (hD := hD)
    (hb.areNaturallyEquivalent_action hL hA hc)
  let A := StableHomotopy.map hD hD a
  let F := hoHalfTwistedFst L (pointsStack X (Labels.{u} m))
  exact ⟨eqToIso (StableHomotopy.map₂_obj b O) ≪≫ i₅ ≪≫ eqToIso (StableHomotopy.map_comp
    (hD := hD) _ c) ≪≫ Functor.isoWhiskerLeft F i₂ ≪≫ Functor.isoWhiskerRight
      (eqToIso (StableHomotopy.map_comp (hD := hD) _ n).symm ≪≫ i₄.symm ≪≫
        eqToIso (StableHomotopy.map₂_obj b N₁).symm ≪≫ i₃ ≪≫
          Functor.isoWhiskerRight (Functor.isoWhiskerLeft F i₁ ≪≫ F.rightUnitor) _) A⟩

end SatakeTheory.CoarseFunctor

end
