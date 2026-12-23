import Canon.Lemmas.LanglandsSpectral.RK1.Component.Proofs.KernelRigidity
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.CarriedCrystals
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.TensorClasses
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.LanglandsKernel
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.AddedLabel

/-!
# Colours and carriers

The left adjoint of a Langlands functor takes a sheaf on local systems to a half-twisted crystal on
the stack of bundles.  Suppose that this crystal is carried by some bundles.  The product of the
sheaf with a colour goes to a crystal that is carried by other bundles, if the integrals of the
Hecke functors of the dual representation take crystals that vanish at these to crystals that vanish
at the first ones.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main result

* `SatakeTheory.MainEquivalence.isCarriedOver_hoTensor_colour`: carriers of products with a colour.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsTheory LanglandsSpectral ClassicalLanglands
  SatakeTheory.DerivedFoundations SatakeTheory.CoarseFunctor SatakeTheory.Tori _root_.MainEquivalence
  MonoidalCategory
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.OneLabel (ZeroOver)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤ HoHalfTwisted L}

/-- **Carriers of products with a colour** under the left adjoint of a Langlands functor. -/
theorem isCarriedOver_hoTensor_colour (hG : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
    (hS : IsSatakeMap P Pd η S) {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
    {a : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
    (ha : IsColourValue hS.1 hG' a) (hc : SSet.PreservesSmallColimits.{u} c)
    (hc' : HasLanglandsLaws η S coeff c) (adj : e ⊣ StableHomotopy.map
      (isStableCategory_halfTwisted L) (isStableCategory_qcoh (localSystems X BG)) c)
    {V : FDComod.{u, u} k Hd} {v : SheafClasses BG} (hv : IsRepresentationClass η (degreeZero V) v)
    {N : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} 0)))}
    {E : (QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌}
    (hE : IsColour (universalMap X BG) (fun _ : Labels.{u} 0 => v) N (hoObj E))
    {U U' : ObjectProperty (bunStack X (hopfGroup k H)).obj}
    (hU : ∀ V', Nonempty (ExactPairing V V') → ∀ T T', IsColourIntegralOf η a V' T T' →
      ZeroOver {y | U' (SquareRootPoint.point y)} ((ofHalfTwisted L).obj T) →
        ZeroOver {y | U (SquareRootPoint.point y)} ((ofHalfTwisted L).obj T'))
    {M : StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    (hM : IsCarriedOver U (e.obj M)) :
    IsCarriedOver U' (e.obj ((hoTensor (sheafClass E)).obj M)) := by
  intro Z hZ f
  have := adj.isRightAdjoint
  obtain ⟨x, rfl⟩ := Quotient.exists_rep v
  obtain ⟨n, rfl⟩ : ∃ n, hoObj n = N := ⟨N.as.as, rfl⟩
  have h₁ := subsingleton_hom_of_colourIntegrals hG hGd hη hL hS ha hc hc' (x := x) hv
    (T := Z) (Z := sheafClass M.as.as) (fun V' hV' T' hT' => subsingleton_sheafClass_iff.2 <|
      (adj.homEquiv _ _).subsingleton_congr.1 ⟨fun f g => by
        have h := hM T' (hU V' hV' Z T' hT' hZ)
        rw [h f, h g]⟩) (sheafClass n)
  have h₂ := (isColour_hoObj_iff.1 hE).mul_pullback
    (isUniversallyLeftAdjointable_prodFst_tuplesDeRham X _) (leftFibrations_points_prodFst _ _)
      (q := 𝟙 _) (r := 𝟙 _) (IsPullback.id_horiz _) (sheafClass M.as.as)
  obtain ⟨A, hA⟩ := exists_sheafClass_eq (pullbackClass (prod.fst (localSystems X BG)
    (tuplesDeRham X (Labels.{u} 0))) (sheafClass M.as.as) * (valuesClass (universalMap X BG)
      (fun _ : Labels.{u} 0 => toSkeleton x) * pullbackClass (prod.snd _ _) (sheafClass n)))
  rw [RankOne.DerivedPoint.pullbackClass_id_apply, RankOne.DerivedPoint.pullbackClass_id_apply,
    mul_comm, mul_comm (sheafClass E), ← sheafClass_hoTensor] at h₂
  rw [← hA] at h₁
  replace h₂ : IsPushedClass _ _ _ := (congrArg (fun A => IsPushedClass _ A _) hA).mpr h₂
  obtain ⟨θ, hθ⟩ := isPushedClass_sheafClass_iff.1 h₂
  have h₃ : Subsingleton ((hoTensor (sheafClass E)).obj M ⟶
      (StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_qcoh (localSystems X BG)) c).obj Z) := by
    refine (Equiv.ofBijective _ (hθ _)).subsingleton_congr.2 (subsingleton_sheafClass_iff.1 ?_)
    exact (congrArg (fun B => Subsingleton (_ ⟶ B)) (pullbackClass_sheafClass _ _)).mp h₁
  exact ((adj.homEquiv _ _).subsingleton_congr.2 h₃).elim _ _

end SatakeTheory.MainEquivalence

end
