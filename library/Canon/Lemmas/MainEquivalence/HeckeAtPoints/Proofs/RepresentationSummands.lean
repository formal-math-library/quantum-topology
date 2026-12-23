import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ValuesAtPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.TensorSummands
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy

/-!
# Summands of the actions of representations at a point

Every representation of a reductive group is a direct summand of the product of a given one, which
is not zero, with a third one.  Direct summands of representations have sheaves that are direct
summands, and these act on half-twisted crystals by direct summands.

## Main results

* `SatakeTheory.MainEquivalence.exists_retract_tensor`: representations.
* `SatakeTheory.MainEquivalence.nonempty_retract_pullback`: their sheaves.
* `SatakeTheory.MainEquivalence.nonempty_retract_actionAtPoint`: their actions at a point.
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry Limits Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack
  DerivedGeometry.PerfectStacks DerivedGeometry.TrivialTorsors LanglandsStatement LanglandsSpectral
  LanglandsTheory ClassicalLanglands SatakeTheory.CoarseFunctor SatakeTheory.Tori
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

section Representations

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Z Y : Prestack k} {η : classifyingPoints k H ⟶ Z.obj} (hη : IsClassifyingStack k H η)

include hη

/-- **Every representation is a summand** of the product of a given one, which is not zero, with a
third one. -/
theorem exists_retract_tensor (hH : TensorCat.IsSemisimple (FDComod.{u, u} k H))
    (V₀ : FDComod.{u, u} k H) [Nontrivial V₀] (V : FDComod.{u, u} k H) :
    ∃ V' : FDComod.{u, u} k H, Nonempty (Retract V (V₀ ⊗ V')) := by
  obtain ⟨U, i, r, hU, hir⟩ := exists_simple_retract hH (V := V₀) fun h =>
    let ⟨v, hv⟩ := exists_ne (0 : V₀)
    hv (congrArg (fun f : V₀ ⟶ V₀ => FDComod.Hom.toLinearMap f v) (h.eq_of_src (𝟙 V₀) 0))
  obtain ⟨U', ⟨p⟩, -⟩ := exists_exactPairing_of_isRepresentationClass hη U
  let _ : HasRightDual U := { rightDual := U', exact := p }
  obtain ⟨t, s, hts⟩ := exists_unit_retract hH (V := U)
  let e : Retract U V₀ := ⟨i, r, hir⟩
  let e' : Retract (𝟙_ (FDComod.{u, u} k H)) (U ⊗ U') := ⟨t, s, hts⟩
  exact ⟨U' ⊗ V, ⟨(Retract.ofIso (λ_ V).symm).trans ((e'.map (tensorRight V)).trans
    ((Retract.ofIso (α_ U U' V)).trans (e.map (tensorRight (U' ⊗ V)))))⟩⟩

/-- **Direct summands of representations** have sheaves that are direct summands, after pullback. -/
theorem nonempty_retract_pullback {V W : FDComod.{u, u} k H} (e : Retract V W) (f : Y ⟶ Z)
    {c d : SheafClasses Z} (hc : IsRepresentationClass η (degreeZero V) c)
    (hd : IsRepresentationClass η (degreeZero W) d) {M N : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hM : sheafClass M = pullbackClass f c) (hN : sheafClass N = pullbackClass f d) :
    Nonempty (Retract (hoObj M) (hoObj N)) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨M₀, rfl⟩ := exists_sheafClass_eq c
  obtain ⟨N₀, rfl⟩ := exists_sheafClass_eq d
  rw [pullbackClass_sheafClass, sheafClass_eq_iff] at hM hN
  obtain ⟨i⟩ := hM
  obtain ⟨j⟩ := hN
  obtain ⟨r⟩ := nonempty_retract_of_isRepresentationClass hη e hc hd
  let J : hoFunctor.obj (QCoh Z : SSet.{u + 1}) ⥤ sheafColours Z := toSheafColours Z
  have : J.IsEquivalence := isEquivalence_underlyingToColours (sheafTensor Z)
  let r₀ : Retract (hoObj M₀) (hoObj N₀) :=
    ⟨J.preimage r.i, J.preimage r.r, J.map_injective (by simp)⟩
  exact ⟨(Retract.ofIso i).trans ((r₀.map (hoFunctor.map (underlyingPullback f)).toFunctor).trans
    (Retract.ofIso j.symm))⟩

end Representations

/-- **Direct summands of sheaves** act by direct summands. -/
theorem nonempty_retract_actionAtPoint {k H : Type u} [Field k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] {X : Over (Spec (CommRingCat.of k))}
    {L : StackLine (bunStack X (hopfGroup k H))} {BG : Prestack k}
    (b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0)))
    (x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X))
    {O O' : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (r : Retract (hoObj O) (hoObj O')) (F : StableHomotopy (isStableCategory_halfTwisted L)) :
    Nonempty (Retract ((StableHomotopy.map _ (isStableCategory_halfTwisted L)
      (actionAtPoint b x O)).obj F) ((StableHomotopy.map _ _ (actionAtPoint b x O')).obj F)) := by
  obtain ⟨f, rfl⟩ : ∃ f : (halfTwisted L : SSet.{u + 1}) _⦋0⦌, hoObj f = F := ⟨F.as.as, rfl⟩
  let e : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⟶ halfTwisted L :=
    lift (𝟙 _) (SSet.const f) ≫ b ≫ atConstant L x
  have i (Q : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌) :
      (hoFunctor.map e).toFunctor.obj (hoObj Q) =
        (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L)
          (actionAtPoint b x Q)).obj (hoObj f) :=
    congrArg (fun z => hoObj ((atConstant L x).app _ (b.app _ z))) (Prod.ext
      (InfinityCat.const_app_zero Q f).symm (InfinityCat.const_app_zero f Q))
  exact i O ▸ i O' ▸ ⟨r.map (hoFunctor.map e).toFunctor⟩

end SatakeTheory.MainEquivalence

end
