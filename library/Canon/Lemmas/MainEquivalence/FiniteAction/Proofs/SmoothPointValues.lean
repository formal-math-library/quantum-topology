import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.AtlasFields
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.SmoothPushforward
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.ClosedSheaf

/-!
# Values of sheaves at smooth points

Smooth points of a stack pull back along affine maps.  On a smooth stack their algebras are ordinary
smooth algebras, so that a sheaf has perfect value there exactly when its value is coherent.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, 4.1 and I.4, 1.3.

## Main results

* `SatakeTheory.MainEquivalence.isSmoothPoint_of_isStronglyInitial`: pullback of smooth points.
* `SatakeTheory.MainEquivalence.isPerfect_valueTuple_iff`: perfect and coherent values.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **Smooth points pull back along affine left fibrations**, on dg points. -/
theorem isSmoothPoint_of_isStronglyInitial {W V : Prestack k} (π : W ⟶ V)
    (hπ : leftFibrations (Hom.points π)) {z : (dgPoints V : SSet.{u + 1}) _⦋0⦌}
    (hz : IsSmoothPoint V ((dgPoints.point V).app _ z))
    {w : (Limits.pullback (dgPointsMap π) (altSlice.forget (SSet.const z : Δ[0] ⟶ _))) _⦋0⦌}
    (hw : IsStronglyInitial w) :
    IsSmoothPoint W ((dgPoints.point W).app _
      ((Limits.pullback.fst (dgPointsMap π) (altSlice.forget _)).app _ w)) := by
  have := pointSlice.quasicategory_base V
  have := pointSlice.quasicategory_base W
  have := quasicategory_dgPoints V
  have hT := isEquivalence_toAnimated k
  let σ := altSlice.forget (SSet.const z : Δ[0] ⟶ (dgPoints V : SSet.{u + 1}))
  let s := pointSlice.toBase V z.1.1
  have hs := pointSlice.leftFibrations_dgPointsMap V z.1.1
  have hz₀ := HomInitial.isStronglyInitial_identity z
  obtain ⟨φ, hφ, hφz⟩ := hs.exists_map_of_isStronglyInitial σ hz₀ (pointSlice.identityDGPoint V z)
    ((pointSlice.dgPointsMap_identityDGPoint V z).trans (SSet.yonedaEquiv_const z).symm)
  have hφe := leftFibrations.isEquivalence_of_isStronglyInitial (altSlice.leftFibrations_forget _)
    hs φ hφ hz₀ (hφz ▸ pointSlice.isStronglyInitial_identityDGPoint V z hT)
  obtain ⟨m, hm, h₀⟩ : ∃ m : Limits.pullback (dgPointsMap π) σ ⟶
      Limits.pullback (dgPointsMap π) (dgPointsMap s), IsStronglyInitial (m.app _ w) ∧
        m ≫ Limits.pullback.fst _ _ = Limits.pullback.fst _ _ :=
    ⟨_, (isEquivalence_pullback_map_snd (leftFibrations_dgPointsMap π hπ) hφ
      hφe).isStronglyInitial_app hw, (Limits.pullback.lift_fst _ _ _).trans (Category.comp_id _)⟩
  let i := (strictPullback.isPullback_dgPointsMap s π hπ).flip.isoPullback
  have h₁ : m ≫ i.inv ≫ dgPointsMap (strictPullback.snd s π hπ) = Limits.pullback.fst _ _ := by
    rw [IsPullback.isoPullback_inv_fst, h₀]
  have h₂ : (dgPointsMap (strictPullback.snd s π hπ)).app _ (i.inv.app _ (m.app _ w)) =
      (Limits.pullback.fst (dgPointsMap π) σ).app _ w :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) w
  rw [← h₂]
  exact isSmoothPoint_of_isPullback (Hom.points π) (Hom.points_proj π) hz
    (strictPullback.isPullback_points s π hπ) ((isEquivalence_dgPoints_fst hT _)
      |>.isStronglyInitial_app ((isStronglyInitial_app_iff_of_isIso i.inv _).2 hm))

/-- The algebra of a smooth dg point of a smooth stack is smooth, with homology in degree zero
alone. -/
theorem smooth_zeroHomology {V : Prestack k} (hs : IsSmoothStack V)
    {y : (dgPoints V : SSet.{u + 1}) _⦋0⦌} (hy : IsSmoothPoint V ((dgPoints.point V).app _ y)) :
    Algebra.Smooth k (algebraOf ((dgPoints.algebra V).app _ y)).1.zeroHomology ∧
      ∀ n : ℤ, n ≠ 0 →
        (DGModule.self (algebraOf ((dgPoints.algebra V).app _ y)).1.obj).HomologyVanishes n := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base V
  obtain ⟨w, e, he⟩ := exists_discretePoint_of_isSmoothPoint hs V.property (𝟙 _)
    (Category.id_comp _) y.1.1 hy
  have : Algebra.Smooth k w.R := w.algebra_smooth hs (hy.of_isInvertibleEdge e he)
  let π := animatedAlgebras.piZero k
  have : IsIso (pointMap π V.proj e) := isIso_homEquiv_of_isInvertibleEdge (he.map _)
  refine ⟨Algebra.Smooth.of_equiv ((CommAlgCat.algEquivOfIso
    (w.ringIso.symm ≪≫ (asIso (pointMap π V.proj e)).symm)).trans (dgPoints.piZeroEquiv y).symm),
    ?_⟩
  let c : AffineChart (pointSlice V y.1.1) := ⟨pointSlice.identityDGPoint V y,
    AffineOpenPoints.isAffineOpenPoint_of_isStronglyInitial
      (HomInitial.isStronglyInitial_identity y.1.1)⟩
  refine c.isTruncated_zero_iff.1 ((congrArg (fun x => animatedAlgebras.IsTruncated 0
    (V.proj.app _ x)) (pointSlice.toBase_identityPoint V y.1.1)).mpr ?_)
  exact (animatedAlgebras.isTruncated_iff_of_isInvertibleEdge (e.map V.proj) (he.map _)).2
    (w.over ▸ isTruncated_discreteVertex w.R)

/-- **Perfect and coherent sheaves** have the same values at smooth points of a smooth stack. -/
theorem isPerfect_valueTuple_iff {V : Prestack k} (hs : IsSmoothStack V)
    {y : (dgPoints V : SSet.{u + 1}) _⦋0⦌} (hy : IsSmoothPoint V ((dgPoints.point V).app _ y))
    {F : (QCoh V : SSet.{u + 1}) _⦋0⦌} :
    (∀ a, ((valueTuple V F y).obj a).toDGModule.IsPerfect) ↔
      ∀ a, ((valueTuple V F y).obj a).toDGModule.IsCoherent := by
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((dgPoints.algebra V).app _ y)
  obtain ⟨hsm, hd⟩ := smooth_zeroHomology hs hy
  obtain rfl : algebraOf ((dgPoints.algebra V).app _ y) = R := by rw [← hR]; rfl
  obtain ⟨B⟩ := FreeGenerators.nonempty_of_isSemifree
    (algebraOf ((dgPoints.algebra V).app _ y)).2
  rw [valueTuple_eq_pointValue hR.symm F]
  have hf := DGModule.hasFiniteHomology_self_of_discrete hd
  have : IsNoetherianRing (algebraOf ((dgPoints.algebra V).app _ y)).1.zeroHomology :=
    Algebra.FiniteType.isNoetherianRing k _
  refine forall_congr' fun _ => ⟨fun h =>
    (SemifreeModule.isCoherent_and_mapSupport_subset_of_isPerfect
      ⟨⟨0, 0, fun n hn => hd n (by lia)⟩, hf⟩ h).1, fun h => ?_⟩
  exact (isRetractOfFinite_of_isCoherent_of_smooth (fun e he a ha => B.eq_zero_of_neg he ha)
    hf hd hsm h).isPerfect

end SatakeTheory.MainEquivalence

end
