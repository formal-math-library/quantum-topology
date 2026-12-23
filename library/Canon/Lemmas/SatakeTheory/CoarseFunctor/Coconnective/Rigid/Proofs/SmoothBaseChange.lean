import Canon.DerivedGeometry.PrestackProduct
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SmoothEdgeBaseChange
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscreteLoci
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.SmoothPushforward
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.BaseChangeGluing

/-!
# Smooth affines over and times a smooth stack

A map from a smooth affine, pulled back to an affine that is smooth over its target, has a smooth
affine as source; and the affines smooth over the product of a smooth stack with a smooth affine are
smooth, as the projection of the product to the stack is affine and smooth.

## Main results

* `SatakeTheory.CoarseFunctor.exists_discretePoint_chartBaseChange`: the base change.
* `SatakeTheory.CoarseFunctor.isSmoothOverBase_prod`: the product.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral

open Limits (pullback.fst pullback.snd)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Smoothness over the ground ring passes along smooth maps. -/
theorem isSmoothOverBase_of_edge {k : Type u} [CommRing k] {A B : (animatedAlgebras k) _⦋0⦌}
    (hA : animatedAlgebras.IsSmoothOverBase A) (e : Edge A B)
    (he : animatedAlgebras.IsSmooth e.edge) : animatedAlgebras.IsSmoothOverBase B := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨e₀, he₀⟩ := hA
  obtain ⟨e₁, he₁⟩ := TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk (V := (truncation 2).obj (animatedAlgebras k))
      e₀.toTruncated ≫ Truncated.HomotopyCategory.homMk e.toTruncated)
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff e₀ e e₁).2 he₁.symm
  exact ⟨e₁, animatedAlgebras.IsSmooth.comp t he₀ he⟩

/-- An affine that is smooth over the ground ring has a point over an ordinary algebra. -/
private theorem exists_discretePoint_of_isSmoothOverBase {k : Type u} [CommRing k]
    {P : SSet.{u + 1}} {p : P ⟶ animatedAlgebras k} (hp : leftFibrations p) {y : P _⦋0⦌}
    (hy : IsStronglyInitial y) (hs : animatedAlgebras.IsSmoothOverBase (p.app _ y)) :
    ∃ q : DiscretePoint p, IsStronglyInitial q.pt := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hp
  obtain ⟨e, he⟩ := hs
  obtain ⟨q, j, hj⟩ := exists_discretePoint_of_isTruncated hp y
    (isTruncated_of_isFlat e he.1 (isTruncated_discreteVertex (CommAlgCat.of k k)))
  obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct hj
  exact ⟨q, hy.of_invStruct (I.ofEq rfl)⟩

variable {k : Type u} [Field k]

/-- **The base change to a smooth affine of a map from a smooth affine** is a smooth affine. -/
theorem exists_discretePoint_chartBaseChange {U V : Prestack k} (f : U ⟶ V) {x : U.points _⦋0⦌}
    (hx : IsStronglyInitial x) (hs : animatedAlgebras.IsSmoothOverBase (U.proj.app _ x))
    (w : DiscretePoint V.proj) (hw : IsSmoothPoint V w.pt) :
    ∃ q : DiscretePoint (chartBaseChange w f).hom, IsStronglyInitial q.pt := by
  have := animatedAlgebras.quasicategory k
  have hq : ∀ W : Prestack k, Quasicategory W.points := fun W ↦ quasicategory_of_leftFibrations W.2
  have := hq U
  have := hq V
  have := hq (pathReplacement f)
  let m := Hom.points (pathReplacement.proj f)
  have hm : m ≫ V.proj = (pathReplacement f).proj := Hom.points_proj _
  have E : InfinityCat.IsEquivalence (Hom.points (fibreProduct.snd (𝟙 V) f)) :=
    isEquivalence_of_trivialFibration _ fun _ ↦ by
      exact InfinityCat.pathFibreProduct.trivialFibrations_snd_id f.hom V.property _
        (MorphismProperty.monomorphisms.infer_property _)
  obtain ⟨c, hc⟩ := (exists_isStronglyInitial_iff_of_isEquivalence E).2 ⟨x, hx⟩
  have hsc : animatedAlgebras.IsSmoothOverBase ((m ≫ V.proj).app _ c) := by
    obtain ⟨e⟩ := hx.nonempty_edge ((Hom.points (fibreProduct.snd (𝟙 V) f)).app _ c)
    have he := hx.isInvertibleEdge (E.isStronglyInitial_app hc) e
    have h := isSmoothOverBase_of_edge hs (e.map U.proj)
      (animatedAlgebras.isSmooth_of_isInvertibleEdge _ (he.map _))
    have h' : (Hom.points (fibreProduct.snd (𝟙 V) f)) ≫ U.proj = m ≫ V.proj :=
      (Hom.points_proj _).trans hm.symm
    exact (congrArg (fun φ : (pathReplacement f).points ⟶ animatedAlgebras k ↦
      animatedAlgebras.IsSmoothOverBase (φ.app _ c)) h').mp h
  obtain ⟨d, hd, hds⟩ := exists_smooth_pullback hw m (hm ▸ (pathReplacement f).2) hc
  obtain ⟨e⟩ := hc.nonempty_edge ((pullback.fst m (chartMap V w.pt)).app _ d)
  have hsd := isSmoothOverBase_of_edge hsc ((e.map m).map V.proj) (hds e)
  let i := Limits.pullbackSymmetry m (chartMap V w.pt)
  have hp : (chartBaseChange w f).hom = pullback.snd (chartMap V w.pt) m ≫ m ≫ V.proj :=
    Limits.pullback.condition_assoc _
  have hpl : leftFibrations (chartBaseChange w f).hom := by
    rw [hp, hm]
    exact MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
      (MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) _ _
        (altSlice.leftFibrations_forget _)) (pathReplacement f).2
  have hi : i.hom ≫ (chartBaseChange w f).hom = pullback.fst m _ ≫ m ≫ V.proj := by
    rw [hp]
    exact Limits.pullbackSymmetry_hom_comp_snd_assoc _ _ _
  exact exists_discretePoint_of_isSmoothOverBase hpl
    ((isStronglyInitial_app_iff_of_isIso i.hom d).2 hd)
    ((congrArg (fun φ : Limits.pullback m (chartMap V w.pt) ⟶ animatedAlgebras k ↦
      animatedAlgebras.IsSmoothOverBase (φ.app _ d)) hi).mpr hsd)

attribute [local instance] DivisionRing.toRatAlgebra in
/-- **The affines smooth over the product of a smooth affine with a smooth stack** are smooth. -/
theorem isSmoothOverBase_prod [CharZero k] {S Y : Prestack k} (hs : IsSmoothStack Y)
    {x : S.points _⦋0⦌} (hx : IsStronglyInitial x)
    (hxs : animatedAlgebras.IsSmoothOverBase (S.proj.app _ x)) {w : (Prestack.prod S Y).points _⦋0⦌}
    (hw : IsSmoothPoint (Prestack.prod S Y) w) :
    animatedAlgebras.IsSmoothOverBase ((Prestack.prod S Y).proj.app _ w) := by
  have := animatedAlgebras.quasicategory k
  have hY : leftFibrations Y.proj := Y.2
  have : Quasicategory Y.points := quasicategory_of_leftFibrations hY
  have hS : leftFibrations S.proj := S.2
  have hW : leftFibrations (Prestack.prod S Y).proj := (Prestack.prod S Y).2
  have : Quasicategory S.points := quasicategory_of_leftFibrations hS
  have : Quasicategory (Prestack.prod S Y).points := quasicategory_of_leftFibrations hW
  have : Quasicategory (Limits.pullback S.proj Y.proj) := quasicategory_of_leftFibrations hW
  obtain ⟨e, he⟩ := hxs
  have hSk : IsAffineMorphismWith (𝟙 _) {e | animatedAlgebras.IsSmooth e} S.proj :=
    isAffineMorphismWith_of_isSmooth (isEquivalence_toAnimated k)
      (MorphismProperty.id_mem leftHornInclusions.{u + 1}.rlp _) hS
      animatedAlgebras.isStronglyInitial_ofAlgebra hx e he
  have hsnd : IsAffineMorphismWith Y.proj {e | animatedAlgebras.IsSmooth e}
      (pullback.snd S.proj Y.proj) :=
    IsAffineMorphismWith.of_isPullback isSmooth_δ_one animatedAlgebras.isSmooth_of_isInvertibleEdge
      (MorphismProperty.id_mem leftHornInclusions.{u + 1}.rlp _) (Category.comp_id _) hSk
      (IsPullback.of_hasPullback S.proj Y.proj) hY
  have hwY : IsSmoothPoint Y ((pullback.snd S.proj Y.proj).app _ w) :=
    IsAffineMorphismWith.of_isStronglyInitial isSmooth_δ_one
      animatedAlgebras.isSmooth_of_isInvertibleEdge hY
      (IsAffineMorphismWith.comp isSmooth_δ_one animatedAlgebras.isSmooth_of_isInvertibleEdge hY hW
        rfl hw hsnd)
      (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
        (altSlice.leftFibrations_forget _)
        (MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) _ _ hS))
      (altSlice.leftFibrations_forget _) (HomInitial.isStronglyInitial_identity w)
      (HomInitial.isStronglyInitial_identity _) ((SSet.yonedaEquiv_const _).trans
        (congrArg ((pullback.snd S.proj Y.proj).app _) (SSet.yonedaEquiv_const w).symm))
  exact hs.isSmoothOverBase hwY

end SatakeTheory.CoarseFunctor
