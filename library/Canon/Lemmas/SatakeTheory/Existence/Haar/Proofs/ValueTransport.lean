import Canon.Lemmas.LanglandsStatement.RankOne.PoincareHomotopy
import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.SeparatePoints

/-!
# Values of transported points

Along a map of operations the points of the spectral space keep their values at the labels of the
end, and a map to an operation without labels of Hecke kind keeps the tuples.

## Main results

* `SatakeTheory.pullbackClass_spectralValue`: pullbacks of the values of transported points.
* `SatakeTheory.exists_pullbackClass_spectralTuple`: pullbacks from the tuples.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Simplicial MonoidalCategory InfinityCat SSet
  DerivedGeometry DerivedGeometry.Prestack LanglandsStatement ClassicalLanglands
  CartesianMonoidalCategory LanglandsSpectral
open Limits (pullback pullback.fst pullback.snd pullback.lift pullback.condition)

noncomputable section

namespace SatakeTheory

/-- Families of paths in a discrete left fibration are known from their starts. -/
theorem cylinder_ext_of_start {K Y S : SSet.{u}} {p : Y ⟶ S} (hp : IsDiscreteLeftFibration p)
    {H H' : K ⊗ Δ[1] ⟶ Y} (h : H ≫ p = H' ≫ p) (h₀ : ι₀ ≫ H = ι₀ ≫ H') : H = H' := by
  have key : ∀ x, (homotopyEdge H x).edge = (homotopyEdge H' x).edge := fun x => by
    refine hp.eq_of_app_eq (ConcreteCategory.congr_hom (NatTrans.congr_app h _) _) ?_
    rw [vertexOf_zero_one, vertexOf_zero_one, (homotopyEdge H x).src_eq, h₀,
      (homotopyEdge H' x).src_eq]
  refine hp.hom_ext h fun v => ?_
  obtain hv | hv := prod_stdSimplex_one_vertex v
  · rw [hv]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ _) _
  · rw [hv]
    exact (homotopyEdge H v.1).tgt_eq.symm.trans ((congrArg _ (key v.1)).trans
      (homotopyEdge H' v.1).tgt_eq)

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {ρ σ : FactorisationOperation.{u + 1}} {f : ρ ⟶ σ}
  {h : spectralPrestack X W ρ ⟶ spectralPrestack X W σ}
  (hh : IsPointTransport (leftFibrations_lift_spectralSpace X W) f h)
include hh

/-- **Values of transported points**: pullbacks of sheaves along them agree. -/
theorem pullbackClass_spectralValue (j : labelPresheaf.{u}.obj (op σ)) (c : SheafClasses W) :
    pullbackClass h (pullbackClass (spectralValue X W j) c) =
      pullbackClass (spectralValue X W (labelPresheaf.map f.op j)) c := by
  obtain ⟨L, hL, hLa, h₀, h₁⟩ := hh
  let e : PresheafElements.mk (P := labelPresheaf.{u}) ρ (labelPresheaf.map f.op j) ⟶
    PresheafElements.mk σ j := ⟨f, rfl⟩
  let y : operationPoints (spectralSpace.toOperation X W) ρ ⊗ (Δ[1] : SSet.{u + 1}) ⟶
    nerve (PresheafElements labelPresheaf) :=
      snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk e).edge
  have he : SSet.yonedaEquiv.symm (nerve.edgeMk e).edge ≫ nerveMap (PresheafElements.proj _) =
      SSet.yonedaEquiv.symm (nerve.edgeMk f).edge :=
    (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm
      (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm))
  have hy : L ≫ spectralSpace.toOperation X W = y ≫ nerveMap (PresheafElements.proj _) :=
    hL.trans ((congrArg (snd _ _ ≫ ·) he).symm.trans (Category.assoc _ _ _).symm)
  obtain ⟨x, rfl⟩ := exists_sheafClass_eq c
  rw [pullbackClass_pullbackClass, pullbackClass_sheafClass, pullbackClass_sheafClass,
    sheafClass_eq_iff]
  refine (nonempty_iso_underlyingPullback_of_homotopy
    (f := spectralValue X W (labelPresheaf.map f.op j)) (g := h ≫ spectralValue X W j)
      (labelValue L y hy)
      ((labelValue_proj _ _ _).trans hLa) ?_ ?_ x).map Iso.symm
  · exact comp_labelValue _ _ hy _ h₀
      ((ι₀_snd_yonedaEquiv_symm _).trans (congrArg SSet.const (nerve.edgeMk e).src_eq))
        (snd_toOperation.trans (constLabel_proj _ _).symm)
  · exact (comp_labelValue _ _ hy _ h₁ ((ι₁_snd_yonedaEquiv_symm _).trans
      (congrArg SSet.const (nerve.edgeMk e).tgt_eq)) _).trans
        (comp_spectralValue (Prestack.Hom.points h) j).symm

omit [CharZero k] in
/-- Transport of points is transport of their tuples. -/
theorem points_comp_operationPointsMap
    {θ : operationPoints ((operationTuples X).hom ≫ fst _ _) ρ ⟶
      operationPoints ((operationTuples X).hom ≫ fst _ _) σ}
    {L : operationPoints ((operationTuples X).hom ≫ fst _ _) ρ ⊗ (Δ[1] : SSet.{u + 1}) ⟶
      (operationTuples X).left}
    (hL : L ≫ (operationTuples X).hom ≫ fst _ _ =
      snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)
    (hLa : L ≫ operationTuples.toAlgebras X =
      fst _ _ ≫ pullback.snd _ _ ≫ operationTuples.toAlgebras X)
    (h₀ : ι₀ ≫ L = pullback.snd _ _) (h₁ : ι₁ ≫ L = θ ≫ pullback.snd _ _) :
    Prestack.Hom.points h ≫ operationPointsMap (g := (spectralSpace X W).hom) rfl σ =
      operationPointsMap (g := (spectralSpace X W).hom) rfl ρ ≫ θ := by
  obtain ⟨L', hL', hLa', h₀', h₁'⟩ := hh
  let q := fun τ => operationPointsMap (g := (spectralSpace X W).hom)
    (ω := (operationTuples X).hom ≫ fst _ _) (ω' := spectralSpace.toOperation X W) rfl τ
  have hq : ∀ τ, q τ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ (spectralSpace X W).hom := fun τ =>
    operationPointsMap_snd rfl τ
  have key : L' ≫ (spectralSpace X W).hom = q ρ ▷ Δ[1] ≫ L := by
    refine cylinder_ext_of_start (isDiscreteLeftFibration_operationTuples X)
      (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_
    · refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (hL'.trans ?_))
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm
      exact (whiskerRight_snd_assoc _ _ _).symm.trans (congrArg (q ρ ▷ Δ[1] ≫ ·) hL).symm
    · refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (hLa'.trans ?_))
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm
      refine Eq.trans ?_ (congrArg (q ρ ▷ Δ[1] ≫ ·) hLa).symm
      refine Eq.trans ?_ (whiskerRight_fst_assoc _ _ _).symm
      exact congrArg (fst _ _ ≫ ·) (operationPointsMap_base (β := operationTuples.toAlgebras X)
        (β' := spectralSpace.toAlgebras X W) rfl rfl ρ).symm
    · exact (congrArg (· ≫ (spectralSpace X W).hom) h₀').trans ((hq ρ).symm.trans
        (congrArg (q ρ ≫ ·) h₀).symm)
  refine pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  refine (Category.assoc _ _ _).trans ((congrArg (Prestack.Hom.points h ≫ ·) (hq σ)).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (spectralSpace X W).hom) h₁').symm.trans ?_)))
  exact (congrArg (ι₁ ≫ ·) key).trans ((congrArg (q ρ ≫ ·) h₁).trans (Category.assoc _ _ _).symm)

omit [CharZero k] in
/-- Prestacks of tuples over operations with the same labels. -/
theorem exists_tuplePrestack_iso (hf : ∀ A : CommAlgCat.{u} k,
    Function.Bijective ((operationTupleFunctor X).map
      ((f, 𝟙 A) : ((ρ, A) : OperationWithAlgebra k) ⟶ (σ, A)))) :
    ∃ θ : tuplePrestack X ρ ≅ tuplePrestack X σ,
      h ≫ spectralTuple X W σ = spectralTuple X W ρ ≫ θ.hom := by
  obtain ⟨t, L, ht, hL, hLa, h₀, h₁⟩ := exists_tupleTransport hf
  let i := asIso t
  have w : t ≫ pullback.snd _ _ ≫ operationTuples.toAlgebras X =
      pullback.snd _ _ ≫ operationTuples.toAlgebras X :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ operationTuples.toAlgebras X) h₁).symm.trans
      ((Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hLa).trans (ι₁_fst_assoc _ _))))
  exact ⟨ObjectProperty.isoMk _ (Over.isoMk i w), ObjectProperty.hom_ext _
    (Over.OverMorphism.ext (points_comp_operationPointsMap hh hL hLa h₀ h₁))⟩

/-- **Pullbacks from the tuples**, over operations with the same labels. -/
theorem exists_pullbackClass_spectralTuple (hf : ∀ A : CommAlgCat.{u} k,
    Function.Bijective ((operationTupleFunctor X).map
      ((f, 𝟙 A) : ((ρ, A) : OperationWithAlgebra k) ⟶ (σ, A))))
    (d : SheafClasses (tuplePrestack X ρ)) :
    ∃ d', pullbackClass h d' = pullbackClass (spectralTuple X W ρ) d := by
  obtain ⟨θ, hθ⟩ := exists_tuplePrestack_iso hh hf
  refine ⟨pullbackClass (spectralTuple X W σ) (pullbackClass θ.inv d), ?_⟩
  rw [pullbackClass_pullbackClass, hθ, pullbackClass_pullbackClass, Category.assoc, θ.hom_inv_id,
    Category.comp_id]

end SatakeTheory
