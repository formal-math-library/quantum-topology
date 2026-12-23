import Canon.Lemmas.DerivedGeometry.BaseChange.StrictPullback
import Canon.Lemmas.InfinityCat.CompactObjects.EventuallyTrivial
import Canon.Lemmas.InfinityCat.HomotopyFromInitial
import Canon.Lemmas.InfinityCat.Proofs.UniversalAlongSquares
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AffineTimes
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.SingleLabel
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.Proofs.EvaluationAtPoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.RestrictionToTuples
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.Isomorphisms
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.PrestackProducts

/-!
# Families of local systems with a given value at a point

Let `o` be a local system on the one-point tuple `x`.  A family of local systems over an affine
scheme whose value at `x` is equivalent to that of `o` at the initial point is homotopic to one with
restriction to `x` equal to `o`, and the homotopy follows the given equivalence.

## Main results

* `SatakeTheory.CoarseFunctor.exists_rigidified`: the family and the homotopy.
-/

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Simplicial
open Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
open LanglandsSpectral SatakeTheory.Tori
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSeparated X.hom] {B : Prestack k} (hB : IsDerivedStack B.obj) {κ : Type u} [Unique κ]
  {S : Prestack k} {w : S.points _⦋0⦌} (hw : IsStronglyInitial w) (f₀ : S ⟶ localSystems X B)
  {x : point k ⟶ tuplesDeRham X κ} {o : point k ⟶ spreadPrestack X B κ}
  (ho : o ≫ spreadProj X B κ = x)

include hB hw ho

/-- A family of local systems moves to one with a given restriction to a point, along a homotopy
with a given class at the initial point. -/
theorem exists_rigidified {r : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌}
    (ε : Edge ((Hom.points (f₀ ≫ atPoint _ x ≫ restrictToTuple X B κ ≫
        entryValue X B default)).app _ w)
      ((Hom.points (toPoint S ≫ o ≫ entryValue X B default)).app _ w))
    (hε : B.proj.app _ ε.edge = (animatedAlgebras k : SSet.{u + 1}).σ 0 r) :
    ∃ (f : S ⟶ localSystems X B) (h : S.points ⊗ Δ[1] ⟶ (localSystems X B).points)
      (ε' : Edge ((Hom.points (f₀ ≫ atPoint _ x ≫ restrictToTuple X B κ ≫
          entryValue X B default)).app _ w)
        ((Hom.points (toPoint S ≫ o ≫ entryValue X B default)).app _ w)),
      f ≫ atPoint _ x ≫ restrictToTuple X B κ = toPoint S ≫ o ∧ ι₀ ≫ h = Hom.points f₀ ∧
      ι₁ ≫ h = Hom.points f ∧ h ≫ (localSystems X B).proj = fst _ _ ≫ S.proj ∧
      yonedaEquiv (lift (SSet.const w) (𝟙 Δ[1]) ≫ h ≫ Hom.points (atPoint _ x ≫
        restrictToTuple X B κ ≫ entryValue X B default)) = ε'.edge ∧
      HomotopyCategory.homMk ε'.toTruncated = HomotopyCategory.homMk ε.toTruncated := by
  have := animatedAlgebras.quasicategory k
  let v : spreadPrestack X B κ ⟶ B := entryValue X B default
  have hx : leftFibrations (Hom.points x) :=
    (isDiscreteLeftFibration_nerveElements _ _).leftFibrations_of_comp (Hom.points_proj x)
      (point k).property
  have hβ := strictPullback.isPullback_points (spreadProj X B κ) x hx
  let B₀ := strictPullback (spreadProj X B κ) x hx
  let β : B₀ ⟶ spreadPrestack X B κ := strictPullback.fst (spreadProj X B κ) x hx
  obtain ⟨ρ, hρ, sq⟩ := exists_evaluateAt hβ
  have hρl : leftFibrations (Hom.points ρ) := MorphismProperty.of_isPullback
    (P := leftHornInclusions.rlp) sq.flip (leftFibrations_restrictToTuple X κ B)
  obtain ⟨o₀, ho₀, -⟩ := exists_hom_of_isPullback hβ o (𝟙 _) (ho.trans (Category.id_comp _).symm)
  have hv : InfinityCat.IsEquivalence (Hom.points (β ≫ v)) := by
    have h := isPointwiseEquivalence_lift_baseChange
      (isPointwiseEquivalence_entryValue X hB (κ := κ)) hx hβ
    have := isIso_prodFst_point B
    have e : prod.lift (β ≫ v) (strictPullback.snd (spreadProj X B κ) x hx) ≫
      prod.fst B (point k) = β ≫ v := prod.lift_fst _ _
    rw [← e]
    exact isEquivalence_points_of_isPointwiseEquivalence
      (h.comp (isPointwiseEquivalence_of_isIso _))
  have e₀ : f₀ ≫ atPoint _ x ≫ restrictToTuple X B κ ≫ v = (f₀ ≫ ρ) ≫ β ≫ v :=
    (congrArg (f₀ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ v) hρ).trans
      (Category.assoc _ _ _)))).trans (Category.assoc _ _ _).symm
  have e₁ : toPoint S ≫ o ≫ v = (toPoint S ≫ o₀) ≫ β ≫ v :=
    (congrArg (toPoint S ≫ ·) ((congrArg (· ≫ v) ho₀.symm).trans (Category.assoc _ _ _))).trans
      (Category.assoc _ _ _).symm
  have e₀' := congrArg (fun g : S ⟶ B => (Hom.points g).app _ w) e₀
  have e₁' := congrArg (fun g : S ⟶ B => (Hom.points g).app _ w) e₁
  have := pointSlice.quasicategory_base B
  have := pointSlice.quasicategory_base B₀
  have hp := Hom.points_proj (β ≫ v)
  obtain ⟨e', he', hc⟩ := exists_edge_of_isEquivalence (g := Hom.points (β ≫ v)) (q := B.proj)
    (hp ▸ B₀.property) hv (a := (Hom.points (f₀ ≫ ρ)).app _ w)
    (a' := (Hom.points (toPoint S ≫ o₀)).app _ w) (ε.ofEq e₀' e₁') hε
  obtain ⟨H, h₀, h₁, hH, hHe⟩ := exists_homotopy_extending B₀.property hw
    (f := Hom.points (f₀ ≫ ρ)) (a := Hom.points (toPoint S ≫ o₀))
    ((Hom.points_proj _).trans (Hom.points_proj _).symm) e'
    ((congrArg (fun m => m.app _ e'.edge) hp.symm).trans he')
  obtain ⟨h, hh, hh₀⟩ := hρl.exists_homotopy_lift₀ H (Hom.points f₀) h₀.symm
  have hρp : Hom.points ρ ≫ B₀.proj = (localSystems X B).proj := Hom.points_proj ρ
  have hh' : h ≫ (localSystems X B).proj = fst _ _ ≫ S.proj := by
    rw [← hρp, ← Category.assoc, hh, hH, Hom.points_proj]
  let f : S ⟶ localSystems X B := ObjectProperty.homMk (Over.homMk (ι₁ ≫ h) (by
    refine (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hh').trans ?_)
    exact (ι₁_fst_assoc _ _)))
  have hf : f ≫ ρ = toPoint S ≫ o₀ := ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    ((Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hh).trans h₁)))
  refine ⟨f, h, (e'.map (Hom.points (β ≫ v))).ofEq e₀'.symm e₁'.symm, ?_, hh₀, rfl, hh', ?_, ?_⟩
  · refine (congrArg (f ≫ ·) hρ).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ β) hf).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ho₀))))
  · have e₂ : h ≫ Hom.points (atPoint _ x ≫ restrictToTuple X B κ ≫ v) =
        H ≫ Hom.points (β ≫ v) :=
      (congrArg (h ≫ ·) (congrArg Hom.points ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ v) hρ).trans (Category.assoc _ _ _))))).trans
        ((Category.assoc h (Hom.points ρ) (Hom.points (β ≫ v))).symm.trans (congrArg (· ≫ _) hh))
    refine (congrArg (fun m => yonedaEquiv (lift (SSet.const w) (𝟙 Δ[1]) ≫ m)) e₂).trans ?_
    rw [← Category.assoc, SSet.yonedaEquiv_comp, hHe]
    rfl
  · exact homMk_ofEq_congr e₀'.symm e₁'.symm hc

end SatakeTheory.CoarseFunctor
