import Canon.LanglandsStatement.SatakeFunctor.BaseColours
import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.ValueTransport
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.PrestackMaps
import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.TransportPush
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.ProductEquivalences
import Canon.Lemmas.SatakeTheory.Unique.RepresentationStrata.Proofs.LabelledRepresentations

/-!
# Squares of transported representations

Representations over tuples of points move along maps of operations, over the tuples.  If the part
sees all labels of the whole, then they are the pullback of those over the part to the tuples of the
whole.  So they move by an equivalence when the labels correspond.

## Main results

* `SatakeTheory.IsOperationMap.exists_isPullback`: transport of points is a base change.
* `SatakeTheory.exists_isPullback_representationTuple`: transport of representations.
* `SatakeTheory.isPointwiseEquivalence_of_isOperationMap`: transport along maps that keep the labels.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory InfinityCat SSet DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement CartesianMonoidalCategory LanglandsSpectral
open Limits (pullback pullback.fst pullback.snd pullback.lift pullback.condition)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {ρ σ : FactorisationOperation.{u + 1}} {f : ρ ⟶ σ}

section Discrete

variable {V M : SSet.{u + 1}} {ω : V ⟶ nerve FactorisationOperation.{u + 1}}
  {a : V ⟶ animatedAlgebras k} {ω' : M ⟶ nerve FactorisationOperation.{u + 1}}
  {a' : M ⟶ animatedAlgebras k} {g : M ⟶ V} (hω : g ≫ ω = ω') (ha : g ≫ a = a')
  {hV : leftFibrations (lift ω a)} {hM : leftFibrations (lift ω' a')}
  {h : operationPrestack ω' a' hM ρ ⟶ operationPrestack ω' a' hM σ}
  {t : operationPrestack ω a hV ρ ⟶ operationPrestack ω a hV σ}

include ha in
/-- Paths of transport lie over those in a discrete space beneath. -/
theorem comp_eq_whiskerRight_comp (hd : IsDiscreteLeftFibration (lift ω a))
    {L' : operationPoints ω' ρ ⊗ (Δ[1] : SSet.{u + 1}) ⟶ M}
    (hL' : L' ≫ ω' = snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)
    (hLa' : L' ≫ a' = fst _ _ ≫ operationPoints.base ω' a' ρ) (h₀' : ι₀ ≫ L' = pullback.snd _ _)
    {L : operationPoints ω ρ ⊗ (Δ[1] : SSet.{u + 1}) ⟶ V}
    (hL : L ≫ ω = snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)
    (hLa : L ≫ a = fst _ _ ≫ operationPoints.base ω a ρ) (h₀ : ι₀ ≫ L = pullback.snd _ _) :
    L' ≫ g = operationPointsMap hω ρ ▷ Δ[1] ≫ L := by
  subst hω ha
  refine cylinder_ext_of_start hd (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_
  · simp only [Category.assoc, lift_fst, hL', hL, whiskerRight_snd_assoc]
  · simp only [Category.assoc, lift_snd, hLa', hLa, whiskerRight_fst_assoc]
    exact congrArg (fst _ _ ≫ ·) (operationPointsMap_base rfl rfl ρ).symm
  · rw [ι₀_comp_assoc, h₀, ← Category.assoc, h₀']
    exact (operationPointsMap_snd rfl ρ).symm

/-- **Transport of points** is transport of the points of a discrete space beneath. -/
theorem IsOperationMap.comp_eq_of_isDiscrete (hh : IsOperationMap hM f h)
    (ht : IsOperationMap hV f t) (hd : IsDiscreteLeftFibration (lift ω a)) :
    h ≫ operationPrestackMap hω ha hV hM σ = operationPrestackMap hω ha hV hM ρ ≫ t := by
  obtain ⟨L', hL', hLa', h₀', h₁'⟩ := hh
  obtain ⟨L, hL, hLa, h₀, h₁⟩ := ht
  have key := comp_eq_whiskerRight_comp hω ha hd hL' hLa' h₀' hL hLa h₀
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_))
  refine (Category.assoc _ _ _).trans ((congrArg (Hom.points h ≫ ·)
    (operationPointsMap_snd hω σ)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ g) h₁'.symm).trans ?_)))
  refine (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) key).trans ?_)
  rw [ι₁_comp_assoc, h₁]
  exact (Category.assoc _ _ _).symm

/-- **Transport of points is a base change** of that of a discrete space beneath if the fibres move
by equivalences. -/
theorem IsOperationMap.exists_isPullback (hg : leftFibrations g) (hh : IsOperationMap hM f h)
    (ht : IsOperationMap hV f t) (hd : IsDiscreteLeftFibration (lift ω a))
    (hf : ∀ L : operationPoints ω ρ ⊗ (Δ[1] : SSet.{u + 1}) ⟶ V,
      L ≫ ω = snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge →
        L ≫ a = fst _ _ ≫ operationPoints.base ω a ρ → TransportsFibres g L) :
    ∃ (D : Prestack k) (d : D ⟶ _) (m : D ⟶ _) (c : _ ⟶ D),
      IsPullback (Hom.points d) (Hom.points m) (Hom.points t)
        (Hom.points (operationPrestackMap hω ha hV hM σ)) ∧ IsPointwiseEquivalence c ∧
          c ≫ d = operationPrestackMap hω ha hV hM ρ ∧ c ≫ m = h := by
  have w := congrArg Hom.points (hh.comp_eq_of_isDiscrete hω ha ht hd)
  obtain ⟨L', hL', hLa', h₀', h₁'⟩ := hh
  obtain ⟨L, hL, hLa, h₀, h₁⟩ := ht
  have key := comp_eq_whiskerRight_comp hω ha hd hL' hLa' h₀' hL hLa h₀
  have hp := fun τ => isPullback_operationPointsMap hω τ
  have hv := leftFibrations_operationPrestackMap hω ha hV hM hg
  have sq := IsPullback.of_hasPullback (Hom.points t) (operationPointsMap hω σ)
  exact exists_pullback_of_fibres (hv σ) (hv ρ) sq (c := pullback.lift _ _ w.symm)
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) (hf L hL hLa (h₀ ▸ hp ρ)
      (h₁ ▸ sq.flip.paste_horiz (hp σ)) h₀' key ((pullback.lift_snd_assoc _ _ _ _).trans h₁'.symm)
        (pullback.lift_fst _ _ _))

end Discrete

variable {X : Over (Spec (CommRingCat.of k))}

/-- The tuples of points are discrete over the operations and the algebras. -/
theorem isDiscreteLeftFibration_lift_operationTuples : IsDiscreteLeftFibration
    (lift ((operationTuples X).hom ≫ fst _ _) (operationTuples.toAlgebras X)) := by
  have h : lift ((operationTuples X).hom ≫ fst _ _) (operationTuples.toAlgebras X) =
      (operationTuples X).hom :=
    CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (lift_snd _ _)
  exact h ▸ isDiscreteLeftFibration_operationTuples X

/-- Transport of tuples along a map that keeps the labels is invertible. -/
theorem isIso_of_isOperationMap (hf : KeepsLabelsAt f.post f.map_root)
    {t : tuplePrestack X ρ ⟶ tuplePrestack X σ}
    (ht : IsOperationMap (leftFibrations_lift_operationTuples X) f t) : IsIso t := by
  obtain ⟨h, L, hi, hL, hLa, h₀, h₁⟩ := exists_tupleTransport (X := X) hf.bijective_map
  obtain ⟨L', hL', hLa', h₀', h₁'⟩ := ht
  obtain rfl : L' = L := cylinder_ext_of_start (isDiscreteLeftFibration_operationTuples X)
    (CartesianMonoidalCategory.hom_ext _ _ (by simp only [Category.assoc]; exact hL'.trans hL.symm)
      (by simp only [Category.assoc]; exact hLa'.trans hLa.symm)) (h₀'.trans h₀.symm)
  have e : Hom.points t = h := pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (h₁'.symm.trans h₁)
  have : IsIso (Hom.points t) := e ▸ hi
  let i : tuplePrestack X ρ ≅ tuplePrestack X σ :=
    ObjectProperty.isoMk _ (Over.isoMk (asIso (Hom.points t)) (Hom.points_proj t))
  exact (show t = i.hom from ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl)) ▸ i.isIso_hom

/-- A section lies over the tuples. -/
theorem section_representationTuple {W : Prestack k}
    {s : Over.mk (𝟙 (operationTuples X).left) ⟶ representationPoints X W}
    {hω : s.left ≫ representationPoints.toOperation X W = operationTuples.toOperation X}
    {ha : s.left ≫ representationPoints.toAlgebras X W = operationTuples.toAlgebras X}
    (ρ : FactorisationOperation.{u + 1}) :
    operationPrestackMap hω ha (leftFibrations_representationPoints X W)
      (leftFibrations_lift_operationTuples X) ρ ≫ representationTuple X W ρ = 𝟙 _ :=
  (operationPrestackMap_comp (h := 𝟙 _) rfl rfl hω ha _ _ _ ρ (Over.w s)
    (Category.id_comp _) (Category.id_comp _)).trans (operationPrestackMap_id _ ρ rfl _ _)

variable {W : Prestack k} {h : operationPrestack _ _ (leftFibrations_representationPoints X W) ρ ⟶
    operationPrestack _ _ (leftFibrations_representationPoints X W) σ}
  (hh : IsOperationMap (leftFibrations_representationPoints X W) f h)

include hh

/-- **Transport of representations** is a base change of transport of tuples if the part sees all
labels. -/
theorem exists_isPullback_representationTuple (hf : IsRelabelling f)
    {t : tuplePrestack X ρ ⟶ tuplePrestack X σ}
    (ht : IsOperationMap (leftFibrations_lift_operationTuples X) f t) :
    ∃ (D : Prestack k) (d : D ⟶ tuplePrestack X ρ) (m : D ⟶ _) (c : _ ⟶ D),
      IsPullback (Hom.points d) (Hom.points m) (Hom.points t)
        (Hom.points (representationTuple X W σ)) ∧ IsPointwiseEquivalence c ∧
          c ≫ d = representationTuple X W ρ ∧ c ≫ m = h := by
  have hg := leftFibrations_representationPoints_hom X W
  exact hh.exists_isPullback rfl rfl hg ht isDiscreteLeftFibration_lift_operationTuples
    fun t hω ha _ _ _ _ _ _ h₀ h₁ _ hJ₀ hJ _ hc hcd y => LiftsBack.isWeakEquivalence_fibre hg h₀ h₁
      hJ₀ hJ hc hcd (liftsBack_representationPoints W hf hω ha y)

/-- **Transport along a map that keeps the labels** is an equivalence. -/
theorem isPointwiseEquivalence_of_isOperationMap (hf : KeepsLabelsAt f.post f.map_root) :
    IsPointwiseEquivalence h := by
  obtain ⟨t, ht⟩ := exists_operationPrestackMap (leftFibrations_lift_operationTuples X) f
  have := isIso_of_isOperationMap hf ht
  obtain ⟨D, d, m, c, sq, hc, -, rfl⟩ :=
    exists_isPullback_representationTuple hh hf.isRelabelling ht
  have : IsIso (Hom.points t) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map t))
  have : IsIso (Hom.points m) := sq.isIso_snd_of_isIso
  exact hc.comp (isPointwiseEquivalence_of_rlp (MorphismProperty.rlp_of_isIso _ _))

end SatakeTheory

end
