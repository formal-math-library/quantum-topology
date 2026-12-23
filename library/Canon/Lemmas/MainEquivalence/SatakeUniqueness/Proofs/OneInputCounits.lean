import Canon.Lemmas.MainEquivalence.SatakeUniqueness.Proofs.IndependentCounits
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.SectionPush
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.TransportSquares

/-!
# Counits along a section pull back along operations with one Hecke input

Let a section over the tuples of the spaces on which representations live be given.  If at most one
Hecke input goes to an output of an operator, then counits along the section at the inputs pull back
to a tuple of counits on the points over the output.  For the representations over the output are
those over the Hecke input at the tuples of the output, and those over base colours are the tuples.

## Main results

* `SatakeTheory.MainEquivalence.isIso_section`: a section over base colours.
* `SatakeTheory.MainEquivalence.pullsCounits_of_heckeInput`: counits pull back.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Simplicial SSet DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement CartesianMonoidalCategory LanglandsSpectral
open Limits (pullback.snd pullback.condition)
open SatakeTheory.LocalHecke (colourIdentity)

noncomputable section

namespace SatakeTheory.MainEquivalence

section

variable {k : Type u} [Field k] {T T' V V' Q D : Prestack k} {s : T ⟶ V} {t : T ⟶ T'} {v : V ⟶ V'}
  {r : V ⟶ T} {r' : V' ⟶ T'} {l : T' ⟶ Q} {p : Q ⟶ V'}

/-- **Base change of a section.**  If `V` is the pullback of `V'` to `T`, then the pullback of `T'`
along `V ⟶ V'` is `T`. -/
theorem isPointwiseEquivalence_pullback_section (hr' : leftFibrations (Hom.points r'))
    (hl : IsPointwiseEquivalence l) (hp : leftFibrations (Hom.points p)) (hlp : l ≫ p ≫ r' = 𝟙 T')
    {d : D ⟶ T} {m : D ⟶ V'} {c : V ⟶ D}
    (sq : IsPullback (Hom.points d) (Hom.points m) (Hom.points t) (Hom.points r'))
    (hc : IsPointwiseEquivalence c) (hcd : c ≫ d = r) (hcm : c ≫ m = v) {U : Prestack k} {a : U ⟶ V}
    {e : U ⟶ Q} (sq' : IsPullback (Hom.points a) (Hom.points e) (Hom.points v) (Hom.points p)) :
    IsPointwiseEquivalence (a ≫ r) := by
  subst hcd hcm
  let E := strictPullback m p hp
  let a₁ : E ⟶ D := strictPullback.fst _ _ _
  let e₁ : E ⟶ Q := strictPullback.snd _ _ _
  have sq₁ : IsPullback (Hom.points a₁) (Hom.points e₁) (Hom.points m) (Hom.points p) :=
    strictPullback.isPullback_points _ _ _
  obtain ⟨φ, hφ, hφ'⟩ := exists_hom_of_isPullback sq₁ (a ≫ c) e ((Category.assoc _ _ _).trans
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq'.w)))
  have sq₂ : IsPullback (Hom.points φ ≫ Hom.points e₁) (Hom.points a) (Hom.points p)
      (Hom.points c ≫ Hom.points m) := by
    rw [show Hom.points φ ≫ Hom.points e₁ = Hom.points e from congrArg Hom.points hφ']
    exact sq'.flip
  have h₁ : IsPointwiseEquivalence φ := isPointwiseEquivalence_baseChange hc (a := a) (b := a₁)
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq₁.flip hp)
    (IsPullback.of_right sq₂ (congrArg Hom.points hφ) sq₁.flip).flip
  have hpr : IsPointwiseEquivalence (p ≫ r') := hl.of_comp_left (by
    rw [hlp]
    exact isPointwiseEquivalence_id _)
  have h₂ : IsPointwiseEquivalence (a₁ ≫ d) := isPointwiseEquivalence_of_rlp
    (MorphismProperty.of_isPullback (sq₁.paste_horiz sq).flip
      (hpr.rlp_monomorphisms (leftHornInclusions.rlp.comp_mem _ _ hp hr')))
  rw [← Category.assoc, ← hφ, Category.assoc]
  exact h₁.comp h₂

end

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

/-- Over base colours representations are tuples. -/
theorem mono_representationTuple {ρ : FactorisationOperation.{u + 1}}
    (hρ : (FactorisationOperation.colour ρ).isHecke = false) :
    Mono (Hom.points (representationTuple X W ρ)) := by
  have sq := isPullback_operationPointsMap (g := (representationPoints X W).hom)
    (ω := operationTuples.toOperation X) rfl ρ
  refine ⟨fun {K} f g h => sq.hom_ext ?_ h⟩
  let b := (f ≫ Hom.points (representationTuple X W ρ)) ≫ pullback.snd _ _
  have hb : ∀ f' : K ⟶ _, f' ≫ Hom.points (representationTuple X W ρ) =
      f ≫ Hom.points (representationTuple X W ρ) →
        (f' ≫ pullback.snd _ _) ≫ (representationPoints X W).hom = b := fun f' hf' =>
    (Category.assoc _ _ _).trans ((congrArg (f' ≫ ·) sq.w).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.snd _ _) hf')))
  refine congrArg CommaMorphism.left (eq_of_noSupport (b := b) (fun e t z h₀ h₁ => ?_)
    (Over.homMk (f ≫ pullback.snd _ _) (hb f rfl))
    (Over.homMk (g ≫ pullback.snd _ _) (hb g h.symm)))
  refine not_incidence_of_base X e z ?_ h₁
  rw [h₀]
  have h' : b ≫ operationTuples.toOperation X = SSet.const (nerveEquiv.symm ρ) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition.symm).trans
      ((congrArg (_ ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _)))
  exact (congrArg (fun c : ComposableArrows FactorisationOperation.{u + 1} 0 =>
    (FactorisationOperation.colour (c.obj 0)).isHecke)
      (ConcreteCategory.congr_hom (NatTrans.congr_app h' (op ⦋0⦌)) t)).trans hρ

section

variable {s : Over.mk (𝟙 (operationTuples X).left) ⟶ representationPoints X W}
  {hω : s.left ≫ representationPoints.toOperation X W = operationTuples.toOperation X}
  {ha : s.left ≫ representationPoints.toAlgebras X W = operationTuples.toAlgebras X}

/-- A section over base colours is invertible. -/
theorem isIso_section {ρ : FactorisationOperation.{u + 1}}
    (hρ : (FactorisationOperation.colour ρ).isHecke = false) :
    IsIso (operationPrestackMap hω ha (leftFibrations_representationPoints X W)
      (leftFibrations_lift_operationTuples X) ρ) := by
  have := mono_representationTuple (X := X) (W := W) hρ
  have h := section_representationTuple (hω := hω) (ha := ha) ρ
  refine ⟨representationTuple X W ρ, h, ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    ((cancel_mono (Hom.points (representationTuple X W ρ))).1 ?_))⟩
  exact congrArg Hom.points ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm)))

end

variable [CharZero k] [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] {H : Type u}
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] {η : classifyingPoints k H ⟶ W.obj}
  (hη : IsClassifyingStack k H η)
  {s : Over.mk (𝟙 (operationTuples X).left) ⟶ representationPoints X W}
  {hω : s.left ≫ representationPoints.toOperation X W = operationTuples.toOperation X}
  {ha : s.left ≫ representationPoints.toAlgebras X W = operationTuples.toAlgebras X}
  {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z} {c : Fin Z.index.card}
  {M : OutputMaps (π := FactorisationOperad.toFinPtd.{u + 1})
    (leftFibrations_representationPoints X W) f c}
  (N : LiftedMaps (leftFibrations_representationPoints X W) (leftFibrations_lift_operationTuples X)
    hω ha M)

include hη in
/-- **Counits along a section pull back** to a tuple of counits along operations with at most one
Hecke input. -/
theorem pullsCounits_of_heckeInput (hf : ∀ a b, f.index a = some c → f.index b = some c →
    (Y.colour a).isHecke = true → (Y.colour b).isHecke = true → a = b) : N.PullsCounits := by
  let S := fun ρ => operationPrestackMap hω ha (leftFibrations_representationPoints X W)
    (leftFibrations_lift_operationTuples X) ρ
  have hS : ∀ ρ, S ρ ≫ representationTuple X W ρ = 𝟙 _ := section_representationTuple
  have hM : ∀ i, f.index (M.input i) = some c := fun i => (M.mem_range _).2 ⟨i, rfl⟩
  constructor
  · intro x y θ hθ
    have hθi : ∀ i, (Y.colour (M.input i)).isHecke = false →
        IsIso (pulledArrow (N.toInput_comp i) (θ i)) := fun i hi => by
      have := isIso_section (hω := hω) (ha := ha) (ρ := colourIdentity Y (M.input i)) hi
      have := Tori.isEquivalence_colourPullback
        (isPointwiseEquivalence_of_isIso (S (colourIdentity Y (M.input i))))
      have := isIso_of_isCounit (F := colourPullback (S (colourIdentity Y (M.input i)))) (hθ i)
      exact isIso_pulledArrow (N.toInput_comp i) this
    by_cases h : ∃ i, (Y.colour (M.input i)).isHecke = true
    · obtain ⟨i₀, hi₀⟩ := h
      have hi : ∀ i, i ≠ i₀ → IsIso (pulledArrow (N.toInput_comp i) (θ i)) := fun i hi =>
        hθi i (Bool.eq_false_iff.2 fun h =>
          hi (M.strictMono.injective (hf _ _ (hM i) (hM i₀) h hi₀)))
      have hrel : IsRelabelling
          (toInputPosition (π := FactorisationOperad.toFinPtd.{u + 1}) (f := f) (hM i₀)) := by
        refine ⟨fun j => ?_, fun _ => hi₀⟩
        obtain ⟨a, ha, l, hak, hl⟩ := f.exists_eq_label c (f.hecke_of_meets (hM i₀) hi₀) j
        obtain rfl := hf _ _ ha (hM i₀) hak hi₀
        exact ⟨l, hl⟩
      have hr := leftFibrations_operationPrestackMap (g := (representationPoints X W).hom) rfl rfl
        (leftFibrations_lift_operationTuples X) (leftFibrations_representationPoints X W)
          (leftFibrations_representationPoints_hom X W) (colourIdentity Y (M.input i₀))
      obtain ⟨Q, l, p, hl, hp, hpa, hlp⟩ := exists_affine_factor hr
        (hasAffineDiagonal_representationTuple hη (colourIdentity Y (M.input i₀))) (hS _)
      obtain ⟨D, d, m, c', sq, hc, hcd, hcm⟩ := exists_isPullback_representationTuple
        (M.isOperationMap_toInput i₀) hrel (N.isOperationMap_toInput i₀)
      have sq' : IsPullback (Hom.points (strictPullback.fst (M.toInput i₀) p hp))
          (Hom.points (strictPullback.snd (M.toInput i₀) p hp)) (Hom.points (M.toInput i₀))
          (Hom.points p) := strictPullback.isPullback_points _ _ _
      have h₁ := isPointwiseEquivalence_pullback_section hr hl hp
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hlp).trans (hS _))) sq hc hcd hcm sq'
      obtain ⟨K⟩ := nonempty_pulledCounit_of_factor (hθ i₀) (N.toInput_comp i₀) (u := 𝟙 _)
        (v := M.toInput i₀) (Category.comp_id _) hl (b := 𝟙 Q) (p := p)
          IsPullback.of_id_fst hlp
      have h₂ : IsPointwiseEquivalence (S ⟨Y, Z, f, c⟩ ≫ representationTuple X W ⟨Y, Z, f, c⟩) := by
        rw [hS]
        exact isPointwiseEquivalence_id _
      exact K.areCounits hi hp hpa sq' h₁ h₂
    · have hc : (Z.colour c).isHecke = false := Bool.eq_false_iff.2 fun h' => by
        obtain ⟨a, ha, -, hak, -⟩ := f.exists_eq_label c h' 0
        obtain ⟨i, rfl⟩ := (M.mem_range a).1 ha
        exact h ⟨i, hak⟩
      have := isIso_section (hω := hω) (ha := ha) (ρ := ⟨Y, Z, f, c⟩) hc
      have := Tori.isEquivalence_colourPullback (isPointwiseEquivalence_of_isIso (S ⟨Y, Z, f, c⟩))
      exact areCounits_of_isIso _ fun i => hθi i (Bool.eq_false_iff.2 fun h' => h ⟨i, h'⟩)
  · intro x y θ hθ
    have : IsIso N.toOutput :=
      isIso_of_isOperationMap (keepsLabelsAt_id Z _) N.isOperationMap_toOutput
    exact isCounit_pulledArrow N.toOutput_comp (isPointwiseEquivalence_of_isOperationMap
      M.isOperationMap_toOutput (keepsLabelsAt_id Z _))
        (isPointwiseEquivalence_of_isIso N.toOutput) hθ

end SatakeTheory.MainEquivalence

end
