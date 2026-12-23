/-
Ends which are carried along the sections of copies.
-/
import Canon.Lemmas.MonopoleFloer.Copies.SectionLegs
import Canon.Lemmas.MonopoleFloer.Levels.CopiedEnds
import Canon.Lemmas.MonopoleFloer.Levels.LimitFields
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CarriedSquares

/-!
# Ends along copies

The isometries of copies carry the limit of a pair to the limits of its copies. So they also carry
an end which starts there, while the one-forms are turned.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_carriesEnds_sectionIso`: **the ends.**
-/

open ContinuousLinearMap (adjoint)
open Manifold MonopoleFloer FurtherProofs.InstantonKnot SeibergWitten SeibergWitten.VortexSurface
open Set UniformSpace
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

/-- The equations at limits which are fields of linear maps. -/
private theorem takesOperator_fieldTerm {D D' : SliceDatum} {a : D.Slice → Fin 3 → ℝ}
    {a' : D'.Slice → Fin 3 → ℝ} {hq : IsTame D.isLocalFrameOn D.field fun _ => (a, 0)}
    {hq' : IsTame D'.isLocalFrameOn D'.field fun _ => (a', 0)} {F : PairIso D.Slice D'.Slice}
    (h : F.CarriesGradient D.isLocalFrameOn D.field (fun _ => (a, 0)) D'.isLocalFrameOn D'.field
      fun _ => (a', 0))
    (hF : PairIso.IsIsometry (D := D.perturb hq) (D' := D'.perturb hq') F)
    {z : MonopoleFloer.Field D.Slice} {x : D.Limit} {x' : D'.Limit} (hx : D.IsLimitAt a z x)
    (hx' : D'.IsLimitAt a' (F.pair z) x') {β : D.ZeroTerm} {β' : D'.ZeroTerm}
    (hβ : (D.line (.const ℝ β)).IsInvertible) (hβ' : (D'.line (.const ℝ β')).IsInvertible)
    {T : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)} {T' : C(D'.Slice, SpinorPair →L[ℝ] SpinorPair)}
    (hT : x.term = D.fieldTerm T) (hT' : x'.term = D'.fieldTerm T') :
    TakesOperator (-D.green β) (-D'.green β')
      (PairIso.sectionIso (D := D.perturb hq) (D' := D'.perturb hq') h hF).toContinuousLinearEquiv
      (β - D.fieldTerm T) (β' - D'.fieldTerm T') := by
  rw [← hT, ← hT']
  exact PairIso.takesOperator_of_isLimitAt h hF hx hx' hβ hβ'

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : DataPath Y V} {γ : ℝ → V}
  {a : unitInterval → Y → Fin 3 → ℝ} {I : ℝ → PairIso Y Y}

variable (hγ : ContDiff ℝ ∞ γ)
  (hq : ∀ v : unitInterval, IsTame (Q.datum (γ v)).isLocalFrameOn (Q.datum (γ v)).field
    fun _ => (a v, 0))
  (h : ∀ v : unitInterval, (I v).CarriesGradient (Q.isLocalFrameOn (γ 0)) (Q.datum (γ 0)).field
    (fun _ => (a 0, 0)) (Q.isLocalFrameOn (γ v)) (Q.datum (γ v)).field fun _ => (a v, 0))
  (hI : ∀ v : unitInterval, PairIso.IsIsometry (D := (Q.datum (γ 0)).perturb (hq 0))
    (D' := (Q.datum (γ v)).perturb (hq v)) (I v))
  (h0 : ∀ z, (I 0).pair z = z)
  (hc : ∀ x, Continuous fun v : unitInterval => Q.sliceChange (γ v) (γ 0) (PairIso.sectionIso
    (D := (Q.datum (γ 0)).perturb (hq 0)) (D' := (Q.datum (γ v)).perturb (hq v)) (h v) (hI v) x))
  (hc' : ∀ x, Continuous fun v : unitInterval => (PairIso.sectionIso
    (D := (Q.datum (γ 0)).perturb (hq 0)) (D' := (Q.datum (γ v)).perturb (hq v)) (h v)
      (hI v)).symm (Q.sliceChange (γ 0) (γ v) x))
  {β : ∀ v : unitInterval, (Q.datum (γ v)).Limit}
  (hβ : Q.IsMovingLimit (fun v : unitInterval => γ v) β)
  (hβs : ∀ v, (β v).term.toLinearMap.IsSymmetric) {k f n : ℝ → Y → Fin 3 → ℝ}
  (hk : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => k p.1 p.2)
  (hf : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => f p.1 p.2)
  (hn : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => n p.1 p.2)
  {κ : ℝ} (hκ : 0 < κ) (hkf : ∀ v ∈ Icc (0 : ℝ) 1, ∀ y, κ ≤ 1 + f v y ⬝ᵥ k v y)
  (hfn : ∀ v ∈ Icc (0 : ℝ) 1, ∀ y, κ ≤ 1 + n v y ⬝ᵥ f v y)
  (h₀₁ : ∀ v : ℝ, v = 0 ∨ v = 1 → ∀ y, k v y = n v y ∨ f v y = n v y)
  {z : MonopoleFloer.Field Y} {x : ∀ v : unitInterval, (Q.datum (γ v)).Limit}
  (hx : ∀ v : unitInterval, (Q.datum (γ v)).IsLimitAt (a v) ((I v).pair z) (x v))
  {T : C(unitInterval, C(Y, SpinorPair →L[ℝ] SpinorPair))}
  (hT : ∀ v, (x v).term = (Q.datum (γ v)).fieldTerm (T v))

include hc in
private theorem continuous_sliceChange_sectionIso
    (r : Completion (SmoothSection (Q.datum (γ 0)).pairs)) : Continuous fun v : unitInterval =>
      Q.sliceChange (γ v) 0 (PairIso.sectionIso (D := (Q.datum (γ 0)).perturb (hq 0))
        (D' := (Q.datum (γ v)).perturb (hq v)) (h v) (hI v) r) :=
  ((Q.sliceChange (γ 0) 0).continuous.comp (hc r)).congr fun v =>
    Q.sliceChange_sliceChange (γ v) (γ 0) 0 _

include hc' in
private theorem continuous_sectionIso_symm (r : Completion (SmoothSection (Q.datum 0).pairs)) :
    Continuous fun v : unitInterval => (PairIso.sectionIso (D := (Q.datum (γ 0)).perturb (hq 0))
      (D' := (Q.datum (γ v)).perturb (hq v)) (h v) (hI v)).symm (Q.sliceChange 0 (γ v) r) :=
  (hc' (Q.sliceChange 0 (γ 0) r)).congr fun v => congrArg _
    (Q.sliceChange_sliceChange 0 (γ 0) (γ v) r)

include hx hT h0 in
private theorem takesOperator_sectionIso (v : unitInterval) :
    TakesOperator (-(Q.datum (γ 0)).green (β 0).term) (-(Q.datum (γ v)).green (β v).term)
      (PairIso.sectionIso (D := (Q.datum (γ 0)).perturb (hq 0))
        (D' := (Q.datum (γ v)).perturb (hq v)) (h v) (hI v)).toContinuousLinearEquiv
      ((β 0).term - (Q.datum (γ 0)).fieldTerm (T 0))
      ((β v).term - (Q.datum (γ v)).fieldTerm (T v)) :=
  takesOperator_fieldTerm (h v) (hI v) ((congrArg (fun z => (Q.datum (γ 0)).IsLimitAt (a 0) z (x 0))
    (h0 z)).mp (hx 0)) (hx v) (β 0).isInvertible_line (β v).isInvertible_line (hT 0) (hT v)

include hγ h0 hc hc' hβ hβs hk hf hn hκ hkf hfn h₀₁ hx hT

/-- **The ends along copies** of a pair which has a limit of operators. -/
theorem exists_carriesEnds_sectionIso {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {s : MovedEnd H (Completion (SmoothSection (Q.datum (γ 0)).pairs))}
    (hs : ∀ θ : unitInterval, ∃ T' : C(Y, SpinorPair →L[ℝ] SpinorPair),
      s.terms θ = (β 0).term - (Q.datum (γ 0)).fieldTerm T' ∧
        ∀ y, T' y = (Q.datum (γ 0)).turnedPart (k 0) (n 0) (T 0) θ y) :
    ∃ (U : ∀ v : unitInterval, unitInterval →
        Completion (SmoothSection (Q.datum (γ 0)).pairs) ≃L[ℝ]
          Completion (SmoothSection (Q.datum (γ v)).pairs))
      (e : ∀ v : unitInterval, MovedEnd H (Completion (SmoothSection (Q.datum (γ v)).pairs))),
      e 0 = s ∧ CarriesEnds (fun v : unitInterval => Q.sliceChange (γ v) 0)
        (fun v => -(Q.datum (γ v)).green (β v).term) (fun v => v) U e ∧
      (∀ v, (e v).start = (β v).term - (x v).term) ∧
      (∀ θ : unitInterval, ∃ T' : C(Y, SpinorPair →L[ℝ] SpinorPair),
        (e 1).terms θ = (β 1).term - (Q.datum (γ 1)).fieldTerm T' ∧
          ∀ y, T' y = (Q.datum (γ 1)).turnedPart (k 1) (n 1) (T 1) θ y) ∧
      ∀ v : unitInterval, ∃ M₀ M₁ : C(Y, SpinorPair →L[ℝ] SpinorPair),
        (∀ y, M₀ y = formMul (VortexSurface.turnPath (k 0 y) (n 0 y) 1)) ∧
        (∀ y, M₁ y = formMul (star (VortexSurface.turnPath (f v y) (n v y) 1 *
          VortexSurface.turnPath (k v y) (f v y) 1))) ∧
        ∀ x, U v 1 x = (Q.datum (γ v)).fieldTerm M₁ (PairIso.sectionIso
          (D := (Q.datum (γ 0)).perturb (hq 0)) (D' := (Q.datum (γ v)).perturb (hq v)) (h v)
            (hI v) ((Q.datum (γ 0)).fieldTerm M₀ x)) := by
  have h3 (v : unitInterval) : adjoint ((β v).term - (Q.datum (γ v)).fieldTerm (T v)) =
      (β v).term - (Q.datum (γ v)).fieldTerm (T v) := by
    rw [← hT]
    exact (hx v).adjoint_sub_term (hβs v)
  refine (exists_carriedEnds Q hγ 0 hβ (fun v => (β v).isInvertible_line) hβs hk hf hn hκ hkf hfn
    h₀₁ h3 (L := fun v => PairIso.sectionIso (D := (Q.datum (γ 0)).perturb (hq 0))
      (D' := (Q.datum (γ v)).perturb (hq v)) (h v) (hI v))
    (PairIso.sectionIso_eq_self (D := (Q.datum (γ 0)).perturb (hq 0)) (h 0) (hI 0) h0)
    (takesOperator_sectionIso hq h hI h0 hx hT) (continuous_sliceChange_sectionIso hq h hI hc)
    (continuous_sectionIso_symm hq h hI hc') hs).elim fun U hU => hU.elim fun e he => ?_
  obtain ⟨he, hU, hU', hU'', he', hes, het⟩ := he
  refine ⟨U, e, he, ⟨hU, hU', fun r => (hU'' r).congr fun v => ?_, he'⟩,
    fun v => (hes v).trans (congrArg _ (hT v).symm), het⟩
  rw [Q.symm_sliceChange]

end DataPath

end FurtherProofs.MonopoleKnot
