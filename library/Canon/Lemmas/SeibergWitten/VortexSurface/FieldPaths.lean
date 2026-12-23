/-
Fields of linear maps that come to rest, and the free linearised monopole equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.MovingCommutators
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedValues
import Canon.Lemmas.SeibergWitten.VortexSurface.FreeLines
import Canon.Lemmas.SeibergWitten.VortexSurface.ValueCommutators

/-!
# Moving fields of linear maps

Let a field of linear maps on a slice come to rest, and let it commute with the symbol of the
linearised monopole equations.  As a path of terms it commutes with the free equations up to a path
of terms.  Both have limits, which only depend on the limits of the field.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.fieldPath`: a field as a path of terms.
* `FurtherProofs.MonopoleKnot.SliceDatum.fieldCommutator`: its commutator with the equations.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.isTurn_fieldPath`: **fields of isomorphisms.**
* `FurtherProofs.MonopoleKnot.SliceDatum.tendsto_fieldPath`,
  `FurtherProofs.MonopoleKnot.SliceDatum.tendsto_fieldCommutator`: the limits.
-/

open Filter MeasureTheory SeibergWitten SeibergWitten.VortexSurface Set
open FloerAnalysis (fibreMul)
open UniformSpace
open scoped BoundedContinuousFunction Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

open Classical in
/-- Multiplication with a field of linear maps that comes to rest, as a path of terms. -/
def fieldPath (D : SliceDatum) (A : ℝ → D.Slice → SpinorPair →L[ℝ] SpinorPair) : ℝ →ᵇ D.ZeroTerm :=
  if h : IsSteady D.frame A then D.fieldTerm.compLeftContinuousBounded ℝ h.boundedPath else 0

/-- The commutator of the free equations with the constant term `β` with a field. -/
def fieldCommutator (D : SliceDatum) (β : D.ZeroTerm)
    (A : ℝ → D.Slice → SpinorPair →L[ℝ] SpinorPair) : ℝ →ᵇ D.ZeroTerm :=
  commutatorTerm β (D.fieldPath A) (D.fieldPath (valueCommutator D.isLocalFrameOn D.field 1 A))

variable {D : SliceDatum} {A : ℝ → D.Slice → SpinorPair →L[ℝ] SpinorPair}

theorem fieldPath_eq (h : IsSteady D.frame A) :
    D.fieldPath A = D.fieldTerm.compLeftContinuousBounded ℝ h.boundedPath := dif_pos h

/-- Static fields. -/
theorem fieldPath_const (B : D.Slice → SpinorPair →L[ℝ] SpinorPair) :
    D.fieldPath (fun _ => B) = .const ℝ (D.fieldPath (fun _ => B) 0) := by
  by_cases h : IsSteady D.frame fun _ => B
  · rw [fieldPath_eq h]
    rfl
  · rw [fieldPath, dif_neg h]
    rfl

theorem fieldCommutator_const (β : D.ZeroTerm) (B : D.Slice → SpinorPair →L[ℝ] SpinorPair) :
    D.fieldCommutator β (fun _ => B) = .const ℝ (D.fieldCommutator β (fun _ => B) 0) := by
  have h1 : valueCommutator D.isLocalFrameOn D.field 1 (fun _ => B) =
      fun _ => valueCommutator D.isLocalFrameOn D.field 1 (fun _ => B) 0 :=
    funext fun t => valueCommutator_const B t
  refine commutatorTerm_eq_const (fieldPath_const B) ?_
  rw [h1]
  exact fieldPath_const _

theorem fieldPath_id : D.fieldPath (fun _ _ => .id ℝ SpinorPair) = .const ℝ (.id ℝ _) := by
  have h : IsSteady D.frame fun _ (_ : D.Slice) => ContinuousLinearMap.id ℝ SpinorPair :=
    .const D.isLocalFrameOn contMDiff_const
  rw [fieldPath_eq h]
  exact BoundedContinuousFunction.ext fun t => fieldTerm_one

theorem fieldCommutator_id (β : D.ZeroTerm) :
    D.fieldCommutator β (fun _ _ => .id ℝ SpinorPair) = 0 := by
  have h : IsSteady D.frame (0 : ℝ → D.Slice → SpinorPair →L[ℝ] SpinorPair) :=
    .const D.isLocalFrameOn contMDiff_const
  have h1 : D.fieldPath 0 = 0 := (fieldPath_eq h).trans
    (BoundedContinuousFunction.ext fun t => map_zero D.fieldTerm)
  rw [fieldCommutator, valueCommutator_id, fieldPath_id, h1, commutatorTerm_id]

private theorem fieldPath_apply (h : IsSteady D.frame A) (t : ℝ) :
    D.fieldPath A t = D.fieldTerm (h.boundedPath t) := by
  rw [fieldPath_eq h]
  rfl

private theorem fibreMul_fieldPath (h : IsSteady D.frame A) {V : ℝ → D.Slice → SpinorPair}
    (hV : IsTestField univ V) : fibreMul volume 2 (D.fieldPath A) (D.squarePath V) =
      D.squarePath fun t y => A t y (V t y) :=
  (congrArg (fun E => fibreMul volume 2 E (D.squarePath V)) (fieldPath_eq h)).trans
    (fibreMul_squarePath hV h.contMDiff h.boundedPath_apply)

/-- The free equations for multiples of test fields. -/
private theorem squarePath_pathHessian (h : IsSteady D.frame A)
    (hs : ∀ t y k W, A t y (pathSymbol 1 (unit k) W) = pathSymbol 1 (unit k) (A t y W))
    {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) :
    D.squarePath (pathHessian D.isLocalFrameOn D.field 1 0 0 fun t y => A t y (V t y)) =
      fibreMul volume 2 (D.fieldPath A)
        (D.squarePath (pathHessian D.isLocalFrameOn D.field 1 0 0 V)) +
          fibreMul volume 2 (D.fieldPath (valueCommutator D.isLocalFrameOn D.field 1 A))
            (D.squarePath V) := by
  have hL := IsTestField.pathHessian (he := D.isLocalFrameOn) D.contMDiff_field D.field_ne_zero
    (A := 0) (φ := 0) contMDiff_const contMDiff_const hV 1
  have h' : IsSteady D.frame (valueCommutator D.isLocalFrameOn D.field 1 A) :=
    h.valueCommutator (contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
      D.field_ne_zero)
  have h1 : pathHessian D.isLocalFrameOn D.field 1 0 0 (fun t y => A t y (V t y)) = fun t y =>
      A t y (pathHessian D.isLocalFrameOn D.field 1 0 0 V t y) +
        valueCommutator D.isLocalFrameOn D.field 1 A t y (V t y) :=
    funext₂ fun t y => pathHessian_clm_apply (h.contMDiff.mdifferentiableAt (by simp))
      (hV.1.mdifferentiableAt (by simp)) (hs t y)
  exact (congrArg D.squarePath h1).trans ((squarePath_add (isTestField_clm_apply hL h.contMDiff)
    (isTestField_clm_apply hV h'.contMDiff)).trans (congrArg₂ (· + ·) (fibreMul_fieldPath h hL).symm
      (fibreMul_fieldPath h' hV).symm))

variable {β : D.ZeroTerm}

section Turn

variable (hβ : (D.line (.const ℝ β)).IsInvertible)
include hβ

/-- Fields commute with the free equations up to a term. -/
private theorem fieldPath_comm (h : IsSteady D.frame A)
    (hs : ∀ t y k W, A t y (pathSymbol 1 (unit k) W) = pathSymbol 1 (unit k) (A t y W))
    (g : SquarePaths (Completion (SmoothSection D.pairs))) :
    fibreMul volume 2 (D.fieldPath A) (D.green β g) =
      D.green β (fibreMul volume 2 (D.fieldPath A) g +
        fibreMul volume 2 (D.fieldCommutator β A) (D.green β g)) :=
  (exists_denseRange hβ).elim fun f hf => fibreMul_comm_of_denseRange
    (𝒱 := {V : ℝ → D.Slice → SpinorPair // IsTestField univ V})
    (f := f) (p := fun V => D.squarePath V.1) (l := fun V => D.squarePath (pathHessian
      D.isLocalFrameOn D.field 1 0 0 V)) hf.1 hf.2.1 hf.2.2
      (fun V => ⟨fun t y => A t y (V.1 t y), isTestField_clm_apply V.2 h.contMDiff⟩)
        (fun V => fibreMul_fieldPath h V.2) (fun V => squarePath_pathHessian h hs V.2) g

omit hβ in
private theorem fieldPath_comp {A' : ℝ → D.Slice → SpinorPair →L[ℝ] SpinorPair}
    (h : IsSteady D.frame A) (h' : IsSteady D.frame A')
    (hi : ∀ t y, A t y ∘L A' t y = .id ℝ SpinorPair) (t : ℝ) :
    D.fieldPath A t ∘L D.fieldPath A' t = .id ℝ (Completion (SmoothSection D.pairs)) := by
  rw [fieldPath_apply h, fieldPath_apply h', ← fieldTerm_mul, ← fieldTerm_one]
  exact congrArg D.fieldTerm (ContinuousMap.ext fun y => hi t y)

omit hβ in
private theorem fieldPath_comp_add {A' : ℝ → D.Slice → SpinorPair →L[ℝ] SpinorPair}
    (h : IsSteady D.frame A) (h' : IsSteady D.frame A')
    (hs : ∀ t y k W, A t y (pathSymbol 1 (unit k) W) = pathSymbol 1 (unit k) (A t y W))
    (hs' : ∀ t y k W, A' t y (pathSymbol 1 (unit k) W) = pathSymbol 1 (unit k) (A' t y W))
    (hi : ∀ t y, A t y ∘L A' t y = .id ℝ SpinorPair) (t : ℝ) :
    D.fieldPath A t ∘L D.fieldPath (valueCommutator D.isLocalFrameOn D.field 1 A') t +
      D.fieldPath (valueCommutator D.isLocalFrameOn D.field 1 A) t ∘L D.fieldPath A' t = 0 := by
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  rw [fieldPath_apply h, fieldPath_apply h', fieldPath_apply (h.valueCommutator hn),
    fieldPath_apply (h'.valueCommutator hn), ← fieldTerm_mul, ← fieldTerm_mul, ← map_add]
  refine (congrArg D.fieldTerm (ContinuousMap.ext fun y => ?_)).trans (map_zero _)
  exact comp_valueCommutator_add (h.contMDiff.mdifferentiableAt (by simp))
    (h'.contMDiff.mdifferentiableAt (by simp)) (hs t y) (hs' t y) hi

/-- **Moving fields of isomorphisms.** -/
theorem isTurn_fieldPath {A' : ℝ → D.Slice → SpinorPair →L[ℝ] SpinorPair} (h : IsSteady D.frame A)
    (h' : IsSteady D.frame A')
    (hs : ∀ t y k W, A t y (pathSymbol 1 (unit k) W) = pathSymbol 1 (unit k) (A t y W))
    (hs' : ∀ t y k W, A' t y (pathSymbol 1 (unit k) W) = pathSymbol 1 (unit k) (A' t y W))
    (hi : ∀ t y, A t y ∘L A' t y = .id ℝ SpinorPair)
    (hi' : ∀ t y, A' t y ∘L A t y = .id ℝ SpinorPair) :
    IsTurn (D.green β) (D.fieldPath A) (D.fieldCommutator β A) where
  comm := fieldPath_comm hβ h hs
  exists_inverse := ⟨D.fieldPath A', D.fieldCommutator β A', fieldPath_comp h h' hi,
    fieldPath_comp h' h hi', fun t => comp_commutatorTerm_add (fieldPath_comp h h' hi t)
      (fieldPath_comp_add h h' hs hs' hi t), fieldPath_comm hβ h' hs'⟩

end Turn

section Limits

variable {l : Filter ℝ} (hl : l = atTop ∨ l = atBot) {B : D.Slice → SpinorPair →L[ℝ] SpinorPair}
  (h : IsSteady D.frame A) (hB : ∀ y, Tendsto (fun t => A t y) l (𝓝 (B y)))
include hl h hB

/-- The limits of a field as a path of terms. -/
theorem tendsto_fieldPath : Tendsto (D.fieldPath A) l (𝓝 (D.fieldPath (fun _ => B) 0)) := by
  have h1 : IsSteady D.frame fun _ => B :=
    .const D.isLocalFrameOn (h.tendsSmoothly D.isLocalFrameOn hl hB).1
  rw [fieldPath_apply h1]
  exact ((D.fieldTerm.continuous.tendsto _).comp (h.tendsto_boundedPath D.isLocalFrameOn hl
    (g := h1.boundedPath 0) hB)).congr fun t => (fieldPath_apply h t).symm

/-- The limits of the commutators. -/
theorem tendsto_fieldCommutator :
    Tendsto (D.fieldCommutator β A) l (𝓝 (D.fieldCommutator β (fun _ => B) 0)) := by
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  have h2 := tendsto_fieldPath hl (h.valueCommutator (s := 1) hn)
    (h.tendsto_valueCommutator hl hB)
  have h3 : (fun _ : ℝ => valueCommutator D.isLocalFrameOn D.field 1 (fun _ => B) 0) =
      valueCommutator D.isLocalFrameOn D.field 1 fun _ => B :=
    funext fun t => (valueCommutator_const B t).symm
  exact tendsto_commutatorTerm (tendsto_fieldPath hl h hB) (h3 ▸ h2)

end Limits

/-- Linear maps of the values of bounded paths. -/
private theorem continuous_comp_left {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) :
    Continuous fun f : ℝ →ᵇ E => T.compLeftContinuousBounded ℝ f :=
  (T.compLeftContinuousBounded ℝ).continuous

section Families

variable {Z : Type*} [TopologicalSpace Z] {A : Z → ℝ → D.Slice → SpinorPair →L[ℝ] SpinorPair}
  (h : ∀ z, IsSteady D.frame (A z)) (h0 : Continuous fun z => (h z).boundedPath)
include h0

/-- Families of fields. -/
theorem continuous_fieldPath : Continuous fun z => D.fieldPath (A z) :=
  ((continuous_comp_left D.fieldTerm).comp h0).congr fun z => (fieldPath_eq (h z)).symm

/-- The commutators with families of fields. -/
theorem continuous_fieldCommutator
    (h1 : ∀ k, Continuous fun z => ((h z).pathDeriv D.isLocalFrameOn k).boundedPath) :
    Continuous fun z => D.fieldCommutator β (A z) :=
  continuous_commutatorTerm (continuous_fieldPath h h0) (continuous_fieldPath _
    (continuous_valueCommutator (contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
      D.field_ne_zero) h h0 h1))

end Families

end FurtherProofs.MonopoleKnot.SliceDatum
