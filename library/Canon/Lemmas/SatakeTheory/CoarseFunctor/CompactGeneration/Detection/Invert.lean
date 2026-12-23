import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detect.FormExact
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Localisations of an algebra with an action

A Lie–Rinehart ring that acts on an algebra by derivations acts on its localisations.  Exactness of
forms passes to the localisation at a horizontal function.

## Main results

* `SatakeTheory.CoarseFunctor.Detection.exists_extend_derivation`: a derivation extends.
* `SatakeTheory.CoarseFunctor.Detection.exists_localizedAction`: the action on a localisation.
* `SatakeTheory.CoarseFunctor.Detection.exists_invert`: inverting a horizontal function.
-/

universe u v w w'

open ClassicalLanglands SatakeTheory.CoarseFunctor.Detect
open scoped TensorProduct

attribute [local instance] SatakeTheory.CoarseFunctor.Point.tensorLieRingModule

namespace SatakeTheory.CoarseFunctor.Detection

section Action

variable {C : Type w} [CommRing C] (M : Submonoid C) {C' : Type w'} [CommRing C'] [Algebra C C']
  [IsLocalization M C']

include M

/-- A derivation of a ring extends to its localisations. -/
theorem exists_extend_derivation (D : C →+ C) (hD : ∀ f g, D (f * g) = D f * g + f * D g) :
    ∃ D' : C' →+ C', (∀ f g, D' (f * g) = D' f * g + f * D' g) ∧
      ∀ f, D' (algebraMap C C' f) = algebraMap C C' (D f) := by
  have h1 : D 1 = 0 := by simpa using hD 1 1
  let F : C →+* TrivSqZeroExt C' C' :=
    { toFun := fun f ↦ .inl (algebraMap C C' f) + .inr (algebraMap C C' (D f))
      map_one' := by simp [h1]
      map_mul' := fun f g ↦ by ext <;> simp [hD, add_comm, mul_comm]
      map_zero' := by simp
      map_add' := fun f g ↦ by ext <;> simp }
  have hF (s : M) : IsUnit (F s) :=
    TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (by simpa [F] using IsLocalization.map_units C' s)
  let F' : C' →+* TrivSqZeroExt C' C' := IsLocalization.lift hF
  have hF' (f : C) : F' (algebraMap C C' f) = F f := IsLocalization.lift_eq hF f
  have hfst : (TrivSqZeroExt.fstHom C' C' C').toRingHom.comp F' = RingHom.id C' :=
    IsLocalization.ringHom_ext M (RingHom.ext fun f ↦ by simp [hF', F])
  refine ⟨(TrivSqZeroExt.sndHom C' C').toAddMonoidHom.comp F'.toAddMonoidHom, fun f g ↦ ?_,
    fun f ↦ ?_⟩
  · have h (y : C') : (F' y).fst = y := RingHom.congr_fun hfst y
    show (F' (f * g)).snd = (F' f).snd * g + f * (F' g).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, h, h, add_comm]
    rfl
  · show (F' (algebraMap C C' f)).snd = _
    simp [hF', F]

/-- Derivations of a localisation that agree on the ring are equal. -/
theorem eq_of_derivation {D D' : C' → C'} (hD : ∀ f g, D (f * g) = D f * g + f * D g)
    (hD' : ∀ f g, D' (f * g) = D' f * g + f * D' g)
    (h : ∀ f, D (algebraMap C C' f) = D' (algebraMap C C' f)) (y : C') : D y = D' y := by
  obtain ⟨⟨f, s⟩, hf⟩ := IsLocalization.surj M y
  have h1 := h f
  rw [← hf, hD, hD', h, add_left_inj] at h1
  exact (IsLocalization.map_units C' s).mul_right_cancel h1

variable {A : Type u} [CommRing A] {L : Type v} [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [Algebra A C] [LieRingModule L C] [IsFlatConnection A L C] [Algebra A C']
  [IsScalarTower A C C']

/-- **The action on a localisation** of an algebra on which a Lie–Rinehart ring acts by
derivations. -/
theorem exists_localizedAction (hC : ∀ (x : L) (f g : C), ⁅x, f * g⁆ = ⁅x, f⁆ * g + f * ⁅x, g⁆) :
    ∃ _ : LieRingModule L C', IsFlatConnection A L C' ∧
      (∀ (x : L) (f g : C'), ⁅x, f * g⁆ = ⁅x, f⁆ * g + f * ⁅x, g⁆) ∧
      ∀ (x : L) (f : C), algebraMap C C' ⁅x, f⁆ = ⁅x, algebraMap C C' f⁆ := by
  choose D hD hDC using fun x : L ↦ exists_extend_derivation M (C' := C')
    (AddMonoidHom.mk' (fun f : C ↦ ⁅x, f⁆) (lie_add x)) (hC x)
  simp only [AddMonoidHom.mk'_apply] at hDC
  let inst : LieRingModule L C' :=
    { bracket := fun x f ↦ D x f
      add_lie := fun x y f ↦ eq_of_derivation M (D := D (x + y)) (D' := fun f ↦ D x f + D y f)
        (hD _) (fun f g ↦ by simp only [hD]; ring) (fun f ↦ by simp only [hDC, add_lie, map_add]) f
      lie_add := fun x ↦ map_add (D x)
      leibniz_lie := fun x y f ↦ sub_eq_iff_eq_add.1 <|
        eq_of_derivation M (D := fun f ↦ D x (D y f) - D y (D x f)) (D' := D ⁅x, y⁆)
          (fun f g ↦ by simp only [hD, map_add]; ring) (hD _)
          (fun f ↦ by simp only [hDC, ← map_sub, ← lie_lie]) f }
  refine ⟨inst, ⟨fun a x f ↦ ?_, fun x a f ↦ ?_⟩, hD, fun x f ↦ (hDC x f).symm⟩
  · refine eq_of_derivation M (D := D (a • x)) (D' := fun f ↦ a • D x f) (hD _)
      (fun f g ↦ by simp only [hD, smul_add, smul_mul_assoc, mul_smul_comm]) (fun f ↦ ?_) f
    rw [hDC, hDC, IsFlatConnection.smul_lie]
    exact map_smul (IsScalarTower.toAlgHom A C C') a ⁅x, f⁆
  · have h1 : ⁅x, (1 : C)⁆ = 0 := by simpa using hC x 1 1
    have h : D x (algebraMap A C' a) = algebraMap A C' ⁅x, a⁆ := by
      rw [IsScalarTower.algebraMap_apply A C C', hDC, Algebra.algebraMap_eq_smul_one (A := C),
        IsFlatConnection.lie_smul, h1, smul_zero, add_zero, ← Algebra.algebraMap_eq_smul_one,
        ← IsScalarTower.algebraMap_apply]
    show D x (a • f) = ⁅x, a⁆ • f + a • D x f
    rw [Algebra.smul_def, hD, h, Algebra.smul_def, Algebra.smul_def]

end Action

/-- **Inverting a horizontal function** of an algebra on which a Lie–Rinehart ring acts by
derivations keeps the complexes with exact forms. -/
theorem exists_invert {A : Type u} [CommRing A] {L : Type v} [LieRing L] [Module A L]
    [LieRingModule L A] [LieRinehartRing A L] [Module.Finite A L] [Module.Projective A L]
    {C : Type u} [CommRing C] [Algebra A C] [LieRingModule L C] [IsFlatConnection A L C]
    (hC : ∀ (x : L) (f g : C), ⁅x, f * g⁆ = ⁅x, f⁆ * g + f * ⁅x, g⁆) {z : C}
    (hz : ∀ x : L, ⁅x, z⁆ = 0) (C' : Type u) [CommRing C'] [Algebra C C'] [Algebra A C']
    [IsScalarTower A C C'] [IsLocalization.Away z C'] :
    ∃ (_ : LieRingModule L C') (_ : IsFlatConnection A L C'),
      (∀ (x : L) (f g : C'), ⁅x, f * g⁆ = ⁅x, f⁆ * g + f * ⁅x, g⁆) ∧
      (∀ (x : L) (f : C), algebraMap C C' ⁅x, f⁆ = ⁅x, algebraMap C C' f⁆) ∧
      ∀ {K : Type u} [AddCommGroup K] [Module A K] [LieRingModule L K] [IsFlatConnection A L K]
        {δ : Module.End A K}, IsFormExact L (δ.lTensor C) → IsFormExact L (δ.lTensor C') := by
  obtain ⟨inst, hfl, hC', hmap⟩ := exists_localizedAction (.powers z) (A := A) (C' := C') hC
  refine ⟨inst, hfl, hC', hmap, fun h ↦ isFormExact_of_away z (fun x f ↦ ?_) (fun x f ↦ ?_) hmap
    fun θ hθ ↦ ?_⟩
  · rw [hC, hz, zero_mul, zero_add]
  · rw [hC', ← hmap, hz, map_zero, zero_mul, zero_add]
  · obtain ⟨η, hη⟩ := h θ hθ
    exact ⟨0, η, by rw [hη, pow_zero, LinearMap.mulLeft_one, LinearMap.rTensor_id]; rfl⟩

end SatakeTheory.CoarseFunctor.Detection
