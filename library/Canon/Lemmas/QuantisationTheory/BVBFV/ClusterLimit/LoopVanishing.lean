/-
Clusters of edges which are odd under the reflection of an axis integrate to zero.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.WedgeValue
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamTestForms
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.OddReflection
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.LinearAlgebra.Multilinear.Curry

/-!
# Loops on a curved seam

The factors of a flat cluster are forms on motions of the seam times relative positions.  Each is
multiplied by a sign under the reflection of one axis; when the product of the signs differs from
the determinant of the reflection of the positions and there are fewer motions than axes, the
cluster integrates to zero.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.integral_wedgeValue_eq_zero_of_reflections`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Function BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {P Y : Type*} [AddCommGroup P] [Module ℝ P] [AddCommGroup Y] [Module ℝ Y] {e d : ℕ}

/-- An alternating form on motions and positions, as a multilinear map on motions. -/
def motionPart (Ω : (P × Y) [⋀^Fin (e + d)]→ₗ[ℝ] ℝ) (b : Fin d → Y) :
    MultilinearMap ℝ (fun _ : Fin e => P) ℝ where
  toFun c := Ω (Fin.append (fun i => (c i, 0)) fun j => (0, b j))
  map_update_add' := fun {_} c i x y => by
    have h : ∀ z, Fin.append (fun k => ((update c i z k, (0 : Y)) : P × Y))
        (fun j => ((0 : P), b j)) =
        update (Fin.append (fun k => ((c k, (0 : Y)) : P × Y)) fun j => ((0 : P), b j))
          (Fin.castAdd d i) (z, 0) := fun z => by
      funext k
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · rcases eq_or_ne k i with rfl | hk
        · simp
        · simp [hk]
      · rw [update_of_ne (by simp [Fin.ext_iff]; omega)]
        simp
    simp only [h]
    rw [show ((x + y, (0 : Y)) : P × Y) = (x, 0) + (y, 0) by simp, AlternatingMap.map_update_add]
  map_update_smul' := fun {_} c i r x => by
    have h : ∀ z, Fin.append (fun k => ((update c i z k, (0 : Y)) : P × Y))
        (fun j => ((0 : P), b j)) =
        update (Fin.append (fun k => ((c k, (0 : Y)) : P × Y)) fun j => ((0 : P), b j))
          (Fin.castAdd d i) (z, 0) := fun z => by
      funext k
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · rcases eq_or_ne k i with rfl | hk
        · simp
        · simp [hk]
      · rw [update_of_ne (by simp [Fin.ext_iff]; omega)]
        simp
    simp only [h]
    rw [show ((r • x, (0 : Y)) : P × Y) = r • (x, 0) by simp, AlternatingMap.map_update_smul]

/-- An alternating form on motions and positions, as an alternating form of the positions. -/
def positionPart (Ω : (P × Y) [⋀^Fin (e + d)]→ₗ[ℝ] ℝ) (c : Fin e → P) : Y [⋀^Fin d]→ₗ[ℝ] ℝ where
  toFun w := Ω (Fin.append (fun i => (c i, 0)) fun j => (0, w j))
  map_update_add' := fun {_} w i x y => by
    have h : ∀ z, Fin.append (fun k => ((c k, (0 : Y)) : P × Y))
        (fun j => ((0 : P), update w i z j)) =
        update (Fin.append (fun k => ((c k, (0 : Y)) : P × Y)) fun j => ((0 : P), w j))
          (Fin.natAdd e i) (0, z) := fun z => by
      funext k
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · rw [update_of_ne (by simp [Fin.ext_iff]; omega)]
        simp
      · rcases eq_or_ne k i with rfl | hk
        · simp
        · simp [hk]
    simp only [h]
    rw [show (((0 : P), x + y) : P × Y) = (0, x) + (0, y) by simp, AlternatingMap.map_update_add]
  map_update_smul' := fun {_} w i r x => by
    have h : ∀ z, Fin.append (fun k => ((c k, (0 : Y)) : P × Y))
        (fun j => ((0 : P), update w i z j)) =
        update (Fin.append (fun k => ((c k, (0 : Y)) : P × Y)) fun j => ((0 : P), w j))
          (Fin.natAdd e i) (0, z) := fun z => by
      funext k
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · rw [update_of_ne (by simp [Fin.ext_iff]; omega)]
        simp
      · rcases eq_or_ne k i with rfl | hk
        · simp
        · simp [hk]
    simp only [h]
    rw [show (((0 : P), r • x) : P × Y) = r • (0, x) by simp, AlternatingMap.map_update_smul]
  map_eq_zero_of_eq' := fun w i j hij hne => Ω.map_eq_zero_of_eq _
    (i := Fin.natAdd e i) (j := Fin.natAdd e j) (by simp [hij]) (by simpa [Fin.ext_iff] using hne)

variable {ι : Type*} [Fintype ι] {P Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y]
  [BorelSpace Y] {ν : Measure Y} [ν.IsAddHaarMeasure] {J : Type*}

omit [Fintype ι] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The value of a product at a reflected configuration on reflected motions. -/
theorem wedgeValue_reflect {R : P →L[ℝ] P} {T : Y ≃L[ℝ] Y} (L : List J) (q : J → ℕ)
    (F : Y → ∀ i, (P × Y) [⋀^Fin (q i)]→L[ℝ] ℝ) (s : J → ℝ) (y : Y)
    (hF : ∀ i ∈ L, (F (T y) i).compContinuousLinearMap (R.prodMap (T : Y →L[ℝ] Y)) = s i • F y i)
    (b : Basis (Fin d) ℝ Y) (c : Fin e → P) :
    LinearMap.det (T : Y →L[ℝ] Y).toLinearMap *
        wedgeValue (L.map fun i => (⟨q i, F (T y) i⟩ : HomForm (P × Y)))
          (Fin.append (fun i => ((R (c i), 0) : P × Y)) fun j => (0, b j)) =
      (L.map s).prod * wedgeValue (L.map fun i => (⟨q i, F y i⟩ : HomForm (P × Y)))
        (Fin.append (fun i => ((c i, 0) : P × Y)) fun j => (0, b j)) := by
  obtain ⟨Ω, hΩ⟩ := exists_alternatingMap_eq_wedgeValue
    (L.map fun i => (⟨q i, F (T y) i⟩ : HomForm (P × Y))) (e + d)
  set D := LinearMap.det (T : Y →L[ℝ] Y).toLinearMap
  have h1 : positionPart Ω (fun i => R (c i)) (fun j => T (b j)) =
      (L.map s).prod * wedgeValue (L.map fun i => (⟨q i, F y i⟩ : HomForm (P × Y)))
        (Fin.append (fun i => ((c i, 0) : P × Y)) fun j => (0, b j)) := by
    show Ω _ = _
    have hsm := wedgeValue_map_smul L s (F y) []
      (Fin.append (fun i => ((c i, 0) : P × Y)) fun j => (0, b j))
    simp only [List.append_nil] at hsm
    rw [hΩ, ← hsm]
    have happ : Fin.append (fun i => ((R (c i), 0) : P × Y)) (fun j => (0, T (b j))) =
        R.prodMap (T : Y →L[ℝ] Y) ∘
          Fin.append (fun i => ((c i, 0) : P × Y)) fun j => (0, b j) := by
      funext k
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp
    rw [happ]
    refine wedgeValue_map_congr L q _ _ (R.prodMap (T : Y →L[ℝ] Y)) id (fun i hi u => ?_) _
    rw [← hF i hi]
    rfl
  rw [← h1, ← hΩ, (positionPart Ω fun i => R (c i)).eq_smul_basis_det b]
  simp only [AlternatingMap.smul_apply, smul_eq_mul]
  rw [show (fun j => T (b j)) = (T : Y →L[ℝ] Y).toLinearMap ∘ b from rfl, Basis.det_comp,
    Basis.det_self, mul_one]
  show D * positionPart Ω (fun i => R (c i)) b = _
  ring

/-- **Odd clusters vanish.**  The reflection of the axis `a` acts by `R a` on the motions and by
`T a` on the positions, and multiplies the factor `i` by `s a i`. -/
theorem integral_wedgeValue_eq_zero_of_reflections (he : e < Fintype.card ι) (π : ι → P →ₗ[ℝ] P)
    (hπ : ∀ c, ∑ b, π b c = c) (R : ι → P →L[ℝ] P)
    (hR : ∀ a b, b ≠ a → ∀ c, R a (π b c) = π b c) (hcomm : ∀ a b c, R a (R b c) = R b (R a c))
    (T : ι → Y ≃L[ℝ] Y) (L : List J) (q : J → ℕ)
    (F : Y → ∀ i, (P × Y) [⋀^Fin (q i)]→L[ℝ] ℝ) (s : ι → J → ℝ)
    (hF : ∀ a y, ∀ i ∈ L, (F (T a y) i).compContinuousLinearMap ((R a).prodMap (T a : Y →L[ℝ] Y)) =
      s a i • F y i)
    (hdet : ∀ a, |LinearMap.det (T a : Y →L[ℝ] Y).toLinearMap| = 1)
    (hsign : ∀ a, (L.map (s a)).prod = -LinearMap.det (T a : Y →L[ℝ] Y).toLinearMap)
    (b : Basis (Fin d) ℝ Y)
    (c : Fin e → P) (hint : Integrable (fun y => wedgeValue
      (L.map fun i => (⟨q i, F y i⟩ : HomForm (P × Y)))
        (Fin.append (fun i => ((c i, 0) : P × Y)) fun j => (0, b j))) ν) :
    ∫ y, wedgeValue (L.map fun i => (⟨q i, F y i⟩ : HomForm (P × Y)))
      (Fin.append (fun i => ((c i, 0) : P × Y)) fun j => (0, b j)) ∂ν = 0 := by
  choose Ω hΩ using fun y => exists_alternatingMap_eq_wedgeValue
    (L.map fun i => (⟨q i, F y i⟩ : HomForm (P × Y))) (e + d)
  let S : ι → Y ≃ᵐ Y := fun a => (T a).toHomeomorph.toMeasurableEquiv
  have hS : ∀ a, MeasurePreserving (S a) ν ν := fun a => by
    refine ⟨(S a).measurable, ?_⟩
    have h0 : LinearMap.det (T a : Y →L[ℝ] Y).toLinearMap ≠ 0 := fun h =>
      one_ne_zero ((hdet a).symm.trans ((congrArg abs h).trans abs_zero))
    show ν.map (T a : Y →L[ℝ] Y).toLinearMap = ν
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar ν h0, abs_inv, hdet a, inv_one,
      ENNReal.ofReal_one, one_smul]
  have key : ∀ y c', motionPart (Ω y) b c' = wedgeValue
      (L.map fun i => (⟨q i, F y i⟩ : HomForm (P × Y)))
        (Fin.append (fun i => ((c' i, 0) : P × Y)) fun j => (0, b j)) := fun y c' => hΩ y _
  simp only [← key] at hint ⊢
  refine integral_eq_zero_of_odd_reflections he π hπ (fun a => (R a).toLinearMap) hR hcomm S hS
    (fun y => motionPart (Ω y) b) (fun a y c' => ?_) c hint
  show positionPart (Ω (T a y)) (fun i => R a (c' i)) b = -positionPart (Ω y) c' b
  have h := wedgeValue_reflect L q F (s a) y (hF a y) b c'
  rw [← key, ← key, hsign a] at h
  refine mul_left_cancel₀ (fun h0 => one_ne_zero ((hdet a).symm.trans
    ((congrArg abs h0).trans abs_zero))) (h.trans ?_)
  show -_ * positionPart (Ω y) c' b = _ * -positionPart (Ω y) c' b
  ring

end QuantisationTheory.BVBFV.ClusterLimit

end
