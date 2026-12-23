/-
The extended Hessian at conjugate pairs.
-/
import Canon.Lemmas.MonopoleFloer.ConjugateGradient
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Affine

/-!
# Conjugate pairs and the extended Hessian

Let a map `g` to the unit quaternions conjugate the direction of `u` into that of `v`.  Right
multiplication of the spinors by `g` carries the extended Hessian at a pair for `u` to the one at
the conjugate pair for `v`.

## Main results

* `MonopoleFloer.pairHessian_conjugateField`: the extended Hessian.
* `MonopoleFloer.sliceOperator_conjugateField`: the operator on sections.
-/

open scoped ContDiff Manifold Quaternion Matrix RealInnerProductSpace
open Set Quaternion Manifold SeibergWitten FurtherProofs.MonopoleKnot MeasureTheory
open FarTopology.InstantonClosed (FrameFields)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u v : (y : Y) → TangentSpace (𝓡 3) y} {g : Y → ℍ[ℝ]} {x : Field Y}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hu : ∀ y, u y ≠ 0)
  (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ y, normSq (g y) = 1)
  (h : ∀ y, imQ (direction he v y) = star (g y) * imQ (direction he u y) * g y)

include hg1 h in
/-- The gauge orbit of the conjugate pair. -/
theorem orbitDirection_conjugateField (f : Y → ℝ) :
    orbitDirection he v (conjugateField he u g x) f =
      conjugateVariation g (orbitDirection he u x f) := by
  refine Prod.ext rfl (funext fun y => ?_)
  simp only [orbitDirection, conjugateField, conjugateVariation, direction_eq_conjVec h,
    spinorSMul_conjVec_mul (hg1 y), smul_mul_assoc]

include hg1 h in
/-- The adjoint of the infinitesimal action at the conjugate pair. -/
theorem orbitAdjoint_conjugateField (k : Field Y) :
    orbitAdjoint he v (conjugateField he u g x) (conjugateVariation g k) =
      orbitAdjoint he u x k := by
  funext y
  simp only [orbitAdjoint, conjugateField, conjugateVariation, direction_eq_conjVec h,
    spinorSMul_conjVec_mul (hg1 y), inner_mul_right_of_normSq_eq_one (hg1 y)]

variable {q q' : Field Y → Field Y}

include hn hu hg hg1 h in
/-- The derivative of the gradient at the conjugate pair. -/
theorem fieldDerivative_gradient_conjugateField (hq : IsSmoothMap q) (hq' : IsSmoothMap q')
    (hqq : ∀ x, q' (conjugateField he u g x) = conjugateVariation g (q x)) (hx : IsSmoothField x)
    {k : Field Y} (hk : IsSmoothField k) :
    fieldDerivative (gradient he v q') ![conjugateVariation g k] (conjugateField he u g x) =
      conjugateVariation g (fieldDerivative (gradient he u q) ![k] x) := by
  have hn' := contMDiff_direction_conj hn hg h
  have h1 := (isSmoothMap_gradient hn hq).hasDerivAt_line hx hk
  have h2 := (isSmoothMap_gradient hn' hq').hasDerivAt_line (hx.conjugateField hn hg)
    (isSmoothField_conjugateVariation hg hk)
  have h3 : ∀ s : ℝ, gradient he v q' (conjugateField he u g x + s • conjugateVariation g k) =
      conjugateVariation g (gradient he u q (x + s • k)) := fun s => by
    rw [← conjugateField_add_smul]
    exact gradient_conjugateField hn hu hg hg1 h (isSmoothField_add_smul hx hk s) (hqq _)
  simp only [h3] at h2
  refine Prod.ext (funext fun y => (h2 y).1.unique (h1 y).1) (funext fun y => (h2 y).2.unique ?_)
  exact (h1 y).2.mul_const _

include hn hu hg hg1 h in
/-- **The extended Hessian at the conjugate pair.** -/
theorem pairHessian_conjugateField (hq : IsSmoothMap q) (hq' : IsSmoothMap q')
    (hqq : ∀ x, q' (conjugateField he u g x) = conjugateVariation g (q x)) (hx : IsSmoothField x)
    {w : Extended Y} (hw : IsSmoothExtended w) :
    pairHessian he v q' (conjugateField he u g x) (w.1, conjugateVariation g w.2) =
      ((pairHessian he u q x w).1, conjugateVariation g (pairHessian he u q x w).2) := by
  have h1 : ∀ a b : Field Y, conjugateVariation g (a + b) =
      conjugateVariation g a + conjugateVariation g b := fun a b =>
    Prod.ext rfl (funext fun y => add_mul _ _ _)
  simp only [pairHessian, orbitAdjoint_conjugateField hg1 h, orbitDirection_conjugateField hg1 h,
    fieldDerivative_gradient_conjugateField hn hu hg hg1 h hq hq' hqq hx hw.2, h1]

include hu hg hg1 h in
/-- The extended Hessian at the conjugate pair on sections. -/
theorem sliceOperator_conjugateField (hq : IsSmoothMap q) (hq' : IsSmoothMap q')
    (hqq : ∀ x, q' (conjugateField he u g x) = conjugateVariation g (q x))
    (hn' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he v)) (hx : IsSmoothField x)
    (hx' : IsSmoothField (conjugateField he u g x)) {a b : FrameFields he SpinorPair}
    (hab : ∀ y, b y = WithLp.toLp 2 ((a y).fst, (a y).snd * g y)) (y : Y) :
    sliceOperator hn' hq' hx' b y = WithLp.toLp 2 ((sliceOperator hn hq hx a y).fst,
      (sliceOperator hn hq hx a y).snd * g y) := by
  have h1 : ∀ (w : Extended Y) y, extendedSection (w.1, conjugateVariation g w.2) y =
      WithLp.toLp 2 ((extendedSection w y).fst, (extendedSection w y).snd * g y) := fun w y => by
    rw [extendedSection_apply, extendedSection_apply]
    rfl
  have h2 : extendedSection.symm ⇑b = ((extendedSection.symm ⇑a).1,
      conjugateVariation g (extendedSection.symm ⇑a).2) :=
    (LinearEquiv.symm_apply_eq _).2 (funext fun y => by
      rw [h1, LinearEquiv.apply_symm_apply, hab])
  rw [coe_sliceOperator, coe_sliceOperator, h2, ← h1,
    pairHessian_conjugateField hn hu hg hg1 h hq hq' hqq hx (isSmoothExtended_symm a.contMDiff)]

include hu hg hg1 h in
/-- The extended Hessian at the conjugate pair on sections, for constant perturbations. -/
theorem sliceOperator_conjugateField_of_eq_const {c c' : Field Y} (hc : q = fun _ => c)
    (hc' : q' = fun _ => c') (hq : IsSmoothMap q) (hq' : IsSmoothMap q')
    (hn' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he v)) (hx : IsSmoothField x)
    (hx' : IsSmoothField (conjugateField he u g x)) {a b : FrameFields he SpinorPair}
    (hab : ∀ y, b y = WithLp.toLp 2 ((a y).fst, (a y).snd * g y)) (y : Y) :
    sliceOperator hn' hq' hx' b y = WithLp.toLp 2 ((sliceOperator hn hq hx a y).fst,
      (sliceOperator hn hq hx a y).snd * g y) := by
  have h0 : IsSmoothMap (0 : Field Y → Field Y) := isSmoothMap_zero
  rw [coe_sliceOperator_of_eq_const hc', ← coe_sliceOperator_of_eq_const (q := 0) rfl hn' h0 hx',
    coe_sliceOperator_of_eq_const hc, ← coe_sliceOperator_of_eq_const (q := 0) rfl hn h0 hx]
  exact sliceOperator_conjugateField hn hu hg hg1 h h0 h0
    (fun x => Prod.ext rfl (funext fun y => (zero_mul _).symm)) hn' hx hx' hab y

omit [IsManifold (𝓡 3) ∞ Y] in
/-- A right multiplication of the spinors of a section. -/
private theorem exists_rightMul {k : Y → ℍ[ℝ]} (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ k)
    (a : Y → SpinorPair) (ha : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ a) :
    ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ fun y => WithLp.toLp 2 ((a y).fst, (a y).snd * k y) := by
  have h1 := isSmoothExtended_symm ha
  refine (contMDiff_extendedSection (w := ((extendedSection.symm a).1,
    conjugateVariation k (extendedSection.symm a).2))
      ⟨h1.1, isSmoothField_conjugateVariation hk h1.2⟩).congr fun y => ?_
  have h2 := congrArg WithLp.fst (congrFun (extendedSection.apply_symm_apply a) y)
  exact congrArg (WithLp.toLp 2) (Prod.ext h2.symm rfl)

include hu hg hg1 h in
/-- The extended Hessian at the conjugate pair is invertible if that at the pair is. -/
theorem bijective_sliceOperator_conjugateField {c c' : Field Y}
    (hc : q = fun _ => c) (hc' : q' = fun _ => c') (hq : IsSmoothMap q) (hq' : IsSmoothMap q')
    (hn' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he v)) (hx : IsSmoothField x)
    (hx' : IsSmoothField (conjugateField he u g x))
    (hb : Function.Bijective (sliceOperator (he := he) hn hq hx)) :
    Function.Bijective (sliceOperator (he := he) hn' hq' hx') := by
  have hg' (y : Y) : g y * star (g y) = 1 ∧ star (g y) * g y = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.star_mul_self, hg1]
    simp
  have key := fun a b hab y => sliceOperator_conjugateField_of_eq_const hn hu hg hg1 h hc hc' hq hq'
    hn' hx hx' (a := a) (b := b) hab y
  have hs := contMDiff_star_quaternion hg
  refine ⟨(injective_iff_map_eq_zero _).2 fun b hb0 => ?_, fun d => ?_⟩
  · set a : FrameFields he SpinorPair := .mk he _ (exists_rightMul hs b b.contMDiff)
    have hab (y : Y) : b y = WithLp.toLp 2 ((a y).fst, (a y).snd * g y) :=
      (WithLp.ofLp_injective 2) (Prod.ext rfl (by
        show (b y).snd = (b y).snd * star (g y) * g y
        rw [mul_assoc, (hg' y).2, mul_one]))
    have h1 : sliceOperator hn hq hx a = 0 := FrameFields.ext' (funext fun y => by
      have h2 := key a b hab y
      rw [hb0] at h2
      have h3 : (sliceOperator hn hq hx a y).snd * g y = 0 := (congrArg WithLp.snd h2).symm
      have h4 := congrArg (· * star (g y)) h3
      simp only [mul_assoc, (hg' y).1, mul_one, zero_mul] at h4
      exact (WithLp.ofLp_injective 2) (Prod.ext (congrArg WithLp.fst h2).symm h4))
    have h5 : a = 0 := hb.1 (h1.trans (map_zero _).symm)
    refine FrameFields.ext' (funext fun y => ?_)
    rw [hab, h5]
    exact (WithLp.ofLp_injective 2) (Prod.ext rfl (zero_mul _))
  · obtain ⟨a, ha⟩ := hb.2 (.mk he _ (exists_rightMul hs d d.contMDiff))
    refine ⟨.mk he _ (exists_rightMul hg a a.contMDiff), FrameFields.ext' (funext fun y => ?_)⟩
    rw [key a _ (fun y => rfl) y, ha]
    exact (WithLp.ofLp_injective 2) (Prod.ext rfl (by
      show (d y).snd * star (g y) * g y = (d y).snd
      rw [mul_assoc, (hg' y).2, mul_one]))

end MonopoleFloer
