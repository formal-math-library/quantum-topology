/-
Covariant derivatives of paths of spinors on a three-manifold.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.PathSize
import Canon.Lemmas.SeibergWitten.Compactness.BaseRemainder
import Canon.Lemmas.SeibergWitten.LargeField.Setting

/-!
# Covariant derivatives of paths of spinors

Let `Y` be a three-manifold with a frame `e` and a spin-c structure given by a vector field `u`.  A
path of forms `a t` gives a connection on the spinors over `ℝ × Y`, without a component in the
direction of the time.  Its derivatives obey the rules of Leibniz, and its curvature is that of the
path.

## Main definitions

* `SeibergWitten.LargeField.covariantPath he u a i f`: the covariant derivative of a path of spinors
  in the time or along the frame.
* `SeibergWitten.LargeField.unitDeriv he i q`: the covariant derivative of a field of Clifford
  elements.

## Main results

* `SeibergWitten.LargeField.covariantPath_mul_direction`: the complex structure is parallel.
* `SeibergWitten.LargeField.covariantPath_mul_left`: the rule of Leibniz for Clifford
  multiplication.
* `SeibergWitten.LargeField.pathDeriv_inner`: the connection is metric.
* `SeibergWitten.LargeField.covariantPath_sub_comm`,
  `SeibergWitten.LargeField.covariantPath_sub_comm_time`: the curvature.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Quaternion Manifold FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A bilinear map of smooth families is a smooth family. -/
theorem isSmoothFunctionFamily_bilin {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (B : V →L[ℝ] W →L[ℝ] Z) {f : P → Y → V} {g : P → Y → W} (hf : IsSmoothFunctionFamily f)
    (hg : IsSmoothFunctionFamily g) : IsSmoothFunctionFamily fun t y => B (f t y) (g t y) :=
  (B.contMDiff.comp hf).clm_apply hg

/-- A real multiple of a smooth family is a smooth family. -/
theorem _root_.FurtherProofs.MonopoleKnot.IsSmoothFunctionFamily.const_smul {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {f : P → Y → V} (hf : IsSmoothFunctionFamily f)
    (c : ℝ) : IsSmoothFunctionFamily fun t y => c • f t y :=
  hf.clm_comp (c • .id ℝ V)

/-- The rule of Leibniz for a bilinear map. -/
theorem pathDeriv_bilin (B : V →L[ℝ] W →L[ℝ] Z) {f : ℝ → Y → V} {g : ℝ → Y → W}
    (hf : IsSmoothFunctionFamily f) (hg : IsSmoothFunctionFamily g) (i : Option (Fin 3)) :
    pathDeriv e i (fun t y => B (f t y) (g t y)) =
      fun t y => B (pathDeriv e i f t y) (g t y) + B (f t y) (pathDeriv e i g t y) := by
  funext t y
  cases i with
  | none =>
    have h := (B.hasFDerivAt.comp_hasDerivAt t (hf.differentiableAt y t).hasDerivAt).clm_apply
      (hg.differentiableAt y t).hasDerivAt
    exact h.deriv
  | some i =>
    exact frameDeriv_fun_bilin e i B ((hf.contMDiff t).mdifferentiableAt (by simp))
      ((hg.contMDiff t).mdifferentiableAt (by simp))

/-- A derivative of a path of functions depends on the functions near the point only. -/
theorem pathDeriv_congr {f g : ℝ → Y → V} {t : ℝ} {y : Y}
    (h : ∀ᶠ p in 𝓝 (t, y), f p.1 p.2 = g p.1 p.2) (i : Option (Fin 3)) :
    pathDeriv e i f t y = pathDeriv e i g t y := by
  cases i with
  | none => exact Filter.EventuallyEq.deriv_eq (h.curry_nhds.mono fun _ hs => hs.self_of_nhds)
  | some i =>
    have h1 : f t =ᶠ[𝓝 y] g t := h.curry_nhds.self_of_nhds
    simp only [pathDeriv, frameDeriv, h1.mfderiv_eq]
    rfl

variable (e) in
/-- The derivative of a constant. -/
theorem pathDeriv_const (c : V) (i : Option (Fin 3)) :
    pathDeriv e i (fun (_ : ℝ) (_ : Y) => c) = fun _ _ => 0 := by
  funext t y
  cases i with
  | none => exact deriv_const _ _
  | some i => exact frameDeriv_fun_const e i _ _

/-- The derivative of a real multiple. -/
theorem pathDeriv_const_mul (c : ℝ) {h : ℝ → Y → ℝ} (hh : IsSmoothFunctionFamily h)
    (i : Option (Fin 3)) :
    pathDeriv e i (fun t y => c * h t y) = fun t y => c * pathDeriv e i h t y := by
  simpa using pathDeriv_comp (e := e) (φ := fun x => c * x) (by fun_prop) hh i

/-- A function on `Y` as a constant path. -/
theorem isSmoothFunctionFamily_const {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {q : Y → V} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ q) :
    IsSmoothFunctionFamily fun (_ : P) y => q y :=
  hq.comp contMDiff_snd

variable [IsManifold (𝓡 3) ∞ Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The part of the connection on spinors that acts on the left, by directions of `ℝ × Y`. -/
def leftForm : Option (Fin 3) → Y → ℍ[ℝ]
  | none, _ => 0
  | some i, y => (1 / 2 : ℝ) • spinCoeff he i y

/-- The part of the connection on spinors that acts on the right, by directions of `ℝ × Y`. -/
def rightForm (a : Y → Fin 3 → ℝ) : Option (Fin 3) → Y → ℍ[ℝ]
  | none, _ => 0
  | some i, y => baseConnection he u i y - (a y i / 2) • imQ (direction he u y)

/-- The covariant derivative of a path of spinors in the time or along the frame, for the
connections of the path `a`. -/
def covariantPath (a : ℝ → Y → Fin 3 → ℝ) (i : Option (Fin 3)) (f : ℝ → Y → ℍ[ℝ]) : ℝ → Y → ℍ[ℝ] :=
  fun t y => pathDeriv e i f t y + leftForm he i y * f t y + f t y * rightForm he u (a t) i y

/-- The covariant derivative of a field of Clifford elements. -/
def unitDeriv : Option (Fin 3) → (Y → ℍ[ℝ]) → Y → ℍ[ℝ]
  | none, _, _ => 0
  | some i, q, y =>
    frameDeriv e i q y + (leftForm he (some i) y * q y - q y * leftForm he (some i) y)

variable {he u} {a : ℝ → Y → Fin 3 → ℝ} {f g : ℝ → Y → ℍ[ℝ]} {q : Y → ℍ[ℝ]}

theorem covariantPath_none (t : ℝ) (y : Y) :
    covariantPath he u a none f t y = deriv (fun s => f s y) t := by
  simp [covariantPath, leftForm, rightForm, pathDeriv]

theorem covariantPath_some (i : Fin 3) (t : ℝ) (y : Y) : covariantPath he u a (some i) f t y =
    spinorDeriv he u y (a t y) (f t y) (fun j => frameDeriv e j (f t) y) i := by
  rw [spinorDeriv_eq_covariantJet, covariantJet, covariantPath, leftForm, smul_mul_assoc]
  rfl

theorem covariantPath_congr {t : ℝ} {y : Y} (h : ∀ᶠ p in 𝓝 (t, y), f p.1 p.2 = g p.1 p.2)
    (i : Option (Fin 3)) : covariantPath he u a i f t y = covariantPath he u a i g t y := by
  rw [covariantPath, covariantPath, pathDeriv_congr h, h.self_of_nhds]

theorem contMDiff_leftForm (i : Option (Fin 3)) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (leftForm he i) := by
  cases i with
  | none => exact contMDiff_const
  | some i =>
    exact ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (contMDiff_spinCoeff i)

variable (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (ha : IsSmoothFunctionFamily a)

include hdir ha in
theorem isSmoothFunctionFamily_rightForm (i : Option (Fin 3)) :
    IsSmoothFunctionFamily fun t => rightForm he u (a t) i := by
  cases i with
  | none => exact contMDiff_const
  | some i =>
    refine IsSmoothFunctionFamily.sub
      (isSmoothFunctionFamily_const (contMDiff_baseConnection hdir i)) ?_
    exact isSmoothFunctionFamily_bilin (ContinuousLinearMap.lsmul ℝ ℝ)
      (ha.clm_comp ((1 / 2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i))
      (isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hdir)) |>.congr fun p => by
        simp [div_eq_inv_mul]
        rfl

include hdir ha in
theorem isSmoothFunctionFamily_covariantPath (i : Option (Fin 3)) (hf : IsSmoothFunctionFamily f) :
    IsSmoothFunctionFamily (covariantPath he u a i f) :=
  ((hf.pathDeriv he i).add (isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
    (isSmoothFunctionFamily_const (contMDiff_leftForm i)) hf)).add
      (isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hf
        (isSmoothFunctionFamily_rightForm hdir ha i))

theorem covariantPath_add (i : Option (Fin 3)) (hf : IsSmoothFunctionFamily f)
    (hg : IsSmoothFunctionFamily g) : covariantPath he u a i (fun t y => f t y + g t y) =
      fun t y => covariantPath he u a i f t y + covariantPath he u a i g t y := by
  funext t y
  rw [covariantPath, pathDeriv_add hf hg]
  simp only [covariantPath]
  noncomm_ring

theorem covariantPath_sum {ι : Type*} (s : Finset ι) (i : Option (Fin 3)) {f : ι → ℝ → Y → ℍ[ℝ]}
    (hf : ∀ j, IsSmoothFunctionFamily (f j)) :
    covariantPath he u a i (fun t y => ∑ j ∈ s, f j t y) =
      fun t y => ∑ j ∈ s, covariantPath he u a i (f j) t y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    funext t y
    simp [covariantPath, pathDeriv_const]
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [covariantPath_add i (hf j) (.sum hf), ih]

theorem covariantPath_smul {h : ℝ → Y → ℝ} (i : Option (Fin 3)) (hh : IsSmoothFunctionFamily h)
    (hf : IsSmoothFunctionFamily f) : covariantPath he u a i (fun t y => h t y • f t y) =
      fun t y => pathDeriv e i h t y • f t y + h t y • covariantPath he u a i f t y := by
  funext t y
  rw [covariantPath, pathDeriv_smul hh hf]
  simp only [covariantPath, mul_smul_comm, smul_mul_assoc]
  module

theorem covariantPath_const_smul (c : ℝ) (i : Option (Fin 3)) (hf : IsSmoothFunctionFamily f) :
    covariantPath he u a i (fun t y => c • f t y) =
      fun t y => c • covariantPath he u a i f t y := by
  rw [covariantPath_smul i (h := fun _ _ => c) contMDiff_const hf, pathDeriv_const]
  simp

theorem contMDiff_unitDeriv (i : Option (Fin 3)) (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (unitDeriv he i q) := by
  cases i with
  | none => exact contMDiff_const
  | some i =>
    exact (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hq).add
      ((contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (contMDiff_leftForm _) hq).sub
        (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hq (contMDiff_leftForm _)))

/-- **The rule of Leibniz for Clifford multiplication.** -/
theorem covariantPath_mul_left (i : Option (Fin 3)) (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q)
    (hf : IsSmoothFunctionFamily f) : covariantPath he u a i (fun t y => q y * f t y) =
      fun t y => unitDeriv he i q y * f t y + q y * covariantPath he u a i f t y := by
  funext t y
  have h := congrFun (congrFun (pathDeriv_bilin (e := e) (ContinuousLinearMap.mul ℝ ℍ[ℝ])
    (isSmoothFunctionFamily_const (P := ℝ) hq) hf i) t) y
  simp only [ContinuousLinearMap.mul_apply'] at h
  rw [covariantPath, h]
  cases i with
  | none =>
    simp only [covariantPath, unitDeriv, leftForm, rightForm, pathDeriv, deriv_const]
    noncomm_ring
  | some i =>
    simp only [covariantPath, unitDeriv, pathDeriv]
    noncomm_ring

variable (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn in
/-- **The complex structure is parallel.** -/
theorem covariantPath_mul_direction (i : Option (Fin 3)) (hf : IsSmoothFunctionFamily f) :
    covariantPath he u a i (fun t y => f t y * imQ (direction he u y)) =
      fun t y => covariantPath he u a i f t y * imQ (direction he u y) := by
  funext t y
  have hN : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (direction he u y) :=
    imQCLM.contMDiff.comp hdir
  have h := congrFun (congrFun (pathDeriv_bilin (e := e) (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hf
    (isSmoothFunctionFamily_const (P := ℝ) hN) i) t) y
  simp only [ContinuousLinearMap.mul_apply'] at h
  rw [covariantPath, h]
  cases i with
  | none =>
    simp only [covariantPath, leftForm, rightForm, pathDeriv, deriv_const]
    noncomm_ring
  | some i =>
    obtain ⟨hsq, hrel⟩ := direction_relations hdir
      (fun y => by simpa [dotProduct, Fin.sum_univ_three, sq] using hn y) y
    have h1 := (hrel i).1
    simp only [covariantPath, rightForm, baseConnection, pathDeriv]
    generalize imQ (direction he u y) = N at *
    generalize frameDeriv e i (fun y => imQ (direction he u y)) y = D at *
    have h2 : N * (D * N) = D := by rw [h1, mul_neg, ← mul_assoc, hsq, neg_one_mul, neg_neg]
    have h3 : D * N * N = -D := by rw [mul_assoc, hsq, mul_neg_one]
    have h4 : f t y * N * (-(1 / 2 : ℝ) • (D * N) - (a t y i / 2) • N) =
        -(1 / 2 : ℝ) • (f t y * D) + (a t y i / 2) • f t y := by
      rw [mul_assoc, mul_sub, mul_smul_comm, mul_smul_comm, h2, hsq, mul_sub, mul_smul_comm,
        mul_smul_comm]
      simp
    have h5 : f t y * (-(1 / 2 : ℝ) • (D * N) - (a t y i / 2) • N) * N =
        (1 / 2 : ℝ) • (f t y * D) + (a t y i / 2) • f t y := by
      rw [mul_assoc, sub_mul, smul_mul_assoc, smul_mul_assoc, h3, hsq, mul_sub, mul_smul_comm,
        mul_smul_comm]
      simp
    rw [h4, add_mul, add_mul, h5]
    simp only [mul_assoc]
    module

theorem leftForm_re (i : Option (Fin 3)) (y : Y) : (leftForm he i y).re = 0 := by
  cases i with
  | none => rfl
  | some i => exact (Quaternion.re_smul _ _).trans (mul_zero _)

include hdir hn in
theorem rightForm_re (a : Y → Fin 3 → ℝ) (i : Option (Fin 3)) (y : Y) :
    (rightForm he u a i y).re = 0 := by
  cases i with
  | none => rfl
  | some i =>
    have h := ((direction_relations hdir
      (fun y => by simpa [dotProduct, Fin.sum_univ_three, sq] using hn y) y).2 i).2
    simp [rightForm, h, imQ_re]

include hdir hn in
/-- **The connection is metric.** -/
theorem pathDeriv_inner (i : Option (Fin 3)) (hf : IsSmoothFunctionFamily f)
    (hg : IsSmoothFunctionFamily g) : pathDeriv e i (fun t y => ⟪f t y, g t y⟫) =
      fun t y => ⟪covariantPath he u a i f t y, g t y⟫ + ⟪f t y, covariantPath he u a i g t y⟫ := by
  funext t y
  have h := congrFun (congrFun (pathDeriv_bilin (e := e) (innerSL ℝ) hf hg i) t) y
  have h1 := leftForm_re (he := he) i y
  have h2 := rightForm_re hdir hn (a t) i y
  refine h.trans ?_
  change ⟪pathDeriv e i f t y, g t y⟫ + ⟪f t y, pathDeriv e i g t y⟫ = _
  simp only [covariantPath, inner_add_left, inner_add_right]
  have h3 : ⟪leftForm he i y * f t y, g t y⟫ + ⟪f t y, leftForm he i y * g t y⟫ = 0 := by
    simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, star_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star, h1]
    ring
  have h4 : ⟪f t y * rightForm he u (a t) i y, g t y⟫ +
      ⟪f t y, g t y * rightForm he u (a t) i y⟫ = 0 := by
    simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, star_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star, h2]
    ring
  linarith

include ha in
/-- **The curvature in the direction of the time.** -/
theorem covariantPath_sub_comm_time (k : Fin 3) (hf : IsSmoothFunctionFamily f) (t : ℝ) (y : Y) :
    covariantPath he u a none (covariantPath he u a (some k) f) t y =
      covariantPath he u a (some k) (covariantPath he u a none f) t y -
        (deriv (fun s => a s y k) t / 2) • (f t y * imQ (direction he u y)) := by
  have h1 := deriv_frameDeriv (e := e) hf k t y
  have h2 : deriv (fun s => frameDeriv e k (f s) y + leftForm he (some k) y * f s y +
      f s y * rightForm he u (a s) (some k) y) t = deriv (fun s => frameDeriv e k (f s) y) t +
        leftForm he (some k) y * deriv (fun s => f s y) t +
        (deriv (fun s => f s y) t * rightForm he u (a t) (some k) y -
          (deriv (fun s => a s y k) t / 2) • (f t y * imQ (direction he u y))) := by
    have hf' := (hf.differentiableAt y t).hasDerivAt
    have ha' : HasDerivAt (fun s => a s y k) (deriv (fun s => a s y k) t) t :=
      ((ha.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ)
        k)).differentiableAt y t).hasDerivAt
    have h3 : HasDerivAt (fun s => rightForm he u (a s) (some k) y)
        (-((deriv (fun s => a s y k) t / 2) • imQ (direction he u y))) t :=
      ((ha'.div_const 2).smul_const _).const_sub _
    have h4 := ((((hf.frameDeriv he k).differentiableAt y t).hasDerivAt.add
      (hf'.const_mul (leftForm he (some k) y))).add (hf'.mul h3)).deriv
    refine h4.trans ?_
    rw [mul_neg, mul_smul_comm, sub_eq_add_neg]
  have h3 : covariantPath he u a none f = fun t y => deriv (fun s => f s y) t :=
    funext fun t => funext fun y => covariantPath_none t y
  rw [covariantPath_none, h3]
  simp only [covariantPath, pathDeriv]
  rw [h2, h1]
  noncomm_ring

include hdir hn in
/-- **The curvature along the frame.** -/
theorem covariantPath_sub_comm (ha : IsSmoothFunctionFamily a) (k : Fin 3)
    (hf : IsSmoothFunctionFamily f) (t : ℝ) (y : Y) :
    covariantPath he u a (some (k + 1)) (covariantPath he u a (some (k + 2)) f) t y =
      covariantPath he u a (some (k + 2)) (covariantPath he u a (some (k + 1)) f) t y +
        ∑ m, structureFunction he (k + 1) (k + 2) m y • covariantPath he u a (some m) f t y +
        leftCurvature (fun i j m => structureFunction he i j m y) (fun i => spinCoeff he i y)
          (fun i j => frameDeriv e i (spinCoeff he j) y) k * f t y -
        (MonopoleFloer.starCurvature he u (a t) y k / 2) • (f t y * imQ (direction he u y)) := by
  have hn' : ∀ y, direction he u y 0 ^ 2 + direction he u y 1 ^ 2 + direction he u y 2 ^ 2 = 1 :=
    fun y => by simpa [dotProduct, Fin.sum_univ_three, sq] using hn y
  have hcomm := frameDeriv_frameDeriv_sub he (k + 1) (k + 2) (hf.contMDiff t) y
  have hR := rightCurvature_eq hdir hn' y (a t y)
    (fun i j => frameDeriv e i (fun y => a t y j) y) k
  rw [baseRemainder_eq_zero hdir hn', zero_sub] at hR
  have hP (i j : Fin 3) : frameDeriv e i (rightForm he u (a t) (some j)) y =
      frameDeriv e i (baseConnection he u j) y
        - ((a t y j / 2) • frameDeriv e i (fun y => imQ (direction he u y)) y
          + (frameDeriv e i (fun y => a t y j) y / 2) • imQ (direction he u y)) := by
    have h1 : IsSmoothFunctionFamily fun (_ : ℝ) y => imQ (direction he u y) :=
      isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hdir)
    have h2 : IsSmoothFunctionFamily fun s y => a s y j :=
      ha.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j)
    have h3 := h2.const_smul (1 / 2)
    have h4 := congrFun (congrFun (pathDeriv_sub (e := e) (isSmoothFunctionFamily_const (P := ℝ)
      (contMDiff_baseConnection hdir j)) (h3.smul h1) (some i)) t) y
    have h5 := congrFun (congrFun (pathDeriv_smul (e := e) h3 h1 (some i)) t) y
    have h6 : frameDeriv e i (fun y => (1 / 2 : ℝ) • a t y j) y =
        (1 / 2 : ℝ) • frameDeriv e i (fun y => a t y j) y :=
      frameDeriv_clm_apply e i ((1 / 2 : ℝ) • .id ℝ ℝ)
        ((h2.contMDiff t).mdifferentiableAt (by simp))
    have h7 : rightForm he u (a t) (some j) =
        fun y => baseConnection he u j y - ((1 / 2 : ℝ) • a t y j) • imQ (direction he u y) := by
      funext y
      simp only [rightForm, smul_eq_mul, div_eq_inv_mul]
      ring_nf
    simp only [pathDeriv] at h4 h5
    rw [h7, h4, h5, h6]
    simp only [smul_eq_mul]
    module
  have hd (i j : Fin 3) : covariantPath he u a (some i) (covariantPath he u a (some j) f) t y =
      frameDeriv e i (frameDeriv e j (f t)) y +
        (frameDeriv e i (leftForm he (some j)) y * f t y +
          leftForm he (some j) y * frameDeriv e i (f t) y) +
        (frameDeriv e i (f t) y * rightForm he u (a t) (some j) y +
          f t y * frameDeriv e i (rightForm he u (a t) (some j)) y) +
        leftForm he (some i) y * covariantPath he u a (some j) f t y +
        covariantPath he u a (some j) f t y * rightForm he u (a t) (some i) y := by
    have h1 := isSmoothFunctionFamily_const (P := ℝ) (contMDiff_leftForm (he := he) (some j))
    have h2 := isSmoothFunctionFamily_rightForm hdir ha (some j)
    have h3 := isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) h1 hf
    have h4 := isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hf h2
    have h5 := congrFun (congrFun (pathDeriv_add (e := e)
      ((hf.pathDeriv he (some j)).add h3) h4 (some i)) t) y
    have h6 := congrFun (congrFun (pathDeriv_add (e := e) (hf.pathDeriv he (some j)) h3
      (some i)) t) y
    have h7 := congrFun (congrFun (pathDeriv_bilin (e := e) (ContinuousLinearMap.mul ℝ ℍ[ℝ]) h1 hf
      (some i)) t) y
    have h8 := congrFun (congrFun (pathDeriv_bilin (e := e) (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hf h2
      (some i)) t) y
    rw [h6, h7, h8] at h5
    rw [covariantPath]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) h5 rfl) rfl
  have hL (i j : Fin 3) : frameDeriv e i (leftForm he (some j)) y =
      (1 / 2 : ℝ) • frameDeriv e i (spinCoeff he j) y := by
    have h := frameDeriv_clm_apply e i ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ])
      ((contMDiff_spinCoeff (he := he) j).mdifferentiableAt (x := y) (by simp))
    exact h
  have hR' : frameDeriv e (k + 1) (rightForm he u (a t) (some (k + 2))) y =
      frameDeriv e (k + 2) (rightForm he u (a t) (some (k + 1))) y +
        (∑ m, structureFunction he (k + 1) (k + 2) m y • rightForm he u (a t) (some m) y) -
        (rightForm he u (a t) (some (k + 2)) y * rightForm he u (a t) (some (k + 1)) y -
          rightForm he u (a t) (some (k + 1)) y * rightForm he u (a t) (some (k + 2)) y) -
        (1 / 2 : ℝ) • (MonopoleFloer.starCurvature he u (a t) y k • imQ (direction he u y)) := by
    rw [hP, hP, sub_eq_add_neg _ ((1 / 2 : ℝ) • _), MonopoleFloer.starCurvature, ← hR]
    simp only [rightCurvature, rightForm]
    abel
  rw [hd, hd, hL, hL, sub_eq_iff_eq_add.1 hcomm, hR', leftCurvature]
  simp only [covariantPath, pathDeriv, leftForm, Fin.sum_univ_three, mul_add, add_mul, mul_sub,
    sub_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, mul_assoc]
  module

end SeibergWitten.LargeField
