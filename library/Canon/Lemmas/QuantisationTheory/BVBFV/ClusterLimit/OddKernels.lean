/-
Kernels on pairs which are odd under horizontal reflections integrate to zero.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.LoopVanishing
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.ReflectedEdge
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.StratumParts

/-!
# Odd kernels on pairs

A product of kernels of pairs on relative positions, each odd under the reflections of horizontal
axes, integrates to zero on fewer motions than axes if its number has the parity opposite to that
of the reflections of the positions.  At a seam surface the product of the two reflections
negates horizontal motions, so it integrates to zero on one horizontal motion whatever the parity.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.integral_oddKernels_eq_zero`
* `QuantisationTheory.BVBFV.ClusterLimit.integral_oddKernels_eq_zero_of_surface`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter Module Function AngularForm BVBFV
open scoped RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n N : ℕ} {A : Coord (n + 2) →L[ℝ] Coord N} {l : Coord (n + 2) →L[ℝ] ℝ}
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The kernel `F` on the pair `p` of relative positions. -/
def kernelFactor (F : PairKernel n N) (p : Y →L[ℝ] PairSpace n) (y : Y) :
    (NormalMotions n N × Y) [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
  (F (p y)).compContinuousLinearMap
    ((ContinuousLinearMap.id ℝ (NormalMotions n N)).prodMap p)

/-- Reflections act on motions by composition. -/
def motionReflection (A : Coord (n + 2) →L[ℝ] Coord N) (a : Coord (n + 2)) :
    NormalMotions n N →L[ℝ] NormalMotions n N :=
  ContinuousLinearMap.compL ℝ (Coord N) (Coord (n + 2)) (Coord (n + 2)) (axisReflection A a)

/-- An odd kernel on a pair which is reflected by `T`. -/
theorem kernelFactor_reflect {F : PairKernel n N} (hF : IsReflectionOdd A l F) {a : Coord (n + 2)}
    (ha : l a = 0) (haA : ‖A a‖ = 1) {p : Y →L[ℝ] PairSpace n} {T : Y →L[ℝ] Y}
    (hT : ∀ y, p (T y) = (axisReflection A a (p y).1, (p y).2)) (y : Y) :
    (kernelFactor F p (T y)).compContinuousLinearMap ((motionReflection A a).prodMap T) =
      (-1 : ℝ) • kernelFactor F p y := by
  rw [neg_one_smul]
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h := congrArg (fun f => f fun i => ((v i).1, p (v i).2)) (hF a ha haA (p y))
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.neg_apply] at h
  show F (p (T y)) _ = -F (p y) _
  rw [hT]
  refine Eq.trans (congrArg _ (funext fun i => ?_)) h
  exact Prod.ext rfl (hT (v i).2)

theorem axisReflection_of_orthogonal {a x : Coord (n + 2)} (h : ⟪A a, A x⟫ = 0) :
    axisReflection A a x = x := by
  simp [axisReflection_apply, h]

/-- The horizontal vectors are combinations of horizontal orthonormal axes. -/
theorem sum_axis_of_horizontal (hl : l ≠ 0) {a : Fin (n + 1) → Coord (n + 2)}
    (ha : ∀ i, l (a i) = 0) (haA : Orthonormal ℝ fun i => A (a i)) {x : Coord (n + 2)}
    (hx : l x = 0) : x = ∑ i, ⟪A (a i), A x⟫ • a i := by
  classical
  set K := LinearMap.ker (l : Coord (n + 2) →ₗ[ℝ] ℝ)
  let v : Fin (n + 1) → K := fun i => ⟨a i, ha i⟩
  have hv : LinearIndependent ℝ v :=
    LinearIndependent.of_comp ((A : Coord (n + 2) →ₗ[ℝ] Coord N) ∘ₗ K.subtype)
      haA.linearIndependent
  have hK : finrank ℝ K = n + 1 := by
    have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero
      (f := (l : Coord (n + 2) →ₗ[ℝ] ℝ)) (fun h0 => hl (ContinuousLinearMap.ext fun x =>
        DFunLike.congr_fun h0 x))
    rw [finrank_euclideanSpace_fin] at h1
    exact Nat.succ_injective h1
  have hspan := hv.span_eq_top_of_card_eq_finrank (by simp [hK])
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (hspan ▸ Submodule.mem_top : (⟨x, hx⟩ : K) ∈ Submodule.span ℝ (range v))
  have hxw : x = ∑ i, w i • a i := by simpa [v] using (congrArg Subtype.val hw).symm
  have hcoef : ∀ i, ⟪A (a i), A x⟫ = w i := fun i => by
    rw [hxw, map_sum]
    simp [inner_sum, inner_smul_right, orthonormal_iff_ite.1 haA]
  simpa [hcoef] using hxw

variable [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y}
  [μ.IsAddHaarMeasure] {J : Type*} {d q k : ℕ}

/-- **Odd kernels integrate to zero** on fewer motions than axes, the number of kernels having
the parity opposite to that of the determinant of the reflections of the positions. -/
theorem integral_oddKernels_eq_zero (hA : A ∈ immersive) (hl : l ≠ 0) (b : Basis (Fin d) ℝ Y)
    (p : J → Y →L[ℝ] PairSpace n) (L : List J) (F : J → PairKernel n N)
    (hF : ∀ i ∈ L, IsReflectionOdd A l (F i))
    (hT : ∀ O : Coord (n + 2) →L[ℝ] Coord (n + 2), (∀ x, O (O x) = x) → (∀ x, l (O x) = l x) →
      LinearMap.det O.toLinearMap = -1 → ∃ T : Y ≃L[ℝ] Y,
        (∀ i ∈ L, ∀ y, p i (T y) = (O (p i y).1, (p i y).2)) ∧
        LinearMap.det (T : Y →L[ℝ] Y).toLinearMap = (-1) ^ k)
    (hodd : Odd (L.length + k)) (hq : q < n + 1) (c : Fin q → NormalMotions n N)
    (hint : Integrable (fun y => wedgeValue
      (L.map fun i => (⟨n + 1, kernelFactor (F i) (p i) y⟩ : HomForm (NormalMotions n N × Y)))
        (Fin.append (fun i => (c i, 0)) fun j => (0, b j))) μ) :
    ∫ y, wedgeValue
      (L.map fun i => (⟨n + 1, kernelFactor (F i) (p i) y⟩ : HomForm (NormalMotions n N × Y)))
        (Fin.append (fun i => (c i, 0)) fun j => (0, b j)) ∂μ = 0 := by
  obtain ⟨a, hal, haA⟩ := exists_horizontal_axes hA hl
  choose O R hO hR hOO hRR hleft hnormal hnorm hOA hdet using fun j =>
    exists_axis_reflection hA (haA.norm_eq_one j)
  have hR' : ∀ j, R j = axisReflection A (a j) := fun j =>
    ContinuousLinearMap.ext fun x => by rw [hR, axisReflection_apply]
  simp only [hR'] at hRR hdet
  have hRl : ∀ j x, l (axisReflection A (a j) x) = l x := fun j x => by
    simp [axisReflection_apply, hal]
  choose T hT' hTdet using fun j => hT _ (hRR j) (hRl j) (hdet j)
  set pr : Fin (n + 1) → Coord (n + 2) →L[ℝ] Coord (n + 2) := fun j =>
    ((innerSL ℝ (A (a j))).comp A).smulRight (a j)
  set S : Fin (n + 1) → Coord (n + 2) →L[ℝ] Coord (n + 2) := fun j =>
    pr j + if j = 0 then ContinuousLinearMap.id ℝ _ - ∑ i, pr i else 0
  have hpr : ∀ i j x, ⟪A (a j), A (pr i x)⟫ = if i = j then ⟪A (a j), A x⟫ else 0 :=
    fun i j x => by
    simp only [pr, ContinuousLinearMap.smulRight_apply, map_smul, inner_smul_right]
    rcases eq_or_ne i j with rfl | hij
    · simp [haA.norm_eq_one]
    · simp [hij, haA.2 hij.symm]
  have hS : ∀ i j, i ≠ j → ∀ x, axisReflection A (a j) (S i x) = S i x := fun i j hij x =>
    axisReflection_of_orthogonal (by
      simp only [S, add_apply, map_add, inner_add_right, hpr, if_neg hij, zero_add]
      split_ifs
      · simp [inner_sub_right, inner_sum, hpr]
      · simp)
  have hcomm : ∀ i j x, axisReflection A (a i) (axisReflection A (a j) x) =
      axisReflection A (a j) (axisReflection A (a i) x) := fun i j x => by
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · have h1 : ⟪A (a i), A (a j)⟫ = 0 := haA.2 hij
      have h2 : ⟪A (a j), A (a i)⟫ = 0 := haA.2 hij.symm
      simp only [axisReflection_apply, map_sub, map_smul, h1, h2, mul_zero, zero_smul, sub_zero]
      abel
  let π : Fin (n + 1) → NormalMotions n N →ₗ[ℝ] NormalMotions n N := fun j =>
    (ContinuousLinearMap.compL ℝ (Coord N) (Coord (n + 2)) (Coord (n + 2)) (S j)).toLinearMap
  have hπ : ∀ c, ∑ j, π j c = c := fun c => by
    show ∑ j, (S j).comp c = c
    ext x : 1
    simp [S, Finset.sum_add_distrib,
      apply_ite (fun f : Coord (n + 2) →L[ℝ] Coord (n + 2) => f (c x))]
  have hsign : ∀ j, (L.map fun _ => (-1 : ℝ)).prod =
      -LinearMap.det (T j : Y →L[ℝ] Y).toLinearMap := fun j => by
    rw [hTdet, List.map_const', List.prod_replicate]
    have h1 : ((-1 : ℝ) ^ L.length) * (-1) ^ k = -1 := by rw [← pow_add, hodd.neg_one_pow]
    rcases neg_one_pow_eq_or ℝ k with hk | hk <;> rw [hk] at h1 ⊢ <;> linarith
  exact integral_wedgeValue_eq_zero_of_reflections (ι := Fin (n + 1)) (by simpa using hq) π hπ
    (fun j => motionReflection A (a j))
    (fun i j hij c => ContinuousLinearMap.ext fun x => hS j i hij (c x))
    (fun i j c => ContinuousLinearMap.ext fun x => hcomm i j (c x)) T L (fun _ => n + 1)
    (fun y i => kernelFactor (F i) (p i) y) (fun _ _ => -1)
    (fun j y i hi => kernelFactor_reflect (T := (T j : Y →L[ℝ] Y)) (hF i hi) (hal j)
      (haA.norm_eq_one j) (hT' j i hi) y)
    (fun j => by rw [hTdet, abs_pow, abs_neg, abs_one, one_pow]) hsign b c hint

/-- **At a seam surface odd kernels integrate to zero on one horizontal motion**: the product of
the two reflections negates it. -/
theorem integral_oddKernels_eq_zero_of_surface (hn : n = 1) (hA : A ∈ immersive) (hl : l ≠ 0)
    (b : Basis (Fin d) ℝ Y) (p : J → Y →L[ℝ] PairSpace n) (L : List J) (F : J → PairKernel n N)
    (hF : ∀ i ∈ L, IsReflectionOdd A l (F i))
    (hT : ∀ O : Coord (n + 2) →L[ℝ] Coord (n + 2), (∀ x, O (O x) = x) → (∀ x, l (O x) = l x) →
      LinearMap.det O.toLinearMap = -1 → ∃ T : Y ≃L[ℝ] Y,
        (∀ i ∈ L, ∀ y, p i (T y) = (O (p i y).1, (p i y).2)) ∧
        LinearMap.det (T : Y →L[ℝ] Y).toLinearMap = (-1) ^ k)
    (c : Fin 1 → NormalMotions n N) (hc : ∀ x, l (c 0 x) = 0) :
    ∫ y, wedgeValue
      (L.map fun i => (⟨n + 1, kernelFactor (F i) (p i) y⟩ : HomForm (NormalMotions n N × Y)))
        (Fin.append (fun i => (c i, 0)) fun j => (0, b j)) ∂μ = 0 := by
  subst hn
  obtain ⟨a, hal, haA⟩ := exists_horizontal_axes hA hl
  choose O R hO hR hOO hRR hleft hnormal hnorm hOA hdet using fun j =>
    exists_axis_reflection hA (haA.norm_eq_one j)
  have hR' : ∀ j, R j = axisReflection A (a j) := fun j =>
    ContinuousLinearMap.ext fun x => by rw [hR, axisReflection_apply]
  simp only [hR'] at hRR hdet
  have hRl : ∀ j x, l (axisReflection A (a j) x) = l x := fun j x => by
    simp [axisReflection_apply, hal]
  choose T hT' hTdet using fun j => hT _ (hRR j) (hRl j) (hdet j)
  set U : Y ≃L[ℝ] Y := (T 0).trans (T 1)
  set Rc := (motionReflection A (a 1)).comp (motionReflection A (a 0))
  have hU : LinearMap.det (U : Y →L[ℝ] Y).toLinearMap = 1 := by
    show LinearMap.det ((T 1 : Y →L[ℝ] Y).toLinearMap ∘ₗ (T 0 : Y →L[ℝ] Y).toLinearMap) = 1
    rw [LinearMap.det_comp, hTdet, hTdet, ← mul_pow]
    simp
  have hneg : ∀ x, l x = 0 → axisReflection A (a 1) (axisReflection A (a 0) x) = -x :=
      fun x hx => by
    have h01 : ⟪A (a 0), A (a 1)⟫ = 0 := haA.2 (by decide)
    have h10 : ⟪A (a 1), A (a 0)⟫ = 0 := haA.2 (by decide)
    have hsum := sum_axis_of_horizontal hl hal haA hx
    rw [Fin.sum_univ_two] at hsum
    simp only [axisReflection_apply, map_sub, map_smul, h10, mul_zero, zero_smul, sub_zero]
    linear_combination (norm := module) (2 : ℝ) • hsum
  have hodd : ∀ y, wedgeValue (L.map fun i => (⟨1 + 1, kernelFactor (F i) (p i) (U y)⟩ :
        HomForm (NormalMotions 1 N × Y))) (Fin.append (fun i => (c i, 0)) fun j => (0, b j)) =
      -wedgeValue (L.map fun i => (⟨1 + 1, kernelFactor (F i) (p i) y⟩ :
        HomForm (NormalMotions 1 N × Y))) (Fin.append (fun i => (c i, 0)) fun j => (0, b j)) :=
    fun y => by
    have h := wedgeValue_reflect (R := Rc) (T := U) L (fun _ => 1 + 1)
      (fun y i => kernelFactor (F i) (p i) y) (fun _ => (1 : ℝ)) y (fun i hi => ?_) b c
    · rw [hU, one_mul, List.map_const', List.prod_replicate, one_pow, one_mul] at h
      rw [← h]
      obtain ⟨Ω, hΩ⟩ := exists_alternatingMap_eq_wedgeValue (L.map fun i =>
        (⟨1 + 1, kernelFactor (F i) (p i) (U y)⟩ : HomForm (NormalMotions 1 N × Y))) (1 + d)
      have hlin : ∀ r : NormalMotions 1 N, wedgeValue
          (L.map fun i => (⟨1 + 1, kernelFactor (F i) (p i) (U y)⟩ :
            HomForm (NormalMotions 1 N × Y)))
          (Fin.append (fun _ : Fin 1 => (r, 0)) fun j => (0, b j)) = motionPart Ω b fun _ => r :=
        fun r => (hΩ _).symm
      have hcc : c = fun _ => c 0 := funext fun i => by rw [Subsingleton.elim i 0]
      have hRc : Rc (c 0) = -c 0 := ContinuousLinearMap.ext fun x => by
        show axisReflection A (a 1) (axisReflection A (a 0) (c 0 x)) = _
        rw [hneg _ (hc x)]
        rfl
      conv_lhs => rw [hcc]
      conv_rhs => rw [hcc]
      simp only [hRc, hlin]
      rw [show (fun _ : Fin 1 => -c 0) = update (fun _ : Fin 1 => c 0) 0 ((-1 : ℝ) • c 0) from
        funext fun i => by rw [Subsingleton.elim i 0]; simp, MultilinearMap.map_update_smul]
      simp
    · have h0 := kernelFactor_reflect (T := (T 0 : Y →L[ℝ] Y)) (hF i hi) (hal 0)
        (haA.norm_eq_one 0) (hT' 0 i hi) y
      have h1 := kernelFactor_reflect (T := (T 1 : Y →L[ℝ] Y)) (hF i hi) (hal 1)
        (haA.norm_eq_one 1) (hT' 1 i hi) (T 0 y)
      show (kernelFactor (F i) (p i) (T 1 (T 0 y))).compContinuousLinearMap _ = _
      rw [show Rc.prodMap (U : Y →L[ℝ] Y) = ((motionReflection A (a 1)).prodMap
        (T 1 : Y →L[ℝ] Y)).comp ((motionReflection A (a 0)).prodMap (T 0 : Y →L[ℝ] Y)) from rfl]
      refine ContinuousAlternatingMap.ext fun v => ?_
      have e1 := congrArg (fun f => f (((motionReflection A (a 0)).prodMap
        (T 0 : Y →L[ℝ] Y)) ∘ v)) h1
      have e0 := congrArg (fun f => f v) h0
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, neg_one_mul, one_mul] at e0 e1 ⊢
      exact (e1.trans (congrArg Neg.neg e0)).trans (neg_neg _)
  let Ue : Y ≃ᵐ Y := U.toHomeomorph.toMeasurableEquiv
  have hpres : MeasurePreserving Ue μ μ := by
    refine ⟨Ue.measurable, ?_⟩
    show μ.map (U : Y →L[ℝ] Y).toLinearMap = μ
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar μ (by rw [hU]; exact one_ne_zero), hU,
      inv_one, abs_one, ENNReal.ofReal_one, one_smul]
  refine self_eq_neg.1 ?_
  rw [← integral_neg]
  conv_lhs => rw [← hpres.integral_comp']
  exact integral_congr_ae (Eventually.of_forall hodd)

end QuantisationTheory.BVBFV.ClusterLimit

end
