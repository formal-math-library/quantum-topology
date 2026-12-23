/-
Tests for the gravitational Chern–Simons integral.
-/
import Canon.Manifold.GravitationalChernSimons
import Canon.Lemmas.Manifold.RoundSphereQuaternionFrame
import Canon.Manifold.Integral.Sanity
import Canon.Gauge.ChernSimons
import Canon.Lemmas.Gauge.ChernSimons.Complex
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Tests for the gravitational Chern–Simons integral

* The Gram–Schmidt framing and the integral are unique; the connection matrix is skew and has
  the entries `g (∇_{e i} e j, e k)`; reversing the orientation changes the sign.
* For a matrix connection with real entries the three-form is the real part of the Chern–Simons
  form of `Gauge.chernSimons`.
* On the round three-sphere the framing by the left-invariant fields `p i, p j, p k` has the
  integral `2`, and so does the framing `p i, p i + p j, p k` after Gram–Schmidt; a framing with
  a jump has no integral.
-/

namespace Manifold

open Set Metric Module
open scoped Manifold ContDiff Bundle

noncomputable section

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {f : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x}
  {e e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- The Gram–Schmidt framing of a framing is unique. -/
theorem isGramSchmidtFrame_unique (h : IsGramSchmidtFrame g f e)
    (h' : IsGramSchmidtFrame g f e') : e' = e := by
  funext i x
  exact congrFun (eq_of_orthonormal_of_mem_span
    (LinearMap.mk₂ ℝ (fun v w => g.inner x v w) (by simp) (by simp) (by simp) (by simp))
    (f := fun j => f x (EuclideanSpace.single j 1)) (e := fun j => e j x) (e' := fun j => e' j x)
    (fun i j => (h x i).1 j) (fun i j => (h' x i).1 j) (fun i => (h x i).2.1)
    (fun i => (h' x i).2.1) (fun i => (h x i).2.2) (fun i => (h' x i).2.2)) i

/-- The connection matrix has the entries `g (∇_{e i} e j, e k)`. -/
theorem frameConnectionEntry_frame
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (i j k : Fin 3) (x : M) :
    frameConnectionEntry he k j x ![e i x] = frameLeviCivitaCoeff he i j k x := by
  show (∑ l, frameLeviCivitaCoeff he l j k x • he.coeff l x) (e i x) = _
  simp [he.coeff_self (mem_univ x)]

/-- The connection matrix is skew. -/
theorem frameConnectionEntry_skew
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (j k : Fin 3) (x : M)
    (v : TangentSpace (𝓡 3) x) :
    frameConnectionEntry he j k x ![v] = -frameConnectionEntry he k j x ![v] := by
  show (∑ l, frameLeviCivitaCoeff he l k j x • he.coeff l x) v =
    -((∑ l, frameLeviCivitaCoeff he l j k x • he.coeff l x) v)
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h : frameLeviCivitaCoeff he l j k x + frameLeviCivitaCoeff he l k j x = 0 := by
    unfold frameLeviCivitaCoeff structureFunction
    rw [VectorField.mlieBracket_swap_apply (V := e k) (W := e j),
      VectorField.mlieBracket_swap_apply (V := e l) (W := e k),
      VectorField.mlieBracket_swap_apply (V := e j) (W := e l), map_neg, map_neg, map_neg]
    ring
  rw [eq_neg_of_add_eq_zero_right h, neg_mul]

variable [T2Space M] [CompactSpace M] {o : Orientation (𝓡 3) M} {r r' : ℝ}

/-- The integral is unique. -/
theorem isGravitationalChernSimons_unique (h : IsGravitationalChernSimons o g f r)
    (h' : IsGravitationalChernSimons o g f r') : r = r' := by
  obtain ⟨e, hge, he, rfl⟩ := h
  obtain ⟨e', hge', he', rfl⟩ := h'
  obtain rfl := isGramSchmidtFrame_unique hge hge'
  rfl

/-- Reversing the orientation changes the sign of the integral. -/
theorem isGravitationalChernSimons_neg_orientation :
    IsGravitationalChernSimons (-o) g f (-r) ↔ IsGravitationalChernSimons o g f r := by
  constructor
  · rintro ⟨e, hge, he, hr⟩
    rw [integral_neg_orientation] at hr
    exact ⟨e, hge, he, by linarith⟩
  · rintro ⟨e, hge, he, rfl⟩
    exact ⟨e, hge, he, by rw [integral_neg_orientation]; ring⟩

end General

section Comparison

open scoped Matrix.Norms.L2Operator

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- On the matrix of entries of a connection with real values, the three-form is the real part of
the Chern–Simons form of the connection. -/
theorem matrixChernSimonsForm_eq_re_form {G : Submonoid (Matrix (Fin 3) (Fin 3) ℂ)}
    (A : Gauge.Connection (𝓡 3) M G) (hA : ∀ x v i j, (A x v i j).im = 0) (x : M)
    (u v w : TangentSpace (𝓡 3) x) :
    matrixChernSimonsForm (fun i j y =>
      (LinearMap.toContinuousLinearMap
        (Complex.reLm ∘ₗ Matrix.entryLinearMap ℝ ℂ i j)).compContinuousAlternatingMap (A y)) x
        ![u, v, w] =
      (Gauge.chernSimons.form A x ![u, v, w]).re := by
  have hform := Gauge.Connection.csFormOf_apply Gauge.traceCLM_mul_comm (2 / 3) A x u v w
  rw [show Gauge.chernSimons.form A x ![u, v, w] =
    A.csFormOf (Gauge.traceCLM 3) (2 / 3) x ![u, v, w] from rfl, hform]
  simp only [matrixChernSimonsForm, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, wedgeOne_apply_two, wedgeOne_apply_one,
    extDeriv_comp_continuousLinearMap _ A.smooth',
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply]
  simp [Fin.sum_univ_three, Gauge.traceCLM_apply, Matrix.trace, Matrix.mul_apply, hA]
  ring

end Comparison

section Sphere


/-- In the quaternion frame of the round sphere the connection matrix is `v ↦ v × ·`: its entry
`(k, j)` is `∑ i, εᵢⱼₖ θⁱ`. -/
theorem frameConnectionEntry_quatFrame :
    frameConnectionEntry isLocalFrameOn_quatFrame =
      fun k j => quatCoform (epsVec j k) := by
  funext k j p
  refine ContinuousAlternatingMap.ext fun w => ?_
  obtain ⟨a, ha⟩ := (quatFrame p).surjective (w 0)
  have hw : w = ![quatFrame p a] := by
    funext i
    fin_cases i
    exact ha.symm
  rw [hw, quatCoform_quatFrame]
  show (∑ l, frameLeviCivitaCoeff isLocalFrameOn_quatFrame l j k p •
    isLocalFrameOn_quatFrame.coeff l p) (quatFrame p a) = _
  have hsum : quatFrame p a = ∑ l, a l • quatFrame p (EuclideanSpace.single l 1) := by
    have h := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr a
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at h
    conv_lhs => rw [← h]
    simp only [map_sum, map_smul]
  rw [hsum]
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    isLocalFrameOn_quatFrame.coeff_sum_smul (mem_univ p), frameLeviCivitaCoeff_quatFrame]
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

/-- The three-form `tr (A ∧ dA + 2/3 A ∧ A ∧ A)` of this matrix is `12 - 4 = 8` on the frame. -/
theorem matrixChernSimonsForm_quatCoform (p : RoundThree) :
    matrixChernSimonsForm (fun k j => quatCoform (epsVec j k)) p (quatTriple p) = 8 := by
  simp [matrixChernSimonsForm, Fin.sum_univ_three, wedgeOne_quatCoform_extDeriv,
    wedgeOne_quatCoform_quatCoform, epsVec]
  norm_num

/-- The quaternion framing is its own Gram–Schmidt framing for the round metric. -/
theorem isGramSchmidtFrame_quatFrame_iff
    (e : Fin 3 → (p : RoundThree) → TangentSpace (𝓡 3) p) :
    IsGramSchmidtFrame roundMetric quatFrame e ↔
      e = fun i p => quatFrame p (EuclideanSpace.single i 1) := by
  have h : IsGramSchmidtFrame roundMetric quatFrame
      fun i (p : RoundThree) => quatFrame p (EuclideanSpace.single i 1) := fun p i => by
    refine ⟨fun j => ?_, Submodule.subset_span ⟨i, mem_Iic.2 le_rfl, rfl⟩, ?_⟩
    · rw [roundMetric_inner_quatFrame, EuclideanSpace.inner_single_left, map_one, one_mul,
        PiLp.single_apply]
    · rw [roundMetric_inner_quatFrame]
      simp
  exact ⟨fun he => isGramSchmidtFrame_unique h he, fun he => he ▸ h⟩

/-- The Gram–Schmidt framing of `p i, p i + p j, p k` is `p i, p j, p k`. -/
theorem isGramSchmidtFrame_shearedFrame_iff
    (e : Fin 3 → (p : RoundThree) → TangentSpace (𝓡 3) p) :
    IsGramSchmidtFrame roundMetric shearedFrame e ↔
      e = fun i p => quatFrame p (EuclideanSpace.single i 1) := by
  have h : IsGramSchmidtFrame roundMetric shearedFrame
      fun i (p : RoundThree) => quatFrame p (EuclideanSpace.single i 1) := fun p i => by
    refine ⟨fun j => ?_, ?_, ?_⟩
    · rw [roundMetric_inner_quatFrame, EuclideanSpace.inner_single_left, map_one, one_mul,
        PiLp.single_apply]
    · have hi : shearedFrame p (EuclideanSpace.single i 1) ∈ Submodule.span ℝ
          ((fun j => shearedFrame p (EuclideanSpace.single j 1)) '' Iic i) :=
        Submodule.subset_span ⟨i, mem_Iic.2 le_rfl, rfl⟩
      have h0 : shearedFrame p (EuclideanSpace.single 0 1) ∈ Submodule.span ℝ
          ((fun j => shearedFrame p (EuclideanSpace.single j 1)) '' Iic i) :=
        Submodule.subset_span ⟨0, mem_Iic.2 (Fin.zero_le i), rfl⟩
      rw [shearedFrame_single] at hi h0
      fin_cases i
      · simpa using hi
      · have hd := sub_mem hi h0
        rw [← map_sub] at hd
        simpa using hd
      · simpa using hi
    · rw [shearedFrame_single, roundMetric_inner_quatFrame]
      fin_cases i <;> simp [EuclideanSpace.inner_single_left]
  exact ⟨fun he => isGramSchmidtFrame_unique h he, fun he => he ▸ h⟩

/-- On the round sphere with its standard orientation the integral of the quaternion framing
is `2`: the form is `8` times the volume form and the volume is `2 π²`. -/
theorem isGravitationalChernSimons_quatFrame (r : ℝ) :
    IsGravitationalChernSimons (sphereOrientation 3) roundMetric quatFrame r ↔ r = 2 := by
  have hval : 1 / (8 * Real.pi ^ 2) * integral (𝓡 3) (sphereOrientation 3)
      (matrixChernSimonsForm (frameConnectionEntry isLocalFrameOn_quatFrame)) = 2 := by
    rw [frameConnectionEntry_quatFrame, integral_eq_of_quatTriple matrixChernSimonsForm_quatCoform]
    field_simp
  constructor
  · rintro ⟨e, hge, he, rfl⟩
    obtain rfl := (isGramSchmidtFrame_quatFrame_iff e).1 hge
    exact hval
  · rintro rfl
    exact ⟨_, (isGramSchmidtFrame_quatFrame_iff _).2 rfl, isLocalFrameOn_quatFrame, hval.symm⟩

/-- For the opposite orientation the integral is `-2`. -/
theorem isGravitationalChernSimons_quatFrame_neg :
    IsGravitationalChernSimons (-sphereOrientation 3) roundMetric quatFrame (-2) :=
  isGravitationalChernSimons_neg_orientation.2 ((isGravitationalChernSimons_quatFrame 2).2 rfl)

/-- The framing that is not orthonormal has the integral of its Gram–Schmidt framing. -/
theorem isGravitationalChernSimons_shearedFrame :
    IsGravitationalChernSimons (sphereOrientation 3) roundMetric shearedFrame 2 := by
  obtain ⟨e, hge, he, hr⟩ := (isGravitationalChernSimons_quatFrame 2).2 rfl
  exact ⟨e, (isGramSchmidtFrame_shearedFrame_iff e).2
    ((isGramSchmidtFrame_quatFrame_iff e).1 hge), he, hr⟩

/-- A framing that jumps at a point has no integral, as its orthonormal framing is not
smooth. -/
theorem not_isGravitationalChernSimons_jump :
    ∃ f : (p : RoundThree) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p,
      ∀ r, ¬ IsGravitationalChernSimons (sphereOrientation 3) roundMetric f r := by
  classical
  let N : RoundThree := ⟨EuclideanSpace.single 0 1, by simp⟩
  let f : (p : RoundThree) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p := fun p =>
    if p = N then (LinearEquiv.neg ℝ).trans (quatFrame p) else quatFrame p
  refine ⟨f, ?_⟩
  rintro r ⟨e, hge, he, -⟩
  let s : RoundThree → ℝ := fun p => if p = N then -1 else 1
  have hf : ∀ (p : RoundThree) (a : EuclideanSpace ℝ (Fin 3)), f p a = s p • quatFrame p a :=
      fun p a => by
    simp only [f, s]
    split_ifs <;> simp
  have hs : ∀ p : RoundThree, s p = 1 ∨ s p = -1 := fun p => by
    simp only [s]
    split_ifs <;> simp
  have hgs : IsGramSchmidtFrame roundMetric f
      fun i (p : RoundThree) => s p • quatFrame p (EuclideanSpace.single i 1) := fun p i => by
    refine ⟨fun j => ?_, Submodule.subset_span ⟨i, mem_Iic.2 le_rfl, hf p _⟩, ?_⟩
    · beta_reduce
      rw [← map_smul, ← map_smul, roundMetric_inner_quatFrame]
      rcases hs p with h | h <;> simp [h, EuclideanSpace.inner_single_left, PiLp.single_apply]
    · beta_reduce
      rw [hf, ← map_smul, roundMetric_inner_quatFrame]
      rcases hs p with h | h <;> simp [h]
  obtain rfl := isGramSchmidtFrame_unique hgs hge
  let : Bundle.RiemannianBundle (fun p : RoundThree => TangentSpace (𝓡 3) p) :=
    ⟨roundMetric.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun p : RoundThree => TangentSpace (𝓡 3) p) := ⟨roundMetric.inner, roundMetric.contMDiff,
        fun _ _ _ => rfl⟩
  have hc : Continuous fun p : RoundThree => roundMetric.inner p
      (s p • quatFrame p (EuclideanSpace.single 0 1))
      (quatFrame p (EuclideanSpace.single 0 1)) :=
    ((contMDiffOn_univ.1 (he.contMDiffOn 0)).inner_bundle
      (contMDiff_quatFrame (EuclideanSpace.single 0 1))).continuous
  have hcs : Continuous s := hc.congr fun p => by
    rw [← map_smul, roundMetric_inner_quatFrame, real_inner_smul_left,
      EuclideanSpace.inner_single_left]
    simp
  have hpre : IsPreconnected (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isPreconnected_sphere (by rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
                              norm_num) 0 1
  have : PreconnectedSpace RoundThree := Subtype.preconnectedSpace hpre
  let Q : RoundThree := ⟨EuclideanSpace.single 1 1, by simp⟩
  have hQ : Q ≠ N := fun h => by
    simpa [Q, N] using congrArg (fun p : RoundThree => (p : EuclideanSpace ℝ (Fin 4)) 1) h
  have hN : s N = -1 := if_pos rfl
  have hQ1 : s Q = 1 := if_neg hQ
  obtain ⟨x, hx⟩ := intermediate_value_univ N Q hcs
    (show (0 : ℝ) ∈ Icc (s N) (s Q) by rw [hN, hQ1]; norm_num)
  rcases hs x with h | h <;> rw [h] at hx <;> norm_num at hx

end Sphere

end

end Manifold
