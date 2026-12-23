/-
Exact two-forms of the flat three-torus and its restricted perturbation space.
-/
import Canon.Lemmas.SeibergWitten.TorusClosedForms
import Canon.Lemmas.Manifold.TorusSobolevCoefficients
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Exact two-forms of the flat three-torus

On the flat three-torus with its coordinate frame, a two-form is given by its three components
`c i`, its values on the coordinate fields `e (i + 1), e (i + 2)`, and the exterior derivative
of a one-form `a` has the components of the curl of `a`.  Hodge theory is explicit in Fourier
coefficients: a square integrable divergence free vector field `b` is the curl of a vector field
of class `L²_1` exactly when its integral vanishes, the solution having the coefficients
`n × b̂ n / (2 π |n|²)` up to the sign and the exchange of cosine and sine coefficients.

For the spin-c structure of a vector field `u` whose base gauge field `A₀` has a closed curvature
form `F_{A₀} = i F` of class `L²`, the restricted perturbation space consists of the closed
two-forms `η` such that the de Rham class of `η + F` is not zero: those for which `η + F` has a
non-zero period.  For a coordinate field the base gauge field is flat, the class `c(σ)`
vanishes, and these are the closed two-forms with a non-zero period.

## Main results

* `Manifold.FlatTorus.exists_frameSobolevJets_curl_eq_iff`: a square integrable divergence free
  vector field on the flat three-torus is the curl of a field of class `L²_1` if and only if its
  integral vanishes.
* `Manifold.frameTwoForm_components`: every two-form on a three-manifold with a frame is the form
  `Manifold.frameTwoForm` of its components.
* `SeibergWitten.mem_restrictedPerturbations_torusFrame_iff_of_closed`: for a vector field
  whose base gauge field has a closed curvature form `F_{A₀} = i F` of class `L²`, a two-form
  `η` is a restricted perturbation if and only if it is a closed two-form of class `L²_k` and
  one of the periods of `η + F` is not zero.
* `SeibergWitten.frameTwoForm_mem_restrictedPerturbations_torusFrame_iff`: for a coordinate
  field the two-form with components `c` is a restricted perturbation if and only if it is a
  closed two-form of class `L²_k` and the integral of one of its components is not zero.
* `SeibergWitten.mem_restrictedPerturbations_torusFrame_iff`: the same for every two-form, so
  that the wall is the space of closed two-forms with vanishing periods.
* `SeibergWitten.integral_add_smul_torusFrame`: the periods are affine along a segment of closed
  two-forms.
* `SeibergWitten.exists_forall_segment_ne`: two points of `ℝ³` other than `p` are joined by a
  polygonal path of two segments which avoids `p`; so the complement of a wall of codimension
  three is connected.
-/

open scoped Manifold ContDiff Real
open Set Manifold MeasureTheory Manifold.FlatTorus

noncomputable section

namespace Manifold

section Components

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- Every two-form on a three-manifold with a frame is the form `Manifold.frameTwoForm` of its
components: its values on the pairs `e (i + 1), e (i + 2)` of frame fields. -/
theorem frameTwoForm_components (he : IsLocalFrameOn I E ∞ e univ)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    frameTwoForm he (fun x i => η x ![e (i + 1) x, e (i + 2) x]) = η := by
  funext x
  have hswap : ∀ a b : TangentSpace I x, η x ![a, b] = -η x ![b, a] := by
    intro a b
    have h := (η x).map_swap ![b, a] (i := 0) (j := 1) (by decide)
    have h2 : ![b, a] ∘ (Equiv.swap (0 : Fin 2) 1) = ![a, b] := by
      funext i
      fin_cases i <;> simp
    rw [h2] at h
    exact h
  have hself : ∀ a : TangentSpace I x, η x ![a, a] = 0 := by
    intro a
    have h := hswap a a
    linarith
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  refine Module.Basis.ext_alternating (he.toBasisAt (mem_univ x)) fun v _ => ?_
  have hv : (fun i => he.toBasisAt (mem_univ x) (v i)) = ![e (v 0) x, e (v 1) x] := by
    funext i
    fin_cases i <;> simp
  rw [hv, ContinuousAlternatingMap.coe_toAlternatingMap,
    ContinuousAlternatingMap.coe_toAlternatingMap, frameTwoForm_apply, Fin.sum_univ_three]
  generalize v 0 = j
  generalize v 1 = l
  fin_cases j <;> fin_cases l <;> simp [hself] <;> exact (hswap _ _).symm

end Components

namespace FlatTorus

/-- The square of the supremum norm of a finite family of real numbers is at most the sum of
their squares. -/
theorem norm_sq_le_sum_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) : ‖v‖ ^ 2 ≤ ∑ i, v i ^ 2 := by
  have h0 : (0 : ℝ) ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h1 : ‖v‖ ≤ Real.sqrt (∑ i, v i ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => v i ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  calc ‖v‖ ^ 2 ≤ Real.sqrt (∑ i, v i ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = ∑ i, v i ^ 2 := Real.sq_sqrt h0

/-- The Fourier multiplier which inverts the curl on divergence free fields: the vector
`n × C / (2 π |n|²)`, which is `0` for `n = 0`. -/
def curlInverse (n : Fin 3 → ℤ) (C : Fin 3 → ℝ) : Fin 3 → ℝ := fun i =>
  ((n (i + 1) : ℝ) * C (i + 2) - (n (i + 2) : ℝ) * C (i + 1)) / (2 * π * ∑ j, (n j : ℝ) ^ 2)

/-- The multiplier `Manifold.FlatTorus.curlInverse` is odd in the frequency. -/
theorem curlInverse_neg (n : Fin 3 → ℤ) (C : Fin 3 → ℝ) :
    curlInverse (-n) C = -curlInverse n C := by
  funext i
  simp only [curlInverse, Pi.neg_apply, Int.cast_neg, neg_sq]
  ring

/-- The multiplier `Manifold.FlatTorus.curlInverse` is linear in the vector. -/
theorem curlInverse_neg_right (n : Fin 3 → ℤ) (C : Fin 3 → ℝ) :
    curlInverse n (-C) = -curlInverse n C := by
  funext i
  simp only [curlInverse, Pi.neg_apply]
  ring

/-- The estimate of one derivative for the multiplier `Manifold.FlatTorus.curlInverse`. -/
theorem sum_sq_mul_norm_sq_curlInverse_le (n : Fin 3 → ℤ) (C : Fin 3 → ℝ) :
    (∑ j, (n j : ℝ) ^ 2) * ‖curlInverse n C‖ ^ 2 ≤ 3 * ‖C‖ ^ 2 := by
  set N : ℝ := ∑ j, (n j : ℝ) ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hC : ∀ i, C i ^ 2 ≤ ‖C‖ ^ 2 := fun i => by
    have h := norm_le_pi_norm C i
    rw [Real.norm_eq_abs] at h
    calc C i ^ 2 = |C i| ^ 2 := (sq_abs _).symm
      _ ≤ ‖C‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  have hn : ∀ i, (n i : ℝ) ^ 2 ≤ N := fun i =>
    Finset.single_le_sum (f := fun j => (n j : ℝ) ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  have hcomp : ∀ i, N * curlInverse n C i ^ 2 ≤ ‖C‖ ^ 2 := by
    intro i
    rcases hN0.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
      exact sq_nonneg _
    · have h1 : (n (i + 1) : ℝ) ^ 2 * C (i + 2) ^ 2 ≤ N * ‖C‖ ^ 2 :=
        mul_le_mul (hn (i + 1)) (hC (i + 2)) (sq_nonneg _) hN0
      have h2 : (n (i + 2) : ℝ) ^ 2 * C (i + 1) ^ 2 ≤ N * ‖C‖ ^ 2 :=
        mul_le_mul (hn (i + 2)) (hC (i + 1)) (sq_nonneg _) hN0
      have hnum : ((n (i + 1) : ℝ) * C (i + 2) - (n (i + 2) : ℝ) * C (i + 1)) ^ 2 ≤
          4 * N * ‖C‖ ^ 2 := by
        nlinarith [sq_nonneg ((n (i + 1) : ℝ) * C (i + 2) + (n (i + 2) : ℝ) * C (i + 1))]
      have hpi : (1 : ℝ) ≤ π ^ 2 := by nlinarith [Real.two_le_pi]
      have heq : N * curlInverse n C i ^ 2 =
          ((n (i + 1) : ℝ) * C (i + 2) - (n (i + 2) : ℝ) * C (i + 1)) ^ 2 / (4 * π ^ 2 * N) := by
        simp only [curlInverse, ← hN]
        field_simp
        ring
      rw [heq, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ‖C‖, mul_nonneg hpos.le (sq_nonneg ‖C‖),
        mul_nonneg (mul_nonneg hpos.le (sq_nonneg ‖C‖)) (sub_nonneg.2 hpi)]
  calc N * ‖curlInverse n C‖ ^ 2 ≤ N * ∑ i, curlInverse n C i ^ 2 :=
        mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq _) hN0
    _ = ∑ i, N * curlInverse n C i ^ 2 := Finset.mul_sum _ _ _
    _ ≤ ∑ _i : Fin 3, ‖C‖ ^ 2 := Finset.sum_le_sum fun i _ => hcomp i
    _ = 3 * ‖C‖ ^ 2 := by simp

/-- The multiplier `Manifold.FlatTorus.curlInverse` is bounded. -/
theorem norm_sq_curlInverse_le (n : Fin 3 → ℤ) (C : Fin 3 → ℝ) :
    ‖curlInverse n C‖ ^ 2 ≤ 3 * ‖C‖ ^ 2 := by
  by_cases hn : n = 0
  · have h0 : curlInverse n C = 0 := by
      funext i
      simp [curlInverse, hn]
    rw [h0, norm_zero]
    nlinarith [sq_nonneg ‖C‖]
  · have h1 : (1 : ℝ) ≤ ∑ j, (n j : ℝ) ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
      have h3 : (1 : ℤ) ≤ n i ^ 2 := by
        have h4 : n i ≠ 0 := hi
        have h5 : 0 < n i ^ 2 := by positivity
        omega
      have h2 : (1 : ℤ) ≤ ∑ j, n j ^ 2 :=
        le_trans h3 (Finset.single_le_sum (f := fun j => n j ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ i))
      exact_mod_cast h2
    calc ‖curlInverse n C‖ ^ 2 ≤ (∑ j, (n j : ℝ) ^ 2) * ‖curlInverse n C‖ ^ 2 :=
          le_mul_of_one_le_left (sq_nonneg _) h1
      _ ≤ 3 * ‖C‖ ^ 2 := sum_sq_mul_norm_sq_curlInverse_le n C

/-- The multiplier `Manifold.FlatTorus.curlInverse` inverts the curl on the vectors orthogonal
to a nonzero frequency. -/
theorem curl_curlInverse {n : Fin 3 → ℤ} (hn : n ≠ 0) {C : Fin 3 → ℝ}
    (hdiv : ∑ j, (n j : ℝ) * C j = 0) (i : Fin 3) :
    2 * π * ((n (i + 1) : ℝ) * curlInverse n C (i + 2)
      - (n (i + 2) : ℝ) * curlInverse n C (i + 1)) = -C i := by
  have hN : (∑ j, (n j : ℝ) ^ 2) ≠ 0 := by
    intro h0
    refine hn (funext fun j => ?_)
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ((n j : ℝ)))).1 h0 j
      (Finset.mem_univ j)
    have h2 : (n j : ℝ) = 0 := by simpa using h1
    exact_mod_cast h2
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  rw [Fin.sum_univ_three] at hdiv hN
  fin_cases i <;>
  · simp only [curlInverse, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, zero_add, Fin.reduceAdd]
    field_simp
    first
    | linear_combination (n 0 : ℝ) * hdiv
    | linear_combination (n 1 : ℝ) * hdiv
    | linear_combination (n 2 : ℝ) * hdiv

section Coefficients

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The cosine coefficients of a difference. -/
theorem cosCoeff_sub {F G : FlatTorus d → V} (hF : MemLp F 2 (haar d)) (hG : MemLp G 2 (haar d))
    (n : Fin d → ℤ) : cosCoeff n (fun q => F q - G q) = cosCoeff n F - cosCoeff n G := by
  unfold cosCoeff
  rw [← integral_sub (integrable_re_torusPhase_smul hF n) (integrable_re_torusPhase_smul hG n)]
  simp only [smul_sub]

/-- The sine coefficients of a difference. -/
theorem sinCoeff_sub {F G : FlatTorus d → V} (hF : MemLp F 2 (haar d)) (hG : MemLp G 2 (haar d))
    (n : Fin d → ℤ) : sinCoeff n (fun q => F q - G q) = sinCoeff n F - sinCoeff n G := by
  unfold sinCoeff
  rw [← integral_sub (integrable_im_torusPhase_smul hF n) (integrable_im_torusPhase_smul hG n)]
  simp only [smul_sub]

/-- The cosine coefficients of a component of a vector valued function are the components of
its cosine coefficients. -/
theorem cosCoeff_comp_apply {m : ℕ} {F : FlatTorus d → Fin m → ℝ} (hF : MemLp F 2 (haar d))
    (n : Fin d → ℤ) (l : Fin m) : cosCoeff n (fun q => F q l) = cosCoeff n F l :=
  cosCoeff_clm_comp (ContinuousLinearMap.proj l : (Fin m → ℝ) →L[ℝ] ℝ) hF n

/-- The sine coefficients of a component of a vector valued function are the components of its
sine coefficients. -/
theorem sinCoeff_comp_apply {m : ℕ} {F : FlatTorus d → Fin m → ℝ} (hF : MemLp F 2 (haar d))
    (n : Fin d → ℤ) (l : Fin m) : sinCoeff n (fun q => F q l) = sinCoeff n F l :=
  sinCoeff_clm_comp (ContinuousLinearMap.proj l : (Fin m → ℝ) →L[ℝ] ℝ) hF n

end Coefficients

/-- **The curl equation on the flat three-torus.**  Let `b` be a square integrable vector field
on the flat three-torus which is divergence free: its cosine and sine coefficients are
orthogonal to the frequencies.  There is a vector field `a` of class `L²_1` with `curl a = b`
almost everywhere, the curl being taken on the weak derivatives, if and only if the integral of
`b` over the torus vanishes. -/
theorem exists_frameSobolevJets_curl_eq_iff {b : FlatTorus 3 → Fin 3 → ℝ} (hb : MemLp b 2 (haar 3))
    (hdiv : ∀ n : Fin 3 → ℤ, ∑ i, (n i : ℝ) * cosCoeff n b i = 0 ∧
      ∑ i, (n i : ℝ) * sinCoeff n b i = 0) :
    (∃ a : ↥(frameSobolevJets (Fin 3 → ℝ) (isLocalFrameOn_torusFrame (d := 3))),
      ∀ᵐ q ∂frameVolume (torusFrame (d := 3)), ∀ i : Fin 3,
        (a.1 q).2 (i + 1) (i + 2) - (a.1 q).2 (i + 2) (i + 1) = b q i) ↔
      ∫ q, b q ∂haar 3 = 0 := by
  have hbi : ∀ i, MemLp (fun q => b q i) 2 (haar 3) := fun i => memLp_pi_iff.1 hb i
  constructor
  · rintro ⟨a, ha⟩
    have key : ∀ m l : Fin 3,
        Integrable (fun q => (a.1 q).2 m l) (frameVolume (torusFrame (d := 3))) ∧
        ∫ q, (a.1 q).2 m l ∂frameVolume (torusFrame (d := 3)) = 0 := by
      intro m l
      obtain ⟨h1, h2⟩ := integral_frameSobolevJets_snd_torusFrame
        (frameSobolevJetsMap isLocalFrameOn_torusFrame
          (ContinuousLinearMap.proj l : (Fin 3 → ℝ) →L[ℝ] ℝ) a) m
      have hcongr : (fun q => ((frameSobolevJetsMap isLocalFrameOn_torusFrame
          (ContinuousLinearMap.proj l : (Fin 3 → ℝ) →L[ℝ] ℝ) a).1 q).2 m)
          =ᵐ[frameVolume (torusFrame (d := 3))] fun q => (a.1 q).2 m l := by
        filter_upwards [frameSobolevJetsMap_ae isLocalFrameOn_torusFrame
          (ContinuousLinearMap.proj l : (Fin 3 → ℝ) →L[ℝ] ℝ) a] with q hq
        rw [hq]
        rfl
      exact ⟨h1.congr hcongr, by rw [← integral_congr_ae hcongr]; exact h2⟩
    have hcomp : ∀ i, ∫ q, b q i ∂haar 3 = 0 := by
      intro i
      rw [← frameVolume_torusFrame_eq_haar]
      have h0 : ∀ᵐ q ∂frameVolume (torusFrame (d := 3)),
          (a.1 q).2 (i + 1) (i + 2) - (a.1 q).2 (i + 2) (i + 1) = b q i := by
        filter_upwards [ha] with q hq using hq i
      rw [← integral_congr_ae h0, integral_sub (key _ _).1 (key _ _).1, (key _ _).2,
        (key _ _).2, sub_zero]
    funext i
    rw [eval_integral fun i => (hbi i).integrable (by norm_num), hcomp i, Pi.zero_apply]
  · intro h0
    have hbessel := summable_norm_sq_cosCoeff_add_sinCoeff hb
    set Ac : (Fin 3 → ℤ) → Fin 3 → ℝ := fun n => curlInverse n (sinCoeff n b) with hAc
    set As : (Fin 3 → ℤ) → Fin 3 → ℝ := fun n => -curlInverse n (cosCoeff n b) with hAs
    have hsum : Summable fun n => ‖Ac n‖ ^ 2 + ‖As n‖ ^ 2 := by
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (hbessel.mul_left 3)
      have h1 := norm_sq_curlInverse_le n (sinCoeff n b)
      have h2 := norm_sq_curlInverse_le n (cosCoeff n b)
      simp only [hAc, hAs, norm_neg]
      linarith
    have heven : ∀ n, Ac (-n) = Ac n := by
      intro n
      simp only [hAc, sinCoeff_neg, curlInverse_neg, curlInverse_neg_right, neg_neg]
    have hodd : ∀ n, As (-n) = -As n := by
      intro n
      simp only [hAs, cosCoeff_neg, curlInverse_neg]
    obtain ⟨a, ha2, hacoeff⟩ := exists_memLp_cosCoeff_sinCoeff_eq hsum heven hodd
    have haS : MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := 3)) 1 a := by
      rw [memFrameL2Sobolev_one_torusFrame_iff_summable_coeff]
      refine ⟨ha2, Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (hbessel.mul_left 3)⟩
      · exact mul_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _) (by positivity)
      · rw [(hacoeff n).1, (hacoeff n).2]
        have h1 := sum_sq_mul_norm_sq_curlInverse_le n (sinCoeff n b)
        have h2 := sum_sq_mul_norm_sq_curlInverse_le n (cosCoeff n b)
        simp only [hAc, hAs, norm_neg, mul_add]
        linarith
    obtain ⟨-, G, hG⟩ := haS
    have hG2 : ∀ j, MemLp (G j) 2 (haar 3) := fun j => by
      have h := (hG j).2
      rw [← frameVolume_torusFrame_eq_haar]
      exact h
    have hGl : ∀ j l, MemLp (fun q => G j q l) 2 (haar 3) := fun j l => memLp_pi_iff.1 (hG2 j) l
    have hGc : ∀ j n, cosCoeff n (G j) = (2 * π * n j) • As n := fun j n => by
      rw [cosCoeff_of_isWeakFrameDeriv (hG j).1 n, (hacoeff n).2]
    have hGs : ∀ j n, sinCoeff n (G j) = -((2 * π * n j) • Ac n) := fun j n => by
      rw [sinCoeff_of_isWeakFrameDeriv (hG j).1 n, (hacoeff n).1]
    set D : FlatTorus 3 → Fin 3 → ℝ :=
      fun q i => G (i + 1) q (i + 2) - G (i + 2) q (i + 1) - b q i with hD
    have hcurl : ∀ i, MemLp (fun q => G (i + 1) q (i + 2) - G (i + 2) q (i + 1)) 2 (haar 3) :=
      fun i => (hGl _ _).sub (hGl _ _)
    have hD2 : MemLp D 2 (haar 3) := memLp_pi_iff.2 fun i => (hcurl i).sub (hbi i)
    have hDzero : D =ᵐ[haar 3] 0 := by
      refine ae_eq_zero_of_coeff_eq_zero hD2 fun n => ?_
      have hc : ∀ i, cosCoeff n D i = 2 * π * ((n (i + 1) : ℝ) * As n (i + 2)
          - (n (i + 2) : ℝ) * As n (i + 1)) - cosCoeff n b i := by
        intro i
        rw [← cosCoeff_comp_apply hD2, ← cosCoeff_comp_apply hb]
        simp only [hD]
        rw [cosCoeff_sub (hcurl i) (hbi i), cosCoeff_sub (hGl _ _) (hGl _ _),
          cosCoeff_comp_apply (hG2 _), cosCoeff_comp_apply (hG2 _), hGc, hGc]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      have hs : ∀ i, sinCoeff n D i = -(2 * π * ((n (i + 1) : ℝ) * Ac n (i + 2)
          - (n (i + 2) : ℝ) * Ac n (i + 1))) - sinCoeff n b i := by
        intro i
        rw [← sinCoeff_comp_apply hD2, ← sinCoeff_comp_apply hb]
        simp only [hD]
        rw [sinCoeff_sub (hcurl i) (hbi i), sinCoeff_sub (hGl _ _) (hGl _ _),
          sinCoeff_comp_apply (hG2 _), sinCoeff_comp_apply (hG2 _), hGs, hGs]
        simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        ring
      by_cases hn : n = 0
      · subst hn
        refine ⟨funext fun i => ?_, funext fun i => ?_⟩
        · rw [hc, cosCoeff_zero, h0]
          simp
        · rw [hs, sinCoeff_zero]
          simp
      · refine ⟨funext fun i => ?_, funext fun i => ?_⟩
        · rw [hc, Pi.zero_apply]
          have h := curl_curlInverse hn (hdiv n).1 i
          simp only [hAs, Pi.neg_apply]
          linear_combination -h
        · rw [hs, Pi.zero_apply]
          have h := curl_curlInverse hn (hdiv n).2 i
          simp only [hAc]
          linear_combination -h
    have hmem : MemLp (fun q => (a q, fun j => G j q)) 2 (frameVolume (torusFrame (d := 3))) := by
      rw [frameVolume_torusFrame_eq_haar]
      exact memLp_prod_iff.mpr ⟨ha2, memLp_pi_iff.mpr fun j => hG2 j⟩
    have hae := hmem.coeFn_toLp
    have hDz : ∀ᵐ q ∂frameVolume (torusFrame (d := 3)), D q = 0 := by
      rw [frameVolume_torusFrame_eq_haar]
      exact hDzero
    refine ⟨⟨hmem.toLp _, fun i => ?_⟩, ?_⟩
    · refine (hG i).1.congr ?_ ?_
      · filter_upwards [hae] with x hx
        rw [hx]
      · filter_upwards [hae] with x hx
        rw [hx]
    · filter_upwards [hae, hDz] with q hq hq0 i
      rw [hq]
      have h := congrFun hq0 i
      simp only [hD, Pi.zero_apply] at h
      linarith

end FlatTorus

end Manifold

namespace SeibergWitten

/-- Closed two-forms of the flat three-torus in cosine and sine coefficients: the components `c`
of a closed two-form of class `L²_k` are square integrable, and their cosine and sine
coefficients are orthogonal to the frequencies. -/
theorem sum_mul_coeff_eq_zero_of_frameTwoForm_mem_closedTwoForms
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ}
    {k : ℕ} {c : FlatTorus 3 → Fin 3 → ℝ} (hcl : frameTwoForm he c ∈ closedTwoForms he k) :
    MemLp c 2 (haar 3) ∧ ∀ n : Fin 3 → ℤ, ∑ i, (n i : ℝ) * cosCoeff n c i = 0 ∧
      ∑ i, (n i : ℝ) * sinCoeff n c i = 0 := by
  obtain ⟨hS, hdivC⟩ := (frameTwoForm_mem_closedTwoForms_torusFrame_iff he k c).1 hcl
  have hci : ∀ i, MemLp (fun q => c q i) 2 (haar 3) := fun i => (hS i).1
  have hc : MemLp c 2 (haar 3) := memLp_pi_iff.2 hci
  refine ⟨hc, fun n => ?_⟩
  have hgoal : ∑ i, (n i : ℂ) *
      UnitAddTorus.mFourierCoeff (fun q : FlatTorus 3 => (c q i : ℂ)) n =
      ((∑ i, (n i : ℝ) * cosCoeff n (fun q => c q i) : ℝ) : ℂ) -
        Complex.I * ((∑ i, (n i : ℝ) * sinCoeff n (fun q => c q i) : ℝ) : ℂ) := by
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mFourierCoeff_ofReal_eq_cosCoeff_sub (hci i) n]
    ring
  have h := hdivC n
  rw [hgoal] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re, Complex.sub_im,
    Complex.mul_im, one_mul, zero_add, zero_sub, neg_eq_zero, Complex.zero_im] at hre him
  simp only [← cosCoeff_comp_apply hc, ← sinCoeff_comp_apply hc]
  exact ⟨hre, him⟩

/-- **The restricted perturbation space of the flat three-torus, any spin-c structure.**  Let
`u` be a vector field on the flat three-torus such that the curvature form `F = F_{A₀} / i` of
the base gauge field of its spin-c structure, with components `F (e (i + 1), e (i + 2))` in the
coordinate frame, is a closed two-form of class `L²`.  The two-form with components `c` is a
restricted perturbation if and only if it is a closed two-form of class `L²_k` and one of the
periods of the form with components `c + F` is not zero: a closed form of class `L²` is the
exterior derivative of a one-form of class `L²_1` exactly when its three periods, the integrals
of its components, vanish. -/
theorem frameTwoForm_mem_restrictedPerturbations_torusFrame_iff_of_closed
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (u : (x : FlatTorus 3) → TangentSpace (𝓡 3) x) (k : ℕ)
    (hF : frameTwoForm he (fun x i => curvature he u x 0 0 (i + 1) (i + 2)) ∈
      closedTwoForms he 0) (c : FlatTorus 3 → Fin 3 → ℝ) :
    frameTwoForm he c ∈ restrictedPerturbations he u k ↔
      frameTwoForm he c ∈ closedTwoForms he k ∧
        ∃ i, ∫ q, (c q i + curvature he u q 0 0 (i + 1) (i + 2)) ∂haar 3 ≠ 0 := by
  refine and_congr_right fun hcl => ?_
  obtain ⟨hc, hdivc⟩ := sum_mul_coeff_eq_zero_of_frameTwoForm_mem_closedTwoForms hcl
  obtain ⟨hf, hdivf⟩ := sum_mul_coeff_eq_zero_of_frameTwoForm_mem_closedTwoForms hF
  set f : FlatTorus 3 → Fin 3 → ℝ := fun x i => curvature he u x 0 0 (i + 1) (i + 2) with hfdef
  have hcf : MemLp (fun q => c q + f q) 2 (haar 3) := hc.add hf
  have hneg : MemLp (fun q => -(c q + f q)) 2 (haar 3) := hcf.neg
  have hdivneg : ∀ n : Fin 3 → ℤ, ∑ i, (n i : ℝ) * cosCoeff n (fun q => -(c q + f q)) i = 0 ∧
      ∑ i, (n i : ℝ) * sinCoeff n (fun q => -(c q + f q)) i = 0 := by
    intro n
    have e1 : cosCoeff n (fun q => -(c q + f q)) = -(cosCoeff n c + cosCoeff n f) := by
      have h := cosCoeff_smul (-1) (fun q => c q + f q) n
      simp only [neg_smul, one_smul] at h
      rw [h, cosCoeff_add hc hf]
    have e2 : sinCoeff n (fun q => -(c q + f q)) = -(sinCoeff n c + sinCoeff n f) := by
      have h := sinCoeff_smul (-1) (fun q => c q + f q) n
      simp only [neg_smul, one_smul] at h
      rw [h, sinCoeff_add hc hf]
    simp only [e1, e2, Pi.neg_apply, Pi.add_apply, mul_neg, mul_add, Finset.sum_neg_distrib,
      Finset.sum_add_distrib, (hdivc n).1, (hdivc n).2, (hdivf n).1, (hdivf n).2, add_zero,
      neg_zero, and_self]
  have hcurv : ∀ (q : FlatTorus 3) (a : Fin 3 → ℝ) (da : Fin 3 → Fin 3 → ℝ) (i l : Fin 3),
      curvature he u q a da i l = da i l - da l i + curvature he u q 0 0 i l := by
    intro q a da i l
    unfold curvature
    simp only [structureFunction_torusFrame, zero_mul, Finset.sum_const_zero, Pi.zero_apply,
      sub_zero, sub_self]
    ring
  have hiff : (∃ a : ↥(frameSobolevJets (Fin 3 → ℝ) he), ∀ᵐ x ∂frameVolume (torusFrame (d := 3)),
      ∀ i : Fin 3, curvature he u x (a.1 x).1 (a.1 x).2 (i + 1) (i + 2)
        + frameTwoForm he c x ![torusFrame (i + 1) x, torusFrame (i + 2) x] = 0) ↔
      ∫ q, -(c q + f q) ∂haar 3 = 0 := by
    rw [← exists_frameSobolevJets_curl_eq_iff hneg hdivneg]
    refine exists_congr fun a => Filter.eventually_congr (ae_of_all _ fun q =>
      forall_congr' fun i => ?_)
    rw [hcurv, frameTwoForm_apply_succ]
    simp only [Pi.neg_apply, Pi.add_apply, hfdef]
    constructor <;> intro h <;> linarith
  change ¬ (∃ a : ↥(frameSobolevJets (Fin 3 → ℝ) he), ∀ᵐ x ∂frameVolume (torusFrame (d := 3)),
      ∀ i : Fin 3, curvature he u x (a.1 x).1 (a.1 x).2 (i + 1) (i + 2)
        + frameTwoForm he c x ![torusFrame (i + 1) x, torusFrame (i + 2) x] = 0) ↔ _
  rw [hiff, integral_neg, neg_eq_zero, funext_iff, not_forall]
  refine exists_congr fun i => ?_
  rw [eval_integral fun i => (memLp_pi_iff.1 hcf i).integrable (by norm_num), Pi.zero_apply]
  rfl

/-- **The wall of the flat three-torus, any spin-c structure.**  Let `u` be a vector field on
the flat three-torus such that the curvature form `F = F_{A₀} / i` of the base gauge field of
its spin-c structure is a closed two-form of class `L²`.  A two-form `η` is a restricted
perturbation if and only if it is a closed two-form of class `L²_k` and one of the three periods
of `η + F`, the integrals over the torus of its values on the pairs `e (i + 1), e (i + 2)` of
coordinate fields, is not zero. -/
theorem mem_restrictedPerturbations_torusFrame_iff_of_closed
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (u : (x : FlatTorus 3) → TangentSpace (𝓡 3) x) (k : ℕ)
    (hF : frameTwoForm he (fun x i => curvature he u x 0 0 (i + 1) (i + 2)) ∈
      closedTwoForms he 0) (η : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) :
    η ∈ restrictedPerturbations he u k ↔
      η ∈ closedTwoForms he k ∧
        ∃ i, ∫ q, (η q ![torusFrame (i + 1) q, torusFrame (i + 2) q]
          + curvature he u q 0 0 (i + 1) (i + 2)) ∂haar 3 ≠ 0 := by
  have h := frameTwoForm_mem_restrictedPerturbations_torusFrame_iff_of_closed he u k hF
    (fun q i => η q ![torusFrame (i + 1) q, torusFrame (i + 2) q])
  rwa [frameTwoForm_components] at h

/-- For the spin-c structure of a coordinate field of the flat three-torus the base gauge field
is flat, and its curvature form is a closed two-form of class `L²`. -/
theorem frameTwoForm_curvature_torusFrame_mem_closedTwoForms
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (j : Fin 3) :
    frameTwoForm he (fun x i => curvature he (torusFrame j) x 0 0 (i + 1) (i + 2)) ∈
      closedTwoForms he 0 := by
  have h0 : (fun (x : FlatTorus 3) (i : Fin 3) =>
      curvature he (torusFrame j) x 0 0 (i + 1) (i + 2)) = fun _ => (0 : Fin 3 → ℝ) := by
    funext x i
    rw [curvature_frame]
    simp
  rw [h0]
  refine ⟨fun i l => memFrameL2Sobolev_frameTwoForm _
    (fun i => memFrameL2Sobolev_torusFrame 0 (f := fun _ => (0 : Fin 3 → ℝ) i) contDiff_const) i l,
    fun w hw _ => ?_⟩
  simp only [frameTwoForm_apply_succ]
  exact integral_torusFrame_sum_frameDeriv_mul_const 0 hw

/-- **The restricted perturbation space of the flat three-torus.**  For the spin-c structure of
a coordinate field of the flat three-torus, whose class `c(σ)` vanishes, the two-form with
components `c` in the coordinate frame is a restricted perturbation if and only if it is a
closed two-form of class `L²_k` and the integral over the torus of one of its components is
not zero. -/
theorem frameTwoForm_mem_restrictedPerturbations_torusFrame_iff
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (j : Fin 3) (k : ℕ) (c : FlatTorus 3 → Fin 3 → ℝ) :
    frameTwoForm he c ∈ restrictedPerturbations he (torusFrame j) k ↔
      frameTwoForm he c ∈ closedTwoForms he k ∧ ∃ i, ∫ q, c q i ∂haar 3 ≠ 0 := by
  rw [frameTwoForm_mem_restrictedPerturbations_torusFrame_iff_of_closed he (torusFrame j) k
    (frameTwoForm_curvature_torusFrame_mem_closedTwoForms he j)]
  have h0 : ∀ (q : FlatTorus 3) (i : Fin 3),
      curvature he (torusFrame j) q 0 0 (i + 1) (i + 2) = 0 := by
    intro q i
    rw [curvature_frame]
    simp
  simp only [h0, add_zero]

/-- **The wall of the flat three-torus.**  For the spin-c structure of a coordinate field of the
flat three-torus, a two-form `η` is a restricted perturbation if and only if it is a closed
two-form of class `L²_k` and one of its three periods, the integrals over the torus of its
values on the pairs `e (i + 1), e (i + 2)` of coordinate fields, is not zero. -/
theorem mem_restrictedPerturbations_torusFrame_iff
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (j : Fin 3) (k : ℕ) (η : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) :
    η ∈ restrictedPerturbations he (torusFrame j) k ↔
      η ∈ closedTwoForms he k ∧
        ∃ i, ∫ q, η q ![torusFrame (i + 1) q, torusFrame (i + 2) q] ∂haar 3 ≠ 0 := by
  have h := frameTwoForm_mem_restrictedPerturbations_torusFrame_iff he j k
    (fun q i => η q ![torusFrame (i + 1) q, torusFrame (i + 2) q])
  rwa [frameTwoForm_components] at h

/-- The periods of closed two-forms of the flat three-torus are affine along a segment: the
period of `(1 - s) η + s η'` is the combination of the periods of `η` and `η'`. -/
theorem integral_add_smul_torusFrame
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ}
    {k : ℕ} {η η' : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : η ∈ closedTwoForms he k) (hη' : η' ∈ closedTwoForms he k) (s : ℝ) (i : Fin 3) :
    ∫ q, ((1 - s) • η + s • η') q ![torusFrame (i + 1) q, torusFrame (i + 2) q] ∂haar 3 =
      (1 - s) * ∫ q, η q ![torusFrame (i + 1) q, torusFrame (i + 2) q] ∂haar 3 +
        s * ∫ q, η' q ![torusFrame (i + 1) q, torusFrame (i + 2) q] ∂haar 3 := by
  have h1 : Integrable (fun q => η q ![torusFrame (i + 1) q, torusFrame (i + 2) q])
      (haar 3) := by
    have h := (hη.1 (i + 1) (i + 2)).memLp
    rw [frameVolume_torusFrame_eq_haar] at h
    exact h.integrable (by norm_num)
  have h2 : Integrable (fun q => η' q ![torusFrame (i + 1) q, torusFrame (i + 2) q])
      (haar 3) := by
    have h := (hη'.1 (i + 1) (i + 2)).memLp
    rw [frameVolume_torusFrame_eq_haar] at h
    exact h.integrable (by norm_num)
  have h0 : (fun q => ((1 - s) • η + s • η') q ![torusFrame (i + 1) q, torusFrame (i + 2) q]) =
      fun q => (1 - s) * η q ![torusFrame (i + 1) q, torusFrame (i + 2) q] +
        s * η' q ![torusFrame (i + 1) q, torusFrame (i + 2) q] := by
    funext q
    rfl
  rw [h0, integral_add (h1.const_mul _) (h2.const_mul _), integral_const_mul,
    integral_const_mul]

/-- Two points of `ℝ³` other than `p` are joined by a polygonal path of two segments which
avoids `p`. -/
theorem exists_forall_segment_ne (p w w' : Fin 3 → ℝ) (hw : w ≠ p) (hw' : w' ≠ p) :
    ∃ m : Fin 3 → ℝ, (∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • w + s • m ≠ p) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • m + s • w' ≠ p := by
  have ha : w - p ≠ 0 := sub_ne_zero.2 hw
  have ha' : w' - p ≠ 0 := sub_ne_zero.2 hw'
  have key : ∃ m₀ : Fin 3 → ℝ, (∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • (w - p) + s • m₀ ≠ 0) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • m₀ + s • (w' - p) ≠ 0 := by
    by_cases hcom : ∃ i, (w - p) i ≠ 0 ∧ (w' - p) i ≠ 0
    · obtain ⟨i, hi, hi'⟩ := hcom
      have hij : i + 1 ≠ i := by
        fin_cases i <;> decide
      refine ⟨Pi.single (i + 1) 1, fun s _ h0 => ?_, fun s _ h0 => ?_⟩
      · have h1 := congrFun h0 i
        have h2 := congrFun h0 (i + 1)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Pi.single_eq_of_ne hij.symm, Pi.single_eq_same, mul_zero, add_zero, mul_one] at h1 h2
        have h3 : 1 - s = 0 := (mul_eq_zero.mp h1).resolve_right hi
        rw [h3, zero_mul, zero_add] at h2
        rw [h2] at h3
        norm_num at h3
      · have h1 := congrFun h0 i
        have h2 := congrFun h0 (i + 1)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Pi.single_eq_of_ne hij.symm, Pi.single_eq_same, mul_zero, zero_add, mul_one] at h1 h2
        have h3 : s = 0 := (mul_eq_zero.mp h1).resolve_right hi'
        rw [h3, zero_mul, add_zero, sub_zero] at h2
        exact one_ne_zero h2
    · refine ⟨w' - p, fun s _ h0 => ?_, fun s _ h0 => ?_⟩
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
        have hi' : (w' - p) i = 0 := by
          by_contra h
          exact hcom ⟨i, hi, h⟩
        have h1 := congrFun h0 i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hi', mul_zero,
          add_zero] at h1
        have h3 : 1 - s = 0 := (mul_eq_zero.mp h1).resolve_right hi
        have h4 : s = 1 := by linarith
        rw [h4, sub_self, zero_smul, one_smul, zero_add] at h0
        exact ha' h0
      · rw [← add_smul, sub_add_cancel, one_smul] at h0
        exact ha' h0
  obtain ⟨m₀, h1, h2⟩ := key
  refine ⟨m₀ + p, fun s hs h0 => h1 s hs ?_, fun s hs h0 => h2 s hs ?_⟩
  · have e : (1 - s) • (w - p) + s • m₀ = (1 - s) • w + s • (m₀ + p) - p := by
      rw [smul_sub, smul_add]
      have e2 : p = (1 - s) • p + s • p := by rw [← add_smul, sub_add_cancel, one_smul]
      nth_rewrite 3 [e2]
      abel
    rw [e, h0, sub_self]
  · have e : (1 - s) • m₀ + s • (w' - p) = (1 - s) • (m₀ + p) + s • w' - p := by
      rw [smul_sub, smul_add]
      have e2 : p = (1 - s) • p + s • p := by rw [← add_smul, sub_add_cancel, one_smul]
      nth_rewrite 3 [e2]
      abel
    rw [e, h0, sub_self]

end SeibergWitten
