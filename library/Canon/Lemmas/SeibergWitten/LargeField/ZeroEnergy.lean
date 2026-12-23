/-
The energy of the connection zero as an integral of first derivatives.
-/
import Canon.Lemmas.FloerAnalysis.SpinPairing.GaugeClutch
import Canon.Lemmas.Manifold.FrameHodge.Primitive
import Canon.Lemmas.Manifold.FrameHodge.SmallDivergence
import Canon.Lemmas.SeibergWitten.Cylinder.EndGeneric.ExactPerturbations
import Canon.Lemmas.SeibergWitten.LargeField.FrameBounds
import Canon.Lemmas.SeibergWitten.LargeField.FrameEstimates
import Canon.Lemmas.SeibergWitten.LargeField.VacuumForm
import Canon.Lemmas.SeibergWitten.VortexLine.VortexModel
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.Flux
import Canon.Lemmas.SeibergWitten.Cylinder.LinearCurl

/-!
# The energy of the connection zero

Four sections of length one cover a manifold with two unit fields, as the parts `α` of the four
units do not vanish at the same point.  The curvature of the connection zero differs from that of
the vacua by the exterior derivative of a form given by the first derivatives of each section, so
its energy is an integral of products of first derivatives.

## Main definitions

* `SeibergWitten.LargeField.unitPart`, `SeibergWitten.LargeField.partWeight`: the sections and a
  partition of unity.
* `SeibergWitten.LargeField.zeroDensity`: the products of first derivatives.

## Main results

* `SeibergWitten.LargeField.HasFrameBounds.energy_zero`: the energy of the connection zero.
* `SeibergWitten.LargeField.exists_abs_zeroDensity_le`: the bound for the density.
* `SeibergWitten.LargeField.zeroDensity_congr`: the density is local.
-/

open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology
open Filter Manifold MeasureTheory MonopoleFloer Set SeibergWitten.VortexLine

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*}

/-- The part `α` of the quaternion `q`, with length one where it is not small. -/
def unitPart (v n : Y → Fin 3 → ℝ) (q : ℍ[ℝ]) (y : Y) : ℍ[ℝ] :=
  let α := alphaPart (v y) (n y) q
  (Real.smoothTransition (16 * ‖α‖ ^ 2 - 1) * ‖α‖⁻¹) • α

/-- Functions with the sum one; the function of `q` is zero where the part `α` of `q` is small. -/
def partWeight (v n : Y → Fin 3 → ℝ) (i : Fin 4) (y : Y) : ℝ :=
  let f (j : Fin 4) := Real.smoothTransition
    (8 * ‖alphaPart (v y) (n y) (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1) j)‖ ^ 2 - 1)
  f i / ∑ j, f j

private theorem units_apply (j : Fin 4) :
    let q : ℍ[ℝ] := QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1) j
    ![q.re, q.imI, q.imJ, q.imK] = Pi.single j 1 := by
  have h := QuaternionAlgebra.coe_basisOneIJK_repr (-1 : ℝ) 0 (-1)
    (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1) j)
  rw [Module.Basis.repr_self, Finsupp.single_eq_pi_single] at h
  exact h.symm

/-- The parts `α` of the four units do not vanish at the same time. -/
theorem sum_norm_alphaPart_sq {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) :
    ∑ j, ‖alphaPart v n (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1) j)‖ ^ 2 = 2 := by
  have h1 (q : Fin 4 → ℍ[ℝ]) (hq : ∀ j, ![(q j).re, (q j).imI, (q j).imJ, (q j).imK] =
      Pi.single j 1) : ∑ j, ‖alphaPart v n (q j)‖ ^ 2 = 1 + (v ⬝ᵥ v) * (n ⬝ᵥ n) := by
    have h2 (j : Fin 4) : (q j).re = (Pi.single j 1 : Fin 4 → ℝ) 0 := congrFun (hq j) 0
    have h3 (j : Fin 4) : (q j).imI = (Pi.single j 1 : Fin 4 → ℝ) 1 := congrFun (hq j) 1
    have h4 (j : Fin 4) : (q j).imJ = (Pi.single j 1 : Fin 4 → ℝ) 2 := congrFun (hq j) 2
    have h5 (j : Fin 4) : (q j).imK = (Pi.single j 1 : Fin 4 → ℝ) 3 := congrFun (hq j) 3
    simp only [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', alphaPart,
      Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
      Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      imQ_re, imQ_imI, imQ_imJ, imQ_imK, h2, h3, h4, h5, Fin.sum_univ_four, dotProduct,
      Fin.sum_univ_three, smul_eq_mul]
    simp
    ring
  rw [h1 _ units_apply, hv, hn]
  norm_num

/-- The quaternion `q`, with length one where it is not small. -/
private def cutUnit (q : ℍ[ℝ]) : ℍ[ℝ] := (Real.smoothTransition (16 * ‖q‖ ^ 2 - 1) * ‖q‖⁻¹) • q

private theorem contDiff_cutUnit : ContDiff ℝ ∞ cutUnit := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  rcases eq_or_ne q 0 with rfl | hq
  · refine (contDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
    have h : ∀ᶠ p in 𝓝 (0 : ℍ[ℝ]), 16 * ‖p‖ ^ 2 < 1 :=
      (by fun_prop : Continuous fun p : ℍ[ℝ] => 16 * ‖p‖ ^ 2).continuousAt.eventually_lt
        continuousAt_const (by norm_num)
    filter_upwards [h] with p hp
    rw [cutUnit, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hp.le), zero_mul, zero_smul]
  · have h : ContDiffAt ℝ ∞ (fun p : ℍ[ℝ] => 16 * ‖p‖ ^ 2 - 1) q :=
      (contDiffAt_const.mul (contDiff_norm_sq ℝ).contDiffAt).sub contDiffAt_const
    exact (((Real.smoothTransition.contDiff (n := ⊤)).contDiffAt.comp q h).mul
      ((contDiffAt_norm ℝ hq).inv (norm_ne_zero_iff.2 hq))).smul contDiffAt_id

private theorem contDiff_alphaPart (q : ℍ[ℝ]) :
    ContDiff ℝ ∞ fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => alphaPart p.1 p.2 q := by
  have h1 : ContDiff ℝ ∞ fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => imQ p.1 :=
    imQCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => imQ p.2 :=
    imQCLM.contDiff.comp contDiff_snd
  exact (contDiff_const (c := (1 / 2 : ℝ))).smul
    (contDiff_const.sub ((h1.mul contDiff_const).mul h2))

/-- The weights as functions of the values of the two fields. -/
private def weightAt (i : Fin 4) (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
  partWeight (fun _ : Unit => p.1) (fun _ => p.2) i ()

private theorem weightAt_apply (i : Fin 4) (v n : Y → Fin 3 → ℝ) (y : Y) :
    weightAt i (v y, n y) = partWeight v n i y := rfl

private theorem cutUnit_alphaPart (q : ℍ[ℝ]) (v n : Y → Fin 3 → ℝ) (y : Y) :
    cutUnit (alphaPart (v y) (n y) q) = unitPart v n q y := rfl

/-- The pairs of unit vectors. -/
private def unitPairs : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  {p | p.1 ⬝ᵥ p.1 = 1 ∧ p.2 ⬝ᵥ p.2 = 1}

private theorem abs_le_one {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (k : Fin 3) : |v k| ≤ 1 := by
  refine abs_le_one_iff_mul_self_le_one.2 ((Finset.single_le_sum (f := fun k => v k * v k)
    (fun k _ => mul_self_nonneg _) (Finset.mem_univ k)).trans_eq hv)

private theorem isCompact_unitPairs : IsCompact unitPairs := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : (Fin 3 → ℝ) × (Fin 3 → ℝ))) (r := 1)).subset
      fun p hp => ?_
    rw [mem_closedBall_zero_iff, norm_prod_le_iff, pi_norm_le_iff_of_nonneg zero_le_one,
      pi_norm_le_iff_of_nonneg zero_le_one]
    exact ⟨abs_le_one hp.1, abs_le_one hp.2⟩

private theorem one_le_sum_weight {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) :
    1 ≤ ∑ j, Real.smoothTransition
      (8 * ‖alphaPart v n (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1) j)‖ ^ 2 - 1) := by
  obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) (f := fun _ => (1 / 2 : ℝ))
    (g := fun j => ‖alphaPart v n (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1) j)‖ ^ 2)
    Finset.univ_nonempty (by rw [sum_norm_alphaPart_sq hv hn]; norm_num)
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => Real.smoothTransition.nonneg _)
    (Finset.mem_univ j))
  rw [Real.smoothTransition.one_of_one_le (by linarith)]

private theorem contDiffAt_weightAt (i : Fin 4) {p : (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    (hp : p ∈ unitPairs) : ContDiffAt ℝ ∞ (weightAt i) p := by
  have h (j : Fin 4) : ContDiff ℝ ∞ fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => Real.smoothTransition
      (8 * ‖alphaPart p.1 p.2 (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1) j)‖ ^ 2 - 1) :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp ((contDiff_const.mul
      ((contDiff_norm_sq ℝ).comp (contDiff_alphaPart _))).sub contDiff_const)
  exact (h i).contDiffAt.div (ContDiff.sum fun j _ => h j).contDiffAt
    (zero_lt_one.trans_le (one_le_sum_weight hp.1 hp.2)).ne'

private theorem exists_norm_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : (Fin 3 → ℝ) × (Fin 3 → ℝ) → V} (hF : ∀ p ∈ unitPairs, ContDiffAt ℝ ∞ F p) :
    ∃ C, ∀ p ∈ unitPairs, ‖F p‖ ≤ C ∧ ‖fderiv ℝ F p‖ ≤ C := by
  obtain ⟨A, hA⟩ := isCompact_unitPairs.exists_bound_of_continuousOn (f := F)
    fun p hp => (hF p hp).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_unitPairs.exists_bound_of_continuousOn (f := fderiv ℝ F)
    fun p hp => ((hF p hp).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  exact ⟨max A B, fun p hp =>
    ⟨(hA p hp).trans (le_max_left _ _), (hB p hp).trans (le_max_right _ _)⟩⟩

variable [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

theorem contMDiff_unitPart {v n : Y → Fin 3 → ℝ} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (q : ℍ[ℝ]) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (unitPart v n q) :=
  ((contDiff_cutUnit.comp (contDiff_alphaPart q)).contMDiff.comp (hv.prodMk_space hn)).congr
    fun y => (cutUnit_alphaPart q v n y).symm

theorem contMDiff_partWeight {v n : Y → Fin 3 → ℝ} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hn1 : ∀ y, n y ⬝ᵥ n y = 1) (i : Fin 4) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (partWeight v n i) := by
  have h : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => weightAt i (v y, n y) := fun y =>
    (contDiffAt_weightAt i (p := (v y, n y)) ⟨hv1 y, hn1 y⟩).contMDiffAt.comp y
      (hv.prodMk_space hn).contMDiffAt
  exact h.congr fun y => (weightAt_apply i v n y).symm

private theorem norm_frameDeriv_comp_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : (Fin 3 → ℝ) × (Fin 3 → ℝ) → V} {C K : ℝ} {v n : Y → Fin 3 → ℝ} {y : Y}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (hF : ContDiffAt ℝ ∞ F (v y, n y)) (hC : ‖fderiv ℝ F (v y, n y)‖ ≤ C) (i : Fin 3)
    (h1 : ∀ k, |frameDeriv e i (fun z => v z k) y| ≤ K)
    (h2 : ∀ k, |frameDeriv e i (fun z => n z k) y| ≤ K) :
    ‖frameDeriv e i (fun z => F (v z, n z)) y‖ ≤ C * K := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (h1 0)
  have hp := (hv.prodMk_space hn).mdifferentiableAt (x := y) (by simp)
  rw [FrameHodge.frameDeriv_comp_fderiv hp (hF.differentiableAt (by simp))]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hC ?_ (norm_nonneg _)
    ((norm_nonneg _).trans hC))
  rw [norm_prod_le_iff, pi_norm_le_iff_of_nonneg hK, pi_norm_le_iff_of_nonneg hK]
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have h := frameDeriv_clm_apply e i ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ)
      k) ∘L ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)) hp
    exact (congrArg abs h.symm).trans_le (h1 k)
  · have h := frameDeriv_clm_apply e i ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ)
      k) ∘L ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)) hp
    exact (congrArg abs h.symm).trans_le (h2 k)

private theorem frameDeriv_congr {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : Y → V}
    {e' : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {y : Y} {j : Fin 3} (h : f =ᶠ[𝓝 y] g)
    (hj : e j y = e' j y) : frameDeriv e j f y = frameDeriv e' j g y := by
  rw [frameDeriv_eq_of_eventuallyEq h, frameDeriv, frameDeriv, hj]

variable [IsManifold (𝓡 3) ∞ Y]

/-- A density of the energy of the connection zero that has only first derivatives. -/
def zeroDensity (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (v l : Y → Fin 3 → ℝ) (y : Y) : ℝ :=
  ∑ i, ∑ k, frameCurl he (fun k y => partWeight v (direction he u) i y * l y k) k y *
    diracForm he u (0, unitPart v (direction he u)
      (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1) i)) y k

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v l W : Y → Fin 3 → ℝ} {K : ℝ}

/-- **The density is local.** -/
theorem zeroDensity_congr {e' : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
    {u' : (x : Y) → TangentSpace (𝓡 3) x} {v' l' : Y → Fin 3 → ℝ} {y : Y}
    (he0 : ∀ᶠ z in 𝓝 y, ∀ k, e k z = e' k z) (hd : direction he u =ᶠ[𝓝 y] direction he' u')
    (hv : v =ᶠ[𝓝 y] v') (hl : l =ᶠ[𝓝 y] l') :
    zeroDensity he u v l y = zeroDensity he' u' v' l' y := by
  have h1 (i j k : Fin 3) : structureFunction he i j k y = structureFunction he' i j k y := by
    have h2 : VectorField.mlieBracket (𝓡 3) (e i) (e j) y =
        VectorField.mlieBracket (𝓡 3) (e' i) (e' j) y :=
      Filter.EventuallyEq.mlieBracket_vectorField_eq (he0.mono fun z h => h i)
        (he0.mono fun z h => h j)
    have h3 (k : Fin 3) : e k y = e' k y := he0.self_of_nhds k
    rw [structureFunction, h2, he'.coeff_sum_eq (VectorField.mlieBracket (𝓡 3) (e' i) (e' j))
      (mem_univ y)]
    simp only [← h3]
    rw [he.coeff_sum_smul (mem_univ y)]
    rfl
  have h2 (j : Fin 3) {f g : Y → ℝ} (h : f =ᶠ[𝓝 y] g) : frameDeriv e j f y = frameDeriv e' j g y :=
    frameDeriv_congr h (he0.self_of_nhds j)
  have h3 (j : Fin 3) {f g : Y → ℍ[ℝ]} (h : f =ᶠ[𝓝 y] g) :
      frameDeriv e j f y = frameDeriv e' j g y := frameDeriv_congr h (he0.self_of_nhds j)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => congrArg₂ (· * ·) ?_ ?_
  · have h4 : partWeight v (direction he u) i =ᶠ[𝓝 y] partWeight v' (direction he' u') i := by
      filter_upwards [hd, hv] with z h5 h6
      simp only [partWeight, h5, h6]
    have h5 (k : Fin 3) : (fun y => partWeight v (direction he u) i y * l y k) =ᶠ[𝓝 y]
        fun y => partWeight v' (direction he' u') i y * l' y k := by
      filter_upwards [h4, hl] with z h5 h6
      rw [h5, h6]
    simp only [frameCurl, h1, h2 _ (h5 _), h4.self_of_nhds, hl.self_of_nhds]
  · set q : ℍ[ℝ] := QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1) i
    have h4 : unitPart v (direction he u) q =ᶠ[𝓝 y] unitPart v' (direction he' u') q := by
      filter_upwards [hd, hv] with z h5 h6
      simp only [unitPart, h5, h6]
    have h5 : (fun y => imQ (direction he u y)) =ᶠ[𝓝 y] fun y => imQ (direction he' u' y) :=
      hd.fun_comp imQ
    simp only [diracForm, dirac, spinorDeriv, spinCoeff, frameLeviCivitaCoeff, h1, h3 _ h4, h3 _ h5,
      h4.self_of_nhds, hd.self_of_nhds]

/-- The curvature of the connection zero and that of the vacua where a weight does not vanish. -/
private theorem partWeight_mul_sub [CompactSpace Y] [T2Space Y] (h : IsStableField he v)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hW : ∀ U : Set Y, IsOpen U → ∀ x, IsVacuum he u v Uᶜ x →
      ∀ y ∈ U, starCurvature he u x.1 y = W y) (i : Fin 4) (y : Y) (k : Fin 3) :
    partWeight v (direction he u) i y * (W y k - starCurvature he u 0 y k) =
      partWeight v (direction he u) i y * frameCurl he (fun j y => diracForm he u
        (0, unitPart v (direction he u) (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1) i)) y j)
          k y := by
  set q : ℍ[ℝ] := QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1) i
  set s := unitPart v (direction he u) q
  have hs := contMDiff_unitPart h.smooth hn q
  set U : Set Y := {y | 1 < 8 * ‖alphaPart (v y) (direction he u y) q‖ ^ 2}
  by_cases hy : y ∈ U
  · have hU : IsOpen U := isOpen_lt continuous_const (continuous_const.mul
      (((contDiff_alphaPart q).continuous.comp (h.smooth.continuous.prodMk hn.continuous)).norm.pow
        2))
    have hs1 (z) (hz : z ∈ U) : ‖s z‖ = 1 ∧ imQ (v z) * s z = s z * imQ (direction he u z) := by
      have hz : 1 < 8 * ‖alphaPart (v z) (direction he u z) q‖ ^ 2 := hz
      have h1 : s z = ‖alphaPart (v z) (direction he u z) q‖⁻¹ •
          alphaPart (v z) (direction he u z) q := by
        rw [← one_mul ‖_‖⁻¹, ← Real.smoothTransition.one_of_one_le (x := 16 * ‖alphaPart (v z)
          (direction he u z) q‖ ^ 2 - 1) (by linarith)]
        rfl
      refine ⟨?_, ?_⟩
      · rw [h1, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ fun h2 => ?_]
        rw [h2] at hz
        norm_num at hz
      · rw [h1, mul_smul_comm, smul_mul_assoc, imQ_mul_alphaPart (h.dotProduct_self z) (hn1 z)]
    have hdiv (y : Y) : ∑ i, (frameDeriv e i (fun y => v y i) y + frameDivergence he i y * v y i) =
        0 := neg_eq_zero.1 (h.codifferential_eq_zero y)
    have h1 := hW U hU _ (isVacuum_add (x := (0, s)) hn hn1 hdiv hU contMDiff_const.contMDiffOn
      hs.contMDiffOn (fun z hz => (hs1 z hz).1) fun z hz => (hs1 z hz).2) y hy
    rw [← h1, FurtherProofs.MonopoleKnot.starCurvature_eq_frameCurl_sub,
      FurtherProofs.MonopoleKnot.starCurvature_eq_frameCurl_sub, sub_sub_sub_cancel_right]
    have h2 := Cylinder.frameCurl_zero_form (he := he) k y
    simp only [Pi.zero_apply, zero_add]
    rw [h2, sub_zero]
  · have h1 : partWeight v (direction he u) i y = 0 :=
      div_eq_zero_iff.2 (.inl (Real.smoothTransition.zero_of_nonpos (by
        have := not_lt.1 (show ¬1 < 8 * ‖alphaPart (v y) (direction he u y) q‖ ^ 2 from hy)
        exact sub_nonpos.2 this)))
    rw [h1, zero_mul, zero_mul]

variable [MeasurableSpace Y] [BorelSpace Y]

/-- **The energy of the connection zero** is an integral of first derivatives. -/
theorem HasFrameBounds.energy_zero [CompactSpace Y] [T2Space Y] (h : HasFrameBounds he u v K)
    (hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l) (hW : ∀ U : Set Y, IsOpen U → ∀ x,
      IsVacuum he u v Uᶜ x → ∀ y ∈ U, starCurvature he u x.1 y = W y) :
    energy he u l W 0 = (4 * Real.pi)⁻¹ * ∫ y, zeroDensity he u v l y ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hn := h.contMDiff_direction
  have hn1 := h.dotProduct_direction
  set w : Fin 4 → Y → ℝ := partWeight v (direction he u)
  set d : Fin 4 → Y → Fin 3 → ℝ := fun i => diracForm he u
    (0, unitPart v (direction he u) (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1) i))
  have hd (i : Fin 4) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (d i) :=
    contMDiff_diracForm hn ⟨contMDiff_const, contMDiff_unitPart h.smooth hn _⟩
  have hw (i : Fin 4) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y k => w i y * l y k :=
    contMDiff_pi_space.2 fun k => (contMDiff_partWeight h.smooth hn h.dotProduct_self hn1 i).mul
      (contMDiff_pi_space.1 hl k)
  have hi {a c : Y → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
      (hc : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ c) : Integrable
        (fun y => ∑ k, a y k * frameCurl he (fun j y => c y j) k y) (frameVolume e) :=
    (continuous_finsetSum _ fun k _ => ((continuous_apply k).comp ha.continuous).mul
      ((continuous_apply k).comp (FrameHodge.contMDiff_frameCurl_pi he hc).continuous)
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 (y : Y) : l y ⬝ᵥ (W y - starCurvature he u 0 y) =
      ∑ i, ∑ k, w i y * l y k * frameCurl he (fun j y => d i y j) k y := by
    have h2 : ∑ i, w i y = 1 := (Finset.sum_div _ _ _).symm.trans
      (div_self (zero_lt_one.trans_le (one_le_sum_weight (h.dotProduct_self y) (hn1 y))).ne')
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← one_mul (l y k * _), ← h2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 := partWeight_mul_sub h.toIsStableField hn hn1 hW i y k
    rw [mul_left_comm, mul_right_comm (w i y), mul_comm (w i y * _)]
    exact congrArg (l y k * ·) h3
  have h2 (y : Y) : zeroDensity he u v l y =
      ∑ i, ∑ k, d i y k * frameCurl he (fun j y => w i y * l y j) k y :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [energy]
  congr 1
  change ∫ y, l y ⬝ᵥ (W y - starCurvature he u 0 y) ∂frameVolume e = _
  simp only [h1, h2]
  rw [integral_finsetSum _ fun i _ => hi (hw i) (hd i),
    integral_finsetSum _ fun i _ => hi (hd i) (hw i)]
  exact Finset.sum_congr rfl fun i _ =>
    FrameHodge.integral_sum_mul_frameCurl_comm he (hw i) (hd i)

/-- The form that corrects the connection zero is bounded by the first derivatives. -/
private theorem HasFrameBounds.abs_diracForm_le (h : HasFrameBounds he u v K) {s : Y → ℍ[ℝ]} {y : Y}
    {B : ℝ} (hs : ‖s y‖ ≤ B) (hd : ∀ i, ‖frameDeriv e i s y‖ ≤ B * K) (k : Fin 3) :
    |diracForm he u (0, s) y k| ≤ 21 * K * B ^ 2 := by
  have hB : 0 ≤ B := (norm_nonneg _).trans hs
  have hK : 0 ≤ K := (abs_nonneg _).trans (h.abs_structureFunction_le 0 0 0 y)
  have hn := norm_imQ (h.dotProduct_direction y)
  have h0 (k : Fin 3) : ‖imQ (Pi.single k (1 : ℝ))‖ = 1 := norm_imQ (by simp)
  have h1 (i : Fin 3) : ‖spinorDeriv he u y 0 (s y) (fun i => frameDeriv e i s y) i‖ ≤
      7 / 2 * K * B := by
    have h2 := norm_spinCoeff_le (he := he) (fun i j k => h.abs_structureFunction_le i j k y) i
    have h3 : ‖frameDeriv e i (fun y => imQ (direction he u y)) y‖ ≤ 2 * K := by
      have h4 := h.contMDiff_direction.mdifferentiableAt (x := y) (by simp)
      have h5 := frameDeriv_clm_apply e i imQCLM h4
      refine (congrArg norm h5).trans_le (norm_imQ_le_of_abs_le fun k => ?_)
      have h6 := frameDeriv_clm_apply e i
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k) h4
      exact (congrArg abs h6.symm).trans_le (h.abs_frameDeriv_direction_le i k y)
    have h4 : ‖(1 / 2 : ℝ) • (spinCoeff he i y * s y)‖ ≤ 1 / 2 * (3 * K * B) := by
      rw [norm_smul, norm_mul, Real.norm_of_nonneg (by norm_num)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul h2 hs (norm_nonneg _) (by positivity))
        (by norm_num)
    have h5 : ‖(1 / 2 : ℝ) • (s y * frameDeriv e i (fun y => imQ (direction he u y)) y *
        imQ (direction he u y))‖ ≤ 1 / 2 * (B * (2 * K)) := by
      rw [norm_smul, norm_mul, norm_mul, hn, mul_one, Real.norm_of_nonneg (by norm_num)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hs h3 (norm_nonneg _) hB) (by norm_num)
    rw [spinorDeriv, Pi.zero_apply, zero_div, zero_smul, sub_zero]
    have h6 := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (hd i) h4)) h5)
    linarith
  have h2 : ‖dirac he u y 0 (s y) fun i => frameDeriv e i s y‖ ≤ 21 / 2 * K * B := by
    refine (norm_sum_le_of_le _ fun i _ => ?_).trans_eq
      ((Finset.sum_const (7 / 2 * K * B)).trans ?_)
    · rw [clifford, norm_mul, h0, one_mul]
      exact h1 i
    · simp
      ring
  have h3 : |diracForm he u (0, s) y k| ≤ 2 * (21 / 2 * K * B * B) := by
    rw [diracForm, abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) zero_le_two
    rw [norm_mul, norm_mul, h0, hn, one_mul, mul_one]
    exact mul_le_mul h2 hs (norm_nonneg _) (by positivity)
  linarith

/-- **The density is bounded**, with a constant that depends on the first derivatives only. -/
theorem exists_abs_zeroDensity_le (K : ℝ) : ∃ C, ∀ (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (v l : Y → Fin 3 → ℝ), HasFrameBounds he u v K →
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l → ∀ y, (∀ k, |l y k| ≤ K) →
      (∀ k, frameCurl he (fun k y => l y k) k y = v y k) → |zeroDensity he u v l y| ≤ C := by
  choose A hA using fun i => exists_norm_le fun p hp => contDiffAt_weightAt i hp
  choose B hB using fun i => exists_norm_le fun p _ => (contDiff_cutUnit.comp (contDiff_alphaPart
    (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1) i))).contDiffAt (x := p)
  refine ⟨∑ i, ∑ _k : Fin 3, (A i + 2 * (A i * K * K)) * (21 * K * B i ^ 2),
    fun e he u v l h hl y hK hv => ?_⟩
  have hn := h.contMDiff_direction
  have hp : (v y, direction he u y) ∈ unitPairs := ⟨h.dotProduct_self y, h.dotProduct_direction y⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_))
  have hA0 : 0 ≤ A i := (norm_nonneg _).trans (hA i _ hp).1
  rw [abs_mul]
  refine mul_le_mul ?_ (h.abs_diracForm_le (hB i _ hp).1 (fun j => norm_frameDeriv_comp_le
    h.smooth hn ((contDiff_cutUnit.comp (contDiff_alphaPart _)).contDiffAt) (hB i _ hp).2 j
    (fun k => h.abs_frameDeriv_le j k y) fun k => h.abs_frameDeriv_direction_le j k y) k)
    (abs_nonneg _) (add_nonneg hA0 (by nlinarith [mul_self_nonneg K]))
  have h1 (j : Fin 3) : |frameDeriv e j (partWeight v (direction he u) i) y| ≤ A i * K :=
    norm_frameDeriv_comp_le h.smooth hn (contDiffAt_weightAt i hp) (hA i _ hp).2 j
      (fun k => h.abs_frameDeriv_le j k y) fun k => h.abs_frameDeriv_direction_le j k y
  have h2 : |partWeight v (direction he u) i y| ≤ A i := (hA i _ hp).1
  have h3 (j m : Fin 3) : |frameDeriv e j (partWeight v (direction he u) i) y * l y m| ≤
      A i * K * K := by
    rw [abs_mul]
    exact mul_le_mul (h1 j) (hK m) (abs_nonneg _) ((abs_nonneg _).trans (h1 j))
  have h4 : |partWeight v (direction he u) i y * v y k| ≤ A i := by
    rw [abs_mul]
    exact (mul_le_mul h2 (abs_le_one (h.dotProduct_self y) k) (abs_nonneg _) hA0).trans_eq
      (mul_one _)
  rw [HeegaardFloer.frameCurl_mul he ((contMDiff_partWeight h.smooth hn h.dotProduct_self
    h.dotProduct_direction i).mdifferentiableAt (by simp))
      (fun k => (contMDiff_pi_space.1 hl k).mdifferentiableAt (by simp)), hv]
  refine (abs_add_le _ _).trans (add_le_add h4 ((abs_sub _ _).trans ?_))
  linarith [h3 (k + 1) (k + 2), h3 (k + 2) (k + 1)]

end SeibergWitten.LargeField
