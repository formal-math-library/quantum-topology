/-
Connections in a frame and connections of `Gauge` with values in `su(2)`: the dictionary.
-/
import Canon.Lemmas.Gauge.TwistedSignature.SpecialUnitary
import Canon.Lemmas.InstantonFloer.Closed.FlatConnection
import Canon.Lemmas.InstantonFloer.Closed.GaugeCalculus

/-!
# Connections in a frame and `SU(2)` connections of `Gauge`

Reading the components in a frame identifies the connections of `Gauge` with values in `su(2)`
with the connections in the frame, so that flatness, gauge transformations and irreducibility
correspond.

## Main results

* `FarTopology.InstantonClosed.exists_gaugeConnection_eq`: every connection has components.
* `FarTopology.InstantonClosed.isFlat_gaugeConnection_iff`: flatness.
* `FarTopology.InstantonClosed.gaugeEquivalent_gaugeConnection_iff`: gauge equivalence.
* `FarTopology.InstantonClosed.isIrreducible_gaugeConnection_iff`: irreducibility.
-/

open scoped Manifold ContDiff Quaternion Matrix.Norms.L2Operator
open Set InstantonFloer.Closed
open Matrix (specialUnitaryGroup)
open Quaternion (toMatrix toMatrixCLM ofMatrixCLM)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- A tangent vector is the sum of its coefficients times the frame. -/
theorem eq_sum_coeff_smul (x : M) (v : TangentSpace (𝓡 3) x) :
    v = ∑ a, e.isFrame.coeff a x v • e.toFun a x :=
  (Module.Basis.sum_repr (e.isFrame.toBasisAt (mem_univ x)) v).symm.trans
    (Finset.sum_congr rfl fun a _ => by
      rw [e.isFrame.toBasisAt_coe]
      exact congrArg (· • e.toFun a x)
        (e.isFrame.coeff_apply_of_mem (mem_univ x) (fun _ => v) a).symm)

/-- One-forms which agree on the frame are equal. -/
theorem oneForm_eq_of_frame {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : M}
    (F F' : TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] V)
    (h : ∀ a, F ![e.toFun a x] = F' ![e.toFun a x]) : F = F' := by
  have key : ∀ w : TangentSpace (𝓡 3) x, F ![w] = F' ![w] := fun w => by
    let L : (TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] V) → TangentSpace (𝓡 3) x →L[ℝ] V := fun G =>
      (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) x) V (0 : Fin 1)).symm G
    have hL : ∀ (G : TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] V) u, L G u = G ![u] := fun G u =>
      congrArg G (funext fun i => by fin_cases i; rfl)
    rw [← hL, ← hL, eq_sum_coeff_smul (e := e) x w]
    simp only [map_sum, map_smul]
    simp only [hL, h]
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : v = ![v 0] := funext fun i => by fin_cases i; rfl
  rw [hv, key]

/-- The components of a connection of `Gauge` in the frame. -/
theorem exists_gaugeConnection_eq (e : OrientedFrame o)
    (C : Gauge.Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ)) :
    ∃ (A : Form M) (hA : IsConnection A), gaugeConnection e hA = C := by
  have hmat : ∀ (x : M) v, toMatrix (ofMatrixCLM (C x v)) = C x v ∧
      (ofMatrixCLM (C x v)).re = 0 := fun x v => by
    obtain ⟨q, h0, hq⟩ := Quaternion.exists_toMatrix_eq_of_mem_span_lieAlgebra
      (Submodule.subset_span (C.mem_lieAlgebra' x v))
    rw [← hq, Quaternion.ofMatrixCLM_toMatrix]
    exact ⟨rfl, h0⟩
  refine ⟨fun a x => ofMatrixCLM (C x ![e.toFun a x]), fun a => ⟨?_, fun x => (hmat x _).2⟩, ?_⟩
  · exact ofMatrixCLM.contDiff.comp_contMDiff
      (Manifold.IsSmoothForm.contMDiff_apply_vectorField C.smooth' (e.contMDiff_toFun a))
  · have key : ∀ {B : Gauge.Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ)},
        (∀ x a, B x ![e.toFun a x] = C x ![e.toFun a x]) → B = C := fun {B} hB => by
      obtain ⟨b, hb, hb'⟩ := B
      obtain ⟨c, hc, hc'⟩ := C
      obtain rfl : b = c := funext fun x => oneForm_eq_of_frame (e := e) _ _ (hB x)
      rfl
    exact key fun x a => (gaugeConnection_apply_frame (e := e) _ a x).trans (hmat x _).1

/-- The components determine the connection. -/
theorem eq_of_gaugeConnection_eq {A A' : Form M} {hA : IsConnection A} {hA' : IsConnection A'}
    (h : gaugeConnection e hA = gaugeConnection e hA') : A = A' := by
  funext a x
  refine Quaternion.toMatrix_injective ?_
  rw [← gaugeConnection_apply_frame (e := e) hA, h, gaugeConnection_apply_frame]

/-- **Flatness.** -/
theorem isFlat_gaugeConnection_iff {A : Form M} (hA : IsConnection A) :
    (gaugeConnection e hA).IsFlat ↔ starCurvature e A = 0 := by
  refine ⟨fun h => funext fun a => funext fun x => Quaternion.toMatrix_injective ?_,
    isFlat_gaugeConnection hA⟩
  rw [← curvature_gaugeConnection hA a x, h x]
  exact (map_zero toMatrix).symm

/-- **Gauge transformations** act on the components as in the frame. -/
theorem carries_gaugeConnection_iff {A A' : Form M} (hA : IsConnection A) (hA' : IsConnection A')
    (k : Gauge.GaugeTransformation (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ)) :
    k.Carries (gaugeConnection e hA) (gaugeConnection e hA') ↔
      A' = gaugeTransform e (fun x => ofMatrixCLM (k x)) A := by
  set g : M → ℍ[ℝ] := fun x => ofMatrixCLM (k x) with hgdef
  have hkg : ∀ x, toMatrix (g x) = k x := fun x => Quaternion.toMatrix_ofMatrixCLM (k.mem' x)
  have hne : ∀ x, g x ≠ 0 := fun x h0 => by
    have h1 : ‖g x‖ = 1 := Quaternion.norm_ofMatrixCLM (k.mem' x)
    simp [h0] at h1
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g := ofMatrixCLM.contDiff.comp_contMDiff k.smooth'
  have hframe : ∀ (a : Fin 3) (x : M),
      Ring.inverse (k x) * gaugeConnection e hA x ![e.toFun a x] * k x + Ring.inverse (k x) *
        NormedSpace.fromTangentSpace (k x)
          (mfderiv (𝓡 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) k.toFun x (e.toFun a x)) =
      toMatrix (gaugeTransform e g A a x) := fun a x => by
    have hd := deriv_clm_comp e toMatrixCLM ((hg x).mdifferentiableAt (by simp)) a
    have hfun : (fun y => toMatrixCLM (g y)) = k.toFun := funext hkg
    rw [hfun] at hd
    simp only [gaugeTransform, map_add, map_mul, ← Quaternion.ringInverse_toMatrix (hne x), hkg,
      gaugeConnection_apply_frame]
    exact congrArg (fun z => Ring.inverse (k x) * toMatrix (A a x) * k x + Ring.inverse (k x) * z)
      hd
  refine ⟨fun h => funext fun a => funext fun x => Quaternion.toMatrix_injective ?_,
    fun h x v => ?_⟩
  · rw [← gaugeConnection_apply_frame (e := e) hA', h x, hframe]
  · change _ = Ring.inverse (k x) * gaugeConnection e hA x ![v] * k x + Ring.inverse (k x) *
      NormedSpace.fromTangentSpace (k x)
        (mfderiv (𝓡 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) k.toFun x v)
    conv_rhs => arg 2; arg 2; rw [eq_sum_coeff_smul (e := e) x v, map_sum]
    change ∑ a, e.isFrame.coeff a x v • toMatrix (A' a x) =
      _ * (∑ a, e.isFrame.coeff a x v • toMatrix (A a x)) * _ + _
    simp only [Finset.mul_sum, Finset.sum_mul, map_smul, map_sum, mul_smul_comm, smul_mul_assoc,
      ← Finset.sum_add_distrib, ← smul_add]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h, ← hframe, gaugeConnection_apply_frame]

/-- **Gauge equivalence.** -/
theorem gaugeEquivalent_gaugeConnection_iff {A A' : Form M} (hA : IsConnection A)
    (hA' : IsConnection A') :
    Gauge.GaugeEquivalent (gaugeConnection e hA) (gaugeConnection e hA') ↔
      ∃ g ∈ gaugeGroup M, A' = gaugeTransform e g A := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨_, ⟨ofMatrixCLM.contDiff.comp_contMDiff k.smooth', fun x =>
      Quaternion.norm_ofMatrixCLM (k.mem' x)⟩, (carries_gaugeConnection_iff hA hA' k).1 hk⟩
  · rintro ⟨g, hg, h⟩
    have hne : ∀ x, g x ≠ 0 := fun x h0 => by simpa [h0] using hg.2 x
    let k : Gauge.GaugeTransformation (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ) :=
      { toFun := fun x => toMatrix (g x)
        smooth' := toMatrixCLM.contDiff.comp_contMDiff hg.1
        mem' := fun x => Quaternion.toMatrix_mem_specialUnitaryGroup (hg.2 x)
        isUnit' := fun x => (isUnit_iff_ne_zero.2 (hne x)).map toMatrix
        inverse_mem' := fun x => by
          rw [Quaternion.ringInverse_toMatrix (hne x)]
          exact Quaternion.toMatrix_mem_specialUnitaryGroup (by rw [norm_inv, hg.2, inv_one]) }
    refine ⟨k, (carries_gaugeConnection_iff hA hA' k).2 ?_⟩
    rw [h]
    congr
    exact funext fun x => (Quaternion.ofMatrixCLM_toMatrix (g x)).symm

/-- A unit quaternion that commutes with all unit quaternions is `1` or `-1`. -/
theorem eq_one_or_neg_one_of_forall_commute {p : ℍ[ℝ]} (hp : ‖p‖ = 1)
    (h : ∀ q : ℍ[ℝ], ‖q‖ = 1 → p * q = q * p) : p = 1 ∨ p = -1 := by
  have hn := Quaternion.normSq_eq_norm_mul_self p
  rw [hp, Quaternion.normSq_def'] at hn
  obtain ⟨qi, hqi⟩ : ∃ q : ℍ[ℝ], q = ⟨0, 1, 0, 0⟩ := ⟨_, rfl⟩
  obtain ⟨qj, hqj⟩ : ∃ q : ℍ[ℝ], q = ⟨0, 0, 1, 0⟩ := ⟨_, rfl⟩
  have hunit : ∀ q : ℍ[ℝ], q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 → ‖q‖ = 1 :=
    fun q hq => by
      have := Quaternion.normSq_eq_norm_mul_self q
      rw [Quaternion.normSq_def', hq] at this
      nlinarith [norm_nonneg q]
  have hi := h qi (hunit qi (by rw [hqi]; norm_num))
  have hj := h qj (hunit qj (by rw [hqj]; norm_num))
  have c1 := congrArg (fun q : ℍ[ℝ] => q.imJ) hi
  have c2 := congrArg (fun q : ℍ[ℝ] => q.imK) hi
  have c3 := congrArg (fun q : ℍ[ℝ] => q.imK) hj
  simp only [Quaternion.imJ_mul, Quaternion.imK_mul] at c1 c2 c3
  simp [hqi, hqj] at c1 c2 c3
  have hI : p.imI = 0 := by linarith
  have hJ : p.imJ = 0 := by linarith
  have hK : p.imK = 0 := by linarith
  rw [hI, hJ, hK] at hn
  rcases sq_eq_one_iff.1 (show p.re ^ 2 = 1 by linarith) with hre | hre
  · exact Or.inl (Quaternion.ext _ _ hre hI hJ hK)
  · exact Or.inr (Quaternion.ext _ _ (by simpa using hre) (by simpa using hI) (by simpa using hJ)
      (by simpa using hK))

/-- **Irreducibility.** -/
theorem isIrreducible_gaugeConnection_iff [PreconnectedSpace M] {A : Form M}
    (hA : IsConnection A) : (gaugeConnection e hA).IsIrreducible ↔ IsIrreducible e A := by
  refine ⟨not_imp_not.1 (not_isIrreducible_gaugeConnection hA), fun hi k => ⟨fun hk => ?_, ?_⟩⟩
  · have hfix := ((carries_gaugeConnection_iff hA hA k).1 hk).symm
    have hgk : ∀ x, toMatrix (ofMatrixCLM (k x)) = k x := fun x =>
      Quaternion.toMatrix_ofMatrixCLM (k.mem' x)
    rcases hi _ ⟨ofMatrixCLM.contDiff.comp_contMDiff k.smooth', fun x =>
      Quaternion.norm_ofMatrixCLM (k.mem' x)⟩ hfix with h1 | h1
    · have hk1 : ∀ x, k x = 1 := fun x => by
        have h2 : ofMatrixCLM (k x) = 1 := congrFun h1 x
        rw [← hgk, h2, map_one]
      exact ⟨IsLocallyConstant.of_constant _ fun x y => by rw [hk1, hk1], fun x g _ => by
        simp [hk1 x]⟩
    · have hk1 : ∀ x, k x = -1 := fun x => by
        have h2 : ofMatrixCLM (k x) = -1 := congrFun h1 x
        rw [← hgk, h2, map_neg, map_one]
      exact ⟨IsLocallyConstant.of_constant _ fun x y => by rw [hk1, hk1], fun x g _ => by
        simp [hk1 x]⟩
  · rintro ⟨hl, hz⟩
    refine (carries_gaugeConnection_iff hA hA k).2 (funext fun a => funext fun x => ?_)
    have hcst : (fun y => ofMatrixCLM (k y)) = fun _ => ofMatrixCLM (k x) :=
      funext fun y => congrArg _ (hl.apply_eq_of_preconnectedSpace y x)
    have hcomm : ∀ q : ℍ[ℝ], ‖q‖ = 1 → ofMatrixCLM (k x) * q = q * ofMatrixCLM (k x) :=
      fun q hq => Quaternion.toMatrix_injective (by
        rw [map_mul, map_mul, Quaternion.toMatrix_ofMatrixCLM (k.mem' x)]
        exact hz x _ (Quaternion.toMatrix_mem_specialUnitaryGroup hq))
    have hd : e.deriv a (fun y => ofMatrixCLM (k y)) x = 0 := by
      rw [hcst]
      exact Manifold.frameDeriv_fun_const _ _ _ _
    rcases eq_one_or_neg_one_of_forall_commute (Quaternion.norm_ofMatrixCLM (k.mem' x)) hcomm with
      h1 | h1 <;> simp [gaugeTransform, hd, h1]

end FarTopology.InstantonClosed

end
