/-
Smooth lifts, smooth extensions of maps to the circle and smooth logarithms near closed sets.
-/
import Canon.Lemmas.EulerStructure.Vect.DiscDegree
import Canon.Lemmas.SeibergWitten.HalfClassFibre.DegreeRelation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.TietzeExtension

/-!
# Smoothing near a closed set

On a compact manifold a continuous lift to spinors of a smooth map to the sphere over a closed
set is replaced by a smooth lift of length one on an open set around it: extend, approximate and
project.  A map of a closed set to the circle agrees up to a logarithm with a smooth function of
modulus one near the set, and such a function with a continuous logarithm on the set has a
smooth one near the set.

## Main definitions

* `SeibergWitten.coordPair`: a vector of three-space as a real and a complex number.

## Main results

* `SeibergWitten.exists_isSmoothLift`: smooth lifts.
* `SeibergWitten.exists_smooth_extension_circle`: smooth maps to the circle.
* `SeibergWitten.exists_smooth_log`: smooth logarithms.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Filter PoleDegree EulerVect Matrix

noncomputable section

namespace SeibergWitten

/-- A vector of three-space as a real and a complex number. -/
def coordPair (v : Fin 3 → ℝ) : ℝ × ℂ :=
  (v 0, ⟨v 1, v 2⟩)

/-- The pair of a unit vector has length one. -/
theorem len_coordPair {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) : len (coordPair v) = 1 := by
  unfold len coordPair
  rw [Complex.sq_norm, Complex.normSq_apply, Real.sqrt_eq_one, ← hv]
  simp only [dotProduct, Fin.sum_univ_three]
  ring

/-- A spinor of length one of a unit vector has that vector as direction. -/
theorem spinorDirection_eq {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) {p : ℂ × ℂ}
    (h : IsSpinor (coordPair v) p) (hp : Complex.normSq p.1 + Complex.normSq p.2 = 1) :
    spinorDirection p = v := by
  have e := spinorRotation_north h
  rw [len_coordPair hv, one_smul, hp, one_smul, spinorRotation_apply] at e
  have e0 := congrArg Prod.fst e
  have e1 := congrArg (fun q : ℝ × ℂ => q.2.re) e
  have e2 := congrArg (fun q : ℝ × ℂ => q.2.im) e
  simp [coordPair, Complex.normSq_apply] at e0 e1 e2
  funext i
  fin_cases i <;> simp [spinorDirection] <;> linarith

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

/-- A continuous function on a closed set without zeros has a smooth function on the manifold
without zeros on the set which is as close as wished relative to it. -/
theorem exists_contMDiff_near {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {K : Set M} (hK : IsClosed K) {f : M → V} (hf : ContinuousOn f K)
    (h0 : ∀ x ∈ K, f x ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : M → V, ContMDiff I 𝓘(ℝ, V) ∞ g ∧ ∀ x ∈ K, ‖g x - f x‖ ≤ ε * ‖f x‖ := by
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq hK ⟨K.domRestrict f, hf.domRestrict⟩
  have hFK : ∀ x ∈ K, F x = f x := fun x hx => DFunLike.congr_fun hF ⟨x, hx⟩
  obtain ⟨m, hm, hmK⟩ : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ K, m ≤ ‖f x‖ := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := hK.isCompact.exists_isMinOn hne hf.norm
      exact ⟨_, norm_pos_iff.2 (h0 x₀ hx₀), fun x hx => hmin hx⟩
  have : SigmaCompactSpace M := inferInstance
  obtain ⟨g, hg, -⟩ := Continuous.exists_contMDiff_approx I ⊤ F.continuous
    (continuous_const (y := ε * m)) fun _ => mul_pos hε hm
  refine ⟨g, g.contMDiff, fun x hx => ?_⟩
  rw [← hFK x hx, ← dist_eq_norm]
  exact (hg x).le.trans (mul_le_mul_of_nonneg_left (hFK x hx ▸ hmK x hx) hε.le)

/-- **Smooth lifts.** -/
theorem exists_isSmoothLift {N : M → Fin 3 → ℝ} (hN : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ N)
    (hN1 : ∀ x, N x ⬝ᵥ N x = 1) {K : Set M} (hK : IsClosed K) {s₀ : M → ℂ × ℂ}
    (hs : ContinuousOn s₀ K) (hs0 : ∀ x ∈ K, IsSpinor (coordPair (N x)) (s₀ x) ∧ s₀ x ≠ 0) :
    ∃ (U : Set M) (s : M → ℂ × ℂ), IsOpen U ∧ K ⊆ U ∧ IsSmoothLift I U N s ∧
      ∀ x ∈ U, IsSpinor (coordPair (N x)) (s x) ∧ s x ≠ 0 := by
  obtain ⟨g, hg, hgK⟩ := exists_contMDiff_near (I := I) hK hs (fun x hx => (hs0 x hx).2)
    (show (0 : ℝ) < 1 / 4 by norm_num)
  -- the projection
  let P : M → ℂ × ℂ := fun x => project (coordPair (N x)) (g x)
  have hlen : ∀ x, len (coordPair (N x)) = 1 := fun x => len_coordPair (hN1 x)
  have hPeq : P = fun x => (((1 + N x 0 : ℝ) : ℂ) * (g x).1
      + conj (⟨N x 1, N x 2⟩ : ℂ) * (g x).2,
      (⟨N x 1, N x 2⟩ : ℂ) * (g x).1 + ((1 - N x 0 : ℝ) : ℂ) * (g x).2) := by
    funext x
    simp only [P, project, hlen]
    rfl
  have hPs : ContMDiff I 𝓘(ℝ, ℂ × ℂ) ∞ P := by
    have hΦ : ContDiff ℝ ∞ fun q : (Fin 3 → ℝ) × (ℂ × ℂ) =>
        ((((1 + q.1 0 : ℝ) : ℂ) * q.2.1
            + conj (Complex.equivRealProdCLM.symm (q.1 1, q.1 2)) * q.2.2,
          Complex.equivRealProdCLM.symm (q.1 1, q.1 2) * q.2.1
            + ((1 - q.1 0 : ℝ) : ℂ) * q.2.2) : ℂ × ℂ) := by
      have hc : ∀ i, ContDiff ℝ ∞ fun q : (Fin 3 → ℝ) × (ℂ × ℂ) => q.1 i := fun i =>
        (contDiff_apply ℝ ℝ i).comp contDiff_fst
      have hr : ∀ {f : (Fin 3 → ℝ) × (ℂ × ℂ) → ℝ}, ContDiff ℝ ∞ f →
          ContDiff ℝ ∞ fun q => (f q : ℂ) := fun hf => Complex.ofRealCLM.contDiff.comp hf
      have hz : ContDiff ℝ ∞ fun q : (Fin 3 → ℝ) × (ℂ × ℂ) =>
          Complex.equivRealProdCLM.symm (q.1 1, q.1 2) :=
        Complex.equivRealProdCLM.symm.contDiff.comp ((hc 1).prodMk (hc 2))
      exact (((hr (contDiff_const.add (hc 0))).mul (contDiff_fst.comp contDiff_snd)).add
        ((Complex.conjCLE.contDiff.comp hz).mul (contDiff_snd.comp contDiff_snd))).prodMk
        ((hz.mul (contDiff_fst.comp contDiff_snd)).add
          ((hr (contDiff_const.sub (hc 0))).mul (contDiff_snd.comp contDiff_snd)))
    rw [hPeq]
    refine (hΦ.comp_contMDiff (hN.prodMk_space hg)).congr fun x => ?_
    simp [Complex.equivRealProdCLM_symm_apply, Complex.ext_iff]
  have hP0 : ∀ x ∈ K, P x ≠ 0 := by
    intro x hx h0
    have hd := hgK x hx
    have hsn := norm_pos_iff.2 (hs0 x hx).2
    have hsp := (hs0 x hx).1
    obtain ⟨h1, h2⟩ := hsp
    rw [hlen] at h1 h2
    have hsum : ∀ (a : ℝ) (z : ℂ), a ^ 2 + ‖z‖ ^ 2 = 1 → |a| ≤ 1 ∧ ‖z‖ ≤ 1 := fun a z h =>
      ⟨by nlinarith [sq_abs a, abs_nonneg a, norm_nonneg z], by nlinarith [norm_nonneg z]⟩
    obtain ⟨ha, hc⟩ := hsum (N x 0) ⟨N x 1, N x 2⟩ (by
      have := len_sq (coordPair (N x))
      rw [hlen, one_pow] at this
      exact this.symm)
    set p : ℂ × ℂ := g x - s₀ x
    have hp1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
    have hp2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
    have h0' : P x = 0 := h0
    rw [hPeq] at h0'
    obtain ⟨q1, q2⟩ := Prod.mk.injEq .. ▸ (h0' : _ = ((0 : ℂ), (0 : ℂ)))
    have k1 : (2 : ℂ) * (s₀ x).1 = -(((1 + N x 0 : ℝ) : ℂ) * p.1
        + conj (⟨N x 1, N x 2⟩ : ℂ) * p.2) := by
      simp only [coordPair, p, Prod.fst_sub, Prod.snd_sub] at h1 ⊢
      push_cast at h1 q1 ⊢
      linear_combination q1 - h1
    have k2 : (2 : ℂ) * (s₀ x).2 = -((⟨N x 1, N x 2⟩ : ℂ) * p.1
        + ((1 - N x 0 : ℝ) : ℂ) * p.2) := by
      simp only [coordPair, p, Prod.fst_sub, Prod.snd_sub] at h2 ⊢
      push_cast at h2 q2 ⊢
      linear_combination q2 - h2
    have b1 : 2 * ‖(s₀ x).1‖ ≤ 3 * ‖p‖ := by
      have := congrArg norm k1
      rw [norm_mul, norm_neg, RCLike.norm_ofNat] at this
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [abs_le.1 ha, abs_nonneg (1 + N x 0), norm_nonneg p.1, norm_nonneg p.2,
        abs_of_nonneg (show 0 ≤ 1 + N x 0 by linarith [(abs_le.1 ha).1])]
    have b2 : 2 * ‖(s₀ x).2‖ ≤ 3 * ‖p‖ := by
      have := congrArg norm k2
      rw [norm_mul, norm_neg, RCLike.norm_ofNat] at this
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [abs_le.1 ha, abs_nonneg (1 - N x 0), norm_nonneg p.1, norm_nonneg p.2,
        abs_of_nonneg (show 0 ≤ 1 - N x 0 by linarith [(abs_le.1 ha).2])]
    have b : ‖s₀ x‖ ≤ 3 / 2 * ‖p‖ := max_le (by linarith) (by linarith)
    linarith
  -- normalising
  let R : M → ℝ := fun x => Complex.normSq (P x).1 + Complex.normSq (P x).2
  have hU : IsOpen {x | P x ≠ 0} := isOpen_ne.preimage hPs.continuous
  refine ⟨{x | P x ≠ 0}, fun x => (Real.sqrt (R x))⁻¹ • P x, hU, hP0, ?_⟩
  have hpt : ∀ x, P x ≠ 0 → IsSpinor (coordPair (N x)) ((Real.sqrt (R x))⁻¹ • P x) ∧
      Complex.normSq ((Real.sqrt (R x))⁻¹ • P x).1
        + Complex.normSq ((Real.sqrt (R x))⁻¹ • P x).2 = 1 := by
    intro x hx
    have hR : 0 < R x := normSq_add_pos hx
    refine ⟨?_, ?_⟩
    · have h := (isSpinor_project (coordPair (N x)) (g x)).mul ((Real.sqrt (R x))⁻¹ : ℝ)
      simpa [P, Prod.smul_def, Complex.real_smul] using h
    · simp only [Prod.smul_fst, Prod.smul_snd, Complex.real_smul, map_mul, Complex.normSq_ofReal]
      rw [← mul_add, ← mul_inv, Real.mul_self_sqrt hR.le, inv_mul_cancel₀ hR.ne']
  refine ⟨fun x hx => ⟨?_, (hpt x hx).2, spinorDirection_eq (hN1 x) (hpt x hx).1 (hpt x hx).2⟩,
    fun x hx => ⟨(hpt x hx).1, fun h => by simpa [h] using (hpt x hx).2⟩⟩
  have hns : ContDiff ℝ ∞ fun q : ℂ × ℂ => Complex.normSq q.1 + Complex.normSq q.2 := by
    simp only [Complex.normSq_apply]
    have hre := Complex.reCLM.contDiff (n := ∞)
    have him := Complex.imCLM.contDiff (n := ∞)
    exact (((hre.comp contDiff_fst).mul (hre.comp contDiff_fst)).add
      ((him.comp contDiff_fst).mul (him.comp contDiff_fst))).add
      (((hre.comp contDiff_snd).mul (hre.comp contDiff_snd)).add
        ((him.comp contDiff_snd).mul (him.comp contDiff_snd)))
  have hR : 0 < R x := normSq_add_pos hx
  exact ((((hns.contDiffAt.sqrt (x := P x) hR.ne').inv (Real.sqrt_pos.2 hR).ne').smul
    contDiffAt_id).comp_contMDiffAt (hPs x))

/-- **Maps to the circle on a closed set are smooth near it, up to a logarithm.** -/
theorem exists_smooth_extension_circle {K : Set M} (hK : IsClosed K) (a : C(K, Circle)) :
    ∃ (U : Set M) (A : M → ℂ) (h : C(K, ℝ)), IsOpen U ∧ K ⊆ U ∧
      (∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ A x ∧ Complex.normSq (A x) = 1) ∧
      ∀ x : K, A x = (a x : ℂ) * Complex.exp (h x * Complex.I) := by
  classical
  let f : M → ℂ := fun x => if hx : x ∈ K then (a ⟨x, hx⟩ : ℂ) else 1
  have hfK : ∀ x : K, f x = a x := fun x => dif_pos x.2
  have hf : ContinuousOn f K := continuousOn_iff_continuous_domRestrict.2 <| by
    rw [show K.domRestrict f = fun x : K => (a x : ℂ) from funext hfK]
    fun_prop
  obtain ⟨g, hg, hgK⟩ := exists_contMDiff_near (I := I) hK hf
    (fun x hx => by rw [hfK ⟨x, hx⟩]; exact Circle.coe_ne_zero _)
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have hclose : ∀ x : K, ‖g x * conj (a x : ℂ) - 1‖ ≤ 1 / 2 := fun x => by
    have h := hgK x x.2
    rw [hfK x, Circle.norm_coe, mul_one] at h
    have e : g x * conj (a x : ℂ) - 1 = (g x - a x) * conj (a x : ℂ) := by
      rw [sub_mul, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
    rw [e, norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one]
    exact h
  have hg0 : ∀ x ∈ K, g x ≠ 0 := fun x hx h => by
    have := hclose ⟨x, hx⟩
    rw [show g ((⟨x, hx⟩ : K) : M) = 0 from h, zero_mul, zero_sub, norm_neg, norm_one] at this
    norm_num at this
  have hslit : ∀ x : K, g x * conj (a x : ℂ) ∈ Complex.slitPlane := fun x => Or.inl (by
    have h := (abs_le.1 ((Complex.abs_re_le_norm _).trans (hclose x))).1
    simp only [Complex.sub_re, Complex.one_re] at h
    linarith)
  refine ⟨{x | g x ≠ 0}, fun x => ((‖g x‖⁻¹ : ℝ) : ℂ) * g x,
    ⟨fun x => Complex.arg (g x * conj (a x : ℂ)), continuous_iff_continuousAt.2 fun x =>
      ContinuousAt.comp (g := Complex.arg) (f := fun x : K => g x * conj (a x : ℂ))
        (Complex.continuousAt_arg (hslit x))
        ((hg.continuous.comp continuous_subtype_val).mul (by fun_prop)).continuousAt⟩,
    isOpen_ne.preimage hg.continuous, hg0, fun x hx => ⟨?_, ?_⟩, fun x => ?_⟩
  · exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contDiffAt.comp_contMDiffAt
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp_contMDiffAt
        (((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).comp_contMDiffAt (hg x))).prodMk_space
          (hg x))
  · rw [map_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, ← pow_two, ← mul_pow,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hx), one_pow]
  · have h := Complex.norm_mul_exp_arg_mul_I (g x * conj (a x : ℂ))
    rw [norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one] at h
    show ((‖g x‖⁻¹ : ℝ) : ℂ) * g x = (a x : ℂ) * Complex.exp (Complex.arg _ * Complex.I)
    rw [Complex.ofReal_inv, inv_mul_eq_iff_eq_mul₀
      (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hg0 x x.2))), mul_left_comm, h, mul_left_comm,
      Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one, mul_one]

omit [IsManifold I ∞ M] in
/-- **A smooth logarithm near a closed set.** -/
theorem exists_smooth_log {U S : Set M} (hU : IsOpen U) (hS : IsClosed S) (hSU : S ⊆ U) {Q : M → ℂ}
    (hQ : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ Q x ∧ Complex.normSq (Q x) = 1) (h : C(S, ℝ))
    (hQh : ∀ x : S, Q x = Complex.exp (h x * Complex.I)) :
    ∃ (W : Set M) (θ : M → ℝ), IsOpen W ∧ S ⊆ W ∧ W ⊆ U ∧
      ∀ x ∈ W, ContMDiffAt I 𝓘(ℝ) ∞ θ x ∧ Q x = Complex.exp (θ x * Complex.I) := by
  obtain ⟨L, hL⟩ := ContinuousMap.exists_restrict_eq hS h
  let R : M → ℂ := fun x => Q x * Complex.exp (-(L x : ℂ) * Complex.I)
  have hQc : ContinuousOn Q U := fun x hx => (hQ x hx).1.continuousAt.continuousWithinAt
  have hRc : ContinuousOn R U := hQc.mul (by fun_prop)
  have hW : IsOpen (U ∩ R ⁻¹' Complex.slitPlane) :=
    hRc.isOpen_inter_preimage hU Complex.isOpen_slitPlane
  let θ : M → ℝ := fun x => L x + Complex.arg (R x)
  have hexp : ∀ x ∈ U, Q x = Complex.exp (θ x * Complex.I) := fun x hx => by
    have hn : ‖Q x‖ = 1 := by
      have := (hQ x hx).2
      rw [Complex.normSq_eq_norm_sq] at this
      nlinarith [norm_nonneg (Q x)]
    have h1 := Complex.norm_mul_exp_arg_mul_I (R x)
    rw [norm_mul, hn, one_mul, show -(L x : ℂ) * Complex.I = ((-L x : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul] at h1
    simp only [θ, Complex.ofReal_add, add_mul, Complex.exp_add]
    rw [h1]
    simp only [R, neg_mul]
    rw [mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hθc : ∀ x ∈ U ∩ R ⁻¹' Complex.slitPlane, ContinuousAt θ x := fun x hx =>
    L.continuous.continuousAt.add ((Complex.continuousAt_arg hx.2).comp
      (hRc.continuousAt (hU.mem_nhds hx.1)))
  refine ⟨U ∩ R ⁻¹' Complex.slitPlane, θ, hW, fun x hx => ⟨hSU hx, ?_⟩, inter_subset_left,
    fun x hx => ⟨?_, hexp x hx.1⟩⟩
  · have e : L x = h ⟨x, hx⟩ := DFunLike.congr_fun hL ⟨x, hx⟩
    show Q x * _ ∈ Complex.slitPlane
    rw [hQh ⟨x, hx⟩, e, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
    exact Complex.one_mem_slitPlane
  · let G : M → ℂ := fun y => Q y * Complex.exp (-(θ x : ℂ) * Complex.I)
    have hG : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ G x :=
      (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contDiffAt.comp_contMDiffAt
        ((hQ x hx.1).1.prodMk_space contMDiffAt_const)
    have hGx : G x = 1 := by
      simp only [G]
      rw [hexp x hx.1, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
    have hev : θ =ᶠ[𝓝 x] fun y => θ x + (Complex.log (G y)).im := by
      have hnear : ∀ᶠ y in 𝓝 x, |θ y - θ x| < 1 := by
        filter_upwards [(hθc x hx).eventually (Metric.ball_mem_nhds (θ x) one_pos)] with y hy
        simpa [Real.dist_eq] using hy
      filter_upwards [hnear, hW.mem_nhds hx] with y hy hyW
      have hy' := abs_lt.1 hy
      have e : G y = Complex.exp (((θ y - θ x : ℝ) : ℂ) * Complex.I) := by
        simp only [G]
        rw [hexp y hyW.1, ← Complex.exp_add]
        push_cast
        ring_nf
      rw [e, Complex.log_exp (by simp; linarith [Real.two_le_pi])
        (by simp; linarith [Real.two_le_pi])]
      simp
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
    exact contMDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp_contMDiffAt
      (((Complex.contDiffAt_log (hGx ▸ Complex.one_mem_slitPlane)).restrict_scalars ℝ
        ).comp_contMDiffAt hG))

end SeibergWitten
