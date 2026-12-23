/-
The polynomials of an end with many sheets in flat coordinates.
-/
import Canon.Lemmas.EmbeddedContact.Ends.HasDecay
import Canon.Lemmas.SeibergWitten.VortexSurface.SheetSection
import Canon.Lemmas.SeibergWitten.VortexLine.Cutoff

/-!
# The polynomials of an end in flat coordinates

Near a closed orbit the ends of a current are the roots of polynomials. If the flow near the orbit
is a rotation, then there are coordinates in which it is a translation. In these coordinates the
polynomials are holomorphic, since the current is.

## Main definitions

* `SeibergWitten.VortexSurface.flatPolynomial`: the polynomials in these coordinates.

## Main results

* `SeibergWitten.VortexSurface.differentiableAt_of_defect_eq_zero`: sections with complex linear
  derivatives are holomorphic in flat coordinates.
* `SeibergWitten.VortexSurface.IsPolynomialEnd.exists_eq_prod`: the polynomials are holomorphic, and
  their roots outside the core are simple.
-/

open Complex Filter Polynomial Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexEnd VortexLine

section Polynomial

variable {m k : ℕ} {ν ς : ℝ} {c : Fin m → ℝ × ℝ → ℂ}

/-- A polynomial that vanishes at zero to the order `k`. -/
theorem X_pow_dvd_of_eventually_eq {P : ℂ[X]} {f : ℂ → ℂ} (hf : ContinuousAt f 0)
    (h : ∀ᶠ z in 𝓝 0, P.eval z = f z * z ^ k) : X ^ k ∣ P := by
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    obtain ⟨Q, rfl⟩ : X ∣ P := X_dvd_iff.2 (by
      rw [coeff_zero_eq_eval_zero, h.self_of_nhds, zero_pow k.succ_ne_zero, mul_zero])
    rw [pow_succ']
    refine mul_dvd_mul_left X (ih ?_)
    refine (ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE Q.continuous.continuousAt
      (hf.mul (continuousAt_id.pow k))).1 ?_
    filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hz0
    refine mul_left_cancel₀ (show z ≠ 0 from hz0) ?_
    rw [eval_mul, eval_X] at hz
    rw [hz, pow_succ', Pi.mul_apply, Pi.pow_apply, id, mul_left_comm]

/-- The roots of a polynomial with small lower coefficients are small. -/
theorem norm_lt_of_add_sum_eq_zero {c : Fin m → ℂ} {r : ℝ} (hr : 0 < r)
    (hc : ∑ j, ‖c j‖ * r ^ (j : ℕ) < r ^ m) {χ : ℝ} (hχ : χ ∈ Icc (0 : ℝ) 1) {z : ℂ}
    (h : z ^ m + χ • ∑ j, c j * z ^ (j : ℕ) = 0) : ‖z‖ < r := by
  by_contra! h1
  have h2 := congrArg norm (eq_neg_of_add_eq_zero_left h)
  rw [norm_neg, norm_smul, norm_pow, Real.norm_of_nonneg hχ.1] at h2
  have h3 : 1 ≤ ‖z‖ / r := (one_le_div hr).2 h1
  have h4 : ‖z‖ = ‖z‖ / r * r := (div_mul_cancel₀ _ hr.ne').symm
  refine h2.not_gt ?_
  calc χ * ‖∑ j, c j * z ^ (j : ℕ)‖ ≤ ‖∑ j, c j * z ^ (j : ℕ)‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hχ.2
    _ ≤ ∑ j, (‖z‖ / r) ^ m * (‖c j‖ * r ^ (j : ℕ)) := norm_sum_le_of_le _ fun j _ => by
        rw [norm_mul, norm_pow, h4, mul_pow, mul_left_comm, ← h4]
        gcongr ?_ * _
        exact pow_le_pow_right₀ h3 j.2.le
    _ = (‖z‖ / r) ^ m * ∑ j, ‖c j‖ * r ^ (j : ℕ) := (Finset.mul_sum ..).symm
    _ < (‖z‖ / r) ^ m * r ^ m := by gcongr
    _ = ‖z‖ ^ m := by rw [← mul_pow, ← h4]

/-- A monic polynomial with as many different roots as its degree. -/
theorem eq_prod_of_card_eq {Q : ℂ[X]} (hQ : Q.Monic) {A : Finset ℂ} (hA : A.card = Q.natDegree)
    (h : ∀ a ∈ A, Q.eval a = 0) : Q = ∏ a ∈ A, (X - C a) := by
  have h1 : A.val = Q.roots := Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset A.nodup).2
    fun a ha => (mem_roots hQ.ne_zero).2 (h a ha)) ((card_roots' Q).trans hA.ge)
  rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hQ (h1 ▸ hA), ← h1]
  rfl

variable (ν ς c) in
/-- The polynomials of an end in the coordinates in which the flow along the orbit is a
translation. -/
def flatPolynomial (b : ℂ) : ℂ[X] :=
  X ^ m + ∑ j : Fin m, C (exp (-((m - (j : ℕ)) * ν * (ς * b.im)) * I) * c j (b.re, ς * b.im)) *
    X ^ (j : ℕ)

/-- The values of the polynomials. -/
theorem eval_flatPolynomial (hς : ς = 1 ∨ ς = -1) (s t : ℝ) (z : ℂ) :
    (flatPolynomial ν ς c ⟨s, ς * t⟩).eval (exp (-(ν * t * I)) * z) =
      exp (-(m * ν * t * I)) * (z ^ m + ∑ j, c j (s, t) * z ^ (j : ℕ)) := by
  have h1 : ς * (ς * t) = t := by rcases hς with rfl | rfl <;> ring
  have h2 : (ς : ℂ) * (ς * t : ℝ) = t := by rw [← ofReal_mul, h1]
  rw [flatPolynomial, eval_add, eval_pow, eval_X, eval_finsetSum, mul_add, mul_pow, ← exp_nat_mul,
    Finset.mul_sum]
  simp only [h1, h2, eval_mul, eval_C, eval_pow, eval_X, mul_pow, ← exp_nat_mul]
  refine congrArg₂ _ (by ring_nf) (Finset.sum_congr rfl fun j _ => ?_)
  have h3 : exp (-(m * ν * t * I)) =
      exp (-((m - (j : ℕ)) * ν * t) * I) * exp ((j : ℕ) * -(ν * t * I)) := by
    rw [← exp_add]
    ring_nf
  rw [h3]
  ring

/-- The roots of the polynomials are small. -/
theorem norm_lt_of_eval_flatPolynomial (hς : ς = 1 ∨ ς = -1) {r : ℝ} (hr : 0 < r) {b w : ℂ}
    (hc : ∑ j, ‖c j (b.re, ς * b.im)‖ * r ^ (j : ℕ) < r ^ m)
    (hw : (flatPolynomial ν ς c b).eval w = 0) : ‖w‖ < r := by
  obtain ⟨t, ht⟩ : ∃ t, ς * b.im = t := ⟨_, rfl⟩
  have hb : (⟨b.re, ς * t⟩ : ℂ) = b := by
    rw [← ht]
    refine Complex.ext rfl ?_
    rcases hς with rfl | rfl <;> simp
  have h1 := eval_flatPolynomial (ν := ν) (c := c) hς b.re t (exp (ν * t * I) * w)
  rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul, hb, hw, eq_comm, mul_eq_zero,
    or_iff_right (exp_ne_zero _)] at h1
  have h2 := norm_lt_of_add_sum_eq_zero hr (ht ▸ hc) (right_mem_Icc.2 zero_le_one)
    (by rwa [one_smul])
  rwa [norm_mul, show (ν * t * I : ℂ) = (ν * t : ℝ) * I by push_cast; ring, norm_exp_ofReal_mul_I,
    one_mul] at h2

theorem coeff_flatPolynomial (b : ℂ) (j : Fin m) : (flatPolynomial ν ς c b).coeff j =
    exp (-((m - (j : ℕ)) * ν * (ς * b.im)) * I) * c j (b.re, ς * b.im) := by
  rw [flatPolynomial, coeff_add, coeff_X_pow, if_neg j.2.ne, zero_add, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, Fin.val_inj, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem monic_flatPolynomial (b : ℂ) : (flatPolynomial ν ς c b).Monic :=
  monic_X_pow_add (degree_sum_fin_lt _)

theorem natDegree_flatPolynomial (b : ℂ) : (flatPolynomial ν ς c b).natDegree = m := by
  have h1 := degree_sum_fin_lt fun j : Fin m =>
    exp (-((m - (j : ℕ)) * ν * (ς * b.im)) * I) * c j (b.re, ς * b.im)
  rw [← degree_X_pow (R := ℂ) m] at h1
  exact natDegree_eq_of_degree_eq_some ((degree_add_eq_left_of_degree_lt h1).trans (degree_X_pow m))

end Polynomial

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {ν ς : ℝ}

include he in
/-- Where the derivative of a section is complex linear, the section is holomorphic in the
coordinates in which the flow along the orbit is a translation. -/
theorem differentiableAt_of_defect_eq_zero {T : LinearTube e}
    (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) {σ : ℝ → Y → ℍ[ℝ]} {b w z : ℂ}
    (hz : exp (ν * (ς * b.im) * I) * w = z) (hzT : ‖z‖ < T.radius)
    (hv : v (T (ς * b.im, z)) = ![1, 0, 0])
    (hσ : DifferentiableAt ℝ (fun x : ℝ × ℝ × ℂ => σ x.1 (T x.2)) (ς * b.re, ς * b.im, z))
    (hd : ∀ h, defect e v σ (ς * b.re) (T (ς * b.im, z)) h = 0) {g : ℂ → ℂ}
    (hg : DifferentiableAt ℝ g b) (hσg : ∀ᶠ b' : ℂ in 𝓝 b, σ (ς * b'.re)
      (T (ς * b'.im, exp (ν * (ς * b'.im) * I) * w)) = orbitSpinor (g b')) :
    DifferentiableAt ℂ g b := by
  have h1 : HasFDerivAt (fun b' : ℂ => (ν * (ς * b'.im) * I : ℂ))
      ((ν * ς * I : ℂ) • (ofRealCLM ∘L imCLM)) b :=
    ((ofRealCLM ∘L imCLM).hasFDerivAt.const_mul (ν * ς * I : ℂ)).congr_of_eventuallyEq
      (.of_forall fun b' => by simp; ring)
  have h2 := ((ς • reCLM).hasFDerivAt (x := b)).prodMk
    (((ς • imCLM).hasFDerivAt (x := b)).prodMk (h1.cexp.mul_const w))
  have h3 := HasFDerivAt.comp (g := fun x : ℝ × ℝ × ℂ => σ x.1 (T x.2)) b
    (by simpa [hz] using hσ.hasFDerivAt) h2
  have h4 (d : ℂ) : fderiv ℝ (fun x : ℝ × ℝ × ℂ => σ x.1 (T x.2)) (ς * b.re, ς * b.im, z)
      (ς * d.re, ς * d.im, ν * ς * I * d.im * z) = orbitSpinor (fderiv ℝ g b d) := by
    rw [← (fderiv_orbitSpinor hg).2 d, ← EventuallyEq.fderiv_eq hσg]
    refine ((congrArg (fun L : ℂ →L[ℝ] ℍ[ℝ] => L d) h3.fderiv).trans ?_).symm
    refine congrArg (fderiv ℝ (fun x : ℝ × ℝ × ℂ => σ x.1 (T x.2)) (ς * b.re, ς * b.im, z))
      (Prod.ext rfl (Prod.ext rfl ?_))
    simp [← hz]
    ring
  have h5 (h : ℍ[ℝ]) (d : ℂ) (h1 : h.re = ς * d.re) (h2 : h.imI = ς * d.im) (h3 : h.imJ = 0)
      (h6 : h.imK = 0) : pathDeriv e σ (ς * b.re) (T (ς * b.im, z)) h =
        orbitSpinor (fderiv ℝ g b d) := by
    refine (pathDeriv_tube (he := he) T (q := (ς * b.re, ς * b.im, z)) hzT hσ h).trans
      (.trans (congrArg _ ?_) (h4 d))
    rw [h1, h2, h3, h6, LinearTube.field]
    refine Prod.ext rfl (Prod.ext (by simp) ?_)
    simp [flow, (hν _).1, (hν _).2, show (⟨0, 0⟩ : ℂ) = 0 from rfl]
    ring
  have h6 := hd (ς : ℍ[ℝ])
  rw [defect, hv, h5 _ I, h5 _ 1] at h6
  · have h7 := congrArg QuaternionAlgebra.imJ h6
    have h8 := congrArg QuaternionAlgebra.imK h6
    simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, orbitSpinor_components] at h7 h8
    refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨hg, ?_⟩
    apply Complex.ext <;> simp <;> linarith
  all_goals simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]


omit [IsManifold (𝓡 3) ∞ Y] in
/-- Near the core the polynomials are not cut off. -/
theorem endPolynomial_eq {T : LinearTube e} {m : ℕ} {c : Fin m → ℝ × ℝ → ℂ} {s : ℝ} {p : ℝ × ℂ}
    (hp : ‖p.2‖ ≤ T.radius / 6) :
    endPolynomial T c s p = p.2 ^ m + ∑ j, c j (s, p.1) * p.2 ^ (j : ℕ) := by
  rw [endPolynomial, T.cutoff_eq_one (by simpa using (by linarith : 2 * ‖p.2‖ ≤ T.radius / 3)),
    one_smul]

theorem orbitSpinor_injective : Function.Injective orbitSpinor := fun _ _ h =>
  Complex.ext (congrArg QuaternionAlgebra.imJ h) (neg_injective (congrArg QuaternionAlgebra.imK h))

section End

variable {ι : Type*} {T : ι → LinearTube e} {k m : ι → ℕ} {Z : Set (ℝ × Y)}
  {c : (i : ι) → Fin (m i) → ℝ × ℝ → ℂ} {i : ι} (hT : (T i).IsAdapted he u v b₀)
  (hν : ∀ t, (T i).rotation t = ν ∧ (T i).shear t = 0)
  (hk : ∀ p ∈ Z, ∀ i t, k i ≠ 0 → p.2 ≠ T i (t, 0)) (hς : ς = 1 ∨ ς = -1)

/-- The values of the sections in the tube. -/
theorem IsPolynomialEnd.extend_apply (hc : IsPolynomialEnd he u v T k Z ς c) {s : ℝ} {p : ℝ × ℂ}
    (hp : ‖p.2‖ < (T i).radius) : (T i).extend (fun q => orbitSpinor
      (endPolynomial (T i) (c i) s q)) (T i p) = orbitSpinor (endPolynomial (T i) (c i) s p) :=
  (T i).extend_apply (fun t z => by simp only [endPolynomial, hc.periodic]) hp

/-- The polynomials tend to powers. -/
theorem IsPolynomialEnd.eventually_sum_lt (hc : IsPolynomialEnd he u v T k Z ς c) (i : ι) {r : ℝ}
    (hr : 0 < r) : ∀ᶠ s in atTop, ∀ t, (∀ j, ContDiffAt ℝ ∞ (c i j) (s, t)) ∧
      ∑ j, ‖c i j (s, t)‖ * r ^ (j : ℕ) < r ^ m i := by
  choose δ hδ h using hc.exists_hasDecay i
  have h1 : Tendsto (fun x => ∑ j, ‖c i j x‖ * r ^ (j : ℕ)) (comap Prod.fst atTop) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun j _ =>
      ((h j).tendsto (hδ j)).norm.mul_const (r ^ (j : ℕ))
  exact (eventually_comap.1 ((eventually_all.2 fun j => (h j).eventually_contDiffAt).and
    (h1.eventually_lt_const (pow_pos hr _)))).mono fun s hs t => hs (s, t) rfl

include hT hν hk hς

/-- **The polynomials of an end** are holomorphic in the flat coordinates, and their roots are
simple outside the core. -/
theorem IsPolynomialEnd.exists_eq_prod (hc : IsPolynomialEnd he u v T k Z ς c)
    (hm : ∀ᶠ s in atTop, ∀ t,
      {z | ‖z‖ < (T i).radius / 2 ∧ (ς * s, T i (t, z)) ∈ Z}.ncard + k i = m i) :
    ∃ S, (∀ j, DifferentiableOn ℂ (fun b => (flatPolynomial ν ς (c i) b).coeff j) {b | S < b.re}) ∧
      ∀ s t, S < s → ∃ A : Finset ℂ, A.card + k i = m i ∧ (k i ≠ 0 → 0 ∉ A) ∧
        flatPolynomial ν ς (c i) ⟨s, ς * t⟩ = X ^ k i * ∏ a ∈ A, (X - C a) ∧
        ∀ z, ‖z‖ < (T i).radius / 2 →
          ((ς * s, T i (t, z)) ∈ Z ↔ exp (-(ν * t * I)) * z ∈ A) := by
  have hR := (T i).radius_pos
  have hςς (s : ℝ) : ς * (ς * s) = s := by rcases hς with rfl | rfl <;> ring
  obtain ⟨S, hS⟩ := eventually_atTop.1 (((hc.eventually_sum_lt i (r := (T i).radius / 6)
    (by positivity)).and (hc.eventually_isSectionAt i)).and hm)
  -- roots in the tube
  have hroot {s t z} (hs : S ≤ s) (hz : ‖z‖ < (T i).radius) (hzZ : (ς * s, T i (t, z)) ∈ Z) :
      ‖z‖ < (T i).radius / 6 ∧ z ^ m i + ∑ j, c i j (s, t) * z ^ (j : ℕ) = 0 := by
    have h2 := ((hS s hs).1.2 (t, z) hz).eventually_eq_zero_iff.self_of_nhds.2 (.inl hzZ)
    rw [hc.extend_apply hz, hςς, ← norm_eq_zero, norm_orbitSpinor, norm_eq_zero] at h2
    have h3 := norm_lt_of_add_sum_eq_zero (by positivity) ((hS s hs).1.1 t).2
      ((T i).cutoff_mem_Icc _) h2
    exact ⟨h3, (endPolynomial_eq (p := (t, z)) h3.le).symm.trans h2⟩
  -- the core
  have hX {s t} (hs : S ≤ s) : X ^ k i ∣ flatPolynomial ν ς (c i) ⟨s, ς * t⟩ := by
    rcases eq_or_ne (k i) 0 with hk0 | hk0
    · simp [hk0]
    obtain ⟨f, -, hf⟩ := ((hS s hs).1.2 (t, 0) (by simpa)).exists_eq i t hk0 rfl
    have h1 : Tendsto (fun w : ℂ => (ς * s, t, exp (ν * t * I) * w)) (𝓝 0) (𝓝 (ς * s, t, 0)) := by
      refine tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds ?_)
      simpa using (continuous_const_mul (exp (ν * t * I))).tendsto 0
    refine X_pow_dvd_of_eventually_eq (f := fun w => exp (-(m i * ν * t * I)) *
      f (ς * s, t, exp (ν * t * I) * w) * exp (ν * t * I) ^ k i) ?_ ?_
    · have h2 : ContinuousAt (fun w => f (ς * s, t, exp (ν * t * I) * w)) 0 :=
        ContinuousAt.comp (g := f) (by simpa using hf.self_of_nhds.1.continuousAt) (by fun_prop)
      exact (continuousAt_const.mul h2).mul continuousAt_const
    · have h2 : Continuous fun x : ℝ × ℝ × ℂ => ‖x.2.2‖ := by fun_prop
      filter_upwards [h1.eventually hf, h1.eventually (h2.continuousAt.eventually_lt_const
        (by simpa : ‖(0 : ℂ)‖ < (T i).radius / 6))] with w hw hw'
      have h2 := hw.2
      rw [hc.extend_apply (hw'.trans (by linarith)), hςς, endPolynomial_eq hw'.le] at h2
      have h3 := eval_flatPolynomial (ν := ν) (c := c i) hς s t (exp (ν * t * I) * w)
      rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul] at h3
      rw [h3, orbitSpinor_injective h2, mul_pow]
      ring
  -- the roots
  have hprod {s} (hs : S ≤ s) (t) : ∃ A : Finset ℂ, A.card + k i = m i ∧ (k i ≠ 0 → 0 ∉ A) ∧
      flatPolynomial ν ς (c i) ⟨s, ς * t⟩ = X ^ k i * ∏ a ∈ A, (X - C a) ∧
      ∀ z, ‖z‖ < (T i).radius / 2 → ((ς * s, T i (t, z)) ∈ Z ↔ exp (-(ν * t * I)) * z ∈ A) := by
    classical
    have hP := monic_flatPolynomial (ν := ν) (ς := ς) (c := c i) ⟨s, ς * t⟩
    let N := {z | ‖z‖ < (T i).radius / 2 ∧ (ς * s, T i (t, z)) ∈ Z}
    have hinj : Function.Injective (exp (-(ν * t * I)) * ·) := mul_right_injective₀ (exp_ne_zero _)
    have hN (z) (hz : z ∈ N) :
        (flatPolynomial ν ς (c i) ⟨s, ς * t⟩).eval (exp (-(ν * t * I)) * z) = 0 := by
      rw [eval_flatPolynomial hς, (hroot hs (hz.1.trans (by linarith)) hz.2).2, mul_zero]
    have hNf : N.Finite := ((finite_setOfPred_isRoot hP.ne_zero).preimage hinj.injOn).subset hN
    let A := hNf.toFinset.image (exp (-(ν * t * I)) * ·)
    have hzA (z) : exp (-(ν * t * I)) * z ∈ A ↔ z ∈ N :=
      (hinj.mem_finset_image).trans hNf.mem_toFinset
    have hA : A.card + k i = m i := by
      rw [Finset.card_image_of_injective _ hinj, ← ncard_eq_toFinset_card _ hNf]
      exact (hS s hs).2 t
    have hA0 (hk0 : k i ≠ 0) : 0 ∉ A := fun h0 => by
      rw [← mul_zero (exp (-(ν * t * I))), hzA] at h0
      exact hk _ h0.2 i t hk0 rfl
    obtain ⟨Q, hQ⟩ := hX hs (t := t)
    have hQm : Q.Monic := (monic_X_pow _).of_mul_monic_left (hQ ▸ hP)
    have hQd := congrArg natDegree hQ
    rw [natDegree_flatPolynomial, (monic_X_pow _).natDegree_mul hQm, natDegree_X_pow] at hQd
    refine ⟨A, hA, hA0, hQ.trans (congrArg _ (eq_prod_of_card_eq hQm (by omega) fun a ha => ?_)),
      fun z hz => ⟨fun h => (hzA z).2 ⟨hz, h⟩, fun h => ((hzA z).1 h).2⟩⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 ha
    have h1 := hN z (hNf.mem_toFinset.1 hz)
    rw [hQ, eval_mul, eval_pow, eval_X, mul_eq_zero] at h1
    refine h1.resolve_left fun h2 => ?_
    have hk0 : k i ≠ 0 := fun hk0 => by simp [hk0] at h2
    exact hA0 hk0 (eq_zero_of_pow_eq_zero h2 ▸ ha)
  refine ⟨S, fun j b hb => ?_, fun s t hs => hprod hs.le t⟩
  have hb' : (⟨b.re, ς * (ς * b.im)⟩ : ℂ) = b := Complex.ext rfl (hςς _)
  let P : ℂ → ℂ[X] := flatPolynomial ν ς (c i)
  have hPd (b) : (P b).natDegree = m i := natDegree_flatPolynomial b
  have hPm (b) : (P b).coeff (m i) = 1 := hPd b ▸ monic_flatPolynomial b
  have hP0 (b) {j} (hj : m i < j) : (P b).coeff j = 0 :=
    coeff_eq_zero_of_natDegree_lt ((hPd b).trans_lt hj)
  -- the coefficients are differentiable
  have hd (j : ℕ) : DifferentiableAt ℝ (fun b => (P b).coeff j) b := by
    rcases lt_trichotomy j (m i) with hj | rfl | hj
    · have h1 : DifferentiableAt ℝ (fun b : ℂ => c i ⟨j, hj⟩ (b.re, ς * b.im)) b :=
        DifferentiableAt.comp (g := c i ⟨j, hj⟩) b ((((hS b.re hb.le).1.1 (ς * b.im)).1
          ⟨j, hj⟩).differentiableAt (by simp)) (by fun_prop)
      rw [show (fun b => (P b).coeff j) = _ from
        funext fun b => coeff_flatPolynomial (ν := ν) (ς := ς) (c := c i) b ⟨j, hj⟩]
      refine DifferentiableAt.mul ?_ h1
      have h2 : DifferentiableAt ℝ (fun b : ℂ => (b.im : ℂ)) b :=
        (ofRealCLM ∘L imCLM).differentiableAt
      fun_prop
    · simp only [hPm]
      exact differentiableAt_const _
    · simp only [fun b => hP0 b hj]
      exact differentiableAt_const _
  -- the antiholomorphic part of the derivative
  let d (j : ℕ) : ℂ := fderiv ℝ (fun b => (P b).coeff j) b I -
    I * fderiv ℝ (fun b => (P b).coeff j) b 1
  have hd0 {j : ℕ} {x : ℂ} (h : ∀ᶠ b in 𝓝 b, (P b).coeff j = x) : d j = 0 := by
    simp only [d, EventuallyEq.fderiv_eq (show (fun b => (P b).coeff j) =ᶠ[𝓝 b] fun _ => x from h)]
    simp
  let D : ℂ[X] := ∑ j ∈ Finset.range (m i + 1), C (d j) * X ^ j
  have hDd (j) : D.coeff j = d j := by
    simp only [D, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h
    · rfl
    · exact (hd0 (.of_forall fun b => hP0 b (by omega))).symm
  obtain ⟨A, hA, hA0, hPA, hAZ⟩ := hprod hb.le (ς * b.im)
  have hD : D = 0 := by
    obtain ⟨D', hD'⟩ : X ^ k i ∣ D := X_pow_dvd_iff.2 fun l hl => by
      rw [hDd]
      refine hd0 (x := 0) ?_
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hb] with b' hb'
      have h1 := X_pow_dvd_iff.1 (hX (t := ς * b'.im) (show S ≤ b'.re from le_of_lt hb')) l hl
      rwa [hςς] at h1
    suffices h : D' = 0 by rw [hD', h, mul_zero]
    refine eq_zero_of_degree_lt_of_eval_finset_eq_zero A ?_ fun a ha => ?_
    · have h1 : D.degree < m i := (degree_lt_iff_coeff_zero _ _).2 fun l hl => by
        rw [hDd]
        rcases hl.eq_or_lt with rfl | hl
        · exact hd0 (.of_forall hPm)
        · exact hd0 (.of_forall fun b => hP0 b hl)
      rw [hD', degree_mul, degree_X_pow, ← hA, add_comm, Nat.cast_add] at h1
      exact lt_of_add_lt_add_right h1
    · have h2 := HasFDerivAt.fun_sum (u := Finset.range (m i + 1)) fun j _ =>
        (hd j).hasFDerivAt.mul_const (a ^ j)
      rw [← show (fun b => (P b).eval a) = fun b => ∑ j ∈ Finset.range (m i + 1),
        (P b).coeff j * a ^ j from funext fun b => by rw [eval_eq_sum_range, hPd]] at h2
      have h3 : D.eval a = fderiv ℝ (fun b => (P b).eval a) b I -
          I * fderiv ℝ (fun b => (P b).eval a) b 1 := by
        rw [h2.fderiv]
        simp only [D, d, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, _root_.sum_apply,
          _root_.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hE (b : ℂ) : exp (-(ν * (ς * b.im : ℝ) * I)) * exp (ν * (ς * b.im) * I) = 1 := by
        rw [← exp_add, ofReal_mul, neg_add_cancel, exp_zero]
      obtain ⟨z, hz⟩ : ∃ z, exp (ν * (ς * b.im) * I) * a = z := ⟨_, rfl⟩
      have hza : exp (-(ν * (ς * b.im : ℝ) * I)) * z = a := by rw [← hz, ← mul_assoc, hE, one_mul]
      have hPa : (P b).eval a = 0 := by
        rw [← hb', show P ⟨b.re, ς * (ς * b.im)⟩ = _ from hPA, eval_mul, eval_prod,
          Finset.prod_eq_zero ha (by simp), mul_zero]
      have hz6 : ‖z‖ < (T i).radius / 6 := by
        have h4 := norm_lt_of_eval_flatPolynomial hς (by positivity) ((hS b.re hb.le).1.1 _).2 hPa
        rwa [← hza, norm_mul, show (-(ν * (ς * b.im : ℝ) * I) : ℂ) = (-(ν * (ς * b.im)) : ℝ) * I by
          push_cast; ring, norm_exp_ofReal_mul_I, one_mul] at h4
      have hzR : ‖z‖ < (T i).radius := by linarith
      have hzZ := (hAZ z (by linarith)).2 (hza.symm ▸ ha)
      have hs := (hS b.re hb.le).1.2 (ς * b.im, z) hzR
      have him : DifferentiableAt ℝ (fun b : ℂ => (b.im : ℂ)) b :=
        (ofRealCLM ∘L imCLM).differentiableAt
      have hexp : DifferentiableAt ℝ (fun b : ℂ => exp (m i * ν * (ς * b.im) * I)) b := by fun_prop
      have h4 : DifferentiableAt ℂ (fun b => exp (m i * ν * (ς * b.im) * I) * (P b).eval a) b := by
        refine differentiableAt_of_defect_eq_zero (he := he) hν hz hzR (hT.field_eq _ hzR) ?_
          (hs.eventually_defect.self_of_nhds hzZ) (hexp.mul h2.differentiableAt) ?_
        · exact (ContMDiffAt.comp (g := fun q : ℝ × Y => (T i).extend (fun p => orbitSpinor
            (endPolynomial (T i) (c i) (ς * q.1) p)) q.2) (ς * b.re, ς * b.im, z)
            hs.eventually_contMDiffAt.self_of_nhds (contMDiffAt_tube (T i)
              (q := (ς * b.re, ς * b.im, z)) hzR)).contDiffAt.differentiableAt (by simp)
        · have h5 : Continuous fun b : ℂ => exp (ν * (ς * b.im) * I) * a := by fun_prop
          filter_upwards [h5.norm.continuousAt.eventually_lt_const (hz.symm ▸ hz6)] with b' h6
          have h7 := eval_flatPolynomial (ν := ν) (c := c i) hς b'.re (ς * b'.im)
            (exp (ν * (ς * b'.im) * I) * a)
          rw [← mul_assoc, hE, one_mul, show (⟨b'.re, ς * (ς * b'.im)⟩ : ℂ) = b' from
            Complex.ext rfl (hςς _)] at h7
          rw [hc.extend_apply (p := (ς * b'.im, _)) (h6.trans (by linarith)), hςς,
            endPolynomial_eq (le_of_lt h6), show (P b').eval a = _ from h7]
          refine congrArg orbitSpinor (((mul_assoc _ _ _).symm.trans ?_).symm)
          rw [← exp_add, ofReal_mul, add_neg_cancel, exp_zero]
          exact one_mul _
      have h5 : D.eval a = 0 := by
        have h5 := (differentiableAt_complex_iff_differentiableAt_real.1 h4).2
        have h6 (x : ℂ) : fderiv ℝ (fun b => exp (m i * ν * (ς * b.im) * I) * (P b).eval a) b x =
            exp (m i * ν * (ς * b.im) * I) * fderiv ℝ (fun b => (P b).eval a) b x := by
          rw [fderiv_fun_mul hexp h2.differentiableAt]
          simp [hPa]
        rw [h6, h6, smul_eq_mul, mul_left_comm I] at h5
        rw [h3, sub_eq_zero]
        exact mul_left_cancel₀ (exp_ne_zero _) h5
      rw [hD', eval_mul, eval_pow, eval_X] at h5
      refine (mul_eq_zero.1 h5).resolve_left fun h => ?_
      have hk0 : k i ≠ 0 := fun hk0 => by simp [hk0] at h
      exact hA0 hk0 (eq_zero_of_pow_eq_zero h ▸ ha)
  exact (differentiableAt_complex_iff_differentiableAt_real.2 ⟨hd j, sub_eq_zero.1
    ((hDd j).symm.trans (by rw [hD, coeff_zero]))⟩).differentiableWithinAt

end End

end SeibergWitten.VortexSurface
