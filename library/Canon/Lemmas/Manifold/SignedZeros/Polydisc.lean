/-
Zeros of pairs of functions on a polydisc.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Strands
import Canon.Lemmas.Manifold.SignedZeros.Homotopy
import Canon.Lemmas.Manifold.SignedZeros.Product
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Wirtinger
import Canon.Lemmas.Topology.LogPieces
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Zeros of a pair of functions on a polydisc

Let `a` and `b` be continuous on the closed polydisc in the space of two complex variables, `a`
without zeros where the first variable has norm one and `b` where the second has.  The pair `(a, b)`
has as many zeros, with signs, as the product of the winding numbers of `a` and `b` on the two
circles.

## Main results

* `SignedZeros.exists_log_circle`, `SignedZeros.exists_log_solidTorus`: functions without zeros on
  the circle and on the solid torus.
* `SignedZeros.hasZeroNumber_mul`: the number of zeros of a pair of functions.
-/

open Complex Set StableMappingClass.Moduli
open EmbeddedContact.Ends (HasWinding)
open scoped ComplexConjugate ContDiff Real

namespace SignedZeros

/-- A function without zeros on the circle is the power given by its winding number times an
exponential. -/
theorem exists_log_circle {f : ℂ → ℂ} (hf : ContinuousOn f (Metric.sphere 0 1)) {m : ℤ}
    (hm : HasWinding (fun t => f (exp (2 * π * t * I))) 1 m) :
    ∃ ℓ : Circle → ℂ, Continuous ℓ ∧ ∀ z : Circle, f z = (z : ℂ) ^ m * exp (ℓ z) := by
  obtain ⟨h0, φ, hφ, hfφ, hm⟩ := hm
  have hc : Continuous fun t : ℝ => f (exp (2 * π * t * I)) := hf.comp_continuous (by fun_prop)
    fun t => by
      rw [mem_sphere_zero_iff_norm]
      exact_mod_cast norm_exp_ofReal_mul_I (2 * π * t)
  let M : ℝ → ℂ := fun t => Real.log ‖f (exp (2 * π * t * I))‖ + 2 * π * (φ t - m * t) * I
  have hM : Continuous M := by
    have h1 : Continuous fun t : ℝ => Real.log ‖f (exp (2 * π * t * I))‖ :=
      hc.norm.log fun t => norm_ne_zero_iff.2 (h0 t)
    fun_prop
  have hMe (t : ℝ) : f (exp (2 * π * t * I)) = exp (2 * π * t * I) ^ m * exp (M t) := by
    have h1 : m * (2 * π * t * I) + M t =
        Real.log ‖f (exp (2 * π * t * I))‖ + 2 * π * φ t * I := by
      simp only [M]
      ring
    rw [← exp_int_mul, ← exp_add, h1, exp_add, ← ofReal_exp,
      Real.exp_log (norm_pos_iff.2 (h0 t)), ← hfφ t]
  have he (t : ℝ) : exp (2 * π * (t + 1 : ℝ) * I) = exp (2 * π * t * I) := by
    rw [← exp_periodic (2 * π * t * I)]
    push_cast
    ring_nf
  have hper : Function.Periodic M 1 := fun t => by
    have h1 := Complex.log_sub_log_eq_of_isPreconnected isPreconnected_univ
      (ℓ₁ := fun t => M (t + 1)) (ℓ₂ := M) (by fun_prop) hM.continuousOn (fun t _ => by
        have h2 := hMe (t + 1)
        rw [he, hMe t] at h2
        exact (mul_left_cancel₀ (zpow_ne_zero _ (exp_ne_zero _)) h2).symm) (mem_univ 0) (mem_univ t)
    have h2 : M (0 + 1) = M 0 := by
      have h3 : (φ 1 : ℂ) - φ 0 = m := mod_cast hm
      simp only [M, zero_add]
      have h4 := he 0
      rw [zero_add] at h4
      rw [h4]
      push_cast
      linear_combination 2 * π * I * h3
    rw [h2] at h1
    exact sub_left_injective h1
  have hang (θ : ℝ) : M (arg (Circle.exp θ) / (2 * π)) = M (θ / (2 * π)) := by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp θ))
    rw [hk, add_div, mul_div_cancel_right₀ _ (by positivity)]
    simpa using hper.int_mul k (θ / (2 * π))
  refine ⟨fun z => M (arg z / (2 * π)), ?_, fun z => ?_⟩
  · rw [(Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).continuous_iff]
    exact (hM.comp (continuous_id.div_const (2 * π))).congr fun θ => (hang θ).symm
  · have h1 : exp (2 * π * (arg z / (2 * π) : ℝ) * I) = z := by
      conv_rhs => rw [← Circle.exp_arg z, Circle.coe_exp]
      push_cast
      field_simp
    have h2 := hMe (arg z / (2 * π))
    rwa [h1] at h2

/-- A function without zeros on the solid torus is the power given by its winding number times an
exponential. -/
theorem exists_log_solidTorus {a : ℂ × ℂ → ℂ} (ha : ContinuousOn a {p | ‖p.1‖ = 1 ∧ ‖p.2‖ ≤ 1})
    (h0 : ∀ p : ℂ × ℂ, ‖p.1‖ = 1 → ‖p.2‖ ≤ 1 → a p ≠ 0) {m : ℤ}
    (hm : HasWinding (fun t => a (exp (2 * π * t * I), 0)) 1 m) :
    ∃ L : ℂ × ℂ → ℂ, Continuous L ∧
      ∀ p : ℂ × ℂ, ‖p.1‖ = 1 → ‖p.2‖ ≤ 1 → a p = p.1 ^ m * exp (L p) := by
  obtain ⟨ℓ, hℓ, hℓa⟩ := exists_log_circle (f := fun z => a (z, 0))
    (ha.comp (by fun_prop) fun z hz => ⟨by simpa using hz, by simp⟩) hm
  let A : Set (ℂ × ℂ) := {p | ‖p.1‖ = 1 ∧ ‖p.2‖ ≤ 1}
  have hA : IsClosed A := (isClosed_eq continuous_fst.norm continuous_const).inter
    (isClosed_le continuous_snd.norm continuous_const)
  have hz (p : A) : (p.1.1 : ℂ) ≠ 0 := norm_ne_zero_iff.1 (p.2.1 ▸ one_ne_zero)
  have hmem (q : unitInterval × A) : (q.2.1.1, (q.1 : ℝ) • q.2.1.2) ∈ A :=
    ⟨q.2.2.1, by
      rw [norm_smul, Real.norm_of_nonneg q.1.2.1]
      exact mul_le_one₀ q.1.2.2 (norm_nonneg _) q.2.2.2⟩
  obtain ⟨U, hU, hUe, -⟩ := exists_continuous_log_homotopy
    (G := fun q : unitInterval × A => a (q.2.1.1, (q.1 : ℝ) • q.2.1.2) * q.2.1.1 ^ (-m))
    ((ha.comp_continuous (by fun_prop) hmem).mul
      (Continuous.zpow₀ (by fun_prop) _ fun q => .inl (hz q.2)))
    (fun q => mul_ne_zero (h0 _ (hmem q).1 (hmem q).2) (zpow_ne_zero _ (hz q.2)))
    (u := fun p => ℓ ⟨p.1.1, mem_sphere_zero_iff_norm.2 p.2.1⟩) (by fun_prop) (fun p => by
      have h1 := hℓa ⟨p.1.1, mem_sphere_zero_iff_norm.2 p.2.1⟩
      simp only [Icc.coe_zero, zero_smul, h1, zpow_neg]
      field_simp [hz p])
  obtain ⟨L, hL⟩ := ContinuousMap.exists_restrict_eq hA ⟨fun p => U (1, p), by fun_prop⟩
  refine ⟨L, L.continuous, fun p h1 h2 => ?_⟩
  have h3 : L p = U (1, ⟨p, h1, h2⟩) := congr($hL ⟨p, h1, h2⟩)
  have h4 : p.1 ≠ 0 := norm_ne_zero_iff.1 (h1 ▸ one_ne_zero)
  rw [h3, hUe]
  simp only [Icc.coe_one, one_smul, zpow_neg]
  field_simp

/-- One half has `k` roots of order `k`. -/
private theorem exists_finset_pow_eq (k : ℕ) :
    ∃ Z : Finset ℂ, Z.card = k ∧ ∀ z, z ∈ Z ↔ z ^ k = 1 / 2 := by
  obtain rfl | hk := k.eq_zero_or_pos
  · exact ⟨∅, rfl, fun z => by norm_num⟩
  have h := isPrimitiveRoot_exp k hk.ne'
  refine ⟨(Polynomial.nthRoots k (1 / 2)).toFinset, ?_, fun z => by
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hk]⟩
  rw [Multiset.toFinset_card_of_nodup (h.nthRoots_nodup (by norm_num)), h.card_nthRoots,
    if_pos (IsAlgClosed.exists_pow_nat_eq _ hk)]

/-- A smooth function on the plane that is a power minus one half on the unit circle, with regular
zeros inside. -/
private theorem exists_model (m : ℤ) : ∃ (P : ℂ → ℂ) (Z : Finset ℂ), ContDiff ℝ ∞ P ∧
    (∀ z, ‖z‖ = 1 → P z = z ^ m - 1 / 2) ∧ Z.card = m.natAbs ∧ (∀ z, z ∈ Z ↔ P z = 0) ∧
      ∀ z ∈ Z, ‖z‖ < 1 ∧ (SignType.sign (fderiv ℝ P z).det : ℤ) = m.sign := by
  have h1 (k : ℕ) {z : ℂ} (hz : z ^ k = 1 / 2) : k ≠ 0 ∧ ‖z‖ < 1 ∧
      DifferentiableAt ℂ (fun z => z ^ k - 1 / 2) z ∧
        0 < normSq (deriv (fun z => z ^ k - 1 / 2) z) := by
    have hk : k ≠ 0 := by
      rintro rfl
      norm_num at hz
    refine ⟨hk, ?_, by fun_prop, ?_⟩
    · by_contra! h
      have h2 := one_le_pow₀ h (n := k)
      rw [← norm_pow, hz] at h2
      norm_num at h2
    · have hz0 : z ≠ 0 := by
        rintro rfl
        rw [zero_pow hk] at hz
        norm_num at hz
      simp [normSq_pos, hk, hz0]
  obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg
  · obtain ⟨Z, hZ, hZk⟩ := exists_finset_pow_eq k
    refine ⟨fun z => z ^ k - 1 / 2, Z, by fun_prop, fun z _ => by simp, by simpa using hZ,
      fun z => by rw [hZk, sub_eq_zero], fun z hz => ?_⟩
    obtain ⟨h2, h3, h4, h5⟩ := h1 k ((hZk z).1 hz)
    have h6 := wirtinger_of_differentiableAt h4
    refine ⟨h3, ?_⟩
    rw [det_fderiv, h6.1, h6.2, map_zero, sub_zero, sign_pos h5, Int.sign_natCast_of_ne_zero h2]
    rfl
  · obtain ⟨Z, hZ, hZk⟩ := exists_finset_pow_eq k
    refine ⟨fun z => conj (z ^ k - 1 / 2), Z, conjCLE.contDiff.comp (f := fun z => z ^ k - 1 / 2)
      (by fun_prop), fun z hz => ?_, by simpa using hZ,
      fun z => by rw [hZk, map_eq_zero, sub_eq_zero], fun z hz => ?_⟩
    · show conj (z ^ k - 1 / 2) = _
      rw [map_sub, map_pow, ← inv_eq_conj hz, inv_pow, zpow_neg, zpow_natCast]
      simp [conj_ofNat]
    obtain ⟨h2, h3, h4, h5⟩ := h1 k ((hZk z).1 hz)
    have h6 := wirtinger_of_differentiableAt h4
    have h7 := wirtinger_conj (h4.restrictScalars ℝ)
    refine ⟨h3, ?_⟩
    rw [det_fderiv, h7.1, h7.2, h6.1, h6.2, normSq_conj, normSq_conj, map_zero, zero_sub,
      sign_neg (neg_neg_of_pos h5), Int.sign_neg, Int.sign_natCast_of_ne_zero h2]
    rfl

/-- The space of two complex variables, with one chart. -/
private theorem isOrientedAtlas_prod :
    IsOrientedAtlas fun _ : ℂ × ℂ => OpenPartialHomeomorph.refl (ℂ × ℂ) :=
  isOrientedAtlas_refl

/-- The zeros of the pair of two model functions. -/
private theorem hasZeroNumber_prodMap {P Q : ℂ → ℂ} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    {Z W : Finset ℂ} (hZ : ∀ z, z ∈ Z ↔ P z = 0) (hW : ∀ z, z ∈ W ↔ Q z = 0) {m n : ℤ}
    (hZP : ∀ z ∈ Z, ‖z‖ < 1 ∧ (SignType.sign (fderiv ℝ P z).det : ℤ) = m.sign)
    (hWQ : ∀ z ∈ W, ‖z‖ < 1 ∧ (SignType.sign (fderiv ℝ Q z).det : ℤ) = n.sign)
    (hZm : Z.card = m.natAbs) (hWn : W.card = n.natAbs) :
    HasZeroNumber (fun _ => OpenPartialHomeomorph.refl (ℂ × ℂ)) {p | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1}
      (Prod.map P Q) (m * n) := by
  have hf : ContDiff ℝ ∞ (Prod.map P Q) := hP.prodMap hQ
  have hV : IsOpen {p : ℂ × ℂ | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1} :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  have hset : {p : ℂ × ℂ | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1} ∩ Prod.map P Q ⁻¹' {0} = ↑(Z ×ˢ W) := by
    ext p
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff, Prod.ext_iff,
      Prod.map_fst, Prod.map_snd, Prod.fst_zero, Prod.snd_zero, Finset.coe_product, mem_prod,
      Finset.mem_coe, hZ, hW]
    exact ⟨fun h => h.2, fun h => ⟨⟨(hZP _ ((hZ _).2 h.1)).1, (hWQ _ ((hW _).2 h.2)).1⟩, h⟩⟩
  have hj (p : ℂ × ℂ) (hp : p ∈ Z ×ˢ W) : jacobianSign
      (fun _ => OpenPartialHomeomorph.refl (ℂ × ℂ)) (Prod.map P Q) p = m.sign * n.sign := by
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    have h3 := HasFDerivAt.prodMap (p := p) (hP.differentiable (by simp) p.1).hasFDerivAt
      (hQ.differentiable (by simp) p.2).hasFDerivAt
    rw [← (hZP _ h1).2, ← (hWQ _ h2).2]
    show (SignType.sign (fderiv ℝ (Prod.map P Q) p).det : ℤ) = _
    rw [h3.fderiv]
    have h4 : ((fderiv ℝ P p.1).prodMap (fderiv ℝ Q p.2)).det =
        (fderiv ℝ P p.1).det * (fderiv ℝ Q p.2).det := LinearMap.det_prodMap _ _
    rw [h4, sign_mul, SignType.coe_mul]
  have h := isOrientedAtlas_prod.hasZeroNumber_of_regular hV
    (hset ▸ (Z ×ˢ W).finite_toSet.isCompact) (fun p hp h0 => ⟨.of_forall fun y => ?_, ?_⟩)
  · rw [count, hset, finsum_mem_coe_finset, Finset.sum_congr rfl hj, Finset.sum_const,
      Finset.card_product, hZm, hWn] at h
    convert h using 1
    rw [nsmul_eq_mul, Nat.cast_mul, mul_mul_mul_comm, mul_comm _ m.sign, mul_comm _ n.sign,
      Int.sign_mul_natAbs, Int.sign_mul_natAbs]
  · exact hf.contDiffAt
  · have h1 : p ∈ Z ×ˢ W := by
      rw [← Finset.mem_coe, ← hset]
      exact ⟨hp, h0⟩
    rw [hj p h1]
    obtain ⟨h2, h3⟩ := Finset.mem_product.1 h1
    have h4 := Finset.card_ne_zero_of_mem h2
    have h5 := Finset.card_ne_zero_of_mem h3
    rw [hZm, Int.natAbs_ne_zero] at h4
    rw [hWn, Int.natAbs_ne_zero] at h5
    exact mul_ne_zero (mt Int.sign_eq_zero_iff_zero.1 h4) (mt Int.sign_eq_zero_iff_zero.1 h5)

/-- The number of zeros in the polydisc is constant along a homotopy without zeros on the
boundary. -/
private theorem hasZeroNumber_of_homotopy {F : ℝ → ℂ × ℂ → ℂ × ℂ}
    (hF : ContinuousOn (fun q : ℝ × ℂ × ℂ => F q.1 q.2) {q | ‖q.2.1‖ ≤ 1 ∧ ‖q.2.2‖ ≤ 1})
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : ℂ × ℂ, ‖p.1‖ ≤ 1 → ‖p.2‖ ≤ 1 → F s p = 0 →
      ‖p.1‖ < 1 ∧ ‖p.2‖ < 1) {n : ℤ}
    (h : HasZeroNumber (fun _ => OpenPartialHomeomorph.refl (ℂ × ℂ)) {p | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1}
      (F 0) n) :
    HasZeroNumber (fun _ => OpenPartialHomeomorph.refl (ℂ × ℂ)) {p | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1}
      (F 1) n := by
  refine isOrientedAtlas_prod.hasZeroNumber_of_homotopy (F := F)
    (Ω := {q : ℝ × ℂ × ℂ | ‖q.2.1‖ < 1 ∧ ‖q.2.2‖ < 1})
    ((isOpen_lt continuous_snd.fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.snd.norm continuous_const))
    (hF.mono fun q hq => ⟨hq.1.le, hq.2.le⟩) ?_ h
  have h1 : IsCompact
      (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1) :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have h2 := (hF.mono fun q hq => ⟨mem_closedBall_zero_iff.1 hq.2.1,
    mem_closedBall_zero_iff.1 hq.2.2⟩).preimage_isClosed_of_isClosed h1.isClosed
      (isClosed_singleton (x := 0))
  convert h1.of_isClosed_subset h2 inter_subset_left using 1
  ext q
  exact ⟨fun h => ⟨⟨h.2.1, mem_closedBall_zero_iff.2 h.1.1.le, mem_closedBall_zero_iff.2 h.1.2.le⟩,
    h.2.2⟩, fun h => ⟨h0 _ h.1.1 _ (mem_closedBall_zero_iff.1 h.1.2.1)
      (mem_closedBall_zero_iff.1 h.1.2.2) h.2, h.1.1, h.2⟩⟩

/-- A function `P` is deformed into a function `c` on the polydisc, without zeros at the points
where `P` is a power minus one half and `c` is the power times an exponential. -/
private theorem exists_homotopy {c P L : ℂ × ℂ → ℂ}
    (hc : ContinuousOn c {p | ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1}) (hP : Continuous P) (hL : Continuous L) :
    ∃ G : ℝ → ℂ × ℂ → ℂ, G 0 = P ∧ G 1 = c ∧
      ContinuousOn (fun q : ℝ × ℂ × ℂ => G q.1 q.2) {q | ‖q.2.1‖ ≤ 1 ∧ ‖q.2.2‖ ≤ 1} ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ (p : ℂ × ℂ) (z : ℂ) (k : ℤ), ‖z‖ = 1 → c p = z ^ k * exp (L p) →
          P p = z ^ k - 1 / 2 → G s p ≠ 0 := by
  refine ⟨fun s p => (s * (c p * exp (-L p)) + (1 - s) * P p) * exp (s * L p),
    funext fun p => by simp, funext fun p => by simp [mul_assoc, ← exp_add], ?_,
    fun s hs p z k hz h1 h2 => mul_ne_zero ?_ (exp_ne_zero _)⟩
  · have h1 : ContinuousOn (fun q : ℝ × ℂ × ℂ => c q.2) {q | ‖q.2.1‖ ≤ 1 ∧ ‖q.2.2‖ ≤ 1} :=
      hc.comp continuous_snd.continuousOn fun q hq => hq
    have h2 : Continuous fun q : ℝ × ℂ × ℂ => (q.1 : ℂ) := continuous_ofReal.comp continuous_fst
    have h3 : Continuous fun q : ℝ × ℂ × ℂ => exp (-L q.2) := by fun_prop
    have h4 : Continuous fun q : ℝ × ℂ × ℂ => (1 - (q.1 : ℂ)) * P q.2 := by fun_prop
    have h5 : Continuous fun q : ℝ × ℂ × ℂ => exp (q.1 * L q.2) := by fun_prop
    exact ((h2.continuousOn.mul (h1.mul h3.continuousOn)).add h4.continuousOn).mul h5.continuousOn
  · rw [h1, h2, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    intro h3
    have h4 : z ^ k = ((1 - s) / 2 : ℝ) := by
      push_cast
      linear_combination h3
    have h5 := congrArg norm h4
    rw [norm_zpow, hz, one_zpow, norm_real, Real.norm_of_nonneg (by linarith [hs.2])] at h5
    linarith [hs.1]

/-- **The number of zeros of a pair of functions on a polydisc** is the product of their winding
numbers on the two circles, if each of them has no zeros on its part of the boundary. -/
theorem hasZeroNumber_mul {a b : ℂ × ℂ → ℂ}
    (ha : ContinuousOn a {p | ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1})
    (hb : ContinuousOn b {p | ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1})
    (ha0 : ∀ p : ℂ × ℂ, ‖p.1‖ = 1 → ‖p.2‖ ≤ 1 → a p ≠ 0)
    (hb0 : ∀ p : ℂ × ℂ, ‖p.1‖ ≤ 1 → ‖p.2‖ = 1 → b p ≠ 0) {m n : ℤ}
    (hm : HasWinding (fun t => a (exp (2 * π * t * I), 0)) 1 m)
    (hn : HasWinding (fun t => b (0, exp (2 * π * t * I))) 1 n) :
    HasZeroNumber (fun _ => OpenPartialHomeomorph.refl (ℂ × ℂ)) {p | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1}
      (fun p => (a p, b p)) (m * n) := by
  obtain ⟨L, hL, hLa⟩ := exists_log_solidTorus (ha.mono fun p hp => ⟨hp.1.le, hp.2⟩) ha0 hm
  obtain ⟨L', hL', hLb⟩ := exists_log_solidTorus (a := fun p => b p.swap)
    (hb.comp continuous_swap.continuousOn fun p hp => ⟨hp.2, hp.1.le⟩)
    (fun p h1 h2 => hb0 _ h2 h1) hn
  obtain ⟨P, Z, hP, hPm, hZm, hZ, hZP⟩ := exists_model m
  obtain ⟨Q, W, hQ, hQn, hWn, hW, hWQ⟩ := exists_model n
  obtain ⟨F, hF0, hF1, hF, hFz⟩ := exists_homotopy ha (hP.continuous.comp continuous_fst) hL
  obtain ⟨G, hG0, hG1, hG, hGz⟩ := exists_homotopy hb (hQ.continuous.comp continuous_snd)
    (hL'.comp continuous_swap)
  have h := hasZeroNumber_of_homotopy (F := fun s p => (F s p, G s p)) (n := m * n) (hF.prodMk hG)
    (fun s hs p h1 h2 h3 => ⟨h1.lt_of_ne fun h4 => ?_, h2.lt_of_ne fun h4 => ?_⟩) ?_
  · simpa only [hF1, hG1] using h
  · exact hFz s hs p p.1 m h4 (hLa p h4 h2) (hPm _ h4) (congrArg Prod.fst h3)
  · exact hGz s hs p p.2 n h4 (hLb p.swap h4 h1) (hQn _ h4) (congrArg Prod.snd h3)
  · simp only [hF0, hG0]
    exact hasZeroNumber_prodMap hP hQ hZ hW hZP hWQ hZm hWn

end SignedZeros
