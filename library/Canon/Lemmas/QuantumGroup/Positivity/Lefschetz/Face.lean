/-
Classes of a face raise the weights by two.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Lefschetz.GradedHR

/-!
# Classes of a face

If `c + s f` is nef for all small `s`, multiplication by `f` raises the weights of `c` by two.
The proof shows that the part `f T ^ j` of shift `j` vanishes on the graded space, for `j = 0` and
then `j = 1`: it is killed by `N`, and the operators `N + σ f T ^ j` are semidefinite for all `σ`.

* `HodgeRiemann.HasFaceShift`: the property.
* `HodgeRiemann.IsWeightDatum.hasFaceShift`: the inductive step.
-/

namespace HodgeRiemann

open AddMonoidAlgebra (single)
open Filter Topology

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- The class `c` stays nef after a small multiple of `f` is added. -/
def IsFaceClass (L : LefschetzAlgebra A) (K : Set A) (c f : A) : Prop :=
  f ∈ L.gr 1 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, |s| < ε → IsNef L K (c + s • f)

/-- Classes of the face of `c` raise the weights by two. -/
def HasFaceShift (L : LefschetzAlgebra A) (K : Set A) (C c : A) : Prop :=
  ∀ f, IsFaceClass L K c f → ∀ n y, ∀ x ∈ weightPiece L C c y n,
    f * x ∈ weightPiece L C c (y + 2) (1 + n)

variable {L : LefschetzAlgebra A} {C c f l : A} {K : Set A} {e n q : ℕ} {j : ℕ}
  {M N g v w : AddMonoidAlgebra A ℤ}

/-- An affine function that is never negative has no linear term. -/
theorem eq_zero_of_linear_nonneg {a b : ℝ} (h : ∀ σ : ℝ, 0 ≤ a + σ * b) : b = 0 := by
  by_contra hb
  have := h ((-a - 1) / b)
  rw [div_mul_cancel₀ _ hb] at this
  linarith

/-- An even quadratic function that is never negative has nonnegative leading coefficient. -/
theorem nonneg_of_quadratic_nonneg {a b : ℝ} (h : ∀ σ : ℝ, 0 ≤ a + σ * σ * b) : 0 ≤ b := by
  by_contra! hb
  have h2 := h (max 1 ((a + 1) / -b))
  have h3 : (a + 1) / -b ≤ max 1 ((a + 1) / -b) := le_max_right _ _
  rw [div_le_iff₀ (by linarith)] at h3
  set σ := max 1 ((a + 1) / -b)
  have h1 : (1 : ℝ) ≤ σ := le_max_left _ _
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (zero_le_one.trans h1)) (neg_pos.2 hb).le]

theorem IsRelInterior.isFaceClass {F : Submodule ℝ A} (h : IsRelInterior L K F c) (hf : f ∈ F) :
    IsFaceClass L K c f :=
  ⟨h.1 hf, h.2.2.2 f hf⟩

/-- If `N g` vanishes on the graded space, powers of `N + σ g` have no mixed terms. -/
theorem pow_add_smul_mul_sub_mem (hNm : IsGradedMultiplier L C c 1 N)
    (hgm : IsGradedMultiplier L C c 1 g)
    (hNg : ∀ k, ∀ u ∈ gradedClasses L C c k, N * (g * u) ∈ negligibleClasses L C c (2 + k))
    (hv : v ∈ gradedClasses L C c n) (σ : ℝ) (p : ℕ) :
    (N + σ • g) ^ (p + 1) * v - (N ^ (p + 1) * v + σ ^ (p + 1) • (g ^ (p + 1) * v)) ∈
      negligibleClasses L C c (p + 1 + n) := by
  induction p with
  | zero => simp [add_mul]
  | succ p ih =>
    have hMm := hNm.add (hgm.smul σ)
    have h1 := hMm.mul_negligible ih
    have h2 := hNg _ _ ((hgm.pow p).mul_mem hv)
    have h3 := hNg _ _ ((hNm.pow p).mul_mem hv)
    have e1 : 1 + (p + 1 + n) = p + 1 + 1 + n := by omega
    have e2 : 2 + (p + n) = p + 1 + 1 + n := by omega
    rw [e1] at h1
    rw [e2] at h2 h3
    convert add_mem h1 (add_mem (Submodule.smul_mem _ (σ ^ (p + 1)) h2)
      (Submodule.smul_mem _ σ h3)) using 1
    simp only [Algebra.smul_def, map_pow]
    ring

namespace IsWeightDatum

/-- `N g` vanishes on the graded space if `g` vanishes on those of `C c` and `C l`. -/
theorem operator_mul_mul_mem (hd : IsWeightDatum L C c e) (hl : l ∈ L.gr 1) (hj : j ≤ 1)
    (hgm : IsGradedMultiplier L C c 1 (single (j : ℤ) f))
    (hfc : ∀ n y, ∀ x ∈ weightPiece L (C * c) c y n,
      f * x ∈ weightPiece L (C * c) c (y + 2) (1 + n))
    (hfl : ∀ n y, ∀ x ∈ weightPiece L (C * l) c y n,
      f * x ∈ weightPiece L (C * l) c (y + 2) (1 + n))
    (hv : v ∈ gradedClasses L C c n) :
    gradedOperator c l * (single (j : ℤ) f * v) ∈ negligibleClasses L C c (2 + n) := by
  have hNm := gradedOperator_isGradedMultiplier hd hl
  have hmem : gradedOperator c l * (single (j : ℤ) f * v) ∈ gradedClasses L C c (2 + n) := by
    rw [show 2 + n = 1 + (1 + n) by omega]
    exact hNm.mul_mem (hgm.mul_mem hv)
  rcases Nat.lt_or_ge e (2 + n) with h | h
  · exact hd.mem_negligible_of_lt h hmem
  refine hd.mem_negligible (k := e - (2 + n)) (by omega) hmem fun w hw => ?_
  rw [gradedDeg_gradedOperator_mul, mul_left_comm (single (1 : ℤ) 1) (single (j : ℤ) f)]
  have h1 : single (j : ℤ) f * (single 1 1 * v) ∈ negligibleClasses L (C * c) c (1 + n) :=
    single_mul_mem_negligibleClasses
      (fun y x hx => weightPiece_le (by omega) (hfc n y x hx)) (single_one_mul_mem hv)
  have h2 : single (j : ℤ) f * v ∈ negligibleClasses L (C * l) c (1 + n) :=
    single_mul_mem_negligibleClasses
      (fun y x hx => weightPiece_le (by omega) (hfl n y x hx)) (mem_gradedClasses_mul hv)
  rw [gradedDeg_mul_eq_zero h1 (single_one_mul_mem hw),
    gradedDeg_mul_eq_zero h2 (mem_gradedClasses_mul hw), add_zero]

/-- An operator killed by `N` such that all `N + σ g` are semidefinite vanishes. -/
theorem mul_mem_negligible_of_semidefinite (hd : IsWeightDatum L C c e) (h : IsMixedHR L K C e)
    (hHL : HasGradedHL L K C c e) (hHR : HasGradedHR L K C c e) (hl : l ∈ K) (hl1 : l ∈ L.gr 1)
    (hgm : IsGradedMultiplier L C c 1 g)
    (hNg : ∀ k, ∀ u ∈ gradedClasses L C c k,
      gradedOperator c l * (g * u) ∈ negligibleClasses L C c (2 + k))
    (hlim : ∀ σ : ℝ, ∀ᶠ t in 𝓝[>] 0, t ^ 2 • evalInv t (gradedOperator c l + σ • g) ∈ K)
    (hv : v ∈ gradedClasses L C c n) : g * v ∈ negligibleClasses L C c (1 + n) := by
  set N := gradedOperator c l with hN
  have hNm : IsGradedMultiplier L C c 1 N := gradedOperator_isGradedMultiplier hd hl1
  -- away from the middle degree `g` vanishes because `N` is onto
  have hhigh : ∀ k, 2 * k + 3 ≤ e → ∀ u ∈ gradedClasses L C c k,
      g * u ∈ negligibleClasses L C c (1 + k) := by
    intro k hk u hu
    obtain ⟨p, hp⟩ : ∃ p, 2 * (k + 1) + (p + 1) = e := ⟨e - 2 * (k + 1) - 1, by omega⟩
    refine hd.mem_negligible (k := p + 1 + (k + 1)) (by omega) (hgm.mul_mem hu) fun w hw => ?_
    obtain ⟨z, hz, hzw⟩ :=
      hd.exists_mul_sub_mem hp (hNm.pow (p + 1)) (hHL l hl _ _ hp) (P := w) hw
    have h2 := gradedDeg_mul_eq_zero hzw (hgm.mul_mem hu)
    rw [sub_mul, map_sub, sub_eq_zero] at h2
    rw [mul_comm, ← h2, show N ^ (p + 1) * z * (g * u) = N * (g * u) * (N ^ p * z) by ring]
    exact gradedDeg_mul_eq_zero (hNg k u hu) ((hNm.pow p).mul_mem hz)
  -- in the two remaining degrees the forms of `N + σ g` force it
  have hsemi : ∀ m r, 2 * m + (r + 1) = e → r ≤ 1 → ∀ p ∈ gradedClasses L C c m,
      N ^ (r + 1 + 1) * p ∈ negligibleClasses L C c (r + 1 + 1 + m) → ∀ σ : ℝ,
        0 ≤ (-1) ^ m * (gradedDeg L C (N ^ (r + 1) * p * p) +
          σ ^ (r + 1) * gradedDeg L C (g ^ (r + 1) * p * p)) := by
    intro m r hm _ p hp hpN σ
    have hkill : g ^ (r + 1 + 1) * p ∈ negligibleClasses L C c (r + 1 + 1 + m) := by
      rcases m with _ | m
      · exact hd.mem_negligible_of_lt (by omega) ((hgm.pow _).mul_mem hp)
      refine hd.mem_negligible (k := m) (by omega) ((hgm.pow _).mul_mem hp) fun w hw => ?_
      rw [show g ^ (r + 1 + 1) * p * w = g * w * (g ^ (r + 1) * p) by ring]
      exact gradedDeg_mul_eq_zero (hhigh m (by omega) w hw) ((hgm.pow _).mul_mem hp)
    have hinj : ∀ k, k + 1 = m → ∀ u ∈ gradedClasses L C c k,
        (N + σ • g) ^ (r + 1 + 2) * u ∈ negligibleClasses L C c (r + 1 + 2 + k) →
          u ∈ negligibleClasses L C c k := by
      intro k hk u hu hMu
      refine hHL l hl k (r + 1 + 2) (by omega) u hu ?_
      have hgu : g ^ (r + 1 + 2) * u ∈ negligibleClasses L C c (r + 1 + 2 + k) := by
        rw [show g ^ (r + 1 + 2) * u = g ^ (r + 2) * (g * u) by ring,
          show r + 1 + 2 + k = r + 2 + (1 + k) by omega]
        exact (hgm.pow _).mul_negligible (hhigh k (by omega) u hu)
      simpa using sub_mem (sub_mem hMu (pow_add_smul_mul_sub_mem hNm hgm hNg hu σ (r + 2)))
        (Submodule.smul_mem _ (σ ^ (r + 1 + 2)) hgu)
    have hMp : (N + σ • g) ^ (r + 1 + 1) * p ∈ negligibleClasses L C c (r + 1 + 1 + m) := by
      simpa using add_mem (pow_add_smul_mul_sub_mem hNm hgm hNg hp σ (r + 1))
        (add_mem hpN (Submodule.smul_mem _ (σ ^ (r + 1 + 1)) hkill))
    have h0 := hd.semidefinite_of_limit h (hNm.add (hgm.smul σ)) (hlim σ) hm hinj hp hMp
    have h1 := gradedDeg_mul_eq_zero (pow_add_smul_mul_sub_mem hNm hgm hNg hp σ r) hp
    rw [sub_mul, map_sub, sub_eq_zero, add_mul _ _ p, map_add, smul_mul_assoc, map_smul,
      smul_eq_mul] at h1
    rw [← h1]
    exact h0
  have hmid : ∀ m, 2 * m + 1 ≤ e → ∀ u ∈ gradedClasses L C c m,
      g * u ∈ negligibleClasses L C c (1 + m) := by
    intro m hm u hu
    rcases Nat.lt_or_ge (2 * m + 2) e with hlt | hge
    · exact hhigh m (by omega) u hu
    obtain ⟨r, hr, hr1⟩ : ∃ r, 2 * m + (r + 1) = e ∧ r ≤ 1 :=
      ⟨e - 2 * m - 1, by omega, by omega⟩
    -- primitive classes suffice
    have hdec : ∃ z ∈ gradedClasses L C c m, N ^ (r + 1 + 1) * z ∈
        negligibleClasses L C c (r + 1 + 1 + m) ∧
        g * (u - z) ∈ negligibleClasses L C c (1 + m) := by
      rcases m with _ | m
      · exact ⟨u, hu, hd.mem_negligible_of_lt (by omega) ((hNm.pow _).mul_mem hu), by simp⟩
      obtain ⟨z, hz, hzu⟩ := hd.exists_mul_sub_mem (n := m) (q := r + 1 + 2) (by omega)
        (hNm.pow _) (hHL l hl m _ (by omega)) (P := N ^ (r + 1 + 1) * u)
        (by simpa [show r + 1 + 1 + (m + 1) = r + 1 + 2 + m by omega] using
          (hNm.pow (r + 1 + 1)).mul_mem hu)
      have hNz : N * z ∈ gradedClasses L C c (m + 1) := by
        simpa [Nat.add_comm m] using hNm.mul_mem hz
      refine ⟨u - N * z, sub_mem hu hNz, ?_, ?_⟩
      · rw [show N ^ (r + 1 + 1) * (u - N * z) =
            -(N ^ (r + 1 + 2) * z - N ^ (r + 1 + 1) * u) by ring,
          show r + 1 + 1 + (m + 1) = r + 1 + 2 + m by omega]
        exact neg_mem hzu
      · rw [sub_sub_cancel, mul_left_comm, show 1 + (m + 1) = 2 + m by omega]
        exact hNg m z hz
    obtain ⟨p, hp, hpN, hgp⟩ := hdec
    suffices hgp' : g * p ∈ negligibleClasses L C c (1 + m) by
      simpa [mul_sub] using add_mem hgp hgp'
    have hS := hsemi m r hr hr1
    rcases r with _ | r
    · -- degree just below the middle: the form of `g` vanishes on primitive classes
      have hquad : ∀ z ∈ gradedClasses L C c m,
          N ^ (0 + 1 + 1) * z ∈ negligibleClasses L C c (0 + 1 + 1 + m) →
            gradedDeg L C (g * z * z) = 0 := fun z hz hzN => by
        have := eq_zero_of_linear_nonneg (a := (-1) ^ m * gradedDeg L C (N * z * z))
          (b := (-1) ^ m * gradedDeg L C (g * z * z)) fun σ => by
            have := hS z hz hzN σ
            simp only [zero_add, pow_one] at this
            linarith
        simpa using this
      refine hd.mem_negligible (k := m) (by omega) (hgm.mul_mem hp) fun w hw => ?_
      have hpol : ∀ z ∈ gradedClasses L C c m,
          N ^ (0 + 1 + 1) * z ∈ negligibleClasses L C c (0 + 1 + 1 + m) →
            gradedDeg L C (g * p * z) = 0 := fun z hz hzN => by
        have h3 := hquad (p + z) (add_mem hp hz) (by rw [mul_add]; exact add_mem hpN hzN)
        rw [show g * (p + z) * (p + z) = g * p * p + g * p * z + g * p * z + g * z * z by ring]
          at h3
        simp only [map_add, hquad p hp hpN, hquad z hz hzN] at h3
        linarith
      rcases m with _ | m
      · exact hpol w hw (hd.mem_negligible_of_lt (by omega) ((hNm.pow _).mul_mem hw))
      obtain ⟨z, hz, hzw⟩ := hd.exists_mul_sub_mem (n := m) (q := 3) (by omega)
        (hNm.pow _) (hHL l hl m _ (by omega)) (P := N ^ 2 * w)
        (by simpa [show 2 + (m + 1) = 3 + m by omega] using (hNm.pow 2).mul_mem hw)
      have hNz : N * z ∈ gradedClasses L C c (m + 1) := by
        simpa [Nat.add_comm m] using hNm.mul_mem hz
      have h3 := hpol (w - N * z) (sub_mem hw hNz) (by
        rw [show N ^ (0 + 1 + 1) * (w - N * z) = -(N ^ 3 * z - N ^ 2 * w) by ring,
          show 0 + 1 + 1 + (m + 1) = 3 + m by omega]
        exact neg_mem hzw)
      rw [mul_sub, map_sub, show g * p * (N * z) = N * (g * p) * z by ring,
        gradedDeg_mul_eq_zero (hNg _ p hp) hz, sub_zero] at h3
      exact h3
    · -- two below the middle: `g p` is primitive in the middle and has the wrong sign
      obtain rfl : r = 0 := by omega
      have hgp1 : g * p ∈ gradedClasses L C c (1 + m) := hgm.mul_mem hp
      have hmidHR := hHR l hl (1 + m) 0 (by omega) (g * p) hgp1
        (by simpa [show 0 + 1 + (1 + m) = 2 + m by omega] using hNg m p hp)
      rw [pow_zero, one_mul, show g * p * (g * p) = g ^ (0 + 1 + 1) * p * p by ring] at hmidHR
      have hb := nonneg_of_quadratic_nonneg
        (a := (-1) ^ m * gradedDeg L C (N ^ (0 + 1 + 1) * p * p))
        (b := (-1) ^ m * gradedDeg L C (g ^ (0 + 1 + 1) * p * p)) fun σ => by
          have := hS p hp hpN σ
          rw [show σ * σ = σ ^ (0 + 1 + 1) by ring]
          linarith
      refine hmidHR.2 ?_
      have h4 := hmidHR.1
      rw [pow_add, pow_one, neg_one_mul] at h4
      simpa using le_antisymm (by linarith) hb
  rcases Nat.lt_or_ge (2 * n) e with hn | hn
  · exact hmid n (by omega) v hv
  rcases Nat.lt_or_ge e (1 + n) with hn' | hn'
  · exact hd.mem_negligible_of_lt hn' (hgm.mul_mem hv)
  refine hd.mem_negligible (k := e - (1 + n)) (by omega) (hgm.mul_mem hv) fun w hw => ?_
  rw [show g * v * w = g * w * v by ring]
  exact gradedDeg_mul_eq_zero (hmid _ (by omega) w hw) hv

/-- The step for the weight shift of the classes of a face. -/
theorem hasFaceShift (hK : IsOpenCone L K) (hd : IsWeightDatum L C c e) (h : IsMixedHR L K C e)
    (hHL : HasGradedHL L K C c e) (hHR : HasGradedHR L K C c e)
    (hdesc : ∀ e', e' + 1 = e → HasFaceShift L K (C * c) c ∧
      ∀ l ∈ K, HasFaceShift L K (C * l) c) : HasFaceShift L K C c := by
  intro f hf
  rcases e with _ | e
  · refine fun n y x hx => mem_weightPiece_of_mul_eq_zero (L.mul_mem hf.1 hx.1) ?_
    exact L.eq_zero_of_dim_lt (L.mul_mem hd.base_mem (L.mul_mem hf.1 hx.1))
      (by have := hd.le_dim; omega)
  obtain ⟨hc', hl'⟩ := hdesc e rfl
  obtain ⟨l, hl⟩ := hK.nonempty
  have hstep : ∀ j : ℕ, j ≤ 1 →
      (∀ n y, ∀ x ∈ weightPiece L C c y n, f * x ∈ weightPiece L C c (y + j) (1 + n)) →
        ∀ n y, ∀ x ∈ weightPiece L C c y n,
          f * x ∈ weightPiece L C c (y + (j + 1 : ℕ)) (1 + n) := by
    intro j hj hW n y x hx
    have hgm : IsGradedMultiplier L C c 1 (single (j : ℤ) f) := single_isGradedMultiplier hW
    have hlim : ∀ σ : ℝ, ∀ᶠ t in 𝓝[>] 0,
        t ^ 2 • evalInv t (gradedOperator c l + σ • single (j : ℤ) f) ∈ K := by
      intro σ
      obtain ⟨ε, hε, hnef⟩ := hf.2
      have ht2 : Tendsto (fun t : ℝ => σ * t ^ (2 - j)) (𝓝 0) (𝓝 0) := by
        simpa [zero_pow (show 2 - j ≠ 0 by omega)] using
          ((continuous_pow (2 - j)).tendsto (0 : ℝ)).const_mul σ
      filter_upwards [self_mem_nhdsWithin, (tendsto_nhdsWithin_of_tendsto_nhds ht2).eventually
        (Metric.ball_mem_nhds 0 hε)] with t ht hball
      rw [Real.dist_eq, sub_zero] at hball
      have ht0 : t ≠ 0 := ne_of_gt ht
      have hexp : t ^ 2 • evalInv t (σ • single (j : ℤ) f) = (σ * t ^ (2 - j)) • f := by
        rw [map_smul, evalInv_single, smul_smul, smul_smul, mul_comm (t ^ 2), mul_assoc]
        congr 2
        rw [← zpow_natCast t 2, ← zpow_natCast t (2 - j), ← zpow_add₀ ht0]
        congr 1
        push_cast [show j ≤ 2 by omega]
        ring
      rw [map_add, smul_add, evalInv_gradedOperator ht0, hexp, add_right_comm]
      simpa using (hnef _ hball).2 1 zero_le_one _ (hK.smul_mem _ (pow_pos ht 2) l hl)
    have h0 := mul_mem_negligible_of_semidefinite hd h hHL hHR hl (hK.subset hl) hgm
      (fun k u hu => hd.operator_mul_mul_mem (hK.subset hl) hj hgm (hc' f hf) (hl' l hl f hf) hu)
      hlim (single_mem_gradedClasses hx) (y + j)
    rw [coeff_single_mul'] at h0
    simpa [add_assoc] using h0
  simpa using hstep 1 le_rfl (hstep 0 zero_le_one fun n y x hx => by
    simpa using mul_mem_weightPiece hf.1 hx)

end IsWeightDatum

end HodgeRiemann
