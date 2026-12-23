import Canon.Other.Proofs.Lemmas.Manifold.Curve.Complement
import Canon.Other.Proofs.Lemmas.Manifold.Slab.Squeeze
import Canon.Other.Proofs.Lemmas.Topology.ArchComplement
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Pushing a finger of a set of curves down to an arch

A closed set covered by countably many curves is a segment near a point above the bottom plane.
The column below that point is cleared by a small shift, stretched along the segment, and then
squeezed downwards, so that below a small height the pushed set is exactly one arch.

## Main results

* `Canon.Arch.exists_fingerDiffeomorph`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Arch

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A displacement along an axis by a product whose first factor does not vary along it. -/
private theorem exists_diffeomorph_coord (j : Fin 3) {c : E3 → ℝ} {g : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ c) (hg : ContDiff ℝ ∞ g)
    (hinv : ∀ q (s : ℝ), c (q + s • EuclideanSpace.single j 1) = c q) {B : ℝ}
    (hB : ∀ q t, |c q * g t| ≤ B) (hpos : ∀ q, 0 < 1 + c q * deriv g (q j)) :
    ∃ D : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3,
      (∀ q, D q = q + (c q * g (q j)) • EuclideanSpace.single j 1) ∧
        ∀ q, 0 < (fderiv ℝ D q).det := by
  set v : E3 := EuclideanSpace.single j 1
  set w : E3 → ℝ := fun q => c q * g (q j)
  have hw : ContDiff ℝ ∞ w :=
    hc.mul (hg.comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff)
  have hd : ∀ q, fderiv ℝ w q v = c q * deriv g (q j) := fun q => by
    have h1 : HasDerivAt (fun s : ℝ => q + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
    have h2 : HasDerivAt (fun s : ℝ => w (q + s • v)) (fderiv ℝ w q v) 0 :=
      (hw.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp)
    have h3 : HasDerivAt (fun s : ℝ => w (q + s • v)) (c q * deriv g (q j)) 0 := by
      have e : (fun s : ℝ => w (q + s • v)) = fun s => c q * g (q j + s) := by
        funext s
        simp [w, hinv, v]
      rw [e]
      have h := (hg.differentiable (by simp) (q j + 0)).hasDerivAt.comp_const_add (q j) 0
      simpa using h.const_mul (c q)
    exact h2.unique h3
  obtain ⟨T, U, hT, hU, hUT, hTU, -, hT1, -⟩ :=
    exists_isotopy_along hw (fun q => hB q (q j)) v fun q => by rw [hd]; exact hpos q
  refine ⟨⟨⟨T 1, U 1, hUT 1, hTU 1⟩, (hT.comp (contDiff_const.prodMk contDiff_id)).contMDiff,
    (hU.comp (contDiff_const.prodMk contDiff_id)).contMDiff⟩, hT1, fun q => ?_⟩
  have h : HasFDerivAt (fun q => q + w q • v)
      (ContinuousLinearMap.id ℝ E3 + (fderiv ℝ w q).smulRight v) q :=
    (hasFDerivAt_id q).add ((hw.differentiable (by simp) q).hasFDerivAt.smul_const v)
  show 0 < (fderiv ℝ (T 1) q).det
  rw [show T 1 = fun q => q + w q • v from funext hT1, h.fderiv, ContinuousLinearMap.det,
    show ((ContinuousLinearMap.id ℝ E3 + (fderiv ℝ w q).smulRight v : E3 →L[ℝ] E3) :
        E3 →ₗ[ℝ] E3) = LinearMap.transvection ((fderiv ℝ w q).toLinearMap) v from
      LinearMap.ext fun u => by simp [LinearMap.transvection.apply],
    LinearMap.transvection.det]
  simpa [hd] using hpos q

/-- Positivity of the determinant passes to composites. -/
private theorem det_trans {A B : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3}
    (hA : ∀ q, 0 < (fderiv ℝ A q).det) (hB : ∀ q, 0 < (fderiv ℝ B q).det) (q : E3) :
    0 < (fderiv ℝ (A.trans B) q).det := by
  rw [Diffeomorph.coe_trans, fderiv_comp q (B.contDiff.differentiable (by simp) _)
    (A.contDiff.differentiable (by simp) _)]
  exact (mul_pos (hB _) (hA _)).trans_eq (LinearMap.det_comp _ _).symm

/-- Positivity of the determinant passes to inverses. -/
private theorem det_symm {A : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3} (hA : ∀ q, 0 < (fderiv ℝ A q).det)
    (q : E3) : 0 < (fderiv ℝ A.symm q).det := by
  have h := fderiv_comp q (A.contDiff.differentiable (by simp) (A.symm q))
    (A.symm.contDiff.differentiable (by simp) q)
  rw [show (⇑A ∘ ⇑A.symm) = id from funext A.apply_symm_apply, fderiv_id] at h
  have h' := congrArg (fun L : E3 →L[ℝ] E3 => L.det) h
  have h'' : (fderiv ℝ A (A.symm q)).det * (fderiv ℝ A.symm q).det = 1 :=
    (LinearMap.det_comp _ _).symm.trans (h'.symm.trans LinearMap.det_id)
  exact (pos_iff_pos_of_mul_pos (h''.symm ▸ one_pos)).1 (hA _)

/-- A smooth function which vanishes off an interval is bounded. -/
private theorem exists_bound {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ}
    (h0 : ∀ t, t ≤ a ∨ b ≤ t → g t = 0) : ∃ B, 0 ≤ B ∧ ∀ t, |g t| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Icc a b
  · exact (hB t ht).trans (le_max_left _ _)
  · rw [h0 t (by rcases not_and_or.1 ht with h | h <;> [left; right] <;> linarith), abs_zero]
    exact le_max_right _ _

/-- A plateau times the distance to a point of it, with slope at most one. -/
private theorem exists_linear_plateau {a' a b b' c : ℝ} (ha : a' < a) (hb : b < b')
    (hc : c ∈ Icc a b) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t ∈ Icc a b, g t = t - c) ∧
      (∀ t, t ≤ a' ∨ b' ≤ t → g t = 0) ∧ (∀ t, deriv g t ≤ 1) ∧ ∃ B, ∀ t, |g t| ≤ B := by
  obtain ⟨β, hβs, hβ, hβ1, hβ0, hβm⟩ := exists_plateau ha hb
  have hs : ContDiff ℝ ∞ fun t => β t * (t - c) := hβs.mul (contDiff_id.sub contDiff_const)
  obtain ⟨B, -, hB⟩ := exists_bound hs.continuous (a := a') (b := b') fun t ht => by
    simp [hβ0 t ht]
  refine ⟨_, hs, fun t ht => by simp [hβ1 t ht], fun t ht => by simp [hβ0 t ht], fun t => ?_,
    B, hB⟩
  rw [((hβs.differentiable (by simp) t).hasDerivAt.fun_mul
    ((hasDerivAt_id' t).sub_const c)).deriv]
  linarith [hβm c hc t, (hβ t).2]

/-- A compact box of space. -/
private theorem isCompact_box (R l h : ℝ) :
    IsCompact {p : E3 | |p 0| ≤ R ∧ |p 1| ≤ R ∧ p 2 ∈ Icc l h} := by
  convert (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isCompact_preimage.2
    (isCompact_univ_pi (s := ![Icc (-R) R, Icc (-R) R, Icc l h])
      (Fin.forall_fin_succ.2 ⟨isCompact_Icc, Fin.forall_fin_two.2 ⟨isCompact_Icc, isCompact_Icc⟩⟩))
  ext p
  simp [Fin.forall_fin_succ, abs_le]

variable {G : Set E3} {ι : Type} [Countable ι] {γ : ι → ℝ → E3} {S : ι → Set ℝ}

/-- Two small shifts clear the column below the segment, keeping every height. -/
private theorem exists_clearing (hG : IsClosed G) (hγ : ∀ i, ∀ t ∈ S i, ContDiffAt ℝ 1 (γ i) t)
    (hGγ : G ⊆ ⋃ i, γ i '' S i) {δ z₀ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hlow : ∀ p ∈ G, p 2 < z₀ + η → δ ≤ p 2)
    (hbox : ∀ p : E3, |p 0| < η → |p 1| < η → |p 2 - z₀| < η → (p ∈ G ↔ p 0 = 0 ∧ p 2 = z₀)) :
    ∃ r ∈ Ioo 0 η, ∃ D : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3,
      (∀ q, 0 < (fderiv ℝ D q).det) ∧ (∀ q, D q 2 = q 2) ∧
      (∀ q : E3, ¬(|q 0| ≤ 2 * η ∧ |q 1| ≤ 2 * η ∧ q 2 ∈ Icc (δ / 4) z₀) → D q = q) ∧
      (∀ q, q 2 = z₀ → D q = q) ∧
      ∀ p ∈ G, |D p 0| < r → |D p 1| < r → p 2 < z₀ + η → p 0 = 0 ∧ p 2 = z₀ := by
  obtain ⟨β, hβs, hβ, hβ1, hβ0, -⟩ :=
    exists_plateau (a' := -(2 * η)) (a := -η) (b := η) (b' := 2 * η) (by linarith) (by linarith)
  obtain ⟨ν, hνs, hν, hν1, hν0, -⟩ :=
    exists_plateau (a' := δ / 4) (a := δ / 2) (b := z₀ - η / 2) (b' := z₀ - η / 4) (by linarith)
      (by linarith)
  obtain ⟨C, hC0, hC⟩ := exists_bound (hβs.continuous_deriv (by simp)) (a := -(3 * η))
    (b := 3 * η) fun t ht => by
      have e : β =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        rcases ht with h | h
        · filter_upwards [Iio_mem_nhds (show t < -(2 * η) by linarith)] with s hs
          exact hβ0 s (.inl (le_of_lt hs))
        · filter_upwards [Ioi_mem_nhds (show 2 * η < t by linarith)] with s hs
          exact hβ0 s (.inr (le_of_lt hs))
      rw [e.deriv_eq, deriv_const]
  set m : ℝ := min (η / 4) (1 / (2 * (C + 1)))
  have hm : 0 < m := by positivity
  -- a clean point of the column
  set π : E3 →L[ℝ] ℝ × ℝ := (EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1)
  set P : Set (ℝ × ℝ) := π '' (G ∩ {p | |p 0| ≤ η ∧ |p 1| ≤ η ∧ p 2 ∈ Icc δ (z₀ - η / 2)})
  have hPc : IsClosed P :=
    (((isCompact_box _ _ _).inter_left hG).image π.continuous).isClosed
  have hPi : interior P = ∅ :=
    interior_eq_empty_of_subset_curves (I := 𝓘(ℝ, ℝ × ℝ)) (γ := fun i => π ∘ γ i) (s := S)
      (by simp) (fun i t ht => (π.contDiff.contDiffAt.comp t (hγ i t ht)).contMDiffAt) (by
        rintro _ ⟨p, hp, rfl⟩
        obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 (hGγ hp.1)
        exact mem_iUnion.2 ⟨i, t, ht, rfl⟩)
  obtain ⟨x, hx, hxP⟩ : ∃ x ∈ Metric.ball (0 : ℝ × ℝ) m, x ∉ P := by
    by_contra! h
    exact (eq_empty_iff_forall_notMem.1 hPi) 0
      (mem_interior.2 ⟨_, h, Metric.isOpen_ball, Metric.mem_ball_self hm⟩)
  obtain ⟨r₀, hr₀, hr₀P⟩ := Metric.isOpen_iff.1 hPc.isOpen_compl x hxP
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hx
  -- the shifts
  have hm1 : m ≤ η / 4 := min_le_left _ _
  have hsmall : ∀ a d u : ℝ, |a| < m → d ∈ Icc (0 : ℝ) 1 → u ∈ Icc (0 : ℝ) 1 → ∀ t,
      0 < 1 + -a * (d * u) * deriv β t := fun a d u ha hd hu t => by
    have h1 : |-a * (d * u) * deriv β t| < 1 := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hd.1 hu.1)]
      calc |a| * (d * u) * |deriv β t| ≤ m * 1 * C :=
            mul_le_mul (mul_le_mul ha.le (mul_le_one₀ hd.2 hu.1 hu.2) (mul_nonneg hd.1 hu.1) hm.le)
              (hC t) (abs_nonneg _) (by positivity)
        _ ≤ 1 / (2 * (C + 1)) * C := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) hC0
        _ < 1 := by
            rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
            linarith
    linarith [(abs_lt.1 h1).1]
  have hbd : ∀ a d u v : ℝ, d ∈ Icc (0 : ℝ) 1 → u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 →
      |-a * (d * u) * v| ≤ |a| := fun a d u v hd hu hv => by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hd.1 hu.1), abs_of_nonneg hv.1,
      mul_assoc]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (mul_le_one₀ (mul_le_one₀ hd.2 hu.1 hu.2) hv.1 hv.2)
  obtain ⟨A, hA, hAd⟩ := exists_diffeomorph_coord 0 (c := fun q => -x.1 * (β (q 1) * ν (q 2)))
    (g := β) (by fun_prop) hβs (by simp) (fun q t => hbd _ _ _ _ (hβ _) (hν _) (hβ t))
    fun q => hsmall _ _ _ hx.1 (hβ _) (hν _) _
  obtain ⟨B, hB, hBd⟩ := exists_diffeomorph_coord 1 (c := fun q => -x.2 * (β (q 0) * ν (q 2)))
    (g := β) (by fun_prop) hβs (by simp) (fun q t => hbd _ _ _ _ (hβ _) (hν _) (hβ t))
    fun q => hsmall _ _ _ hx.2 (hβ _) (hν _) _
  have hfix : ∀ q : E3, ν (q 2) = 0 → A q = q ∧ B q = q := fun q h => by simp [hA, hB, h]
  refine ⟨min r₀ (η / 4), ⟨lt_min hr₀ (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩,
    A.trans B, det_trans hAd hBd, fun q => by simp [hA, hB], fun q hq => ?_, fun q hq => ?_, ?_⟩
  · simp only [not_and_or, not_le, lt_abs] at hq
    rcases hq with h | h | h
    · have e : A q = q := by
        simp [hA, hβ0 (q 0) (by rcases h with h | h <;> [right; left] <;> linarith)]
      simp [e, hB, hβ0 (q 0) (by rcases h with h | h <;> [right; left] <;> linarith)]
    · have e : A q = q := by
        simp [hA, hβ0 (q 1) (by rcases h with h | h <;> [right; left] <;> linarith)]
      simp [e, hB, hβ0 (q 1) (by rcases h with h | h <;> [right; left] <;> linarith)]
    · have e := hfix q (hν0 _ (by rcases not_and_or.1 h with h | h <;> [left; right] <;> linarith))
      simp [e.1, e.2]
  · have e := hfix q (hν0 _ (.inr (by rw [hq]; linarith)))
    simp [e.1, e.2]
  intro p hp h0 h1 hz
  have hz' := hlow p hp hz
  set d := -x.1 * (β (p 1) * ν (p 2)) * β (p 0) with hd
  set d' := -x.2 * (β (p 0 + d) * ν (p 2)) * β (p 1) with hd'
  have e0 : (A.trans B) p 0 = p 0 + d := by simp [hA, hB, d]
  have e1 : (A.trans B) p 1 = p 1 + d' := by simp [hA, hB, d', d]
  have b0 : |d| < η / 4 := ((hbd _ _ _ _ (hβ _) (hν _) (hβ _)).trans_lt hx.1).trans_le hm1
  have b1 : |d'| < η / 4 := ((hbd _ _ _ _ (hβ _) (hν _) (hβ _)).trans_lt hx.2).trans_le hm1
  rw [e0] at h0
  rw [e1] at h1
  have hr := min_le_right r₀ (η / 4)
  have p0 : |p 0| < η / 2 := by
    rw [abs_lt] at *; constructor <;> linarith [b0.1, b0.2, h0.1, h0.2]
  have p1 : |p 1| < η / 2 := by
    rw [abs_lt] at *; constructor <;> linarith [b1.1, b1.2, h1.1, h1.2]
  by_cases hz2 : p 2 ≤ z₀ - η / 2
  · refine absurd ?_ (hr₀P (show (p 0, p 1) ∈ Metric.ball x r₀ from ?_))
    · exact ⟨p, ⟨hp, by linarith, by linarith, hz', hz2⟩, rfl⟩
    · have hν' : ν (p 2) = 1 := hν1 _ ⟨by linarith, hz2⟩
      have hβp : ∀ t, |t| < η → β t = 1 := fun t ht => hβ1 t ⟨by linarith [(abs_lt.1 ht).1],
        (abs_lt.1 ht).2.le⟩
      have hd0 : d = -x.1 := by simp [hd, hν', hβp _ (p0.trans (by linarith)),
        hβp _ (p1.trans (by linarith))]
      have hd1 : d' = -x.2 := by
        rw [hd', hν', hβp _ (p1.trans (by linarith)), hβp (p 0 + d) (by linarith)]
        ring
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      constructor
      · rw [hd0, ← sub_eq_add_neg] at h0
        linarith [min_le_left r₀ (η / 4)]
      · rw [hd1, ← sub_eq_add_neg] at h1
        linarith [min_le_left r₀ (η / 4)]
  · exact (hbox p (by linarith) (by linarith) (abs_lt.2 ⟨by linarith, by linarith⟩)).1 hp

/-- The column below the segment is cleared and stretched along the segment. -/
private theorem exists_window (hG : IsClosed G) (hγ : ∀ i, ∀ t ∈ S i, ContDiffAt ℝ 1 (γ i) t)
    (hGγ : G ⊆ ⋃ i, γ i '' S i) {δ z₀ η : ℝ} (hδ : 0 < δ) (hδz : δ < z₀) (hη : 0 < η)
    (hlow : ∀ p ∈ G, p 2 < z₀ + η → δ ≤ p 2)
    (hbox : ∀ p : E3, |p 0| < η → |p 1| < η → |p 2 - z₀| < η → (p ∈ G ↔ p 0 = 0 ∧ p 2 = z₀)) :
    ∃ r > 0, ∃ k > 0, k * 3 < η ∧ ∃ R, ∃ Ψ : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3,
      (∀ q, 0 < (fderiv ℝ Ψ q).det) ∧ (∀ q, Ψ q 2 = q 2) ∧
      (∀ q : E3, ¬(|q 0| ≤ R ∧ |q 1| ≤ R ∧ q 2 ∈ Icc (δ / 4) (z₀ + η / 2)) → Ψ q = q) ∧
      (∀ a b : ℝ, |a| < r → |b| < 3 → Ψ !₂[a, k * b, z₀] = !₂[a, b, z₀]) ∧
      ∀ q ∈ Ψ '' G, |q 0| < r → |q 1| < 3 → q 2 < z₀ + η / 4 → q 0 = 0 ∧ q 2 = z₀ := by
  obtain ⟨r, ⟨hr, hrη⟩, D, hDd, hD2, hDfix, hDz, hD⟩ :=
    exists_clearing hG hγ hGγ hδ hη hlow hbox
  set k : ℝ := min r 1 / 4
  have hk : 0 < k := div_pos (lt_min hr one_pos) (by norm_num)
  have hkr : k * 4 ≤ r := by
    rw [div_mul_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]; exact min_le_left _ _
  have hk1 : k * 4 ≤ 1 := by
    rw [div_mul_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]; exact min_le_right _ _
  obtain ⟨ζ, hζs, hζ, hζ1, hζ0, -⟩ :=
    exists_plateau (a' := -r) (a := -(r / 2)) (b := r / 2) (b' := r) (by linarith) (by linarith)
  obtain ⟨ν, hνs, hν, hν1, hν0, -⟩ :=
    exists_plateau (a' := δ / 4) (a := δ / 2) (b := z₀ + η / 4) (b' := z₀ + η / 2) (by linarith)
      (by linarith)
  obtain ⟨g, hgs, hg1, hg0, hgd, B, hgB⟩ :=
    exists_linear_plateau (a' := -5) (a := -4) (b := 4) (b' := 5) (c := 0) (by norm_num)
      (by norm_num) ⟨by norm_num, by norm_num⟩
  have hc : ∀ q : E3, -(1 - k) * (ζ (q 0) * ν (q 2)) ∈ Icc (-(1 - k)) 0 := fun q => by
    have h1 := mul_nonneg (hζ (q 0)).1 (hν (q 2)).1
    have h2 := mul_le_one₀ (hζ (q 0)).2 (hν (q 2)).1 (hν (q 2)).2
    constructor <;> nlinarith
  obtain ⟨E, hE, hEd⟩ := exists_diffeomorph_coord 1
    (c := fun q => -(1 - k) * (ζ (q 0) * ν (q 2))) (g := g) (by fun_prop) hgs (by simp)
    (B := B) (fun q t => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (abs_le.2 ⟨by linarith [(hc q).1], by linarith [(hc q).2]⟩)).trans (hgB t))
    fun q => by nlinarith [(hc q).1, (hc q).2, hgd (q 1)]
  have hline : ∀ a b z : ℝ, |a| ≤ r / 2 → |b| ≤ 4 → z ∈ Icc (δ / 2) (z₀ + η / 4) →
      E !₂[a, b, z] = !₂[a, k * b, z] := fun a b z ha hb hz => by
    rw [hE]
    simp only [Matrix.cons_val, hζ1 a (abs_le.1 ha), hν1 z hz, hg1 b (abs_le.1 hb), sub_zero]
    ext i; fin_cases i <;> simp; ring
  have hEfix : ∀ q : E3, ¬(|q 0| ≤ r ∧ |q 1| ≤ 5 ∧ q 2 ∈ Icc (δ / 4) (z₀ + η / 2)) →
      E q = q := fun q hq => by
    simp only [not_and_or, not_le, lt_abs] at hq
    rcases hq with h | h | h
    · simp [hE, hζ0 (q 0) (by rcases h with h | h <;> [right; left] <;> linarith)]
    · simp [hE, hg0 (q 1) (by rcases h with h | h <;> [right; left] <;> linarith)]
    · simp [hE, hν0 (q 2) (by rcases not_and_or.1 h with h | h <;> [left; right] <;> linarith)]
  refine ⟨r / 2, by linarith, k, hk, by linarith, max (2 * η) 5, D.trans E.symm,
    det_trans hDd (det_symm hEd), fun q => ?_, fun q hq => ?_, fun a b ha hb => ?_, ?_⟩
  · have h : ∀ p, E p 2 = p 2 := fun p => by simp [hE]
    have := h (E.symm (D q))
    rw [E.apply_symm_apply, hD2] at this
    exact this.symm
  · have h1 : D q = q := hDfix q fun h => hq ⟨h.1.trans (le_max_left _ _),
      h.2.1.trans (le_max_left _ _), h.2.2.1, h.2.2.2.trans (by linarith)⟩
    have h2 : E q = q := hEfix q fun h => hq ⟨h.1.trans ((by linarith : r ≤ 2 * η).trans
      (le_max_left _ _)), h.2.1.trans (le_max_right _ _), h.2.2⟩
    rw [Diffeomorph.coe_trans, comp_apply, h1]
    conv_lhs => rw [← h2, E.symm_apply_apply]
  · rw [Diffeomorph.coe_trans, comp_apply, hDz _ (by simp), ← hline a b z₀ ha.le (by linarith)
      ⟨by linarith, by linarith⟩, E.symm_apply_apply]
  · rintro _ ⟨p, hp, rfl⟩ h0 h1 h2
    set q := (D.trans E.symm) p with hq
    have hEq : E q = D p := by rw [hq, Diffeomorph.coe_trans, comp_apply, E.apply_symm_apply]
    have hz : q 2 = p 2 := by
      have := congrArg (· 2) hEq
      simpa [hE, hD2] using this
    have hlo : δ ≤ p 2 := hlow p hp (by linarith)
    have he : D p = !₂[q 0, k * q 1, q 2] := by
      rw [← hEq, ← hline (q 0) (q 1) (q 2) h0.le (by linarith) ⟨by linarith, h2.le⟩]
      congr 1
      ext i; fin_cases i <;> simp
    have := hD p hp (by rw [he]; simp; linarith) (by
      rw [he]; simp only [Matrix.cons_val, abs_mul, abs_of_pos hk]
      nlinarith [abs_nonneg (q 1)]) (by linarith)
    have h' := congrArg (· 0) he
    rw [hDz p this.2] at h'
    exact ⟨by simpa [this.1] using h'.symm, hz.trans this.2⟩

/-- A finger of a closed set covered by curves is pushed down to an arch: near `(0, 0, z₀)` the
set is the segment along the second axis, and nothing of it is below `δ`. For every small `ε` a
diffeomorphism supported above the bottom and below `z₀ + η` carries part of the segment onto
the arch of heights `ε * (1 - height b)` and leaves nothing else below height `ε`. -/
theorem exists_fingerDiffeomorph (hG : IsClosed G)
    (hγ : ∀ i, ∀ t ∈ S i, ContDiffAt ℝ 1 (γ i) t) (hGγ : G ⊆ ⋃ i, γ i '' S i)
    {δ z₀ η : ℝ} (hδ : 0 < δ) (hδz : δ < z₀) (hη : 0 < η)
    (hlow : ∀ p ∈ G, p 2 < z₀ + η → δ ≤ p 2)
    (hbox : ∀ p : E3, |p 0| < η → |p 1| < η → |p 2 - z₀| < η → (p ∈ G ↔ p 0 = 0 ∧ p 2 = z₀)) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∃ (Φ : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) (K : Set E3) (s : ℝ → ℝ),
      IsCompact K ∧ (∀ p ∈ K, 0 < p 2 ∧ p 2 < z₀ + η) ∧ (∀ p ∉ K, Φ p = p) ∧
      (∀ p, 0 < (fderiv ℝ Φ p).det) ∧ ContDiff ℝ ∞ s ∧ (∀ b, 0 < deriv s b) ∧
      (∀ b ∈ Icc (-1 : ℝ) 1, |s b| < η ∧ Φ !₂[0, s b, z₀] = !₂[0, b, ε * (1 - height b)] ∧
        fderiv ℝ Φ !₂[0, s b, z₀] (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1) ∧
      Φ '' G ∩ {p | p 2 ≤ ε} =
        {p | p 0 = 0 ∧ |p 1| ≤ 1 ∧ p 2 = ε * (1 - height (p 1))} := by
  obtain ⟨r, hr, k, hk, hkη, R, Ψ, hΨd, hΨ2, hΨfix, hΨline, hΨ⟩ :=
    exists_window hG hγ hGγ hδ hδz hη hlow hbox
  refine ⟨min δ (z₀ / 3), lt_min hδ (by linarith), fun ε ⟨hε, hε'⟩ => ?_⟩
  obtain ⟨hεδ, hεz⟩ := lt_min_iff.1 hε'
  obtain ⟨χ, hχs, hχ, hχ1, hχ0, -⟩ :=
    exists_plateau (a' := -r) (a := -(r / 2)) (b := r / 2) (b' := r) (by linarith) (by linarith)
  obtain ⟨ψ, hψs, hψ, hψ1, hψ0, -⟩ :=
    exists_plateau (a' := -2) (a := -1) (b := 1) (b' := 2) (by norm_num) (by norm_num)
  obtain ⟨g, hgs, hg1, hg0, hgd, B, hgB⟩ :=
    exists_linear_plateau (a' := ε / 8) (a := ε / 4) (b := z₀) (b' := z₀ + η / 4) (c := ε / 4)
      (by linarith) (by linarith) ⟨le_rfl, by linarith⟩
  set t : ℝ → ℝ := fun b => ε * (1 - height b) with ht
  set l : ℝ → ℝ := fun b => ψ b * ((z₀ - t b) / (z₀ - ε / 4)) with hl
  have hden : 0 < z₀ - ε / 4 := by linarith
  have hls : ContDiff ℝ ∞ l := by
    simp only [hl, ht, height]
    fun_prop
  have htlow : ∀ b, ε / 2 ≤ t b := fun b => by
    simp only [ht, height]; nlinarith [sq_nonneg b, mul_nonneg hε.le (sq_nonneg b)]
  have hl01 : ∀ b, l b ∈ Ico (0 : ℝ) 1 := fun b => by
    by_cases hb : b ≤ -2 ∨ 2 ≤ b
    · simp [hl, hψ0 b hb]
    simp only [not_or, not_le] at hb
    have htz : t b ≤ z₀ := by
      simp only [ht, height]
      nlinarith [mul_le_mul_of_nonneg_left (show b ^ 2 ≤ 4 by nlinarith) hε.le]
    have h1 : (z₀ - t b) / (z₀ - ε / 4) < 1 := by
      rw [div_lt_one hden]; linarith [htlow b]
    have h0 : 0 ≤ (z₀ - t b) / (z₀ - ε / 4) := div_nonneg (by linarith) hden.le
    exact ⟨mul_nonneg (hψ b).1 h0, (mul_le_of_le_one_left h0 (hψ b).2).trans_lt h1⟩
  have hc : ∀ q : E3, -(χ (q 0) * l (q 1)) ∈ Ioc (-1 : ℝ) 0 := fun q =>
    ⟨by nlinarith [(hχ (q 0)).2, (hl01 (q 1)).1, (hl01 (q 1)).2],
      by nlinarith [(hχ (q 0)).1, (hl01 (q 1)).1]⟩
  obtain ⟨L, hL, hLd⟩ := exists_diffeomorph_coord 2 (c := fun q => -(χ (q 0) * l (q 1))) (g := g)
    (by fun_prop) hgs (by simp) (B := B) (fun q s => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (abs_le.2 ⟨(hc q).1.le, by linarith [(hc q).2]⟩)).trans (hgB s))
    fun q => by nlinarith [(hc q).1, (hc q).2, hgd (q 2)]
  -- the segment goes to the arch
  have hkey : ∀ a b : ℝ, |a| < r / 2 → |b| < 3 → (Ψ.trans L) !₂[a, k * b, z₀] =
      !₂[a, b, z₀ - ψ b * (z₀ - t b)] := fun a b ha hb => by
    rw [Diffeomorph.coe_trans, comp_apply, hΨline a b (by linarith) hb, hL]
    simp only [Matrix.cons_val, hχ1 a ⟨(abs_lt.1 ha).1.le, (abs_lt.1 ha).2.le⟩,
      hg1 z₀ ⟨by linarith, le_rfl⟩, hl]
    have e : (z₀ - t b) / (z₀ - ε / 4) * (z₀ - ε / 4) = z₀ - t b := div_mul_cancel₀ _ hden.ne'
    ext i; fin_cases i <;> simp; linear_combination -(ψ b) * e
  have harch : ∀ b ∈ Icc (-1 : ℝ) 1, z₀ - ψ b * (z₀ - t b) = t b := fun b hb => by
    rw [hψ1 b hb]; ring
  set R' := max R (max r 2)
  refine ⟨Ψ.trans L, {p | |p 0| ≤ R' ∧ |p 1| ≤ R' ∧ p 2 ∈ Icc (ε / 8) (z₀ + η / 2)},
    fun b => k * b, isCompact_box _ _ _,
    fun p hp => ⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩, fun p hp => ?_,
    det_trans hΨd hLd, by fun_prop, fun b => by simpa using hk, fun b hb => ?_, ?_⟩
  · have h1 : Ψ p = p := hΨfix p fun h => hp ⟨h.1.trans (le_max_left _ _),
      h.2.1.trans (le_max_left _ _), (by linarith : ε / 8 ≤ δ / 4).trans h.2.2.1, h.2.2.2⟩
    rw [Diffeomorph.coe_trans, comp_apply, h1, hL]
    simp only [mem_ofPred_eq, not_and_or, not_le, lt_abs, R'] at hp
    have hR1 : r ≤ R' := le_trans (le_max_left _ _) (le_max_right _ _)
    have hR2 : 2 ≤ R' := le_trans (le_max_right _ _) (le_max_right _ _)
    rcases hp with h | h | h
    · simp [hχ0 (p 0) (by rcases h with h | h <;> [right; left] <;> linarith)]
    · simp [hl, hψ0 (p 1) (by rcases h with h | h <;> [right; left] <;> linarith)]
    · simp [hg0 (p 2) (by rcases not_and_or.1 h with h | h <;> [left; right] <;> linarith)]
  · have hb' : |b| < 3 := (abs_le.2 hb).trans_lt (by norm_num)
    have h0 := hkey 0 b (by simpa using half_pos hr) hb'
    rw [harch b hb] at h0
    refine ⟨?_, h0, ?_⟩
    · rw [abs_mul, abs_of_pos hk]; nlinarith [abs_nonneg b]
    set v : E3 := EuclideanSpace.single 0 1
    set P : E3 := !₂[0, k * b, z₀]
    have h1 : HasDerivAt (fun s : ℝ => P + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add P
    have h2 : HasDerivAt (fun s : ℝ => (Ψ.trans L) (P + s • v))
        (fderiv ℝ (Ψ.trans L) P v) 0 :=
      (((Ψ.trans L).contDiff.differentiable (by simp)) P).hasFDerivAt.comp_hasDerivAt_of_eq 0 h1
        (by simp)
    have h3 : HasDerivAt (fun s : ℝ => (Ψ.trans L) (P + s • v)) v 0 := by
      refine ((((hasDerivAt_id (0 : ℝ)).smul_const v).const_add
        ((Ψ.trans L) P)).congr_of_eventuallyEq ?_).congr_deriv (one_smul ℝ v)
      filter_upwards [Ioo_mem_nhds (show -(r / 2) < 0 by linarith) (half_pos hr)] with a ha
      have hP : P + a • v = !₂[a, k * b, z₀] := by ext i; fin_cases i <;> simp [P, v]
      rw [hP, hkey a b (abs_lt.2 ha) hb', harch b hb, h0]
      ext i; fin_cases i <;> simp [v]
    exact h2.unique h3
  · ext q
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hq⟩
      set u := Ψ p with hu
      have hu2 : u 2 = p 2 := hΨ2 p
      rw [Diffeomorph.coe_trans, comp_apply, ← hu] at hq ⊢
      have hmove : L u ≠ u := fun e => by
        rw [mem_ofPred_eq, e, hu2] at hq
        linarith [hlow p hp (by linarith)]
      have hc0 : χ (u 0) ≠ 0 ∧ l (u 1) ≠ 0 ∧ g (u 2) ≠ 0 := by
        refine ⟨fun h => hmove ?_, fun h => hmove ?_, fun h => hmove ?_⟩ <;> simp [hL, h]
      have a0 : |u 0| < r := abs_lt.2 ⟨by by_contra h; exact hc0.1 (hχ0 _ (.inl (not_lt.1 h))),
        by by_contra h; exact hc0.1 (hχ0 _ (.inr (not_lt.1 h)))⟩
      have a1 : |u 1| < 2 := abs_lt.2
        ⟨by by_contra h; exact hc0.2.1 (by simp [hl, hψ0 _ (.inl (not_lt.1 h))]),
          by by_contra h; exact hc0.2.1 (by simp [hl, hψ0 _ (.inr (not_lt.1 h))])⟩
      have a2 : u 2 < z₀ + η / 4 := by
        by_contra h; exact hc0.2.2 (hg0 _ (.inr (not_lt.1 h)))
      obtain ⟨e0, e2⟩ := hΨ u ⟨p, hp, rfl⟩ a0 (by linarith) a2
      have hval : L u = !₂[0, u 1, z₀ - ψ (u 1) * (z₀ - t (u 1))] := by
        have hu' : u = !₂[0, u 1, z₀] := by ext i; fin_cases i <;> simp [e0, e2]
        have := hkey 0 (u 1) (by simpa using half_pos hr) (by linarith)
        rw [Diffeomorph.coe_trans, comp_apply,
          hΨline 0 (u 1) (by simpa using hr) (by linarith), ← hu'] at this
        exact this
      rw [mem_ofPred_eq, hval] at hq
      simp only [Matrix.cons_val] at hq
      have hb : |u 1| ≤ 1 := by
        by_contra h
        have hgt : ε < t (u 1) := by
          have h2 : (1 : ℝ) < u 1 ^ 2 := by nlinarith [sq_abs (u 1), not_le.1 h]
          simp only [ht, height]; nlinarith
        rcases (hψ (u 1)).1.eq_or_lt with hψ0' | hψ0'
        · rw [← hψ0'] at hq; linarith
        · nlinarith [mul_pos hψ0' (sub_pos.2 hgt), mul_nonneg (sub_nonneg.2 (hψ (u 1)).2)
            (show (0 : ℝ) ≤ z₀ - ε by linarith)]
      refine ⟨by rw [hval]; simp, by rw [hval]; simpa using hb, ?_⟩
      rw [hval]
      simpa using harch _ (abs_le.1 hb)
    · rintro ⟨h0, h1, h2⟩
      have hb' : |q 1| < 3 := h1.trans_lt (by norm_num)
      refine ⟨⟨!₂[0, k * q 1, z₀], ?_, ?_⟩, ?_⟩
      · refine (hbox _ (by simpa using hη) ?_ (by simpa using hη)).2 ⟨by simp, by simp⟩
        simp only [Matrix.cons_val, abs_mul, abs_of_pos hk]
        nlinarith [abs_nonneg (q 1)]
      · rw [hkey 0 (q 1) (by simpa using half_pos hr) hb', harch _ (abs_le.1 h1)]
        ext i; fin_cases i <;> simp [h0, h2, ht]
      · rw [mem_ofPred_eq, h2, height]
        nlinarith [(sq_le_one_iff_abs_le_one (q 1)).2 h1]

end Canon.Arch

end
