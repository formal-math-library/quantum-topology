/-
Approximate kernel vectors of equations with a bounded bordered inverse.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.Fredholm
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedGreen

/-!
# One approximate kernel line

If one functional bounds an equation below, all approximate solutions of its homogeneous equation
are near multiples of any one of them.  A bounded solution of a translation invariant equation,
cut off slowly around a moved centre, is one wherever the equation is near the invariant one on a
long interval about the centre.

* `FarTopology.InstantonClosed.exists_proportional_of_bordered`: multiples.
* `FarTopology.InstantonClosed.exists_window_approxSolution`: the moved solution cut off.
* `FarTopology.InstantonClosed.exists_proportional_window_parameter`,
  `FarTopology.InstantonClosed.exists_proportional_window`: near a moved solution.
-/

open Set Filter Topology
open scoped RealInnerProductSpace BoundedContinuousFunction
open FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

/-- **Approximate kernels of bordered maps are near lines.**  Let the differences of `v` and the
multiples of `z` be bounded by a functional and small errors, and `z` be bounded below.  Then `v`
is near a multiple of `z`, relative to the multiplier. -/
theorem exists_proportional_of_bordered {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c K m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) :
    ∃ η > 0, ∀ (Q : V →L[ℝ] ℝ) (v z : V), m ≤ ‖z‖ → ‖z‖ ≤ K → ‖z‖ ≤ c * (η + ‖Q z‖) →
      (∀ l : ℝ, ‖v - l • z‖ ≤ c * (η * ‖v‖ + |l| * η + ‖Q (v - l • z)‖)) → v ≠ 0 →
        ∃ l : ℝ, l ≠ 0 ∧ ‖v - l • z‖ ≤ ε * |l| := by
  set C := |c| + 1
  set D := 2 * (|K| + 1) + 1
  refine ⟨min (m / (2 * C)) (min (1 / (2 * C)) (ε / (C * D))), by positivity, ?_⟩
  intro Q v z hz hzK hQz hvz hv
  set η := min (m / (2 * C)) (min (1 / (2 * C)) (ε / (C * D)))
  have hη : 0 ≤ η := by positivity
  have hC : 0 < C := by positivity
  have hCm : C * η ≤ m / 2 := by
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le).trans_eq ?_
    field_simp
  have hC1 : C * η ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hC.le).trans_eq
      ?_
    field_simp
  have hCε : C * η * D ≤ ε := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (min_le_right _ _)) hC.le) (by positivity)).trans_eq ?_
    field_simp
    exact div_self (by positivity)
  have hcC : c ≤ C := (le_abs_self c).trans (le_add_of_nonneg_right zero_le_one)
  have hQ : Q z ≠ 0 := fun h0 => by
    rw [h0, norm_zero, add_zero] at hQz
    linarith [hz.trans (hQz.trans (mul_le_mul_of_nonneg_right hcC hη))]
  set l := Q v / Q z
  have hd := hvz l
  rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hQ, sub_self, norm_zero, add_zero] at hd
  have hsum : 0 ≤ η * ‖v‖ + |l| * η := by positivity
  replace hd := hd.trans (mul_le_mul_of_nonneg_right hcC hsum)
  have hle : ‖v‖ ≤ ‖v - l • z‖ + |l| * |K| := by
    refine (le_of_eq (by simp : ‖v‖ = ‖(v - l • z) + l • z‖)).trans ((norm_add_le _ _).trans ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hzK.trans (le_abs_self K)) (abs_nonneg l))
  have hlv : ‖v‖ ≤ 2 * (|K| + 1) * |l| := by
    nlinarith [mul_le_mul_of_nonneg_right hC1 (norm_nonneg v),
      mul_le_mul_of_nonneg_left hC1 (abs_nonneg l), abs_nonneg l, abs_nonneg K]
  refine ⟨l, fun h0 => hv ?_, hd.trans ?_⟩
  · rw [h0, abs_zero, mul_zero] at hlv
    exact norm_le_zero_iff.1 hlv
  · calc C * (η * ‖v‖ + |l| * η) = C * η * (‖v‖ + |l|) := by ring
      _ ≤ C * η * (D * |l|) := mul_le_mul_of_nonneg_left
          (by simp only [D]; nlinarith [hlv]) (by positivity)
      _ = C * η * D * |l| := by ring
      _ ≤ ε * |l| := mul_le_mul_of_nonneg_right hCε (abs_nonneg l)

variable {S X : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup X]
  [InnerProductSpace ℝ X] {i : S →ₗ[ℝ] X} {A₁ : S →ₗ[ℝ] X} {B₁ : ℝ →ᵇ (X →L[ℝ] X)}
  {k : ℝ →ᵇ X}

/-- **The moved solution cut off.**  Where an equation is near the invariant one on a long interval
about a centre, the moved solution, cut off slowly, solves it up to small data and is unchanged on a
shorter interval. -/
theorem exists_window_approxSolution (hk0 : k ≠ 0)
    (hk : IsWeakPath i (fun _ => A₁) B₁ 0 k) (r : ℝ) :
    ∃ m > 0, ∀ η₀ > 0, ∃ η > 0, ∃ L : ℝ, ∀ (a : ℝ) (A : ℝ → S →ₗ[ℝ] X) (B : ℝ →ᵇ (X →L[ℝ] X)),
      (∀ s, |s - a| ≤ L → A s = A₁ ∧ ‖B s - B₁ (s - a)‖ ≤ η) →
      ∃ fz z : ℝ →ᵇ X, IsWeakPath i A B fz z ∧ ‖fz‖ ≤ η₀ ∧ m ≤ ‖z‖ ∧ ‖z‖ ≤ ‖k‖ ∧
        ∀ s ∈ Icc (-r) r, z (a + s) = k s := by
  obtain ⟨t₀, ht₀⟩ : ∃ t, k t ≠ 0 := by
    by_contra! h
    exact hk0 (BoundedContinuousFunction.ext h)
  obtain ⟨C, hC, hsteps⟩ := exists_slowSteps
  refine ⟨‖k t₀‖, norm_pos_iff.2 ht₀, fun η₀ hη₀ => ?_⟩
  set K := ‖k‖ + 1
  set L' := (2 * C * K) / η₀ * 2 + 1
  have hL' : 0 < L' := by positivity
  obtain ⟨χ, d, hχ, hdc, hI, hd, hone₀, hzero₀, hone₁, hzero₁⟩ := hsteps L' hL'
  set r' := |r| + |t₀|
  refine ⟨min η₀ (η₀ / (2 * K)), by positivity, r' + L' + 1, ?_⟩
  intro a A B hnear
  set η := min η₀ (η₀ / (2 * K))
  set φ := fun t => χ 0 (t - a - r') * χ 1 (t - a + r')
  set φ' := fun t => d 0 (t - a - r') * χ 1 (t - a + r') + χ 0 (t - a - r') * d 1 (t - a + r')
  have hφ : ∀ t, HasDerivAt φ (φ' t) t := fun t => by
    have h0 : HasDerivAt (fun s => χ 0 (s - a - r')) (d 0 (t - a - r')) t := by
      simpa [Function.comp_def] using (hχ 0 _).comp t (((hasDerivAt_id t).sub_const a).sub_const r')
    have h1 : HasDerivAt (fun s => χ 1 (s - a + r')) (d 1 (t - a + r')) t := by
      simpa [Function.comp_def] using (hχ 1 _).comp t (((hasDerivAt_id t).sub_const a).add_const r')
    exact h0.mul h1
  have hχc : ∀ j, Continuous (χ j) := fun j =>
    continuous_iff_continuousAt.2 fun t => (hχ j t).continuousAt
  have hφc : Continuous φ' := by
    have := hdc 0
    have := hdc 1
    have := hχc 0
    have := hχc 1
    fun_prop
  have hφI : ∀ t, 0 ≤ φ t ∧ φ t ≤ 1 := fun t =>
    ⟨mul_nonneg (hI 0 _).1 (hI 1 _).1, mul_le_one₀ (hI 0 _).2 (hI 1 _).1 (hI 1 _).2⟩
  have hφ' : ∀ t, |φ' t| ≤ 2 * C / L' := fun t => by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hI 1 _).1, abs_of_nonneg (hI 0 _).1, two_mul, add_div]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (hI 1 _).2).trans (hd 0 _))
      ((mul_le_of_le_one_left (abs_nonneg _) (hI 0 _).2).trans (hd 1 _))
  have hone : ∀ t, |t - a| ≤ r' → φ t = 1 := fun t ht => by
    simp only [φ]
    rw [hone₀ _ (by linarith [(abs_le.1 ht).2]), hone₁ _ (by linarith [(abs_le.1 ht).1]), one_mul]
  have hzero : ∀ t, r' + L' + 1 < |t - a| → φ t = 0 := fun t ht => by
    simp only [φ]
    rcases lt_abs.1 ht with h | h
    · rw [hzero₀ _ (by linarith), zero_mul]
    · rw [hzero₁ _ (by linarith), mul_zero]
  -- the cut off solution and its defect
  let z : ℝ →ᵇ X := BoundedContinuousFunction.ofNormedAddCommGroup (fun t => φ t • k (t - a))
    ((continuous_iff_continuousAt.2 fun t => (hφ t).continuousAt).smul
      (k.continuous.comp (continuous_id.sub continuous_const))) ‖k‖ fun t => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφI t).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hφI t).2).trans (k.norm_coe_le_norm _)
  have hz : ∀ t, z t = φ t • k (t - a) := fun t => rfl
  have hw : IsWeakPath i A B (fun t => φ' t • k (t - a) + (B t - B₁ (t - a)) (z t)) z := by
    have h₁ := hk.comp_add_time (-a)
    simp only [← sub_eq_add_neg] at h₁
    have h₂ := ((h₁.timeSmul hφ).change B).congr_operator (A := A) fun t => by
      by_cases ht : |t - a| ≤ r' + L' + 1
      · exact Or.inr (hnear t ht).1
      · exact Or.inl (by rw [hzero t (not_le.1 ht), zero_smul])
    simp only [Pi.zero_apply, smul_zero, zero_add, ← hz] at h₂
    exact h₂
  have hdef : ∀ t, ‖φ' t • k (t - a) + (B t - B₁ (t - a)) (z t)‖ ≤ η₀ := fun t => by
    have hkt := k.norm_coe_le_norm (t - a)
    have hKk : ‖k‖ ≤ K := le_add_of_nonneg_right zero_le_one
    have h₁ : ‖φ' t • k (t - a)‖ ≤ η₀ / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul (hφ' t) (hkt.trans hKk) (norm_nonneg _) (by positivity)).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ hL']
      have : η₀ / 2 * (2 * C * K / η₀ * 2) = 2 * C * K := by field_simp
      simp only [L']
      linarith
    have h₂ : ‖(B t - B₁ (t - a)) (z t)‖ ≤ η₀ / 2 := by
      by_cases ht : |t - a| ≤ r' + L' + 1
      · refine ((B t - B₁ (t - a)).le_opNorm _).trans ((mul_le_mul
          ((hnear t ht).2.trans (min_le_right _ _))
          (((z.norm_coe_le_norm t).trans (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le
              _ (norm_nonneg k) _)).trans hKk) (norm_nonneg _) (by positivity)).trans_eq ?_)
        field_simp
        exact div_self (by positivity)
      · rw [hz, hzero t (not_le.1 ht), zero_smul, map_zero, norm_zero]
        positivity
    exact (norm_add_le _ _).trans (by linarith)
  let fz : ℝ →ᵇ X := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => φ' t • k (t - a) + (B t - B₁ (t - a)) (z t))
    ((hφc.smul (k.continuous.comp (continuous_id.sub continuous_const))).add
      ((B.continuous.sub (B₁.continuous.comp (continuous_id.sub continuous_const))).clm_apply
        z.continuous)) η₀ hdef
  have hfz : ‖fz‖ ≤ η₀ := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hη₀.le _
  have hmz : ‖k t₀‖ ≤ ‖z‖ := by
    refine le_of_eq_of_le ?_ (z.norm_coe_le_norm (a + t₀))
    rw [hz, hone _ (by simp [r']), one_smul, add_sub_cancel_left]
  refine ⟨fz, z, hw, hfz, hmz, BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
    (norm_nonneg k) _, fun s hs => ?_⟩
  rw [hz, hone _ ?_, one_smul, add_sub_cancel_left]
  rw [add_sub_cancel_left]
  exact (abs_le.2 ⟨by linarith [hs.1, le_abs_self r], by linarith [hs.2, le_abs_self r]⟩).trans
    (le_add_of_nonneg_right (abs_nonneg t₀))

/-- **Approximate solutions with further unknowns are near a moved solution.**  Let `k` solve the
invariant equation.  Where an equation is near it on a long interval about a centre and, with
further unknowns moving the data, is bounded below by a functional of the paths, every approximate
solution of its homogeneous equation has small further unknowns and is near a nonzero multiple of
the moved solution on a shorter one. -/
theorem exists_proportional_window_parameter {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (hk0 : k ≠ 0) (hk : IsWeakPath i (fun _ => A₁) B₁ 0 k) {c r ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∃ L : ℝ, ∀ (a : ℝ) (A : ℝ → S →ₗ[ℝ] X) (B : ℝ →ᵇ (X →L[ℝ] X))
      (Ψ : U →L[ℝ] (ℝ →ᵇ X)) (Q : (ℝ →ᵇ X) →L[ℝ] ℝ) (f : ℝ →ᵇ X) (v : U × (ℝ →ᵇ X)),
      (∀ s, |s - a| ≤ L → A s = A₁ ∧ ‖B s - B₁ (s - a)‖ ≤ η) →
      (∀ (f : ℝ →ᵇ X) (v : U × (ℝ →ᵇ X)), IsWeakPath i A B ⇑(f + Ψ v.1) v.2 →
        ‖v‖ ≤ c * (‖f‖ + ‖Q v.2‖)) →
      IsWeakPath i A B ⇑(f + Ψ v.1) v.2 → v ≠ 0 → ‖f‖ ≤ η * ‖v‖ →
        ∃ l : ℝ, l ≠ 0 ∧ ‖v.1‖ ≤ ε * |l| ∧
          ∀ s ∈ Icc (-r) r, ‖v.2 (a + s) - l • k s‖ ≤ ε * |l| := by
  rcases lt_or_ge c 0 with hc | hc
  · refine ⟨1, one_pos, 0, fun a A B Ψ Q f v _ hest hf hv _ => absurd ?_ hv⟩
    exact norm_le_zero_iff.1 ((hest f v hf).trans
      (mul_nonpos_of_nonpos_of_nonneg hc.le (by positivity)))
  obtain ⟨m, hm, hcuts⟩ := exists_window_approxSolution hk0 hk r
  obtain ⟨η₀, hη₀, hprop⟩ := exists_proportional_of_bordered (V := U × (ℝ →ᵇ X)) (c := c)
    (K := ‖k‖) hm hε
  obtain ⟨η, hη, L, hcut⟩ := hcuts η₀ hη₀
  refine ⟨min η₀ η, by positivity, L, fun a A B Ψ Q f v hnear hest hf hv hfv => ?_⟩
  obtain ⟨fz, z, hw, hfz, hmz, hzk, hzs⟩ := hcut a A B fun s hs =>
    ⟨(hnear s hs).1, (hnear s hs).2.trans (min_le_right _ _)⟩
  have hn : ‖((0, z) : U × (ℝ →ᵇ X))‖ = ‖z‖ := by simp
  obtain ⟨l, hl, hvl⟩ := hprop (Q.comp (ContinuousLinearMap.snd ℝ U (ℝ →ᵇ X))) v (0, z)
    (hmz.trans_eq hn.symm) (hn.trans_le hzk)
    ((hest fz (0, z) (by simpa using hw)).trans
      (mul_le_mul_of_nonneg_left (add_le_add hfz le_rfl) hc))
    (fun l => (hest (f - l • fz) (v - l • (0, z)) (by
        convert hf.sub (hw.smul l) using 1 <;> funext t <;> simp
        abel)).trans
      (mul_le_mul_of_nonneg_left (add_le_add ((norm_sub_le _ _).trans (add_le_add
        (hfv.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg v)))
        (by rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left hfz (abs_nonneg l)))) le_rfl) hc)) hv
  refine ⟨l, hl, le_trans ?_ hvl, fun s hs => le_trans ?_ hvl⟩
  · simpa using norm_fst_le (v - l • ((0, z) : U × (ℝ →ᵇ X)))
  · refine le_trans ?_ ((norm_snd_le _).trans le_rfl)
    refine le_of_eq_of_le ?_ ((v - l • ((0, z) : U × (ℝ →ᵇ X))).2.norm_coe_le_norm (a + s))
    simp [hzs s hs]

/-- **Approximate solutions are near a moved solution.**  Let `k` solve the invariant equation.
Where an equation bounded below by a functional is near it on a long interval about a centre,
every approximate solution of its homogeneous equation is near a nonzero multiple of the moved
solution on a shorter one. -/
theorem exists_proportional_window (hk0 : k ≠ 0)
    (hk : IsWeakPath i (fun _ => A₁) B₁ 0 k) {c r ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∃ L : ℝ, ∀ (a : ℝ) (A : ℝ → S →ₗ[ℝ] X) (B : ℝ →ᵇ (X →L[ℝ] X))
      (Q : (ℝ →ᵇ X) →L[ℝ] ℝ) (f v : ℝ →ᵇ X),
      (∀ s, |s - a| ≤ L → A s = A₁ ∧ ‖B s - B₁ (s - a)‖ ≤ η) →
      (∀ f v : ℝ →ᵇ X, IsWeakPath i A B f v → ‖v‖ ≤ c * (‖f‖ + ‖Q v‖)) →
      IsWeakPath i A B f v → v ≠ 0 → ‖f‖ ≤ η * ‖v‖ →
        ∃ l : ℝ, l ≠ 0 ∧ ∀ s ∈ Icc (-r) r, ‖v (a + s) - l • k s‖ ≤ ε * |l| := by
  obtain ⟨η, hη, L, h⟩ := exists_proportional_window_parameter (U := Fin 0 → ℝ) (c := c) (r := r)
    hk0 hk hε
  refine ⟨η, hη, L, fun a A B Q f v hnear hest hf hv hfv => ?_⟩
  have hn : ∀ u : (Fin 0 → ℝ) × (ℝ →ᵇ X), ‖u‖ = ‖u.2‖ := fun u => by
    rw [Prod.norm_def, Subsingleton.elim u.1 0, norm_zero, max_eq_right (norm_nonneg _)]
  obtain ⟨l, hl, -, hs⟩ := h a A B 0 Q f (0, v) hnear
    (fun f u hu => (hn u).trans_le (hest f u.2 (by simpa using hu))) (by simpa using hf)
    (by simpa using hv) (hfv.trans_eq (congrArg (η * ·) (hn (0, v)).symm))
  exact ⟨l, hl, hs⟩

end FarTopology.InstantonClosed

end
