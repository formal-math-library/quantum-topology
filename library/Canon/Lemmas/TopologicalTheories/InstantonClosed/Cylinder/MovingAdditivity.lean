/-
The index of a moving equation is the sum of the indices of its two ends.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.SlowGreen

/-!
# Additivity

Let a path of symmetric operators with the multiple `c` of the inclusion added have no kernel
between its ends.  Run slowly it has a Green operator, through which the equation with any term of
order zero is one operator on right hand sides; split the term into parts supported early and late,
whose products differ by compact operators from the same products of the constant ends.  So the
index is that of the equation at the left end from the limit of the term to `c`, plus that at the
right end from `c` to its limit.

## Main results

* `FarTopology.InstantonClosed.Cylinder.pathIndex_eq_add`: the additivity.
-/

open Set Filter Topology Real Module
open scoped RealInnerProductSpace BoundedContinuousFunction ContDiff

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {i : S →ₗ[ℝ] H}

/-- A Fredholm equation is a Fredholm operator through a Green operator. -/
theorem isFredholm_equationMap_path {A : ℝ → S →ₗ[ℝ] H} {B₀ B : ℝ →ᵇ (H →L[ℝ] H)}
    {G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)} (hG : IsPathOperator i A B₀ G)
    (hF : ContinuousLinearMap.IsFredholm (graphMap i A B)) :
    ContinuousLinearMap.IsFredholm (equationMap G (B - B₀)) := by
  have := hF.finite_ker
  have : FiniteDimensional ℝ ((ℝ →ᵇ H) ⧸ (graphMap i A B).range) := hF.finite_coker
  have : FiniteDimensional ℝ (pathSolutions i A B) :=
    Module.Finite.equiv (graphKerEquiv (i := i) (A := A) (B := ⇑B))
  exact isFredholm_of_finite_ker_coker (pathKerEquiv hG B).symm.finiteDimensional
    (Submodule.quotEquivOfEq _ _
      (range_graphMap.trans (range_equationMap_path hG B).symm)).finiteDimensional

omit [CompleteSpace H] in
/-- Where a path agrees with a constant end, a term after a solution factors through the Green
operator of the end applied to the cut-off right hand side and the derivative of the cut-off. -/
theorem mulOp_apply_eq_of_cutoff {A : ℝ → S →ₗ[ℝ] H} {A₀ : S →ₗ[ℝ] H} {B₀ : H →L[ℝ] H}
    {G₀ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)} (h₀ : IsEndOperator i A₀ B₀ G₀) {χ dχ : ℝ → ℝ} {C : ℝ}
    (hχ : ∀ t, HasDerivAt χ (dχ t) t) (hχc : Continuous χ) (hd : Continuous dχ)
    (hC : ∀ t, |χ t| ≤ C) (hdC : ∀ t, |dχ t| ≤ C) (hA : ∀ t, χ t ≠ 0 → A t = A₀)
    (m : ℝ →ᵇ (H →L[ℝ] H)) (hm : ∀ t, m t ≠ 0 → χ t = 1) {r u : ℝ →ᵇ H}
    (hu : IsWeakPath i A (fun _ => B₀) r u) :
    mulOp m u = mulOp m (G₀
      (mulOp (scalePath χ hχc hC
          (BoundedContinuousFunction.const ℝ (ContinuousLinearMap.id ℝ H))) r +
        mulOp (scalePath dχ hd hdC
          (BoundedContinuousFunction.const ℝ (ContinuousLinearMap.id ℝ H))) u)) := by
  let w : ℝ →ᵇ H := mulOp (scalePath χ hχc hC
    (BoundedContinuousFunction.const ℝ (ContinuousLinearMap.id ℝ H))) u
  have h := (hu.timeSmul hχ).congr_operator (A := fun _ => A₀) fun t =>
    (eq_or_ne (χ t) 0).imp (fun h0 => by simp [h0]) fun h0 => (hA t h0).symm
  rw [h₀.apply_eq (v := w) (by
    show IsWeakPath _ _ _ _ _
    convert h using 1 <;> funext t <;> simp [w])]
  ext t
  rcases eq_or_ne (m t) 0 with h0 | h0
  · simp [h0]
  · simp [w, hm t h0]

variable {A : ℝ → S →ₗ[ℝ] H}
  (hsymm : ∀ t φ ψ, ⟪A t φ, i ψ⟫ = ⟪i φ, A t ψ⟫)
  (hrel : ∀ s ε, 0 < ε → ∀ᶠ t in 𝓝 s, ∀ φ, ‖A t φ - A s φ‖ ≤ ε * (‖A s φ‖ + ‖i φ‖))
  (heig : ∀ s, ∃ (κ : Type) (b : HilbertBasis κ ℝ H) (e : κ → S) (lam : κ → ℝ),
    (∀ k, i (e k) = b k) ∧ (∀ k, A s (e k) = lam k • b k) ∧
      ∀ N, ∃ F : Finset κ, ∀ k ∉ F, N ≤ |lam k|)

include hsymm hrel heig in
/-- **Additivity.**  With `A + c` without kernel between the ends, the index is the sum of those of
the two ends. -/
theorem pathIndex_eq_add {θ : ℝ → ℝ} {lo hi a c : ℝ} (hθ : Continuous θ)
    (hθm : ∀ t, t ≤ -a → θ t = lo) (hθp : ∀ t, a ≤ t → θ t = hi)
    (hker : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ φ, A (lo + (hi - lo) * σ) φ + c • i φ = 0 → i φ = 0)
    {B B₁ B₂ : ℝ →ᵇ (H →L[ℝ] H)} {Bp Bm : H →L[ℝ] H}
    {Gp Gm : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}
    (hp : IsEndOperator i (A hi) Bp Gp) (hm : IsEndOperator i (A lo) Bm Gm)
    (hBp : Tendsto B atTop (𝓝 Bp)) (hBm : Tendsto B atBot (𝓝 Bm))
    (h₁m : Tendsto B₁ atBot (𝓝 Bm))
    (h₁p : Tendsto B₁ atTop (𝓝 (c • ContinuousLinearMap.id ℝ H)))
    (h₂m : Tendsto B₂ atBot (𝓝 (c • ContinuousLinearMap.id ℝ H)))
    (h₂p : Tendsto B₂ atTop (𝓝 Bp)) :
    pathIndex i (fun t => A (θ t)) B = index i (A lo) B₁ + index i (A hi) B₂ := by
  set Cc : H →L[ℝ] H := c • ContinuousLinearMap.id ℝ H
  have heig' : ∀ σ ∈ Icc (0 : ℝ) 1, ∃ (κ : Type) (b : HilbertBasis κ ℝ H) (e : κ → S)
      (lam : κ → ℝ), (∀ k, i (e k) = b k) ∧ (∀ k, A (lo + (hi - lo) * σ) (e k) = lam k • b k) ∧
        (∀ N, ∃ F : Finset κ, ∀ k ∉ F, N ≤ |lam k|) ∧ ∀ k, lam k + c ≠ 0 := fun σ hσ => by
    obtain ⟨κ, b, e, lam, hie, hAe, hfin⟩ := heig (lo + (hi - lo) * σ)
    refine ⟨κ, b, e, lam, hie, hAe, hfin, fun k hk => b.orthonormal.ne_zero k ?_⟩
    rw [← hie k]
    exact hker σ hσ (e k) (by rw [hAe, hie, ← add_smul, hk, zero_smul])
  obtain ⟨θs, T, hT, hθs, hθsm, hθsp, G, hG⟩ := exists_pathOperator_slow hsymm hrel heig'
  -- the ends
  have hends : ∀ σ ∈ Icc (0 : ℝ) 1, ∃ G', IsEndOperator i (A (lo + (hi - lo) * σ)) Cc G' :=
    fun σ hσ => by
    obtain ⟨κ, b, e, lam, hie, hAe, hfin, hne⟩ := heig' σ hσ
    obtain ⟨μ, hμ, hgap⟩ := exists_gap hne fun N => by
      obtain ⟨F, hF⟩ := hfin (N + |c|)
      refine ⟨F, fun k hk => ?_⟩
      have h := abs_sub (lam k + c) c
      rw [add_sub_cancel_right] at h
      linarith [hF k hk]
    have hw := exists_window_family hsymm hrel hie hAe hfin (c := c) hμ hgap
    obtain ⟨r, hr, _, hgreen, -⟩ := hw
    obtain ⟨G', hG', -⟩ := hgreen (fun _ => lo + (hi - lo) * σ) continuous_const
      fun t => by simp [hr.le]
    exact ⟨G', hG'.isWeak, hG'.eq_zero, hG'.exists_low⟩
  obtain ⟨Gl, hGl⟩ : ∃ G', IsEndOperator i (A lo) Cc G' := by
    simpa using hends 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨Gr, hGr⟩ : ∃ G', IsEndOperator i (A hi) Cc G' := by
    simpa using hends 1 ⟨zero_le_one, le_rfl⟩
  -- the two parts of the term
  obtain ⟨Cs, hCs, hstep⟩ := exists_step
  obtain ⟨χp, dp, hχp, hdp, hχp01, hχp0, hχp1, hdpC, hdp0⟩ := hstep T
  obtain ⟨χm, dm, hχm, hdm, hχm01, hχm0, hχm1, hdmC, hdm0⟩ := hstep (-T - 1)
  set σp : ℝ → ℝ := fun t => smoothTransition (t - T - 1)
  set σm : ℝ → ℝ := fun t => smoothTransition (-t - T - 1)
  have hσpc : Continuous σp := smoothTransition.continuous.comp (by fun_prop)
  have hσmc : Continuous σm := smoothTransition.continuous.comp (by fun_prop)
  have hσp1 : ∀ t, |σp t| ≤ 1 := fun t =>
    abs_le.2 ⟨by linarith [smoothTransition.nonneg (t - T - 1)], smoothTransition.le_one _⟩
  have hσm1 : ∀ t, |σm t| ≤ 1 := fun t =>
    abs_le.2 ⟨by linarith [smoothTransition.nonneg (-t - T - 1)], smoothTransition.le_one _⟩
  set M₁ : ℝ →ᵇ (H →L[ℝ] H) := scalePath σm hσmc hσm1
    (BoundedContinuousFunction.const ℝ (Bm - Cc))
  set M₂ : ℝ →ᵇ (H →L[ℝ] H) := scalePath σp hσpc hσp1
    (BoundedContinuousFunction.const ℝ (Bp - Cc))
  set C₀ : ℝ →ᵇ (H →L[ℝ] H) := BoundedContinuousFunction.const ℝ Cc
  have hσm_bot : Tendsto σm atBot (𝓝 1) := tendsto_const_nhds.congr' (by
    filter_upwards [eventually_le_atBot (-T - 2)] with t ht
    exact (smoothTransition.one_of_one_le (by linarith)).symm)
  have hσm_top : Tendsto σm atTop (𝓝 0) := tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop (-T - 1)] with t ht
    exact (smoothTransition.zero_of_nonpos (by linarith)).symm)
  have hσp_top : Tendsto σp atTop (𝓝 1) := tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop (T + 2)] with t ht
    exact (smoothTransition.one_of_one_le (by linarith)).symm)
  have hσp_bot : Tendsto σp atBot (𝓝 0) := tendsto_const_nhds.congr' (by
    filter_upwards [eventually_le_atBot (T + 1)] with t ht
    exact (smoothTransition.zero_of_nonpos (by linarith)).symm)
  have hM₁m : Tendsto (⇑(C₀ + M₁)) atBot (𝓝 Bm) := by
    simpa [C₀, M₁, Pi.add_def] using (hσm_bot.smul_const (Bm - Cc)).const_add Cc
  have hM₁p : Tendsto (⇑(C₀ + M₁)) atTop (𝓝 Cc) := by
    simpa [C₀, M₁, Pi.add_def] using (hσm_top.smul_const (Bm - Cc)).const_add Cc
  have hM₂m : Tendsto (⇑(C₀ + M₂)) atBot (𝓝 Cc) := by
    simpa [C₀, M₂, Pi.add_def] using (hσp_bot.smul_const (Bp - Cc)).const_add Cc
  have hM₂p : Tendsto (⇑(C₀ + M₂)) atTop (𝓝 Bp) := by
    simpa [C₀, M₂, Pi.add_def] using (hσp_top.smul_const (Bp - Cc)).const_add Cc
  have hMm : Tendsto (⇑(C₀ + (M₁ + M₂))) atBot (𝓝 Bm) := by
    simpa [C₀, M₁, M₂, Pi.add_def] using
      ((hσm_bot.smul_const (Bm - Cc)).add (hσp_bot.smul_const (Bp - Cc))).const_add Cc
  have hMp : Tendsto (⇑(C₀ + (M₁ + M₂))) atTop (𝓝 Bp) := by
    simpa [C₀, M₁, M₂, Pi.add_def] using
      ((hσm_top.smul_const (Bm - Cc)).add (hσp_top.smul_const (Bp - Cc))).const_add Cc
  -- run slowly and split
  have e1 : pathIndex i (fun t => A (θ t)) B = pathIndex i (fun t => A (θs t)) B :=
    pathIndex_comp_eq hsymm hrel heig hp hm hBp hBm (a := max a T) hθ hθs
      (fun t ht => hθm t (ht.trans (neg_le_neg (le_max_left _ _))))
      (fun t ht => hθp t ((le_max_left _ _).trans ht))
      (fun t ht => hθsm t (ht.trans (neg_le_neg (le_max_right _ _))))
      (fun t ht => hθsp t ((le_max_right _ _).trans ht))
  have e2 := (pathIndex_eq_of_limits hsymm hrel heig hθs hθsm hθsp
    hp hm hBp hBm hMp hMm).trans
      (pathIndex_eq_index_equationMap (B₀ := C₀) hG (C₀ + (M₁ + M₂)))
  rw [show C₀ + (M₁ + M₂) - C₀ = M₁ + M₂ by abel] at e2
  have hl : IsPathOperator i (fun _ => A lo) C₀ Gl := hGl.isPathOperator
  have hr' : IsPathOperator i (fun _ => A hi) C₀ Gr := hGr.isPathOperator
  have e3 : ∀ {x : ℝ} {G' : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)} {U V : H →L[ℝ] H}
      {GU GV : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)} {M B' : ℝ →ᵇ (H →L[ℝ] H)},
      IsPathOperator i (fun _ => A x) C₀ G' →
      IsEndOperator i (A x) U GU → IsEndOperator i (A x) V GV →
      Tendsto (⇑(C₀ + M)) atBot (𝓝 U) → Tendsto (⇑(C₀ + M)) atTop (𝓝 V) →
      Tendsto B' atBot (𝓝 U) → Tendsto B' atTop (𝓝 V) →
      ContinuousLinearMap.IsFredholm (equationMap G' M) ∧
        (equationMap G' M).toLinearMap.index = index i (A x) B' := by
    intro x G' U V GU GV M B' hG' hU hV hMU hMV hBU hBV
    have hF := isFredholm_equationMap_path hG'
      (isFredholm_graphMap_comp hsymm hrel heig (lo := x) (hi := x) (a := 0) hV hU hMV hMU
        (θ := fun _ => x) continuous_const (fun _ _ => rfl) fun _ _ => rfl)
    have h := (pathIndex_eq_of_limits hsymm hrel heig (θ := fun _ => x) (lo := x) (hi := x)
      (a := 0) continuous_const (fun _ _ => rfl) (fun _ _ => rfl) hV hU hBV hBU hMV hMU).trans
        (pathIndex_eq_index_equationMap hG' (C₀ + M))
    rw [show C₀ + M - C₀ = M by abel] at hF h
    rw [pathIndex_const] at h
    exact ⟨hF, h.symm⟩
  obtain ⟨hF₁, hI₁⟩ := e3 hl hm hGl hM₁m hM₁p h₁m h₁p
  obtain ⟨hF₂, hI₂⟩ := e3 hr' hGr hp hM₂m hM₂p h₂m h₂p
  -- the compact differences
  let one : ℝ →ᵇ (H →L[ℝ] H) :=
    BoundedContinuousFunction.const ℝ (ContinuousLinearMap.id ℝ H)
  have hm₁ : ∀ t, -T - 1 ≤ t → M₁ t = 0 := fun t ht => by
    simp [M₁, σm, smoothTransition.zero_of_nonpos (show -t - T - 1 ≤ 0 by linarith)]
  have hm₂ : ∀ t, t ≤ T + 1 → M₂ t = 0 := fun t ht => by
    simp [M₂, σp, smoothTransition.zero_of_nonpos (show t - T - 1 ≤ 0 by linarith)]
  have hkey : ∀ (x u : ℝ) (G' : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) (χ d : ℝ → ℝ)
      (M : ℝ →ᵇ (H →L[ℝ] H)), IsEndOperator i (A x) Cc G' → (∀ t, HasDerivAt χ (d t) t) →
      Continuous d → (∀ t, |χ t| ≤ Cs + 1 ∧ |d t| ≤ Cs + 1) →
      (∀ t, t < u ∨ u + 1 < t → d t = 0) →
      (∀ t, χ t ≠ 0 → A (θs t) = A x) → (∀ t, M t ≠ 0 → χ t = 1) →
      IsCompactOperator (mulOp M ∘L G - mulOp M ∘L G') ∧
        ∀ n : ℝ →ᵇ (H →L[ℝ] H), (∀ t, χ t ≠ 0 → n t = 0) →
          IsCompactOperator (mulOp M ∘L G ∘L (mulOp n ∘L G)) := by
    intro x u G' χ d M hG' hχ hd hC hd0 hA hM
    have hχc : Continuous χ := continuous_iff_continuousAt.2 fun t => (hχ t).continuousAt
    set D := mulOp (scalePath d hd (fun t => (hC t).2) one)
    set X := mulOp (scalePath χ hχc (fun t => (hC t).1) one)
    have hD : ∀ {A' : ℝ → S →ₗ[ℝ] H} {G'' : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)},
        IsPathOperator i A' (fun _ => Cc) G'' → IsCompactOperator (D ∘L G'') := fun h =>
      isCompactOperator_mulOp_comp h.exists_low _ fun η hη => ⟨|u| + 2, fun t ht => by
        have : d t = 0 := hd0 t (by
          rcases le_abs.1 ht with h | h
          · exact .inr (by linarith [le_abs_self u])
          · exact .inl (by linarith [neg_abs_le u]))
        simp [this, hη.le]⟩
    have hcut : ∀ f : ℝ →ᵇ H, mulOp M (G f) = mulOp M (G' (X f + D (G f))) := fun f =>
      mulOp_apply_eq_of_cutoff hG' hχ hχc hd (fun t => (hC t).1) (fun t => (hC t).2) hA M hM
        (hG.isWeak f)
    have hcut' : ∀ f : ℝ →ᵇ H, mulOp M (G' f) = mulOp M (G' (X f + D (G' f))) := fun f =>
      mulOp_apply_eq_of_cutoff (A := fun _ => A x) hG' hχ hχc hd (fun t => (hC t).1)
        (fun t => (hC t).2) (fun _ _ => rfl) M hM (hG'.isWeak f)
    constructor
    · have he : mulOp M ∘L G - mulOp M ∘L G' =
          (mulOp M ∘L G') ∘L (D ∘L G - D ∘L G') := ContinuousLinearMap.ext fun f => by
        have h₁ := hcut f
        have h₂ := hcut' f
        simp only [map_add] at h₁ h₂
        show mulOp M (G f) - mulOp M (G' f) = mulOp M (G' (D (G f) - D (G' f)))
        rw [map_sub, map_sub, h₁, h₂]
        abel
      rw [he]
      exact ((hD hG).sub (hD hG'.isPathOperator)).clm_comp (mulOp M ∘L G')
    · intro n hn
      have he : mulOp M ∘L G ∘L (mulOp n ∘L G) =
          ((mulOp M ∘L G') ∘L (D ∘L G)) ∘L (mulOp n ∘L G) := ContinuousLinearMap.ext fun f => by
        simp only [ContinuousLinearMap.comp_apply, hcut]
        have : X (mulOp n (G f)) = 0 := BoundedContinuousFunction.ext fun t => by
          rcases eq_or_ne (χ t) 0 with h0 | h0
          · simp [X, h0]
          · simp [X, hn t h0]
        rw [this, zero_add]
      rw [he]
      exact ((hD hG).clm_comp (mulOp M ∘L G')).comp_clm (mulOp n ∘L G)
  have hχm1' : ∀ t, |1 - χm t| ≤ Cs + 1 ∧ |-dm t| ≤ Cs + 1 := fun t => by
    obtain ⟨h1, h2⟩ := hχm01 t
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by rw [abs_neg]; linarith [hdmC t]⟩
  have hχp1' : ∀ t, |χp t| ≤ Cs + 1 ∧ |dp t| ≤ Cs + 1 := fun t => by
    obtain ⟨h1, h2⟩ := hχp01 t
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith [hdpC t]⟩
  obtain ⟨hK₁, hK₁₂⟩ := hkey lo (-T - 1) Gl (fun t => 1 - χm t) (fun t => -dm t) M₁ hGl
    (fun t => by simpa using (hχm t).const_sub 1) hdm.neg hχm1'
    (fun t ht => by rw [hdm0 t ht, neg_zero])
    (fun t ht => congrArg A (hθsm t (not_lt.1 fun hlt => ht (by
      show 1 - χm t = 0
      rw [hχm1 t (by linarith)]; ring))))
    (fun t ht => by
      show 1 - χm t = 1
      rw [hχm0 t (not_lt.1 fun hlt => ht (hm₁ t hlt.le))]; ring)
  obtain ⟨hK₂, -⟩ := hkey hi T Gr χp dp M₂ hGr hχp hdp hχp1' hdp0
    (fun t ht => congrArg A (hθsp t (not_lt.1 fun hlt => ht (hχp0 t hlt.le))))
    (fun t ht => hχp1 t (not_lt.1 fun hlt => ht (hm₂ t hlt.le)))
  have hK₃ := hK₁₂ M₂ fun t ht => hm₂ t (by
    by_contra hlt
    exact ht (by
      show 1 - χm t = 0
      rw [hχm1 t (by linarith)]; ring))
  -- assemble
  obtain ⟨hF₁', hI₁'⟩ := FloerAnalysis.isFredholm_add_compact hF₁ hK₁
  obtain ⟨hF₂', hI₂'⟩ := FloerAnalysis.isFredholm_add_compact hF₂ hK₂
  have hE₁ : equationMap Gl M₁ + (mulOp M₁ ∘L G - mulOp M₁ ∘L Gl) = equationMap G M₁ := by
    simp only [equationMap]
    abel
  have hE₂ : equationMap Gr M₂ + (mulOp M₂ ∘L G - mulOp M₂ ∘L Gr) = equationMap G M₂ := by
    simp only [equationMap]
    abel
  rw [hE₁] at hF₁' hI₁'
  rw [hE₂] at hF₂' hI₂'
  have hprod : equationMap G (M₁ + M₂) + mulOp M₁ ∘L G ∘L (mulOp M₂ ∘L G) =
      equationMap G M₁ ∘L equationMap G M₂ := by
    ext f t
    simp [equationMap]
    abel
  obtain ⟨hFp, hIp⟩ := FloerAnalysis.isFredholm_add_compact
    (isFredholm_equationMap_path (B₀ := C₀) (B := C₀ + (M₁ + M₂)) hG
      (isFredholm_graphMap_comp hsymm hrel heig hp hm hMp hMm hθs hθsm hθsp))
    (K := mulOp M₁ ∘L G ∘L (mulOp M₂ ∘L G)) hK₃
  rw [show C₀ + (M₁ + M₂) - C₀ = M₁ + M₂ by abel, hprod] at hFp hIp
  have := hF₁'.finite_ker
  have : FiniteDimensional ℝ ((ℝ →ᵇ H) ⧸ (equationMap G M₁).range) := hF₁'.finite_coker
  have := hF₂'.finite_ker
  have : FiniteDimensional ℝ ((ℝ →ᵇ H) ⧸ (equationMap G M₂).range) := hF₂'.finite_coker
  rw [e1, e2, ← hIp, ← hI₁, ← hI₂, ← hI₁', ← hI₂']
  show ((equationMap G M₁).toLinearMap ∘ₗ (equationMap G M₂).toLinearMap).index = _
  rw [LinearMap.index_comp]

end FarTopology.InstantonClosed.Cylinder
