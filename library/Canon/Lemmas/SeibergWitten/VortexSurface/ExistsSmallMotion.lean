/-
Late slices of a surface are moved to their limits by maps near the identity.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.BoundedRules
import Canon.Lemmas.SeibergWitten.VortexSurface.EndSection
import Canon.Lemmas.SeibergWitten.VortexSurface.NearIdentity
import Canon.Lemmas.SeibergWitten.VortexSurface.SteadyChange
import Canon.Lemmas.SeibergWitten.VortexSurface.SteadyEnds

/-!
# Existence of small motions

Maps of an open set of a closed three-manifold that depend on the time and come to rest take the
slices of a surface to its points. At late times they differ little from their limits, so there are
small motions of the manifold that take the late slices to a fixed late slice, or to the limit.

## Main results

* `SeibergWitten.VortexSurface.IsSteady.exists_delay`: paths that skip the early times.
* `SeibergWitten.VortexSurface.exists_isSmallMotion`
-/

open Filter Manifold FurtherProofs.MonopoleKnot Set Topology
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- A clock that is constant for negative times. -/
theorem exists_delayClock : ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧ (∀ s, 0 ≤ s → c s = s) ∧
    (∀ s, s ≤ -1 → c s = 0) ∧ (∀ s, -1 ≤ c s) ∧ ∃ M, ∀ s, |deriv c s| ≤ M := by
  have h0 (s : ℝ) (hs : 0 ≤ s) : s * Real.smoothTransition (s + 1) = s := by
    rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  have h1 (s : ℝ) (hs : s ≤ -1) : s * Real.smoothTransition (s + 1) = 0 := by
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  have hc : ContDiff ℝ ∞ fun s : ℝ => s * Real.smoothTransition (s + 1) :=
    contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))
  refine ⟨_, hc, h0, h1, fun s => ?_, ?_⟩
  · have h2 := Real.smoothTransition.nonneg (s + 1)
    have h3 := Real.smoothTransition.le_one (s + 1)
    rcases le_total s (-1) with h4 | h4
    · simp [h1 s h4]
    · nlinarith
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1 : ℝ) 0)
      (hc.continuous_deriv (by simp)).continuousOn
    refine ⟨max M 1, fun s => ?_⟩
    rcases lt_or_ge s (-1) with h2 | h2
    · have h3 := Filter.EventuallyEq.deriv_eq ((eventually_lt_nhds h2).mono fun s hs => h1 s hs.le)
      simp [h3]
    rcases lt_or_ge 0 s with h3 | h3
    · have h4 := Filter.EventuallyEq.deriv_eq (f := fun s : ℝ => s)
        ((eventually_gt_nhds h3).mono fun s hs => h0 s hs.le)
      simp [h4]
    · exact (hM s ⟨h2, h3⟩).trans (le_max_left _ _)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

section Delay

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → Y → F}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {ς : ℝ} (hς : ς = 1 ∨ ς = -1)
include he hς

/-- Paths that come to rest do so with a clock that is constant for early times. -/
theorem IsSteady.delay {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hc0 : ∀ s, 0 ≤ s → c s = s)
    (hc1 : ∀ s, s ≤ -1 → c s = 0) (hf : IsSteady e f) (b : ℝ) :
    IsSteady e fun t => f (ς * (b + c (ς * t - b))) := by
  have hς2 (t : ℝ) : ς * (ς * t) = t := by rcases hς with rfl | rfl <;> ring
  have hcb : ContDiff ℝ ∞ fun t => b + c (ς * t - b) :=
    contDiff_const.add (hc.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  refine hf.of_eventuallyEq he (A := |b| + 1) (hf.contMDiff.comp
    (((contDiff_const.mul hcb).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)) fun p hp => ?_
  have h3 : |ς * p.1| = |p.1| := by rcases hς with rfl | rfl <;> simp
  have h4 : Continuous fun q : ℝ × Y => ς * q.1 := by fun_prop
  rcases le_total 0 (ς * p.1) with h5 | h5
  · left
    rw [← h3, abs_of_nonneg h5] at hp
    filter_upwards [h4.continuousAt.eventually_const_lt (show b < ς * p.1 by
      linarith [le_abs_self b])] with q hq
    rw [hc0 _ (by linarith), add_sub_cancel, hς2]
  · refine .inr ⟨ς * -(|b| + 1), ?_, ?_⟩
    · rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < |b| + 1)]
      rcases hς with rfl | rfl <;> simp
    · rw [← h3, abs_of_nonpos h5] at hp
      filter_upwards [h4.continuousAt.eventually_lt_const (show ς * p.1 < -(|b| + 1) by
        linarith)] with q hq
      rw [hς2, hc1 _ (by linarith [neg_abs_le b]), hc1 _ (by linarith [neg_abs_le b])]

/-- **Paths without early times**: the times before `b - 1` are skipped. -/
theorem IsSteady.exists_delay (hf : IsSteady e f) (b : ℝ) : ∃ τ : ℝ → ℝ,
    IsSteady e (fun t => f (τ t)) ∧ (∀ t, b - 1 ≤ ς * τ t) ∧ ∀ t, b ≤ ς * t → τ t = t := by
  have hς2 (t : ℝ) : ς * (ς * t) = t := by rcases hς with rfl | rfl <;> ring
  obtain ⟨c, hc, hc0, hc1, hc2, -⟩ := exists_delayClock
  refine ⟨_, hf.delay he hς hc hc0 hc1 b, fun t => ?_, fun t ht => ?_⟩
  · rw [hς2]
    linarith [hc2 (ς * t - b)]
  · rw [hc0 _ (sub_nonneg.2 ht), add_sub_cancel, hς2]

end Delay

variable [T2Space Y]

/-- **Delays of a path that comes to rest** change it little at late times. -/
theorem HasEnd.eventually_delay (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hc0 : ∀ s, 0 ≤ s → c s = s)
    (hc1 : ∀ s, s ≤ -1 → c s = 0) (hc2 : ∀ s, -1 ≤ c s) {M : ℝ} (hM : ∀ s, |deriv c s| ≤ M)
    {σ : ℝ → Y → ℍ[ℝ]} (hσ : IsSteady e σ) {x : Y → ℍ[ℝ]} (hx : HasEnd e x fun s => σ (ς * s))
    {η : ℝ} (hη : 0 < η) : ∀ᶠ b in atTop, ∀ X ∈ ({σ (ς * b), x} : Set (Y → ℍ[ℝ])),
      IsSteady e (fun t y => X y - σ (ς * (b + c (ς * t - b))) y) ∧
        ∀ t y, ‖X y - σ (ς * (b + c (ς * t - b))) y‖ ≤ η ∧ ∀ k,
          ‖pathDeriv e (fun t y => X y - σ (ς * (b + c (ς * t - b))) y) t y (unit k)‖ ≤ η := by
  have hς2 (t : ℝ) : ς * (ς * t) = t := by rcases hς with rfl | rfl <;> ring
  have hσ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ (ς * p.1) p.2 :=
    hσ.contMDiff.comp ((contMDiff_const.mul contMDiff_fst).prodMk contMDiff_snd)
  have hxs := hx.contMDiff (he := he) hσ'
  obtain ⟨δ, hδ, h⟩ := hx
  choose C hC using h
  set g : ℝ → Y → ℍ[ℝ] := fun s z => σ (ς * s) z - x z with hgd
  have hg : IsSmoothFunctionFamily g := hσ'.sub (hxs.comp contMDiff_snd)
  set B := |C []| + ∑ k, |C [k]| with hB
  have h1 (s : ℝ) (hs : 0 ≤ s) (y : Y) : ‖g s y‖ ≤ B * Real.exp (-(δ * s)) ∧
      ∀ k, ‖pathDeriv e g s y (unit k)‖ ≤ B * Real.exp (-(δ * s)) := by
    have h2 (l : List (Fin 4)) (hl : |C l| ≤ B) :
        ‖pathDerivs e g l s y‖ ≤ B * Real.exp (-(δ * s)) :=
      (hC l s hs y).trans (by gcongr; exact (le_abs_self _).trans hl)
    exact ⟨h2 [] (le_add_of_nonneg_right (by positivity)), fun k => h2 [k]
      ((Finset.single_le_sum (f := fun k => |C [k]|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ k)).trans (le_add_of_nonneg_left (abs_nonneg _)))⟩
  have h2 : Tendsto (fun b => (2 + M) * (B * Real.exp (-(δ * (b - 1))))) atTop (𝓝 0) := by
    simpa [← sub_eq_add_neg] using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id).const_mul_atTop hδ)).const_mul
        B).const_mul (2 + M)
  filter_upwards [h2.eventually_le_const hη, eventually_ge_atTop 1] with b hb hb1
  have hcb : ContDiff ℝ ∞ fun t => b + c (ς * t - b) :=
    contDiff_const.add (hc.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  have key (Z : Y → ℍ[ℝ]) (hZ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ Z)
      (hZb : ∀ y, ‖Z y‖ ≤ B * Real.exp (-(δ * (b - 1))) ∧
        ∀ i, ‖frameDeriv e i Z y‖ ≤ B * Real.exp (-(δ * (b - 1)))) (t : ℝ) (y : Y) :
      ‖Z y - g (b + c (ς * t - b)) y‖ ≤ η ∧
        ∀ k, ‖pathDeriv e (fun t y => Z y - g (b + c (ς * t - b)) y) t y (unit k)‖ ≤ η := by
    have hs : 0 ≤ b + c (ς * t - b) := by linarith [hc2 (ς * t - b)]
    have hE : B * Real.exp (-(δ * (b + c (ς * t - b)))) ≤ B * Real.exp (-(δ * (b - 1))) := by
      gcongr
      linarith [hc2 (ς * t - b)]
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    have hB0 : 0 ≤ B * Real.exp (-(δ * (b - 1))) := by positivity
    have hMB := mul_nonneg hM0 hB0
    obtain ⟨h3, h4⟩ := h1 _ hs y
    refine ⟨(norm_sub_le _ _).trans (by linarith [(hZb y).1]), fun k => ?_⟩
    have h5 := pathDeriv_sub (e := e) (t := t) (y := y) (f := fun _ => Z)
      (h := fun t => g (b + c (ς * t - b))) ((hZ.comp contMDiff_snd).mdifferentiableAt (by simp))
      ((hg.comp ((hcb.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).mdifferentiableAt
        (by simp)) (unit k)
    rw [h5]
    refine (norm_sub_le _ _).trans ?_
    refine Fin.cases ?_ (fun i => ?_) k
    · have h6 : HasDerivAt (fun t => b + c (ς * t - b)) (deriv c (ς * t - b) * ς) t :=
        (((hc.differentiable (by simp) _).hasDerivAt.comp t
          (((hasDerivAt_id t).const_mul ς).sub_const b)).const_add b).congr_deriv (by simp)
      have h7 := ((hg.differentiableAt y _).hasDerivAt.scomp t h6).deriv
      have h8 := h4 0
      have h9 : |ς| = 1 := by rcases hς with rfl | rfl <;> simp
      simp only [pathDeriv_unit_zero, deriv_const, norm_zero, zero_add] at h8 ⊢
      refine (congrArg norm h7).trans_le ?_
      rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, h9, mul_one]
      refine (mul_le_mul (hM _) (h8.trans hE) (norm_nonneg _) hM0).trans ?_
      linarith
    · have h6 := h4 i.succ
      simp only [pathDeriv_unit_succ] at h6 ⊢
      linarith [(hZb y).2 i]
  have hst (X : Y → ℍ[ℝ]) (hX : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ X) :
      IsSteady e (fun t y => X y - σ (ς * (b + c (ς * t - b))) y) :=
    (IsSteady.const he hX).sub he (hσ.delay he hς hc hc0 hc1 b)
  rintro X (rfl | rfl)
  · refine ⟨hst _ (hσ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)), ?_⟩
    have h3 := key (g b) (hg.comp (contMDiff_const.prodMk contMDiff_id)) fun y => ?_
    · simpa [hgd] using h3
    · obtain ⟨h3, h4⟩ := h1 b (by linarith) y
      have h5 : B * Real.exp (-(δ * b)) ≤ B * Real.exp (-(δ * (b - 1))) := by
        gcongr
        linarith
      exact ⟨h3.trans h5, fun i => (by simpa only [pathDeriv_unit_succ] using h4 i.succ :
        ‖frameDeriv e i (g b) y‖ ≤ _).trans h5⟩
  · refine ⟨hst _ hxs, ?_⟩
    have h3 := key (fun _ => 0) contMDiff_const fun y => ?_
    · simpa [hgd] using h3
    · have h4 (i : Fin 3) : frameDeriv e i (fun _ : Y => (0 : ℍ[ℝ])) y = 0 :=
        FrameHodge.frameDeriv_constant _ i y
      simp only [h4, norm_zero]
      exact ⟨by positivity, fun _ => by positivity⟩

/-- **Small motions** that take late points to their limits. -/
theorem exists_isSmallMotion (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {U K : Set Y} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {r : ℝ → Y → Y} {r' : Y → Y}
    (hr' : ∀ y ∈ U, Tendsto (fun t => r (ς * t) y) atTop (𝓝 (r' y)))
    (hrs : ∀ f : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f → ∀ χ : Y → ℝ,
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ → tsupport χ ⊆ U → IsSteady e fun t y => χ y • f (r t y))
    {O : Set (Y × Y)} (hO : O ∈ 𝓝ˢ (diagonal Y)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ b in atTop, ∀ r'' ∈ ({r (ς * b), r'} : Set (Y → Y)), ∃ φ : ℝ → Y → Y, IsSmallMotion e δ φ ∧
      (∀ t, Function.Bijective (φ t)) ∧ (∀ t y, (y, φ t y) ∈ O) ∧
      (∀ t y, y ∉ U ∨ (∀ s, r s y = r'' y) → φ t y = y) ∧
      ∀ t, b ≤ ς * t → ∀ y ∈ K, r t y = y → φ t y = r'' y := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · refine .of_forall fun b r'' _ => ⟨fun _ y => y, ⟨contMDiff_snd, fun f hf => .const he hf,
      fun t y => isEmptyElim y⟩, fun _ => Function.bijective_id, fun t y => isEmptyElim y,
        fun t y => isEmptyElim y, fun t _ y => isEmptyElim y⟩
  obtain ⟨m, ⟨A⟩⟩ := exists_ambient he
  obtain ⟨δ₀, hδ₀, O₀, hO₀, hbij⟩ := A.exists_forall_bijective he
  obtain ⟨η, hη, hA⟩ := A.exists_isSmallMotion he (inter_mem hO hO₀) (lt_min hδ hδ₀)
  obtain ⟨θ, hθ0, hθ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) (𝓡 3)
    hU.isClosed_compl hK.isClosed (disjoint_compl_left_iff_subset.2 hKU)
  have hθU : tsupport θ ⊆ U := fun y hy => by_contra fun hyU =>
    notMem_tsupport_iff_eventuallyEq.2 (hθ0.filter_mono (nhds_le_nhdsSet hyU)) hy
  obtain ⟨c, hc, hc0, hc1, hc2, M, hM⟩ := exists_delayClock
  have hf (j : Fin m) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => ((A.emb y j : ℝ) : ℍ[ℝ]) :=
    ((Algebra.linearMap ℝ ℍ[ℝ]).toContinuousLinearMap ∘L EuclideanSpace.proj j).contMDiff.comp
      A.contMDiff_emb
  have hθ (y : Y) (hy : y ∉ U) : θ y = 0 := hθ0.self_of_nhdsSet y hy
  have hσ (j : Fin m) := hrs _ (hf j) θ θ.contMDiff hθU
  have hx (j : Fin m) : HasEnd e (fun y => θ y • ((A.emb (r' y) j : ℝ) : ℍ[ℝ]))
      fun s y => θ y • ((A.emb (r (ς * s) y) j : ℝ) : ℍ[ℝ]) := by
    obtain ⟨x, hx⟩ : ∃ x, HasEnd e x fun s y => θ y • ((A.emb (r (ς * s) y) j : ℝ) : ℍ[ℝ]) := by
      obtain ⟨x, x', h1, h2⟩ := (hσ j).exists_hasEnd he
      rcases hς with rfl | rfl
      · exact ⟨x', by simpa only [one_mul] using h2⟩
      · exact ⟨x, by simpa only [neg_one_mul] using h1⟩
    convert hx using 1
    refine funext fun y => tendsto_nhds_unique ?_ (hx.tendsto y)
    by_cases hy : y ∈ U
    · exact (((hf j).continuous.tendsto _).comp (hr' y hy)).const_smul (θ y)
    · simp [hθ y hy]
  filter_upwards [eventually_all.2 fun j => (hx j).eventually_delay he hς hc hc0 hc1 hc2 hM (hσ j)
    (show 0 < η / (m + 1) by positivity)] with b hb r'' hr''
  have h1 (j : Fin m) := hb j (fun y => θ y • ((A.emb (r'' y) j : ℝ) : ℍ[ℝ])) (by
    rcases hr'' with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl)
  let L (j : Fin m) : ℍ[ℝ] →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (innerSL ℝ (1 : ℍ[ℝ])).smulRight (EuclideanSpace.single j 1)
  have hL (q : Fin m → ℍ[ℝ]) (hq : ∀ j, ‖q j‖ ≤ η / (m + 1)) : ‖∑ j, L j (q j)‖ ≤ η := by
    refine (norm_sum_le_of_le _ (f := fun j => L j (q j)) (n := fun _ => η / (m + 1))
      fun j _ => ?_).trans ?_
    · refine le_trans ?_ (hq j)
      simpa [L, norm_smul] using norm_inner_le_norm (𝕜 := ℝ) (1 : ℍ[ℝ]) (q j)
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc',
        div_le_iff₀ (by positivity)]
      linarith
  have hD (t : ℝ) (y : Y) : ∑ j, L j (θ y • ((A.emb (r'' y) j : ℝ) : ℍ[ℝ]) -
      θ y • ((A.emb (r (ς * (b + c (ς * t - b))) y) j : ℝ) : ℍ[ℝ])) =
        θ y • (A.emb (r'' y) - A.emb (r (ς * (b + c (ς * t - b))) y)) := by
    ext i
    simp [L, Quaternion.inner_def, Pi.single_apply, mul_sub]
  obtain ⟨h2, h3⟩ := hA _ (.sum he Finset.univ fun j => (h1 j).1.clm he (L j)) fun t y =>
    ⟨hL _ fun j => ((h1 j).2 t y).1, fun k => by
      rw [HasBoundedDerivs.pathDeriv_sum _ fun j => ((h1 j).1.clm he (L j)).toHasBoundedDerivs]
      simp only [(h1 _).1.toHasBoundedDerivs.pathDeriv_clm]
      exact hL _ fun j => ((h1 j).2 t y).2 k⟩
  simp only [hD] at h2 h3
  refine ⟨_, h2.mono (min_le_left _ _), hbij _ (h2.mono (min_le_right _ _)) fun t y => (h3 t y).2,
    fun t y => (h3 t y).1, fun t y hy => ?_, fun t ht y hy hty => ?_⟩
  · have h4 : θ y • (A.emb (r'' y) - A.emb (r (ς * (b + c (ς * t - b))) y)) = 0 := by
      rcases hy with hy | hy
      · rw [hθ y hy, zero_smul]
      · rw [hy, sub_self, smul_zero]
    simp only [h4, add_zero, A.retract_emb]
  · have h4 : ς * (b + c (ς * t - b)) = t := by
      rw [hc0 _ (by linarith), add_sub_cancel]
      rcases hς with rfl | rfl <;> ring
    simp only [h4, hty, hθ1.self_of_nhdsSet y hy, one_smul, add_sub_cancel, A.retract_emb]

end SeibergWitten.VortexSurface
