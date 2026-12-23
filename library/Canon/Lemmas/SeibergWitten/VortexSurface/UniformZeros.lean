/-
Transverse zeros of paths of sections that come to rest.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.EndSection
import Canon.Lemmas.SeibergWitten.VortexSurface.SteadyEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.TransverseEnds

/-!
# Uniformly transverse zeros

A path of sections of a spinor line bundle comes to rest at both ends, and so does the bundle. If
the zeros of the path are transverse, and those of its two limits, then they are uniformly so.

## Main result

* `SeibergWitten.VortexSurface.IsSteady.exists_le_normalVector`
-/

open Filter Manifold MonopoleFloer Set Topology
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- An ultrafilter on the line converges, or it tends to one of the two ends. -/
private theorem exists_tendsto_or {ι : Type*} (F : Ultrafilter ι) (t : ι → ℝ) :
    (∃ s, Tendsto t F (𝓝 s)) ∨ Tendsto t F atBot ∨ Tendsto t F atTop := by
  by_cases h : Tendsto t F (cocompact ℝ)
  · rw [cocompact_eq_atBot_atTop] at h
    exact .inr ((Ultrafilter.le_sup_iff (u := F.map t)).1 h)
  · obtain ⟨K, hK, h1⟩ : ∃ K, IsCompact K ∧ t ⁻¹' K ∈ F := by
      rw [hasBasis_cocompact.tendsto_right_iff] at h
      push Not at h
      exact h.imp fun K hK => ⟨hK.1, by simpa using! hK.2⟩
    obtain ⟨s, -, hs⟩ := hK.ultrafilter_le_nhds' (F.map t) (by simpa using! h1)
    exact .inl ⟨s, hs⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {x : Y → ℍ[ℝ]}
  {σ : ℝ → Y → ℍ[ℝ]} {ι : Type*} {F : Filter ι} {t : ι → ℝ} {y : ι → Y} {w : ι → ℍ[ℝ]} {y₀ : Y}
  {w₀ : ℍ[ℝ]}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Derivatives of sections near their limit. -/
private theorem HasEnd.tendsto_pathDerivs (h : HasEnd e x σ) (ht : Tendsto t F atTop)
    (l : List (Fin 4)) :
    Tendsto (fun i => pathDerivs e (fun s z => σ s z - x z) l (t i) (y i)) F (𝓝 0) := by
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨C, hC⟩ := h l
  refine squeeze_zero_norm' ((ht.eventually_ge_atTop 0).mono fun i hi => hC (t i) hi (y i)) ?_
  simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (ht.const_mul_atTop hδ)).const_mul C

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Sections near their limit. -/
private theorem HasEnd.tendsto_of_tendsto (h : HasEnd e x σ) (hx : Continuous x)
    (ht : Tendsto t F atTop) (hy : Tendsto y F (𝓝 y₀)) :
    Tendsto (fun i => σ (t i) (y i)) F (𝓝 (x y₀)) := by
  simpa [pathDerivs] using (h.tendsto_pathDerivs ht [] (y := y)).add ((hx.tendsto y₀).comp hy)

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Normal vectors depend continuously on the derivatives. -/
private theorem tendsto_normalVector_of_pathDeriv {τ : ℝ → Y → ℍ[ℝ]} {s : ℝ}
    (h : ∀ k, Tendsto (fun i => pathDeriv e σ (t i) (y i) (unit k)) F
      (𝓝 (pathDeriv e τ s y₀ (unit k)))) (hw : Tendsto w F (𝓝 w₀)) :
    Tendsto (fun i => normalVector e σ (t i) (y i) (w i)) F (𝓝 (normalVector e τ s y₀ w₀)) :=
  tendsto_finsetSum _ fun k _ => ((h k).inner hw).smul_const _

include he in
/-- Normal vectors near the limit of a section. -/
theorem HasEnd.tendsto_normalVector (h : HasEnd e x σ)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hx : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x) (ht : Tendsto t F atTop) (hy : Tendsto y F (𝓝 y₀))
    (hw : Tendsto w F (𝓝 w₀)) : Tendsto (fun i => normalVector e σ (t i) (y i) (w i)) F
      (𝓝 (normalVector e (fun _ => x) 0 y₀ w₀)) := by
  have hx' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => x p.2 :=
    hx.comp contMDiff_snd
  refine tendsto_normalVector_of_pathDeriv (fun k => ?_) hw
  have h1 (i : ι) : pathDeriv e σ (t i) (y i) (unit k) =
      pathDerivs e (fun s z => σ s z - x z) [k] (t i) (y i) +
        pathDeriv e (fun _ => x) 0 (y i) (unit k) := by
    have h2 := congrFun (congrFun (pathDerivs_add he (f := fun t y => σ t y - x y)
      (g := fun _ => x) (hσ.sub hx') hx' [k]) (t i)) (y i)
    simp only [sub_add_cancel] at h2
    refine h2.trans (congrArg _ ?_)
    simp [pathDerivs, pathDeriv]
  simp only [h1]
  simpa using (h.tendsto_pathDerivs ht [k]).add (((contMDiff_pathDeriv he hx'
    (unit k)).continuous.tendsto (0, y₀)).comp (tendsto_const_nhds.prodMk_nhds hy))

/-- **Transverse zeros are uniformly transverse**, if this holds for the limits, too. -/
theorem IsSteady.exists_le_normalVector [CompactSpace Y] [T2Space Y]
    {u : (y : Y) → TangentSpace (𝓡 3) y}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {v : ℝ → Y → Fin 3 → ℝ}
    (hv : IsSteady e v) (hσ : IsSteady e σ) {v₀ v₁ : Y → Fin 3 → ℝ} {x' : Y → ℍ[ℝ]}
    (hx : ∀ y, Tendsto (fun t => (v t y, σ t y)) atBot (𝓝 (v₀ y, x y)))
    (hx' : ∀ y, Tendsto (fun t => (v t y, σ t y)) atTop (𝓝 (v₁ y, x' y))) {K : Set Y}
    (hK : IsClosed K)
    (h : ∀ y ∈ K, ∀ p ∈ range (fun t => (v t, σ, t)) ∪ {(v₀, fun _ => x, 0), (v₁, fun _ => x', 0)},
      p.2.1 p.2.2 y = 0 → ∀ w : ℍ[ℝ], imQ (p.1 y) * w = w * imQ (direction he u y) →
        normalVector e p.2.1 p.2.2 y w = 0 → w = 0) :
    ∃ c > 0, ∀ t, ∀ y ∈ K, ‖σ t y‖ < c → ∀ w : ℍ[ℝ],
      imQ (v t y) * w = w * imQ (direction he u y) → c * ‖w‖ ≤ ‖normalVector e σ t y w‖ := by
  by_contra! hc
  -- a sequence of unit vectors whose normal vectors tend to zero
  have key (n : ℕ) : ∃ t, ∃ y ∈ K, ∃ w : ℍ[ℝ], ‖w‖ = 1 ∧
      imQ (v t y) * w = w * imQ (direction he u y) ∧ ‖σ t y‖ ≤ 1 / ((n : ℝ) + 1) ∧
        ‖normalVector e σ t y w‖ ≤ 1 / ((n : ℝ) + 1) := by
    obtain ⟨t, y, hy, h1, w, hw, h2⟩ := hc (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
    have hw0 : w ≠ 0 := by
      rintro rfl
      simp [normalVector] at h2
    refine ⟨t, y, hy, ‖w‖⁻¹ • w, by simp [norm_smul, hw0], by simp [hw], h1.le, ?_⟩
    have h3 : normalVector e σ t y (‖w‖⁻¹ • w) = ‖w‖⁻¹ • normalVector e σ t y w := by
      simp [normalVector, real_inner_smul_right, Finset.smul_sum, smul_smul]
    rw [h3, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ (norm_pos_iff.2 hw0), mul_comm]
    exact h2.le
  choose t y hy w hw hvw h1 h2 using key
  -- limits
  have hF := Ultrafilter.of_le (atTop : Filter ℕ)
  set F : Ultrafilter ℕ := .of atTop
  obtain ⟨y₀, hy₀, hyF⟩ := hK.isCompact.ultrafilter_le_nhds' (F.map y) (mem_map.2 (univ_mem' hy))
  obtain ⟨w₀, hw₀, hwF⟩ := (isCompact_sphere (0 : ℍ[ℝ]) 1).ultrafilter_le_nhds' (F.map w)
    (mem_map.2 (univ_mem' fun n => by simpa using hw n))
  change Tendsto y F (𝓝 y₀) at hyF
  change Tendsto w F (𝓝 w₀) at hwF
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) F (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hF
  have h1' := squeeze_zero_norm h1 h0
  have h2' := squeeze_zero_norm h2 h0
  suffices h3 : ∃ p ∈ range (fun t => (v t, σ, t)) ∪ {(v₀, fun _ => x, 0), (v₁, fun _ => x', 0)},
      Tendsto (fun n => imQ (v (t n) (y n))) F (𝓝 (imQ (p.1 y₀))) ∧
      Tendsto (fun n => σ (t n) (y n)) F (𝓝 (p.2.1 p.2.2 y₀)) ∧
      Tendsto (fun n => ‖normalVector e σ (t n) (y n) (w n)‖) F
        (𝓝 ‖normalVector e p.2.1 p.2.2 y₀ w₀‖) by
    obtain ⟨p, hp, h3, h4, h5⟩ := h3
    have h6 := (imQCLM.continuous.comp hn.continuous).tendsto y₀ |>.comp hyF
    have h7 := h y₀ hy₀ p hp (tendsto_nhds_unique h4 h1') w₀
      (tendsto_nhds_unique (h3.mul hwF) (by simpa only [hvw] using! hwF.mul h6))
      (norm_eq_zero.1 (tendsto_nhds_unique h5 (by simpa using h2'.norm)))
    simp [h7] at hw₀
  obtain ⟨xl, xr, hl, hr⟩ := hσ.exists_hasEnd he
  obtain ⟨vl, vr, hvl, hvr⟩ := (hv.clm he imQCLM).exists_hasEnd he
  have hσ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ (-p.1) p.2 :=
    hσ.contMDiff.comp (contMDiff_fst.neg.prodMk contMDiff_snd)
  have hv' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => imQCLM (v (-p.1) p.2) :=
    imQCLM.contDiff.comp_contMDiff
      (hv.contMDiff.comp (contMDiff_fst.neg.prodMk contMDiff_snd))
  rcases exists_tendsto_or F t with ⟨s, ht⟩ | ht | ht
  · have ht' := ht.prodMk_nhds hyF
    exact ⟨_, .inl ⟨s, rfl⟩,
      ((imQCLM.continuous.comp hv.contMDiff.continuous).tendsto (s, y₀)).comp ht',
      (hσ.contMDiff.continuous.tendsto (s, y₀)).comp ht',
      (tendsto_normalVector_of_pathDeriv (fun k => ((contMDiff_pathDeriv he hσ.contMDiff
        (unit k)).continuous.tendsto (s, y₀)).comp ht') hwF).norm⟩
  · obtain rfl : xl = x := funext fun y => tendsto_nhds_unique (hl.tendsto y)
      ((hx y).snd_nhds.comp tendsto_neg_atTop_atBot)
    obtain rfl : vl = fun y => imQ (v₀ y) := funext fun y => tendsto_nhds_unique (hvl.tendsto y)
      (((imQCLM.continuous.tendsto _).comp (hx y).fst_nhds).comp tendsto_neg_atTop_atBot)
    have ht' := tendsto_neg_atBot_atTop.comp ht
    have hxl := hl.contMDiff (he := he) hσ'
    refine ⟨_, .inr (.inl rfl), ?_, ?_, ?_⟩
    · simpa using! hvl.tendsto_of_tendsto (hvl.contMDiff (he := he) hv').continuous ht' hyF
    · simpa using! hl.tendsto_of_tendsto hxl.continuous ht' hyF
    · simpa only [norm_normalVector_neg_time, Function.comp_apply, neg_neg] using
        (hl.tendsto_normalVector (he := he) hσ' hxl ht' hyF hwF).norm
  · obtain rfl : xr = x' := funext fun y => tendsto_nhds_unique (hr.tendsto y) (hx' y).snd_nhds
    obtain rfl : vr = fun y => imQ (v₁ y) := funext fun y => tendsto_nhds_unique (hvr.tendsto y)
      ((imQCLM.continuous.tendsto _).comp (hx' y).fst_nhds)
    have hxr := hr.contMDiff (he := he) hσ.contMDiff
    have hvr' := hvr.contMDiff (he := he) (hv.clm he imQCLM).contMDiff
    exact ⟨_, .inr (.inr rfl), hvr.tendsto_of_tendsto hvr'.continuous ht hyF,
      hr.tendsto_of_tendsto hxr.continuous ht hyF,
      (hr.tendsto_normalVector (he := he) hσ.contMDiff hxr ht hyF hwF).norm⟩

end SeibergWitten.VortexSurface
