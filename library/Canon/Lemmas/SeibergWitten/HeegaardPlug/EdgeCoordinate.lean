/-
An edge of a holomorphic disc in the coordinates of a collar.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.StripTuples
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.ChartDerivative
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeDecay
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeLift
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideForm

/-!
# An edge of a holomorphic disc in a collar

Near one of its edges let a holomorphic disc have a holomorphic map to a surface that takes the edge
to a curve. In the coordinates of a collar of this curve this map is smooth up to the edge,
converges exponentially at the ends, and satisfies the equation of Cauchy and Riemann for the
complex structure of the collar. We continue it across the edge.

## Main results

* `SeibergWitten.HeegaardPlug.IsSqueeze.fderiv_apply`: the equation.
* `SeibergWitten.HeegaardPlug.exists_isEdge_of_mapsTo`: the edge of the disc.
-/

open Complex Filter FloerAnalysis Function HeegaardFloer Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Weaker bounds on a smaller strip. -/
theorem IsEdge.mono {σ κ ℓ : ℝ} {C : ℕ → ℝ} {ν : ℂ × ℝ → ℂ} {f : ℝ × ℝ → ℂ}
    (h : IsEdge σ κ ℓ C ν f) {κ' ℓ' : ℝ} {C' : ℕ → ℝ} (hκ : κ' ≤ κ) (hℓ : ℓ' ≤ ℓ)
    (hC : ∀ n, |C n| ≤ C' n) : IsEdge σ κ' ℓ' C' ν f :=
  have h1 : Ioo (-ℓ') ℓ' ⊆ Ioo (-ℓ) ℓ := Ioo_subset_Ioo (neg_le_neg hℓ) hℓ
  { contDiffOn := h.contDiffOn.mono (prod_mono_right h1)
    im_eq_zero := h.im_eq_zero
    fderiv_apply s r hr := h.fderiv_apply s r ⟨hr.1, hr.2.trans_le hℓ⟩
    norm_le s r hr := (h.norm_le s r (h1 hr)).trans ((le_abs_self _).trans (hC 0))
    norm_iteratedFDeriv_le n s r hr := by
      refine (h.norm_iteratedFDeriv_le n s r (h1 hr)).trans ?_
      have h2 := (le_abs_self _).trans (hC (n + 1))
      have h3 := (abs_nonneg _).trans (hC (n + 1))
      gcongr }

/-- A linear map that takes `ν` to the quarter turn of the value at `1` takes all quarter turns to
quarter turns. -/
private theorem map_quarterTurn {L : ℂ →ₗ[ℝ] ℂ} {ν : ℂ} (hν : 0 < ν.im) (h : L ν = I * L 1)
    (a : ℂ) : L (quarterTurn ν a) = I * L a := by
  have h1 (z : ℂ) : L z = z.re • L 1 + z.im • L I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  have h2 : quarterTurn ν a = a.re • ν - (a.im / ν.im) • (ν.re • ν + 1) := by
    simp [quarterTurn, mul_add]
  have h3 : (ν.im : ℂ) ≠ 0 := ofReal_ne_zero.2 hν.ne'
  rw [h2, map_sub, map_smul, map_smul, map_add, map_smul, h1 a, h]
  rw [h1 ν] at h
  simp only [real_smul] at h ⊢
  push_cast
  field_simp
  linear_combination (-(a.im : ℂ) * I) * h - (a.im : ℂ) * L 1 * I_sq

variable {X S : Type*} [TopologicalSpace X] {d : ℕ} [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X} {x y : X} {u : C(closedBall (0 : ℂ) 1, X)}
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {C : Set S} {w δ σ : ℝ} {P : ℂ → S}
  {ν : ℂ × ℝ → ℂ}

/-- Continuous coordinates of a smooth map are smooth. -/
theorem IsCollar.contDiffOn_of_comp_eq (hP : IsCollar C w δ P) {f : ℝ × ℝ → ℂ} {D : Set (ℝ × ℝ)}
    {g : ℝ × ℝ → S} (hf : ContinuousOn f D) (hfδ : ∀ x ∈ D, |(f x).im| < δ)
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ g D) (hfg : ∀ x ∈ D, P (f x) = g x) :
    ContDiffOn ℝ ∞ f D := by
  intro x hx
  obtain ⟨φ, U, V, hU, hV, h1, h2, h3, h4⟩ := hP.exists_leftInvOn (hfδ x hx)
  have h5 : ∀ᶠ y in 𝓝[D] x, f y = φ (g y) := by
    filter_upwards [hf x hx (hU.mem_nhds h1), self_mem_nhdsWithin] with y hy hyD
    rw [← hfg y hyD, h3 hy]
  have h6 : g x ∈ V := hfg x hx ▸ h2 h1
  exact ((h4.contMDiffAt (hV.mem_nhds h6)).comp_contMDiffWithinAt x (hg x hx)).contDiffWithinAt
    |>.congr_of_eventuallyEq_of_mem h5 hx

/-- The coordinates of a holomorphic map of the strip are holomorphic for the complex structure of
the collar. -/
theorem IsSqueeze.fderiv_apply (hν : IsSqueeze w δ P ν) (hP : IsCollar C w δ P) {Q : ℂ → S}
    {f : ℝ × ℝ → ℂ} {s r : ℝ} (hQ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω Q ⟨1 / 2 + σ * (1 / 2 - r), s⟩)
    (hf : DifferentiableAt ℝ f (s, r)) (hfδ : |(f (s, r)).im| < δ)
    (hfQ : ∀ᶠ x in 𝓝 (s, r), P (f x) = Q ⟨1 / 2 + σ * (1 / 2 - x.2), x.1⟩) :
    fderiv ℝ f (s, r) (0, 1) =
      σ * quarterTurn (ν (f (s, r), 0)) (fderiv ℝ f (s, r) (1, 0)) := by
  let β (x : ℝ × ℝ) : ℂ := ⟨1 / 2 + σ * (1 / 2 - x.2), x.1⟩
  let β' : ℝ × ℝ →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight I -
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (σ : ℂ)
  have h1 : HasFDerivAt β β' (s, r) := by
    refine (β'.hasFDerivAt.const_add (1 / 2 + σ / 2 : ℂ)).congr_of_eventuallyEq (.of_forall ?_)
    intro x
    simp only [β, β', mk_eq_add_mul_I]
    simp
    ring
  let D : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) Q (β (s, r))
  have h5 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q (β (s, r)) (D.restrictScalars ℝ) :=
    FurtherProofs.ContactClass.Stein.hasMFDerivAt_restrictScalars
      (hQ.mdifferentiableAt (by simp)).hasMFDerivAt
  let L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P (f (s, r))
  have h6 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (P ∘ f) (s, r) (L ∘L fderiv ℝ f (s, r)) :=
    ((hP.isLocalDiffeomorphAt hfδ).mdifferentiableAt (by simp)).hasMFDerivAt.comp _
      hf.hasFDerivAt.hasMFDerivAt
  have h7 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (P ∘ f) (s, r) (D.restrictScalars ℝ ∘L β') :=
    (h5.comp (s, r) h1.hasMFDerivAt).congr_of_eventuallyEq hfQ
  have h8 (v : ℝ × ℝ) : L (fderiv ℝ f (s, r) v) = D (β' v) :=
    congrArg (fun A : ℝ × ℝ →L[ℝ] ℂ => A v) (hasMFDerivAt_unique h6 h7)
  have h9 : Injective L := hP.injective_mfderiv _ hfδ
  have h10 := map_quarterTurn (L := L.toLinearMap) (hν.im_pos (f (s, r)) 0 hfδ)
    (hν.mfderiv_apply _ 0 hfδ (by norm_num)) (fderiv ℝ f (s, r) (1, 0))
  apply h9
  rw [← real_smul, map_smul]
  refine (h8 _).trans (Eq.trans ?_ (congrArg (σ • ·) h10.symm))
  change _ = σ • (I * L (fderiv ℝ f (s, r) (1, 0)))
  rw [h8]
  have h11 (z : ℂ) : D z = z * D 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [h11, h11 (β' _)]
  have h12 : β' (0, 1) = -σ := by simp [β']
  have h13 : β' (1, 0) = I := by simp [β']
  rw [h12, h13, real_smul]
  linear_combination (-(σ : ℂ) * D 1) * I_sq

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- **The edge of a holomorphic disc** in the collar of a curve `C`. Near the edge the disc is in a
set `N` with a holomorphic map `q` to the collar, which takes the edge to `C`. -/
theorem exists_isEdge_of_mapsTo (hP : IsCollar C w δ P) (hν : IsSqueeze w δ P ν) (hw : 0 < w)
    (hδ : 0 < δ) (hσ : σ = 1 ∨ σ = -1) (hu : IsWhitneyDisk Tα Tβ x y u)
    (hJ : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexStructurePath X) u)
    (hs : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (he : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) {N : Set X} (hN : IsOpen N) {q : X → S}
    (hq : ∀ p ∈ N, ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω q p)
    (hqP : MapsTo q N (P '' {z | |z.im| < δ})) (hx : x ∈ N) (hy : y ∈ N) {x' : ℝ}
    (hx' : P x' = q x) {ℓ : ℝ} (hℓ : ℓ ∈ Ioc (0 : ℝ) 1)
    (hℓN : ∀ s, ∀ r ∈ Icc 0 ℓ, stripForm u (1 / 2 + σ * (1 / 2 - r), s) ∈ N)
    (hC : ∀ s, q (stripForm u (1 / 2 + σ * (1 / 2 - 0), s)) ∈ C) :
    ∃ (f : ℝ × ℝ → ℂ) (y' : ℝ), Tendsto (fun s => f (s, 0)) atBot (𝓝 (x' : ℂ)) ∧
      Tendsto (fun s => f (s, 0)) atTop (𝓝 (y' : ℂ)) ∧ P y' = q y ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (∀ᶠ K in atTop, IsEdge σ ε ε K ν f) ∧ (∀ s, ∀ r ∈ Ioo (-ε) ε, |(f (s, r)).im| < δ) ∧
          ∀ s, ∀ r ∈ Icc 0 ε, P (f (s, r)) = q (stripForm u (1 / 2 + σ * (1 / 2 - r), s)) := by
  have hq' : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ q N := fun p hp =>
    (show ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ q p from
      ⟨(hq p hp).1, ((hq p hp).2.restrict_scalars ℝ).of_le le_top⟩).contMDiffWithinAt
  obtain ⟨f, c, hf, h1, h2, h3, h4, h5⟩ := hP.exists_edge_lift hw.ne' hu hσ hq'.continuousOn hqP hx
    hy hℓ hℓN (z := x') (by simpa using hδ) hx'
  have h6 : ContDiffOn ℝ ∞ f (univ ×ˢ Icc 0 ℓ) := by
    refine hP.contDiffOn_of_comp_eq hf.continuousOn (fun x hx => (h1 x.1 x.2 hx.2).1)
      (hq'.comp ((TR.contMDiffOn_stripForm_of_smooth hs).comp (ContDiff.contMDiff
        (f := fun x : ℝ × ℝ => (1 / 2 + σ * (1 / 2 - x.2), x.1)) (by fun_prop)).contMDiffOn
          fun x hx => ⟨?_, trivial⟩) fun x hx => hℓN x.1 x.2 hx.2) fun x hx => (h1 x.1 x.2 hx.2).2
    obtain ⟨-, h7, h8⟩ := hx
    have h9 := hℓ.2
    rcases hσ with rfl | rfl <;> constructor <;> simp only <;> linarith
  have h7 {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) {l : Filter ℝ} {z : X} {c : ℂ} (hz : z ∈ N)
      (hl : ∀ p : ℝ → Prop, (∀ᶠ s in l, p s) → ∃ T, ∀ s, T ≤ τ * s → p s)
      (h7 : ConvergesExponentially 𝓘(ℝ, Fin d → ℂ) (fun p => stripForm u (p.1, τ * p.2)) z)
      (h8 : Tendsto f (l ×ˢ 𝓟 (Icc 0 ℓ)) (𝓝 c)) (hc : |c.im| < δ) (h9 : P c = q z) :
      ∃ κ₀ R, 0 < κ₀ ∧ ∀ κ ≤ κ₀, ∀ n, ∃ C, ∀ s, R ≤ τ * s → ∀ r ∈ Icc 0 ℓ,
        ‖iteratedFDerivWithin ℝ n (fun x => f x - c) (univ ×ˢ Icc 0 ℓ) (s, r)‖ ≤
          C * Real.exp (-κ * |s|) := by
    obtain ⟨φ, U, V, hU, hV, h10, h11, h12, h13⟩ := hP.exists_leftInvOn hc
    obtain ⟨T, hT⟩ := hl _ (eventually_prod_principal_iff.1 (h8.eventually (hU.mem_nhds h10)))
    have h14 := exists_norm_iteratedFDerivWithin_le hσ hτ h7
      (hq'.continuousOn.isOpen_inter_preimage hN hV) (z := z)
        ⟨hz, by rw [mem_preimage, ← h9]; exact h11 h10⟩
      (G := φ ∘ q) (h13.comp (hq'.mono inter_subset_left) fun p hp => hp.2) hℓ h6 (T := T)
      fun s hs r hr => by
        rw [Function.comp_apply, ← (h1 s r hr).2]
        exact (h12 (hT s hs r hr)).symm
    rwa [Function.comp_apply, ← h9, h12 h10] at h14
  obtain ⟨κ₀, R₀, hκ₀, h8⟩ := h7 (.inr rfl) hx (fun p hp => by
    obtain ⟨T, hT⟩ := eventually_atBot.1 hp
    exact ⟨-T, fun s hs => hT s (by linarith)⟩) (by simpa using he.1) h2 (by simpa using hδ) hx'
  obtain ⟨κ₁, R₁, hκ₁, h9⟩ := h7 (.inl rfl) hy (fun p hp => by
    obtain ⟨T, hT⟩ := eventually_atTop.1 hp
    exact ⟨T, fun s hs => hT s (by linarith)⟩) (by simpa using he.2) h3 h4 h5
  obtain ⟨g, K, ε, hε, hg, h10, h11, h12⟩ := exists_contDiff_eq_of_decay (κ := min κ₀ κ₁)
    (R := max R₀ R₁) (c₀ := x') (c₁ := c) (lt_min hκ₀ hκ₁) hℓ.1 h6 (fun n => by
      obtain ⟨K, hK⟩ := h8 _ (min_le_left _ _) n
      exact ⟨K, fun s hs => hK s (by linarith [le_max_left R₀ R₁])⟩) fun n => by
        obtain ⟨K, hK⟩ := h9 _ (min_le_right _ _) n
        exact ⟨K, fun s hs => hK s (by linarith [le_max_right R₀ R₁])⟩
  have hκ : 0 < min κ₀ κ₁ := lt_min hκ₀ hκ₁
  generalize min κ₀ κ₁ = κ at hκ h12
  have h13 (s : ℝ) : (f (s, 0)).im = 0 := by
    obtain ⟨h13, h14⟩ := h1 s 0 ⟨le_rfl, hℓ.1.le⟩
    exact (hP.mem_iff _ h13).1 (h14 ▸ hC s)
  have h14 (s : ℝ) : g (s, 0) = f (s, 0) := h10 s 0 ⟨le_rfl, hε.1.le⟩
  have hK (x : ℝ × ℝ) : 0 ≤ K 1 ∧ ‖fderiv ℝ g x‖ ≤ K 1 := by
    have h15 := h12 0 x.1 x.2
    rw [zero_add, norm_iteratedFDeriv_one] at h15
    have h16 := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h15) (Real.exp_pos _)
    refine ⟨h16, h15.trans (mul_le_of_le_one_right h16 (Real.exp_le_one_iff.2 ?_))⟩
    nlinarith [abs_nonneg x.1]
  have h15 (s r : ℝ) : |(g (s, r)).im| ≤ K 1 * |r| := by
    have h15 := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun x _ => hg.differentiable (by simp) x) (fun x _ => (hK x).2) (mem_univ (s, 0))
      (mem_univ (s, r))
    have h16 : (g (s, r) - g (s, 0)).im = (g (s, r)).im := by rw [sub_im, h14, h13, sub_zero]
    rw [← h16]
    refine (abs_im_le_norm _).trans (h15.trans_eq ?_)
    simp [Prod.norm_def]
  have h16 {l : Filter ℝ} {c : ℂ} (hl : Tendsto f (l ×ˢ 𝓟 (Icc 0 ℓ)) (𝓝 c)) :
      Tendsto (fun s => g (s, 0)) l (𝓝 c) := by
    simp only [h14]
    exact hl.comp (tendsto_id.prodMk (tendsto_principal.2 (.of_forall fun _ => ⟨le_rfl, hℓ.1.le⟩)))
  have h17 : c.im = 0 := by
    have h17 := (continuous_im.tendsto c).comp (h16 h3)
    simp only [Function.comp_def, h14, h13] at h17
    exact (tendsto_nhds_unique tendsto_const_nhds h17).symm
  have h18 : (c.re : ℂ) = c := by
    apply Complex.ext <;> simp [h17]
  set ε' := min ε (δ / (K 1 + 1))
  have hK1 := (hK 0).1
  have hε' : 0 < ε' := lt_min hε.1 (by positivity)
  have h19 (s r : ℝ) (hr : |r| < ε') : |(g (s, r)).im| < δ := by
    have h19 := hr.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h19
    nlinarith [h15 s r, abs_nonneg r]
  have h20 (s r : ℝ) (hr : r ∈ Icc 0 ε) :
      P (g (s, r)) = q (stripForm u (1 / 2 + σ * (1 / 2 - r), s)) := by
    rw [h10 s r hr]
    exact (h1 s r ⟨hr.1, hr.2.trans hε.2⟩).2
  have h21 (s r : ℝ) (hr : r ∈ Ioo 0 ε') : fderiv ℝ g (s, r) (0, 1) =
      σ * quarterTurn (ν (g (s, r), 0)) (fderiv ℝ g (s, r) (1, 0)) := by
    have hrε : r < ε := hr.2.trans_le (min_le_left _ _)
    have hr1 : r < 1 := hrε.trans_le (hε.2.trans hℓ.2)
    refine hν.fderiv_apply hP (Q := fun ζ => q (stripForm u (ζ.re, ζ.im)))
      ((hq _ (hℓN s r ⟨hr.1.le, hrε.le.trans hε.2⟩)).comp ⟨1 / 2 + σ * (1 / 2 - r), s⟩
        (GenericCurves.contMDiffAt_stripForm hJ (show _ ∈ Ioo _ _ from ?_)))
      (hg.differentiable (by simp) _) (h19 s r (by rw [abs_of_pos hr.1]; exact hr.2)) ?_
    · rcases hσ with rfl | rfl <;> constructor <;> simp only <;> linarith [hr.1]
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hr.1 hrε)] with x hx
    exact h20 x.1 x.2 (Ioo_subset_Icc_self hx)
  have h29 : IsEdge σ κ ε' K ν g :=
    { contDiffOn := hg.contDiffOn
      im_eq_zero s := by rw [h14, h13]
      fderiv_apply s r hr := by
        rcases hr.1.lt_or_eq with h0 | rfl
        · exact h21 s r ⟨h0, hr.2⟩
        have h22 : |(g (s, 0)).im| < δ := h19 s 0 (by simpa using hε')
        have h23 : ContinuousAt (fun r => ν (g (s, r), 0)) 0 := by
          have h23 : ContinuousAt ν (g (s, 0), 0) := hν.contDiffOn.continuousOn.continuousAt
            (((isOpen_lt (by fun_prop) continuous_const).prod isOpen_univ).mem_nhds ⟨h22, trivial⟩)
          exact h23.comp (f := fun r => (g (s, r), (0 : ℝ)))
            ((hg.continuous.comp (by fun_prop)).prodMk continuous_const).continuousAt
        have h24 (v : ℝ × ℝ) : Continuous fun r => fderiv ℝ g (s, r) v :=
          ((hg.continuous_fderiv (by simp)).comp
            (by fun_prop : Continuous fun r : ℝ => (s, r))).clm_apply continuous_const
        have h25 : ContinuousAt (fun r => σ * quarterTurn (ν (g (s, r), 0))
            (fderiv ℝ g (s, r) (1, 0))) 0 := by
          have h25 : ((ν (g (s, 0), 0)).im : ℂ) ≠ 0 := ofReal_ne_zero.2 (hν.im_pos _ _ h22).ne'
          have h26 := (h24 (1, 0)).continuousAt (x := 0)
          have h27 {φ : ℝ → ℂ} (hφ : ContinuousAt φ 0) : ContinuousAt (fun r => ((φ r).re : ℂ)) 0 :=
            (continuous_ofReal.comp continuous_re).continuousAt.comp hφ
          have h28 {φ : ℝ → ℂ} (hφ : ContinuousAt φ 0) : ContinuousAt (fun r => ((φ r).im : ℂ)) 0 :=
            (continuous_ofReal.comp continuous_im).continuousAt.comp hφ
          exact continuousAt_const.mul (((h27 h26).mul h23).sub (((h28 h26).div (h28 h23) h25).mul
            (((h27 h23).mul h23).add continuousAt_const)))
        refine tendsto_nhds_unique (((h24 (0, 1)).tendsto 0).mono_left nhdsWithin_le_nhds)
          ((h25.tendsto.mono_left nhdsWithin_le_nhds).congr' (f₁ := _) ?_) (l := 𝓝[>] 0)
        filter_upwards [Ioo_mem_nhdsGT hε'] with r hr
        exact (h21 s r hr).symm
      norm_le s r _ := h11 _
      norm_iteratedFDeriv_le n s r _ := h12 n s r }
  refine ⟨g, c.re, h16 h2, by rw [h18]; exact h16 h3, by rw [h18]; exact h5, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (lt_min hκ hε')] with t ht
  have h30 : t ≤ ε' := ht.2.trans (min_le_right _ _)
  exact ⟨(eventually_ge_atTop fun n => |K n|).mono fun _ =>
      h29.mono (ht.2.trans (min_le_left _ _)) h30,
    fun s r hr => h19 s r ((abs_lt.2 hr).trans_le h30),
    fun s r hr => h20 s r ⟨hr.1, hr.2.trans (h30.trans (min_le_left _ _))⟩⟩

end SeibergWitten.HeegaardPlug
