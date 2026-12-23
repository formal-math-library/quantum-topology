/-
Sections with zeros along a surface exist.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.CurrentSurface
import Canon.Lemmas.SeibergWitten.VortexEnd.EarlySurface
import Canon.Lemmas.SeibergWitten.VortexEnd.LateSurface
import Canon.Lemmas.SeibergWitten.VortexEnd.StaticSurface
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingSection

/-!
# The section of a surface

At early times a surface in `ℝ × Y` tends to the zeros of a section that does not move. At late
times it has several sheets near closed orbits, which are given by polynomials. Then there is a
section whose zeros are the surface. It comes to rest at both ends.

## Main result

* `SeibergWitten.VortexEnd.exists_isSurfaceSection`
-/

open Complex Filter SeibergWitten.VortexLine SeibergWitten.VortexSurface Set Topology
open scoped ComplexConjugate ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ}

/-- The limit of a field that comes to rest is smooth. -/
private theorem contMDiff_limit (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hv : IsSteady e v) {v₀ : Y → Fin 3 → ℝ}
    (hv₀ : ∀ y, Tendsto (fun t => v t y) atBot (𝓝 (v₀ y))) :
    ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v₀ := by
  obtain ⟨x, -, hx, -⟩ := (hv.clm he imQCLM).exists_hasEnd he
  obtain rfl : x = fun y => imQCLM (v₀ y) := funext fun y => tendsto_nhds_unique (hx.tendsto y)
    (((imQCLM.continuous.tendsto _).comp (hv₀ y)).comp tendsto_neg_atTop_atBot)
  exact (imVecCLM.contDiff.comp_contMDiff (hx.contMDiff (he := he) (imQCLM.contDiff.comp_contMDiff
    (hv.contMDiff.comp (contMDiff_fst.neg.prodMk contMDiff_snd))))).congr fun y =>
      (imVec_imQ _).symm

omit [CompactSpace Y] in
/-- In tubes about closed orbits a function without zeros becomes a phase that turns along the
orbits, after multiplication by an exponential. -/
private theorem exists_exp_eq_phase {ι : Type*} [Finite ι] {T : ι → LinearTube e}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    {g : Y → ℂ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g) (hg0 : ∀ y, g y ≠ 0) :
    ∃ (h : Y → ℂ) (d : ι → ℤ), ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ h ∧
      (∀ y, (∀ i, y ∉ (T i).image (T i).radius) → h y = 0) ∧ ∀ i p, ‖p.2‖ < (T i).radius / 2 →
        g (T i p) * exp (h (T i p)) = exp (2 * Real.pi * I * d i * p.1 / (T i).period) := by
  cases nonempty_fintype ι
  have hr (i : ι) := (T i).radius_pos
  have hgs (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < (T i).radius) : ContDiffAt ℝ ∞ ((T i).pull g) p :=
    (contMDiffAt_iff_contDiffAt.1 (hg.contMDiffAt.comp p
      (LinearTube.contMDiffAt hp))).congr_of_eventuallyEq ((LinearTube.eventually_lt hp).mono
        fun q hq => (T i).pull_apply hq)
  have key (i : ι) := exists_log_tube (g := (T i).pull g) (T i).period_pos (hr i)
    (fun p hp => (hgs i p hp).continuousAt.continuousWithinAt)
    (fun p hp => (T i).pull_apply (f := g) hp ▸ hg0 _) (fun t z => (T i).pull_add_period _ _ _)
    fun p hp => (hgs i p hp.2).contDiffWithinAt
  choose d G hG hGl hG0 hGd hGs using key
  have hG' (i : ι) : ContDiff ℝ ∞ (G i) := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : ‖p.2‖ < (T i).radius
    · have h1 := (hGs i).contDiffAt (LinearTube.eventually_lt hp)
      have h2 : (T i).pull g p ≠ 0 := (T i).pull_apply (f := g) hp ▸ hg0 _
      refine Lasagna.contDiffAt_of_exp_eq (hG i).continuousAt ((hgs i p hp).mul
        (h1.inv (mul_ne_zero h2 (exp_ne_zero _)))) ?_
      filter_upwards [LinearTube.eventually_lt hp] with q hq
      have h3 : (T i).pull g q ≠ 0 := (T i).pull_apply (f := g) hq ▸ hg0 _
      rw [Pi.inv_apply, mul_inv, mul_inv_cancel_left₀ h3, exp_neg, inv_inv]
    · refine contDiffAt_const.congr_of_eventuallyEq (f₁ := G i) (f := fun _ => 0) ?_
      filter_upwards [continuous_snd.norm.continuousAt.eventually_const_lt
        (show 3 * (T i).radius / 4 < ‖p.2‖ by linarith [hr i])] with q hq using hG0 i q hq.le
  refine ⟨fun y => ∑ i, (T i).extend (fun p => -G i p) y, d, contMDiff_finsetSum fun i _ =>
    (T i).contMDiff_extend he (hG' i).neg (fun t z => by rw [hGl])
      (show 3 * (T i).radius / 4 < (T i).radius by linarith [hr i])
      fun p hp => by rw [hG0 i p hp, neg_zero], fun y hy => Finset.sum_eq_zero fun i _ =>
        (T i).extend_eq_zero (hy i), fun i p hp => ?_⟩
  have hp' := hp.trans (half_lt_self (hr i))
  dsimp only
  rw [sum_extend_apply hd (F := fun i p => -G i p) (fun t z => by rw [hGl]) hp', ← hGd i p hp,
    (T i).pull_apply hp']

/-- **Multiples** of a section that comes to rest come to rest, and their zeros stay transverse. -/
private theorem isSteady_spinorSMul {σ : ℝ → Y → ℍ[ℝ]} {g : Y → ℂ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hσ : IsSteady e σ)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g) {m : ℝ} (hm : 0 < m) (hgm : ∀ y, m ≤ ‖g y‖) {A : Set (ℝ × Y)}
    (h : ∃ c > 0, ∀ p ∈ A, ‖σ p.1 p.2‖ < c → ∀ w : ℍ[ℝ],
      imQ (v p.1 p.2) * w = w * imQ (direction he u p.2) →
        c * ‖w‖ ≤ ‖normalVector e σ p.1 p.2 w‖) :
    IsSteady e (fun t y => spinorSMul (direction he u y) (g y) (σ t y)) ∧
      ∃ c > 0, ∀ p ∈ A, ‖spinorSMul (direction he u p.2) (g p.2) (σ p.1 p.2)‖ < c → ∀ w : ℍ[ℝ],
        imQ (v p.1 p.2) * w = w * imQ (direction he u p.2) → c * ‖w‖ ≤
          ‖normalVector e (fun t y => spinorSMul (direction he u y) (g y) (σ t y)) p.1 p.2 w‖ := by
  set S : Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun y =>
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (spinorSMul (direction he u y) (g y) 1)
  have hS : IsSteady e fun _ => S := .const he <|
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.contDiff.comp_contMDiff
      (contDiff_spinorSMul.comp_contMDiff (hn.prodMk_space (hg.prodMk_space contMDiff_const)))
  have hSσ (y : Y) (a : ℍ[ℝ]) : spinorSMul (direction he u y) (g y) a = S y a := by
    simp only [S, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', spinorSMul,
      one_mul]
  simp only [hSσ]
  refine ⟨hS.apply he hσ, exists_le_normalVector_apply hσ hS hm (fun p _ => ⟨?_, fun w hw =>
    ⟨spinorSMul (direction he u p.2) (conj (g p.2)) w, imQ_mul_spinorSMul hw _, ?_,
      fun x => ?_⟩⟩) h⟩
  · rw [← hSσ, Cylinder.norm_spinorSMul_eq (VortexSurface.sum_sq_direction hn1 p.2)]
    exact mul_le_mul_of_nonneg_right (hgm _) (norm_nonneg _)
  · rw [Cylinder.norm_spinorSMul_eq (VortexSurface.sum_sq_direction hn1 p.2), RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_right (hgm _) (norm_nonneg _)
  · rw [← hSσ, SpinorFlow.spinorSMul_eq_sub, SpinorFlow.spinorSMul_eq_sub,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, LargeField.inner_mul_imQ, conj_re, conj_im]
    ring

/-- Paths that are given at both ends by paths that come to rest come to rest. -/
private theorem isSteady_of_eq (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {σ σ₁ σ₂ : ℝ → Y → ℍ[ℝ]} (h₁ : IsSteady e σ₁) (h₂ : IsSteady e σ₂)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2) {R : ℝ}
    (h : ∀ t ≤ -R, σ t = σ₁ t) (h' : ∀ t ≥ R, σ t = σ₂ t) : IsSteady e σ := by
  obtain ⟨θ, hθ', hθ01, hθ, hθ0, hθ1⟩ := exists_timeStep (one_ne_zero (α := ℝ)) (a := -1) (b := 1)
    (by norm_num)
  replace hθ : IsSteady e fun t _ => θ t := isSteady_time hθ' (C := 1) (fun t =>
    (Real.norm_of_nonneg (hθ01 _).1).trans_le (hθ01 _).2) hθ
  refine IsSteady.of_eventuallyEq (A := max R 1) he (h₁.add he (hθ.smul he (h₂.sub he h₁))) hσ
    fun p hp => .inl ?_
  rcases lt_abs.1 hp with hp | hp
  · filter_upwards [continuousAt_fst.eventually_const_lt hp] with q hq
    rw [hθ1 _ (by linarith [le_max_right R 1]), h' _ (by linarith [le_max_left R 1])]
    simp
  · filter_upwards [continuousAt_fst.eventually_lt_const (show p.1 < -max R 1 by linarith)]
      with q hq
    rw [hθ0 _ (by linarith [le_max_right R 1]), h _ (by linarith [le_max_left R 1])]
    simp

variable
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv : IsSteady e v)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) {ι : Type*} [Finite ι] {T : ι → LinearTube e}
  (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
  (hT : ∀ i t p, ‖p.2‖ < (T i).radius →
    v t (T i p) = ![1, 0, 0] ∧ direction he u (T i p) = ![-1, 0, 0])
  {k m : ι → ℕ} {V₀ V : Set Y} (hV₀ : IsClosed V₀) (hV : IsOpen V) (hV₀V : V₀ ⊆ V)
  (hVT : ∀ i, Disjoint V ((T i).image (T i).radius)) (hVv : ∀ t, ∀ y ∈ V, v t y = v 0 y)
  {S : Set (ℝ × Y)} (hS : ∀ p : ℝ × Y, p.2 ∉ V₀ → ∃ τ, IsMovingSectionAt he u T k S v τ p)
  {c : (i : ι) → Fin (m i) → ℝ × ℝ → ℂ} (hc : IsPolynomialEnd he u (fun _ => ![1, 0, 0]) T k
    (S ∩ {p | ∃ i, p.2 ∈ (T i).image (T i).radius}) 1 c)
  (hφ : ∀ O ∈ 𝓝ˢ (diagonal Y), ∀ δ > 0, ∀ᶠ b in atTop, ∃ φ : ℝ → Y → Y, IsSmallMotion e δ φ ∧
    (∀ t, Function.Bijective (φ t)) ∧ (∀ t y, (y, φ t y) ∈ O) ∧ (∀ t, ∀ y ∈ V, φ t y = y) ∧
    (∀ t i, ∀ y ∈ (T i).image (T i).radius, φ t y = y) ∧ ∀ t ≥ b, ∀ y ∉ V₀,
      (∀ i, y ∉ (T i).image ((T i).radius / 2)) → ((t, y) ∈ S ↔ (b, φ t y) ∈ S))

include hn hn1 hv hv1 hd hT hV₀ hV hV₀V hVT hVv hS hc hφ

/-- **The section of a surface exists**, if there is one for the early end. -/
theorem exists_isSurfaceSection (hk : ∀ p ∈ S, ∀ i t, k i ≠ 0 → p.2 ≠ T i (t, 0)) {ν : ι → ℝ}
    (hν : ∀ i, 1 < k i ∨ 1 < m i → ∀ t, (T i).rotation t = ν i ∧ (T i).shear t = 0) {S₁ : ℝ}
    {a : (i : ι) → Fin (m i) → ℂ → ℂ} (ha : ∀ i, 1 < m i → HasSheets (T i) (ν i) 1 S₁ (c i) (a i))
    (hST : ∀ᶠ t in atBot, ∀ i, ∀ y ∈ (T i).image (T i).radius, (t, y) ∉ S) {Z : Set Y}
    (hZT : ∀ i, ∀ y ∈ (T i).image (T i).radius, y ∉ Z)
    (hψ : ∀ O ∈ 𝓝ˢ (diagonal Y), ∀ δ > 0, ∀ᶠ b in atBot, ∃ φ : ℝ → Y → Y, IsSmallMotion e δ φ ∧
      (∀ t, Function.Bijective (φ t)) ∧ (∀ t y, (y, φ t y) ∈ O) ∧ (∀ t, ∀ y ∈ V, φ t y = y) ∧
      (∀ t i, ∀ y ∈ (T i).image (T i).radius, φ t y = y) ∧ ∀ t ≤ b, ∀ y ∉ V₀,
        (∀ i, y ∉ (T i).image ((T i).radius / 2)) → ((t, y) ∈ S ↔ φ t y ∈ Z))
    (hSV : ∀ t, ∀ y ∈ V \ V₀, (t, y) ∈ S ↔ y ∈ Z) {v₀ : Y → Fin 3 → ℝ}
    (hv₀ : ∀ y, Tendsto (fun t => v t y) atBot (𝓝 (v₀ y))) {x : Y → ℍ[ℝ]}
    (hx : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x)
    (hxv : ∀ y, imQ (v₀ y) * x y = x y * imQ (direction he u y))
    (hxZ : ∀ y ∉ V₀, IsSectionAt he u v₀ T k (univ ×ˢ Z) (fun _ => x) (0, y)) {d : ι → ℤ}
    (hxT : ∀ i p, ‖p.2‖ < (T i).radius →
      x (T i p) = orbitSpinor (exp (2 * Real.pi * I * d i * p.1 / (T i).period) * p.2 ^ k i))
    (hx0 : ∀ y ∈ V₀, x y = 0 → ∀ w : ℍ[ℝ], imQ (v₀ y) * w = w * imQ (direction he u y) →
      normalVector e (fun _ => x) 0 y w = 0 → w = 0) :
    ∃ σ : ℝ → Y → ℍ[ℝ], IsSurfaceSection he u v T k k m ν V₀ S (fun _ _ _ => 0) a σ ∧
      ∀ y ∈ V₀, ∀ᶠ z in 𝓝 y, ∀ t, σ t z = x z := by
  have hvV (t : ℝ) {y : Y} (hy : y ∈ V) : v t y = v₀ y :=
    tendsto_nhds_unique (by simp only [hVv _ y hy, tendsto_const_nhds]) (hv₀ y)
  -- the static section
  have hv₀1 (y : Y) : v₀ y ⬝ᵥ v₀ y = 1 :=
    tendsto_nhds_unique (((by fun_prop : Continuous fun a : Fin 3 → ℝ => a ⬝ᵥ a).tendsto _).comp
      (hv₀ y)) (by simp only [Function.comp_def, hv1, tendsto_const_nhds])
  have hx' := isSurfaceSection_const hn (contMDiff_limit he hv hv₀) hv₀1 hx hxv hxZ hx0
    (fun y hy i t _ h => hZT i y ⟨(t, 0), by simpa using (T i).radius_pos, h.symm⟩ hy)
    (fun i => ⟨d i, hxT i⟩) (ν := ν) fun i hi => hν i (.inl hi)
  obtain ⟨a₁, σ₁, hσ₁, h₁x, h₁T, h₁S, ⟨C₁, hC₁⟩, c₁, hc₁, h₁c⟩ := exists_earlySection hn hn1 hv hv1
    hT hV₀ hV hV₀V hVv hS hx' hST hZT hψ hSV hv₀
  -- the given section has the zeros `S` in `V`
  have hxS (p : ℝ × Y) (hp : p.2 ∈ V \ V₀) : IsMovingSectionAt he u T k S v (fun _ => x) p := by
    refine (hx'.isMovingSectionAt p hp.2).congr_field ?_
    filter_upwards [continuousAt_snd.eventually_mem ((hV.sdiff hV₀).mem_nhds hp)] with q hq
      using ⟨hvV _ hq.1, (hSV _ _ hq).trans (by simp)⟩
  have hcongr {σ σ' : ℝ → Y → ℍ[ℝ]} {t : ℝ} {y : Y}
      (h : ∀ᶠ q : ℝ × Y in 𝓝 (t, y), σ q.1 q.2 = σ' q.1 q.2) (w : ℍ[ℝ]) :
      normalVector e σ t y w = normalVector e σ' t y w := by
    rw [normalVector, pathDeriv_congr h, normalVector]
  have hx0' (y : Y) (hy : y ∈ V) : ∃ᶠ z in 𝓝 y, x z ≠ 0 := fun h => by
    have h' : ∀ᶠ q : ℝ × Y in 𝓝 (0, y), x q.2 = 0 := by
      filter_upwards [continuousAt_snd.eventually h] with q hq using not_not.1 hq
    by_cases hy' : y ∈ V₀
    · obtain ⟨w, hw1, hw⟩ := SpinorFlow.exists_unit_spinor (hv₀1 y) (hn1 y)
      have h1 := hx0 y hy' h'.self_of_nhds w hw
        ((hcongr (σ' := fun _ _ => 0) h' w).trans (by simp [normalVector, pathDeriv_const]))
      simp [h1] at hw1
    · exact (hxZ y hy').frequently_ne_zero (h'.mono fun q hq => not_not.2 hq)
  have hint {σ : ℝ → Y → ℍ[ℝ]} (h : ∀ y ∈ V₀, ∀ᶠ z in 𝓝 y, ∀ t, σ t z = x z) {U : Set Y}
      (hU : V₀ ⊆ U) : V₀ ⊆ interior {z | ∀ t, σ t z = x z} ∩ U := fun y hy =>
    ⟨mem_interior_iff_mem_nhds.2 (h y hy), hU hy⟩
  -- the late end
  obtain ⟨σ₃, h₃S, h₃x, -⟩ := exists_isMovingSectionAt_extension hn hn1 hv.contMDiff hv1 hT hV₀
    (isOpen_interior.inter hV) (hint h₁x hV₀V) (fun y hy => hx0' y hy.2)
    (fun p hp => hxS p ⟨hp.1.2, hp.2⟩) hS h₁S fun t _ y hy => interior_subset hy.1 t
  obtain ⟨b, σ₂, d₂, hσ₂, h₂v, h₂x, h₂S, h₂T, ⟨c₂, hc₂, h₂c⟩, h₂r⟩ := exists_lateSection hn hn1 hv
    hv1 hd hT hV₀ (isOpen_interior.inter hV) (hint h₃x hV₀V)
    (fun i => (hVT i).mono_left inter_subset_right) (fun t y hy => hVv t y hy.2) hS hc
    (fun O hO δ hδ => (hφ O hO δ hδ).mono fun b ⟨φ, h1, _, h2, h3, h4⟩ =>
      ⟨φ, h1, h2, fun t y hy => h3 t y hy.2, h4⟩) hx.contMDiffOn
    (fun y hy => by rw [hvV 0 hy.2, hxv]) (fun y hy h0 w hw => hx0 y hy h0 w (by
      rwa [← hvV 0 (hV₀V hy)])) (fun p _ => h₃S p) fun t (_ : 0 ≤ t) y hy => interior_subset hy.1 t
  -- both are joined
  obtain ⟨g, hg, hg0, H⟩ := exists_isMovingSectionAt_joined hn hn1 hv.contMDiff hv1 hT hV₀
    (isOpen_interior.inter (isOpen_interior.inter hV)) (hint h₁x (hint h₂x hV₀V))
    (fun y hy => hx0' y hy.2.2) (f := fun _ => 1) contMDiffOn_const (fun _ _ => one_ne_zero)
    (fun p hp => hxS p ⟨hp.1.2.2, hp.2⟩) hS h₁S (fun t _ y hy => interior_subset hy.1 t) h₂S
    fun t _ y hy => (interior_subset hy.2.1 t).trans (by simp [spinorSMul])
  obtain ⟨h, d', hh, hh0, hhT⟩ := exists_exp_eq_phase he hd hg hg0
  obtain ⟨σ, R, hσS, hσx, hσ₁', hσ₂'⟩ := H h hh fun y hy =>
    hh0 y fun i => disjoint_left.1 (hVT i) hy.2.2
  have hr (i : ι) := (T i).radius_pos
  set G : Y → ℂ := fun y => g y * exp (h y)
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ G :=
    (contDiff_fst.mul (contDiff_exp.comp contDiff_snd)).comp_contMDiff (hg.prodMk_space hh)
  have hG0 (y : Y) : G y ≠ 0 := mul_ne_zero (hg0 y) (exp_ne_zero _)
  obtain ⟨M, hM, hGM⟩ : ∃ M > 0, ∀ y, M ≤ ‖G y‖ := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (hG.continuous.inv₀ hG0).continuousOn
    refine ⟨(|C| + 1)⁻¹, by positivity, fun y => inv_le_of_inv_le₀ (norm_pos_iff.2 (hG0 y)) ?_⟩
    rw [← norm_inv]
    exact (hC y trivial).trans (by linarith [le_abs_self C])
  obtain ⟨hGσ, c₃, hc₃, h₃c⟩ := isSteady_spinorSMul (v := v) hn hn1 hσ₂ hG hM hGM
    (A := {p | b ≤ p.1 ∧ ∀ i, p.2 ∉ (T i).image ((T i).radius / 3)})
    ⟨c₂, hc₂, fun p hp => h₂c p.1 hp.1 p.2 hp.2⟩
  have hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2 := fun p => by
    by_cases hp : p.2 ∈ V₀
    · exact (hx.comp contMDiff_snd).contMDiffAt.congr_of_eventuallyEq
        ((continuousAt_snd.eventually (hσx _ hp)).mono fun q hq => hq _)
    · exact (hσS p hp).eventually_contMDiffAt.self_of_nhds
  obtain ⟨R', hR, hRa, hRb⟩ : ∃ R', R ≤ R' ∧ -a₁ ≤ R' ∧ b ≤ R' :=
    ⟨max R (max (-a₁) b), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨σ, ⟨hv, hv1, isSteady_of_eq he hσ₁ hGσ hσ hσ₁' fun t ht => funext (hσ₂' t ht),
    fun t y => ?_, hσS, ?_, hν, hk, ?_, ?_, fun i r hr => ?_⟩, hσx⟩
  · by_cases hy : y ∈ V₀
    · rw [(hσx y hy).self_of_nhds, hvV t (hV₀V hy), hxv]
    · exact (hσS (t, y) hy).eventually_imQ_mul.self_of_nhds
  · have hK : IsClosed {y | ∀ i, y ∉ (T i).image ((T i).radius / 3)} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => ((T i).isOpen_image he (by linarith [hr i])).isClosed_compl
    obtain ⟨c₄, hc₄, h₄⟩ := exists_le_norm_normalVector (he := he) (u := u) (v := v) hn.continuous
      hv.contMDiff.continuous hσ ((isCompact_Icc (a := -R') (b := R')).prod hK.isCompact) (by
        rintro ⟨t, y⟩ ⟨-, hy⟩ h0
        by_cases hy' : y ∈ V₀
        · refine IsTransverseAt.congr (σ := fun _ => x) (fun w hw hw0 => hx0 y hy' ?_ w ?_ ?_)
            ((continuousAt_snd.eventually (hσx y hy')).mono fun q hq => hq q.1)
          · exact ((hσx y hy').self_of_nhds t).symm.trans h0
          · rwa [← hvV t (hV₀V hy')]
          · simpa only [normalVector, pathDeriv_static x t] using hw0
        · exact (hσS _ hy').isTransverseAt hn hv.contMDiff hv1 (((hσS _
            hy').eventually_eq_zero_iff.self_of_nhds.1 h0).resolve_right fun ⟨i, s, _, hs⟩ =>
              hy i ⟨(s, 0), by simpa using hr i, hs.symm⟩))
    refine ⟨min c₁ (min c₃ c₄), by positivity, fun t y hy h0 w hw => ?_⟩
    have h5 {C : ℝ} (h : min c₁ (min c₃ c₄) ≤ C) : min c₁ (min c₃ c₄) * ‖w‖ ≤ C * ‖w‖ :=
      mul_le_mul_of_nonneg_right h (norm_nonneg w)
    have h6 := min_le_left c₁ (min c₃ c₄)
    have h7 := (min_le_right c₁ (min c₃ c₄)).trans (min_le_left c₃ c₄)
    have h8 := (min_le_right c₁ (min c₃ c₄)).trans (min_le_right c₃ c₄)
    rcases lt_or_ge t (-R') with ht | ht
    · have h1 : ∀ᶠ q : ℝ × Y in 𝓝 (t, y), σ q.1 q.2 = σ₁ q.1 q.2 := by
        filter_upwards [continuousAt_fst.eventually_lt_const (show (t, y).1 < -R' from ht)]
          with q hq
        rw [hσ₁' _ (by linarith)]
      rw [hcongr h1]
      rw [h1.self_of_nhds] at h0
      exact (h5 h6).trans (h₁c t (by linarith) y hy (h0.trans_le h6) w hw)
    rcases lt_or_ge R' t with ht' | ht'
    · have h1 : ∀ᶠ q : ℝ × Y in 𝓝 (t, y),
          σ q.1 q.2 = spinorSMul (direction he u q.2) (G q.2) (σ₂ q.1 q.2) := by
        filter_upwards [continuousAt_fst.eventually_const_lt (show R' < (t, y).1 from ht')]
          with q hq using hσ₂' _ (by linarith) _
      rw [hcongr (σ' := fun t y => spinorSMul (direction he u y) (G y) (σ₂ t y)) h1]
      rw [h1.self_of_nhds] at h0
      exact (h5 h7).trans (h₃c (t, y) ⟨by linarith, hy⟩ (h0.trans_le h7) w hw)
    · exact (h5 h8).trans (h₄ (t, y) ⟨⟨ht, ht'⟩, hy⟩ (h0.trans_le h8) w hw)
  · obtain ⟨cl, dl, Sl, hl⟩ := hx'.isSheetedEnd_left
    refine isSheetedEnd_of_eventually (fun i => (hl i).1) (n := dl) (fun i => ?_)
      fun i => (hl i).2.1
    filter_upwards [eventually_gt_atTop Sl, eventually_ge_atTop R'] with s hs hs' p hp
    rw [hσ₁' _ (by linarith), h₁T _ i _ ⟨p, hp, rfl⟩]
    exact (hl i).2.2 s p hs hp
  · refine isSheetedEnd_of_eventually hc.exists_hasDecay (n := fun i => d' i + d₂ i)
      (fun i => ?_) ha
    filter_upwards [eventually_ge_atTop R'] with s hs p hp
    rw [one_mul, hσ₂' s (by linarith), h₂T i s (by linarith) p hp,
      (hT i 0 p (hp.trans (half_lt_self (hr i)))).2, spinorSMul_orbitSpinor, hhT i p hp,
      ← mul_assoc, ← exp_add]
    congr 3
    push_cast
    ring
  · obtain ⟨c₅, S₅, hc₅, h₅⟩ := hx'.exists_le_norm i r hr
    obtain ⟨c₆, hc₆, h₆⟩ := h₂r i r hr
    refine ⟨min (c₅ / (|C₁| + 1)) (M * c₆), R', by positivity, fun s p hs hp hp' => ?_⟩
    rcases lt_abs.1 hs with hs | hs
    · rw [hσ₂' s (by linarith), Cylinder.norm_spinorSMul_eq (VortexSurface.sum_sq_direction hn1 _)]
      exact (min_le_right _ _).trans (mul_le_mul (hGM _) (h₆ s (by linarith) p hp hp') hc₆.le
        (norm_nonneg _))
    · rw [hσ₁' s (by linarith)]
      refine (min_le_left _ _).trans ((div_le_iff₀ (by positivity)).2 ?_)
      have h1 := h₅ (|S₅| + 1) p ((le_abs_self S₅).trans_lt ((lt_add_one _).trans_le
        (le_abs_self _))) hp hp'
      refine h1.trans ((hC₁ s i _ ⟨p, hp'.trans_lt hr, rfl⟩).trans ?_)
      rw [mul_comm]
      gcongr
      linarith [le_abs_self C₁]

end SeibergWitten.VortexEnd
