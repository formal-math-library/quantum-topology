/-
The index of a line field normal to a region of a shadow.
-/
import Canon.Lemmas.HandleCalculus.LineField.Transition
import Canon.Lemmas.Topology.PiecewiseLinear.CubeEmbedding
import Canon.Lemmas.Topology.PiecewiseLinear.NormalLines.PolarLog
import Canon.Lemmas.Topology.PiecewiseLinear.NormalLines.Proofs.Pushes

/-!
# Indices of normal line fields

Half the number of half turns of a normal line field round a singular point is the index of the
pairs of opposite normal vectors.

## Main results

* `Geometry.SimplicialComplex.exists_normalCoords`: coordinates of short normal vectors in a chart.
* `Geometry.SimplicialComplex.HasLineIndexAt.hasIndexAt`: the two indices agree.
-/

noncomputable section

open Set Topology Filter Bundle HandleCalculus.LineField
open scoped Real

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {C : Set (Fin k → ℝ)}
  {V : C → Type*} [TopologicalSpace (TotalSpace ℂ V)] [∀ y, AddCommGroup (V y)]
  [∀ y, Module ℝ (V y)] {X : Set E} {B : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → E}
  {Φ : TotalSpace ℂ V → E}
  {ℓ : ∀ y, Submodule ℝ (V y)} {x : C}

/-- The inverse of a trivialisation is injective in the fibres. -/
theorem symm_eq_zero_iff {e : Trivialization ℂ (π ℂ V)} [e.IsLinear ℝ] {b : C}
    (hb : b ∈ e.baseSet) {w : ℂ} : e.symm b w = 0 ↔ w = 0 := by
  have h0 : e.symm b 0 = 0 := by
    rw [← e.coe_symmₗ (R := ℝ) hb, map_zero]
  refine ⟨fun h => ?_, fun h => h ▸ h0⟩
  have h1 := e.apply_mk_symm hb w
  rw [h, ← h0, e.apply_mk_symm hb] at h1
  exact (Prod.ext_iff.1 h1).2.symm

/-- Short normal vectors have continuous coordinates in a chart, which lie off the plane of the
sheet. -/
theorem exists_normalCoords {W : Set E} {g : (Fin 4 → ℝ) → E} {N : Set (Fin k → ℝ)} {r : ℝ}
    {Y : ℂ → C} {e : Trivialization ℂ (π ℂ V)} (htube : IsNormalTubeAt W X B f Φ ℓ x)
    (h0 : Φ ⟨x, 0⟩ = f x) (hfX : MapsTo f C X) (hg : IsAdaptedChart W X C f x g N) (hr : 0 < r)
    (hN : ∀ y ∈ N, y ∉ B) [e.IsLinear ℝ] (hY : ContinuousOn Y (Metric.closedBall 0 r))
    (hYg : ∀ q ∈ Metric.closedBall (0 : ℂ) r, ↑(Y q) ∈ N ∧ Y q ∈ e.baseSet ∧
      f (Y q) = g ![q.re, q.im, 0, 0]) (hY0 : Y 0 = x) :
    ∃ r₁ ∈ Ioc 0 r, ∃ s₀ > (0 : ℝ), ∃ K : ℂ × ℂ → Fin 4 → ℝ,
      ContinuousOn K (Metric.closedBall 0 r₁ ×ˢ Metric.closedBall 0 s₀) ∧
        ∀ q ∈ Metric.closedBall (0 : ℂ) r₁, ∀ w ∈ Metric.closedBall (0 : ℂ) s₀,
          K (q, w) ∈ Icc (-1) 1 ∧ g (K (q, w)) = Φ ⟨Y q, e.symm (Y q) w⟩ ∧
            (w ≠ 0 → normalCoord (K (q, w)) ≠ 0) := by
  obtain ⟨hge, hgW, hgn, hg0, hNC, hNn, hinj, hplane, hX⟩ := hg
  obtain ⟨g', N', U, -, -, hU, hUc, -, hUW, hUv⟩ := htube
  have hcube : (0 : Fin 4 → ℝ) ∈ Icc (-1) 1 := interior_subset (zero_mem_interior_cube 4)
  set P : Set (ℂ × ℂ) := Metric.closedBall 0 r ×ˢ univ
  let T : ℂ × ℂ → TotalSpace ℂ V := fun p => ⟨Y p.1, e.symm (Y p.1) p.2⟩
  have hP0 : (0 : ℂ × ℂ) ∈ P := ⟨Metric.mem_closedBall_self hr.le, mem_univ _⟩
  have hT : ContinuousOn T P := e.continuousOn_symm.comp
    ((hY.comp continuousOn_fst fun p hp => hp.1).prodMk continuousOn_snd)
      fun p hp => ⟨(hYg p.1 hp.1).2.1, mem_univ _⟩
  have hT0 : T 0 = ⟨x, 0⟩ := by
    have : e.symm (Y 0) 0 = 0 := (symm_eq_zero_iff (hYg 0 hP0.1).2.1).2 rfl
    show (⟨Y 0, e.symm (Y 0) 0⟩ : TotalSpace ℂ V) = _
    rw [this, hY0]
  have hTt : Tendsto T (𝓝[P] 0) (𝓝 ⟨x, 0⟩) := hT0 ▸ hT 0 hP0
  have hUev : ∀ᶠ p in 𝓝[P] 0, T p ∈ interior U :=
    hTt.eventually_mem (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hU))
  have hΦ : Tendsto (fun p => Φ (T p)) (𝓝[P] 0) (𝓝[W] f x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hUev.mono fun p hp => hUW (interior_subset hp)⟩
    have := (hUc.continuousAt hU).tendsto.comp hTt
    rwa [h0] at this
  have hcev : ∀ᶠ p in 𝓝[P] 0, Φ (T p) ∈ g '' Icc (-1) 1 := hΦ.eventually_mem hgn
  let κ : E → Fin 4 → ℝ := Function.invFunOn g (Icc (-1) 1)
  have hκ : ContinuousOn κ (g '' Icc (-1) 1) := hge.continuousOn_invFunOn isCompact_Icc
  have hκg : ∀ z ∈ g '' Icc (-1 : Fin 4 → ℝ) 1, κ z ∈ Icc (-1) 1 ∧ g (κ z) = z := fun z hz =>
    ⟨Function.invFunOn_mem hz, Function.invFunOn_eq hz⟩
  have hκ0 : κ (f x) = 0 := by
    rw [← hg0]
    exact hge.1.leftInvOn_invFunOn hcube
  have hκt : Tendsto (fun p => κ (Φ (T p))) (𝓝[P] 0) (𝓝 0) := by
    have h1 := hκ (f x) (hg0 ▸ mem_image_of_mem g hcube)
    rw [ContinuousWithinAt, hκ0] at h1
    exact h1.comp (tendsto_nhdsWithin_iff.2 ⟨hΦ.mono_right nhdsWithin_le_nhds, hcev⟩)
  have hκr : ∀ᶠ p in 𝓝[P] 0, κ (Φ (T p)) ∈ Metric.ball 0 (r / 2) :=
    hκt.eventually_mem (Metric.ball_mem_nhds 0 (half_pos hr))
  obtain ⟨ε, hε, hεP⟩ := Metric.mem_nhdsWithin_iff.1 (hUev.and (hcev.and hκr))
  have hmem : ∀ q ∈ Metric.closedBall (0 : ℂ) (min r (ε / 2)),
      ∀ w ∈ Metric.closedBall (0 : ℂ) (ε / 2), q ∈ Metric.closedBall (0 : ℂ) r ∧
        (q, w) ∈ Metric.ball (0 : ℂ × ℂ) ε ∩ P := fun q hq w hw => by
    have hq' := mem_closedBall_zero_iff.1 hq
    have hqr : q ∈ Metric.closedBall (0 : ℂ) r :=
      mem_closedBall_zero_iff.2 (hq'.trans (min_le_left _ _))
    refine ⟨hqr, mem_ball_zero_iff.2 (max_lt ?_ ?_), hqr, mem_univ _⟩
    · exact (hq'.trans (min_le_right _ _)).trans_lt (half_lt_self hε)
    · exact (mem_closedBall_zero_iff.1 hw).trans_lt (half_lt_self hε)
  refine ⟨min r (ε / 2), ⟨lt_min hr (half_pos hε), min_le_left _ _⟩, ε / 2, half_pos hε,
    fun p => κ (Φ (T p)), ?_, fun q hq w hw => ?_⟩
  · refine hκ.comp (fun p hp => ?_) fun p hp => (hεP (hmem p.1 hp.1 p.2 hp.2).2).2.1
    have h1 := hεP (hmem p.1 hp.1 p.2 hp.2).2
    refine ContinuousAt.comp_continuousWithinAt (g := Φ) (f := T)
      (hUc.continuousAt (mem_interior_iff_mem_nhds.1 h1.1))
      ((hT p (hmem p.1 hp.1 p.2 hp.2).2.2).mono fun p' hp' => (hmem p'.1 hp'.1 p'.2 hp'.2).2.2)
  · obtain ⟨hqr, hqw⟩ := hmem q hq w hw
    obtain ⟨h1, h2, h3⟩ := hεP hqw
    obtain ⟨h4, h5⟩ := hκg _ h2
    refine ⟨h4, h5, fun hw0 hz => ?_⟩
    -- a point of the plane of the sheet lies in `X`
    set u := κ (Φ (T (q, w)))
    have hu2 : u 2 = 0 := congrArg Complex.re hz
    have hu3 : u 3 = 0 := congrArg Complex.im hz
    have hur : (⟨u 0, u 1⟩ : ℂ) ∈ Metric.closedBall (0 : ℂ) r := by
      refine mem_closedBall_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
      have := fun i => (norm_le_pi_norm u i).trans (mem_ball_zero_iff.1 h3).le
      calc |u 0| + |u 1| ≤ r / 2 + r / 2 := add_le_add (this 0) (this 1)
        _ = r := add_halves r
    have hgu : g u = f (Y ⟨u 0, u 1⟩) := by
      rw [(hYg _ hur).2.2]
      congr 1
      funext i
      fin_cases i <;> simp [hu2, hu3]
    refine hN _ (hYg q hqr).1 ((hUv (Y q) (e.symm (Y q) w) (interior_subset h1) fun h => hw0
      ((symm_eq_zero_iff (hYg q hqr).2.1).1 h)).2.1.1 ?_).1
    show Φ (T (q, w)) ∈ X
    rw [← h5, hgu]
    exact hfX (hNC (hYg _ hur).1)

/-- The sum of two opposite values of a logarithm that grows by `2 π i` at each turn grows by the
same at each half turn. -/
theorem add_halfTurns {L : ℝ → ℂ} (hL : ∀ u, L (u + 2 * π) = L u + 2 * π * Complex.I) (n : ℤ)
    (u : ℝ) : L (u + n * π) + L (u + n * π + π) = L u + L (u + π) + 2 * π * n * Complex.I := by
  have h : Function.Periodic (fun u => L u + L (u + π) - 2 * u * Complex.I) π := fun u => by
    show L (u + π) + L (u + π + π) - 2 * (u + π : ℝ) * Complex.I = L u + L (u + π) - _
    rw [show u + π + π = u + 2 * π by ring, hL]
    push_cast
    ring
  have h1 : L (u + n * π) + L (u + n * π + π) - 2 * (u + n * π : ℝ) * Complex.I =
    L u + L (u + π) - 2 * u * Complex.I := h.int_mul n u
  push_cast at h1
  linear_combination h1

variable [DecidableEq E]

/-- **The indices agree**: the pairs of opposite vectors of the lines turn as the lines do. -/
theorem HasLineIndexAt.hasIndexAt {W : SimplicialComplex ℝ E} {ω : W.Orientation 4}
    {S : Finset (Fin k → ℝ)} {c : ℝ} {G : TotalSpace ℂ V → ℝ}
    (hi : HasLineIndexAt ω X B f Φ ℓ S x c) (htube : IsNormalTubeAt W.space X B f Φ ℓ x)
    (h0 : Φ ⟨x, 0⟩ = f x) (hfX : MapsTo f C X)
    (hline : ∀ y : C, ↑y ∉ S → ∃ v : V y, v ≠ 0 ∧ ℓ y = ℝ ∙ v) (hGc : Continuous G)
    (hG : ∀ (b : C) (c : ℝ) (v : V b), G ⟨b, c • v⟩ = |c| * G ⟨b, v⟩)
    (hG0 : ∀ (b : C) (v : V b), v ≠ 0 → 0 < G ⟨b, v⟩) :
    HasIndexAt ω X C B f (linePair Φ G ℓ) S x c := by
  obtain ⟨g, N, r, Y, e, hg, hω, hr, hN, he, hY, hYg, hpos, hturn⟩ := hi
  have hvec : ∀ q ∈ Metric.closedBall (0 : ℂ) r, ![q.re, q.im, 0, 0] ∈ Icc (-1 : Fin 4 → ℝ) 1 :=
    fun q hq => by
    have h1 := (mem_closedBall_zero_iff.1 hq).trans hr.2
    have hre := abs_le.1 ((Complex.abs_re_le_norm q).trans h1)
    have him := abs_le.1 ((Complex.abs_im_le_norm q).trans h1)
    constructor <;> intro i <;> fin_cases i <;> simp [hre.1, hre.2, him.1, him.2]
  have hcube : (0 : Fin 4 → ℝ) ∈ Icc (-1) 1 := interior_subset (zero_mem_interior_cube 4)
  have hxN : ↑x ∈ N := mem_of_mem_nhdsWithin x.2 hg.2.2.2.2.2.1
  have hYx : ∀ q ∈ Metric.closedBall (0 : ℂ) r, (↑(Y q) : Fin k → ℝ) = x → q = 0 := fun q hq h => by
    have h1 := (hYg q hq).2.2
    rw [h, ← hg.2.2.2.1] at h1
    have h2 := hg.1.1 hcube (hvec q hq) h1
    exact Complex.ext (congrFun h2 0).symm (congrFun h2 1).symm
  have h0r : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) r := Metric.mem_closedBall_self hr.1.le
  have hY0 : Y 0 = x := Subtype.ext <| hg.2.2.2.2.2.2.1 (hYg 0 h0r).1 hxN <| by
    rw [(hYg 0 h0r).2.2, ← hg.2.2.2.1]
    congr 1
    funext i
    fin_cases i <;> simp
  obtain ⟨r₁, hr₁, s₀, hs₀, K, hK, hKq⟩ := exists_normalCoords htube h0 hfX hg hr.1
    (fun y hy => (hN y hy).1) hY hYg hY0
  -- the coordinate winds once on a small circle
  have hh : ContinuousOn (fun p => normalCoord (K p))
      (Metric.closedBall 0 r₁ ×ˢ Metric.closedBall 0 s₀) :=
    continuous_normalCoord.comp_continuousOn hK
  have hcirc : ∀ σ ∈ Ioc 0 s₀, ∀ u : ℝ, (σ : ℂ) * Complex.exp (u * Complex.I) ∈
      Metric.closedBall (0 : ℂ) s₀ ∧ (σ : ℂ) * Complex.exp (u * Complex.I) ≠ 0 := by
    refine fun σ hσ u => ⟨?_, mul_ne_zero (Complex.ofReal_ne_zero.2 hσ.1.ne')
      (Complex.exp_ne_zero _)⟩
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hσ.1.le]
    exact hσ.2
  have h0r₁ : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) r₁ := Metric.mem_closedBall_self hr₁.1.le
  obtain ⟨s, ⟨a, θ, hθ, hθ1, ha⟩, hs⟩ := (hpos.and (Ioc_mem_nhdsGT hs₀)).exists
  have hw : Complex.logChange (fun t : unitInterval => normalCoord (K (0,
      s * Complex.exp ((2 * π * t : ℝ) * Complex.I)))) = 2 * π * Complex.I := by
    have haK : ∀ t ∈ Icc (0 : ℝ) 1,
        a t = K (0, s * Complex.exp ((2 * π * t : ℝ) * Complex.I)) := fun t ht => by
      obtain ⟨h1, h2, -⟩ := hKq 0 h0r₁ _ (hcirc s hs (2 * π * t)).1
      refine hg.1.1 (ha t ht).1 h1 ?_
      rw [(ha t ht).2.1, h2, hY0]
    have hKc : Continuous fun t : unitInterval =>
        normalCoord (K (0, s * Complex.exp ((2 * π * t : ℝ) * Complex.I))) :=
      hh.comp_continuous (by fun_prop) fun t => ⟨h0r₁, (hcirc s hs (2 * π * t)).1⟩
    have hK0 : ∀ t : unitInterval,
        normalCoord (K (0, s * Complex.exp ((2 * π * t : ℝ) * Complex.I))) ≠ 0 := fun t =>
      (hKq 0 h0r₁ _ (hcirc s hs (2 * π * t)).1).2.2 (hcirc s hs (2 * π * t)).2
    rw [Complex.logChange_eq (ℓ := fun t : unitInterval => (Real.log ‖normalCoord (K (0,
      s * Complex.exp ((2 * π * t : ℝ) * Complex.I)))‖ : ℂ) + θ t * Complex.I)]
    · have h1 : Complex.exp ((2 * π * (1 : unitInterval) : ℝ) * Complex.I) =
          Complex.exp ((2 * π * (0 : unitInterval) : ℝ) * Complex.I) := by
        simp
      rw [h1]
      have h2 : (θ 1 : ℂ) - θ 0 = 2 * π := by exact_mod_cast hθ1
      simp only [Icc.coe_one, Icc.coe_zero]
      linear_combination Complex.I * h2
    · exact (Complex.continuous_ofReal.comp (hKc.norm.log fun t => norm_ne_zero_iff.2 (hK0 t))).add
        ((Complex.continuous_ofReal.comp (hθ.comp_continuous continuous_subtype_val
          fun t => t.2)).mul continuous_const)
    · intro t
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 (hK0 t)),
        ← haK t t.2]
      exact (ha t t.2).2.2.symm
  obtain ⟨L, hL, hLq⟩ := exists_polarLog hr₁.1 hs₀ hh
    (fun q hq w hw hw0 => (hKq q hq w hw).2.2 hw0) hs hw
  refine ⟨g, N, r₁, hg, hω, ⟨hr₁.1, hr₁.2.trans hr.2⟩, hN, fun q hq => ?_, fun r' hr' => ?_⟩
  · obtain ⟨h1, -, h2⟩ := hYg q (Metric.closedBall_subset_closedBall hr₁.2 hq)
    exact ⟨Y q, h1, h2⟩
  obtain ⟨φ, hφ, hφ1, hφℓ⟩ := hturn r' ⟨hr'.1, hr'.2.trans hr₁.2⟩
  -- the vectors of norm one of the lines over the circle
  let q : ℝ → ℂ := fun t => r' * Complex.exp ((2 * π * t : ℝ) * Complex.I)
  have hqc : Continuous q := by fun_prop
  have hqn : ∀ t, ‖q t‖ = r' := fun t => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr'.1.le]
  have hq₁ : ∀ t, q t ∈ Metric.closedBall (0 : ℂ) r₁ := fun t =>
    mem_closedBall_zero_iff.2 ((hqn t).trans_le hr'.2)
  have hq : ∀ t, q t ∈ Metric.closedBall (0 : ℂ) r := fun t =>
    Metric.closedBall_subset_closedBall hr₁.2 (hq₁ t)
  have hqS : ∀ t, (↑(Y (q t)) : Fin k → ℝ) ∉ S := fun t h => by
    have h1 := hqn t
    rw [hYx (q t) (hq t) ((hN _ (hYg _ (hq t)).1).2 h), norm_zero] at h1
    exact hr'.1.ne h1
  let u : ∀ t, V (Y (q t)) := fun t => e.symm (Y (q t)) (Complex.exp ((φ t : ℝ) * Complex.I))
  have hu0 : ∀ t, u t ≠ 0 := fun t h =>
    Complex.exp_ne_zero _ ((symm_eq_zero_iff (hYg _ (hq t)).2.1).1 h)
  let m : ℝ → ℝ := fun t => (G ⟨Y (q t), u t⟩)⁻¹
  have hm0 : ∀ t, 0 < m t := fun t => inv_pos.2 (hG0 _ _ (hu0 t))
  have hmc : ContinuousOn m (Icc 0 1) := by
    refine ContinuousOn.inv₀ (hGc.comp_continuousOn (f := fun t => (⟨Y (q t), u t⟩ :
      TotalSpace ℂ V)) ?_) fun t _ => (hG0 _ _ (hu0 t)).ne'
    refine e.continuousOn_symm.comp (f := fun t => (Y (q t), Complex.exp ((φ t : ℝ) * Complex.I)))
      ((hY.comp_continuous hqc hq).continuousOn.prodMk ?_)
        fun t _ => ⟨(hYg _ (hq t)).2.1, mem_univ _⟩
    exact Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn hφ).mul continuousOn_const)
  have hspan : ∀ t ∈ Icc (0 : ℝ) 1, ℓ (Y (q t)) = ℝ ∙ (m t • u t) := fun t ht => by
    obtain ⟨v, hv0, hv⟩ := hline _ (hqS t)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hv ▸ hφℓ t ht : u t ∈ ℝ ∙ v)
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hu0 t (by rw [← hc, zero_smul])
    rw [Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (hm0 t).ne'), ← hc,
      Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hc0), hv]
  have hG1 : ∀ t, G ⟨Y (q t), m t • u t⟩ = 1 := fun t => by
    rw [hG, abs_of_pos (hm0 t), inv_mul_cancel₀ (hG0 _ _ (hu0 t)).ne']
  have hlin : ∀ t (c : ℝ) (w : ℂ), e.symm (Y (q t)) (c * w) = c • e.symm (Y (q t)) w :=
    fun t c w => by
    rw [← e.coe_symmₗ (R := ℝ) (hYg _ (hq t)).2.1, ← map_smul, Complex.real_smul]
  -- the line makes a number of half turns
  have hq1 : q 1 = q 0 := by simp [q]
  obtain ⟨n, hn, hm1⟩ : ∃ n : ℤ, φ 1 = φ 0 + n * π ∧ m 1 = m 0 := by
    have hmem : ∀ p p' : ℂ, p = p' → ∀ w, e.symm (Y p) w ∈ ℓ (Y p) →
        e.symm (Y p') w ∈ ℓ (Y p') := by
      rintro _ _ rfl _ h
      exact h
    have hval : ∀ p p' : ℂ, p = p' → ∀ w,
        G ⟨Y p, e.symm (Y p) w⟩ = G ⟨Y p', e.symm (Y p') w⟩ := by
      rintro _ _ rfl _
      rfl
    have h1 := hmem _ _ hq1 _ (hφℓ 1 (by simp))
    rw [hspan 0 (by simp)] at h1
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
    rw [smul_smul, ← hlin] at hc
    have hd : ((c * m 0 : ℝ) : ℂ) * Complex.exp ((φ 0 : ℝ) * Complex.I) =
        Complex.exp ((φ 1 : ℝ) * Complex.I) := by
      have h2 := e.apply_mk_symm (hYg _ (hq 0)).2.1 (Complex.exp ((φ 1 : ℝ) * Complex.I))
      rw [← hc, e.apply_mk_symm (hYg _ (hq 0)).2.1] at h2
      exact (Prod.ext_iff.1 h2).2
    have habs : |c * m 0| = 1 := by
      have := congrArg norm hd
      rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real] at this
    have hm : m 1 = m 0 := by
      have h3 : G ⟨Y (q 1), u 1⟩ = G ⟨Y (q 0), u 0⟩ := by
        rw [hval _ _ hq1, ← hd, hlin, hG, habs, one_mul]
      exact congrArg Inv.inv h3
    rcases eq_or_eq_neg_of_abs_eq habs with h | h
    · rw [h, Complex.ofReal_one, one_mul] at hd
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hd.symm
      refine ⟨2 * n, ?_, hm⟩
      have := congrArg Complex.im hn
      simp at this
      push_cast
      linarith
    · have h4 : Complex.exp ((φ 1 : ℝ) * Complex.I) =
          Complex.exp ((φ 0 : ℝ) * Complex.I + π * Complex.I) := by
        rw [Complex.exp_add, Complex.exp_pi_mul_I, ← hd, h]
        push_cast
        ring
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h4
      refine ⟨2 * n + 1, ?_, hm⟩
      have := congrArg Complex.im hn
      simp at this
      push_cast
      linarith
  obtain ⟨Λ, hΛ⟩ := isCompact_Icc.exists_bound_of_continuousOn hmc
  have hΛ0 : 0 < Λ := (norm_pos_iff.2 (hm0 0).ne').trans_le (hΛ 0 (by simp))
  filter_upwards [Ioc_mem_nhdsGT (div_pos hs₀ hΛ0)] with σ hσ
  have hσm : ∀ t ∈ Icc (0 : ℝ) 1, σ * m t ∈ Ioc 0 s₀ := fun t ht =>
    ⟨mul_pos hσ.1 (hm0 t), (mul_le_mul hσ.2 ((le_abs_self _).trans (hΛ t ht)) (hm0 t).le
      (div_pos hs₀ hΛ0).le).trans_eq (div_mul_cancel₀ _ hΛ0.ne')⟩
  have hab : ∀ δ : ℝ, ContinuousOn (fun t => K (q t, (σ * m t : ℝ) *
      Complex.exp ((φ t + δ : ℝ) * Complex.I))) (Icc 0 1) := fun δ => by
    refine hK.comp (hqc.continuousOn.prodMk ((Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.mul hmc)).mul (Complex.continuous_exp.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn (hφ.add continuousOn_const)).mul
          continuousOn_const)))) fun t ht => ⟨hq₁ t, (hcirc _ (hσm t ht) _).1⟩
  have hLc : ∀ δ : ℝ, ContinuousOn (fun t => L (q t, σ * m t, φ t + δ)) (Icc 0 1) := fun δ =>
    hL.comp (hqc.continuousOn.prodMk ((continuousOn_const.mul hmc).prodMk
      (hφ.add continuousOn_const))) fun t ht => ⟨hq₁ t, hσm t ht, mem_univ _⟩
  refine ⟨fun t => Y (q t), _, _, fun t => (L (q t, σ * m t, φ t + 0) +
    L (q t, σ * m t, φ t + π)).im, hab 0, hab π,
    Complex.continuous_im.comp_continuousOn ((hLc 0).add (hLc π)), ?_, fun t ht => ?_⟩
  · have h1 := add_halfTurns (L := fun u => L (q 0, σ * m 0, u))
      (fun u => (hLq _ (hq₁ 0) _ (hσm 0 (by simp)) u).2) n (φ 0)
    have h2 := congrArg Complex.im h1
    have h3 : (2 * π * n * Complex.I : ℂ).im = 2 * π * n := by
      rw [← Complex.ofReal_intCast]
      simp
    simp only [Complex.add_im, add_zero, hq1, hm1, hn, h3] at h2 ⊢
    have h4 : 2 * π * c = n * π := by rw [← hφ1, hn, add_sub_cancel_left]
    linarith
  · obtain ⟨h1, h2, h3⟩ := hKq _ (hq₁ t) _ (hcirc _ (hσm t ht) (φ t + 0)).1
    obtain ⟨h1', h2', h3'⟩ := hKq _ (hq₁ t) _ (hcirc _ (hσm t ht) (φ t + π)).1
    replace h3 := h3 (hcirc _ (hσm t ht) (φ t + 0)).2
    replace h3' := h3' (hcirc _ (hσm t ht) (φ t + π)).2
    refine ⟨(hYg _ (hq t)).1, ?_, h1, h1', ?_, mul_ne_zero h3 h3', ?_⟩
    · rw [(hYg _ (hq t)).2.2]
      simp [q, Complex.exp_re, Complex.exp_im]
    · have hπ : Complex.exp ((φ t + π : ℝ) * Complex.I) =
          ((-1 : ℝ) : ℂ) * Complex.exp ((φ t : ℝ) * Complex.I) := by
        push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
        ring
      rw [h2, h2', linePair_eq hG (hspan t ht) (hG1 t), hlin, hlin, hπ, hlin, add_zero,
        neg_one_smul, smul_neg, smul_smul]
    · rw [← (hLq _ (hq₁ t) _ (hσm t ht) (φ t + 0)).1, ← (hLq _ (hq₁ t) _ (hσm t ht) (φ t + π)).1,
        ← Complex.exp_add, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add,
        Complex.re_add_im]

end Geometry.SimplicialComplex

end
