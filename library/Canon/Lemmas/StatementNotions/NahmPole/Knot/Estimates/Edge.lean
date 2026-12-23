/-
The system of a model along a straight knot near the edge off the knot.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.EdgeRegularity
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.System
import Canon.Lemmas.StatementNotions.NahmPole.Tangential.Prolongation

/-!
# The system near the edge

The system is read on a space `E` over the three coordinates `(x¹, x², y)`, such as these
themselves or all four coordinates.  In the rotated frame of a point of the edge off the knot it
has a simple pole and a remainder `O(y ^ (ε - 1))` with its first derivatives along the edge.
Hence `y⁻¹ u` is bounded in square mean by `u` and its image for compact supports, and is square
integrable for square integrable solutions.

## Main definitions

* `KapustinWitten.KnotEstimate.System.spaceOp`: the system on `E`.

## Main results

* `KapustinWitten.KnotEstimate.System.exists_edge_frame`: the frame.
* `KapustinWitten.KnotEstimate.System.exists_collar_bound`: the bound.
* `KapustinWitten.KnotEstimate.System.exists_edge_solution`: the decay of solutions.
-/

open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KapustinWitten.KnotEstimate

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]

/-- The height. -/
abbrev height (π : E →L[ℝ] Fin 3 → ℝ) : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).comp π

/-- A direction tangent to the edge, in coordinates. -/
theorem eq_edge_combination {p : Fin 3 → ℝ} (hp : p 2 = 0) :
    p = p 0 • Pi.single (Fin.castSucc (0 : Fin 2)) 1 +
      p 1 • Pi.single (Fin.castSucc (1 : Fin 2)) 1 := by
  ext i; fin_cases i <;> simp [hp]

end KapustinWitten.KnotEstimate

namespace KapustinWitten.KnotEstimate.System

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι] (S : System F)

/-- The system on a space over the three coordinates, with the normal direction `e` and the
symbols `σ i` along `v i`. -/
def spaceOp (π : E →L[ℝ] Fin 3 → ℝ) (e : E) (v : ι → E) (σ : ι → Fin 3) (u : E → F) (x : E) : F :=
  fderiv ℝ u x e + (∑ i, S.symbol (σ i) (fderiv ℝ u x (v i))) + S.zero (π x) (u x)

/-- The term of order zero on the space, where the height is positive, is smooth. -/
theorem contDiffOn_zero_comp (π : E →L[ℝ] Fin 3 → ℝ) :
    ContDiffOn ℝ ∞ (fun x => S.zero (π x)) {x | 0 < height π x} :=
  S.contDiffOn_zero.comp π.contDiff.contDiffOn fun _ hx => hx

variable [FiniteDimensional ℝ E]

/-- **The frame at a point of the edge.** -/
theorem exists_edge_frame (π : E →L[ℝ] Fin 3 → ℝ) (e : E) (v : ι → E) (σ : ι → Fin 3)
    [DecidableEq ι] (hσ : Function.Injective σ) (hπe : π e = Pi.single 2 1)
    (hπv : ∀ i, π (v i) 2 = 0) {x₀ : E} (h0 : π x₀ 2 = 0) (hr : 0 < π x₀ 0 ^ 2 + π x₀ 1 ^ 2) :
    ∃ (O : Set E) (A : F →L[ℝ] F) (Γ b : E → F →L[ℝ] F) (ε C : ℝ),
      IsOpen O ∧ x₀ ∈ O ∧ 0 < ε ∧
      NahmPole.PoleData (height π) e v A (fun i _ => S.symbol (σ i))
        (fun i j _ => if i = j then 1 else 0) 1 ∧
      ContDiffOn ℝ ∞ Γ O ∧ (∀ x ∈ O, ∀ p, ‖Γ x p‖ = ‖p‖ ∧
        ∀ j, Γ x (S.symbol j p) = S.symbol j (Γ x p)) ∧
      ContDiffOn ℝ ∞ b (O ∩ {x | 0 < height π x}) ∧
      (∀ x ∈ O, 0 < height π x → ‖b x‖ ≤ C * height π x ^ (ε - 1) ∧
        ∀ i, ‖fderiv ℝ b x (v i)‖ ≤ C * height π x ^ (ε - 1)) ∧
      ∀ (u : E → F) (x : E), x ∈ O → 0 < height π x → DifferentiableAt ℝ u x →
        NahmPole.poleSystem (height π) e v A (fun i _ => S.symbol (σ i))
            (fun y => Γ y (u y)) x + b x (Γ x (u x)) =
          Γ x (S.spaceOp π e v σ u x) := by
  obtain ⟨O₃, A, Γ₃, Δ₃, ε₀, C₀, hO₃, hx₀, hε₀, hAs, hA1, hA12, hΓ, hΔ, hgauge, hpole⟩ :=
    S.edge (π x₀) h0 hr
  set t := height π with ht
  -- the pole anticommutes with the symbol along the knot as the term of order zero does
  have hA0 : ∀ p, A (S.symbol 0 p) = -S.symbol 0 (A p) := by
    intro p
    refine eq_neg_of_add_eq_zero_left ?_
    set X := A (S.symbol 0 p) + S.symbol 0 (A p)
    set x : ℝ → Fin 3 → ℝ := fun s => π x₀ + s • Pi.single 2 1
    have hxc : Tendsto x (𝓝[>] 0) (𝓝 (π x₀)) :=
      ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' (0 : ℝ) _
        (by simp)).mono_left nhdsWithin_le_nhds
    have hlim : Tendsto
        (fun s => C₀ * s ^ ε₀ * (‖S.symbol 0 p‖ + ‖S.symbol 0‖ * ‖p‖)) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have := ((Real.continuous_rpow_const hε₀.le).tendsto (0 : ℝ)).const_mul C₀
      simpa [Real.zero_rpow hε₀.ne'] using this.mul_const (‖S.symbol 0 p‖ + ‖S.symbol 0‖ * ‖p‖)
    refine norm_le_zero_iff.1 (ge_of_tendsto hlim ?_)
    filter_upwards [hxc.eventually (hO₃.mem_nhds hx₀), self_mem_nhdsWithin] with s hs hspos
    have hs0 : 0 < s := hspos
    have hu : x s ∈ upperThree := by simpa [upperThree, x, h0] using hs0
    obtain ⟨g1, g2, -, g4, -⟩ := hgauge _ hs
    obtain ⟨hb, -⟩ := hpole _ hs hu
    set R := Γ₃ (x s) ∘L S.zero (x s) ∘L Δ₃ (x s) - (x s 2)⁻¹ • A
    have hΔc : ∀ q, Δ₃ (x s) (S.symbol 0 q) = S.symbol 0 (Δ₃ (x s) q) := fun q => by
      conv_lhs => rw [← g1 q, ← g4, g2]
    have hR : R (S.symbol 0 p) + S.symbol 0 (R p) = -((x s 2)⁻¹ • X) := by
      simp only [R, X, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, map_sub, map_smul,
        hΔc, ← g4, S.anticomm _ hu, map_neg, smul_add]
      abel
    have h2 : x s 2 = s := by simp [x, h0]
    rw [h2] at hR hb
    have := congrArg norm hR
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs0)] at this
    have hle : s⁻¹ * ‖X‖ ≤ C₀ * s ^ (ε₀ - 1) * (‖S.symbol 0 p‖ + ‖S.symbol 0‖ * ‖p‖) := by
      rw [← this, mul_add]
      refine (norm_add_le _ _).trans (add_le_add (R.le_of_opNorm_le hb _) ?_)
      refine ((S.symbol 0).le_opNorm _).trans ?_
      calc ‖S.symbol 0‖ * ‖R p‖ ≤ ‖S.symbol 0‖ * (C₀ * s ^ (ε₀ - 1) * ‖p‖) :=
            mul_le_mul_of_nonneg_left (R.le_of_opNorm_le hb _) (norm_nonneg _)
        _ = _ := by ring
    rw [inv_mul_le_iff₀ hs0, Real.rpow_sub_one hs0.ne'] at hle
    refine hle.trans_eq ?_
    field_simp
  have hanti : ∀ j p, A (S.symbol j p) = -S.symbol j (A p) := fun j p => by
    refine Fin.cases ?_ (fun k => ?_) j
    · exact hA0 p
    · exact hA12 k p
  -- shrink to a bounded neighbourhood below height one
  have hpre : IsOpen (π ⁻¹' O₃ ∩ {x | t x < 1}) :=
    (hO₃.preimage π.continuous).inter (isOpen_lt t.continuous continuous_const)
  obtain ⟨K, hK, hxK, hKO⟩ := exists_compact_between isCompact_singleton hpre
    (singleton_subset_iff.2 (show x₀ ∈ _ from ⟨hx₀, by simp [t, height, h0]⟩))
  set Γ : E → F →L[ℝ] F := fun x => Γ₃ (π x)
  set Δ : E → F →L[ℝ] F := fun x => Δ₃ (π x)
  set R₃ : (Fin 3 → ℝ) → F →L[ℝ] F := fun w => Γ₃ w ∘L S.zero w ∘L Δ₃ w - (w 2)⁻¹ • A
  set Q : E → F →L[ℝ] F := fun x =>
    ∑ i, S.symbol (σ i) ∘L (fderiv ℝ Γ x (v i)) ∘L Δ x
  have hΓc : ContDiffOn ℝ ∞ Γ (π ⁻¹' O₃) := hΓ.comp π.contDiff.contDiffOn fun _ hx => hx
  have hΔc : ContDiffOn ℝ ∞ Δ (π ⁻¹' O₃) := hΔ.comp π.contDiff.contDiffOn fun _ hx => hx
  have hQ : ContDiffOn ℝ ∞ Q (π ⁻¹' O₃) := ContDiffOn.sum fun i _ => contDiffOn_const.clm_comp
    (((hΓc.fderiv_of_isOpen (hO₃.preimage π.continuous) (by simp)).clm_apply
      contDiffOn_const).clm_comp hΔc)
  have hR₃ : ContDiffOn ℝ ∞ R₃ (O₃ ∩ upperThree) :=
    ((hΓ.mono inter_subset_left).clm_comp ((S.contDiffOn_zero.mono inter_subset_right).clm_comp
      (hΔ.mono inter_subset_left))).sub ((((contDiff_apply ℝ ℝ (2 : Fin 3)).contDiffOn).inv
        fun w hw => (show 0 < w 2 from hw.2).ne').smul contDiffOn_const)
  have hKO₃ : K ⊆ π ⁻¹' O₃ := fun x hx => (hKO hx).1
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hQ.continuousOn.mono hKO₃)
  have hdQ : ∀ i, ∃ N, ∀ x ∈ K, ‖fderiv ℝ Q x (v i)‖ ≤ N := fun i =>
    hK.exists_bound_of_continuousOn (((hQ.continuousOn_fderiv_of_isOpen
      (hO₃.preimage π.continuous) (by simp)).clm_apply continuousOn_const).mono hKO₃)
  choose N hN using hdQ
  set ε := min ε₀ 1
  refine ⟨interior K, A, Γ, fun x => R₃ (π x) - Q x, ε,
    |C₀| * (1 + ∑ i, (|π (v i) 0| + |π (v i) 1|)) + |M| + ∑ i, |N i|, isOpen_interior,
    hxK rfl, lt_min hε₀ one_pos, ?_, hΓc.mono (interior_subset.trans hKO₃), ?_, ?_, ?_, ?_⟩
  · refine ⟨by simp [t, height, hπe], fun i => by simp [t, height, hπv], hAs,
      fun p => by simpa using hA1 p, fun i => contDiff_const, fun i j => contDiff_const,
      fun i _ => S.skew (σ i), fun i _ => hanti (σ i), fun i j _ p => ?_⟩
    rw [S.clifford (σ i) (σ j) p]
    by_cases h : i = j
    · simp [h]
    · simp [h, hσ.ne h]
  · intro x hx p
    obtain ⟨-, g2, g3, g4, -⟩ := hgauge _ (hKO (interior_subset hx)).1
    refine ⟨?_, fun j => g4 j p⟩
    simp only [Γ]
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, g3, g2]
  · exact (hR₃.comp π.contDiff.contDiffOn fun x hx =>
      ⟨(hKO (interior_subset hx.1)).1, hx.2⟩).sub
      (hQ.mono fun x hx => (hKO (interior_subset hx.1)).1)
  · intro x hx hxt
    have hxK' := interior_subset hx
    obtain ⟨hb, hdb⟩ := hpole (π x) (hKO hxK').1 hxt
    have ht1 : t x ≤ 1 := (hKO hxK').2.le
    have hp : 0 ≤ t x ^ (ε - 1) := Real.rpow_nonneg hxt.le _
    have hone : 1 ≤ t x ^ (ε - 1) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hxt ht1 (sub_nonpos.2 (min_le_right _ _))
    have hC : C₀ * π x 2 ^ (ε₀ - 1) ≤ |C₀| * t x ^ (ε - 1) :=
      mul_le_mul (le_abs_self _)
        (Real.rpow_le_rpow_of_exponent_ge hxt ht1 (by linarith [min_le_left ε₀ 1]))
        (Real.rpow_nonneg hxt.le _) (abs_nonneg _)
    have hs1 : 0 ≤ ∑ i, |N i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    have hs2 : 0 ≤ ∑ i, (|π (v i) 0| + |π (v i) 1|) :=
      Finset.sum_nonneg fun i _ => by positivity
    refine ⟨(norm_sub_le _ _).trans ?_, fun i => ?_⟩
    · have h1 := hb.trans hC
      have h2 := (hM x hxK').trans (le_abs_self M)
      nlinarith [mul_le_mul_of_nonneg_left hone (abs_nonneg M), mul_nonneg hs1 hp,
        mul_nonneg (mul_nonneg (abs_nonneg C₀) hs2) hp]
    · have hd1 := ((hR₃.contDiffAt ((hO₃.inter isOpen_upperThree).mem_nhds
        ⟨(hKO hxK').1, hxt⟩)).differentiableAt (by simp)).hasFDerivAt.comp x π.hasFDerivAt
      have hd2 := ((hQ.contDiffAt ((hO₃.preimage π.continuous).mem_nhds
        (hKO hxK').1)).differentiableAt (by simp)).hasFDerivAt
      rw [show fderiv ℝ (fun x => R₃ (π x) - Q x) x = _ from (hd1.sub hd2).fderiv, sub_apply,
        ContinuousLinearMap.comp_apply]
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖fderiv ℝ R₃ (π x) (π (v i))‖ ≤
          (|π (v i) 0| + |π (v i) 1|) * (|C₀| * t x ^ (ε - 1)) := by
        conv_lhs => rw [eq_edge_combination (hπv i)]
        rw [map_add, map_smul, map_smul, add_mul]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
          rw [norm_smul, Real.norm_eq_abs]
        · exact mul_le_mul_of_nonneg_left ((hdb 0).trans hC) (abs_nonneg _)
        · exact mul_le_mul_of_nonneg_left ((hdb 1).trans hC) (abs_nonneg _)
      have h2 : |π (v i) 0| + |π (v i) 1| ≤ ∑ j, (|π (v j) 0| + |π (v j) 1|) :=
        Finset.single_le_sum (f := fun j => |π (v j) 0| + |π (v j) 1|)
          (fun j _ => by positivity) (Finset.mem_univ i)
      have h3 : ‖fderiv ℝ Q x (v i)‖ ≤ ∑ j, |N j| :=
        ((hN i x hxK').trans (le_abs_self _)).trans
          (Finset.single_le_sum (f := fun j => |N j|) (fun j _ => abs_nonneg _)
            (Finset.mem_univ i))
      nlinarith [mul_le_mul_of_nonneg_right h2 (mul_nonneg (abs_nonneg C₀) hp),
        mul_le_mul_of_nonneg_left hone hs1, mul_nonneg (abs_nonneg C₀) hp,
        mul_nonneg (abs_nonneg M) hp]
  · intro u x hx hxt hu
    obtain ⟨g1, g2, -, g4, g5⟩ := hgauge _ (hKO (interior_subset hx)).1
    have dΓ : HasFDerivAt Γ ((fderiv ℝ Γ₃ (π x)).comp π) x :=
      ((hΓ.contDiffAt (hO₃.mem_nhds (hKO (interior_subset hx)).1)).differentiableAt
        (by simp)).hasFDerivAt.comp x π.hasFDerivAt
    have he : fderiv ℝ Γ x e = 0 := by
      rw [dΓ.fderiv, ContinuousLinearMap.comp_apply, hπe, g5]
    simp only [NahmPole.poleSystem, spaceOp, fderiv_clm_apply dΓ.differentiableAt hu, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, he, zero_apply, add_zero,
      map_add, map_sum, sub_apply, smul_apply, sum_apply, R₃, Q, Δ, g2, g4, Γ,
      Finset.sum_add_distrib]
    simp only [t, height, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    abel

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {π : E →L[ℝ] Fin 3 → ℝ} {e : E} {v : ι → E} {σ : ι → Fin 3}

/-- **The bound near a point of the edge.** -/
theorem exists_local_collar_bound (hσ : Function.Injective σ) (hπe : π e = Pi.single 2 1)
    (hπv : ∀ i, π (v i) 2 = 0) {x₀ : E} (h0 : π x₀ 2 = 0)
    (hr : 0 < π x₀ 0 ^ 2 + π x₀ 1 ^ 2) :
    ∃ O' : Set E, IsOpen O' ∧ x₀ ∈ O' ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ u : E → F, ContDiff ℝ 2 u →
      HasCompactSupport u → tsupport u ⊆ {x | 0 < height π x} →
      ∫ x in O', (height π x ^ 2)⁻¹ * ‖u x‖ ^ 2 ∂μ ≤
        C * ((∫ x, ‖S.spaceOp π e v σ u x‖ ^ 2 ∂μ) + ∫ x, ‖u x‖ ^ 2 ∂μ) := by
  classical
  obtain ⟨O, A, Γ, b, ε, C, hO, hxO, hε, hP, hΓ, hΓn, hb, hbb, heq⟩ :=
    S.exists_edge_frame π e v σ hσ hπe hπv h0 hr
  set t := height π
  obtain ⟨χ, hχ, hχc, hχO, hχr, N₀, hN₀, hxN, hχ1⟩ :=
    DiracSystem.exists_cutoff isCompact_singleton hO (singleton_subset_iff.2 hxO)
  obtain ⟨δ, hδ, η, hη, C₁, hC₁, hest⟩ := hP.exists_collar_estimate (μ := μ)
    (K := tsupport χ) hχc one_pos (fun x _ p => by simp)
    (lam := 1 / 2) (by norm_num)
  obtain ⟨δ₀, hδ₀, hsmall⟩ := NahmPole.exists_rpow_sub_one_le hε C hη
  set δ₁ := min δ δ₀
  have hδ₁ : 0 < δ₁ := lt_min hδ hδ₀
  set ρ : E → ℝ := fun x => 1 - Real.smoothTransition (2 * t x / δ₁ - 1)
  set κ : E → ℝ := fun x => χ x * ρ x with hκ
  have hκc : ContDiff ℝ ∞ κ := hχ.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul t.contDiff).div_const _).sub contDiff_const)))
  have hκχ : tsupport κ ⊆ tsupport χ := tsupport_mul_subset_left
  have hκδ : ∀ x ∈ tsupport κ, t x ≤ δ₁ := fun x hx =>
    closure_minimal (fun y hy => le_of_lt <| not_le.1 fun h0' => Function.mem_support.1 hy (by
      have : 1 ≤ 2 * t y / δ₁ - 1 := by
        rw [le_sub_iff_add_le, le_div_iff₀ hδ₁]; linarith
      simp [hκ, ρ, Real.smoothTransition.one_of_one_le this]))
      (isClosed_le t.continuous continuous_const) hx
  have hκcs : HasCompactSupport κ := hχc.mul_right
  have hκd : ∀ z, Continuous fun x => fderiv ℝ κ x z := fun z =>
    (hκc.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨M, hM⟩ := (hκd e).abs.add (continuous_finsetSum (Finset.univ : Finset ι) fun i _ =>
    (hκd (v i)).abs.mul (continuous_const (y := ‖S.symbol (σ i)‖)))
      |>.bounded_above_of_compact_support
      ((hκcs.fderiv_apply ℝ e).norm.add (HasCompactSupport.intro hκcs fun x hx => by
        simp [fderiv_of_notMem_tsupport ℝ hx]))
  refine ⟨N₀, hN₀, hxN rfl, 2 * C₁ * (2 + 2 * M ^ 2) + (2 / δ₁) ^ 2, by positivity,
    fun u hu hus hut => ?_⟩
  set w : E → F := fun x => κ x • Γ x (u x) with hw
  set D := S.spaceOp π e v σ u
  set f : E → F := fun x => κ x • Γ x (D x) +
    Γ x (fderiv ℝ κ x e • u x + ∑ i, fderiv ℝ κ x (v i) • S.symbol (σ i) (u x)) with hf
  have hκO : tsupport κ ⊆ O := hκχ.trans hχO
  have hw2 : ContDiff ℝ 2 w := DiracSystem.contDiff_smul_of_contDiffOn hO
    (hκc.of_le (by exact WithTop.coe_le_coe.2 le_top)) hκO
    ((hΓ.of_le (by exact WithTop.coe_le_coe.2 le_top)).clm_apply hu.contDiffOn)
  have hwu : tsupport w ⊆ tsupport u := closure_mono fun x hx hx' => hx (by simp [hw, hx'])
  have hwt : ∀ x ∈ tsupport w, 0 < t x := fun x hx => hut (hwu hx)
  have hwκ : tsupport w ⊆ tsupport κ := tsupport_smul_subset_left _ _
  have hD0 : ∀ x ∉ tsupport u, D x = 0 := fun x hx => by
    simp [D, spaceOp, fderiv_of_notMem_tsupport ℝ hx, image_eq_zero_of_notMem_tsupport hx]
  have hDc : Continuous D := by
    refine continuous_of_tsupport fun x hx => ?_
    have hx' : 0 < t x := hut (closure_minimal (fun y hy => by
      by_contra h'; exact hy (hD0 y h')) (isClosed_tsupport u) hx)
    exact (((hu.continuous_fderiv two_ne_zero).clm_apply continuous_const).add
      (continuous_finsetSum _ fun i _ => (S.symbol (σ i)).continuous.comp
        ((hu.continuous_fderiv two_ne_zero).clm_apply continuous_const))).continuousAt.add
      (((S.contDiffOn_zero_comp π).continuousOn.continuousAt
        ((isOpen_lt continuous_const t.continuous).mem_nhds hx')).clm_apply
          hu.continuous.continuousAt)
  have hf0κ : ∀ x ∉ tsupport κ, f x = 0 := fun x hx => by
    simp [hf, image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx]
  have hfu : ∀ x ∉ tsupport u, f x = 0 := fun x hx => by
    simp [hf, hD0 x hx, image_eq_zero_of_notMem_tsupport hx]
  have hfc : Continuous f := continuous_of_tsupport fun x hx => by
    have hxκ : x ∈ tsupport κ := closure_minimal (fun y hy => by
      by_contra h'; exact hy (hf0κ y h')) (isClosed_tsupport κ) hx
    have hG := (hΓ.continuousOn).continuousAt (hO.mem_nhds (hκO hxκ))
    exact ((hκc.continuous.continuousAt.smul (hG.clm_apply hDc.continuousAt))).add
      (hG.clm_apply (((hκd e).smul hu.continuous).add (continuous_finsetSum _ fun i _ =>
        (hκd (v i)).smul ((S.symbol (σ i)).continuous.comp hu.continuous))).continuousAt)
  have hfw : ∀ x, 0 < t x →
      f x = NahmPole.poleSystem t e v A (fun i _ => S.symbol (σ i)) w x + b x (w x) := by
    intro x hx
    by_cases hxκ : x ∈ tsupport κ
    · have hud := hu.differentiable two_ne_zero x
      have hG : DifferentiableAt ℝ Γ x :=
        (hΓ.contDiffAt (hO.mem_nhds (hκO hxκ))).differentiableAt (by simp)
      simp only [hf, D, ← heq u x (hκO hxκ) hx hud, NahmPole.poleSystem, hw]
      rw [show fderiv ℝ (fun y => κ y • Γ y (u y)) x = _ from
        ((hκc.differentiable (by simp) x).hasFDerivAt.smul
          (hG.clm_apply hud).hasFDerivAt).fderiv]
      have hc : ∀ i, Γ x (S.symbol (σ i) (u x)) = S.symbol (σ i) (Γ x (u x)) := fun i =>
        (hΓn x (hκO hxκ) (u x)).2 _
      simp [smul_add, Finset.smul_sum, smul_comm (t x)⁻¹, Finset.sum_add_distrib, hc, map_sum]
      abel
    · rw [hf0κ x hxκ, NahmPole.poleSystem_eq_zero fun h' => hxκ (hwκ h'),
        image_eq_zero_of_notMem_tsupport fun h' => hxκ (hwκ h'), map_zero, add_zero]
  have hf0w : ∀ x ∉ tsupport w, f x = 0 := fun x hx => by
    by_cases hxt : 0 < t x
    · rw [hfw x hxt, NahmPole.poleSystem_eq_zero hx, image_eq_zero_of_notMem_tsupport hx, map_zero,
        add_zero]
    · exact hfu x fun h' => hxt (hut h')
  have hsmallw : ∀ x ∈ tsupport w,
      ‖f x - NahmPole.poleSystem t e v A (fun i _ => S.symbol (σ i)) w x‖ ≤
        η * (t x)⁻¹ * ‖w x‖ := fun x hx => by
    rw [hfw x (hwt x hx), add_sub_cancel_left]
    exact (b x).le_of_opNorm_le ((hbb x (hκO (hwκ hx)) (hwt x hx)).1.trans
      (hsmall _ (hwt x hx) ((hκδ x (hwκ hx)).trans (min_le_right _ _)))) _
  have key := hest w hw2 (hwκ.trans hκχ) hwt
    (fun x hx => (hκδ x (hwκ hx)).trans (min_le_left _ _)) f (fun x _ => hfc.continuousAt) hf0w
    hsmallw
  have hp : ∀ x, 0 < t x → t x ^ (-2 * (1 / 2 : ℝ) - 1) = (t x ^ 2)⁻¹ := fun x hx => by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hx.le]; norm_num
  have h10 : (-2 * (1 / 2 : ℝ) + 1) = 0 := by norm_num
  simp only [h10, Real.rpow_zero, one_mul] at key
  have hκr : ∀ x, |κ x| ≤ 1 := fun x => by
    have h1 := Real.smoothTransition.nonneg (2 * t x / δ₁ - 1)
    have h2 := Real.smoothTransition.le_one (2 * t x / δ₁ - 1)
    simp only [hκ, ρ, abs_mul]
    refine mul_le_one₀ (abs_le.2 ⟨?_, (hχr x).2⟩) (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;>
      linarith [(hχr x).1]
  have iU : Integrable (fun x => ‖u x‖ ^ 2) μ :=
    (hu.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hus fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
  have iD : Integrable (fun x => ‖D x‖ ^ 2) μ :=
    (hDc.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hus fun x hx => by simp [hD0 x hx])
  have iF : Integrable (fun x => ‖f x‖ ^ 2) μ :=
    (hfc.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hus fun x hx => by simp [hfu x hx])
  have hfb : ∫ x, ‖f x‖ ^ 2 ∂μ ≤
      2 * (∫ x, ‖D x‖ ^ 2 ∂μ) + 2 * M ^ 2 * ∫ x, ‖u x‖ ^ 2 ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (iD.const_mul 2) (iU.const_mul _)]
    refine integral_mono iF ((iD.const_mul 2).add (iU.const_mul _)) fun x => ?_
    by_cases hx : x ∈ tsupport κ
    · have hb : ‖f x‖ ≤ ‖D x‖ + M * ‖u x‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, (hΓn x (hκO hx) _).1, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (hκr x)
        rw [(hΓn x (hκO hx) _).1]
        refine le_trans ?_ (mul_le_mul_of_nonneg_right
          (show |fderiv ℝ κ x e| + ∑ i, |fderiv ℝ κ x (v i)| * ‖S.symbol (σ i)‖ ≤ M from
            (le_abs_self _).trans (hM x)) (norm_nonneg _))
        refine (norm_add_le _ _).trans ?_
        simp only [add_mul, Finset.sum_mul, norm_smul, Real.norm_eq_abs]
        refine add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
        rw [norm_smul, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((S.symbol (σ i)).le_opNorm _) (abs_nonneg _)
      calc ‖f x‖ ^ 2 ≤ 2 * (‖D x‖ ^ 2 + (M * ‖u x‖) ^ 2) :=
            (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans add_sq_le
        _ = _ := by ring
    · simp only [hf0κ x hx, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
  have hT : ∀ g : E → F, Continuous g → tsupport g ⊆ tsupport u →
      Integrable (fun x => (t x ^ 2)⁻¹ * ‖g x‖ ^ 2) μ := fun g hg hgu =>
    NahmPole.integrable_of_support hus hut
      (fun x hx => ((t.continuous.continuousAt.pow 2).inv₀ (pow_ne_zero 2 hx.ne')).mul
        (hg.continuousAt.norm.pow 2))
      fun x hx => by simp [image_eq_zero_of_notMem_tsupport fun h' => hx (hgu h')]
  have iw := hT w hw2.continuous hwu
  have hw1 : ∫ x, (t x ^ 2)⁻¹ * ‖w x‖ ^ 2 ∂μ ≤ C₁ * ∫ x, ‖f x‖ ^ 2 ∂μ := by
    refine le_trans ?_ (le_trans (le_trans (le_add_of_nonneg_right ?_)
      (le_add_of_nonneg_right ?_)) key)
    · refine le_of_eq (integral_congr_ae (ae_of_all _ fun x => ?_))
      by_cases hx : x ∈ tsupport w
      · simp only [hp x (hwt x hx)]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    · exact integral_nonneg fun x => sq_nonneg _
    · exact Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _
  have hpt : ∀ x ∈ N₀, (t x ^ 2)⁻¹ * ‖u x‖ ^ 2 ≤
      (t x ^ 2)⁻¹ * ‖w x‖ ^ 2 + (2 / δ₁) ^ 2 * ‖u x‖ ^ 2 := by
    intro x hx
    have h1 : 0 ≤ (t x ^ 2)⁻¹ * ‖w x‖ ^ 2 := by positivity
    have h2 : 0 ≤ (2 / δ₁) ^ 2 * ‖u x‖ ^ 2 := by positivity
    rcases lt_or_ge (t x) (δ₁ / 2) with hlt | hge
    · have hs0 : 2 * t x / δ₁ - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_iff₀ hδ₁]; linarith
      have hxO' : x ∈ O := hχO (subset_tsupport χ (by simp [hχ1 x hx]))
      have : ‖w x‖ = ‖u x‖ := by
        simp [hw, hκ, ρ, hχ1 x hx, Real.smoothTransition.zero_of_nonpos hs0, (hΓn x hxO' _).1]
      rw [this]
      linarith
    · refine le_add_of_nonneg_of_le h1 (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      rw [inv_le_iff_one_le_mul₀ (pow_pos ((half_pos hδ₁).trans_le hge) 2), ← mul_pow]
      refine one_le_pow₀ ?_
      rw [div_mul_eq_mul_div, one_le_div hδ₁]
      linarith
  have iu := hT u hu.continuous subset_rfl
  calc ∫ x in N₀, (t x ^ 2)⁻¹ * ‖u x‖ ^ 2 ∂μ
      ≤ ∫ x in N₀, ((t x ^ 2)⁻¹ * ‖w x‖ ^ 2 + (2 / δ₁) ^ 2 * ‖u x‖ ^ 2) ∂μ :=
        setIntegral_mono_on iu.integrableOn (iw.add (iU.const_mul _)).integrableOn
          hN₀.measurableSet hpt
    _ ≤ ∫ x, ((t x ^ 2)⁻¹ * ‖w x‖ ^ 2 + (2 / δ₁) ^ 2 * ‖u x‖ ^ 2) ∂μ :=
        setIntegral_le_integral (iw.add (iU.const_mul _)) (ae_of_all _ fun x => by positivity)
    _ ≤ C₁ * (2 * (∫ x, ‖D x‖ ^ 2 ∂μ) + 2 * M ^ 2 * ∫ x, ‖u x‖ ^ 2 ∂μ) +
          (2 / δ₁) ^ 2 * ∫ x, ‖u x‖ ^ 2 ∂μ := by
        rw [integral_add iw (iU.const_mul _), integral_const_mul]
        exact add_le_add (hw1.trans (mul_le_mul_of_nonneg_left hfb hC₁)) le_rfl
    _ ≤ _ := by
        have hD2 : 0 ≤ ∫ x, ‖D x‖ ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
        have hU2 : 0 ≤ ∫ x, ‖u x‖ ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
        nlinarith [mul_nonneg hC₁ hD2, mul_nonneg hC₁ hU2, mul_nonneg (mul_nonneg hC₁
          (sq_nonneg M)) hD2, mul_nonneg (mul_nonneg hC₁ (sq_nonneg M)) hU2,
          mul_nonneg (sq_nonneg (2 / δ₁)) hD2]

/-- **The bound on a compact set that meets the edge off the knot only.** -/
theorem exists_collar_bound (hσ : Function.Injective σ) (hπe : π e = Pi.single 2 1)
    (hπv : ∀ i, π (v i) 2 = 0) {K : Set E} (hK : IsCompact K)
    (hedge : ∀ x ∈ K, π x 2 = 0 → 0 < π x 0 ^ 2 + π x 1 ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : E → F, ContDiff ℝ 2 u → HasCompactSupport u →
      tsupport u ⊆ {x | 0 < height π x} →
      ∫ x in K, (height π x ^ 2)⁻¹ * ‖u x‖ ^ 2 ∂μ ≤
        C * ((∫ x, ‖S.spaceOp π e v σ u x‖ ^ 2 ∂μ) + ∫ x, ‖u x‖ ^ 2 ∂μ) := by
  classical
  set t := height π
  set B : (E → F) → ℝ := fun u =>
    (∫ x, ‖S.spaceOp π e v σ u x‖ ^ 2 ∂μ) + ∫ x, ‖u x‖ ^ 2 ∂μ
  have hB : ∀ u, 0 ≤ B u := fun u =>
    add_nonneg (integral_nonneg fun x => sq_nonneg _) (integral_nonneg fun x => sq_nonneg _)
  have hT : ∀ u : E → F, ContDiff ℝ 2 u → HasCompactSupport u → tsupport u ⊆ {x | 0 < t x} →
      Integrable (fun x => (t x ^ 2)⁻¹ * ‖u x‖ ^ 2) μ := fun u hu hus hut =>
    NahmPole.integrable_of_support hus hut
      (fun x hx => ((t.continuous.continuousAt.pow 2).inv₀ (pow_ne_zero 2 hx.ne')).mul
        (hu.continuous.continuousAt.norm.pow 2))
      fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]
  refine hK.induction_on (p := fun I => ∃ C : ℝ, 0 ≤ C ∧ ∀ u : E → F, ContDiff ℝ 2 u →
    HasCompactSupport u → tsupport u ⊆ {x | 0 < t x} →
      ∫ x in I, (t x ^ 2)⁻¹ * ‖u x‖ ^ 2 ∂μ ≤ C * B u)
    ⟨0, le_rfl, fun u _ _ _ => by simp⟩ ?_ ?_ ?_
  · rintro I J hIJ ⟨C, hC, h⟩
    exact ⟨C, hC, fun u hu hus hut => (setIntegral_mono_set (hT u hu hus hut).integrableOn
      (ae_of_all _ fun x => by positivity) hIJ.eventuallyLE).trans (h u hu hus hut)⟩
  · rintro I J ⟨C, hC, h⟩ ⟨C', hC', h'⟩
    refine ⟨C + C', add_nonneg hC hC', fun u hu hus hut => ?_⟩
    rw [add_mul]
    refine le_trans ?_ (add_le_add (h u hu hus hut) (h' u hu hus hut))
    rw [← integral_add_measure (hT u hu hus hut).integrableOn (hT u hu hus hut).integrableOn]
    exact integral_mono_measure (Measure.restrict_union_le I J)
      (ae_of_all _ fun x => by positivity)
      (Integrable.add_measure (hT u hu hus hut).integrableOn (hT u hu hus hut).integrableOn)
  · intro x₀ hx₀
    rcases lt_trichotomy (π x₀ 2) 0 with hneg | h0 | hpos
    · refine ⟨{x | t x < 0}, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt t.continuous continuous_const).mem_nhds (by simpa [t, height] using hneg)),
        0, le_rfl, fun u _ _ hut => le_of_eq ?_⟩
      rw [zero_mul]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      have hu0 : u x = 0 := image_eq_zero_of_notMem_tsupport fun h' =>
        not_lt.2 (le_of_lt (show t x < 0 from hx)) (hut h')
      simp [hu0]
    · obtain ⟨O', hO', hxO', C, hC, h⟩ :=
        S.exists_local_collar_bound (μ := μ) hσ hπe hπv h0 (hedge x₀ hx₀ h0)
      exact ⟨O', mem_nhdsWithin_of_mem_nhds (hO'.mem_nhds hxO'), C, hC, h⟩
    · have ht0 : 0 < t x₀ := by simpa [t, height] using hpos
      refine ⟨{x | t x₀ / 2 < t x}, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const t.continuous).mem_nhds (show t x₀ / 2 < t x₀ by linarith)),
        ((t x₀ / 2) ^ 2)⁻¹, by positivity, fun u hu hus hut => ?_⟩
      have iU : Integrable (fun x => ‖u x‖ ^ 2) μ :=
        (hu.continuous.norm.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.intro hus fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
      refine (setIntegral_mono_on (hT u hu hus hut).integrableOn (iU.const_mul _).integrableOn
        (isOpen_lt continuous_const t.continuous).measurableSet
        (fun x (hx : t x₀ / 2 < t x) => mul_le_mul_of_nonneg_right
          (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hx.le 2))
          (sq_nonneg _))).trans ((setIntegral_le_integral (iU.const_mul _)
            (ae_of_all _ fun x => by positivity)).trans ?_)
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (integral_nonneg fun x => sq_nonneg _)) (by positivity)

/-- **Solutions near a point of the edge.**  A square integrable solution has `y⁻¹ u` square
integrable near the point, and in the rotated frame also the normal derivatives of `u` and of its
derivatives along the edge. -/
theorem exists_edge_solution (hσ : Function.Injective σ) (hπe : π e = Pi.single 2 1)
    (hπv : ∀ i, π (v i) 2 = 0) {W : Set E} (hW : IsOpen W) {x₀ : E} (hxW : x₀ ∈ W)
    (h0 : π x₀ 2 = 0) (hr : 0 < π x₀ 0 ^ 2 + π x₀ 1 ^ 2) {u : E → F}
    (hu : ContDiffOn ℝ ∞ u (W ∩ {x | 0 < height π x}))
    (heq : ∀ x ∈ W, 0 < height π x → S.spaceOp π e v σ u x = 0)
    (iu : ∀ K, IsCompact K → K ⊆ W →
      IntegrableOn (fun x => ‖u x‖ ^ 2) (K ∩ {x | 0 < height π x}) μ) :
    ∃ (O' : Set E) (u' : E → F), IsOpen O' ∧ x₀ ∈ O' ∧ O' ⊆ W ∧
      (∀ x ∈ O', ‖u' x‖ = ‖u x‖) ∧ ContDiffOn ℝ ∞ u' (O' ∩ {x | 0 < height π x}) ∧
      IntegrableOn (fun x => (height π x ^ 2)⁻¹ * ‖u x‖ ^ 2) (O' ∩ {x | 0 < height π x}) μ ∧
      IntegrableOn (fun x => ‖fderiv ℝ u' x e‖ ^ 2) (O' ∩ {x | 0 < height π x}) μ ∧
      ∀ i, IntegrableOn (fun x => (height π x ^ 2)⁻¹ * ‖fderiv ℝ u' x (v i)‖ ^ 2)
          (O' ∩ {x | 0 < height π x}) μ ∧
        IntegrableOn (fun x => ‖fderiv ℝ (fun y => fderiv ℝ u' y (v i)) x e‖ ^ 2)
          (O' ∩ {x | 0 < height π x}) μ := by
  classical
  obtain ⟨O, A, Γ, b, ε, C, hO, hxO, hε, hP, hΓ, hΓn, hb, hbb, hframe⟩ :=
    S.exists_edge_frame π e v σ hσ hπe hπv h0 hr
  set t := height π
  set U : Set E := {x | 0 < t x}
  have hUo : IsOpen U := isOpen_lt continuous_const t.continuous
  set u' : E → F := fun x => Γ x (u x)
  have hu' : ContDiffOn ℝ ∞ u' (W ∩ O ∩ U) :=
    (hΓ.mono fun x hx => hx.1.2).clm_apply (hu.mono fun x hx => ⟨hx.1.1, hx.2⟩)
  have hu'at : ∀ x ∈ W ∩ O, 0 < t x → ContDiffAt ℝ ∞ u' x := fun x hx hxt =>
    hu'.contDiffAt (((hW.inter hO).inter hUo).mem_nhds ⟨hx, hxt⟩)
  have heq' : ∀ x ∈ W ∩ O, 0 < t x →
      NahmPole.poleSystem t e v A (fun i _ => S.symbol (σ i)) u' x + b x (u' x) = 0 :=
    fun x hx hxt => by
      rw [hframe u x hx.2 hxt ((hu.contDiffAt ((hW.inter hUo).mem_nhds ⟨hx.1, hxt⟩)
        ).differentiableAt (by simp)), heq x hx.1 hxt, map_zero]
  obtain ⟨K₁, hK₁, hxK₁, hK₁W⟩ := exists_compact_between isCompact_singleton (hW.inter hO)
    (singleton_subset_iff.2 (show x₀ ∈ W ∩ O from ⟨hxW, hxO⟩))
  have hpos : ∀ x ∈ W ∩ O, ∀ p : ι → F,
      (1 : ℝ) * ∑ i, ‖p i‖ ^ 2 ≤ ∑ i, ∑ j, (if i = j then 1 else 0) * ⟪p i, p j⟫ :=
    fun x _ p => by simp
  have iu' : ∀ K, IsCompact K → K ⊆ W ∩ O →
      IntegrableOn (fun x => ‖u' x‖ ^ 2) (K ∩ U) μ := fun K hK hKW =>
    (iu K hK (hKW.trans inter_subset_left)).congr_fun
      (fun x hx => by simp only [u', (hΓn x (hKW hx.1).2 _).1])
      (hK.measurableSet.inter hUo.measurableSet)
  have first := fun K (hK : IsCompact K) (hKW : K ⊆ W ∩ O) =>
    hP.integrableOn_pole_regularity (μ := μ) (by norm_num) (hW.inter hO) one_pos hpos hε
      (fun x hx hxt => (hbb x hx.2 hxt).1) (g := fun _ => 0)
      (fun x hx hxt => (hu'at x hx hxt).of_le (by exact WithTop.coe_le_coe.2 le_top))
      (fun x _ _ => continuousAt_const) heq' iu' (fun K hK _ => by simp) hK hKW
  obtain ⟨K₂, hK₂, hxK₂, hK₂K₁⟩ :=
    exists_compact_between isCompact_singleton isOpen_interior hxK₁
  obtain ⟨i1, i2⟩ := first K₁ hK₁ hK₁W
  have hsub : interior K₂ ∩ U ⊆ K₁ ∩ U :=
    inter_subset_inter_left _ (interior_subset.trans (hK₂K₁.trans interior_subset))
  have hm : MeasurableSet (interior K₂ ∩ U) := isOpen_interior.measurableSet.inter hUo.measurableSet
  refine ⟨interior K₂, u', isOpen_interior, hxK₂ rfl,
    interior_subset.trans (hK₂K₁.trans (interior_subset.trans (hK₁W.trans inter_subset_left))),
    fun x hx => (hΓn x (hK₁W (interior_subset (hK₂K₁ (interior_subset hx)))).2 _).1,
    hu'.mono fun x hx => ⟨hK₁W (hsub hx).1, hx.2⟩, ?_, ?_, fun j => ?_⟩
  · refine (i1.mono_set hsub).congr_fun (fun x hx => ?_) hm
    simp only [u', (hΓn x (hK₁W (hsub hx).1).2 _).1]
  · refine Integrable.mono' (i2.mono_set hsub)
      ((continuousOn_of_forall_continuousAt fun x hx =>
        ((((hu'at x (hK₁W (hsub hx).1) hx.2).fderiv_right (m := ∞) le_rfl).continuousAt).clm_apply
          continuousAt_const).norm.pow 2).aestronglyMeasurable hm) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _)
  · set w : E → F := fun y => fderiv ℝ u' y (v j)
    set g : E → F := fun y => -(fderiv ℝ b y (v j) (u' y))
    have hin : interior K₁ ⊆ W ∩ O := interior_subset.trans hK₁W
    have hwat : ∀ x ∈ interior K₁, 0 < t x → ContDiffAt ℝ ∞ w x := fun x hx hxt =>
      ((hu'at x (hin hx) hxt).fderiv_right le_rfl).clm_apply contDiffAt_const
    have hbat : ∀ x ∈ interior K₁, 0 < t x → ContDiffAt ℝ ∞ b x := fun x hx hxt =>
      hb.contDiffAt ((hO.inter hUo).mem_nhds ⟨(hin hx).2, hxt⟩)
    have hgc : ∀ x ∈ interior K₁, 0 < t x → ContinuousAt g x := fun x hx hxt =>
      (((((hbat x hx hxt).fderiv_right (m := ∞) le_rfl).continuousAt).clm_apply
        continuousAt_const).clm_apply (hu'at x (hin hx) hxt).continuousAt).neg
    have hweq : ∀ x ∈ interior K₁, 0 < t x →
        NahmPole.poleSystem t e v A (fun i _ => S.symbol (σ i)) w x + b x (w x) = g x := by
      intro x hx hxt
      have hux := hu'at x (hin hx) hxt
      have hu1 := hux.differentiableAt (by simp)
      have hdu : ∀ z, DifferentiableAt ℝ (fun y => fderiv ℝ u' y z) x := fun z =>
        ((hux.fderiv_right le_rfl).clm_apply contDiffAt_const).differentiableAt (n := ∞) (by simp)
      have hs : HasFDerivAt (fun y => (t y)⁻¹) ((-(t x ^ 2)⁻¹) • t) x :=
        (hasDerivAt_inv hxt.ne').comp_hasFDerivAt x t.hasFDerivAt
      have hD := (((hdu e).hasFDerivAt.add (hs.smul (A.hasFDerivAt.comp x hu1.hasFDerivAt))).add
        (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
          (S.symbol (σ i)).hasFDerivAt.comp x (hdu (v i)).hasFDerivAt)).add
        (((hbat x hx hxt).differentiableAt (by simp)).hasFDerivAt.clm_apply hu1.hasFDerivAt)
      have hev : (fun y => NahmPole.poleSystem t e v A (fun i _ => S.symbol (σ i)) u' y +
          b y (u' y)) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(hW.inter hO).mem_nhds (hin hx), hUo.mem_nhds hxt] with y hy hy'
        exact heq' y hy hy'
      have key := congrArg (fun T => T (v j)) (hD.fderiv.symm.trans
        (show _ = (0 : E →L[ℝ] F) by
          refine Eq.trans ?_ (hev.fderiv_eq.trans (by simp))
          congr 1))
      simp [hP.tangential, fun p => NahmPole.fderiv_fderiv_apply_comm hux p (v j)] at key
      simp only [NahmPole.poleSystem, w, g]
      linear_combination (norm := abel) key
    have ig : ∀ K, IsCompact K → K ⊆ interior K₁ →
        IntegrableOn (fun x => ‖g x‖ ^ 2) (K ∩ U) μ := by
      intro K hK hKi
      obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn t.continuous.continuousOn
      refine Integrable.mono'
        ((i1.mono_set (inter_subset_inter_left _ (hKi.trans interior_subset))).const_mul
          (C ^ 2 * |B| ^ (2 * ε)))
        ((continuousOn_of_forall_continuousAt fun x hx =>
          (hgc x (hKi hx.1) hx.2).norm.pow 2).aestronglyMeasurable
            (hK.measurableSet.inter hUo.measurableSet))
        ((ae_restrict_mem (hK.measurableSet.inter hUo.measurableSet)).mono fun x hx => ?_)
      obtain ⟨hxK, hxt⟩ := hx
      have hxt' : 0 < t x := hxt
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_neg]
      have h1 := (fderiv ℝ b x (v j)).le_of_opNorm_le
        ((hbb x (hin (hKi hxK)).2 hxt').2 j) (u' x)
      calc ‖fderiv ℝ b x (v j) (u' x)‖ ^ 2 ≤ (C * t x ^ (ε - 1) * ‖u' x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = C ^ 2 * t x ^ (2 * ε) * ((t x ^ 2)⁻¹ * ‖u' x‖ ^ 2) := by
            rw [Real.rpow_sub_one hxt'.ne', show (2 : ℝ) * ε = ε + ε by ring,
              Real.rpow_add hxt']
            field_simp
        _ ≤ _ := by
            gcongr
            exact ((le_abs_self _).trans (hB x hxK)).trans (le_abs_self B)
    have iw : ∀ K, IsCompact K → K ⊆ interior K₁ →
        IntegrableOn (fun x => ‖w x‖ ^ 2) (K ∩ U) μ := fun K hK hKi =>
      Integrable.mono' (i2.mono_set (inter_subset_inter_left _ (hKi.trans interior_subset)))
        ((continuousOn_of_forall_continuousAt fun x hx =>
          (hwat x (hKi hx.1) hx.2).continuousAt.norm.pow 2).aestronglyMeasurable
            (hK.measurableSet.inter hUo.measurableSet))
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact le_add_of_nonneg_of_le (sq_nonneg _)
            (Finset.single_le_sum (f := fun i => ‖fderiv ℝ u' x (v i)‖ ^ 2)
              (fun i _ => sq_nonneg _) (Finset.mem_univ j)))
    obtain ⟨i4, i3⟩ := hP.integrableOn_pole_regularity (μ := μ) (by norm_num) isOpen_interior
      one_pos (fun x hx => hpos x (hin hx)) hε (fun x hx hxt => (hbb x (hin hx).2 hxt).1) (g := g)
      (fun x hx hxt => (hwat x hx hxt).of_le (by exact WithTop.coe_le_coe.2 le_top)) hgc hweq iw ig
      hK₂ hK₂K₁
    refine ⟨i4.mono_set (inter_subset_inter_left _ interior_subset), ?_⟩
    refine Integrable.mono' (i3.mono_set (inter_subset_inter_left _ interior_subset))
      ((continuousOn_of_forall_continuousAt fun x hx =>
        ((((hwat x (hK₂K₁ (interior_subset hx.1)) hx.2).fderiv_right
          (m := ∞) le_rfl).continuousAt).clm_apply continuousAt_const).norm.pow 2
          ).aestronglyMeasurable hm) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _)

end KapustinWitten.KnotEstimate.System

end
