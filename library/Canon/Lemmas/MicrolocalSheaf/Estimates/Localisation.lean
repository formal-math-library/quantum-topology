/-
Localisation of a test function on a product with a line by a family of slices with small
differentials.
-/
import Canon.Lemmas.MicrolocalSheaf.Estimates.Strips
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

/-!
# Localisation of test functions

Let `ψ` be a test function near `(x₀, u₀)` in `E × ℝ` whose differential restricts to a covector
`ξ` on `E` with `(x₀, ξ)` in an open set `C`. Near that point `ψ` is replaced by a family of
functions of `x`, depending on `u` in a small interval, all equal outside a compact subset of a
small ball and all with differentials in a convex neighbourhood of `ξ` over the ball.

## Main results

* `Microlocal.Estimates.StripFamily.exists_localisation`: the family and its lowered copy, which
  contains the point.
-/

open TopologicalSpace Set Filter Topology Metric

noncomputable section

namespace Microlocal.Estimates

/-- A nonempty bounded open order connected set of real numbers is an open interval. -/
theorem exists_eq_Ioo_of_isOpen {s : Set ℝ} (ho : IsOpen s) (hc : s.OrdConnected)
    (hne : s.Nonempty) (hb : BddBelow s) (ha : BddAbove s) :
    ∃ a b, a < b ∧ s = Ioo a b := by
  have hsub : s ⊆ Ioo (sInf s) (sSup s) := by
    intro x hx
    obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.1 ho x hx
    have h₁ : x - e / 2 ∈ s := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    have h₂ : x + e / 2 ∈ s := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    exact ⟨(csInf_le hb h₁).trans_lt (by linarith), (show x < x + e / 2 by linarith).trans_le (le_csSup ha h₂)⟩
  obtain ⟨x, hx⟩ := hne
  exact ⟨_, _, (hsub hx).1.trans (hsub hx).2, hsub.antisymm
    (IsConnected.Ioo_csInf_csSup_subset ⟨⟨x, hx⟩, hc.isPreconnected⟩ hb ha)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The shifted slices of a family are differentiable of class `N`, agree outside a compact
subset of the domain, and their differentials have all segments between them in `C`. -/
structure StripFamily.IsControlled (S : StripFamily E) (N : WithTop ℕ∞)
    (C : Set (E × (E →L[ℝ] ℝ))) : Prop where
  /-- Differentiability of the slices. -/
  contDiffOn : ∀ u ∈ Icc S.α S.β, ∀ t, ContDiffOn ℝ N (S.slice u t) S.B
  /-- The segments between differentials. -/
  segment_mem : ∀ x ∈ S.B, ∀ u ∈ Icc S.α S.β, ∀ v ∈ Icc S.α S.β, ∀ s ∈ Icc 0 S.T,
    ∀ t ∈ Icc 0 S.T, ∀ c ∈ Icc (0 : ℝ) 1,
      (x, (1 - c) • fderiv ℝ (S.slice u s) x + c • fderiv ℝ (S.slice v t) x) ∈ C
  /-- Agreement outside a compact set. -/
  exists_compact : ∃ K : Set E, IsCompact K ∧ K ⊆ S.B ∧ ∀ x ∈ S.B, x ∉ K →
    ∀ u ∈ Icc S.α S.β, ∀ v ∈ Icc S.α S.β, ∀ s t, S.slice u s x = S.slice v t x

variable [FiniteDimensional ℝ E]

/-- Near a point `y` of `E × ℝ` where the restriction of `dψ` to `E` lies in the open set `C`,
there is a controlled family whose region lies where `ψ` is negative and a lowered copy with the
same base whose region contains the traces of a neighbourhood of `y` on `E × J`, for an interval
`J` with `y.2` in its closure. -/
theorem StripFamily.exists_localisation {C : Set (E × (E →L[ℝ] ℝ))} (hC : IsOpen C)
    {N : ℕ∞} (hN : 1 ≤ N) {W : Set (E × ℝ)} (hW : IsOpen W) {ψ : E × ℝ → ℝ}
    (hψ : ContDiffOn ℝ N ψ W) {y : E × ℝ} (hy : y ∈ W) (hψy : ψ y = 0)
    (hCy : (y.1, (fderiv ℝ ψ y).comp (ContinuousLinearMap.inl ℝ E ℝ)) ∈ C)
    {O : Opens E} (hO : y.1 ∈ O) {J : Set ℝ} (hJo : IsOpen J) (hJc : J.OrdConnected)
    (hJy : y.2 ∈ closure J) :
    ∃ (S S' : StripFamily E) (V : Opens (E × ℝ)),
      S.IsControlled N C ∧ S'.IsControlled N C ∧ S.B ≤ O ∧ S'.B = S.B ∧ S'.α = S.α ∧ S'.β = S.β ∧
      S'.base = S.base ∧ S.region ≤ S'.region ∧ Ioo S.α S.β ⊆ J ∧
      (S.B : Set E) ×ˢ Icc S.α S.β ⊆ W ∧ (∀ p ∈ S.region, ψ p < 0) ∧
      y ∈ V ∧ (V : Set (E × ℝ)) ⊆ W ∧ (∀ p ∈ V, p.2 ∈ J → p ∈ S'.region) ∧
      ∀ p ∈ V, p.2 ∈ J → ψ p < 0 → p ∈ S.region := by
  have hN' : (N : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hN).ne'
  obtain ⟨x₀, u₀⟩ := y
  set D := fderiv ℝ ψ (x₀, u₀) with hD
  set ξ := D.comp (ContinuousLinearMap.inl ℝ E ℝ) with hξ
  dsimp only at hO hCy hJy
  obtain ⟨ρ, hρ, hρC⟩ := Metric.isOpen_iff.1 hC _ hCy
  -- the standard bump and the bound of its differential
  let b : ContDiffBump (0 : E) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  obtain ⟨c₀, hc₀⟩ := (b.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    ((b.contDiff (n := 1)).continuous_fderiv one_ne_zero)
  have hc₀0 : 0 ≤ c₀ := (norm_nonneg _).trans (hc₀ 0)
  set L := ρ / (2 * (1 + 6 * c₀)) with hL
  have hL0 : 0 < L := div_pos hρ (by linarith)
  have hLρ : L * (1 + 6 * c₀) < ρ := by
    rw [hL, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  -- the radius
  have hcont : ContinuousOn (fderiv ℝ ψ) W := hψ.continuousOn_fderiv_of_isOpen hW (by exact_mod_cast hN)
  have hmem : W ∩ (fderiv ℝ ψ) ⁻¹' ball D L ∩ Prod.fst ⁻¹' (O : Set E) ∈ 𝓝 (x₀, u₀) :=
    inter_mem ((hcont.isOpen_inter_preimage hW isOpen_ball).mem_nhds ⟨hy, mem_ball_self hL0⟩)
      ((O.isOpen.preimage continuous_fst).mem_nhds hO)
  obtain ⟨r₁, hr₁, hr₁W⟩ := Metric.mem_nhds_iff.1 hmem
  set r := min r₁ ρ with hr
  have hr0 : 0 < r := lt_min hr₁ hρ
  have hnhds : ∀ p ∈ ball (x₀, u₀) r, p ∈ W ∧ ‖fderiv ℝ ψ p - D‖ < L ∧ p.1 ∈ O := fun p hp => by
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hr₁W (ball_subset_ball (min_le_left _ _) hp)
    exact ⟨h₁, by simpa [dist_eq_norm] using h₂, h₃⟩
  have hdiff : ∀ p ∈ ball (x₀, u₀) r, DifferentiableAt ℝ ψ p := fun p hp =>
    (hψ.differentiableOn hN').differentiableAt (hW.mem_nhds (hnhds p hp).1)
  -- the interval
  set A := ‖D‖ with hA
  have hA0 : 0 ≤ A := norm_nonneg _
  set ru := r * L / (4 * (A + 2 * L)) with hru
  have hden : 0 < 4 * (A + 2 * L) := by linarith
  have hru0 : 0 < ru := by positivity
  have hrur : ru < r := by
    rw [hru, div_lt_iff₀ hden]
    nlinarith
  have hruA : (A + 2 * L) * ru = r * L / 4 := by
    rw [hru]
    field_simp
  obtain ⟨α, β, hαβ, hI⟩ := exists_eq_Ioo_of_isOpen (s := J ∩ Ioo (u₀ - ru) (u₀ + ru))
    (hJo.inter isOpen_Ioo) (hJc.inter ordConnected_Ioo)
    (by
      obtain ⟨v, hv₁, hv₂⟩ := mem_closure_iff.1 hJy (Ioo (u₀ - ru) (u₀ + ru)) isOpen_Ioo
        ⟨by linarith, by linarith⟩
      exact ⟨v, hv₂, hv₁⟩)
    (bddBelow_Ioo.mono inter_subset_right) (bddAbove_Ioo.mono inter_subset_right)
  have hαβu : ∀ u ∈ Icc α β, |u - u₀| ≤ ru := by
    intro u hu
    have hsub : Icc α β ⊆ Icc (u₀ - ru) (u₀ + ru) := by
      rw [← closure_Ioo hαβ.ne]
      exact closure_minimal (hI.symm.subset.trans (inter_subset_right.trans Ioo_subset_Icc_self))
        isClosed_Icc
    obtain ⟨h₁, h₂⟩ := hsub hu
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hbox : ∀ x ∈ ball x₀ r, ∀ u ∈ Icc α β, ((x, u) : E × ℝ) ∈ ball (x₀, u₀) r := by
    intro x hx u hu
    rw [← ball_prod_same]
    exact ⟨hx, by simpa [Real.dist_eq] using (hαβu u hu).trans_lt hrur⟩
  -- estimates for `ψ` on the box
  have hest : ∀ x ∈ ball x₀ r, ∀ u ∈ Icc α β, |ψ (x, u) - ξ (x - x₀)| ≤ 2 * L * r := by
    intro x hx u hu
    have h := (convex_ball (x₀, u₀) r).norm_image_sub_le_of_norm_fderiv_le' hdiff
      (fun p hp => (hnhds p hp).2.1.le) (mem_ball_self hr0) (hbox x hx u hu)
    have hn : ‖((x, u) : E × ℝ) - (x₀, u₀)‖ ≤ r := by
      simpa [dist_eq_norm] using (mem_ball.1 (hbox x hx u hu)).le
    have hsplit : D ((x, u) - (x₀, u₀)) = ξ (x - x₀) + D (0, u - u₀) := by
      rw [hξ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, ← map_add]
      simp
    have h' : |D (0, u - u₀)| ≤ A * ru := by
      refine (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ hA0)
      simpa [Prod.norm_def] using hαβu u hu
    rw [hψy, sub_zero, hsplit, Real.norm_eq_abs] at h
    have : L * ‖((x, u) : E × ℝ) - (x₀, u₀)‖ ≤ L * r := mul_le_mul_of_nonneg_left hn hL0.le
    have : A * ru ≤ L * r := by nlinarith
    rw [abs_le] at h h' ⊢
    constructor <;> linarith
  have hlipψ : ∀ x ∈ ball x₀ r, ∀ u ∈ Icc α β, ∀ v ∈ Icc α β,
      |ψ (x, u) - ψ (x, v)| ≤ (A + L) * |u - v| := by
    intro x hx u hu v hv
    have h := (convex_ball (x₀, u₀) r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) hdiff
      (C := A + L) (fun p hp => by
        linarith [norm_sub_norm_le (fderiv ℝ ψ p) D, (hnhds p hp).2.1]) (hbox x hx v hv)
      (hbox x hx u hu)
    simpa [Prod.norm_def, Real.norm_eq_abs] using h
  -- the cut-off
  let χ : E → ℝ := fun x => b (r⁻¹ • (x - x₀))
  have hχd : ContDiff ℝ N χ :=
    (b.contDiff (n := (⊤ : ℕ∞))).of_le (by exact_mod_cast le_top) |>.comp (by fun_prop)
  have hχ01 : ∀ x, χ x ∈ Icc (0 : ℝ) 1 := fun x => ⟨b.nonneg, b.le_one⟩
  have hχone : ∀ x ∈ ball x₀ (r / 2), χ x = 1 := fun x hx => b.one_of_mem_closedBall <| by
    rw [mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr0,
      inv_mul_le_iff₀ hr0, ← dist_eq_norm]
    have : dist x x₀ < r / 2 := hx
    change dist x x₀ ≤ r * (1 / 2)
    linarith
  have hχzero : ∀ x, x ∉ closedBall x₀ (3 / 4 * r) → χ x = 0 := fun x hx => b.zero_of_le_dist <| by
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr0,
      le_inv_mul_iff₀ hr0, ← dist_eq_norm]
    change r * (3 / 4) ≤ dist x x₀
    linarith [(not_le.1 hx : 3 / 4 * r < dist x x₀)]
  have hχ' : ∀ x, ‖fderiv ℝ χ x‖ ≤ c₀ / r := by
    intro x
    have h1 : HasFDerivAt (fun z : E => r⁻¹ • (z - x₀)) (r⁻¹ • ContinuousLinearMap.id ℝ E) x :=
      ((hasFDerivAt_id x).sub_const x₀).const_smul r⁻¹
    have h2 := (((b.contDiff (n := 1)).differentiable one_ne_zero)
      (r⁻¹ • (x - x₀))).hasFDerivAt.comp x h1
    rw [show χ = b ∘ fun z => r⁻¹ • (z - x₀) from rfl, h2.fderiv, div_eq_mul_inv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hc₀ _) ?_ (norm_nonneg _) hc₀0)
    refine (norm_smul_le _ _).trans ?_
    rw [norm_inv, Real.norm_eq_abs, abs_of_pos hr0]
    exact mul_le_of_le_one_right (inv_nonneg.2 hr0.le) ContinuousLinearMap.norm_id_le
  -- the family
  let f : ℝ → E → ℝ := fun u x => χ x * ψ (x, u) + (1 - χ x) * (ξ (x - x₀) + 3 * L * r)
  let B : Opens E := ⟨ball x₀ r, isOpen_ball⟩
  have hW' : ∀ x ∈ ball x₀ r, ∀ u ∈ Icc α β, ((x, u) : E × ℝ) ∈ W := fun x hx u hu =>
    (hnhds _ (hbox x hx u hu)).1
  have hfc : ContinuousOn (fun p : E × ℝ => f p.2 p.1) ((B : Set E) ×ˢ Icc α β) := by
    have hψc : ContinuousOn ψ ((B : Set E) ×ˢ Icc α β) :=
      hψ.continuousOn.mono fun p hp => hW' p.1 hp.1 p.2 hp.2
    have := hχd.continuous
    exact ((this.comp continuous_fst).continuousOn.mul hψc).add (by fun_prop)
  have hlip : ∀ x ∈ B, ∀ u ∈ Icc α β, ∀ v ∈ Icc α β,
      |f u x - f v x| ≤ (A + L) * |u - v| * χ x := by
    intro x hx u hu v hv
    rw [show f u x - f v x = χ x * (ψ (x, u) - ψ (x, v)) by ring, abs_mul, abs_of_nonneg (hχ01 x).1,
      mul_comm]
    exact mul_le_mul_of_nonneg_right (hlipψ x hx u hu v hv) (hχ01 x).1
  have hlen : β - α ≤ 2 * ru := by
    have h₁ := abs_le.1 (hαβu α ⟨le_rfl, hαβ.le⟩)
    have h₂ := abs_le.1 (hαβu β ⟨hαβ.le, le_rfl⟩)
    linarith
  have hsmall : (A + L) * (β - α) ≤ L * r / 2 := by nlinarith
  have hLr : 0 < L * r := mul_pos hL0 hr0
  let S : StripFamily E :=
    { B := B
      χ := χ
      f := f
      α := α
      β := β
      M := A + L
      T := L * r
      α_lt_β := hαβ
      M_nonneg := by linarith
      T_pos := hLr
      small := hsmall
      χ_nonneg := fun x _ => (hχ01 x).1
      continuousOn_χ := hχd.continuous.continuousOn
      continuousOn_f := hfc
      lipschitz := hlip }
  let S' : StripFamily E :=
    { S with
      f := fun u x => f u x - L * r * χ x
      T := 2 * (L * r)
      T_pos := by linarith
      small := hsmall.trans (by linarith)
      continuousOn_f := hfc.sub
        ((hχd.continuous.comp continuous_fst).continuousOn.const_smul (L * r))
      lipschitz := fun x hx u hu v hv => by
        rw [sub_sub_sub_cancel_right]
        exact hlip x hx u hu v hv }
  -- the slices
  let sl : ℝ → ℝ → E → ℝ := fun u c x => f u x + c * χ x
  have hsl' : ∀ u t, S'.slice u t = sl u (t - L * r) := fun u t => funext fun x => by
    simp only [StripFamily.slice, sl, S', S]
    ring
  have hsld : ∀ u ∈ Icc α β, ∀ c, ContDiffOn ℝ N (sl u c) B := by
    intro u hu c
    have h1 : ContDiffOn ℝ N (fun x => ψ (x, u)) B :=
      hψ.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun x hx => hW' x hx u hu
    exact ((hχd.contDiffOn.mul h1).add ((contDiff_const.sub hχd).contDiffOn.mul
      (by fun_prop))).add (contDiffOn_const.mul hχd.contDiffOn)
  have hslb : ∀ x ∈ B, ∀ u ∈ Icc α β, ∀ c, |c| ≤ L * r →
      fderiv ℝ (sl u c) x ∈ ball ξ ρ := by
    intro x hx u hu c hc
    set ψ' := (fderiv ℝ ψ (x, u)).comp (ContinuousLinearMap.inl ℝ E ℝ) with hψ'
    set χ' := fderiv ℝ χ x with hχ'def
    have hdψ : HasFDerivAt (fun z : E => ψ (z, u)) ψ' x :=
      (hdiff _ (hbox x hx u hu)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).prodMk (hasFDerivAt_const u x))
    have hdχ : HasFDerivAt χ χ' x := ((hχd.differentiable hN') x).hasFDerivAt
    have hlin : HasFDerivAt (fun z : E => ξ (z - x₀) + 3 * L * r) ξ x := by
      simpa using (ξ.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀)).add_const (3 * L * r)
    have hd := ((hdχ.mul hdψ).add ((hdχ.const_sub 1).mul hlin)).add (hdχ.const_mul c)
    have hd' : HasFDerivAt (sl u c)
        (χ x • ψ' + ψ (x, u) • χ' + ((1 - χ x) • ξ + (ξ (x - x₀) + 3 * L * r) • -χ') + c • χ') x :=
      hd
    rw [hd'.fderiv, mem_ball, dist_eq_norm]
    set φ := ξ (x - x₀) + 3 * L * r
    have heq : χ x • ψ' + ψ (x, u) • χ' + ((1 - χ x) • ξ + φ • -χ') + c • χ' - ξ =
        χ x • (ψ' - ξ) + (ψ (x, u) - φ + c) • χ' := by
      module
    rw [heq]
    have h₁ : ‖χ x • (ψ' - ξ)‖ ≤ L := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ01 x).1]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hχ01 x).2).trans ?_
      rw [hψ', hξ, ← ContinuousLinearMap.sub_comp]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ E ℝ)).trans
          (hnhds _ (hbox x hx u hu)).2.1.le)
    have h₂ : |ψ (x, u) - φ + c| ≤ 6 * L * r := by
      have := abs_le.1 (hest x hx u hu)
      have := abs_le.1 hc
      rw [abs_le]
      constructor <;> linarith
    have h₃ : ‖(ψ (x, u) - φ + c) • χ'‖ ≤ 6 * L * r * (c₀ / r) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul h₂ (hχ' x) (norm_nonneg _) (by positivity)
    have h₄ : 6 * L * r * (c₀ / r) = 6 * L * c₀ := by field_simp
    calc ‖χ x • (ψ' - ξ) + (ψ (x, u) - φ + c) • χ'‖ ≤ L + 6 * L * c₀ :=
          (norm_add_le _ _).trans (by linarith)
      _ < ρ := by linarith
  have hseg : ∀ x ∈ B, ∀ η ∈ ball ξ ρ, ∀ η' ∈ ball ξ ρ, ∀ c ∈ Icc (0 : ℝ) 1,
      (x, (1 - c) • η + c • η') ∈ C := by
    intro x hx η hη η' hη' c hc
    refine hρC ?_
    rw [← ball_prod_same]
    exact ⟨ball_subset_ball (min_le_right _ _) hx,
      (convex_ball ξ ρ) hη hη' (by linarith [hc.2]) hc.1 (by ring)⟩
  have hK : IsCompact (closedBall x₀ (3 / 4 * r)) := isCompact_closedBall _ _
  have hKB : closedBall x₀ (3 / 4 * r) ⊆ (B : Set E) :=
    closedBall_subset_ball (by linarith)
  have hagree : ∀ x, x ∉ closedBall x₀ (3 / 4 * r) → ∀ u c v d, sl u c x = sl v d x :=
    fun x hx u c v d => by simp [sl, f, hχzero x hx]
  have hctrl : S.IsControlled N C :=
    ⟨fun u hu t => hsld u hu t, fun x hx u hu v hv s hs t ht => hseg x hx _
        (hslb x hx u hu s (abs_le.2 ⟨by linarith [hs.1], hs.2⟩)) _
        (hslb x hx v hv t (abs_le.2 ⟨by linarith [ht.1], ht.2⟩)),
      _, hK, hKB, fun x _ hx u _ v _ s t => hagree x hx u s v t⟩
  have hctrl' : S'.IsControlled N C := by
    refine ⟨fun u hu t => (hsl' u t).symm ▸ hsld u hu _, fun x hx u hu v hv s hs t ht => ?_,
      _, hK, hKB, fun x _ hx u _ v _ s t => ?_⟩
    · rw [hsl', hsl']
      have : S'.T = 2 * (L * r) := rfl
      exact hseg x hx _ (hslb x hx u hu _ (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)) _
        (hslb x hx v hv _ (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    · rw [hsl', hsl']
      exact hagree x hx u _ v _
  have hbase : S'.base = S.base := by
    show below B (S'.slice α (2 * (L * r))) = below B (S.slice α (L * r))
    rw [hsl', show (2 * (L * r) - L * r) = L * r by ring]
    rfl
  have hge : ∀ p : E × ℝ, p ∈ slab B α β → ψ p ≤ f p.2 p.1 := by
    intro p hp
    have h := abs_le.1 (hest p.1 hp.1 p.2 (Ioo_subset_Icc_self hp.2))
    have : 0 ≤ (1 - χ p.1) * (ξ (p.1 - x₀) + 3 * L * r - ψ p) :=
      mul_nonneg (by linarith [(hχ01 p.1).2]) (by linarith [h.2])
    simp only [f]
    linarith
  -- the neighbourhood
  have hVc : ContinuousOn ψ (ball x₀ (r / 2) ×ˢ Ioo (u₀ - ru) (u₀ + ru)) :=
    hψ.continuousOn.mono fun p hp => (hnhds p (by
      rw [show p = (p.1, p.2) from rfl, ← ball_prod_same]
      exact ⟨ball_subset_ball (by linarith) hp.1, by
        rw [mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hp.2.1, hp.2.2]⟩)).1
  let V : Opens (E × ℝ) := ⟨_, hVc.isOpen_inter_preimage (isOpen_ball.prod isOpen_Ioo)
    (isOpen_Iio (a := L * r))⟩
  have hVp : ∀ p ∈ V, p.2 ∈ J → p ∈ slab B α β ∧ f p.2 p.1 = ψ p := by
    rintro p ⟨⟨hp₁, hp₂⟩, -⟩ hpJ
    refine ⟨⟨ball_subset_ball (by linarith) hp₁, hI ▸ ⟨hpJ, hp₂⟩⟩, ?_⟩
    simp [f, hχone p.1 hp₁]
  refine ⟨S, S', V, hctrl, hctrl', fun x hx => ?_, rfl, rfl, rfl, hbase, ?_, fun u hu => ?_,
    fun p hp => hW' p.1 hp.1 p.2 hp.2, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hnhds (x, u₀) (by rw [← ball_prod_same]; exact ⟨hx, mem_ball_self hr0⟩)).2.2
  · intro p hp
    obtain ⟨hps, hpf⟩ := S.mem_region.1 hp
    refine S'.mem_region.2 ⟨hps, ?_⟩
    show f p.2 p.1 - L * r * χ p.1 < 0
    linarith [mul_nonneg hLr.le (hχ01 p.1).1]
  · exact (hI.symm.subset hu).1
  · intro p hp
    obtain ⟨hps, hpf⟩ := S.mem_region.1 hp
    exact (hge p hps).trans_lt hpf
  · exact ⟨⟨mem_ball_self (by linarith), by linarith, by linarith⟩, by simpa [hψy] using hLr⟩
  · rintro p ⟨⟨hp₁, hp₂⟩, -⟩
    refine (hnhds p ?_).1
    rw [show p = (p.1, p.2) from rfl, ← ball_prod_same]
    exact ⟨ball_subset_ball (by linarith) hp₁, by
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hp₂.1, hp₂.2]⟩
  · intro p hp hpJ
    obtain ⟨hps, hpf⟩ := hVp p hp hpJ
    refine S'.mem_region.2 ⟨hps, ?_⟩
    show f p.2 p.1 - L * r * χ p.1 < 0
    rw [hpf, hχone p.1 hp.1.1, mul_one]
    linarith [show ψ p < L * r from hp.2]
  · intro p hp hpJ hneg
    obtain ⟨hps, hpf⟩ := hVp p hp hpJ
    exact S.mem_region.2 ⟨hps, show f p.2 p.1 < 0 from hpf ▸ hneg⟩

end Microlocal.Estimates
