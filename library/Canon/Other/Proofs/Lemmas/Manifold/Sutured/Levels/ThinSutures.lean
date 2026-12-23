import Canon.Other.Proofs.Lemmas.Manifold.ConstrainedBand
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.AdaptedFlows
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.ChildSlab
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.CutPath

/-!
# The sutures of thin children on a level

If a level crosses the sutures and the rim transversally and misses their common points, it crosses
the sutures of all thin children transversally: near a suture of the piece those of the cuts follow
it, and near the rim they are given by a function with an invertible differential.

## Main results

* `Canon.Sutured.Piece.IsSheet.eventually_sutures_transverse`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ} {z : N → ℝ}

/-- The differentials of weight, suture function of the cut and `z` take all values at once. -/
private def CrossesCut (P : Piece N) (φ : N → ℂ) (z : N → ℝ) (y : N) : Prop :=
  ∀ a b c : ℝ, ∃ w : TangentSpace (𝓡 3) y, mvfderiv (𝓡 3) (P.cutHeight φ 0) y w = a ∧
    mvfderiv (𝓡 3) (P.cutSign φ) y w = b ∧ mvfderiv (𝓡 3) z y w = c

/-- The weight takes a given value on the film. -/
private theorem solve_weight {g h s u v a β : ℝ} (hg : g ≠ 0) (hcut : g * s = h * v) :
    g * (a / g - 2 * s / u * β) + h * (2 * v / u * β) = a := by
  rw [mul_sub, mul_div_cancel₀ _ hg]
  linear_combination (-2 * β / u) * hcut

/-- The suture function of the cut takes a given value on the film. -/
private theorem solve_sign {g h s u v a b c s₁ s₂ s₃ β q : ℝ} (hv : v ≠ 0) (hu : u ≠ 0)
    (hu1 : 1 + u ≠ 0) (hq : q = 2 * v / (1 + u)) (hg : g = v * q) (hh : h = q * s)
    (hβ : β * (q * s₂ + 2 * s / (u * (1 + u)) - 2 * s / u * (q * s₁ - 1)) =
      b / v - (q * s₁ - 1) * (a / g) - q * c * s₃) :
    g * ((a / g - 2 * s / u * β) * s₁ + β * s₂ + c * s₃) + s * (2 * v / u * β) -
      (h * β + v * (a / g - 2 * s / u * β)) = b := by
  generalize a / g = t at hβ ⊢
  have key : b = v * (β * (q * s₂ + 2 * s / (u * (1 + u)) - 2 * s / u * (q * s₁ - 1)) +
      (q * s₁ - 1) * t + q * c * s₃) := by
    rw [hβ]
    field_simp
    ring
  rw [key, hg, hh, hq]
  field_simp
  ring

omit [IsManifold (𝓡 3) ∞ N] in
/-- The differential of the suture function of the cut. -/
private theorem IsSheet.mvfderiv_cutSign (hφ : P.IsSheet φ) (y : N)
    (v : TangentSpace (𝓡 3) y) :
    mvfderiv (𝓡 3) (P.cutSign φ) y v = cutGauge φ y * mvfderiv (𝓡 3) P.sign y v +
      P.sign y * mvfderiv (𝓡 3) (cutGauge φ) y v -
      (P.height y * mvfderiv (𝓡 3) (fun p => (φ p).im) y v +
        (φ y).im * mvfderiv (𝓡 3) P.height y v) := by
  have hg := ((contMDiff_cutGauge hφ.contMDiff) y).mdifferentiableAt (by simp : ∞ ≠ 0)
  have hh := (P.isCompactSide.contMDiff y).mdifferentiableAt (by simp : ∞ ≠ 0)
  have hs := (P.contMDiff_sign y).mdifferentiableAt (by simp : ∞ ≠ 0)
  have hv := (hφ.contMDiff_im y).mdifferentiableAt (by simp : ∞ ≠ 0)
  rw [show P.cutSign φ = fun x => cutGauge φ x * P.sign x - P.height x * (φ x).im from rfl,
    mvfderiv_fun_sub (g := fun x => cutGauge φ x * P.sign x)
      (g' := fun x => P.height x * (φ x).im) (hg.mul hs) (hh.mul hv),
    mvfderiv_fun_mul hg hs, mvfderiv_fun_mul hh hv]
  simp

/-- Near a suture off the sheet the crossing holds. -/
private theorem IsSheet.eventually_crosses_of_suture (hφ : P.IsSheet φ)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) {p : N} (hp : p ∈ P.sutures) (hp1 : φ p ≠ 1)
    (hsur : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, P.sign y, z y)) p)) :
    ∀ᶠ y in 𝓝 p, CrossesCut P φ z y := by
  have hC := contMDiff_cutHeight (P := P) hφ.contMDiff 0
  have hR := contMDiff_cutSign (P := P) hφ.contMDiff
  have hd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ y,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f y := fun hf y => (hf y).mdifferentiableAt (by simp)
  have hg : cutGauge φ p ≠ 0 := fun h =>
    hp1 (sub_eq_zero.1 (Complex.normSq_eq_zero.1 h))
  refine (eventually_surjective_mfderiv (hC.prodMk_space (hR.prodMk_space hz)) ?_).mono
    fun y hy a b c => exists_mfderiv_triple (hd hC y) (hd hR y) (hd hz y) hy a b c
  rintro ⟨a, b, c⟩
  obtain ⟨w, h1, h2, h3⟩ := exists_mfderiv_triple (hd P.isCompactSide.contMDiff p)
    (hd P.contMDiff_sign p) (hd hz p) hsur (a / cutGauge φ p)
    ((b + (φ p).im * (a / cutGauge φ p)) / cutGauge φ p) c
  refine ⟨w, (mfderiv_pair_apply (hd hC p) ((hd hR p).prodMk_space (hd hz p)) w).trans
    (Prod.ext ?_ ((mfderiv_pair_apply (hd hR p) (hd hz p) w).trans (Prod.ext ?_ h3)))⟩
  · show mvfderiv (𝓡 3) (P.cutHeight φ 0) p w = a
    rw [hφ.mvfderiv_cutHeight, show mvfderiv (𝓡 3) P.height p w = _ from h1,
      show P.height p = 0 from hp.1, zero_mul, add_zero, mul_div_cancel₀ _ hg]
  · show mvfderiv (𝓡 3) (P.cutSign φ) p w = b
    rw [hφ.mvfderiv_cutSign, show mvfderiv (𝓡 3) P.height p w = _ from h1,
      show mvfderiv (𝓡 3) P.sign p w = _ from h2, show P.height p = 0 from hp.1,
      show P.sign p = 0 from hp.2, mul_div_cancel₀ _ hg]
    ring

variable [T2Space N]

/-- Near a point of the rim off the sutures the crossing holds on the films. -/
private theorem IsSheet.eventually_crosses_of_rim (hφ : P.IsSheet φ)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) {p : N} (hp : p ∈ P.rim φ) (hs : P.sign p ≠ 0)
    (hsur : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, (φ y).im, z y)) p)) :
    ∀ᶠ y in 𝓝 p, 0 < cutGauge φ y * P.height y → P.cutSign φ y = 0 → CrossesCut P φ z y := by
  have hh := P.isCompactSide.contMDiff
  have hv := hφ.contMDiff_im
  have hS := P.contMDiff_sign
  have hd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ y,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f y := fun hf y => (hf y).mdifferentiableAt (by simp)
  -- fields dual to height, sheet and level
  have hfield : ∀ t : ℝ × ℝ × ℝ, ∃ (Y : (y : N) → TangentSpace (𝓡 3) y) (V : Set N),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y ↦ (⟨y, Y y⟩ : TangentBundle (𝓡 3) N)) ∧
      IsOpen V ∧ p ∈ V ∧ ∀ y ∈ V, mvfderiv (𝓡 3) P.height y (Y y) = t.1 ∧
        mvfderiv (𝓡 3) (fun q => (φ q).im) y (Y y) = t.2.1 ∧
        mvfderiv (𝓡 3) z y (Y y) = t.2.2 := fun t => by
    obtain ⟨Y, K, V, hY, -, -, hV, hpV, -, hYV⟩ := exists_field_mfderiv_eq isOpen_univ
      (hh.prodMk_space (hv.prodMk_space hz)).contMDiffOn (isCompact_singleton (x := p))
      (subset_univ _) (fun y hy => hy ▸ hsur) t
    refine ⟨Y, V, hY, hV, hpV rfl, fun y hy => ?_⟩
    have e := (mfderiv_pair_apply (hd hh y) ((hd hv y).prodMk_space (hd hz y)) (Y y)).symm.trans
      (hYV y hy)
    have e' := (mfderiv_pair_apply (hd hv y) (hd hz y) (Y y)).symm.trans (congrArg Prod.snd e)
    exact ⟨congrArg Prod.fst e, congrArg Prod.fst e', congrArg Prod.snd e'⟩
  obtain ⟨Y₁, V₁, hY₁, hV₁, hp₁, h₁⟩ := hfield (1, 0, 0)
  obtain ⟨Y₂, V₂, hY₂, hV₂, hp₂, h₂⟩ := hfield (0, 1, 0)
  obtain ⟨Y₃, V₃, -, hV₃, hp₃, h₃⟩ := hfield (0, 0, 1)
  let u : N → ℝ := fun y => (φ y).re
  let v : N → ℝ := fun y => (φ y).im
  set q : N → ℝ := fun y => 2 * v y / (1 + u y)
  set D : N → ℝ := fun y => q y * mvfderiv (𝓡 3) P.sign y (Y₂ y) +
    2 * P.sign y / (u y * (1 + u y)) -
    2 * P.sign y / u y * (q y * mvfderiv (𝓡 3) P.sign y (Y₁ y) - 1)
  have hu : u p = 1 := by simp [u, hp.2]
  have hD : ContinuousAt D p := by
    have hcu : ContinuousAt u p :=
      (Complex.continuous_re.comp hφ.contMDiff.continuous).continuousAt
    have hcv : ContinuousAt v p := hv.continuous.continuousAt
    have hcs : ContinuousAt P.sign p := hS.continuous.continuousAt
    have hq : ContinuousAt q p :=
      (continuousAt_const.mul hcv).div (continuousAt_const.add hcu) (by norm_num [hu])
    have hY : ∀ {Y : (y : N) → TangentSpace (𝓡 3) y},
        ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y ↦ (⟨y, Y y⟩ : TangentBundle (𝓡 3) N)) →
        ContinuousAt (fun y => mvfderiv (𝓡 3) P.sign y (Y y)) p := fun hY =>
      (continuousOn_mfderiv_apply isOpen_univ hS.contMDiffOn hY.contMDiffOn).continuousAt univ_mem
    exact ((hq.mul (hY hY₂)).add ((continuousAt_const.mul hcs).div
      (hcu.mul (continuousAt_const.add hcu)) (by norm_num [hu]))).sub
        (((continuousAt_const.mul hcs).div hcu (by simp [hu])).mul
          ((hq.mul (hY hY₁)).sub continuousAt_const))
  have hD0 : D p ≠ 0 := by
    simp only [D, q, hu, show v p = 0 by simp [v, hp.2], mul_zero, zero_div, zero_mul, zero_add,
      zero_sub, mul_neg, mul_one, sub_neg_eq_add, one_mul, div_one, one_add_one_eq_two]
    intro h
    exact hs (by linarith)
  filter_upwards [hD.eventually_ne hD0, hV₁.mem_nhds hp₁, hV₂.mem_nhds hp₂, hV₃.mem_nhds hp₃,
    ((Complex.continuous_re.comp hφ.contMDiff.continuous).tendsto p).eventually_const_lt
      (show (0 : ℝ) < (φ p).re by simp [hp.2])] with y hDy hy₁ hy₂ hy₃ hu0 hpos hcut a b c
  have hu0' : 0 < u y := hu0
  have hhy : 0 < P.height y := pos_of_mul_pos_right hpos (Complex.normSq_nonneg _)
  have hg : 0 < cutGauge φ y := pos_of_mul_pos_left hpos hhy.le
  have hvy : v y ≠ 0 := fun h => hg.ne' (by
    simp [cutGauge, hφ.eq_one_of_im_eq_zero hhy.le h hu0'.le])
  have hu1 : 1 + u y ≠ 0 := by linarith
  have hgv : cutGauge φ y = 2 * v y * v y / (1 + u y) := by
    have hn : u y * u y + v y * v y = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hφ.norm_eq_one y hhy.le, one_pow]
    rw [eq_div_iff hu1]
    simp only [cutGauge, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, sub_zero, u, v] at hn ⊢
    linear_combination ((φ y).re - 1) * hn
  have hhv : P.height y = q y * P.sign y := by
    have : cutGauge φ y * P.sign y - P.height y * v y = 0 := hcut
    rw [hgv] at this
    refine mul_left_cancel₀ hvy ?_
    simp only [q]
    linear_combination -this
  set β : ℝ := (b / v y - (q y * mvfderiv (𝓡 3) P.sign y (Y₁ y) - 1) * (a / cutGauge φ y) -
    q y * c * mvfderiv (𝓡 3) P.sign y (Y₃ y)) / D y with hβ
  set α : ℝ := a / cutGauge φ y - 2 * P.sign y / u y * β with hα
  obtain ⟨a1, a2, a3⟩ := h₁ y hy₁
  obtain ⟨b1, b2, b3⟩ := h₂ y hy₂
  obtain ⟨c1, c2, c3⟩ := h₃ y hy₃
  simp only at a1 a2 a3 b1 b2 b3 c1 c2 c3
  have hβ' : β * D y = b / v y - (q y * mvfderiv (𝓡 3) P.sign y (Y₁ y) - 1) * (a / cutGauge φ y) -
      q y * c * mvfderiv (𝓡 3) P.sign y (Y₃ y) := div_mul_cancel₀ _ hDy
  refine ⟨α • Y₁ y + β • Y₂ y + c • Y₃ y, ?_, ?_, ?_⟩
  · rw [hφ.mvfderiv_cutHeight, hφ.mvfderiv_cutGauge hhy hu0'.ne']
    simp only [map_add, map_smul, smul_eq_mul, a1, a2, b1, b2, c1, c2, mul_one, mul_zero, add_zero,
      zero_add]
    exact solve_weight hg.ne' (sub_eq_zero.1 hcut)
  · rw [hφ.mvfderiv_cutSign, hφ.mvfderiv_cutGauge hhy hu0'.ne']
    simp only [map_add, map_smul, smul_eq_mul, a1, a2, b1, b2, c1, c2, mul_one, mul_zero, add_zero,
      zero_add]
    exact solve_sign hvy hu0'.ne' hu1 rfl (hgv.trans (by ring)) hhv hβ'
  · simp [map_add, map_smul, a3, b3, c3]

variable [SigmaCompactSpace N]

/-- Thin children meet a level in their sutures transversally. -/
theorem IsSheet.eventually_sutures_transverse (hφ : P.IsSheet φ)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) {c : ℝ}
    (hrim : ∀ x, P.height x = 0 → φ x = 1 → z x = c → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, (φ y).im, z y)) x))
    (hst : ∀ x, P.height x = 0 → P.sign x = 0 → z x = c → Surjective
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, z y)) x))
    (hoff : ∀ x, P.height x = 0 → P.sign x = 0 → φ x = 1 → z x ≠ c) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ P', P.IsChildOfWidth φ ε P' →
      ∀ x, P'.height x = 0 → P'.sign x = 0 → z x = c → Surjective
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P'.height y, P'.sign y, z y)) x) := by
  set u : N → ℝ := fun y => cutGauge φ y * P.height y
  set G : Set N := interior {y | 0 < u y → P.cutSign φ y = 0 → CrossesCut P φ z y}
  have hK : IsCompact ((P.side ∩ z ⁻¹' {c}) \ G) :=
    (P.isCompact_side.inter_right (isClosed_singleton.preimage hz.continuous)).diff isOpen_interior
  have hpos : ∀ p ∈ (P.side ∩ z ⁻¹' {c}) \ G, 0 < u p := by
    rintro p ⟨⟨hside, hzp⟩, hG⟩
    refine (mul_nonneg (Complex.normSq_nonneg _) hside).lt_of_ne' fun h0 =>
      hG (mem_interior_iff_mem_nhds.2 ?_)
    by_cases hs : p ∈ P.sutures
    · filter_upwards [hφ.eventually_crosses_of_suture hz hs (fun h1 => hoff p hs.1 hs.2 h1 hzp)
        (hst p hs.1 hs.2 hzp)] with y hy _ _
      exact hy
    by_cases hr : p ∈ P.rim φ
    · exact hφ.eventually_crosses_of_rim hz hr (fun h => hs ⟨hr.1, h⟩) (hrim p hr.1 hr.2 hzp)
    · filter_upwards
        [((continuous_const (y := (0 : ℝ))).prodMk continuous_id).continuousAt.eventually
        (hφ.isSheetFamily.eventually_cutSign_ne_zero (p := (0, p)) hside h0
          (fun h => h.elim hs hr))] with y hy hu0 hcut
      exact absurd hcut (hy hu0)
  obtain ⟨m, hm, hmin⟩ := hK.exists_forall_le' (f := u)
    (((Complex.continuous_normSq.comp (hφ.contMDiff.continuous.sub continuous_const)).mul
      P.continuous_height)).continuousOn hpos
  refine ⟨m / 2, half_pos hm, fun ε hε P' hc x hx hs hzx => ?_⟩
  obtain ⟨hxe, hxs⟩ := hc.sutures_eq.le (show x ∈ P'.sutures from ⟨hx, hs⟩)
  have hux : u x = ε := sub_eq_zero.1 (hc.edge_eq.le hxe).2
  have hxG : x ∈ G := by
    by_contra hG
    have := hmin x ⟨⟨show (0 : ℝ) ≤ P.height x from
      le_of_lt (hc.side_subset (hc.edge_eq.le hxe).1).1, hzx⟩, hG⟩
    linarith [hε.1, hε.2]
  obtain ⟨Q, U, C, -, hsets, hC, hU, hEU, hQh, hQs⟩ := hc.exists_sameSets hφ
  have hxQ : x ∈ Q.sutures := by rw [hsets.sutures_eq]; exact ⟨hx, hs⟩
  refine hsets.symm.surjective_sutures hxQ hz ?_
  rintro ⟨a, b, d⟩
  obtain ⟨w, h1, h2, h3⟩ :=
    interior_subset hxG (hux.symm ▸ hε.1) hxs a (b / C) d
  have hd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x := fun hf => (hf x).mdifferentiableAt (by simp)
  have hxU : x ∈ U := hEU hxQ.1
  refine ⟨w, (mfderiv_pair_apply (hd Q.isCompactSide.contMDiff)
    ((hd Q.contMDiff_sign).prodMk_space (hd hz)) w).trans (Prod.ext ?_
      ((mfderiv_pair_apply (hd Q.contMDiff_sign) (hd hz) w).trans (Prod.ext ?_ h3)))⟩
  · show mvfderiv (𝓡 3) Q.height x w = a
    have he : mvfderiv (𝓡 3) Q.height x = mvfderiv (𝓡 3) (P.cutHeight φ ε) x := by
      simp only [mvfderiv, (hQh.eventuallyEq_of_mem (hU.mem_nhds hxU)).mfderiv_eq]
      rfl
    rw [he, hφ.mvfderiv_cutHeight, ← hφ.mvfderiv_cutHeight 0]
    exact h1
  · show mvfderiv (𝓡 3) Q.sign x w = b
    have he : mvfderiv (𝓡 3) Q.sign x = mvfderiv (𝓡 3) (fun y => C * P.cutSign φ y) x := by
      simp only [mvfderiv, (hQs.eventuallyEq_of_mem (hU.mem_nhds hxU)).mfderiv_eq]
      rfl
    rw [he, mvfderiv_fun_mul (f := fun _ : N => C) mdifferentiableAt_const
      (hd (contMDiff_cutSign hφ.contMDiff)), mvfderiv_const]
    simp [h2, mul_div_cancel₀ _ hC.ne']

end Canon.Sutured.Piece

end
