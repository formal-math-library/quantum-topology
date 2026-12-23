import Canon.Other.Proofs.Lemmas.Manifold.CompactCutoff
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.BoxExtension
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.SameSigns
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.BoxShrink
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials

/-!
# Blending a piece to the formulas of a straight cap

A sheet is an angle of the level near the cylinders of the handles of a filling. In charts shrunk
into that neighbourhood the height, the suture function and the sheet are blended to the formulas,
with the signs kept on the edge and the suture function more than one in size where it is blended.

## Main definitions

* `Canon.Sutured.IsStraightBlend`

## Main results

* `Canon.Sutured.IsFilling.exists_straightBlend`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- A blend of two numbers above a bound is above it. -/
private theorem lt_blend {a b r w : ℝ} (ha : r < a) (hb : r < b) (hw : w ∈ Icc (0 : ℝ) 1) :
    r < w * a + (1 - w) * b :=
  convex_Ioi r (show a ∈ Ioi r from ha) (show b ∈ Ioi r from hb) hw.1 (sub_nonneg.2 hw.2)
    (add_sub_cancel w 1)

/-- A blend of two numbers below a bound is below it. -/
private theorem blend_lt {a b r w : ℝ} (ha : a < r) (hb : b < r) (hw : w ∈ Icc (0 : ℝ) 1) :
    w * a + (1 - w) * b < r :=
  convex_Iio r (show a ∈ Iio r from ha) (show b ∈ Iio r from hb) hw.1 (sub_nonneg.2 hw.2)
    (add_sub_cancel w 1)

/-! ### Differentials -/

section Differentials

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Submersions and regular functions are seen through maps with bijective differential. -/
theorem mfderiv_comp_bijective_iff {h : X → M} {f : M → V} {x : X}
    (hh : MDifferentiableAt 𝓘(ℝ, E) (𝓡 3) h x)
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) f (h x))
    (hb : Bijective (mfderiv 𝓘(ℝ, E) (𝓡 3) h x)) :
    (Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (f ∘ h) x) ↔
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) f (h x))) ∧
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (f ∘ h) x ≠ 0 ↔ mfderiv (𝓡 3) 𝓘(ℝ, V) f (h x) ≠ 0) := by
  rw [mfderiv_comp x hf hh]
  refine ⟨⟨fun hs => Surjective.of_comp hs, fun hs => hs.comp hb.2⟩, not_congr ⟨fun h0 => ?_,
    fun h0 => by rw [h0]; exact ContinuousLinearMap.zero_comp _⟩⟩
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨u, rfl⟩ := hb.2 v
  exact DFunLike.congr_fun h0 u

end Differentials

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A blend of a regular function with one of the same signs is regular at a common zero, if the
other is regular where it has all the weight. -/
private theorem mfderiv_blend_ne_zero [IsManifold (𝓡 3) ∞ N] {a f g : N → ℝ} {x : N}
    (ha : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ a x) (hf : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f x)
    (hg : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ g x) (hax : a x ∈ Icc (0 : ℝ) 1) (hf0 : f x = 0)
    (hg0 : g x = 0) (hsign : ∀ᶠ y in 𝓝 x, 0 < g y → 0 ≤ f y)
    (hgd : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0)
    (hfd : a x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => a y * f y + (1 - a y) * g y) x ≠ 0 := by
  set b : N → ℝ := fun y => a y * f y + (1 - a y) * g y with hbdef
  have hb : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ b x :=
    (ha.mul hf).add ((contMDiffAt_const.sub ha).mul hg)
  let db : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) b x
  let df : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x
  let dg : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x
  have key : ∀ v, db v = a x * df v + (1 - a x) * dg v ∧ (0 < dg v → 0 ≤ df v) := fun v => by
    obtain ⟨c, hc0, hcc, hc⟩ := exists_curve_hasDerivAt x v
    obtain ⟨d, hA⟩ : ∃ d : ℝ, HasDerivAt (a ∘ c) d 0 := ⟨_, hc a (ha.mdifferentiableAt (by simp))⟩
    have hF : HasDerivAt (f ∘ c) (df v) 0 := hc f (hf.mdifferentiableAt (by simp))
    have hG : HasDerivAt (g ∘ c) (dg v) 0 := hc g (hg.mdifferentiableAt (by simp))
    have hB : HasDerivAt (b ∘ c) (db v) 0 := hc b (hb.mdifferentiableAt (by simp))
    refine ⟨hB.unique ?_, fun hv => ?_⟩
    · refine (((hA.mul hF).add ((hA.const_sub 1).mul hG)).congr_deriv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun t => rfl)
      simp only [comp_apply, hc0, hf0, hg0, mul_zero, zero_add]
    · have hm : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun t ht => ne_of_gt ht
      refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hF).mono_left hm) ?_
      filter_upwards [((hasDerivAt_iff_tendsto_slope.1 hG).mono_left hm).eventually
        (eventually_gt_nhds hv), (hcc.tendsto.mono_left nhdsWithin_le_nhds).eventually
          (hc0.symm ▸ hsign), self_mem_nhdsWithin] with t ht ht' (ht0 : 0 < t)
      simp only [slope_def_field, comp_apply, hc0, hf0, hg0, sub_zero] at ht ⊢
      exact div_nonneg (ht' ((div_pos_iff_of_pos_right ht0).1 ht)) ht0.le
  intro h0
  have hdb : db = 0 := h0
  obtain ⟨u, hu⟩ : ∃ u, 0 < dg u := by
    obtain ⟨u, hu⟩ : ∃ u, dg u ≠ 0 := by
      by_contra! hall
      exact hgd (ContinuousLinearMap.ext hall)
    rcases hu.lt_or_gt with h' | h'
    exacts [⟨-u, by rw [map_neg]; linarith⟩, ⟨u, h'⟩]
  have h1 := (key u).1
  simp only [hdb, zero_apply] at h1
  have hax1 : a x = 1 := by
    nlinarith [mul_nonneg hax.1 ((key u).2 hu), hax.2, hu]
  refine hfd hax1 (ContinuousLinearMap.ext fun v => ?_)
  have h2 := (key v).1
  rw [hdb, hax1, one_mul, sub_self, zero_mul, add_zero] at h2
  exact h2.symm

/-- On the cylinder the squared radius less one and the level are independent. -/
private theorem surjective_fderiv_cylinder {q : ℂ × ℝ} (hq : ‖q.1‖ = 1) :
    Surjective (fderiv ℝ (fun p : ℂ × ℝ => (‖p.1‖ ^ 2 - 1, p.2)) q) := by
  have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).norm_sq.sub_const (1 : ℝ)).prodMk
    (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
  rw [h1.fderiv]
  rintro ⟨u, v⟩
  refine ⟨((u / 2) • q.1, v), ?_⟩
  simp only [ContinuousLinearMap.prod_apply, smul_apply,
    ContinuousLinearMap.coe_comp, comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', innerSL_apply_apply, inner_smul_right,
    real_inner_self_eq_norm_sq, hq]
  norm_num [mul_div_cancel₀]

/-- The squared radius less one is regular on the cylinder. -/
private theorem fderiv_sq_sub_one_ne_zero {q : ℂ × ℝ} (hq : ‖q.1‖ = 1) :
    fderiv ℝ (fun p : ℂ × ℝ => ‖p.1‖ ^ 2 - 1) q ≠ 0 := by
  rw [((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).norm_sq.sub_const (1 : ℝ)).fderiv]
  intro h
  have := DFunLike.congr_fun h (q.1, (0 : ℝ))
  simp [hq] at this

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
variable {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M}

/-- Off the boxes a zero of the height of the piece is one of that of the filling. -/
private theorem IsFilling.height_eq_zero (hQ : IsFilling ι γ P Q) {C : Set M} (hC : IsClosed C)
    (hcore : Q.side \ ι '' P.side ⊆ C) {y : N} (hy : P.height y = 0) (hyC : ι y ∉ C) :
    Q.height (ι y) = 0 := by
  obtain ⟨U, hU, hPU, hιo, hιs, -⟩ := hQ.exists_nhds
  have hyU : y ∈ U := hPU (show 0 ≤ P.height y from hy.ge)
  have h0 : 0 ≤ Q.height (ι y) :=
    hQ.subset (mem_image_of_mem ι (show y ∈ P.side from hy.ge))
  refine h0.antisymm' (not_lt.1 fun hpos => ?_)
  have hc : ContinuousAt ι y := hιs.continuousOn.continuousAt (hU.mem_nhds hyU)
  have hev : P.side ∈ 𝓝 y := by
    filter_upwards [hU.mem_nhds hyU, hc.preimage_mem_nhds ((hC.isOpen_compl.inter
      Q.isCompactSide.isOpen_pos).mem_nhds ⟨hyC, hpos⟩)] with a haU ha
    obtain ⟨b, hb, hba⟩ : ι a ∈ ι '' P.side := by
      by_contra hn
      exact ha.1 (hcore ⟨show 0 ≤ Q.height (ι a) from le_of_lt ha.2, hn⟩)
    exact injOn_iff_injective.2 hιo.injective (hPU hb) haU hba ▸ hb
  have := mem_interior_iff_mem_nhds.2 hev
  rw [show interior P.side = _ from P.isCompactSide.interior_eq] at this
  exact (this : 0 < P.height y).ne' hy

/-- A function on a manifold is smooth if it is a product with a cut-off supported in an open set
on which the other factor is smooth. -/
private theorem contMDiff_cutoff_smul {X V : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {κ : X → ℝ} {f : X → V} {W : Set X} (hW : IsOpen W)
    (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ κ) (hκW : tsupport κ ⊆ W)
    (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, V) ∞ f W) :
    ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ fun x => κ x • f x :=
  contMDiff_of_tsupport fun _ hx => hκ.contMDiffAt.smul
    (hf.contMDiffAt (hW.mem_nhds (hκW (tsupport_smul_subset_left _ _ hx))))

/-- Blends of the height `F`, the suture function `G` and the sheet `ψ` of a piece to the formulas
in the wide charts `e`, and the height `H` of a filling with caps. Off the charts `H` is `F`, and
`F` and `G` are transversal along the edge. -/
structure IsStraightBlend (ι : N → M) (γ : ℝ → M) (P : Piece N) (Q : Piece M) (φ : N → ℂ)
    (e : N → ℂ × ℝ → M) (τ θ : N → ℝ → ℝ) (F G H : M → ℝ) (ψ : M → ℂ) : Prop where
  chart : ∀ x ∈ P.filled, IsHandleChart ι γ P Q x (e x) (τ x) ∧ IsStraightAngle (θ x) ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (e x) wideBox ∧ IsOpenEmbedding (wideBox.domRestrict (e x)) ∧
    ∀ q ∈ wideBox, Bijective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (e x) q)
  formulas : ∀ x ∈ P.filled, ∀ q ∈ wideBox, (e x q ∈ ι '' P.side ↔ 1 ≤ ‖q.1‖) ∧
    F (e x q) = ‖q.1‖ ^ 2 - 1 ∧ G (e x q) = q.2 ∧ H (e x q) = cappedHeight (τ x) q ∧
    ψ (e x q) = Circle.exp (θ x q.2)
  const : ∀ x ∈ P.filled, ∀ y ∈ connectedComponentIn P.filled x,
    e y = e x ∧ τ y = τ x ∧ θ y = θ x
  disjoint : ∀ x ∈ P.filled, ∀ y ∈ P.filled, y ∉ connectedComponentIn P.filled x →
    Disjoint (e x '' wideBox) (e y '' wideBox)
  cover : ∀ m ∈ Q.side \ ι '' P.side, ∃ x ∈ P.filled, m ∈ e x '' handleBox
  parallel : ∀ y ∈ P.rim φ,
    P.IsParallelToFilled φ y ↔ ∃ x ∈ P.filled, ι y ∈ e x '' wideBox
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G ∧
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ
  height_piece : ∀ y ∈ P.side, (0 < F (ι y) ↔ 0 < P.height y) ∧ (F (ι y) = 0 ↔ P.height y = 0)
  height_neg : ∀ m, m ∉ ι '' P.side → F m < 0
  height_filling : ∀ m, (0 < H m ↔ 0 < Q.height m) ∧ (H m = 0 ↔ Q.height m = 0)
  eventuallyEq : ∀ m, m ∉ ⋃ x ∈ P.filled, e x '' wideBox → H =ᶠ[𝓝 m] F
  regular : ∀ y, P.height y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (F ∘ ι) y ≠ 0
  sign_piece : ∀ y ∈ P.edge, (0 < G (ι y) ↔ 0 < P.sign y) ∧ (G (ι y) = 0 ↔ P.sign y = 0)
  transverse : ∀ y, P.height y = 0 → |G (ι y)| ≤ 1 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ((fun m => (F m, G m)) ∘ ι) y)
  apply_image : ∀ y ∈ P.side, ψ (ι y) = φ y
  eventuallyEq_sheet : ∀ y ∈ P.side, φ y = 1 → ι y ∉ ⋃ x ∈ P.filled, e x '' wideBox →
    ψ ∘ ι =ᶠ[𝓝 y] φ

variable [T2Space N] [IsManifold (𝓡 3) ∞ N] [T2Space M] [IsManifold (𝓡 3) ∞ M]

/-- A sheet that is an angle of the level near the cylinders of the handles has a blend. -/
theorem IsFilling.exists_straightBlend (hQ : IsFilling ι γ P Q) {φ : N → ℂ} (hφ : P.IsSheet φ)
    {e : N → ℂ × ℝ → M} {τ θ : N → ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hch : ∀ x ∈ P.filled, IsHandleChart ι γ P Q x (e x) (τ x) ∧ IsStraightAngle (θ x) ∧
      ∀ y ∈ P.side, ∀ p ∈ handleBox, ‖p.1‖ < 1 + ρ → ι y = e x p →
        φ y = Circle.exp (θ x p.2))
    (hconst : ∀ x ∈ P.filled, ∀ y ∈ connectedComponentIn P.filled x,
      e y = e x ∧ τ y = τ x ∧ θ y = θ x)
    (hdisj : ∀ x ∈ P.filled, ∀ y ∈ P.filled, y ∉ connectedComponentIn P.filled x →
      Disjoint (e x '' handleBox) (e y '' handleBox))
    (hcov : ∀ y ∈ Q.side \ ι '' P.side, ∃ x ∈ P.filled, y ∈ e x '' handleBox)
    (hpar : ∀ y ∈ P.rim φ,
      P.IsParallelToFilled φ y ↔ ∃ x ∈ P.filled, ι y ∈ e x '' handleBox) :
    ∃ (e' : N → ℂ × ℝ → M) (F G H : M → ℝ) (ψ : M → ℂ),
      IsStraightBlend ι γ P Q φ e' τ θ F G H ψ := by
  classical
  have : Nonempty N := P.isConnected.nonempty.to_type
  obtain ⟨U, hU, hPU, hιo, hιs, hιd⟩ := hQ.exists_nhds
  have hinj : InjOn ι U := injOn_iff_injective.2 hιo.injective
  obtain ⟨ρ', hρ'0, hρ'1, hρ'ρ⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ r ≤ ρ :=
    ⟨min ρ 1, lt_min hρ one_pos, min_le_right _ _, min_le_left _ _⟩
  choose! E D χ K Z hS using fun τ (hτ : IsHandleProfile τ) => exists_boxShrink hτ hρ'0
  have hτ : ∀ x ∈ P.filled, IsHandleProfile (τ x) := fun x hx => (hch x hx).1.isHandleProfile
  have hs : ∀ x ∈ P.filled,
      IsBoxShrink (τ x) ρ' (E (τ x)) (D (τ x)) (χ (τ x)) (K (τ x)) (Z (τ x)) :=
    fun x hx => hS _ (hτ x hx)
  have hbox : IsOpen handleBox := isOpen_ball.prod isOpen_Ioo
  have hwide : IsOpen wideBox := isOpen_ball.prod isOpen_Ioo
  have hKbox : ∀ x ∈ P.filled, K (τ x) ⊆ handleBox := fun x hx => (hs x hx).subset_box hρ'1
  have hOK : ∀ x ∈ P.filled, ∀ p, E (τ x) p ∈ wideBox → p ∈ handleBox := fun x hx p hp =>
    hKbox x hx ((hs x hx).mem_of_wide hp)
  have hZK : ∀ x ∈ P.filled, Z (τ x) ⊆ handleBox := fun x hx p hp =>
    hOK x hx p ((hs x hx).isCompact_core.2 p hp)
  have hagree : ∀ x ∈ P.filled, ∀ p ∈ K (τ x), ∀ y ∈ P.side, ι y = e x p →
      φ y = Circle.exp (θ x p.2) := fun x hx p hp y hy hye =>
    (hch x hx).2.2 y hy p (hKbox x hx hp)
      ((mem_ball_zero_iff.1 ((hs x hx).isCompact.2 hp).1).trans_le (by linarith)) hye
  have hθE : ∀ x ∈ P.filled, ∀ p, θ x (E (τ x) p).2 = θ x p.2 := fun x hx p => by
    obtain ⟨r, hr, he, hr1⟩ := (hs x hx).snd p
    rw [he]
    exact (hch x hx).2.1.apply_stretch hr hr1
  -- the boxes in the piece
  have hbside : ∀ x ∈ P.filled, ∀ p ∈ handleBox, ∀ y ∈ P.side, ι y = e x p →
      (P.height y = 0 ↔ ‖p.1‖ = 1) ∧ (0 < P.height y ↔ 1 < ‖p.1‖) := by
    intro x hx p hp y hy hye
    have h1 := ((hch x hx).1.mem_side p hp).1 (hye ▸ mem_image_of_mem ι hy)
    have h0 : P.height y = 0 ↔ ‖p.1‖ = 1 := by
      refine ⟨fun h => (hch x hx).1.norm_eq_one_of_mem_edge hU hPU hιo hp h hye.symm, fun h => ?_⟩
      obtain ⟨z, hz, hze, -⟩ := (hch x hx).1.exists_edge_point hU hPU hιo hp h
      have hzy : z = y := hinj (hPU (show 0 ≤ P.height z from (show P.height z = 0 from hz).ge))
        (hPU hy) (hze.trans hye.symm)
      exact hzy ▸ hz
    exact ⟨h0, by rw [lt_iff_le_and_ne, lt_iff_le_and_ne, ne_comm, ne_eq, h0, ne_comm]
                  exact ⟨fun h => ⟨h1, h.2⟩, fun h => ⟨hy, h.2⟩⟩⟩
  -- the functions of the boxes
  have hch' : ∀ x ∈ P.filled, IsHandleChart ι γ P Q x (e x) (τ x) := fun x hx => (hch x hx).1
  have hce : ∀ x ∈ P.filled, ∀ y ∈ connectedComponentIn P.filled x, e y = e x := fun x hx y hy =>
    (hconst x hx y hy).1
  have hEfst : ∀ x ∈ P.filled, ContDiff ℝ ∞ fun p => ‖(E (τ x) p).1‖ ^ 2 - 1 := fun x hx =>
    ((contDiff_fst.comp (hs x hx).contDiff).norm_sq ℝ).sub contDiff_const
  have hexp : ContDiff ℝ ∞ fun t : ℝ => (Circle.exp t : ℂ) := by
    simp only [Circle.coe_exp]
    exact (Complex.contDiff_exp (𝕜 := ℝ)).comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have hKc : ∀ x ∈ P.filled, IsCompact (K (τ x)) ∧ K (τ x) ⊆ handleBox := fun x hx =>
    ⟨(hs x hx).isCompact.1, hKbox x hx⟩
  have hτc : ∀ x ∈ P.filled, ∀ y ∈ connectedComponentIn P.filled x, τ y = τ x := fun x hx y hy =>
    (hconst x hx y hy).2.1
  obtain ⟨χM, hχs, hχe, hχ0, hKM⟩ := exists_boxExtension hch' hce hdisj
    (a := fun x => χ (τ x)) (K := fun x => K (τ x))
    (fun x hx y hy => by simp only [hτc x hx y hy]; exact ⟨trivial, trivial⟩)
    (fun x hx => (hs x hx).contDiff_weight.contDiffOn) hKc
    (fun x hx p _ hp => (hs x hx).weight_eq_zero p hp)
  obtain ⟨A₁, hA₁s, hA₁e, hA₁0, -⟩ := exists_boxExtension hch' hce hdisj
    (a := fun x p => χ (τ x) p * (‖(E (τ x) p).1‖ ^ 2 - 1)) (K := fun x => K (τ x))
    (fun x hx y hy => by simp only [hτc x hx y hy]; exact ⟨trivial, trivial⟩)
    (fun x hx => ((hs x hx).contDiff_weight.mul (hEfst x hx)).contDiffOn) hKc
    (fun x hx p _ hp => by rw [(hs x hx).weight_eq_zero p hp, zero_mul])
  obtain ⟨A₂, hA₂s, hA₂e, hA₂0, -⟩ := exists_boxExtension hch' hce hdisj
    (a := fun x p => χ (τ x) p * (E (τ x) p).2) (K := fun x => K (τ x))
    (fun x hx y hy => by simp only [hτc x hx y hy]; exact ⟨trivial, trivial⟩)
    (fun x hx => ((hs x hx).contDiff_weight.mul
      (contDiff_snd.comp (hs x hx).contDiff)).contDiffOn) hKc
    (fun x hx p _ hp => by rw [(hs x hx).weight_eq_zero p hp, zero_mul])
  obtain ⟨A₃, hA₃s, hA₃e, hA₃0, -⟩ := exists_boxExtension hch' hce hdisj
    (a := fun x p => χ (τ x) p • (Circle.exp (θ x p.2) : ℂ)) (K := fun x => K (τ x))
    (fun x hx y hy => by
      simp only [hτc x hx y hy, (hconst x hx y hy).2.2]; exact ⟨trivial, trivial⟩)
    (fun x hx => ((hs x hx).contDiff_weight.smul
      (hexp.comp ((hch x hx).2.1.contDiff.comp contDiff_snd))).contDiffOn) hKc
    (fun x hx p _ hp => by rw [(hs x hx).weight_eq_zero p hp, zero_smul])
  obtain ⟨Δ, hΔs, hΔe, hΔ0, hZM⟩ := exists_boxExtension hch' hce hdisj
    (a := fun x p => cappedHeight (fun _ => τ x p.2) (E (τ x) p) - (‖(E (τ x) p).1‖ ^ 2 - 1))
    (K := fun x => Z (τ x))
    (fun x hx y hy => by simp only [hτc x hx y hy]; exact ⟨trivial, trivial⟩)
    (fun x hx => by
      have hcap : ContDiff ℝ ∞ fun q : ℝ × ℂ × ℝ => cappedHeight (fun _ => q.1) q.2 := by
        have hn : ContDiff ℝ ∞ fun q : ℝ × ℂ × ℝ => ‖q.2.1‖ ^ 2 :=
          (contDiff_fst.comp contDiff_snd).norm_sq ℝ
        have hσ : ContDiff ℝ ∞ fun q : ℝ × ℂ × ℝ =>
            Real.smoothTransition ((q.2.2 ^ 2 - 9 / 25) * 8) := Real.smoothTransition.contDiff.comp
          ((((contDiff_snd.comp contDiff_snd).pow 2).sub contDiff_const).mul contDiff_const)
        exact ((hn.sub contDiff_const).add ((contDiff_const.sub hσ).mul
          (contDiff_capGain.comp hn))).add ((hσ.mul contDiff_fst).mul
            (Real.smoothTransition.contDiff.comp ((contDiff_const.sub hn).div_const 2)))
      exact (hcap.comp_contDiffOn (((hτ x hx).contDiffOn.comp contDiff_snd.contDiffOn
        fun p hp => hp.2).prodMk (hs x hx).contDiff.contDiffOn)).sub (hEfst x hx).contDiffOn)
    (fun x hx => ⟨(hs x hx).isCompact_core.1, hZK x hx⟩)
    (fun x hx p hp hpZ => sub_eq_zero.2 ((hs x hx).eq_of_notMem p hp hpZ))
  -- the shrunk boxes
  set O : N → Set M := fun x => e x '' (E (τ x) ⁻¹' wideBox)
  set OM : Set M := ⋃ x ∈ P.filled, O x
  set KM : Set M := ⋃ x ∈ P.filled, e x '' K (τ x)
  set ZM : Set M := ⋃ x ∈ P.filled, e x '' Z (τ x)
  have hOx : ∀ x ∈ P.filled, IsOpen (O x) := fun x hx =>
    (hch' x hx).isOpen_image (hwide.preimage (hs x hx).contDiff.continuous) (hOK x hx)
  have hOM : IsOpen OM := isOpen_biUnion hOx
  have hOMK : OM ⊆ KM := iUnion₂_mono fun x hx =>
    image_mono fun p hp => (hs x hx).mem_of_wide hp
  have hZO : ZM ⊆ OM := iUnion₂_mono fun x hx => image_mono (hs x hx).isCompact_core.2
  have hcore : Q.side \ ι '' P.side ⊆ ZM := fun m hm => by
    obtain ⟨x, hx, p, hp, rfl⟩ := hcov m hm
    exact mem_iUnion₂.2 ⟨x, hx, mem_image_of_mem _ ((hs x hx).mem_core p hp
      (not_le.1 fun h => hm.2 (((hch' x hx).mem_side p hp).2 h))
      (((hch' x hx).mem_filling p hp).1 hm.1))⟩
  -- the functions outside the boxes
  set g : M → N := invFunOn ι U
  have hg : ∀ a ∈ U, g (ι a) = a := fun a ha => hinj.leftInvOn_invFunOn ha
  have hιU : IsOpen (ι '' U) := by
    have := hιo.isOpen_range
    rwa [show range (U.domRestrict ι) = ι '' U from range_domRestrict ι U] at this
  have hgs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ g (ι '' U) := by
    rintro _ ⟨a, ha, rfl⟩
    exact (map_nhds_and_contMDiffAt_invFunOn hU hιs hinj ha (hιd a ha)).2.contMDiffWithinAt
  obtain ⟨κ, Nκ, hκs, hNκ, hNκS, hκ1, hκU, hκI⟩ := exists_cutoff_of_isCompact
    (E := EuclideanSpace ℝ (Fin 3))
    (P.isCompact_side.image_of_continuousOn (hιs.continuousOn.mono hPU)) hιU (image_mono hPU)
  -- the factor of the suture function
  obtain ⟨c, hc1, hc⟩ : ∃ c : ℝ, 1 ≤ c ∧
      ∀ y ∈ P.edge, ι y ∈ KM → ι y ∉ OM → 1 < c * |P.sign y| := by
    have hclosed : IsClosed (P.edge ∩ ι ⁻¹' (KM \ OM)) :=
      (hιs.continuousOn.mono fun y hy => hPU (show 0 ≤ P.height y from
        (show P.height y = 0 from hy).ge)).preimage_isClosed_of_isClosed
          P.isCompact_edge.isClosed (hKM.sdiff hOM)
    obtain ⟨a, ha0, ha⟩ : ∃ a : ℝ, 0 < a ∧ ∀ y ∈ P.edge ∩ ι ⁻¹' (KM \ OM), a ≤ |P.sign y| := by
      refine ((P.isCompact_edge.of_isClosed_subset hclosed inter_subset_left).exists_forall_le'
        P.continuous_sign.abs.continuousOn fun y hy => abs_pos.2 fun h0 => hy.2.2 ?_).imp
        fun a ha => ⟨ha.1, ha.2⟩
      obtain ⟨x, hx, p, hp, hpy⟩ := mem_iUnion₂.1 hy.2.1
      have hn := (hch' x hx).norm_eq_one_of_mem_edge hU hPU hιo (hKbox x hx hp) hy.1 hpy
      have hp2 : p.2 = 0 :=
        ((hch' x hx).sign_edge p (hKbox x hx hp) y hy.1 hpy.symm).2.1 h0
      refine mem_iUnion₂.2 ⟨x, hx, p, ?_, hpy⟩
      show E (τ x) p ∈ wideBox
      rw [((hs x hx).eq_self hn.le (by rw [hp2, abs_zero]; exact zero_le_one)).1]
      exact ⟨mem_ball_zero_iff.2 (by rw [hn]; norm_num), by rw [hp2]; norm_num⟩
    refine ⟨max 1 (2 / a), le_max_left _ _, fun y hy h1 h2 => ?_⟩
    calc (1 : ℝ) < 2 / a * a := by rw [div_mul_cancel₀ _ ha0.ne']; norm_num
      _ ≤ max 1 (2 / a) * |P.sign y| := mul_le_mul (le_max_right _ _) (ha y ⟨hy, h1, h2⟩) ha0.le
        (zero_le_one.trans (le_max_left _ _))
  have hc0 : 0 < c := zero_lt_one.trans_le hc1
  set bh : M → ℝ := fun m => κ m • P.height (g m) + (1 - κ m) * Q.height m
  set bs : M → ℝ := fun m => c * (κ m • P.sign (g m) + (1 - κ m) * Q.sign m)
  set F : M → ℝ := fun m => A₁ m + (1 - χM m) * bh m with hFdef
  set G : M → ℝ := fun m => A₂ m + (1 - χM m) * bs m with hGdef
  set ψ : M → ℂ := fun m => A₃ m + (1 - χM m) • (κ m • φ (g m)) with hψdef
  set H : M → ℝ := fun m => F m + Δ m with hHdef
  have hbhs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ bh := (contMDiff_cutoff_smul hιU hκs hκU
    (P.isCompactSide.contMDiff.comp_contMDiffOn hgs)).add
      ((contMDiff_const.sub hκs).mul Q.isCompactSide.contMDiff)
  have hbss : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ bs := contMDiff_const.mul
    ((contMDiff_cutoff_smul hιU hκs hκU (P.contMDiff_sign.comp_contMDiffOn hgs)).add
      ((contMDiff_const.sub hκs).mul Q.contMDiff_sign))
  have hFs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F := hA₁s.add ((contMDiff_const.sub hχs).mul hbhs)
  have hGs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G := hA₂s.add ((contMDiff_const.sub hχs).mul hbss)
  have hψs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ := hA₃s.add ((contMDiff_const.sub hχs).smul
    (contMDiff_cutoff_smul hιU hκs hκU (hφ.contMDiff.comp_contMDiffOn hgs)))
  have hHs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H := hFs.add hΔs
  -- values
  have hbase : ∀ y ∈ P.side, bh (ι y) = P.height y ∧ bs (ι y) = c * P.sign y ∧
      κ (ι y) • φ (g (ι y)) = φ y := fun y hy => by
    simp only [bh, bs, hκ1 _ (hNκS (mem_image_of_mem ι hy)), hg y (hPU hy), one_smul, sub_self,
      zero_mul, add_zero]
    exact ⟨trivial, trivial, trivial⟩
  have hweight : ∀ m, χM m ∈ Icc (0 : ℝ) 1 := fun m => by
    by_cases hm : m ∈ KM
    · obtain ⟨x, hx, p, hp, rfl⟩ := mem_iUnion₂.1 hm
      rw [hχe x hx p (hKbox x hx hp)]
      exact (hs x hx).weight_mem p
    · rw [hχ0 m fun x hx h => hm (mem_iUnion₂.2 ⟨x, hx, h⟩)]
      exact ⟨le_rfl, zero_le_one⟩
  have hout : ∀ m, m ∉ KM → χM m = 0 ∧ F m = bh m ∧ G m = bs m ∧
      ψ m = κ m • φ (g m) := fun m hm => by
    have hm' : ∀ x ∈ P.filled, m ∉ e x '' K (τ x) := fun x hx h => hm (mem_iUnion₂.2 ⟨x, hx, h⟩)
    simp only [hFdef, hGdef, hψdef, hA₁0 m hm', hA₂0 m hm', hA₃0 m hm', hχ0 m hm', sub_zero,
      one_mul, one_smul, zero_add]
    exact ⟨trivial, trivial, trivial, trivial⟩
  have hHF : ∀ m, m ∉ ZM → H m = F m := fun m hm => by
    simp only [hHdef, hΔ0 m fun x hx h => hm (mem_iUnion₂.2 ⟨x, hx, h⟩), add_zero]
  have hO : ∀ x ∈ P.filled, ∀ p, E (τ x) p ∈ wideBox →
      F (e x p) = ‖(E (τ x) p).1‖ ^ 2 - 1 ∧ G (e x p) = (E (τ x) p).2 ∧
      ψ (e x p) = Circle.exp (θ x p.2) ∧ H (e x p) = cappedHeight (τ x) (E (τ x) p) := by
    intro x hx p hp
    have hpb := hOK x hx p hp
    have hF : F (e x p) = ‖(E (τ x) p).1‖ ^ 2 - 1 := by
      simp only [hFdef, hA₁e x hx p hpb, hχe x hx p hpb, (hs x hx).weight_eq_one p hp, sub_self,
        zero_mul, one_mul, add_zero]
    refine ⟨hF, ?_, ?_, ?_⟩
    · simp only [hGdef, hA₂e x hx p hpb, hχe x hx p hpb, (hs x hx).weight_eq_one p hp, sub_self,
        zero_mul, one_mul, add_zero]
    · simp only [hψdef, hA₃e x hx p hpb, hχe x hx p hpb, (hs x hx).weight_eq_one p hp, sub_self,
        zero_smul, one_smul, add_zero]
    · simp only [hHdef, hF, hΔe x hx p hpb, add_sub_cancel]
      simp only [cappedHeight, (hs x hx).profile p hp]
  have hψι : ∀ y ∈ P.side, ψ (ι y) = φ y := fun y hy => by
    by_cases hm : ι y ∈ KM
    · obtain ⟨x, hx, p, hp, hpy⟩ := mem_iUnion₂.1 hm
      simp only [hψdef]
      rw [(hbase y hy).2.2, ← hpy, hA₃e x hx p (hKbox x hx hp), hχe x hx p (hKbox x hx hp),
        ← hagree x hx p hp y hy hpy.symm, ← add_smul, add_sub_cancel, one_smul]
    · rw [(hout _ hm).2.2.2, (hbase y hy).2.2]
  -- signs of the height of the piece
  have hFι : ∀ y ∈ P.side, (0 < F (ι y) ↔ 0 < P.height y) ∧
      (F (ι y) = 0 ↔ P.height y = 0) := fun y hy => by
    by_cases hm : ι y ∈ KM
    · obtain ⟨x, hx, p, hp, hpy⟩ := mem_iUnion₂.1 hm
      have hpb := hKbox x hx hp
      have hF : F (ι y) = χ (τ x) p * (‖(E (τ x) p).1‖ ^ 2 - 1) +
          (1 - χ (τ x) p) * P.height y := by
        simp only [hFdef]
        rw [(hbase y hy).1, ← hpy, hA₁e x hx p hpb, hχe x hx p hpb]
      obtain ⟨h0, hp'⟩ := hbside x hx p hpb y hy hpy.symm
      obtain ⟨hw0, hw1⟩ := (hs x hx).weight_mem p
      rcases (show 0 ≤ P.height y from hy).eq_or_lt with h | h
      · rw [hF, ← h, (hs x hx).fst p (h0.1 h.symm).le, h0.1 h.symm]
        simp
      · have h1 : (0 : ℝ) < ‖(E (τ x) p).1‖ ^ 2 - 1 := by
          nlinarith [(hs x hx).one_lt p (hp'.1 h)]
        have : 0 < F (ι y) :=
          hF ▸ lt_blend h1 h ⟨hw0, hw1⟩
        exact ⟨iff_of_true this h, iff_of_false this.ne' h.ne'⟩
    · rw [(hout _ hm).2.1, (hbase y hy).1]
      exact ⟨Iff.rfl, Iff.rfl⟩
  have hFneg : ∀ m, m ∉ ι '' P.side → F m < 0 := fun m hm => by
    have hb : m ∉ ZM → bh m < 0 := fun hZ => by
      have hQ0 : Q.height m < 0 := not_le.1 fun h => hZ (hcore ⟨h, hm⟩)
      rcases (hκI m).1.eq_or_lt with h | h
      · simp only [bh, ← h, zero_smul, sub_zero, one_mul, zero_add]
        exact hQ0
      · obtain ⟨a, ha, rfl⟩ := hκU (subset_tsupport _ (Function.mem_support.2 h.ne'))
        have hP0 : P.height (g (ι a)) < 0 := by
          rw [hg a ha]
          exact not_le.1 fun h' => hm (mem_image_of_mem ι h')
        exact blend_lt hP0 hQ0 (hκI _)
    by_cases hK : m ∈ KM
    · obtain ⟨x, hx, p, hp, rfl⟩ := mem_iUnion₂.1 hK
      have hp1 : ‖p.1‖ < 1 :=
        not_le.1 fun h => hm (((hch' x hx).mem_side p (hKbox x hx hp)).2 h)
      have hneg : ‖(E (τ x) p).1‖ ^ 2 - 1 < 0 := by
        rw [(hs x hx).fst p hp1.le]
        nlinarith [norm_nonneg p.1]
      obtain ⟨hw0, hw1⟩ := (hs x hx).weight_mem p
      simp only [hFdef, hA₁e x hx p (hKbox x hx hp), hχe x hx p (hKbox x hx hp)]
      rcases hw1.eq_or_lt with h2 | h2
      · rw [h2]; linarith
      · refine blend_lt hneg (hb fun hZ => ?_) ⟨hw0, hw1⟩
        obtain ⟨x', hx', p', hp', hpe⟩ := mem_iUnion₂.1 (hZO hZ)
        have := hχe x' hx' p' (hOK x' hx' p' hp')
        rw [hpe, hχe x hx p (hKbox x hx hp), (hs x' hx').weight_eq_one p' hp'] at this
        exact h2.ne this
    · rw [(hout m hK).2.1]
      exact hb fun hZ => hK (hOMK (hZO hZ))
  -- the height of the filling
  have hedge : ∀ m, Q.height m = 0 → m ∉ OM → ∃ y, P.height y = 0 ∧ ι y = m := fun m hm hmO => by
    obtain ⟨y, hy, rfl⟩ : m ∈ ι '' P.side := by
      by_contra hn
      exact hmO (hZO (hcore ⟨show 0 ≤ Q.height m from hm.ge, hn⟩))
    refine ⟨y, not_not.1 fun hne => ?_, rfl⟩
    exact (hQ.height_pos_image (lt_of_le_of_ne hy fun h => hne h.symm)).ne' hm
  have hH : ∀ m, (0 < H m ↔ 0 < Q.height m) ∧ (H m = 0 ↔ Q.height m = 0) := fun m => by
    by_cases hm : m ∈ OM
    · obtain ⟨x, hx, p, hp, rfl⟩ := mem_iUnion₂.1 hm
      have hpb := hOK x hx p hp
      obtain ⟨-, h1, h2⟩ := (hs x hx).handleHeight_nonneg (hτ x hx) hpb hp
      obtain ⟨h3, h4⟩ := cappedHeight_signs (hτ x hx) (show (E (τ x) p).2 ∈ _ from hp.2)
      rw [(hO x hx p hp).2.2.2, h3, h4, ← h1, ← h2, (hch' x hx).height_pos_iff hpb]
      exact ⟨Iff.rfl, ((hch' x hx).mem_edge_iff hpb).symm⟩
    · rw [hHF m fun h => hm (hZO h)]
      by_cases hmS : m ∈ ι '' P.side
      · obtain ⟨y, hy, rfl⟩ := hmS
        rw [(hFι y hy).1, (hFι y hy).2]
        rcases (show 0 ≤ P.height y from hy).eq_or_lt with h | h
        · have h0 := hQ.height_eq_zero hZM hcore h.symm fun hz => hm (hZO hz)
          exact ⟨iff_of_false h.ge.not_gt h0.le.not_gt, iff_of_true h.symm h0⟩
        · exact ⟨iff_of_true h (hQ.height_pos_image h),
            iff_of_false h.ne' (hQ.height_pos_image h).ne'⟩
      · have h1 := hFneg m hmS
        have h2 : Q.height m < 0 := not_le.1 fun h => hm (hZO (hcore ⟨h, hmS⟩))
        exact ⟨iff_of_false h1.le.not_gt h2.le.not_gt, iff_of_false h1.ne h2.ne⟩
  -- signs on the edge of the piece
  have hGι : ∀ y ∈ P.edge, (0 < G (ι y) ↔ 0 < P.sign y) ∧ (G (ι y) = 0 ↔ P.sign y = 0) ∧
      (|G (ι y)| ≤ 1 → ι y ∈ OM ∨ ι y ∉ KM) := fun y hy => by
    have hys : y ∈ P.side := show 0 ≤ P.height y from (show P.height y = 0 from hy).ge
    by_cases hm : ι y ∈ KM
    · obtain ⟨x, hx, p, hp, hpy⟩ := mem_iUnion₂.1 hm
      have hpb := hKbox x hx hp
      set a := (E (τ x) p).2
      set b := c * P.sign y
      have hG : G (ι y) = χ (τ x) p * a + (1 - χ (τ x) p) * b := by
        simp only [hGdef]
        rw [(hbase y hys).2.1, ← hpy, hA₂e x hx p hpb, hχe x hx p hpb]
      obtain ⟨hsp, hs0⟩ := (hch' x hx).sign_edge p hpb y hy hpy.symm
      obtain ⟨hEp, hEn, hE0, -⟩ := (hs x hx).snd_signs (p := p)
      have hw := (hs x hx).weight_mem p
      have hfar : ι y ∉ OM → 2 ≤ |a| ∧ 1 < c * |P.sign y| := fun hO => ⟨not_lt.1 fun hlt => by
        refine hO (mem_iUnion₂.2 ⟨x, hx, p, ⟨mem_ball_zero_iff.2 ?_, abs_lt.1 hlt⟩, hpy⟩)
        rw [(hs x hx).norm_fst.2.2.2 ((hch' x hx).norm_eq_one_of_mem_edge hU hPU hιo hpb hy hpy)]
        norm_num, hc y hy hm hO⟩
      rw [hG]
      rcases lt_trichotomy (P.sign y) 0 with h | h | h
      · have ha : a < 0 := hEn.2 (lt_of_le_of_ne (not_lt.1 fun h' => (hsp.2 h').not_gt h)
          fun h' => h.ne (hs0.2 h'))
        have hsum' : χ (τ x) p * a + (1 - χ (τ x) p) * b < 0 :=
          blend_lt ha (mul_neg_of_pos_of_neg hc0 h) hw
        refine ⟨iff_of_false hsum'.le.not_gt h.le.not_gt, iff_of_false hsum'.ne h.ne, fun hle => ?_⟩
        by_contra! hno
        obtain ⟨h1, h2⟩ := hfar hno.1
        rw [abs_of_neg ha] at h1
        rw [abs_of_neg h] at h2
        have : χ (τ x) p * a + (1 - χ (τ x) p) * b < -1 :=
          blend_lt (show a < -1 by linarith) (show b < -1 by linarith) hw
        linarith [(abs_le.1 hle).1]
      · rw [show b = 0 by simp [b, h], show a = 0 from hE0.2 (hs0.1 h)]
        simp only [mul_zero, add_zero, h]
        refine ⟨trivial, trivial, fun _ => .inl ?_⟩
        by_contra hno
        have := (hfar hno).1
        rw [show a = 0 from hE0.2 (hs0.1 h), abs_zero] at this
        linarith
      · have ha : 0 < a := hEp.2 (hsp.1 h)
        have hsum' : 0 < χ (τ x) p * a + (1 - χ (τ x) p) * b :=
          lt_blend ha (mul_pos hc0 h) hw
        refine ⟨iff_of_true hsum' h, iff_of_false hsum'.ne' h.ne', fun hle => ?_⟩
        by_contra! hno
        obtain ⟨h1, h2⟩ := hfar hno.1
        rw [abs_of_pos ha] at h1
        rw [abs_of_pos h] at h2
        have : 1 < χ (τ x) p * a + (1 - χ (τ x) p) * b :=
          lt_blend (show 1 < a by linarith) h2 hw
        linarith [(abs_le.1 hle).2]
    · rw [(hout _ hm).2.2.1, (hbase y hys).2.1]
      exact ⟨mul_pos_iff_of_pos_left hc0, mul_eq_zero_iff_left hc0.ne', fun _ => .inr hm⟩
  -- along the edge of the piece
  have hιm : ∀ y ∈ U, MDifferentiableAt (𝓡 3) (𝓡 3) ι y := fun y hy =>
    (hιs.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hιout : ∀ y ∈ P.side, ι y ∉ KM → F ∘ ι =ᶠ[𝓝 y] P.height ∧
      G ∘ ι =ᶠ[𝓝 y] (fun a => c * P.sign a) ∧ ψ ∘ ι =ᶠ[𝓝 y] φ := fun y hy hm => by
    have hc : ContinuousAt ι y := hιs.continuousOn.continuousAt (hU.mem_nhds (hPU hy))
    have hev : ∀ᶠ a in 𝓝 y, ι a ∉ KM ∧ ι a ∈ Nκ ∧ a ∈ U :=
      (hc.eventually (hKM.isOpen_compl.mem_nhds hm)).and
        ((hc.eventually (hNκ.mem_nhds (hNκS (mem_image_of_mem ι hy)))).and
          (hU.mem_nhds (hPU hy)))
    refine ⟨?_, ?_, ?_⟩ <;> filter_upwards [hev] with a ⟨h1, h2, h3⟩
    · simp [(hout _ h1).2.1, bh, hκ1 _ h2, hg a h3]
    · simp [(hout _ h1).2.2.1, bs, hκ1 _ h2, hg a h3]
    · simp [(hout _ h1).2.2.2, hκ1 _ h2, hg a h3]
  set e' : N → ℂ × ℝ → M := fun x => e x ∘ D (τ x) with he'
  have hsh := fun x (hx : x ∈ P.filled) => (hs x hx).isHandleChart hρ'1 (hch' x hx)
  have hwO : ∀ x ∈ P.filled, ∀ q ∈ wideBox, e' x q ∈ OM ∧
      F (e' x q) = ‖q.1‖ ^ 2 - 1 ∧ G (e' x q) = q.2 ∧ H (e' x q) = cappedHeight (τ x) q ∧
      ψ (e' x q) = Circle.exp (θ x q.2) := fun x hx q hq => by
    have hp : E (τ x) (D (τ x) q) ∈ wideBox := by rw [(hs x hx).right_inv q]; exact hq
    obtain ⟨h1, h2, h3, h4⟩ := hO x hx _ hp
    rw [(hs x hx).right_inv q] at h1 h2 h4
    rw [← hθE x hx, (hs x hx).right_inv q] at h3
    exact ⟨mem_iUnion₂.2 ⟨x, hx, mem_image_of_mem _ hp⟩, h1, h2, h4, h3⟩
  have he'img : ∀ x ∈ P.filled, e' x '' wideBox = O x := fun x hx => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨D (τ x) q, by rw [mem_preimage, (hs x hx).right_inv q]; exact hq, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨E (τ x) p, hp, congrArg (e x) ((hs x hx).left_inv p)⟩
  have hW : (⋃ x ∈ P.filled, e' x '' wideBox) = OM := iUnion₂_congr he'img
  have hregF : ∀ y, P.height y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (F ∘ ι) y ≠ 0 := fun y hy => by
    have hys : y ∈ P.side := show 0 ≤ P.height y from hy.ge
    by_cases hm : ι y ∈ KM
    · obtain ⟨x, hx, p, hp, hpy⟩ := mem_iUnion₂.1 hm
      have hpb := hKbox x hx hp
      set f₀ : M → ℝ := fun m => ‖(E (τ x) (invFunOn (e x) handleBox m)).1‖ ^ 2 - 1
      have hImg : IsOpen (e x '' handleBox) := (hch' x hx).isOpen_image hbox Subset.rfl
      have hιyI : ι y ∈ e x '' handleBox := hpy ▸ mem_image_of_mem _ hpb
      have hf₀ : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f₀ (ι y) :=
        ((hEfst x hx).contMDiff.comp_contMDiffOn (hch' x hx).contMDiffOn_invFunOn).contMDiffAt
          (hImg.mem_nhds hιyI)
      have hιy : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ι y := hιs.contMDiffAt (hU.mem_nhds (hPU hys))
      have hne : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (F ∘ ι) y =
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun a => χM (ι a) * f₀ (ι a) + (1 - χM (ι a)) * P.height a) y := by
        refine Filter.EventuallyEq.mfderiv_eq ?_
        filter_upwards [hιy.continuousAt.preimage_mem_nhds (hImg.mem_nhds hιyI),
          hιy.continuousAt.preimage_mem_nhds (hNκ.mem_nhds (hNκS (mem_image_of_mem ι hys))),
          hU.mem_nhds (hPU hys)] with a ha1 ha2 ha3
        obtain ⟨q, hq, hqa⟩ := ha1
        simp only [comp_apply, hFdef, bh, hκ1 _ ha2, hg a ha3, f₀]
        rw [← hqa, hA₁e x hx q hq, hχe x hx q hq, (hch' x hx).injOn.leftInvOn_invFunOn hq,
          one_smul, sub_self, zero_mul, add_zero]
      rw [hne]
      have hn := ((hbside x hx p hpb y hys hpy.symm).1.1 hy)
      refine mfderiv_blend_ne_zero (hχs.contMDiffAt.comp y hιy) (hf₀.comp y hιy)
        P.isCompactSide.contMDiff.contMDiffAt (hweight _) ?_ hy ?_ (P.isCompactSide.regular y hy)
        fun _ => ?_
      · show f₀ (ι y) = 0
        simp only [f₀, ← hpy, (hch' x hx).injOn.leftInvOn_invFunOn hpb, (hs x hx).fst p hn.le, hn]
        norm_num
      · filter_upwards [hιy.continuousAt.preimage_mem_nhds (hImg.mem_nhds hιyI)] with a ⟨q, hq, hqa⟩
          ha
        have := (hs x hx).one_lt q ((hbside x hx q hq a (le_of_lt ha) hqa.symm).2.1 ha)
        simp only [f₀, ← hqa, (hch' x hx).injOn.leftInvOn_invFunOn hq]
        nlinarith
      · refine ((mfderiv_comp_bijective_iff (hιm y (hPU hys)) (hf₀.mdifferentiableAt (by simp))
          (hιd y (hPU hys))).2).2 ?_
        have hqD : D (τ x) (E (τ x) p) = p := (hs x hx).left_inv p
        obtain ⟨hm', hb'⟩ := (hsh x hx).2.2.2.1 (E (τ x) p) (hqD.symm ▸ hpb)
        have heq : e' x (E (τ x) p) = ι y := by simp only [he', comp_apply, hqD, hpy]
        rw [← heq]
        refine (mfderiv_comp_bijective_iff hm' (by
          rw [show (e x ∘ D (τ x)) (E (τ x) p) = ι y from heq]
          exact hf₀.mdifferentiableAt (by simp)) hb').2.1 ?_
        rw [Filter.EventuallyEq.mfderiv_eq (f := fun r : ℂ × ℝ => ‖r.1‖ ^ 2 - 1) ?_,
          mfderiv_eq_fderiv]
        · exact fderiv_sq_sub_one_ne_zero
            ((hs x hx).norm_fst.2.2.2 hn)
        · filter_upwards [(hs x hx).contDiff_inv.continuous.continuousAt.preimage_mem_nhds
            (hbox.mem_nhds (hqD.symm ▸ hpb))] with r hr
          simp only [comp_apply, f₀, (hch' x hx).injOn.leftInvOn_invFunOn hr,
            (hs x hx).right_inv r]
    · rw [(hιout y hys hm).1.mfderiv_eq]
      exact P.isCompactSide.regular y hy
  have htrans : ∀ y, P.height y = 0 → |G (ι y)| ≤ 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ((fun m => (F m, G m)) ∘ ι) y) := fun y hy hle => by
    have hys : y ∈ P.side := show 0 ≤ P.height y from hy.ge
    rcases (hGι y hy).2.2 hle with hm | hm
    · obtain ⟨x, hx, q, hq, hqy⟩ := mem_iUnion₂.1 (hW.ge hm)
      refine ((mfderiv_comp_bijective_iff (hιm y (hPU hys))
        ((hFs.prodMk_space hGs).mdifferentiable (by simp) _) (hιd y (hPU hys))).1).2 ?_
      obtain ⟨hm', hb'⟩ := (hsh x hx).2.2.2.1 q ((hs x hx).mapsTo_inv hρ'1 hq)
      rw [← hqy]
      refine (mfderiv_comp_bijective_iff hm' ((hFs.prodMk_space hGs).mdifferentiable (by simp) _)
        hb').1.1 ?_
      rw [Filter.EventuallyEq.mfderiv_eq (f := fun r : ℂ × ℝ => (‖r.1‖ ^ 2 - 1, r.2)) ?_,
        mfderiv_eq_fderiv]
      · refine surjective_fderiv_cylinder ?_
        have h := ((hFι y hys).2.2 hy)
        rw [← hqy, (hwO x hx q hq).2.1, sub_eq_zero] at h
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
      · filter_upwards [hwide.mem_nhds hq] with r hr
        show (F (e' x r), G (e' x r)) = _
        rw [(hwO x hx r hr).2.1, (hwO x hx r hr).2.2.1]
    · obtain ⟨h1, h2, -⟩ := hιout y hys hm
      have hsy : |P.sign y| ≤ 1 := by
        rw [(hout _ hm).2.2.1, (hbase y hys).2.1, abs_mul, abs_of_pos hc0] at hle
        exact (le_mul_of_one_le_left (abs_nonneg _) hc1).trans hle
      rw [Filter.EventuallyEq.mfderiv_eq (f₁ := (fun m => (F m, G m)) ∘ ι)
        (f := fun a => (P.height a, c * P.sign a)) (h1.prodMk h2)]
      exact surjective_mfderiv_clm_comp
        ((P.isCompactSide.contMDiff.prodMk_space P.contMDiff_sign).mdifferentiable (by simp) y)
        (L := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (c • ContinuousLinearMap.snd ℝ ℝ ℝ))
        (fun v => ⟨(v.1, v.2 / c), Prod.ext rfl (by simp [mul_div_cancel₀ _ hc0.ne'])⟩)
        (P.transverse y hy hsy)
  have hψout : ∀ y ∈ P.side, φ y = 1 → ι y ∉ OM → ψ ∘ ι =ᶠ[𝓝 y] φ := fun y hy h1 hno => by
    rcases (show 0 ≤ P.height y from hy).eq_or_lt with h | h
    · refine (hιout y hy fun hm => ?_).2.2
      obtain ⟨x, hx, p, hp, hpy⟩ := mem_iUnion₂.1 hm
      have hn := (hch' x hx).norm_eq_one_of_mem_edge hU hPU hιo (hKbox x hx hp) h.symm hpy
      rw [hagree x hx p hp y hy hpy.symm, Circle.coe_eq_one] at h1
      have hlt := (hch x hx).2.1.abs_lt_half_of_eq_one h1
      refine hno (mem_iUnion₂.2 ⟨x, hx, p, ?_, hpy⟩)
      show E (τ x) p ∈ wideBox
      rw [((hs x hx).eq_self hn.le (by linarith)).1]
      exact ⟨mem_ball_zero_iff.2 (by rw [hn]; norm_num), abs_lt.1 (by linarith)⟩
    · exact eventually_of_mem (P.isCompactSide.isOpen_pos.mem_nhds h) fun a ha =>
        hψι a (le_of_lt (show 0 < P.height a from ha))
  refine ⟨e', F, G, H, ψ,
    { chart := fun x hx => ⟨(hsh x hx).1, (hch x hx).2.1, (hsh x hx).2.1, (hsh x hx).2.2.1,
        fun q hq => ((hsh x hx).2.2.2.1 q ((hs x hx).mapsTo_inv hρ'1 hq)).2⟩
      formulas := fun x hx q hq => ⟨(hsh x hx).2.2.2.2 q hq, (hwO x hx q hq).2⟩
      const := fun x hx y hy => ?_
      disjoint := fun x hx y hy hne => ?_
      cover := fun m hm => ?_
      parallel := fun y hy => ?_
      contMDiff := ⟨hFs, hGs, hHs, hψs⟩
      height_piece := hFι
      height_neg := hFneg
      height_filling := hH
      eventuallyEq := fun m hm => eventually_of_mem
        (hZM.isOpen_compl.mem_nhds fun h => hm (hW.ge (hZO h))) hHF
      regular := hregF
      sign_piece := fun y hy => ⟨(hGι y hy).1, (hGι y hy).2.1⟩
      transverse := htrans
      apply_image := hψι
      eventuallyEq_sheet := fun y hy h1 hno => hψout y hy h1 fun h => hno (hW.ge h) }⟩
  · obtain ⟨h1, h2, h3⟩ := hconst x hx y hy
    exact ⟨by simp only [he', h1, h2], h2, h3⟩
  · rw [he'img x hx, he'img y hy]
    exact (hdisj x hx y hy hne).mono (image_mono (hOK x hx)) (image_mono (hOK y hy))
  · obtain ⟨x, hx, p, hp, rfl⟩ := mem_iUnion₂.1 (hZO (hcore hm))
    have hp1 : ‖p.1‖ < 1 :=
      not_le.1 fun h => hm.2 (((hch' x hx).mem_side p (hOK x hx p hp)).2 h)
    refine ⟨x, hx, E (τ x) p, ⟨mem_ball_zero_iff.2 ?_, hp.2⟩,
      congrArg (e x) ((hs x hx).left_inv p)⟩
    rw [(hs x hx).fst p hp1.le]
    linarith
  · rw [hpar y hy]
    refine exists_congr fun x => and_congr_right fun hx => ⟨?_, fun h => ?_⟩
    · rintro ⟨p, hp, hpy⟩
      have hn := (hch' x hx).norm_eq_one_of_mem_edge hU hPU hιo hp hy.1 hpy
      have h1 : φ y = 1 := hy.2
      rw [(hch x hx).2.2 y (show 0 ≤ P.height y from (show P.height y = 0 from hy.1).ge) p hp
        (by linarith) hpy.symm, Circle.coe_eq_one] at h1
      have ht := (hch x hx).2.1.abs_lt_half_of_eq_one h1
      rw [he'img x hx]
      refine ⟨p, ?_, hpy⟩
      show E (τ x) p ∈ wideBox
      rw [((hs x hx).eq_self hn.le (by linarith)).1]
      exact ⟨mem_ball_zero_iff.2 (by rw [hn]; norm_num), abs_lt.1 (by linarith)⟩
    · rw [he'img x hx] at h
      exact image_mono (hOK x hx) h

end Canon.Sutured

end
