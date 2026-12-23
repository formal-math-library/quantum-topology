/-
The band that joins two strands at a puncture along a resolution.
-/
import Canon.Lemmas.Skein.RogerYang.Span.Merge.Strand
import Canon.Lemmas.Skein.RogerYang.Span.Merge.Param
import Canon.Lemmas.Skein.RibbonSurgery.PieceSystemBase
import Canon.Lemmas.Skein.CrossingChange

/-!
# Joining two strands at a puncture

Two ends of a parametrised link fill, as the standard strands, a ball around a puncture.  The band
`joinBand` follows the arc of the higher end up to the ball, runs through
an inner band, for instance a resolution, and
follows the arc of the lower end.

## Main definitions and statements

* `Skein.RogerYang.Merge.IsPairIn`, `IsStrandPair`: the hypothesis on the two ends.
* `Skein.RogerYang.Merge.IsInnerBand`: the bands which can join the two ends.
* `Skein.RogerYang.Merge.joinBand`, with its regularity, injectivity and image.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.RogerYang.Merge

open Straighten RibbonSurgery

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {V : Set Sbar}

/-- The `j₁`-th arc ends and the `j₂`-th arc starts as the higher and the lower standard strand in
the oriented ball `φ`, which has the line over a puncture as axis, with the inverse speeds `c₁`
and `c₂`; the link has no other point in the part `K` of the ball. -/
structure IsPairIn (o : Manifold.Orientation (𝓡 2) Sbar) (V : Set Sbar) (v : Sbar)
    (φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) (K : Set (EuclideanSpace ℝ (Fin 3))) {n m : ℕ}
    (c : Fin n → ℝ × ℝ → Sbar × ℝ) (a : Fin m → ℝ × ℝ → Sbar × ℝ) (j₁ j₂ : Fin m) (c₁ c₂ : ℝ) :
    Prop where
  isLinkParam : IsLinkParam V c a
  isOrientedBall : IsOrientedBall (thickenedOrientation o) φ
  mem_iff : ∀ p ∈ K, (φ p).1 ∈ V ↔ p 0 = 0 ∧ p 1 = 0
  fst_axis : (φ 0).1 = v
  inter_ball : bandSystemSet c a ∩ φ '' K = φ '' (punctureStrands ∩ standardBall)
  left_mem : c₁ ∈ Ioo 0 (1 / 6)
  right_mem : c₂ ∈ Ioo 0 (1 / 6)
  upper : ∀ x ∈ Icc (-3 : ℝ) 0, ∀ s ∈ Icc (-1 : ℝ) 1,
    a j₁ (1 + c₁ * x, s) = φ !₂[x, 0, 1 + s / 4]
  lower : ∀ x ∈ Icc (0 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
    a j₂ (c₂ * x, s) = φ !₂[x, 0, -1 + s / 4]

/-- A pair of ends in the whole ball. -/
abbrev IsStrandPair (o : Manifold.Orientation (𝓡 2) Sbar) (V : Set Sbar) (v : Sbar)
    (φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) {n m : ℕ} (c : Fin n → ℝ × ℝ → Sbar × ℝ)
    (a : Fin m → ℝ × ℝ → Sbar × ℝ) (j₁ j₂ : Fin m) (c₁ c₂ : ℝ) : Prop :=
  IsPairIn o V v φ standardBall c a j₁ j₂ c₁ c₂

/-- An embedded band in the part `K` of the standard ball and off the axis, which is the higher
standard strand left of `-1` and the lower one right of `1`. -/
structure IsInnerBand (K : Set (EuclideanSpace ℝ (Fin 3)))
    (W : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  contDiff : ContDiff ℝ ∞ W
  apply_of_le : ∀ x s, x ≤ -1 → W (x, s) = !₂[x, 0, 1 + s / 4]
  apply_of_ge : ∀ x s, 1 ≤ x → W (x, s) = !₂[x, 0, -1 + s / 4]
  mem : ∀ p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, W p ∈ K ∩ standardBall
  injOn : InjOn W (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)
  injective_fderiv : ∀ p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, Function.Injective (fderiv ℝ W p)
  ne_axis : ∀ p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, ¬(W p 0 = 0 ∧ W p 1 = 0)

/-- The band of a resolution is an inner band. -/
theorem isInnerBand_resBand {e : ℝ} (he : |e| = 1) :
    IsInnerBand standardBall (resBand e) :=
  ⟨contDiff_resBand e, fun _ s hx => resBand_of_le e s hx, fun _ s hx => resBand_of_ge e s hx,
    fun _ hp => ⟨resBand_mem_standardBall he hp, resBand_mem_standardBall he hp⟩,
    (resBand_injective e).injOn, fun p _ => injective_fderiv_resBand e p,
    fun p _ => resBand_ne_axis he p⟩

variable {K : Set (EuclideanSpace ℝ (Fin 3))} {W : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
  {c₁ c₂ : ℝ} {X : ℝ → ℝ}

/-- An inner band, rescaled, is smooth. -/
theorem IsInnerBand.contDiff_window (hW : IsInnerBand K W) (hX : IsWindowScale c₁ c₂ X) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => W (X p.1, p.2) :=
  hW.contDiff.comp ((hX.isIncrDiffeo.1.comp contDiff_fst).prodMk contDiff_snd)

/-- An inner band, rescaled, is immersed. -/
theorem IsInnerBand.injective_fderiv_window (hW : IsInnerBand K W)
    (hX : IsWindowScale c₁ c₂ X) {p : ℝ × ℝ}
    (hp : ((X p.1, p.2) : ℝ × ℝ) ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) :
    Function.Injective (fderiv ℝ (fun p : ℝ × ℝ => W (X p.1, p.2)) p) := by
  have hA : HasFDerivAt (fun p : ℝ × ℝ => (X p.1, p.2))
      ((deriv X p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (((hX.isIncrDiffeo.1.differentiable (by simp) p.1).hasDerivAt).comp_hasFDerivAt p
      hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have hB : HasFDerivAt (fun p : ℝ × ℝ => W (X p.1, p.2)) _ p :=
    (hW.contDiff.differentiable (by simp) _).hasFDerivAt.comp p hA
  rw [hB.fderiv]
  refine (hW.injective_fderiv _ hp).comp ?_
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  simpa [(hX.isIncrDiffeo.2.1 p.1).ne'] using h

/-- The band which follows `A₁` up to the ball, the inner band `W` in it and `A₂` after it. -/
def joinBand (φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) (W : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (X : ℝ → ℝ) (c₁ c₂ : ℝ) (A₁ A₂ : ℝ × ℝ → Sbar × ℝ) (p : ℝ × ℝ) : Sbar × ℝ :=
  if p.1 ≤ -(2 * c₁) then A₁ (1 + p.1, p.2)
  else if p.1 < 2 * c₂ then φ (W (X p.1, p.2)) else A₂ p

variable {o : Manifold.Orientation (𝓡 2) Sbar} {v : Sbar}
  {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ} {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ}
  {a : Fin m → ℝ × ℝ → Sbar × ℝ} {j₁ j₂ : Fin m}

namespace IsPairIn

variable (h : IsPairIn o V v φ K c a j₁ j₂ c₁ c₂)
include h

theorem eq_of_mem_ball {x : Sbar × ℝ} (hx : x ∈ bandSystemSet c a) (hb : x ∈ φ '' K) :
    (∃ t ∈ Icc (1 - 3 * c₁) 1, ∃ s ∈ Icc (-1 : ℝ) 1, x = a j₁ (t, s)) ∨
      ∃ t ∈ Icc 0 (3 * c₂), ∃ s ∈ Icc (-1 : ℝ) 1, x = a j₂ (t, s) := by
  obtain ⟨q, ⟨hq, hqb⟩, rfl⟩ := h.inter_ball.subset ⟨hx, hb⟩
  have h0 := abs_le.1 (hqb 0)
  have hc₁ := h.left_mem.1
  have hc₂ := h.right_mem.1
  rcases hq with ⟨hy, hx0, hz⟩ | ⟨hy, hx0, hz⟩
  · have hs : 4 * (q 2 - 1) ∈ Icc (-1 : ℝ) 1 := by
      constructor <;> linarith [abs_le.1 hz]
    refine Or.inl ⟨1 + c₁ * q 0, ⟨by nlinarith, by nlinarith⟩, _, hs, ?_⟩
    rw [h.upper (q 0) ⟨h0.1, hx0⟩ _ hs]
    congr 1
    ext k
    fin_cases k <;> simp [hy]
  · have hs : 4 * (q 2 + 1) ∈ Icc (-1 : ℝ) 1 := by
      constructor <;> linarith [abs_le.1 hz]
    refine Or.inr ⟨c₂ * q 0, ⟨by nlinarith, by nlinarith⟩, _, hs, ?_⟩
    rw [h.lower (q 0) ⟨hx0, h0.2⟩ _ hs]
    congr 1
    ext k
    fin_cases k <;> simp [hy]

theorem mem_bandRect_of_left {t s : ℝ} (ht : t ∈ Icc (1 - 3 * c₁) 1) (hs : s ∈ Icc (-1 : ℝ) 1) :
    ((t, s) : ℝ × ℝ) ∈ bandRect :=
  ⟨⟨by linarith [h.left_mem.2, ht.1], ht.2⟩, hs⟩

theorem mem_bandRect_of_right {t s : ℝ} (ht : t ∈ Icc 0 (3 * c₂)) (hs : s ∈ Icc (-1 : ℝ) 1) :
    ((t, s) : ℝ × ℝ) ∈ bandRect :=
  ⟨⟨ht.1, by linarith [h.right_mem.2, ht.2]⟩, hs⟩

/-- A point of an arc in the ball lies on one of the two strands. -/
theorem mem_strand {j : Fin m} {p : ℝ × ℝ} (hp : p ∈ bandRect)
    (hb : a j p ∈ φ '' K) :
    (j = j₁ ∧ 1 - 3 * c₁ ≤ p.1) ∨ (j = j₂ ∧ p.1 ≤ 3 * c₂) := by
  have h5 := h.isLinkParam.2.2.2.2.1
  rcases h.eq_of_mem_ball (Or.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ hp⟩)) hb with
    ⟨t, ht, s, hs, e'⟩ | ⟨t, ht, s, hs, e'⟩
  · obtain ⟨rfl, rfl⟩ := h5 _ _ p hp _ (h.mem_bandRect_of_left ht hs) e'
    exact Or.inl ⟨rfl, ht.1⟩
  · obtain ⟨rfl, rfl⟩ := h5 _ _ p hp _ (h.mem_bandRect_of_right ht hs) e'
    exact Or.inr ⟨rfl, ht.2⟩

/-- The closed components miss the ball. -/
theorem notMem_ball_of_mem_bandSet {x : Sbar × ℝ} (hx : x ∈ bandSet c) :
    x ∉ φ '' K := fun hb => by
  rcases h.eq_of_mem_ball (Or.inl hx) hb with ⟨t, ht, s, hs, rfl⟩ | ⟨t, ht, s, hs, rfl⟩
  · exact disjoint_left.1 h.isLinkParam.2.2.2.2.2.2.2.2 hx
      (mem_iUnion.2 ⟨j₁, mem_image_of_mem _ (h.mem_bandRect_of_left ht hs)⟩)
  · exact disjoint_left.1 h.isLinkParam.2.2.2.2.2.2.2.2 hx
      (mem_iUnion.2 ⟨j₂, mem_image_of_mem _ (h.mem_bandRect_of_right ht hs)⟩)

theorem joinBand_left (hX : IsWindowScale c₁ c₂ X) (hW : IsInnerBand K W) {u s : ℝ} (hu : u ≤ -c₁)
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    joinBand φ W X c₁ c₂ (a j₁) (a j₂) (u, s) = a j₁ (1 + u, s) := by
  by_cases h' : u ≤ -(2 * c₁)
  · exact if_pos h'
  · have hc := hX.left_pos
    have hx : u / c₁ ∈ Icc (-3 : ℝ) (-1) := by
      rw [mem_Icc, le_div_iff₀ hc, div_le_iff₀ hc]
      constructor <;> linarith
    rw [joinBand, if_neg h', if_pos (by linarith [hX.right_pos]), hX.apply_of_le u hu,
      hW.apply_of_le _ s hx.2, ← h.upper _ ⟨hx.1, hx.2.trans (by norm_num)⟩ s hs]
    congr 3
    exact mul_div_cancel₀ u hc.ne'

theorem joinBand_right (hX : IsWindowScale c₁ c₂ X) (hW : IsInnerBand K W) {u s : ℝ} (hu : c₂ ≤ u)
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    joinBand φ W X c₁ c₂ (a j₁) (a j₂) (u, s) = a j₂ (u, s) := by
  have hneg : ¬u ≤ -(2 * c₁) := by linarith [hX.left_pos, hX.right_pos]
  by_cases h' : u < 2 * c₂
  · have hc := hX.right_pos
    have hx : u / c₂ ∈ Icc (1 : ℝ) 3 := by
      rw [mem_Icc, le_div_iff₀ hc, div_le_iff₀ hc]
      constructor <;> linarith
    rw [joinBand, if_neg hneg, if_pos h', hX.apply_of_ge u hu, hW.apply_of_ge _ s hx.1,
      ← h.lower _ ⟨le_trans (by norm_num) hx.1, hx.2⟩ s hs]
    congr 2
    exact mul_div_cancel₀ u hc.ne'
  · rw [joinBand, if_neg hneg, if_neg h']

theorem joinBand_mid (hX : IsWindowScale c₁ c₂ X) (hW : IsInnerBand K W) {u s : ℝ}
    (hu : u ∈ Icc (-(3 * c₁)) (3 * c₂)) (hs : s ∈ Icc (-1 : ℝ) 1) :
    joinBand φ W X c₁ c₂ (a j₁) (a j₂) (u, s) = φ (W (X u, s)) := by
  have hc₁ := hX.left_pos
  have hc₂ := hX.right_pos
  rcases le_or_gt u (-(2 * c₁)) with h₁ | h₁
  · have hx : u / c₁ ∈ Icc (-3 : ℝ) (-1) := by
      rw [mem_Icc, le_div_iff₀ hc₁, div_le_iff₀ hc₁]
      constructor <;> linarith [hu.1]
    rw [joinBand, if_pos h₁, hX.apply_of_le u (by linarith), hW.apply_of_le _ s hx.2,
      ← h.upper _ ⟨hx.1, hx.2.trans (by norm_num)⟩ s hs]
    congr 3
    exact (mul_div_cancel₀ u hc₁.ne').symm
  · rcases lt_or_ge u (2 * c₂) with h₂ | h₂
    · rw [joinBand, if_neg (not_le.2 h₁), if_pos h₂]
    · have hx : u / c₂ ∈ Icc (1 : ℝ) 3 := by
        rw [mem_Icc, le_div_iff₀ hc₂, div_le_iff₀ hc₂]
        constructor <;> linarith [hu.2]
      rw [joinBand, if_neg (not_le.2 h₁), if_neg (not_lt.2 h₂), hX.apply_of_ge u (by linarith),
        hW.apply_of_ge _ s hx.1, ← h.lower _ ⟨le_trans (by norm_num) hx.1, hx.2⟩ s hs]
      congr 2
      exact (mul_div_cancel₀ u hc₂.ne').symm

/-- Near every parameter the band is the window of one of the arcs or a window of the ball. -/
theorem joinBand_cases (hX : IsWindowScale c₁ c₂ X) (hW : IsInnerBand K W) (q : ℝ × ℝ) :
    (q.1 < -c₁ ∧ joinBand φ W X c₁ c₂ (a j₁) (a j₂) =ᶠ[𝓝[Icc (-1) 1 ×ˢ Icc (-1) 1] q]
        fun p => a j₁ (1 + p.1, p.2)) ∨
      (c₂ < q.1 ∧ joinBand φ W X c₁ c₂ (a j₁) (a j₂) =ᶠ[𝓝[Icc (-1) 1 ×ˢ Icc (-1) 1] q] a j₂) ∨
      (q.1 ∈ Ioo (-(3 * c₁)) (3 * c₂) ∧ joinBand φ W X c₁ c₂ (a j₁) (a j₂)
        =ᶠ[𝓝[Icc (-1) 1 ×ˢ Icc (-1) 1] q] fun p => φ (W (X p.1, p.2))) := by
  rcases lt_or_ge q.1 (-c₁) with h₁ | h₁
  · refine Or.inl ⟨h₁, eventually_nhdsWithin_iff.2 ?_⟩
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h₁] with p hp hpS
    exact h.joinBand_left hX hW (le_of_lt hp) hpS.2
  rcases lt_or_ge c₂ q.1 with h₂ | h₂
  · refine Or.inr (Or.inl ⟨h₂, eventually_nhdsWithin_iff.2 ?_⟩)
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h₂] with p hp hpS
    exact h.joinBand_right hX hW (le_of_lt hp) hpS.2
  · have hq : q.1 ∈ Ioo (-(3 * c₁)) (3 * c₂) := by
      constructor <;> linarith [hX.left_pos, hX.right_pos]
    refine Or.inr (Or.inr ⟨hq, eventually_nhdsWithin_iff.2 ?_⟩)
    filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds hq] with p hp hpS
    exact h.joinBand_mid hX hW ⟨le_of_lt hp.1, le_of_lt hp.2⟩ hpS.2

/-- The joining band is smooth. -/
theorem contMDiffOn_joinBand (hX : IsWindowScale c₁ c₂ X) (hW : IsInnerBand K W) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (joinBand φ W X c₁ c₂ (a j₁) (a j₂))
      (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
  have hA := h.isLinkParam.2.2.1
  intro q hq
  have hc₁ := h.left_mem
  have hc₂ := h.right_mem
  rcases h.joinBand_cases hX hW q with ⟨hu, he⟩ | ⟨hu, he⟩ | ⟨hu, he⟩
  · refine ContMDiffWithinAt.congr_of_eventuallyEq ?_ he (he.self_of_nhdsWithin hq)
    have haff : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 + p.1, p.2) := by fun_prop
    refine (((hA j₁) (1 + q.1, q.2) ⟨⟨by linarith [hq.1.1], by linarith [hc₁.1]⟩, hq.2⟩).comp q
      (haff.contMDiff q).contMDiffWithinAt
      (s := (Icc (-1) 1 ×ˢ Icc (-1) 1) ∩ {p | p.1 < -c₁}) fun p hp => ?_).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_fst continuous_const).mem_nhds hu)))
    exact ⟨⟨show 0 ≤ 1 + p.1 by linarith [hp.1.1.1],
      show 1 + p.1 ≤ 1 by linarith [show p.1 < -c₁ from hp.2, hc₁.1]⟩, hp.1.2⟩
  · refine ContMDiffWithinAt.congr_of_eventuallyEq ?_ he (he.self_of_nhdsWithin hq)
    refine (((hA j₂) q ⟨⟨by linarith [hc₂.1], hq.1.2⟩, hq.2⟩).mono_of_mem_nhdsWithin ?_)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const continuous_fst).mem_nhds hu)] with p hp hp'
    exact ⟨⟨by linarith [hc₂.1], hp.1.2⟩, hp.2⟩
  · refine ContMDiffWithinAt.congr_of_eventuallyEq ?_ he (he.self_of_nhdsWithin hq)
    exact ((h.isOrientedBall.1.comp (hW.contDiff_window hX).contMDiff) q).contMDiffWithinAt

/-- The joining band is immersed. -/
theorem injective_mfderivWithin_joinBand (hX : IsWindowScale c₁ c₂ X) (hW : IsInnerBand K W)
    {q : ℝ × ℝ}
    (hq : q ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (joinBand φ W X c₁ c₂ (a j₁) (a j₂)) (Icc (-1) 1 ×ˢ Icc (-1) 1) q) := by
  have hA := h.isLinkParam.2.2.1
  have hA' := h.isLinkParam.2.2.2.1
  have hS : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q :=
    (((uniqueDiffOn_Icc (by norm_num)).prod (uniqueDiffOn_Icc (by norm_num))) q
      hq).uniqueMDiffWithinAt
  have hR : UniqueMDiffOn 𝓘(ℝ, ℝ × ℝ) bandRect :=
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))).uniqueMDiffOn
  have hc₁ := h.left_mem
  have hc₂ := h.right_mem
  rcases h.joinBand_cases hX hW q with ⟨hu, he⟩ | ⟨hu, he⟩ | ⟨hu, he⟩
  · have hq' : ((1 + 1 * q.1, q.2) : ℝ × ℝ) ∈ bandRect :=
      ⟨⟨by linarith [hq.1.1], by linarith [hc₁.1]⟩, hq.2⟩
    refine injective_mfderivWithin_of_eventuallyEq_window (τ := 1) (w := 1) one_ne_zero hS
      (he.trans (Eventually.of_forall fun p => by simp))
      (by simpa using he.self_of_nhdsWithin hq)
      ((hA j₁ _ hq').mdifferentiableWithinAt (by simp)) ?_
      (eventually_mem_nhdsWithin) (hR _ hq') (hA' j₁ _ hq')
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_fst continuous_const).mem_nhds hu)] with p hp hp'
    exact ⟨⟨by linarith [hp.1.1], by linarith [hc₁.1, show p.1 < -c₁ from hp']⟩, hp.2⟩
  · have hq' : ((0 + 1 * q.1, q.2) : ℝ × ℝ) ∈ bandRect :=
      ⟨⟨by linarith [hc₂.1], by linarith [hq.1.2]⟩, hq.2⟩
    refine injective_mfderivWithin_of_eventuallyEq_window (τ := 0) (w := 1) one_ne_zero hS
      (he.trans (Eventually.of_forall fun p => by simp))
      (by simpa using he.self_of_nhdsWithin hq)
      ((hA j₂ _ hq').mdifferentiableWithinAt (by simp)) ?_
      (eventually_mem_nhdsWithin) (hR _ hq') (hA' j₂ _ hq')
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const continuous_fst).mem_nhds hu)] with p hp hp'
    exact ⟨⟨by linarith [hc₂.1, show c₂ < p.1 from hp'], by linarith [hp.1.2]⟩, hp.2⟩
  · have hP := hW.contDiff_window hX
    have hφ := h.isOrientedBall
    rw [he.mfderivWithin_eq (he.self_of_nhdsWithin hq)]
    change Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (φ ∘ fun p : ℝ × ℝ => W (X p.1, p.2)) (Icc (-1) 1 ×ˢ Icc (-1) 1) q)
    rw [mfderivWithin_eq_mfderiv hS ((hφ.1.comp hP.contMDiff).mdifferentiable (by simp) q)]
    rw [mfderiv_comp q (hφ.1.mdifferentiable (by simp) _)
      (hP.contMDiff.mdifferentiable (by simp) q), mfderiv_eq_fderiv]
    exact (hφ.bijective_mfderiv _).1.comp (hW.injective_fderiv_window hX
      ⟨hX.image_Icc.subset (mem_image_of_mem X (Ioo_subset_Icc_self hu)), hq.2⟩)

end IsPairIn

end Skein.RogerYang.Merge
