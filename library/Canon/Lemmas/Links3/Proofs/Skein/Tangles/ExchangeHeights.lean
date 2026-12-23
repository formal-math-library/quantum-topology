import Canon.Bridge.Proofs.Export.Skein.ReturningArc.Raise
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.HeightWindow
import Canon.Lemmas.Skein.Cut.Shrink
import Canon.Lemmas.Tangle.Reparam
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# The heights of an exchange of states

A change of heights brings the standard pictures of an exchange of states at the boundary of a
surface, two strands and a cap, into one slanted plane, in the middle of the unit interval.

## Main definitions and results

* `Published3.Links.Tangles.IsExchangeShift`: the change of heights.
* `Published3.Links.Tangles.exists_isExchangeShift`: it exists.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.Tangles

/-- A change of heights with values in the unit interval, of slope `1 / 16` at the heights of the
standard pictures of an exchange of states, which brings the other heights near the ends of the
unit interval. -/
theorem exists_exchangeLevel {f : ℝ → ℝ} (hf : Skein.IsHeightChange f) :
    ∃ G : ℝ → ℝ, Skein.IsHeightChange G ∧ (∀ z, G z ∈ Ioo (0 : ℝ) 1) ∧
      (∀ t ∈ Icc (-(1 / 8)) (9 / 8 : ℝ), G (f t) = 1 / 2 + (t - 1 / 2) / 16) ∧
      G (f (-(1 / 4))) ≤ 1 / 4 ∧ 3 / 4 ≤ G (f (5 / 4)) := by
  have hs : ContDiff ℝ ∞ Real.sigmoid :=
    contDiff_sigmoid.of_le le_top
  have hd : ∀ c t, HasDerivAt (fun t => c + Real.sigmoid t / 4)
      (Real.sigmoid t * (1 - Real.sigmoid t) / 4) t := fun c t =>
    ((Real.hasDerivAt_sigmoid t).div_const 4).const_add c
  have hd' : ∀ c t, 0 < deriv (fun t => c + Real.sigmoid t / 4) t := fun c t => by
    rw [(hd c t).deriv]
    have := mul_pos (Real.sigmoid_pos t) (sub_pos.2 (Real.sigmoid_lt_one t))
    positivity
  have hm : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 1 / 2 + (t - 1 / 2) / 16) (1 / 16) t := fun t =>
    (((hasDerivAt_id t).sub_const _).div_const 16).const_add _
  have hc : ∀ c : ℝ, ContDiff ℝ ∞ fun t => c + Real.sigmoid t / 4 := fun c =>
    contDiff_const.add (hs.div_const 4)
  obtain ⟨φ, hφ, hφ', hφ0, hφ1⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := -(1 / 4)) (b := -(1 / 8)) (by norm_num) isOpen_univ isOpen_univ (subset_univ _)
    (subset_univ _) (hc 0).contDiffOn
    (show ContDiff ℝ ∞ fun t : ℝ => 1 / 2 + (t - 1 / 2) / 16 by fun_prop).contDiffOn
    (fun t _ => hd' 0 t) (fun t _ => by rw [(hm t).deriv]; norm_num) fun t ht => by
      linarith [Real.sigmoid_lt_one t, ht.1]
  obtain ⟨γ, hγ, hγ', hγ0, hγ1⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := 9 / 8) (b := 5 / 4) (by norm_num) isOpen_univ isOpen_univ (subset_univ _)
    (subset_univ _) hφ.contDiffOn (hc (3 / 4)).contDiffOn (fun t _ => hφ' t) (fun t _ => hd' _ t)
    fun t ht => by
      rw [hφ1 t (by linarith [ht.1])]
      linarith [Real.sigmoid_pos t, ht.2]
  obtain ⟨g, hg, hgf⟩ := TangleB.IsIncrDiffeo.exists_extension (a := -1) (b := 2) (by norm_num)
    isOpen_univ (subset_univ _) hf.1.contDiffOn fun t _ => hf.2 t
  have key : ∀ t ∈ Icc (-1 : ℝ) 2, γ (invFun g (f t)) = γ t := fun t ht => by
    rw [← hgf ht, hg.invFun_apply]
  have hlow : ∀ t ≤ -(1 / 4), γ t = 0 + Real.sigmoid t / 4 := fun t ht => by
    rw [hγ0 t (by linarith), hφ0 t ht]
  have hmono := (strictMono_of_deriv_pos hγ').monotone
  refine ⟨γ ∘ invFun g, ⟨hγ.comp hg.invFun.contDiff, fun t => ?_⟩, fun z => ⟨?_, ?_⟩,
    fun t ht => ?_, ?_, ?_⟩
  · rw [((hγ.differentiable (by simp) _).hasDerivAt.comp t (hg.invFun.hasDerivAt t)).deriv]
    exact mul_pos (hγ' _) (hg.invFun.deriv_pos t)
  · refine lt_of_lt_of_le ?_ (hmono (min_le_left (invFun g z) (-(1 / 4))))
    rw [hlow _ (min_le_right _ _)]
    linarith [Real.sigmoid_pos (min (invFun g z) (-(1 / 4)))]
  · refine lt_of_le_of_lt (hmono (le_max_left (invFun g z) (5 / 4))) ?_
    rw [hγ1 _ (le_max_right _ _)]
    linarith [Real.sigmoid_lt_one (max (invFun g z) (5 / 4))]
  · rw [comp_apply, key t ⟨by linarith [ht.1], by linarith [ht.2]⟩, hγ0 t ht.2, hφ1 t ht.1]
  · rw [comp_apply, key _ (by norm_num), hlow _ le_rfl]
    linarith [Real.sigmoid_lt_one (-(1 / 4))]
  · rw [comp_apply, key _ (by norm_num), hγ1 _ le_rfl]
    linarith [Real.sigmoid_pos (5 / 4)]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {ψ : EuclideanHalfSpace 2 → F} {f : ℝ → ℝ}

/-- The change of heights `h` brings the standard pictures of an exchange of states, in the chart
`ψ × f`, into a slanted plane, and keeps the other heights near the ends of the unit interval. -/
structure IsExchangeShift (ψ : EuclideanHalfSpace 2 → F) (f : ℝ → ℝ) (h : F × ℝ → ℝ) : Prop where
  contMDiff : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ h
  deriv_pos : ∀ x z, 0 < deriv (fun t => h (x, t)) z
  mem : ∀ p, h p ∈ Ioo (0 : ℝ) 1
  lt_of_mem_boundary : ∀ x ∈ (𝓡∂ 2).boundary F, ∀ y ∈ (𝓡∂ 2).boundary F, ∀ z w, z < w →
    h (x, z) < h (y, w)
  apply_chart : ∀ y : EuclideanHalfSpace 2, y.1 0 ≤ 5 / 2 → |y.1 1| ≤ 1 →
    ∀ t ∈ Icc (-(1 / 8)) (9 / 8 : ℝ), h (ψ y, f t) = 1 / 2 + (t - 1 / 2) / 16 +
      (1 - y.1 1) * (1 - Real.smoothTransition (1 - y.1 0)) / 32
  apply_low : ∀ x, ∀ z ≤ f (-(1 / 4)), h (x, z) ≤ 1 / 4
  apply_high : ∀ x, ∀ z, f (5 / 4) ≤ z → 3 / 4 ≤ h (x, z)

/-- The shift of the heights in the coordinates of the chart. -/
def exchangeShift (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.smoothTransition (7 / 2 - v 0) * Real.smoothTransition (2 - v 1 ^ 2) *
    ((1 - v 1) * (1 - Real.smoothTransition (1 - v 0)) / 32)

/-- The shift of the heights is smooth. -/
theorem contDiff_exchangeShift : ContDiff ℝ ∞ exchangeShift := by
  unfold exchangeShift
  have := Real.smoothTransition.contDiff (n := ⊤)
  fun_prop

/-- The heights stay far from the standard pictures. -/
theorem exchangeShift_eq_zero {v : EuclideanSpace ℝ (Fin 2)} (h : 4 ≤ v 0 ∨ 2 ≤ |v 1|) :
    exchangeShift v = 0 := by
  rcases h with h | h
  · rw [exchangeShift, Real.smoothTransition.zero_of_nonpos (x := 7 / 2 - v 0) (by linarith)]
    ring
  · rw [exchangeShift, Real.smoothTransition.zero_of_nonpos (x := 2 - v 1 ^ 2)
      (by rw [← sq_abs]; nlinarith)]
    ring

variable [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {o : Manifold.Orientation (𝓡∂ 2) F}

/-- **The change of heights exists.** -/
theorem exists_isExchangeShift (hψ : Canon.Skein.IsPositiveHalfPlaneChart o.toOther ψ)
    (hf : Skein.IsHeightChange f) : ∃ h, IsExchangeShift ψ f h := by
  obtain ⟨G, hG, hG01, hGf, hGl, hGh⟩ := exists_exchangeLevel hf
  set g : EuclideanHalfSpace 2 → ℝ := fun x => exchangeShift x.1
  set K : Set (EuclideanHalfSpace 2) := {x | ∀ k, |x.val k| ≤ 4}
  have hKc : IsCompact K := Skein.isCompact_halfSquare 4
  have hgs : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ g := contDiff_exchangeShift.contMDiff.comp (𝓡∂ 2).contMDiff
  have h0 : ∀ x, x ∉ K → g x = 0 := fun x hx => by
    refine exchangeShift_eq_zero ?_
    by_contra! h
    exact hx (Fin.forall_fin_two.2 ⟨(abs_of_nonneg x.2).trans_le h.1.le, by linarith [h.2]⟩)
  obtain ⟨A, hA⟩ := hKc.exists_bound_of_continuousOn hgs.continuous.continuousOn
  have hgψ : ∀ x, extend ψ g 0 (ψ x) = g x := fun x => hψ.1.injective.extend_apply _ _ x
  have hgA : ∀ y, |extend ψ g 0 y| ≤ max A 0 := fun y => by
    by_cases hy : y ∈ range ψ
    · obtain ⟨x, rfl⟩ := hy
      rw [hgψ]
      by_cases hx : x ∈ K
      · exact (hA x hx).trans (le_max_left _ _)
      · rw [h0 x hx, abs_zero]
        exact le_max_right _ _
    · rw [extend_apply' _ _ _ hy, Pi.zero_apply, abs_zero]
      exact le_max_right _ _
  have hgb : ∀ x ∈ (𝓡∂ 2).boundary F, extend ψ g 0 x = 0 := fun x hx => by
    by_cases hy : x ∈ range ψ
    · obtain ⟨y, rfl⟩ := hy
      rw [hgψ]
      show exchangeShift y.1 = 0
      rw [exchangeShift, hψ.zero_of_isBoundaryPoint hx,
        Real.smoothTransition.one_of_one_le (x := 1 - 0) (by norm_num)]
      ring
    · exact extend_apply' _ _ _ hy
  obtain ⟨h, hh, hpos, h1, h2, h3⟩ := exists_heightShift
    (Export.contMDiff_extend_chart hψ hgs hKc h0) hgA (1 / 2) (r := 1 / 8) (R := 1 / 4)
    (by norm_num) (by norm_num)
  have hmono : ∀ x, StrictMono fun t => h (x, t) := fun x => strictMono_of_deriv_pos (hpos x)
  have hGm := (strictMono_of_deriv_pos hG.2)
  have hlow : ∀ x z, G z ≤ 1 / 4 → h (x, G z) = G z := fun x z hz =>
    h2 x _ (le_abs.2 (.inr (by linarith)))
  have hhigh : ∀ x z, 3 / 4 ≤ G z → h (x, G z) = G z := fun x z hz =>
    h2 x _ (le_abs.2 (.inl (by linarith)))
  refine ⟨fun p => h (p.1, G p.2), ?_, fun x z => ?_, fun p => ⟨?_, ?_⟩,
    fun x hx y hy z w hzw => ?_, fun y hy0 hy1 t ht => ?_, fun x z hz => ?_, fun x z hz => ?_⟩
  · exact hh.comp (contMDiff_fst.prodMk (hG.1.contMDiff.comp contMDiff_snd))
  · have d1 := (differentiableAt_of_deriv_ne_zero (hpos x (G z)).ne').hasDerivAt
    exact (mul_pos (hpos _ _) (hG.2 z)).trans_eq
      (d1.comp z (hG.1.differentiable (by simp) z).hasDerivAt).deriv.symm
  · rw [← h2 p.1 0 (by norm_num)]
    exact hmono p.1 (hG01 p.2).1
  · rw [← h2 p.1 1 (by norm_num)]
    exact hmono p.1 (hG01 p.2).2
  · simp only [h3 x _ (hgb x hx), h3 y _ (hgb y hy)]
    exact hGm hzw
  · have e : extend ψ g 0 (ψ y) = (1 - y.1 1) * (1 - Real.smoothTransition (1 - y.1 0)) / 32 := by
      rw [hgψ]
      show exchangeShift y.1 = _
      have := abs_le.1 hy1
      rw [exchangeShift, Real.smoothTransition.one_of_one_le (x := 7 / 2 - y.1 0) (by linarith),
        Real.smoothTransition.one_of_one_le (x := 2 - y.1 1 ^ 2) (by nlinarith)]
      ring
    have hb := abs_le.1 hy1
    have ht0 := Real.smoothTransition.nonneg (1 - y.1 0)
    have ht1 := Real.smoothTransition.le_one (1 - y.1 0)
    simp only [hGf t ht]
    rw [h1, e]
    rw [e, abs_of_nonneg (a := _ / 32) (div_nonneg (mul_nonneg (by linarith) (by linarith))
      (by norm_num))]
    have h4 : |1 / 2 + (t - 1 / 2) / 16 - 1 / 2| ≤ 5 / 128 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    have h5 : (1 - y.1 1) * (1 - Real.smoothTransition (1 - y.1 0)) ≤ 2 * 1 :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    linarith
  · have := (hGm.monotone hz).trans hGl
    exact (hlow x z this).trans_le this
  · have := hGh.trans (hGm.monotone hz)
    exact this.trans_eq (hhigh x z this).symm

end Published3.Links.Tangles
