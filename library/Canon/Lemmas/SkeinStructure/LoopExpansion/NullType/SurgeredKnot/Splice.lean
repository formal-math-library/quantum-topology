/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Knot.Basic
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.Basic

/-!
# Families of knots spliced into a window

A window is a chart `q` on a box `Ioo lo hi × ball 0 R` in which an arc of a knot is the graph of
a curve with increasing first coordinate, the rest of the knot avoiding the part of the box over
that arc.  A family of such graphs with the ends of the arc gives a family of knots.

## Main results

* `SkeinStructure.NullType.IsGraph.exists_family`: the family of knots.
* `SkeinStructure.NullType.eq_of_eqOn_Ico`: a knot is determined by one period.
-/

open Set Metric Real Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinStructure.NullType

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The map `q` is a chart on the box `Ioo lo hi × ball 0 R`. -/
structure IsChartBox (q : ℝ × ℂ → E) (lo hi R : ℝ) : Prop where
  /-- The map is smooth on the box. -/
  contDiffOn : ContDiffOn ℝ ∞ q (Ioo lo hi ×ˢ ball 0 R)
  /-- The map is injective on the box. -/
  injOn : InjOn q (Ioo lo hi ×ˢ ball 0 R)
  /-- The derivative is injective at every point of the box. -/
  fderiv_injective : ∀ p ∈ Ioo lo hi ×ˢ ball 0 R, Function.Injective (fderiv ℝ q p)

/-- The closed curve `K` is on `[a, b]` the graph `(X, V)` in the box of `q`, with `X` increasing,
and avoids the part of the box over `[X a, X b]` elsewhere. -/
structure IsGraph (q : ℝ × ℂ → E) (lo hi R a b : ℝ) (X : ℝ → ℝ) (V : ℝ → ℂ) (K : ℝ → E) :
    Prop where
  /-- The height is smooth. -/
  contDiff_height : ContDiff ℝ ∞ X
  /-- The disc coordinate is smooth. -/
  contDiff_coord : ContDiff ℝ ∞ V
  /-- The height increases along the arc. -/
  deriv_pos : ∀ t ∈ Icc a b, 0 < deriv X t
  /-- The arc is in the box. -/
  mem : ∀ t ∈ Icc a b, (X t, V t) ∈ Ioo lo hi ×ˢ ball (0 : ℂ) R
  /-- The curve is the graph on the arc. -/
  eq : ∀ t ∈ Icc a b, K t = q (X t, V t)
  /-- The rest of the curve avoids the box over the arc. -/
  notMem : ∀ t ∈ Ioo b (a + 2 * π), K t ∉ q '' (Icc (X a) (X b) ×ˢ ball 0 R)

/-- A knot is determined by its values on one period. -/
theorem eq_of_eqOn_Ico {K K' : Knot.Link 𝓘(ℝ, E) E 1} {a : ℝ}
    (h : ∀ t ∈ Ico a (a + 2 * π), K 0 t = K' 0 t) : K = K' := by
  ext i t
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have ht := toIcoMod_mem_Ico Real.two_pi_pos a t
  have h1 := h _ ht
  rw [← self_sub_toIcoDiv_zsmul Real.two_pi_pos a t, zsmul_eq_mul,
    (K.periodic 0).sub_int_mul_eq, (K'.periodic 0).sub_int_mul_eq] at h1
  exact h1

variable {q : ℝ × ℂ → E} {lo hi R a b : ℝ} {X : ℝ → ℝ} {V : ℝ → ℂ}

/-- **Splice.** A smooth family of graphs in the box, constant near the ends of the arc, gives a
smooth family of knots which agree with the given knot off the arc. -/
theorem IsGraph.exists_family {K : Knot.Link 𝓘(ℝ, E) E 1} (h : IsGraph q lo hi R a b X V (K 0))
    (hq : IsChartBox q lo hi R) (hab : a < b) (hb : b < a + 2 * π) {δ : ℝ} (hδ : 0 < δ)
    {U : ℝ → ℝ → ℝ} {W : ℝ → ℝ → ℂ} (hU : ContDiff ℝ ∞ fun p : ℝ × ℝ => U p.1 p.2)
    (hW : ContDiff ℝ ∞ fun p : ℝ × ℝ => W p.1 p.2)
    (hends : ∀ u, ∀ t ∈ Icc a b, t ≤ a + δ ∨ b - δ ≤ t → U u t = X t ∧ W u t = V t)
    (hpos : ∀ u, ∀ t ∈ Icc a b, 0 < deriv (U u) t)
    (hnorm : ∀ u, ∀ t ∈ Icc a b, ‖W u t‖ < R) :
    ∃ G : ℝ → Knot.Link 𝓘(ℝ, E) E 1, ContDiff ℝ ∞ (fun p : ℝ × ℝ => G p.1 0 p.2) ∧
      ∀ u, IsGraph q lo hi R a b (U u) (W u) (G u 0) ∧
        ∀ t ∈ Ioo b (a + 2 * π), G u 0 t = K 0 t := by
  have hT := Real.two_pi_pos
  have hUu : ∀ u, ContDiff ℝ ∞ (U u) := fun u =>
    hU.comp ((contDiff_const (c := u)).prodMk contDiff_id)
  have hWu : ∀ u, ContDiff ℝ ∞ (W u) := fun u =>
    hW.comp ((contDiff_const (c := u)).prodMk contDiff_id)
  have ha' : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb' : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hUa : ∀ u, U u a = X a := fun u => (hends u a ha' (.inl (by linarith))).1
  have hUb : ∀ u, U u b = X b := fun u => (hends u b hb' (.inr (by linarith))).1
  have hmono : ∀ u, StrictMonoOn (U u) (Icc a b) := fun u =>
    strictMonoOn_of_deriv_pos (convex_Icc a b) (hUu u).continuous.continuousOn
      fun t ht => hpos u t (interior_subset ht)
  have hin : ∀ u, ∀ t ∈ Icc a b, (U u t, W u t) ∈ Icc (X a) (X b) ×ˢ ball (0 : ℂ) R := by
    intro u t ht
    refine ⟨⟨hUa u ▸ (hmono u).monotoneOn ha' ht ht.1, hUb u ▸ (hmono u).monotoneOn ht hb' ht.2⟩,
      mem_ball_zero_iff.2 (hnorm u t ht)⟩
  have hbox : ∀ u, ∀ t ∈ Icc a b, (U u t, W u t) ∈ Ioo lo hi ×ˢ ball (0 : ℂ) R := fun u t ht =>
    ⟨⟨(h.mem a ha').1.1.trans_le (hin u t ht).1.1, (hin u t ht).1.2.trans_lt (h.mem b hb').1.2⟩,
      (hin u t ht).2⟩
  set g : ℝ → ℝ → E := fun u τ => if toIcoMod hT a τ ≤ b then
    q (U u (toIcoMod hT a τ), W u (toIcoMod hT a τ)) else K 0 τ with hg
  have hmod : ∀ τ, toIcoMod hT a τ = τ - (toIcoDiv hT a τ : ℝ) * (2 * π) := fun τ => by
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
  have hKmod : ∀ τ, K 0 (toIcoMod hT a τ) = K 0 τ := fun τ => by
    rw [hmod, (K.periodic 0).sub_int_mul_eq]
  -- the values near the ends are those of the knot
  have hgK : ∀ u τ, toIcoMod hT a τ ≤ a + δ ∨ b - δ ≤ toIcoMod hT a τ → g u τ = K 0 τ := by
    intro u τ hτ
    rw [hg]
    by_cases hle : toIcoMod hT a τ ≤ b
    · simp only [hle, if_true]
      have hs : toIcoMod hT a τ ∈ Icc a b := ⟨(toIcoMod_mem_Ico hT a τ).1, hle⟩
      rw [(hends u _ hs hτ).1, (hends u _ hs hτ).2, ← h.eq _ hs, hKmod]
    · simp only [hle, if_false]
  have hlocal : ∀ τ₀, (∃ k : ℤ, τ₀ - k * (2 * π) ∈ Ioo a b ∧ ∀ᶠ τ in 𝓝 τ₀, ∀ u,
      g u τ = q (U u (τ - k * (2 * π)), W u (τ - k * (2 * π)))) ∨
      ∀ᶠ τ in 𝓝 τ₀, ∀ u, g u τ = K 0 τ := by
    intro τ₀
    have hτ₀ := toIcoMod_mem_Ico hT a τ₀
    set k := toIcoDiv hT a τ₀
    rw [hmod] at hτ₀
    change τ₀ - (k : ℝ) * (2 * π) ∈ _ at hτ₀
    have hc : ∀ {l r : ℝ}, τ₀ - (k : ℝ) * (2 * π) ∈ Ioo l r →
        ∀ᶠ τ in 𝓝 τ₀, τ - (k : ℝ) * (2 * π) ∈ Ioo l r := fun {l r} hlr =>
      (continuous_sub_right _).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hlr)
    have hsame : ∀ τ, τ - (k : ℝ) * (2 * π) ∈ Ico a (a + 2 * π) →
        toIcoMod hT a τ = τ - k * (2 * π) := fun τ hτ => by
      rw [toIcoMod_eq_iff hT]
      exact ⟨hτ, k, by rw [zsmul_eq_mul]; ring⟩
    rcases lt_or_ge (τ₀ - (k : ℝ) * (2 * π)) b with hlt | hge
    · rcases hτ₀.1.lt_or_eq with hgt | heq
      · refine .inl ⟨k, ⟨hgt, hlt⟩, (hc ⟨hgt, hlt⟩).mono fun τ hτ u => ?_⟩
        rw [hg]
        simp only [hsame τ ⟨hτ.1.le, hτ.2.trans hb⟩, hτ.2.le, if_true]
      · right
        set η := min δ (a + 2 * π - b) with hη
        have hη0 : 0 < η := lt_min hδ (by linarith)
        refine (hc (l := a - η) (r := a + η) ⟨by linarith, by linarith⟩).mono
          fun τ hτ u => hgK u τ ?_
        rcases le_or_gt a (τ - (k : ℝ) * (2 * π)) with h1 | h1
        · left
          rw [hsame τ ⟨h1, by linarith [hτ.2, min_le_right δ (a + 2 * π - b)]⟩]
          linarith [hτ.2, min_le_left δ (a + 2 * π - b)]
        · right
          have h2 : toIcoMod hT a τ = τ - k * (2 * π) + 2 * π := by
            rw [toIcoMod_eq_iff hT]
            exact ⟨⟨by linarith [hτ.1, min_le_right δ (a + 2 * π - b)], by linarith⟩, k - 1,
              by rw [zsmul_eq_mul]; push_cast; ring⟩
          rw [h2]
          linarith [hτ.1, min_le_right δ (a + 2 * π - b)]
    · right
      refine (hc (l := max a (b - δ)) (r := a + 2 * π)
        ⟨max_lt (by linarith) (by linarith), hτ₀.2⟩).mono fun τ hτ u => hgK u τ (.inr ?_)
      rw [hsame τ ⟨(le_max_left _ _).trans hτ.1.le, hτ.2⟩]
      exact (le_max_right _ _).trans hτ.1.le
  have hsmooth : ContDiff ℝ ∞ fun p : ℝ × ℝ => g p.1 p.2 := by
    refine contDiff_iff_contDiffAt.2 fun ⟨u₀, τ₀⟩ => ?_
    rcases hlocal τ₀ with ⟨k, hk, hev⟩ | hev
    · have harg : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
          (U p.1 (p.2 - k * (2 * π)), W p.1 (p.2 - k * (2 * π))) :=
        (hU.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))).prodMk
          (hW.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)))
      have hat := (hq.contDiffOn.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds
        (hbox u₀ _ (Ioo_subset_Icc_self hk)))).comp (u₀, τ₀) harg.contDiffAt
      refine hat.congr_of_eventuallyEq ?_
      exact (continuous_snd.continuousAt (x := (u₀, τ₀))).eventually hev |>.mono fun p hp => hp p.1
    · refine ((K.contDiff 0).comp contDiff_snd).contDiffAt.congr_of_eventuallyEq ?_
      exact (continuous_snd.continuousAt (x := (u₀, τ₀))).eventually hev |>.mono fun p hp => hp p.1
  have hper : ∀ u, Function.Periodic (g u) (2 * π) := fun u τ => by
    simp only [hg, toIcoMod_add_right, K.periodic 0 τ]
  have hd : ∀ u τ, deriv (g u) τ ≠ 0 := by
    intro u τ
    rcases hlocal τ with ⟨k, hk, hev⟩ | hev
    · set s := τ - (k : ℝ) * (2 * π)
      have hs := hbox u s (Ioo_subset_Icc_self hk)
      have hdU := ((hUu u).differentiable (by simp) s).hasDerivAt
      have hdW := ((hWu u).differentiable (by simp) s).hasDerivAt
      have hdq := ((hq.contDiffOn.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds hs)
        ).differentiableAt (by simp)).hasFDerivAt
      have hd0 := (hdq.comp_hasDerivAt (x := s) (f := fun x => (U u x, W u x))
        (HasDerivAt.prodMk hdU hdW)).comp_sub_const τ ((k : ℝ) * (2 * π))
      have hd1 := hd0.congr_of_eventuallyEq (hev.mono fun p hp => hp u)
      rw [hd1.deriv]
      intro h0
      have h1 := hq.fderiv_injective _ hs (h0.trans (map_zero _).symm)
      exact (hpos u s (Ioo_subset_Icc_self hk)).ne' (congrArg Prod.fst h1)
    · have he : g u =ᶠ[𝓝 τ] K 0 := hev.mono fun p hp => hp u
      rw [he.deriv_eq]
      exact K.deriv_ne_zero 0 τ
  have hinj : ∀ u s t, g u s = g u t → ∃ n : ℤ, s - t = n * (2 * π) := by
    intro u s t hst
    have hs := toIcoMod_mem_Ico hT a s
    have ht := toIcoMod_mem_Ico hT a t
    have hout : ∀ s t, toIcoMod hT a s ≤ b → ¬ toIcoMod hT a t ≤ b → g u s ≠ g u t := by
      intro s t hsb htb he
      simp only [hg, hsb, htb, if_true, if_false] at he
      refine h.notMem (toIcoMod hT a t) ⟨lt_of_not_ge htb, (toIcoMod_mem_Ico hT a t).2⟩ ?_
      rw [hKmod, ← he]
      exact ⟨_, hin u _ ⟨(toIcoMod_mem_Ico hT a s).1, hsb⟩, rfl⟩
    by_cases hsb : toIcoMod hT a s ≤ b
    · by_cases htb : toIcoMod hT a t ≤ b
      · simp only [hg, hsb, htb, if_true] at hst
        have h1 := (hmono u).injOn ⟨hs.1, hsb⟩ ⟨ht.1, htb⟩
          (congrArg Prod.fst (hq.injOn (hbox u _ ⟨hs.1, hsb⟩) (hbox u _ ⟨ht.1, htb⟩) hst))
        refine ⟨toIcoDiv hT a s - toIcoDiv hT a t, ?_⟩
        rw [hmod, hmod] at h1
        push_cast
        linarith
      · exact absurd hst (hout s t hsb htb)
    · by_cases htb : toIcoMod hT a t ≤ b
      · exact absurd hst.symm (hout t s htb hsb)
      · simp only [hg, hsb, htb, if_false] at hst
        exact (K.injective hst).2
  refine ⟨fun u => Knot.Link.ofContDiff (fun _ => g u)
    (fun _ => hsmooth.comp ((contDiff_const (c := u)).prodMk contDiff_id)) (fun _ => hper u)
    (fun _ => hd u) (fun i j s t hst => ⟨Subsingleton.elim _ _, hinj u s t hst⟩), ?_, fun u => ?_⟩
  · exact hsmooth
  · have hgarc : ∀ t ∈ Icc a b, g u t = q (U u t, W u t) := fun t ht => by
      have hm : toIcoMod hT a t = t :=
        (toIcoMod_eq_self hT).2 ⟨ht.1, ht.2.trans_lt hb⟩
      simp only [hg, hm, ht.2, if_true]
    have hgout : ∀ t ∈ Ioo b (a + 2 * π), g u t = K 0 t := fun t ht => by
      have hm : toIcoMod hT a t = t :=
        (toIcoMod_eq_self hT).2 ⟨(hab.trans ht.1).le, ht.2⟩
      simp only [hg, hm, ht.1.not_ge, if_false]
    refine ⟨⟨hUu u, hWu u, hpos u, hbox u, hgarc, fun t ht => ?_⟩, hgout⟩
    rw [Knot.Link.ofContDiff_apply, hgout t ht, hUa, hUb]
    exact h.notMem t ht

end SkeinStructure.NullType

end
