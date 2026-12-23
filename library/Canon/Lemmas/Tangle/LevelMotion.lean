/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Tangle.DepthIsotopy
import Canon.Lemmas.Tangle.ImmersedMotion
import Canon.Lemmas.Tangle.MorseFamily
import Canon.Lemmas.Tangle.OfStrands

/-!
# Motions of arcs in layers

Arcs without double points in the plane may pass in front of each other when they lie in different
layers.

## Main results

* `TangleB.exists_movesIn_of_levels`: a motion of arcs in the plane is a motion of a tangle, if the
  arcs can be put in layers.
-/

open Set
open scoped ContDiff

namespace TangleB

/-- **Arcs in layers move freely.**  Let `p s i` be immersed arcs without double points in the
plane, for `s` from `0` to `1`, which are at rest near their ends.  If the arcs have levels such
that at the beginning and at the end the arc with the smaller level passes in front, then the motion
is the projection of a motion of a tangle. -/
theorem exists_movesIn_of_levels {k : ℕ} {w h δ : ℝ} (hw : 0 < w) (hh : 0 < h) (hδ : 0 < δ)
    (hδ' : δ < 1 / 2) {p : ℝ → Fin k → ℝ → ℝ × ℝ}
    (hp : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => p q.1 i q.2)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (p s i) t ≠ 0)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, InjOn (p s i) (Icc 0 1))
    (hbox : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, p s i t ∈ Ioo 0 w ×ˢ Ioo 0 h)
    {x z : Bool → Fin k → ℝ} (hz : ∀ b i, z b i = 0 ∨ z b i = h)
    (hx0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ Icc 0 δ, (p s i t).1 = x false i)
    (hx1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ Icc (1 - δ) 1, (p s i t).1 = x true i)
    (hz0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, (p s i 0).2 = z false i)
    (hz1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, (p s i 1).2 = z true i)
    {y : Bool → Fin k → ℝ → ℝ} (hy : ∀ b i, ContDiff ℝ ∞ (y b i)) (hy1 : ∀ b i t, |y b i t| < 1)
    (hy0 : ∀ b i, ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo δ (1 - δ) → y b i t = 0)
    {e : Fin k → ℝ} (he : ∀ i, |e i| < 1)
    (hcross : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j, i ≠ j → ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      p s i t = p s j t' → e i ≠ e j ∧ t ∈ Icc δ (1 - δ))
    (hlev : ∀ b i j, i ≠ j → ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      p (if b then 1 else 0) i t = p (if b then 1 else 0) j t' →
        0 < (e i - e j) * (y b i t - y b j t')) :
    ∃ S : Bool → TangleB k 0, (∀ b, (S b).width = w ∧ (S b).height = h ∧ (S b).HasVerticalEnds ∧
        ∀ i t, (S b).arc i t =
          ((p (if b then 1 else 0) i t).1, y b i t, (p (if b then 1 else 0) i t).2)) ∧
      MovesIn (openBox w h) (S false).orientedCarrier (S true).orientedCarrier := by
  let σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have σ0 : ∀ {u : ℝ}, u ≤ 0 → σ u = 0 := Real.smoothTransition.zero_of_nonpos
  have σ1 : ∀ {u : ℝ}, 1 ≤ u → σ u = 1 := Real.smoothTransition.one_of_one_le
  have σn : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  let A : ℝ → ℝ := fun u => 1 - σ (3 * u)
  let B : ℝ → ℝ := fun u => σ (3 * u) - σ (3 * u - 2)
  let C : ℝ → ℝ := fun u => σ (3 * u - 2)
  let c : ℝ → ℝ := fun u => σ (3 * u - 1)
  let β : ℝ → ℝ := fun t => σ (2 * t / δ - 1) * σ (2 * (1 - t) / δ - 1)
  let Y : ℝ → Fin k → ℝ → ℝ := fun u i t =>
    A u * y false i t + B u * (e i * β t) + C u * y true i t
  have hA : ∀ u, 0 ≤ A u := fun u => sub_nonneg.2 (σn _).2
  have hB : ∀ u, 0 ≤ B u := fun u =>
    sub_nonneg.2 (Real.smoothTransition.monotone (by linarith))
  have hC : ∀ u, 0 ≤ C u := fun u => (σn _).1
  have hABC : ∀ u, A u + B u + C u = 1 := fun u => by simp only [A, B, C]; ring
  have hc : ∀ u, c u ∈ Icc (0 : ℝ) 1 := fun u => σn _
  have hβ1 : ∀ t ∈ Icc δ (1 - δ), β t = 1 := fun t ht => by
    have h1 : σ (2 * t / δ - 1) = 1 := σ1 (by
      rw [le_sub_iff_add_le, le_div_iff₀ hδ]; linarith [ht.1])
    have h2 : σ (2 * (1 - t) / δ - 1) = 1 := σ1 (by
      rw [le_sub_iff_add_le, le_div_iff₀ hδ]; linarith [ht.2])
    simp only [β, h1, h2, mul_one]
  have hβ0 : ∀ t, t ≤ δ / 2 ∨ 1 - δ / 2 ≤ t → β t = 0 := fun t ht => by
    rcases ht with ht | ht
    · have h1 : σ (2 * t / δ - 1) = 0 := σ0 (by
        rw [sub_nonpos, div_le_one hδ]; linarith)
      simp only [β, h1, zero_mul]
    · have h1 : σ (2 * (1 - t) / δ - 1) = 0 := σ0 (by
        rw [sub_nonpos, div_le_one hδ]; linarith)
      simp only [β, h1, mul_zero]
  have hY0 : ∀ u i, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ δ / 2 ∨ 1 - δ / 2 ≤ t → Y u i t = 0 := by
    intro u i t ht h
    have h' : t ∉ Ioo δ (1 - δ) := fun h' => by rcases h with h | h <;> linarith [h'.1, h'.2]
    simp only [Y, hy0 _ i t ht h', hβ0 t h, mul_zero, add_zero]
  have hY1 : ∀ u i t, |Y u i t| < 1 := by
    have key : ∀ a b c x y z : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 → |x| < 1 → |y| < 1 →
        |z| < 1 → |a * x + b * y + c * z| < 1 := by
      intro a b c x y z ha hb hc habc hx hy hz
      have hM : max |x| (max |y| |z|) < 1 := max_lt hx (max_lt hy hz)
      calc |a * x + b * y + c * z| ≤ a * |x| + b * |y| + c * |z| := by
            refine (abs_add_three _ _ _).trans (le_of_eq ?_)
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg hc]
        _ ≤ a * max |x| (max |y| |z|) + b * max |x| (max |y| |z|) + c * max |x| (max |y| |z|) := by
            gcongr <;> simp
        _ < 1 := by rwa [← add_mul, ← add_mul, habc, one_mul]
    intro u i t
    refine key _ _ _ _ _ _ (hA u) (hB u) (hC u) (hABC u) (hy1 _ i t) ?_ (hy1 _ i t)
    rw [abs_mul, abs_of_nonneg (mul_nonneg (σn _).1 (σn _).1)]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (mul_le_one₀ (σn _).2 (σn _).1 (σn _).2)).trans_lt (he i)
  -- different arcs do not meet
  have hne : ∀ u i j, i ≠ j → ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      p (c u) i t = p (c u) j t' → Y u i t ≠ Y u j t' := by
    intro u i j hij t ht t' ht' h hy
    obtain ⟨h1, h2⟩ := hcross _ (hc u) i j hij t ht t' ht' h
    obtain ⟨-, h3⟩ := hcross _ (hc u) j i hij.symm t' ht' t ht h.symm
    have hab : A u ≠ 0 → 0 < (e i - e j) * (y false i t - y false j t') := fun h0 => by
      have hu : 3 * u < 1 := by
        by_contra hu
        exact h0 (by simp only [A, σ1 (not_lt.1 hu), sub_self])
      have hcu : c u = 0 := σ0 (by linarith)
      exact hlev false i j hij t ht t' ht' (by simpa [hcu] using h)
    have hcb : C u ≠ 0 → 0 < (e i - e j) * (y true i t - y true j t') := fun h0 => by
      have hu : 2 < 3 * u := by
        by_contra hu
        exact h0 (σ0 (by linarith))
      have hcu : c u = 1 := σ1 (by linarith)
      exact hlev true i j hij t ht t' ht' (by simpa [hcu] using h)
    have hbb : 0 < (e i - e j) * (e i - e j) := mul_self_pos.2 (sub_ne_zero.2 h1)
    have hsum : A u * ((e i - e j) * (y false i t - y false j t')) +
        B u * ((e i - e j) * (e i - e j)) +
        C u * ((e i - e j) * (y true i t - y true j t')) = 0 := by
      have := hy
      simp only [Y, hβ1 t h2, hβ1 t' h3, mul_one] at this
      linear_combination (e i - e j) * this
    have n1 : 0 ≤ A u * ((e i - e j) * (y false i t - y false j t')) := by
      by_cases h0 : A u = 0
      · rw [h0, zero_mul]
      · exact mul_nonneg (hA u) (hab h0).le
    have n3 : 0 ≤ C u * ((e i - e j) * (y true i t - y true j t')) := by
      by_cases h0 : C u = 0
      · rw [h0, zero_mul]
      · exact mul_nonneg (hC u) (hcb h0).le
    have n2 := mul_nonneg (hB u) hbb.le
    have e1 : A u = 0 := by
      by_contra h0
      exact (mul_pos ((hA u).lt_of_ne' h0) (hab h0)).ne' (by linarith)
    have e3 : C u = 0 := by
      by_contra h0
      exact (mul_pos ((hC u).lt_of_ne' h0) (hcb h0)).ne' (by linarith)
    have e2 : B u = 0 := by
      by_contra h0
      exact (mul_pos ((hB u).lt_of_ne' h0) hbb).ne' (by linarith)
    have := hABC u
    rw [e1, e2, e3] at this
    norm_num at this
  -- the arcs
  let γ : ℝ → Fin k → ℝ → ℝ × ℝ × ℝ := fun u i t => ((p (c u) i t).1, Y u i t, (p (c u) i t).2)
  have hγ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => γ q.1 i q.2 := by
    intro i
    have hpc : ContDiff ℝ ∞ fun q : ℝ × ℝ => p (c q.1) i q.2 :=
      (hp i).comp ((hσ.comp (by fun_prop)).prodMk contDiff_snd)
    have hβ : ContDiff ℝ ∞ β := (hσ.comp (by fun_prop)).mul (hσ.comp (by fun_prop))
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => σ (3 * q.1) := hσ.comp (by fun_prop)
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => σ (3 * q.1 - 2) := hσ.comp (by fun_prop)
    exact hpc.fst.prodMk (((((contDiff_const.sub h1).mul ((hy false i).comp contDiff_snd)).add
      ((h1.sub h2).mul (contDiff_const.mul (hβ.comp contDiff_snd)))).add
        (h2.mul ((hy true i).comp contDiff_snd))).prodMk hpc.snd)
  have hγd : ∀ u i t, (deriv (γ u i) t).1 = (deriv (p (c u) i) t).1 ∧
      (deriv (γ u i) t).2.2 = (deriv (p (c u) i) t).2 := by
    intro u i t
    have h1 : HasDerivAt (γ u i) (deriv (γ u i) t) t :=
      (((hγ i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t).hasDerivAt
    have h2 : HasDerivAt (p (c u) i) (deriv (p (c u) i) t) t :=
      (((hp i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t).hasDerivAt
    have h3 : HasDerivAt (fun t => (γ u i t).1) (deriv (γ u i) t).1 t := h1.fst
    have h4 : HasDerivAt (fun t => (γ u i t).2.2) (deriv (γ u i) t).2.2 t := h1.snd.snd
    exact ⟨h3.unique h2.fst, h4.unique h2.snd⟩
  have hγn : ∀ u i, ∀ t ∈ Icc (0 : ℝ) 1, proj (deriv (γ u i) t) ≠ 0 := fun u i t ht h =>
    hd _ (hc u) i t ht (Prod.ext ((hγd u i t).1.symm.trans (Prod.ext_iff.1 h).1)
      ((hγd u i t).2.symm.trans (Prod.ext_iff.1 h).2))
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hγ0 : ∀ u i, γ u i 0 = (x false i, 0, z false i) := fun u i =>
    Prod.ext (hx0 _ (hc u) i 0 ⟨le_rfl, hδ.le⟩)
      (Prod.ext (hY0 u i 0 m0 (Or.inl (by linarith))) (hz0 _ (hc u) i))
  have hγ1 : ∀ u i, γ u i 1 = (x true i, 0, z true i) := fun u i =>
    Prod.ext (hx1 _ (hc u) i 1 ⟨by linarith, le_rfl⟩)
      (Prod.ext (hY0 u i 1 m1 (Or.inr (by linarith))) (hz1 _ (hc u) i))
  have hx : ∀ b i, x b i ∈ Ioo 0 w := by
    rintro (_ | _) i
    · rw [← hx0 0 m0 i (δ / 2) ⟨by linarith, by linarith⟩]
      exact (hbox 0 m0 i (δ / 2) ⟨by linarith, by linarith⟩).1
    · rw [← hx1 0 m0 i (1 - δ / 2) ⟨by linarith, by linarith⟩]
      exact (hbox 0 m0 i (1 - δ / 2) ⟨by linarith, by linarith⟩).1
  let F : ℝ → TangleB k 0 := fun u => ofStrands w h hw hh (γ u)
    (fun i => (hγ i).comp (contDiff_const.prodMk contDiff_id))
    (fun i t ht h => hγn u i t ht (by rw [h]; rfl))
    (fun i j t ht t' ht' h => by
      obtain ⟨h1, h2, h3⟩ := (Prod.ext_iff.trans (and_congr_right' Prod.ext_iff)).1 h
      have hp : p (c u) i t = p (c u) j t' := Prod.ext h1 h3
      by_cases hij : i = j
      · subst hij
        exact ⟨rfl, hinj _ (hc u) i ht ht' hp⟩
      · exact absurd h2 (hne u i j hij t ht t' ht' hp))
    (fun i t ht => by
      obtain ⟨h1, h2⟩ := hbox _ (hc u) i t ht
      have h3 := abs_lt.1 (hY1 u i t)
      exact ⟨h1.1, h1.2, h3.1, h3.2, h2.1, h2.2⟩)
    (fun i => by rw [hγ0]; exact ⟨(hx _ i).1, (hx _ i).2, rfl, hz _ i⟩)
    (fun i => by rw [hγ1]; exact ⟨(hx _ i).1, (hx _ i).2, rfl, hz _ i⟩)
  have hF : IsSmoothFamily F := .of_forall (fun _ => rfl) (fun _ => rfl) hγ fun j => j.elim0
  have hE : HasFixedEnds F := .of_forall (fun u i => (hγ0 u i).trans (hγ0 0 i).symm)
    fun u i => (hγ1 u i).trans (hγ1 0 i).symm
  -- the arcs keep a distance from the faces
  obtain ⟨ζ, hζ, hpζ⟩ := (isCompact_iUnion fun i => (isCompact_Icc.prod isCompact_Icc).image
    (hp i).continuous (s := Icc (0 : ℝ) 1 ×ˢ Icc (δ / 2) (1 - δ / 2))).exists_forall_le' (a := 0)
      (f := fun q : ℝ × ℝ => min q.2 (h - q.2)) (by fun_prop) fun q hq => by
        obtain ⟨i, ⟨s, t⟩, ⟨hs, ht⟩, rfl⟩ := mem_iUnion.1 hq
        have := (hbox s hs i t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2
        exact lt_min this.1 (sub_pos.2 this.2)
  have hcol : IsCollared F (δ / 2) ζ := by
    refine ⟨half_pos hδ, by linarith, hζ, fun u i t ht => ⟨?_, ?_⟩, fun u i t ht => ⟨?_, ?_⟩,
      fun u i t ht => ?_, fun u j => j.elim0⟩
    · exact (hx0 _ (hc u) i t ⟨ht.1, by linarith [ht.2]⟩).trans
        (hx0 _ (hc u) i 0 ⟨le_rfl, hδ.le⟩).symm
    · exact hY0 u i t ⟨ht.1, by linarith [ht.2]⟩ (Or.inl ht.2)
    · exact (hx1 _ (hc u) i t ⟨by linarith [ht.1], ht.2⟩).trans
        (hx1 _ (hc u) i 1 ⟨by linarith, le_rfl⟩).symm
    · exact hY0 u i t ⟨by linarith [ht.1], ht.2⟩ (Or.inr ht.1)
    · have := hpζ _ (mem_iUnion.2 ⟨i, mem_image_of_mem _ (mk_mem_prod (hc u) ht)⟩)
      exact ⟨this.trans (min_le_left _ _), by
        have := this.trans (min_le_right _ _)
        show (p (c u) i t).2 ≤ h - ζ
        linarith⟩
  refine ⟨fun b => F (if b then 1 else 0),
    fun b => ⟨rfl, rfl, hcol.hasVerticalEnds _, fun i t => ?_⟩,
    hF.movesIn hE hcol fun u _ => ?_⟩
  · have e0 : σ 0 = 0 := σ0 le_rfl
    have e1 : σ (-1) = 0 := σ0 (by norm_num)
    have e2 : σ (-2) = 0 := σ0 (by norm_num)
    have f1 : σ 1 = 1 := σ1 le_rfl
    have f2 : σ 2 = 1 := σ1 (by norm_num)
    have f3 : σ 3 = 1 := σ1 (by norm_num)
    have g1 : (3 : ℝ) - 1 = 2 := by norm_num
    have g2 : (3 : ℝ) - 2 = 1 := by norm_num
    show γ (if b then 1 else 0) i t = _
    cases b <;> simp [γ, Y, A, B, C, c, e0, e1, e2, f1, f2, f3, g1, g2]
  · rintro j (⟨i, t, ht, rfl⟩ | ⟨j, -⟩)
    · exact hγn u i t ht
    · exact j.elim0

end TangleB
