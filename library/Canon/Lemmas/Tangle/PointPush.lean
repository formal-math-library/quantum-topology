/-
Pushing finitely many moving points of a segment back to their final positions by a smooth
family of increasing diffeomorphisms of the line.
-/
import Canon.Lemmas.Tangle.Reparam
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Slope

open Set
open scoped ContDiff

namespace TangleB

/-- The staircase of a list of moving points `f₀ < f₁ < ⋯ < fₙ` of the line, at the time `p.1`
and the place `p.2`: between `fₖ` and `fₖ₊₁` it climbs by `1 - (fₖ₊₁ - fₖ) / w` along a smooth
step, and it is constant near each of the points. -/
noncomputable def pushStairs (w : ℝ) : List (ℝ → ℝ) → ℝ × ℝ → ℝ
  | [], _ => 0
  | [_], _ => 0
  | f :: g :: L, p =>
      (1 - (g p.1 - f p.1) / w) * Real.smoothTransition ((p.2 - f p.1) / (g p.1 - f p.1)) +
        pushStairs w (g :: L) p

/-- The staircase of a list with at least two points: the step between the first two points
and the staircase of the others. -/
theorem pushStairs_cons_cons (w : ℝ) (f g : ℝ → ℝ) (L : List (ℝ → ℝ)) (p : ℝ × ℝ) :
    pushStairs w (f :: g :: L) p =
      (1 - (g p.1 - f p.1) / w) * Real.smoothTransition ((p.2 - f p.1) / (g p.1 - f p.1)) +
        pushStairs w (g :: L) p := by
  rw [pushStairs]

/-- The staircase of a single point vanishes. -/
theorem pushStairs_singleton (w : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) : pushStairs w [f] p = 0 := by
  rw [pushStairs]

/-- The staircase of smooth moving points that never meet is smooth in time and place. -/
theorem contDiff_pushStairs (w : ℝ) : ∀ L : List (ℝ → ℝ), (∀ f ∈ L, ContDiff ℝ ∞ f) →
    (L.Pairwise fun f g => ∀ s, f s < g s) → ContDiff ℝ ∞ (pushStairs w L)
  | [], _, _ => by
    have : pushStairs w [] = fun _ => 0 := by
      funext p
      rw [pushStairs]
    rw [this]
    exact contDiff_const
  | [f], _, _ => by
    have : pushStairs w [f] = fun _ => 0 := funext fun p => pushStairs_singleton w f p
    rw [this]
    exact contDiff_const
  | f :: g :: L, hL, hord => by
    have ih := contDiff_pushStairs w (g :: L) (fun h hh => hL h (List.mem_cons_of_mem _ hh))
      (List.pairwise_cons.1 hord).2
    have hf : ContDiff ℝ ∞ fun p : ℝ × ℝ => f p.1 :=
      (hL f List.mem_cons_self).comp contDiff_fst
    have hg : ContDiff ℝ ∞ fun p : ℝ × ℝ => g p.1 :=
      (hL g (List.mem_cons_of_mem _ List.mem_cons_self)).comp contDiff_fst
    have hlt : ∀ s, f s < g s := (List.pairwise_cons.1 hord).1 g List.mem_cons_self
    have e : pushStairs w (f :: g :: L) = fun p : ℝ × ℝ =>
        (1 - (g p.1 - f p.1) / w) * Real.smoothTransition ((p.2 - f p.1) / (g p.1 - f p.1)) +
          pushStairs w (g :: L) p := funext fun p => pushStairs_cons_cons w f g L p
    rw [e]
    refine ((contDiff_const.sub ((hg.sub hf).div_const w)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_snd.sub hf).div (hg.sub hf)
        fun p => (sub_pos.2 (hlt p.1)).ne'))).add ih

/-- The staircase vanishes to the left of the first point. -/
theorem pushStairs_of_le (w : ℝ) {s x : ℝ} : ∀ (L : List (ℝ → ℝ)) (f : ℝ → ℝ),
    ((f :: L).Pairwise fun f g => ∀ s, f s < g s) → x ≤ f s → pushStairs w (f :: L) (s, x) = 0
  | [], f, _, _ => pushStairs_singleton w f _
  | g :: L, f, hord, hx => by
    have hlt : ∀ s, f s < g s := (List.pairwise_cons.1 hord).1 g List.mem_cons_self
    rw [pushStairs_cons_cons,
      pushStairs_of_le w L g (List.pairwise_cons.1 hord).2 (hx.trans (hlt s).le),
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) (sub_pos.2 (hlt s)).le)]
    simp

/-- At each of the moving points the staircase, corrected by the distance to the first point,
has a value that does not depend on the time. -/
theorem pushStairs_node (w : ℝ) : ∀ (L : List (ℝ → ℝ)) (f : ℝ → ℝ),
    ((f :: L).Pairwise fun f g => ∀ s, f s < g s) → ∀ g ∈ f :: L,
      ∃ c : ℝ, ∀ s, pushStairs w (f :: L) (s, g s) = c - (g s - f s) / w
  | [], f, _, g, hg => by
    rw [List.mem_singleton] at hg
    subst hg
    exact ⟨0, fun s => by rw [pushStairs_singleton]; simp⟩
  | f' :: L, f, hord, g, hg => by
    have hlt : ∀ s, f s < f' s := (List.pairwise_cons.1 hord).1 f' List.mem_cons_self
    rcases List.mem_cons.1 hg with rfl | hg
    · exact ⟨0, fun s => by rw [pushStairs_of_le w _ _ hord le_rfl]; simp⟩
    · obtain ⟨c, hc⟩ := pushStairs_node w L f' (List.pairwise_cons.1 hord).2 g hg
      have hge : ∀ s, f' s ≤ g s := by
        intro s
        rcases List.mem_cons.1 hg with rfl | hg'
        · exact le_rfl
        · exact ((List.pairwise_cons.1 (List.pairwise_cons.1 hord).2).1 g hg' s).le
      refine ⟨c + 1, fun s => ?_⟩
      rw [pushStairs_cons_cons, hc s, Real.smoothTransition.one_of_one_le]
      · ring
      · rw [le_div_iff₀ (sub_pos.2 (hlt s))]
        linarith [hge s]

/-- The staircase is nonnegative when the points stay in a segment of length `w`. -/
theorem pushStairs_nonneg {w : ℝ} (hw : 0 < w) : ∀ (L : List (ℝ → ℝ)),
    (∀ f ∈ L, ∀ s, f s ∈ Icc 0 w) → ∀ p, 0 ≤ pushStairs w L p
  | [], _, p => by rw [pushStairs]
  | [f], _, p => by rw [pushStairs_singleton]
  | f :: g :: L, hmem, p => by
    rw [pushStairs_cons_cons]
    have h1 := hmem f List.mem_cons_self p.1
    have h2 := hmem g (List.mem_cons_of_mem _ List.mem_cons_self) p.1
    have h3 : (g p.1 - f p.1) / w ≤ 1 := by
      rw [div_le_one hw]
      linarith [h1.1, h2.2]
    exact add_nonneg (mul_nonneg (by linarith) (Real.smoothTransition.nonneg _))
      (pushStairs_nonneg hw (g :: L) (fun h hh => hmem h (List.mem_cons_of_mem _ hh)) p)

/-- The staircase is nondecreasing in the place when the points stay in a segment of length
`w`. -/
theorem monotone_pushStairs {w : ℝ} (hw : 0 < w) (s : ℝ) : ∀ (L : List (ℝ → ℝ)),
    (∀ f ∈ L, ∀ s, f s ∈ Icc 0 w) → (L.Pairwise fun f g => ∀ s, f s < g s) →
    Monotone fun x => pushStairs w L (s, x)
  | [], _, _ => by
    have : (fun x => pushStairs w [] (s, x)) = fun _ => 0 := funext fun x => by rw [pushStairs]
    rw [this]
    exact monotone_const
  | [f], _, _ => by
    have : (fun x => pushStairs w [f] (s, x)) = fun _ => 0 :=
      funext fun x => pushStairs_singleton w f _
    rw [this]
    exact monotone_const
  | f :: g :: L, hmem, hord => by
    have ih := monotone_pushStairs hw s (g :: L) (fun h hh => hmem h (List.mem_cons_of_mem _ hh))
      (List.pairwise_cons.1 hord).2
    have hlt : ∀ s, f s < g s := (List.pairwise_cons.1 hord).1 g List.mem_cons_self
    have h1 := hmem f List.mem_cons_self s
    have h2 := hmem g (List.mem_cons_of_mem _ List.mem_cons_self) s
    have h3 : (g s - f s) / w ≤ 1 := by
      rw [div_le_one hw]
      linarith [h1.1, h2.2]
    intro x y hxy
    show pushStairs w (f :: g :: L) (s, x) ≤ pushStairs w (f :: g :: L) (s, y)
    rw [pushStairs_cons_cons, pushStairs_cons_cons]
    refine add_le_add (mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone ?_)
      (by linarith)) (ih hxy)
    exact div_le_div_of_nonneg_right (by linarith) (sub_pos.2 (hlt s)).le

/-- **Pushing moving points back.**  Let finitely many points move smoothly in the open segment
from `0` to `w` without ever meeting, listed from left to right.  Then there is a smooth family
`χ (s, ·)` of increasing diffeomorphisms of the line, all fixing `0` and `w`, such that
`χ (s, ·)` carries the position of each point at the time `s` to its position at the time `1`,
and `χ (1, ·)` is the identity. -/
theorem exists_contDiff_isIncrDiffeo_push {w : ℝ} (hw : 0 < w) (L : List (ℝ → ℝ))
    (hL : ∀ f ∈ L, ContDiff ℝ ∞ f) (hmem : ∀ f ∈ L, ∀ s, f s ∈ Ioo 0 w)
    (hord : L.Pairwise fun f g => ∀ s, f s < g s) :
    ∃ χ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ s, IsIncrDiffeo fun x => χ (s, x)) ∧
      (∀ s, χ (s, 0) = 0) ∧ (∀ s, χ (s, w) = w) ∧ (∀ x, χ (1, x) = x) ∧
      ∀ f ∈ L, ∀ s, χ (s, f s) = f 1 := by
  -- the full list of points, with the two ends of the segment
  set M : List (ℝ → ℝ) := (fun _ => 0) :: (L ++ [fun _ => w]) with hM
  have hMc : ∀ f ∈ M, ContDiff ℝ ∞ f := by
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact contDiff_const
    · rcases List.mem_append.1 hf with hf | hf
      · exact hL f hf
      · rw [List.mem_singleton.1 hf]
        exact contDiff_const
  have hMm : ∀ f ∈ M, ∀ s, f s ∈ Icc 0 w := by
    intro f hf s
    rcases List.mem_cons.1 hf with rfl | hf
    · exact ⟨le_rfl, hw.le⟩
    · rcases List.mem_append.1 hf with hf | hf
      · exact ⟨(hmem f hf s).1.le, (hmem f hf s).2.le⟩
      · rw [List.mem_singleton.1 hf]
        exact ⟨hw.le, le_rfl⟩
  have hMo : M.Pairwise fun f g => ∀ s, f s < g s := by
    rw [hM, List.pairwise_cons]
    refine ⟨fun g hg s => ?_, ?_⟩
    · rcases List.mem_append.1 hg with hg | hg
      · exact (hmem g hg s).1
      · rw [List.mem_singleton.1 hg]
        exact hw
    · rw [List.pairwise_append]
      refine ⟨hord, List.pairwise_singleton _ _, fun f hf g hg s => ?_⟩
      rw [List.mem_singleton.1 hg]
      exact (hmem f hf s).2
  -- the straightening maps
  set Ψ : ℝ × ℝ → ℝ := fun p => p.2 / w + pushStairs w M p with hΨ
  have hΨc : ContDiff ℝ ∞ Ψ := (contDiff_snd.div_const w).add (contDiff_pushStairs w M hMc hMo)
  have hΨd : ∀ s, IsIncrDiffeo fun x => Ψ (s, x) := by
    intro s
    have hsm : ContDiff ℝ ∞ fun x : ℝ => pushStairs w M (s, x) :=
      (contDiff_pushStairs w M hMc hMo).comp (contDiff_const.prodMk contDiff_id)
    have hmono := monotone_pushStairs hw s M hMm hMo
    refine ⟨hΨc.comp (contDiff_const.prodMk contDiff_id), fun x => ?_, fun y => ?_⟩
    · have hd : HasDerivAt (fun x => Ψ (s, x))
          (1 / w + deriv (fun x => pushStairs w M (s, x)) x) x := by
        have h1 : HasDerivAt (fun x : ℝ => x / w) (1 / w) x := (hasDerivAt_id x).div_const w
        exact h1.add ((hsm.differentiable (by simp)) x).hasDerivAt
      rw [hd.deriv]
      have := hmono.deriv_nonneg (x := x)
      have hw' : 0 < 1 / w := one_div_pos.2 hw
      linarith
    · have hcont : Continuous fun x => Ψ (s, x) :=
        (hΨc.comp (contDiff_const.prodMk contDiff_id)).continuous
      have hlo : Ψ (s, min (w * y) 0) ≤ y := by
        show min (w * y) 0 / w + pushStairs w M (s, min (w * y) 0) ≤ y
        rw [hM, pushStairs_of_le w _ _ hMo (min_le_right _ _), add_zero, div_le_iff₀ hw]
        linarith [min_le_left (w * y) 0]
      have hhi : y ≤ Ψ (s, max (w * y) 0) := by
        show y ≤ max (w * y) 0 / w + pushStairs w M (s, max (w * y) 0)
        have h1 : y ≤ max (w * y) 0 / w := by
          rw [le_div_iff₀ hw]
          linarith [le_max_left (w * y) 0]
        linarith [pushStairs_nonneg hw M hMm (s, max (w * y) 0)]
      obtain ⟨x, -, hx⟩ := intermediate_value_Icc
        (min_le_max (a := w * y) (b := 0)) hcont.continuousOn ⟨hlo, hhi⟩
      exact ⟨x, hx⟩
  have hnode : ∀ g ∈ M, ∃ c : ℝ, ∀ s, Ψ (s, g s) = c := by
    intro g hg
    obtain ⟨c, hc⟩ := pushStairs_node w _ _ hMo g hg
    refine ⟨c, fun s => ?_⟩
    show g s / w + pushStairs w M (s, g s) = c
    rw [hM, hc s]
    ring
  -- the pushing maps
  have hinv := (hΨd 1).invFun
  have hpush : ∀ g ∈ M, ∀ s, Function.invFun (fun x => Ψ (1, x)) (Ψ (s, g s)) = g 1 := by
    intro g hg s
    obtain ⟨c, hc⟩ := hnode g hg
    rw [hc s, ← hc 1]
    exact (hΨd 1).invFun_apply (g 1)
  refine ⟨fun p => Function.invFun (fun x => Ψ (1, x)) (Ψ p), hinv.contDiff.comp hΨc,
    fun s => hinv.comp (hΨd s), fun s => ?_, fun s => ?_, fun x => (hΨd 1).invFun_apply x,
    fun f hf s => ?_⟩
  · exact hpush (fun _ => 0) List.mem_cons_self s
  · exact hpush (fun _ => w) (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_singleton_self _))) s
  · exact hpush f (List.mem_cons_of_mem _ (List.mem_append_left _ hf)) s

end TangleB
