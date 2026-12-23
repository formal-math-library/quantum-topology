/-
Bands with given levels at their ends, and stacks of two bands.
-/
import Canon.Lemmas.Skein.RogerYang.Poisson.Join.Relation
import Canon.Skein.RogerYang

/-!
# Levels at the ends

A band is levelled when it stays at the level `a` near its start and at the level `b` near its
end.  Over arcs with disjoint interiors the class of a link of bands depends on the order of the
levels at the common ends alone, and two bands stacked are bands over the pair of their arcs.

## Main definitions and statements

* `Skein.RogerYang.Poisson.levelBand a b`, `isHeights_levelBand`.
* `Skein.RogerYang.Poisson.IsHeights.mk_eq_of_end_order`: only the order at the ends counts.
* `Skein.RogerYang.Poisson.exists_pair_of_stack`: two stacked bands.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RogerYang.Poisson

/-- Heights of a band at the level `a` up to the parameter `1/4` and `b` from `3/4` on, of
half-width `1/4`. -/
def levelBand (a b : ℝ) (q : ℝ × ℝ) : ℝ :=
  (1 - Real.smoothTransition ((4 * q.1 - 1) / 2)) * a +
    Real.smoothTransition ((4 * q.1 - 1) / 2) * b + q.2 / 4

theorem levelBand_start (a b : ℝ) {t : ℝ} (ht : t ≤ 1 / 4) (s : ℝ) :
    levelBand a b (t, s) = a + s / 4 := by
  rw [levelBand, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem levelBand_end (a b : ℝ) {t : ℝ} (ht : 3 / 4 ≤ t) (s : ℝ) :
    levelBand a b (t, s) = b + s / 4 := by
  rw [levelBand, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- Read backwards, the two levels change places. -/
theorem levelBand_flip (a b t s : ℝ) : levelBand a b (1 - t, s) = levelBand b a (t, s) := by
  have h : ∀ x : ℝ, Real.smoothTransition (1 - x) = 1 - Real.smoothTransition x := fun x => by
    have hpos := Real.smoothTransition.pos_denom x
    rw [Real.smoothTransition, Real.smoothTransition, sub_sub_cancel, eq_sub_iff_add_eq,
      add_comm (expNegInvGlue (1 - x)), ← add_div, add_comm (expNegInvGlue (1 - x)),
      div_self hpos.ne']
  simp only [levelBand, show (4 * (1 - t) - 1) / 2 = 1 - (4 * t - 1) / 2 by ring, h]
  ring

theorem contDiff_levelBand (a b : ℝ) : ContDiff ℝ ∞ (levelBand a b) := by
  have h : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.smoothTransition ((4 * q.1 - 1) / 2) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  exact (((contDiff_const.sub h).mul contDiff_const).add (h.mul contDiff_const)).add
    (contDiff_snd.div_const 4)

theorem levelBand_deriv_pos (a b : ℝ) {q : ℝ × ℝ} (hq : q ∈ bandRect) :
    0 < fderivWithin ℝ (levelBand a b) bandRect q (0, 1) := by
  obtain ⟨t, s⟩ := q
  have hd : HasDerivWithinAt (fun s => levelBand a b (t, s)) (1 / 4 : ℝ) (Icc (-1) 1) s :=
    ((hasDerivWithinAt_id s _).div_const 4).const_add
      ((1 - Real.smoothTransition ((4 * t - 1) / 2)) * a +
        Real.smoothTransition ((4 * t - 1) / 2) * b)
  rw [(uniqueDiffOn_Icc (show (-1 : ℝ) < 1 by norm_num) s hq.2).eq_deriv _
    (hasDerivWithinAt_slice (contDiff_levelBand a b).contDiffOn hq.1 hq.2) hd]
  norm_num

variable {Sbar : Type*} {V : Set Sbar} {m : ℕ} {k : Fin m → ℝ → Sbar}

/-- Over arcs with disjoint interiors levelled bands are heights as soon as the levels at two
ends over one puncture differ by more than the width of the bands. -/
theorem isHeights_levelBand
    (hmem : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, k j t ∈ V ↔ t = 0 ∨ t = 1) (hd : HasDisjointInteriors k)
    {a b : Fin m → ℝ}
    (h : ∀ j j', ∀ t ∈ ({0, 1} : Set ℝ), ∀ t' ∈ ({0, 1} : Set ℝ), k j t = k j' t' →
      (j, t) ≠ (j', t') →
        1 / 2 < |levelBand (a j) (b j) (t, 0) - levelBand (a j') (b j') (t', 0)|) :
    IsHeights k fun j => levelBand (a j) (b j) := by
  refine ⟨fun j => (contDiff_levelBand _ _).contDiffOn, fun j q hq => levelBand_deriv_pos _ _ hq,
    hd.separated hmem fun j j' t ht t' ht' e hne => ?_⟩
  have hs : ∀ (i : Fin m) (x s : ℝ), levelBand (a i) (b i) (x, s) =
      levelBand (a i) (b i) (x, 0) + s / 4 := fun i x s => by simp only [levelBand]; ring
  rw [hs j t 1, hs j t (-1), hs j' t' 1, hs j' t' (-1)]
  rcases lt_abs.1 (h j j' t ht t' ht' e hne) with h' | h'
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

variable [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {G G' : Fin m → ℝ × ℝ → ℝ}

/-- **Over disjoint arcs only the order at the ends counts.** -/
theorem IsHeights.mk_eq_of_end_order (hk : IsArcSystem V k) (hd : HasDisjointInteriors k)
    (hG : IsHeights k G) (hG' : IsHeights k G')
    (hord : ∀ j j', ∀ t ∈ ({0, 1} : Set ℝ), ∀ t' ∈ ({0, 1} : Set ℝ), k j t = k j' t' →
      (j, t) ≠ (j', t') → G j (t, 1) < G j' (t', -1) → G' j (t, 1) < G' j' (t', -1))
    {L L' : Link V} (hL : L.1 = bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
      (fun j => heightBand (k j) (G j)))
    (hL' : L'.1 = bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
      (fun j => heightBand (k j) (G' j))) :
    LinkClass.mk L = LinkClass.mk L' := by
  refine IsHeights.mk_eq_of_order hk hG hG' (fun j j' t ht t' ht' e hne => ?_) hL hL'
  have hi : ∀ {j : Fin m} {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → k j t ∉ V → t ∈ Ioo (0 : ℝ) 1 :=
    fun {j t} ht hV => ⟨ht.1.lt_of_ne fun h => hV ((hk.mem_iff j t ht).2 (Or.inl h.symm)),
      ht.2.lt_of_ne fun h => hV ((hk.mem_iff j t ht).2 (Or.inr h))⟩
  by_cases hV : k j t ∈ V
  · exact hord j j' t ((hk.mem_iff j t ht).1 hV) t' ((hk.mem_iff j' t' ht').1 (e ▸ hV)) e hne
  · obtain ⟨rfl, rfl⟩ := hd j j' t (hi ht hV) t' (hi ht' (e ▸ hV)) e
    exact absurd rfl hne

/-- **Two stacked bands.**  In either order the stack is the pair of the bands with heights moved
apart, so the band on top is above the other at every common end. -/
theorem exists_pair_of_stack {k : Fin 2 → ℝ → Sbar} {G : Fin 2 → ℝ × ℝ → ℝ}
    (hG : ∀ j, IsHeights (fun _ : Fin 1 => k j) fun _ => G j) {L : Fin 2 → Link V}
    (hL : ∀ j, (L j).1 = bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
      (fun _ : Fin 1 => heightBand (k j) (G j))) (top : Fin 2) :
    ∃ H : Fin 2 → ℝ × ℝ → ℝ, IsHeights k H ∧
      ((L top).stack (L (1 - top))).1 = bandSystemSet
        (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ)) (fun j => heightBand (k j) (H j)) ∧
      ∀ t t' : ℝ, H (1 - top) (t', 1) < H top (t, -1) ∧
        ∀ j x x', G j (t, x) < G j (t', x') → H j (t, x) < H j (t', x') := by
  set f : Fin 2 → ℝ → ℝ := fun j => if j = top then Height.up else Height.down with hf
  have htop : f top = Height.up := if_pos rfl
  have hbot : f (1 - top) = Height.down := if_neg (by omega)
  have hfs : ∀ j, ContDiff ℝ ∞ (f j) ∧ ∀ t, 0 < deriv (f j) t := fun j => by
    simp only [hf]
    split_ifs
    exacts [⟨Height.contDiff_up, Height.deriv_up_pos⟩,
      ⟨Height.contDiff_down, Height.deriv_down_pos⟩]
  have hmono : ∀ j, StrictMono (f j) := fun j => strictMono_of_deriv_pos (hfs j).2
  have hud : ∀ a b : ℝ, Height.down a < Height.up b := fun a b =>
    (Height.down_neg a).trans (Height.up_pos b)
  refine ⟨fun j q => f j (G j q), ⟨fun j => (hfs j).1.comp_contDiffOn ((hG j).contDiffOn 0),
    fun j q hq => ?_, fun j j' t ht t' ht' e hne => ?_⟩, ?_, fun t t' => ⟨?_, fun j x x' h => ?_⟩⟩
  · have h1 := (hfs j).1.differentiable (by simp) (G j q)
    have h2 := ((hG j).contDiffOn 0).differentiableOn (by simp) q hq
    change 0 < fderivWithin ℝ (f j ∘ G j) bandRect q (0, 1)
    rw [fderiv_comp_fderivWithin q h1 h2 ((uniqueDiffOn_Icc zero_lt_one).prod
      (uniqueDiffOn_Icc (by norm_num)) q hq), ContinuousLinearMap.comp_apply,
      fderiv_eq_deriv_mul]
    exact mul_pos ((hfs j).2 _) ((hG j).deriv_pos 0 q hq)
  · rcases eq_or_ne j j' with rfl | hj
    · exact ((hG j).separated 0 0 t ht t' ht' e fun h => hne (Prod.ext rfl (Prod.ext_iff.1 h).2))
        |>.imp (fun h => hmono j h) (fun h => hmono j h)
    · have : j = top ∧ j' = 1 - top ∨ j = 1 - top ∧ j' = top := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (by simp only [htop, hbot]; exact hud _ _)
      · exact Or.inl (by simp only [htop, hbot]; exact hud _ _)
  · change Prod.map id Height.up '' (L top).1 ∪ Prod.map id Height.down '' (L (1 - top)).1 = _
    have hset : bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
        (fun j => heightBand (k j) fun q => f j (G j q)) =
        ⋃ j, heightBand (k j) (fun q => f j (G j q)) '' bandRect := by
      simp [bandSystemSet, bandSet, arcBandSet]
    have hp : ∀ j, Prod.map id (f j) ∘ heightBand (k j) (G j) =
        heightBand (k j) fun q => f j (G j q) := fun j => rfl
    rw [hL, hL, bandSystemSet_single, bandSystemSet_single, hset, ← htop, ← hbot, ← image_comp,
      ← image_comp, hp, hp]
    ext p
    simp only [mem_union, mem_iUnion]
    refine ⟨fun h => h.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩, fun ⟨j, h⟩ => ?_⟩
    have : j = top ∨ j = 1 - top := by omega
    rcases this with rfl | rfl
    exacts [Or.inl h, Or.inr h]
  · simp only [htop, hbot]
    exact hud _ _
  · exact hmono j h

end Skein.RogerYang.Poisson
