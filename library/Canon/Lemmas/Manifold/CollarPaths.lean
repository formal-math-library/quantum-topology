/-
Paths in and off a collar.
-/
import Canon.Lemmas.Manifold.CollarTwist
import Canon.Lemmas.Manifold.HalfLine
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.UnitInterval

/-!
# Paths in and off a collar

A path with both ends off a shallow collar is pushed out of it along the collar coordinate.  A
path in a collar with both ends at the bottom slides to the bottom.  A continuous function which
is less than one off the bottom of a collar, where it is one, takes its high values in the collar
and on every collar segment.

## Main results

* `Manifold.exists_homotopic_off_collar`: pushing a path out of a shallow collar;
* `Manifold.exists_homotopic_bottom`: a path in the collar slides to the bottom;
* `Manifold.exists_level_in_collar`: high levels lie in the collar.
-/

open Set Filter Function Topology
open scoped Manifold unitInterval

noncomputable section

namespace Manifold

variable {N : Type*} [TopologicalSpace N] {W : Type*} [TopologicalSpace W]
  {c : EuclideanHalfSpace 1 × N → W}

/-- A path with ends off the part of depth less than `η` of a collar is homotopic with fixed ends
to one off it, which differs from it only in the part of depth at most `η`. -/
theorem exists_homotopic_off_collar [CompactSpace N] [T2Space W] (hc : IsOpenEmbedding c) {η : ℝ}
    {a b : W} (p : Path a b) (ha : a ∉ c '' {q | halfLineCoord q.1 < η})
    (hb : b ∉ c '' {q | halfLineCoord q.1 < η}) :
    ∃ q : Path a b, (∀ t, q t ∉ c '' {q | halfLineCoord q.1 < η}) ∧
      (∀ t, q t = p t ∨ q t ∈ c '' {q | halfLineCoord q.1 ≤ η}) ∧ p.Homotopic q := by
  classical
  set L : Set W := c '' {q | halfLineCoord q.1 ≤ η}
  set L' : Set W := c '' {q | halfLineCoord q.1 < η}
  have hL : IsClosed L := isClosed_image_halfLineCoord_le hc.continuous η
  have hL' : IsOpen L' := hc.isOpenMap _
    (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const)
  let up : ℝ → EuclideanHalfSpace 1 × N → W := fun s q =>
    c (halfLineMk (max (halfLineCoord q.1) (s * η)), q.2)
  let h : I × W → W := fun z => extend c (fun q => up z.1 q) id z.2
  have hin : ∀ (s : I) (q), h (s, c q) = up s q := fun s q => hc.injective.extend_apply _ _ _
  have hout : ∀ (s : I) (x), x ∉ L' → h (s, x) = x := fun s x hx => by
    by_cases hr : x ∈ range c
    · obtain ⟨q, rfl⟩ := hr
      have hq : η ≤ halfLineCoord q.1 := not_lt.1 fun hlt => hx ⟨q, hlt, rfl⟩
      have hle : (s : ℝ) * η ≤ halfLineCoord q.1 := by
        rcases le_total 0 η with h0 | h0
        · exact (mul_le_of_le_one_left h0 s.2.2).trans hq
        · exact (mul_nonpos_of_nonneg_of_nonpos s.2.1 h0).trans (halfLineCoord_nonneg _)
      rw [hin]
      simp only [up, max_eq_left hle, halfLineMk_coord]
    · exact extend_apply' _ _ _ hr
  have hcont : Continuous h := by
    refine continuous_iff_continuousAt.2 fun ⟨s, x⟩ => ?_
    by_cases hx : x ∈ range c
    · obtain ⟨q, rfl⟩ := hx
      have hup : Continuous fun z : I × (EuclideanHalfSpace 1 × N) => h (z.1, c z.2) := by
        simp only [hin]
        exact hc.continuous.comp ((continuous_halfLineMk.comp
          ((continuous_halfLineCoord.comp (continuous_fst.comp continuous_snd)).max
            ((continuous_subtype_val.comp continuous_fst).mul continuous_const))).prodMk
              (continuous_snd.comp continuous_snd))
      exact ((IsOpenEmbedding.id.prodMap hc).continuousAt_iff (g := h) (x := (s, q))).1
        hup.continuousAt
    · refine continuous_snd.continuousAt.congr (eventually_of_mem
        ((hL.isOpen_compl.preimage continuous_snd).mem_nhds fun h' =>
          hx (image_subset_range _ _ h')) fun z hz => ?_)
      exact (hout z.1 z.2 fun h' => hz (image_mono
          (s := {q : EuclideanHalfSpace 1 × N | halfLineCoord q.1 < η})
          (fun q hq => le_of_lt (show halfLineCoord q.1 < η from hq)) h')).symm
  have h0 : ∀ x, h (0, x) = x := fun x => by
    by_cases hr : x ∈ range c
    · obtain ⟨q, rfl⟩ := hr
      rw [hin]
      simp [up, max_eq_left (halfLineCoord_nonneg q.1)]
    · exact extend_apply' _ _ _ hr
  have h1 : ∀ x, h (1, x) ∉ L' ∧ (h (1, x) = x ∨ h (1, x) ∈ L) := fun x => by
    by_cases hx : x ∈ L'
    · obtain ⟨q, hq, rfl⟩ := hx
      have e : h (1, c q) = c (halfLineMk η, q.2) := by
        rw [hin]
        simp [up, max_eq_right (le_of_lt (show halfLineCoord q.1 < η from hq))]
      have hcoord : halfLineCoord (halfLineMk η) = η :=
        halfLineCoord_mk_of_nonneg ((halfLineCoord_nonneg _).trans (le_of_lt hq))
      refine e ▸ ⟨fun ⟨q', hq', e'⟩ => ?_, .inr ⟨_, hcoord.le, rfl⟩⟩
      rw [hc.injective e', mem_ofPred_eq, hcoord] at hq'
      exact lt_irrefl η hq'
    · exact ⟨by rw [hout 1 x hx]; exact hx, .inl (hout 1 x hx)⟩
  let q : Path a b :=
    { toFun := fun t => h (1, p t)
      continuous_toFun := hcont.comp (continuous_const.prodMk p.continuous)
      source' := by rw [p.source]; exact hout 1 a ha
      target' := by rw [p.target]; exact hout 1 b hb }
  exact ⟨q, fun t => (h1 (p t)).1, fun t => (h1 (p t)).2, ⟨
    { toFun := fun z => h (z.1, p z.2)
      continuous_toFun := hcont.comp (continuous_fst.prodMk (p.continuous.comp continuous_snd))
      map_zero_left := fun t => h0 _
      map_one_left := fun t => rfl
      prop' := fun s t ht => by
        rcases ht with rfl | rfl
        · exact (congrArg (fun x => h (s, x)) p.source).trans ((hout s a ha).trans p.source.symm)
        · exact (congrArg (fun x => h (s, x)) p.target).trans ((hout s b hb).trans p.target.symm)
    }⟩⟩

/-- The segment of a collar from the bottom over `y` to the depth `s`. -/
def collarSegment (hc : Continuous c) (s : ℝ) (y : N) :
    Path (c (halfLineMk 0, y)) (c (halfLineMk s, y)) where
  toFun t := c (halfLineMk (t * s), y)
  continuous_toFun := hc.comp ((continuous_halfLineMk.comp
    (continuous_subtype_val.mul continuous_const)).prodMk continuous_const)
  source' := by simp
  target' := by simp

/-- A path in a collar with both ends at the bottom is homotopic with fixed ends to a path at the
bottom. -/
theorem exists_homotopic_bottom (hc : IsEmbedding c) {x y : N}
    (p : Path (c (halfLineMk 0, x)) (c (halfLineMk 0, y))) (hp : ∀ t, p t ∈ range c) :
    ∃ τ : Path x y, p.Homotopic
      (τ.map (hc.continuous.comp (continuous_const.prodMk continuous_id) :
        Continuous fun z => c (halfLineMk 0, z))) := by
  choose q hq using hp
  have hqc : Continuous q := hc.continuous_iff.2 (by
    rw [show c ∘ q = p from funext hq]
    exact p.continuous)
  have hq0 : q 0 = (halfLineMk 0, x) := hc.injective ((hq 0).trans p.source)
  have hq1 : q 1 = (halfLineMk 0, y) := hc.injective ((hq 1).trans p.target)
  let τ : Path x y :=
    { toFun := fun t => (q t).2
      continuous_toFun := continuous_snd.comp hqc
      source' := by rw [hq0]
      target' := by rw [hq1] }
  refine ⟨τ, ⟨
    { toFun := fun z => c (halfLineMk ((1 - (z.1 : ℝ)) * halfLineCoord (q z.2).1), (q z.2).2)
      continuous_toFun := hc.continuous.comp ((continuous_halfLineMk.comp
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_halfLineCoord.comp
            (continuous_fst.comp (hqc.comp continuous_snd))))).prodMk
              (continuous_snd.comp (hqc.comp continuous_snd)))
      map_zero_left := fun t => ?_
      map_one_left := fun t => ?_
      prop' := fun s t ht => ?_ }⟩⟩
  · show c (halfLineMk ((1 - (0 : ℝ)) * halfLineCoord (q t).1), (q t).2) = p t
    rw [sub_zero, one_mul, halfLineMk_coord]
    exact hq t
  · show c (halfLineMk ((1 - (1 : ℝ)) * halfLineCoord (q t).1), (q t).2) = c (halfLineMk 0, (q t).2)
    rw [sub_self, zero_mul]
  · rcases ht with rfl | rfl
    · show c (halfLineMk ((1 - (s : ℝ)) * halfLineCoord (q 0).1), (q 0).2) = p 0
      rw [hq0, p.source]
      simp
    · show c (halfLineMk ((1 - (s : ℝ)) * halfLineCoord (q 1).1), (q 1).2) = p 1
      rw [hq1, p.target]
      simp

/-- Below one on a compact set a continuous function is below some number less than one. -/
theorem exists_lt_one_forall_lt [T2Space W] {g : W → ℝ} (hg : Continuous g) {K : Set W}
    (hK : IsCompact K) (h : ∀ x ∈ K, g x < 1) : ∃ v < 1, ∀ x ∈ K, g x < v := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, one_pos, fun _ => False.elim⟩
  obtain ⟨m, hm, hmax⟩ := hK.exists_isMaxOn hne hg.continuousOn
  exact ⟨(g m + 1) / 2, by linarith [h m hm], fun x hx => by
    linarith [show g x ≤ g m from hmax hx, h m hm]⟩

/-- If a continuous function is one on the bottom of a collar and less elsewhere, its high values
are taken in the collar, and on every collar segment. -/
theorem exists_level_in_collar [CompactSpace W] [T2Space W] (hc : IsOpenEmbedding c) {g : W → ℝ}
    (hg : Continuous g) (hbot : ∀ y, g (c (halfLineMk 0, y)) = 1)
    (hlt : ∀ x, x ∉ range (fun y => c (halfLineMk 0, y)) → g x < 1) :
    ∃ v₀ < 1, ∀ v ∈ Ioo v₀ 1, (∀ x, v ≤ g x → x ∈ range c) ∧
      ∀ y, ∃ s : ℝ, 0 ≤ s ∧ g (c (halfLineMk s, y)) = v := by
  set O : Set W := c '' {q | halfLineCoord q.1 < 1}
  have hO : IsOpen O := hc.isOpenMap _
    (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const)
  obtain ⟨v₀, hv₀, hK⟩ := exists_lt_one_forall_lt hg hO.isClosed_compl.isCompact fun x hx =>
    hlt x fun ⟨y, hy⟩ => hx ⟨(halfLineMk 0, y), by simp, hy⟩
  refine ⟨v₀, hv₀, fun v hv => ⟨fun x hx => image_subset_range _ _ (not_not.1 fun h =>
    ((hK x h).trans hv.1).not_ge hx), fun y => ?_⟩⟩
  have h1 : g (c (halfLineMk 1, y)) < v := (hK _ fun ⟨q, hq, e⟩ => by
    rw [hc.injective e, mem_ofPred_eq, halfLineCoord_mk_of_nonneg zero_le_one] at hq
    exact lt_irrefl _ hq).trans hv.1
  obtain ⟨s, hs, hsv⟩ := intermediate_value_Icc' zero_le_one
    ((hg.comp (hc.continuous.comp (continuous_halfLineMk.prodMk continuous_const))).continuousOn)
    (show v ∈ Icc (g (c (halfLineMk 1, y))) (g (c (halfLineMk 0, y))) from
      ⟨h1.le, (hbot y).symm ▸ hv.2.le⟩)
  exact ⟨s, hs.1, hsv⟩

end Manifold

end
