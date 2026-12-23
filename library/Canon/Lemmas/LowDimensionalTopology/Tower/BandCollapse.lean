/-
The closure of a component of the complement of two-sided surfaces as a piece of the cut space.
-/
import Canon.Lemmas.Covering.LineStep
import Canon.Lemmas.Manifold3.GeometricDecomposition.PieceComponent
import Mathlib.Topology.LocalAtTarget

/-!
# Collapsing bands

In a simply connected space no connected set off the middle of a band over a connected surface
meets both of its ends: the step of the band lifts to a real function.  When the pieces of a cut
space have this property, collapsing the bands carries each of them homeomorphically onto the
closure of a component of the complement of the middles.

## Main results

* `LowDimensionalTopology.Tower.notMem_end_of_mem_end`: no connected set crosses a band in space.
* `LowDimensionalTopology.Tower.exists_homeomorph_closure_component`: pieces are closures of components.
-/

noncomputable section

open Set Function Topology Filter
open scoped Real

namespace LowDimensionalTopology.Tower

/-- **No crossing.**  A connected set off the middle of a band in a simply connected space that
meets the lower end does not meet the upper one. -/
theorem notMem_end_of_mem_end {Y S : Type*} [TopologicalSpace Y] [T2Space Y]
    [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y] [TopologicalSpace S] [CompactSpace S]
    [PreconnectedSpace S] {c : S × ℝ → Y} (hc : IsOpenEmbedding c) {K : Set Y}
    (hK : IsPreconnected K) (hKm : ∀ u, c (u, 0) ∉ K) {a : S} (ha : c (a, -1) ∈ K) (b : S) :
    c (b, 1) ∉ K := by
  intro hb
  -- the band of width four
  have hc' : IsOpenEmbedding fun z : S × Ioo (-1 : ℝ) 1 => c (z.1, 4 * (z.2 : ℝ)) :=
    hc.comp (IsOpenEmbedding.id.prodMap
      ((Homeomorph.mulLeft₀ (4 : ℝ) (by norm_num)).isOpenEmbedding.comp
        isOpen_Ioo.isOpenEmbedding_subtypeVal))
  set c' := fun z : S × Ioo (-1 : ℝ) 1 => c (z.1, 4 * (z.2 : ℝ))
  have hrho : Continuous fun t : ℝ => max 0 (min 1 (t + 1 / 2)) := by fun_prop
  obtain ⟨θ, hθc, hθ⟩ := CrossingLine.exists_collarStep hc' ⟨_, hrho⟩
    (fun t ht => by
      show max 0 (min 1 (t + 1 / 2)) = 0
      rw [max_eq_left (le_trans (min_le_right _ _) (by linarith))])
    (fun t ht => by
      show max 0 (min 1 (t + 1 / 2)) = 1
      rw [min_eq_left (by linarith), max_eq_right zero_le_one])
  -- the lift
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (θ (c (a, -1)))
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts θ _ e₀ he₀
  have hLθ : ∀ y, Circle.exp (L y) = θ y := fun y => congrFun hL y
  let f : S × Ioo (-1 : ℝ) 1 → ℝ := fun z => L (c' z) - 2 * π * max 0 (min 1 ((z.2 : ℝ) + 1 / 2))
  have hf : Continuous f := (L.continuous.comp hc'.continuous).sub (by fun_prop)
  have hfexp : ∀ z, Circle.exp (f z) = 1 := fun z => by
    show Circle.exp (L (c' z) - _) = 1
    rw [Circle.exp_sub, hLθ, hθc]
    exact div_self' _
  have hconst : ∀ {W : Set ℝ}, IsPreconnected W → (∀ r ∈ W, Circle.exp r = 1) →
      ∀ r ∈ W, ∀ r' ∈ W, r ≤ r' → r = r' := fun {W} hW h1 r hr r' hr' hle => by
    by_contra hne
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 (h1 r hr)
    obtain ⟨m', hm'⟩ := Circle.exp_eq_one.1 (h1 r' hr')
    have hmm : (m : ℝ) < m' := by
      have := lt_of_le_of_ne hle hne
      rw [hm, hm'] at this
      exact lt_of_mul_lt_mul_right this (by positivity)
    have hmm' : (m : ℝ) + 1 ≤ m' := by exact_mod_cast hmm
    have hmid : r + π ∈ W := hW.ordConnected.out hr hr'
      ⟨by linarith [Real.pi_pos], by rw [hm, hm']; nlinarith [Real.pi_pos]⟩
    have h := h1 _ hmid
    rw [Circle.exp_add, h1 r hr, one_mul, Circle.exp_eq_one] at h
    obtain ⟨j, hj⟩ := h
    have h2 : (2 * j : ℝ) = 1 := by
      have := Real.pi_pos
      nlinarith [hj]
    have : (2 * j : ℤ) = 1 := by exact_mod_cast h2
    omega
  have : PreconnectedSpace (Ioo (-1 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
  obtain ⟨C, hC⟩ : ∃ C, ∀ z, f z = C := ⟨f (a, ⟨0, by norm_num⟩), fun z => by
    rcases le_total (f z) (f (a, ⟨0, by norm_num⟩)) with h | h
    · exact hconst (isPreconnected_range hf) (forall_mem_range.2 hfexp) _ (mem_range_self _) _
        (mem_range_self _) h
    · exact (hconst (isPreconnected_range hf) (forall_mem_range.2 hfexp) _ (mem_range_self _) _
        (mem_range_self _) h).symm⟩
  have hC1 : Circle.exp C = 1 := hC (a, ⟨0, by norm_num⟩) ▸ hfexp _
  -- the side function
  classical
  let g : Y → ℝ := fun y =>
    if y ∈ c' '' {z | 0 < (z.2 : ℝ)} then C + 2 * π
    else if y ∈ c' '' {z | (z.2 : ℝ) < 0} then C else L y
  have hupper : ∀ z : S × Ioo (-1 : ℝ) 1, 0 < (z.2 : ℝ) → g (c' z) = C + 2 * π := fun z hz =>
    if_pos (mem_image_of_mem _ (show z ∈ {z : S × Ioo (-1 : ℝ) 1 | 0 < (z.2 : ℝ)} from hz))
  have hlower : ∀ z, (z.2 : ℝ) < 0 → g (c' z) = C := fun z hz => by
    show ite _ _ _ = _
    rw [if_neg, if_pos (mem_image_of_mem c'
      (show z ∈ {z : S × Ioo (-1 : ℝ) 1 | (z.2 : ℝ) < 0} from hz))]
    rintro ⟨z', hz', he⟩
    exact absurd (show 0 < (z'.2 : ℝ) from hz') (by rw [hc'.injective he]; exact hz.not_gt)
  have hout : ∀ y ∉ c' '' {z | (z.2 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2)}, g y = L y := by
    intro y hy
    by_cases hyr : y ∈ range c'
    · obtain ⟨z, rfl⟩ := hyr
      have hz := hC z
      rcases lt_or_gt_of_ne (fun h : (z.2 : ℝ) = 0 => hy ⟨z, ⟨by rw [h]; norm_num,
        by rw [h]; norm_num⟩, rfl⟩) with h | h
      · have h' : (z.2 : ℝ) < -(1 / 2) := not_le.1 fun h' => hy ⟨z, ⟨h', by linarith⟩, rfl⟩
        rw [hlower z h, ← hz]
        show L (c' z) - _ = _
        rw [max_eq_left (le_trans (min_le_right _ _) (by linarith))]
        ring
      · have h' : 1 / 2 < (z.2 : ℝ) := not_le.1 fun h' => hy ⟨z, ⟨by linarith, h'⟩, rfl⟩
        rw [hupper z h, ← hz]
        show L (c' z) - _ + _ = _
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
        ring
    · show ite _ _ _ = _
      rw [if_neg fun h => hyr (image_subset_range _ _ h),
        if_neg fun h => hyr (image_subset_range _ _ h)]
  have hgexp : ∀ y ∈ K, Circle.exp (g y) = 1 := fun y hy => by
    by_cases hcore : y ∈ c' '' {z | (z.2 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2)}
    · obtain ⟨z, -, rfl⟩ := hcore
      rcases lt_trichotomy (z.2 : ℝ) 0 with h | h | h
      · rw [hlower z h, hC1]
      · exact absurd hy (by
          show c (z.1, 4 * (z.2 : ℝ)) ∉ K
          rw [h, mul_zero]
          exact hKm _)
      · rw [hupper z h, Circle.exp_add, hC1, Circle.exp_two_pi, one_mul]
    · rw [hout y hcore, hLθ, hθ y hcore]
  have hgc : ContinuousOn g K := fun y hy => by
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hcore : y ∈ c' '' {z | (z.2 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2)}
    · obtain ⟨z, -, rfl⟩ := hcore
      rcases lt_trichotomy (z.2 : ℝ) 0 with h | h | h
      · exact continuousAt_const.congr (Filter.eventually_of_mem
          ((hc'.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).mem_nhds
            (mem_image_of_mem _ (show z ∈ {z : S × Ioo (-1 : ℝ) 1 | (z.2 : ℝ) < 0} from h)))
          (by rintro _ ⟨z', hz', rfl⟩; exact (hlower z' hz').symm))
      · exact absurd hy (by
          show c (z.1, 4 * (z.2 : ℝ)) ∉ K
          rw [h, mul_zero]
          exact hKm _)
      · exact continuousAt_const.congr (Filter.eventually_of_mem
          ((hc'.isOpenMap _ (isOpen_lt continuous_const (by fun_prop))).mem_nhds
            (mem_image_of_mem _ (show z ∈ {z : S × Ioo (-1 : ℝ) 1 | 0 < (z.2 : ℝ)} from h)))
          (by rintro _ ⟨z', hz', rfl⟩; exact (hupper z' hz').symm))
    · exact L.continuous.continuousAt.congr (Filter.eventually_of_mem
        ((CrossingLine.isCompact_core hc'.continuous).isClosed.isOpen_compl.mem_nhds hcore)
        fun w hw => (hout w hw).symm)
  -- the two ends
  have hga : g (c (a, -1)) = C := by
    rw [show c (a, -1) = c' (a, ⟨-(1 / 4), by norm_num, by norm_num⟩) by
      simp only [c']; norm_num]
    exact hlower _ (by norm_num)
  have hgb : g (c (b, 1)) = C + 2 * π := by
    rw [show c (b, 1) = c' (b, ⟨1 / 4, by norm_num, by norm_num⟩) by simp only [c']; norm_num]
    exact hupper _ (by norm_num)
  have h := hconst (hK.image g hgc) (forall_mem_image.2 hgexp) _ ⟨_, ha, hga⟩ _ ⟨_, hb, hgb⟩
    (by linarith [Real.pi_pos])
  linarith [Real.pi_pos]

/-- The line with `[-1, 1]` collapsed to zero. -/
def collapseLine (t : ℝ) : ℝ := max 0 (min t (2 * t - 2)) + min 0 (max t (2 * t + 2))

theorem continuous_collapseLine : Continuous collapseLine := by
  unfold collapseLine
  fun_prop

theorem collapseLine_eq_zero {t : ℝ} : collapseLine t = 0 ↔ |t| ≤ 1 := by
  unfold collapseLine
  rw [abs_le]
  constructor
  · intro h
    constructor <;> by_contra hlt <;> push Not at hlt
    · rw [max_eq_left (le_trans (min_le_left _ _) (by linarith)),
        min_eq_right (max_le (by linarith) (by linarith))] at h
      have : t ≤ max t (2 * t + 2) := le_max_left _ _
      have : 2 * t + 2 < 0 := by linarith
      have : max t (2 * t + 2) < 0 := max_lt (by linarith) (by linarith)
      linarith
    · rw [min_eq_left (le_trans (by linarith) (le_max_left _ _)),
        max_eq_right (le_min (by linarith) (by linarith))] at h
      have : 0 < min t (2 * t - 2) := lt_min (by linarith) (by linarith)
      linarith
  · rintro ⟨h₁, h₂⟩
    rw [max_eq_left (le_trans (min_le_right _ _) (by linarith)),
      min_eq_left (le_trans (by linarith) (le_max_right _ _)), add_zero]

theorem collapseLine_of_le {t : ℝ} (h : 2 ≤ |t|) : collapseLine t = t := by
  unfold collapseLine
  rcases le_abs'.1 h with h | h
  · rw [max_eq_left (le_trans (min_le_left _ _) (by linarith)), max_eq_left (by linarith),
      min_eq_right (by linarith), zero_add]
  · rw [min_eq_left (le_trans (by linarith) (le_max_left _ _)), min_eq_left (by linarith),
      max_eq_right (by linarith), add_zero]

theorem eq_of_collapseLine_eq {s t : ℝ} (h : collapseLine s = collapseLine t)
    (h0 : collapseLine t ≠ 0) : s = t := by
  have hs : ¬ |s| ≤ 1 := fun hs => h0 (h ▸ collapseLine_eq_zero.2 hs)
  have ht : ¬ |t| ≤ 1 := fun ht => h0 (collapseLine_eq_zero.2 ht)
  rw [abs_le, not_and_or, not_le, not_le] at hs ht
  have hpos : ∀ u : ℝ, 1 < u → collapseLine u = min u (2 * u - 2) := fun u hu => by
    unfold collapseLine
    rw [min_eq_left (le_trans (by linarith) (le_max_left u _)),
      max_eq_right (le_min (by linarith) (by linarith)), add_zero]
  have hneg : ∀ u : ℝ, u < -1 → collapseLine u = max u (2 * u + 2) := fun u hu => by
    unfold collapseLine
    rw [max_eq_left (le_trans (min_le_left u _) (by linarith)),
      min_eq_right (max_le (by linarith) (by linarith)), zero_add]
  rcases hs with hs | hs <;> rcases ht with ht | ht
  · rw [hneg s hs, hneg t ht] at h
    rcases max_choice s (2 * s + 2) with a | a <;> rcases max_choice t (2 * t + 2) with b | b <;>
      rw [a, b] at h <;> linarith [le_max_left s (2 * s + 2), le_max_right s (2 * s + 2),
        le_max_left t (2 * t + 2), le_max_right t (2 * t + 2)]
  · rw [hneg s hs, hpos t ht] at h
    linarith [max_lt (show s < 0 by linarith) (show 2 * s + 2 < 0 by linarith),
      lt_min (show 0 < t by linarith) (show 0 < 2 * t - 2 by linarith)]
  · rw [hpos s hs, hneg t ht] at h
    linarith [max_lt (show t < 0 by linarith) (show 2 * t + 2 < 0 by linarith),
      lt_min (show 0 < s by linarith) (show 0 < 2 * s - 2 by linarith)]
  · rw [hpos s hs, hpos t ht] at h
    rcases min_choice s (2 * s - 2) with a | a <;> rcases min_choice t (2 * t - 2) with b | b <;>
      rw [a, b] at h <;> linarith [min_le_left s (2 * s - 2), min_le_right s (2 * s - 2),
        min_le_left t (2 * t - 2), min_le_right t (2 * t - 2)]

theorem exists_collapseLine_eq (r : ℝ) : ∃ t, collapseLine t = r := by
  refine ⟨if 0 ≤ r then max r (r / 2 + 1) else min r (r / 2 - 1), ?_⟩
  unfold collapseLine
  split_ifs with hr
  · have h1 : 1 ≤ max r (r / 2 + 1) := le_trans (by linarith) (le_max_right _ _)
    rw [min_eq_left (le_trans (by linarith) (le_max_left (max r (r / 2 + 1)) _)), add_zero]
    rcases le_total r (r / 2 + 1) with h | h
    · rw [max_eq_right h, min_eq_right (by linarith)]
      rw [max_eq_right (by linarith)]
      ring
    · rw [max_eq_left h, min_eq_left (by linarith), max_eq_right hr]
  · have h1 : min r (r / 2 - 1) ≤ -1 := le_trans (min_le_right _ _) (by linarith)
    rw [max_eq_left (le_trans (min_le_left (min r (r / 2 - 1)) _) (by linarith)), zero_add]
    rcases le_total r (r / 2 - 1) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith), min_eq_right (by linarith)]
    · rw [min_eq_right h, max_eq_right (by linarith), min_eq_right (by linarith)]
      ring

/-- **Bands are collapsed within the space.**  The collapse of the band is homotopic to the
identity. -/
theorem exists_collapse {M : Type*} [TopologicalSpace M] [T2Space M] {S : Set M} {c : ↥S × ℝ → M}
    (hS : IsCompact S) (hc : IsOpenEmbedding c) :
    ∃ G : C(M, M), (ContinuousMap.id M).Homotopic G ∧
      (∀ p, G (c p) = c (p.1, collapseLine p.2)) ∧ ∀ z ∉ range c, G z = z := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  let F : unitInterval × M → M := fun q =>
    extend c (fun p => c (p.1, (1 - (q.1 : ℝ)) * p.2 + q.1 * collapseLine p.2)) id q.2
  have hFc : ∀ s p, F (s, c p) = c (p.1, (1 - (s : ℝ)) * p.2 + s * collapseLine p.2) :=
    fun s p => hc.injective.extend_apply _ _ p
  have hFout : ∀ s z, z ∉ range c → F (s, z) = z := fun s z hz =>
    extend_apply' _ _ _ fun ⟨p, hp⟩ => hz ⟨p, hp⟩
  have hF : Continuous F := continuous_iff_continuousAt.2 fun ⟨s, z⟩ => by
    by_cases hz : z ∈ range c
    · obtain ⟨p, rfl⟩ := hz
      refine ((IsOpenEmbedding.id.prodMap hc).continuousAt_iff (x := (s, p))).1 ?_
      rw [show F ∘ Prod.map id c = c ∘ fun q : unitInterval × (↥S × ℝ) =>
          (q.2.1, (1 - (q.1 : ℝ)) * q.2.2 + q.1 * collapseLine q.2.2) from
            funext fun q => hFc q.1 q.2]
      have := continuous_collapseLine
      exact (hc.continuous.comp (by fun_prop)).continuousAt
    · have hcl : IsClosed (c '' (univ ×ˢ Icc (-2 : ℝ) 2)) :=
        ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed
      refine continuous_snd.continuousAt.congr (Filter.eventually_of_mem
        ((hcl.isOpen_compl.preimage continuous_snd).mem_nhds fun h =>
          hz (image_subset_range _ _ h)) fun q hq => ?_)
      by_cases hqr : q.2 ∈ range c
      · obtain ⟨r, hr⟩ := hqr
        rw [show q = (q.1, c r) from Prod.ext rfl hr.symm, hFc, collapseLine_of_le
          (le_of_not_gt fun hlt => hq ⟨r, ⟨trivial, (abs_lt.1 hlt).1.le, (abs_lt.1 hlt).2.le⟩, hr⟩)]
        show c r = _
        ring_nf
      · exact (hFout q.1 q.2 hqr).symm
  refine ⟨⟨fun z => F (1, z), hF.comp (by fun_prop)⟩, ⟨⟨⟨F, hF⟩, fun z => ?_, fun z => rfl⟩⟩,
    fun p => ?_, fun z hz => hFout 1 z hz⟩
  · show F (0, z) = z
    by_cases hz : z ∈ range c
    · obtain ⟨p, rfl⟩ := hz
      rw [hFc]
      simp
    · exact hFout 0 z hz
  · show F (1, c p) = _
    rw [hFc]
    simp

/-- **Pieces are closures of components.**  If no piece of the cut space meets both ends of a line
of the band, the closure of a component of the complement of the middle is homeomorphic to a
piece, by a homeomorphism homotopic to the inclusion. -/
theorem exists_homeomorph_closure_component {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] {S : Set M} {c : ↥S × ℝ → M} (hS : IsCompact S) (hc : IsOpenEmbedding c)
    (h0 : ∀ u : S, c (u, 0) = u)
    (hside : ∀ y ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ, ∀ u : S,
      c (u, 1) ∈ connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y →
        c (u, -1) ∉ connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y)
    {x : M} (hx : x ∉ S) :
    ∃ y ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ,
      ∃ e : ↥(closure (connectedComponentIn Sᶜ x)) ≃ₜ
          ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y),
        (⟨Subtype.val, continuous_subtype_val⟩ :
            C(↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y), M)).Homotopic
          ⟨fun z => (e.symm z : M), continuous_subtype_val.comp e.symm.continuous⟩ := by
  have hScpt : CompactSpace S := isCompact_iff_compactSpace.1 hS
  obtain ⟨G₀, hG₀, hGc, hGout⟩ := exists_collapse hS hc
  set G : M → M := ⇑G₀ with hG_def
  have hG : Continuous G := G₀.continuous
  have hmid : ∀ q : ↥S × ℝ, c q ∈ S ↔ q.2 = 0 := fun q => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [hc.injective ((h0 ⟨c q, h⟩).symm : c q = c (⟨c q, h⟩, 0))]
    · rw [show q = (q.1, 0) from Prod.ext rfl h, h0]
      exact q.1.2
  -- the points over the middle
  have hGS : ∀ z, G z ∈ S ↔ z ∈ c '' {p | |p.2| ≤ 1} := fun z => by
    by_cases hz : z ∈ range c
    · obtain ⟨p, rfl⟩ := hz
      rw [hGc, hmid, collapseLine_eq_zero, hc.injective.mem_set_image]
      rfl
    · rw [hGout z hz]
      exact iff_of_false (fun h => hz ⟨(⟨z, h⟩, 0), h0 ⟨z, h⟩⟩)
        fun h => hz (image_subset_range _ _ h)
  have hGinj : ∀ z z', G z = G z' → G z ∉ S → z = z' := by
    intro z z' he hzS
    by_cases hz : z ∈ range c
    · obtain ⟨p, rfl⟩ := hz
      obtain ⟨q, rfl⟩ : z' ∈ range c := by
        by_contra h'
        rw [hGout z' h', hGc] at he
        exact h' ⟨_, he⟩
      rw [hGc] at hzS
      rw [hGc, hGc] at he
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hc.injective he)
      refine congrArg c (Prod.ext h₁ (eq_of_collapseLine_eq h₂ fun h => hzS ((hmid _).2 ?_)))
      exact h₂.trans h
    · by_cases hz' : z' ∈ range c
      · obtain ⟨q, rfl⟩ := hz'
        rw [hGout z hz, hGc] at he
        exact absurd ⟨_, he.symm⟩ hz
      · rwa [hGout z hz, hGout z' hz'] at he
  have hGsurj : Surjective G := fun w => by
    by_cases hw : w ∈ range c
    · obtain ⟨p, rfl⟩ := hw
      obtain ⟨t, ht⟩ := exists_collapseLine_eq p.2
      exact ⟨c (p.1, t), by rw [hGc, ht]⟩
    · exact ⟨w, hGout w hw⟩
  -- the piece
  obtain ⟨y, hy⟩ := hGsurj x
  have hyband : y ∉ c '' {p | |p.2| ≤ 1} := fun h => hx (hy ▸ (hGS y).2 h)
  have hycut : y ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ :=
    fun h => hyband (image_mono (fun p hp => abs_le.2 ⟨hp.1.le, hp.2.le⟩) h)
  set Z := (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ with hZ
  set E := c '' {p : ↥S × ℝ | p.2 = 1 ∨ p.2 = -1} with hE
  set K := connectedComponentIn Z y with hK
  set Q := connectedComponentIn Sᶜ x with hQ
  refine ⟨y, hycut, ?_⟩
  have hband : ∀ z ∈ Z, z ∉ E → z ∉ c '' {p | |p.2| ≤ 1} := by
    rintro z hz hzE ⟨p, hp : |p.2| ≤ 1, rfl⟩
    rcases (abs_le.1 hp).1.lt_or_eq with h | h
    · rcases (abs_le.1 hp).2.lt_or_eq with h' | h'
      · exact hz ⟨p, ⟨h, h'⟩, rfl⟩
      · exact hzE ⟨p, .inl h', rfl⟩
    · exact hzE ⟨p, .inr h.symm, rfl⟩
  have hKoff : G '' (K \ E) ⊆ Sᶜ := by
    rintro _ ⟨z, hz, rfl⟩ hzS
    exact hband z (connectedComponentIn_subset _ _ hz.1) hz.2 ((hGS z).1 hzS)
  have hyE : y ∉ E := fun ⟨p, hp, hpy⟩ => hyband ⟨p, by
    show |p.2| ≤ 1
    rcases hp with hp | hp <;> simp [hp], hpy⟩
  have hKdiff : IsPreconnected (K \ E) := by
    obtain ⟨x', -, h, -⟩ := Manifold3.exists_component_homeomorph hS hc h0 hycut
    have : PreconnectedSpace ↥(connectedComponentIn Sᶜ x') :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponentIn
    exact isPreconnected_iff_preconnectedSpace.2
      (h.surjective.denseRange.preconnectedSpace h.continuous)
  have hGK : G '' (K \ E) ⊆ Q :=
    (hKdiff.image _ hG.continuousOn).subset_connectedComponentIn
      ⟨y, ⟨mem_connectedComponentIn hycut, hyE⟩, hy⟩ hKoff
  -- the component is covered by the piece
  have hpre : IsPreconnected (G ⁻¹' Q) := by
    have hbij : Bijective (Q.restrictPreimage G) := by
      refine ⟨fun z z' h => Subtype.ext (hGinj _ _ (congrArg Subtype.val h) ?_),
        restrictPreimage_surjective Q hGsurj⟩
      exact connectedComponentIn_subset _ _ z.2
    let e : ↥(G ⁻¹' Q) ≃ₜ ↥Q := IsHomeomorph.homeomorph _
      (isHomeomorph_iff_continuous_isClosedMap_bijective.2
        ⟨hG.restrictPreimage, IsClosedMap.restrictPreimage (Continuous.isClosedMap hG) Q, hbij⟩)
    have : PreconnectedSpace Q :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponentIn
    exact isPreconnected_iff_preconnectedSpace.2
      (e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous)
  have hQK : G ⁻¹' Q ⊆ K := hpre.subset_connectedComponentIn
    (show G y ∈ Q by rw [hy]; exact mem_connectedComponentIn hx) fun z hz hzband =>
      connectedComponentIn_subset _ _ hz
        ((hGS z).2 (image_mono (fun p hp => abs_le.2 ⟨hp.1.le, hp.2.le⟩) hzband))
  -- the ends are limits of the piece
  have hKcl : K ⊆ closure (K \ E) := by
    intro z hz
    by_cases hzE : z ∈ E
    · obtain ⟨⟨u, σ⟩, hσ, rfl⟩ := hzE
      have hσ' : σ = 1 ∨ σ = -1 := hσ
      let γ : ℝ → M := fun τ => c (u, σ * (1 + τ))
      have hγ : Continuous γ := hc.continuous.comp (by fun_prop)
      have habs : ∀ τ : ℝ, 0 ≤ τ → |σ * (1 + τ)| = 1 + τ := fun τ hτ => by
        rcases hσ' with rfl | rfl <;> rw [abs_mul] <;>
          simp [abs_of_nonneg (show (0 : ℝ) ≤ 1 + τ by linarith)]
      have hsub : γ '' Icc 0 1 ⊆ K := by
        rw [hK, connectedComponentIn_eq hz]
        refine (isPreconnected_Icc.image γ hγ.continuousOn).subset_connectedComponentIn
          ⟨0, left_mem_Icc.2 zero_le_one, by simp [γ]⟩ ?_
        rintro _ ⟨τ, hτ, rfl⟩ ⟨p, hp, hpe⟩
        have hh := abs_lt.2 ⟨hp.1, hp.2⟩
        rw [hc.injective hpe] at hh
        have := habs τ hτ.1
        linarith [hτ.1]
      refine mem_closure_of_tendsto (f := γ) (b := 𝓝[>] (0 : ℝ)) ?_ ?_
      · simpa [γ] using (hγ.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with τ hτ
        refine ⟨hsub ⟨τ, ⟨hτ.1.le, hτ.2⟩, rfl⟩, ?_⟩
        rintro ⟨p, hp, hpe⟩
        have hh : |p.2| = 1 := by rcases hp with hp | hp <;> simp [hp]
        rw [hc.injective hpe, habs τ hτ.1.le] at hh
        linarith [hτ.1]
    · exact subset_closure ⟨hz, hzE⟩
  have hKimg : G '' K = closure Q := by
    refine subset_antisymm ?_ (closure_minimal (fun w hw => ?_) ?_)
    · exact (image_mono hKcl).trans ((image_closure_subset_closure_image hG).trans
        (closure_mono hGK))
    · obtain ⟨z, rfl⟩ := hGsurj w
      exact mem_image_of_mem _ (hQK hw)
    · exact hG.isClosedMap _ (by
        rw [hK, connectedComponentIn_eq_image hycut]
        exact ((hc.isOpenMap _ (isOpen_Ioo.preimage continuous_snd)).isClosed_compl
          ).isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent)
  have hKinj : InjOn G K := by
    intro z hz z' hz' he
    by_cases hzS : G z ∈ S
    · obtain ⟨⟨u, s⟩, hs, rfl⟩ := (hGS z).1 hzS
      obtain ⟨⟨u', s'⟩, hs', rfl⟩ := (hGS z').1 (he ▸ hzS)
      rw [hGc, hGc, collapseLine_eq_zero.2 hs, collapseLine_eq_zero.2 hs'] at he
      obtain rfl : u = u' := (Prod.ext_iff.1 (hc.injective he)).1
      have hend : ∀ t, |t| ≤ 1 → c (u, t) ∈ K → t = 1 ∨ t = -1 := fun t ht hmem => by
        rcases (abs_le.1 ht).1.lt_or_eq with h | h
        · rcases (abs_le.1 ht).2.lt_or_eq with h' | h'
          · exact absurd ⟨(u, t), ⟨h, h'⟩, rfl⟩ (connectedComponentIn_subset _ _ hmem)
          · exact .inl h'
        · exact .inr h.symm
      rcases hend s hs hz with rfl | rfl <;> rcases hend s' hs' hz' with rfl | rfl
      · rfl
      · exact absurd hz' (hside y hycut u hz)
      · exact absurd hz (hside y hycut u hz')
      · rfl
    · exact hGinj z z' he hzS
  have hKcpt : CompactSpace K := isCompact_iff_compactSpace.1 (by
    rw [hK, connectedComponentIn_eq_image hycut]
    exact (((hc.isOpenMap _ (isOpen_Ioo.preimage continuous_snd)).isClosed_compl
      ).isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent).isCompact)
  let e : K ≃ ↥(closure Q) := (Equiv.Set.imageOfInjOn G K hKinj).trans (Equiv.setCongr hKimg)
  have hec : Continuous e :=
    Continuous.subtype_mk (hG.comp continuous_subtype_val) fun z => (e z).2
  refine ⟨hec.homeoOfEquivCompactToT2.symm, ?_⟩
  have h := hG₀.comp (ContinuousMap.Homotopic.refl
    (⟨Subtype.val, continuous_subtype_val⟩ : C(K, M)))
  exact h

end LowDimensionalTopology.Tower

end
