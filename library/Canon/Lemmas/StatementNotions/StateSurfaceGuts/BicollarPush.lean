/-
Pushing the edge of a set along a bicollar in the boundary of a manifold.
-/
import Canon.Lemmas.Manifold3.Hierarchy.BoundaryIsotopy
import Mathlib.Topology.Order.IntermediateValue

/-!
# Pushing edges along bicollars

Let `c : C × ℝ → ∂X` be an open embedding with `C` compact.  A subset of `∂X` whose trace on
`C × [α, β]` is the part below the height `p` is carried to the set whose trace is the part below
the height `q`, by a homeomorphism of `X`: the heights are moved by an isotopy.

## Main results

* `StatementNotions.StateSurfaceGuts.exists_homeomorph_push`
-/

open Set Filter Topology TopManifold
open scoped unitInterval

namespace StatementNotions.StateSurfaceGuts

/-- The function of a height that moves the height `p` to `q` and keeps those outside the interval
from `α` to `β`. -/
private noncomputable def pushHeight (α β p q s : ℝ) : ℝ :=
  s + (q - p) * max 0 (min ((s - α) / (p - α)) ((β - s) / (β - p)))

section pushHeight

variable {α β p q : ℝ}

private theorem pushHeight_self (hp : p ∈ Ioo α β) : pushHeight α β p q p = q := by
  have h1 : p - α ≠ 0 := (sub_pos.2 hp.1).ne'
  have h2 : β - p ≠ 0 := (sub_pos.2 hp.2).ne'
  simp [pushHeight, div_self h1, div_self h2]

private theorem pushHeight_of_notMem (hp : p ∈ Ioo α β) {s : ℝ} (hs : s ∉ Ioo α β) :
    pushHeight α β p q s = s := by
  have h1 := sub_pos.2 hp.1
  have h2 := sub_pos.2 hp.2
  have : min ((s - α) / (p - α)) ((β - s) / (β - p)) ≤ 0 := by
    by_cases hα : s ≤ α
    · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) h1.le)
    · have : β ≤ s := not_lt.1 fun h => hs ⟨not_le.1 hα, h⟩
      exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) h2.le)
  simp [pushHeight, max_eq_left this]

private theorem strictMono_pushHeight (hp : p ∈ Ioo α β) (hq : q ∈ Ioo α β) :
    StrictMono (pushHeight α β p q) := by
  have h1 := sub_pos.2 hp.1
  have h2 := sub_pos.2 hp.2
  intro s s' hs
  have hd : 0 < s' - s := sub_pos.2 hs
  set u : ℝ → ℝ := fun s => max 0 (min ((s - α) / (p - α)) ((β - s) / (β - p))) with hu
  have e1 : (s' - α) / (p - α) = (s - α) / (p - α) + (s' - s) / (p - α) := by ring
  have e2 : (β - s) / (β - p) = (β - s') / (β - p) + (s' - s) / (β - p) := by ring
  have d1 : 0 ≤ (s' - s) / (p - α) := by positivity
  have d2 : 0 ≤ (s' - s) / (β - p) := by positivity
  -- the slopes of the bump
  have hup : u s' - u s ≤ (s' - s) / (p - α) := by
    have : u s' ≤ u s + (s' - s) / (p - α) := by
      refine max_le (add_nonneg (le_max_left _ _) d1) ?_
      rw [hu]
      simp only
      rcases le_total ((s - α) / (p - α)) ((β - s) / (β - p)) with h | h
      · rw [min_eq_left h]
        exact (min_le_left _ _).trans (e1.le.trans (by gcongr; exact le_max_right _ _))
      · rw [min_eq_right h]
        refine (min_le_right _ _).trans ?_
        have := le_max_right 0 ((β - s) / (β - p))
        linarith
    linarith
  have hdown : u s - u s' ≤ (s' - s) / (β - p) := by
    have : u s ≤ u s' + (s' - s) / (β - p) := by
      refine max_le (add_nonneg (le_max_left _ _) d2) ?_
      rw [hu]
      simp only
      rcases le_total ((s' - α) / (p - α)) ((β - s') / (β - p)) with h | h
      · rw [min_eq_left h]
        refine (min_le_left _ _).trans ?_
        have := le_max_right 0 ((s' - α) / (p - α))
        linarith
      · rw [min_eq_right h]
        exact (min_le_right _ _).trans (e2.le.trans (by gcongr; exact le_max_right _ _))
    linarith
  show s + (q - p) * u s < s' + (q - p) * u s'
  rcases le_total p q with h | h
  · have h3 : (q - p) * ((s' - s) / (β - p)) < s' - s := by
      rw [mul_div_assoc', div_lt_iff₀ h2, mul_comm]
      exact mul_lt_mul_of_pos_left (by linarith [hq.2]) hd
    nlinarith [mul_le_mul_of_nonneg_left hdown (sub_nonneg.2 h)]
  · have h3 : (p - q) * ((s' - s) / (p - α)) < s' - s := by
      rw [mul_div_assoc', div_lt_iff₀ h1, mul_comm]
      exact mul_lt_mul_of_pos_left (by linarith [hq.1]) hd
    nlinarith [mul_le_mul_of_nonneg_left hup (sub_nonneg.2 h)]

private theorem continuous_pushHeight (α β p : ℝ) :
    Continuous fun a : ℝ × ℝ => pushHeight α β p a.1 a.2 := by
  unfold pushHeight
  fun_prop

private theorem surjective_pushHeight (hp : p ∈ Ioo α β) :
    Function.Surjective (pushHeight α β p q) := by
  refine ((continuous_pushHeight α β p).comp (continuous_const.prodMk continuous_id)).surjective
    (tendsto_id.congr' ?_) (tendsto_id.congr' ?_)
  · filter_upwards [eventually_ge_atTop β] with s hs
    exact (pushHeight_of_notMem hp fun h => (h.2.trans_le hs).false).symm
  · filter_upwards [eventually_le_atBot α] with s hs
    exact (pushHeight_of_notMem hp fun h => (h.1.trans_le hs).false).symm

end pushHeight

section pushMap

variable {B C : Type*} [TopologicalSpace B] [T2Space B] [TopologicalSpace C] [CompactSpace C]
  {c : C × ℝ → B} {α β p q : ℝ}

open Classical in
/-- The map of `B` that moves the heights of the bicollar `c`. -/
private noncomputable def pushMap (c : C × ℝ → B) (α β p q : ℝ) (b : B) : B :=
  if h : ∃ a, c a = b then c (h.choose.1, pushHeight α β p q h.choose.2) else b

omit [TopologicalSpace B] [T2Space B] [TopologicalSpace C] [CompactSpace C] in
private theorem pushMap_apply (hc : Function.Injective c) (a : C × ℝ) :
    pushMap c α β p q (c a) = c (a.1, pushHeight α β p q a.2) := by
  have h : ∃ a', c a' = c a := ⟨a, rfl⟩
  rw [pushMap, dif_pos h, hc h.choose_spec]

omit [TopologicalSpace B] [T2Space B] [TopologicalSpace C] [CompactSpace C] in
private theorem pushMap_of_notMem (hc : Function.Injective c) (hp : p ∈ Ioo α β) {b : B}
    (hb : b ∉ c '' (univ ×ˢ Icc α β)) : pushMap c α β p q b = b := by
  by_cases h : b ∈ range c
  · obtain ⟨a, rfl⟩ := h
    rw [pushMap_apply hc, pushHeight_of_notMem hp fun ha =>
      hb ⟨a, ⟨trivial, Ioo_subset_Icc_self ha⟩, rfl⟩]
  · exact dif_neg h

private theorem continuous_pushMap (hc : IsOpenEmbedding c) (hp : p ∈ Ioo α β) :
    Continuous fun x : ℝ × B => pushMap c α β p x.1 x.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨q, b⟩ => ?_
  by_cases h : b ∈ range c
  · obtain ⟨a, rfl⟩ := h
    refine ((IsOpenEmbedding.id.prodMap hc).continuousAt_iff (x := (q, a))).1 ?_
    have h1 : (fun x : ℝ × B => pushMap c α β p x.1 x.2) ∘ Prod.map id c =
        fun x => c (x.2.1, pushHeight α β p x.1 x.2.2) :=
      funext fun x => pushMap_apply hc.injective x.2
    rw [h1]
    exact (hc.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_pushHeight α β p).comp (continuous_fst.prodMk
        (continuous_snd.comp continuous_snd))))).continuousAt
  · have hK : IsClosed (c '' (univ ×ˢ Icc α β)) :=
      ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed
    refine continuousAt_snd.congr ?_
    filter_upwards [(hK.isOpen_compl.preimage (continuous_snd (X := ℝ))).mem_nhds
      (show b ∉ _ from fun hb => h (image_subset_range _ _ hb))] with x hx
    exact (pushMap_of_notMem hc.injective hp hx).symm

omit [TopologicalSpace B] [T2Space B] [TopologicalSpace C] [CompactSpace C] in
private theorem bijective_pushMap (hc : Function.Injective c) (hp : p ∈ Ioo α β)
    (hq : q ∈ Ioo α β) : Function.Bijective (pushMap c α β p q) := by
  have hr : ∀ {b}, b ∉ range c → pushMap c α β p q b = b := fun h => dif_neg h
  constructor
  · intro b b' h
    by_cases hb : b ∈ range c <;> by_cases hb' : b' ∈ range c
    · obtain ⟨a, rfl⟩ := hb
      obtain ⟨a', rfl⟩ := hb'
      rw [pushMap_apply hc, pushMap_apply hc] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc h)
      have h3 : a = a' := Prod.ext h1 ((strictMono_pushHeight hp hq).injective h2 : a.2 = a'.2)
      rw [h3]
    · obtain ⟨a, rfl⟩ := hb
      rw [pushMap_apply hc, hr hb'] at h
      exact absurd ⟨_, h⟩ hb'
    · obtain ⟨a, rfl⟩ := hb'
      rw [pushMap_apply hc, hr hb] at h
      exact absurd ⟨_, h.symm⟩ hb
    · rwa [hr hb, hr hb'] at h
  · intro b
    by_cases hb : b ∈ range c
    · obtain ⟨⟨x, s⟩, rfl⟩ := hb
      obtain ⟨s', rfl⟩ := surjective_pushHeight (q := q) hp s
      exact ⟨c (x, s'), pushMap_apply hc _⟩
    · exact ⟨b, hr hb⟩

end pushMap

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X] [CompactSpace X] {C : Type*}
  [TopologicalSpace C] [CompactSpace C] {c : C × ℝ → boundary n X} {α β p q : ℝ}

/-- **Pushing an edge along a bicollar.**  Two subsets of the boundary that agree off the part of
a bicollar between the heights `α` and `β`, and there are the parts below the heights `p` and `q`,
correspond to each other under a homeomorphism of the manifold. -/
theorem exists_homeomorph_push (hX : IsTopologicalManifold n X) (hc : IsOpenEmbedding c)
    (hp : p ∈ Ioo α β) (hq : q ∈ Ioo α β) {N N' : Set (boundary n X)}
    (hN : ∀ x, ∀ s ∈ Icc α β, c (x, s) ∈ N ↔ s < p)
    (hN' : ∀ x, ∀ s ∈ Icc α β, c (x, s) ∈ N' ↔ s < q)
    (hoff : ∀ b ∉ c '' (univ ×ˢ Icc α β), b ∈ N ↔ b ∈ N') :
    ∃ ψ : X ≃ₜ X, ψ '' (Subtype.val '' N) = Subtype.val '' N' := by
  have : T2Space X := hX.t2Space
  have : CompactSpace (boundary n X) := isCompact_iff_compactSpace.1
    (isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x).isCompact
  let r : I → ℝ := fun t => p + t * (q - p)
  have hr : ∀ t, r t ∈ Ioo α β := fun t => by
    have h := (convex_Ioo α β).add_smul_sub_mem hp hq t.2
    rwa [smul_eq_mul] at h
  have hrc : Continuous r := by fun_prop
  have hcont := continuous_pushMap hc hp
  let H : I → boundary n X ≃ₜ boundary n X := fun t =>
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (pushMap c α β p (r t)) (bijective_pushMap hc.injective hp (hr t)))
      (hcont.comp (continuous_const.prodMk continuous_id))
  have hH0 : ∀ y, H 0 y = y := fun y => by
    show pushMap c α β p (r 0) y = y
    have h0 : r 0 = p := by simp [r]
    by_cases hy : y ∈ range c
    · obtain ⟨a, rfl⟩ := hy
      rw [pushMap_apply hc.injective, h0]
      simp [pushHeight]
    · exact dif_neg hy
  have hH1 : ∀ y, H 1 y = pushMap c α β p q y := fun y => by
    show pushMap c α β p (r 1) y = _
    rw [show r 1 = q by simp [r]]
  obtain ⟨ψ, hψ, -⟩ := exists_homeomorph_of_boundary_isotopy hX H
    (hcont.comp ((hrc.comp continuous_fst).prodMk continuous_snd)) hH0 isOpen_univ
    (subset_univ _)
  have key : ∀ b, pushMap c α β p q b ∈ N' ↔ b ∈ N := by
    intro b
    by_cases hb : b ∈ c '' (univ ×ˢ Icc α β)
    · obtain ⟨⟨x, s⟩, ⟨-, hs⟩, rfl⟩ := hb
      have hmono := strictMono_pushHeight hp hq
      have hs' : pushHeight α β p q s ∈ Icc α β := by
        have h1 := hmono.monotone hs.1
        have h2 := hmono.monotone hs.2
        rw [pushHeight_of_notMem hp fun h => h.1.false] at h1
        rw [pushHeight_of_notMem (s := β) hp fun h => h.2.false] at h2
        exact ⟨h1, h2⟩
      rw [pushMap_apply hc.injective, hN' x _ hs', hN x s hs]
      nth_rw 2 [← pushHeight_self (q := q) hp]
      exact hmono.lt_iff_lt
    · rw [pushMap_of_notMem hc.injective hp hb, hoff b hb]
  refine ⟨ψ, Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨H 1 b, by rw [hH1]; exact (key b).2 hb, (hψ b).symm⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨b, rfl⟩ := (H 1).surjective b
    rw [hH1] at hb
    exact ⟨b, ⟨b, (key b).1 hb, rfl⟩, hψ b⟩

end StatementNotions.StateSurfaceGuts
