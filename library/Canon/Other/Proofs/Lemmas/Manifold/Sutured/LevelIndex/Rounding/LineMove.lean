import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Rounding.Bend
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Separation.Hausdorff

/-!
# Moves along the lines of a band

A family of increasing bijections of the lines of a band, each the identity beyond the middle half
of the band, is a family of homeomorphisms of the space, and so is the family of bends that take
one continuous section of the band to another.

## Main results

* `Canon.Sutured.exists_lineMove`, `Canon.Sutured.exists_bendMove`
* `Canon.Sutured.continuous_of_isClosed_graph`: a function into a compact space with closed graph.
-/

noncomputable section

open Set Function Topology Filter

namespace Canon.Sutured

/-- A function into a compact set that has a closed graph is continuous. -/
theorem continuous_of_isClosed_graph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {K : Set Y} (hK : IsCompact K) (hf : ∀ x, f x ∈ K) {G : Set (X × Y)}
    (hG : IsClosed G) (hmem : ∀ x, (x, f x) ∈ G) (huniq : ∀ x, ∀ y ∈ K, (x, y) ∈ G → y = f x) :
    Continuous f := by
  refine continuous_iff_continuousAt.2 fun x =>
    hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hf) fun y hy hcl => ?_
  refine huniq x y hy ?_
  rw [← hG.closure_eq, mem_closure_iff_nhds_basis' ((basis_sets _).prod_nhds (basis_sets _))]
  rintro ⟨U, V⟩ ⟨hU, hV⟩
  obtain ⟨x', hx', hx'U⟩ := ((hcl.frequently hV).and_eventually hU).exists
  exact ⟨(x', f x'), ⟨hx'U, hx'⟩, hmem x'⟩

section Line

variable {A X : Type*} [TopologicalSpace A] [CompactSpace A] [TopologicalSpace X] [T2Space X]

open scoped Classical in
/-- A move of the lines that fixes them beyond the middle half extends to the space. -/
theorem exists_lineMove {e : A × Ioo (-1 : ℝ) 1 → X} (he : IsOpenEmbedding e)
    {G : ℝ → A → ℝ → ℝ} (hG : Continuous fun v : ℝ × A × ℝ => G v.1 v.2.1 v.2.2)
    (hfix : ∀ τ a s, 1 / 2 ≤ |s| → G τ a s = s) (hmono : ∀ τ a, StrictMono (G τ a)) :
    ∃ θ : ℝ × X → X, Continuous θ ∧ (∀ τ, Bijective fun x => θ (τ, x)) ∧
      (∀ τ a (s s' : Ioo (-1 : ℝ) 1), G τ a s = s' → θ (τ, e (a, s)) = e (a, s')) ∧
      ∀ τ x, (∀ a (s : Ioo (-1 : ℝ) 1), e (a, s) = x → G τ a s = s) → θ (τ, x) = x := by
  have h1 : ∀ τ a, G τ a 1 = 1 := fun τ a => hfix τ a 1 (by norm_num)
  have h0 : ∀ τ a, G τ a (-1) = -1 := fun τ a => hfix τ a (-1) (by norm_num)
  have hI : ∀ τ a (s : Ioo (-1 : ℝ) 1), G τ a s ∈ Ioo (-1 : ℝ) 1 := fun τ a s =>
    ⟨(h0 τ a).symm.trans_lt (hmono τ a s.2.1), (hmono τ a s.2.2).trans_eq (h1 τ a)⟩
  let K : Set X := e '' (univ ×ˢ {s : Ioo (-1 : ℝ) 1 | |s.1| ≤ 1 / 2})
  have hK : IsCompact K := by
    refine (isCompact_univ.prod ?_).image he.continuous
    refine IsEmbedding.subtypeVal.isCompact_iff.2
      ((isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2)).of_isClosed_subset ?_ ?_)
    · have : Subtype.val '' {s : Ioo (-1 : ℝ) 1 | |s.1| ≤ 1 / 2} = {s : ℝ | |s| ≤ 1 / 2} := by
        ext s
        refine ⟨fun ⟨u, hu, h⟩ => h ▸ hu, fun hs => ?_⟩
        obtain ⟨h2, h3⟩ := abs_le.1 (show |s| ≤ 1 / 2 from hs)
        exact ⟨⟨s, by linarith, by linarith⟩, hs, rfl⟩
      rw [this]
      exact isClosed_le continuous_abs continuous_const
    · rintro _ ⟨u, hu, rfl⟩
      exact abs_le.1 (show |u.1| ≤ 1 / 2 from hu)
  let move : ℝ → A × Ioo (-1 : ℝ) 1 → X := fun τ p => e (p.1, ⟨G τ p.1 p.2, hI τ p.1 p.2⟩)
  let θ : ℝ × X → X := fun v =>
    if h : ∃ p, e p = v.2 then move v.1 h.choose else v.2
  have hθe : ∀ τ p, θ (τ, e p) = move τ p := fun τ p => by
    have h : ∃ q, e q = e p := ⟨p, rfl⟩
    simp only [θ, dif_pos h, he.injective h.choose_spec]
  have hout : ∀ τ x, x ∉ K → θ (τ, x) = x := fun τ x hx => by
    by_cases h : ∃ p, e p = x
    · obtain ⟨⟨a, s⟩, rfl⟩ := h
      rw [hθe]
      refine congrArg e (Prod.ext rfl (Subtype.ext (hfix τ a s ?_)))
      by_contra hcon
      exact hx ⟨(a, s), ⟨mem_univ a, (not_le.1 hcon).le⟩, rfl⟩
    · simp only [θ, dif_neg h]
  have hc : Continuous θ := by
    refine continuousOn_univ.1 (ContinuousOn.mono ?_
      (fun v _ => (em (v.2 ∈ range e)).imp id fun h => fun hm =>
        h (image_subset_range e _ hm) : univ ⊆ {v : ℝ × X | v.2 ∈ range e} ∪ {v | v.2 ∉ K}))
    refine ContinuousOn.union_of_isOpen ?_ ?_ (he.isOpen_range.preimage continuous_snd)
      (hK.isClosed.isOpen_compl.preimage continuous_snd)
    · have hmove : Continuous fun v : ℝ × A × Ioo (-1 : ℝ) 1 => move v.1 v.2 :=
        he.continuous.comp (continuous_snd.fst.prodMk
          ((hG.comp (continuous_fst.prodMk (continuous_snd.fst.prodMk
            (continuous_subtype_val.comp continuous_snd.snd)))).subtype_mk _))
      intro v ⟨p, hp⟩
      obtain ⟨τ, x⟩ := v
      obtain rfl : e p = x := hp
      refine ContinuousAt.continuousWithinAt ?_
      have hE : IsOpenEmbedding (Prod.map id e : ℝ × A × Ioo (-1 : ℝ) 1 → ℝ × X) :=
        IsOpenEmbedding.id.prodMap he
      refine (hE.continuousAt_iff (x := (τ, p))).1 ?_
      exact (hmove.congr fun w => (hθe w.1 w.2).symm).continuousAt
    · exact continuous_snd.continuousOn.congr fun v hv => hout v.1 v.2 hv
  refine ⟨θ, hc, fun τ => ⟨?_, ?_⟩, fun τ a s s' h => ?_, fun τ x hx => ?_⟩
  · intro x y hxy
    simp only at hxy
    by_cases hx : ∃ p, e p = x <;> by_cases hy : ∃ p, e p = y
    · obtain ⟨⟨a, s⟩, rfl⟩ := hx
      obtain ⟨⟨b, t⟩, rfl⟩ := hy
      rw [hθe, hθe] at hxy
      obtain ⟨rfl, h⟩ := Prod.ext_iff.1 (he.injective hxy)
      exact congrArg e (Prod.ext rfl (Subtype.ext ((hmono τ a).injective
        (congrArg Subtype.val h))))
    · obtain ⟨p, rfl⟩ := hx
      rw [hθe, show θ (τ, y) = y by simp only [θ, dif_neg hy]] at hxy
      exact absurd ⟨_, hxy⟩ hy
    · obtain ⟨p, rfl⟩ := hy
      rw [hθe, show θ (τ, x) = x by simp only [θ, dif_neg hx]] at hxy
      exact absurd ⟨_, hxy.symm⟩ hx
    · simpa only [θ, dif_neg hx, dif_neg hy] using hxy
  · intro y
    by_cases hy : ∃ p, e p = y
    · obtain ⟨⟨a, t⟩, rfl⟩ := hy
      have hcont : Continuous (G τ a) :=
        hG.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      obtain ⟨s, hs, hst⟩ := intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 1)
        hcont.continuousOn (show (t : ℝ) ∈ Ioo (G τ a (-1)) (G τ a 1) by
          rw [h0, h1]; exact t.2)
      exact ⟨e (a, ⟨s, hs⟩), (hθe τ _).trans (congrArg e (Prod.ext rfl (Subtype.ext hst)))⟩
    · exact ⟨y, by simp only [θ, dif_neg hy]⟩
  · exact (hθe τ (a, s)).trans (congrArg e (Prod.ext rfl (Subtype.ext h)))
  · by_cases h : ∃ p, e p = x
    · obtain ⟨⟨a, s⟩, rfl⟩ := h
      exact (hθe τ _).trans (congrArg e (Prod.ext rfl (Subtype.ext (hx a s rfl))))
    · simp only [θ, dif_neg h]

variable {lo hi : ℝ}

/-- The part `u` of the way from `q` back to `p`. -/
theorem lerp_mem_Ioo {p q : ℝ} (hp : p ∈ Ioo lo hi) (hq : q ∈ Ioo lo hi) (u : Icc (0 : ℝ) 1) :
    q + u.1 * (p - q) ∈ Ioo lo hi := by
  obtain ⟨hu0, hu1⟩ := u.2
  obtain ⟨h1, h2⟩ := hp
  obtain ⟨h3, h4⟩ := hq
  constructor
  · rcases le_total p q with h | h
    · nlinarith [mul_le_mul_of_nonneg_right hu1 (sub_nonneg.2 h)]
    · nlinarith [mul_nonneg hu0 (sub_nonneg.2 h)]
  · rcases le_total p q with h | h
    · nlinarith [mul_nonneg hu0 (sub_nonneg.2 h)]
    · nlinarith [mul_le_mul_of_nonneg_right hu1 (sub_nonneg.2 h)]

/-- Bends that take the section `p` of a band to the section `q` at time `0` and are the identity
at time `1`. -/
theorem exists_bendMove {e : A × Ioo (-1 : ℝ) 1 → X} (he : IsOpenEmbedding e)
    (hlo : -(1 / 2) ≤ lo) (hhi : hi ≤ 1 / 2) {p q : A → ℝ} (hp : Continuous p) (hq : Continuous q)
    (hpI : ∀ a, p a ∈ Ioo lo hi) (hqI : ∀ a, q a ∈ Ioo lo hi) :
    ∃ θ : ℝ × X → X, Continuous θ ∧ (∀ τ, Bijective fun x => θ (τ, x)) ∧
      (∀ x, θ (1, x) = x) ∧
      (∀ τ x, x ∉ range e → θ (τ, x) = x) ∧
      ∀ τ a (s : Ioo (-1 : ℝ) 1), ∃ s' : Ioo (-1 : ℝ) 1, θ (τ, e (a, s)) = e (a, s') ∧
        (s'.1 ∈ Ioo lo hi ↔ s.1 ∈ Ioo lo hi) ∧ (s.1 ∉ Ioo lo hi → s' = s) ∧
        (p a = q a → s' = s) ∧ (τ = 0 → s'.1 = bend lo hi (p a) (q a) s) := by
  let u : ℝ → Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one
  let G : ℝ → A → ℝ → ℝ := fun τ a s => bend lo hi (p a) (q a + (u τ).1 * (p a - q a)) s
  have hqτ : ∀ τ a, q a + (u τ).1 * (p a - q a) ∈ Ioo lo hi := fun τ a =>
    lerp_mem_Ioo (hpI a) (hqI a) _
  have hG : Continuous fun v : ℝ × A × ℝ => G v.1 v.2.1 v.2.2 := by
    refine continuousOn_bend.comp_continuous
      ((hp.comp continuous_snd.fst).prodMk (Continuous.prodMk ?_ continuous_snd.snd))
      fun v => ⟨hpI _, mem_univ _⟩
    exact (hq.comp continuous_snd.fst).add
      ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).mul
        ((hp.comp continuous_snd.fst).sub (hq.comp continuous_snd.fst)))
  have hfix : ∀ τ a s, s ∉ Ioo lo hi → G τ a s = s := fun τ a s hs => by
    rcases le_or_gt s lo with h | h
    · exact bend_of_le_left (hpI a) h
    · exact bend_of_right_le (hpI a) (not_lt.1 fun h' => hs ⟨h, h'⟩)
  obtain ⟨θ, hc, hb, hmove, hid⟩ := exists_lineMove he hG
    (fun τ a s hs => hfix τ a s fun h => by
      rcases le_abs'.1 hs with h' | h' <;> linarith [h.1, h.2])
    fun τ a => bend_strictMono (hpI a) (hqτ τ a)
  refine ⟨θ, hc, hb, fun x => hid 1 x fun a s _ => ?_,
    fun τ x hx => hid τ x fun a s h => absurd ⟨_, h⟩ hx, fun τ a s => ?_⟩
  · simp only [G, u, projIcc_right]
    rw [show q a + 1 * (p a - q a) = p a by ring, bend_self]
  have hI : G τ a s ∈ Ioo (-1 : ℝ) 1 := by
    by_cases hs : s.1 ∈ Ioo lo hi
    · obtain ⟨h1, h2⟩ := bend_mem_Ioo (q := q a + (u τ).1 * (p a - q a)) (hpI a) (hqτ τ a) hs
      exact ⟨by linarith, by linarith⟩
    · rw [hfix τ a s hs]
      exact s.2
  refine ⟨⟨_, hI⟩, hmove τ a s ⟨_, hI⟩ rfl, ⟨fun h => ?_, bend_mem_Ioo (hpI a) (hqτ τ a)⟩,
    fun hs => Subtype.ext (hfix τ a s hs),
    fun heq => Subtype.ext (show bend _ _ _ _ _ = _ by rw [heq, sub_self, mul_zero, add_zero,
      bend_self]), fun hτ => ?_⟩
  · by_contra hs
    exact hs (hfix τ a s hs ▸ h)
  · subst hτ
    simp only [G, u, projIcc_left]
    rw [show q a + 0 * (p a - q a) = q a by ring]

end Line

end Canon.Sutured

end
