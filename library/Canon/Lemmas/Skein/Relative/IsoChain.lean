/-
An isotopy of relative framed links whose cores meet two closed sets at disjoint sets of times.
-/
import Canon.Lemmas.Skein.Relative.IsoNarrow
import Canon.Lemmas.Skein.TwoCores.Cut

/-!
# Cutting an isotopy of relative framed links along two closed sets

Let `c₁`, `c₂` be closed subsets of `W` which miss the framed points, and `(b u, a u)`,
`u ∈ [0, 1]`, an isotopy of bands of the region `N`.  Suppose that at every time the cores of
the bands miss `c₁` or miss `c₂`.  Then the times at which the cores meet `c₁` and the times at
which they meet `c₂` are disjoint closed sets, and the isotopy can be cut at times outside both
into pieces along which the cores miss `c₁`, or miss `c₂`.  Along such a piece one taper narrows
all the bands off the set which the cores miss (`Skein.exists_isTaper_forall_disjoint`).

So any two narrowings of the two ends of the isotopy which miss `c₁ ∪ c₂` are joined by a finite
chain of relative framed links in which consecutive links are joined by an isotopy of bands of
`N \ c₁` or by one of `N \ c₂`.  This is the relative form of
`Skein.FramedLink.reflTransGen_of_band_family`; no link has to be parametrised twice, since every
link of the chain is a narrowing of a link of the given isotopy.

## Main results

* `Skein.isClosed_setOf_not_disjoint_relCoreSet`: the times at which the cores meet a closed set
  form a closed set.
* `Skein.reflTransGen_narrowSet_of_core_disjoint`: the chain.
-/

open scoped Manifold ContDiff

open Set

namespace Skein

variable {W : Type*} [TopologicalSpace W]

/-- The times of `[0, 1]` at which the cores of a continuous family of maps of the strips and of
the rectangles meet a closed set form a closed set. -/
theorem isClosed_setOf_not_disjoint_relCoreSet {n m : ℕ} {b : ℝ → Fin n → ℝ × ℝ → W}
    {a : ℝ → Fin m → ℝ × ℝ → W} (hb : ∀ i, Continuous fun q : ℝ × ℝ × ℝ => b q.1 i q.2)
    (ha : ∀ j, ContinuousOn (fun q : ℝ × ℝ × ℝ => a q.1 j q.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)))
    (hper : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s t, b u i (s + 1, t) = b u i (s, t)) {K : Set W}
    (hK : IsClosed K) :
    IsClosed {u : ℝ | u ∈ Icc (0 : ℝ) 1 ∧ ¬Disjoint (relCoreSet (b u) (a u)) K} := by
  have hset : {u : ℝ | u ∈ Icc (0 : ℝ) 1 ∧ ¬Disjoint (relCoreSet (b u) (a u)) K} =
      (⋃ i, Prod.fst '' ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
        (fun q : ℝ × ℝ => b q.1 i (q.2, 0)) ⁻¹' K)) ∪
      ⋃ j, Prod.fst '' ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
        (fun q : ℝ × ℝ => a q.1 j (q.2, 0)) ⁻¹' K) := by
    ext u
    constructor
    · rintro ⟨hu, hnd⟩
      obtain ⟨x, hx, hxK⟩ := not_disjoint_iff.1 hnd
      rcases hx with ⟨i, s, rfl⟩ | ⟨j, s, hs0, hs1, rfl⟩
      · have hfr : b u i (Int.fract s, 0) = b u i (s, 0) := by
          have h := apply_add_int_of_periodic (f := b u i) (hper u hu i) (-⌊s⌋) s 0
          rw [← h, Int.fract]
          push_cast
          ring_nf
        refine Or.inl (mem_iUnion.2 ⟨i, (u, Int.fract s),
          ⟨⟨hu, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩, rfl⟩)
        change b u i (Int.fract s, 0) ∈ K
        rwa [hfr]
      · exact Or.inr (mem_iUnion.2 ⟨j, (u, s), ⟨⟨hu, hs0, hs1⟩, hxK⟩, rfl⟩)
    · rintro (h | h)
      · obtain ⟨i, ⟨u', s⟩, ⟨⟨hu, -⟩, hq⟩, rfl⟩ := mem_iUnion.1 h
        exact ⟨hu, not_disjoint_iff.2 ⟨_, Or.inl ⟨i, s, rfl⟩, hq⟩⟩
      · obtain ⟨j, ⟨u', s⟩, ⟨⟨hu, hs⟩, hq⟩, rfl⟩ := mem_iUnion.1 h
        exact ⟨hu, not_disjoint_iff.2 ⟨_, Or.inr ⟨j, s, hs.1, hs.2, rfl⟩, hq⟩⟩
  rw [hset]
  have hsq : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  refine (isClosed_iUnion_of_finite fun i => ?_).union (isClosed_iUnion_of_finite fun j => ?_)
  · have hcont : Continuous fun q : ℝ × ℝ => b q.1 i (q.2, 0) :=
      (hb i).comp (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1, (q.2, (0 : ℝ))))
    exact ((hsq.inter_right (hK.preimage hcont)).image continuous_fst).isClosed
  · have hcont : ContinuousOn (fun q : ℝ × ℝ => a q.1 j (q.2, 0))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      (ha j).comp (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1, (q.2, (0 : ℝ)))).continuousOn
        fun q hq => ⟨mem_univ _, hq.2, by norm_num, by norm_num⟩
    exact ((hsq.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed hsq.isClosed hK)
      inter_subset_left).image continuous_fst).isClosed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] {N : Set W}
  {k n m : ℕ} {ξ : Fin k → ℝ → W}

/-- **The chain.**  Let `c₁`, `c₂` be closed subsets of `W` which miss the framed points, and
`(b u, a u)`, `u ∈ [0, 1]`, an isotopy of bands of the region `N` such that at every time the
cores miss `c₁` or miss `c₂`.  Then any two narrowings of the links of the times `0` and `1`
which miss `c₁ ∪ c₂` are joined by a finite chain of subsets in which consecutive ones are joined
by an isotopy of bands of `N \ c₁` or by an isotopy of bands of `N \ c₂`. -/
theorem reflTransGen_narrowSet_of_core_disjoint {b : ℝ → Fin n → ℝ × ℝ → W}
    {a : ℝ → Fin m → ℝ × ℝ → W}
    (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => b q.1 i q.2)
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => a q.1 j q.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)))
    (hp : ∀ u ∈ Icc (0 : ℝ) 1, IsRelLinkParam I N ξ (b u) (a u)) {c₁ c₂ : Set W}
    (hc₁ : IsClosed c₁) (hc₂ : IsClosed c₂) (hξ₁ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∉ c₁)
    (hξ₂ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∉ c₂)
    (hdisj : ∀ u ∈ Icc (0 : ℝ) 1,
      Disjoint (relCoreSet (b u) (a u)) c₁ ∨ Disjoint (relCoreSet (b u) (a u)) c₂)
    {e₀ e₁ : ℝ} {w₀ w₁ : ℝ → ℝ} (ht₀ : IsTaper e₀ w₀) (ht₁ : IsTaper e₁ w₁)
    (hd₀ : Disjoint (narrowSet e₀ w₀ (b 0) (a 0)) (c₁ ∪ c₂))
    (hd₁ : Disjoint (narrowSet e₁ w₁ (b 1) (a 1)) (c₁ ∪ c₂)) :
    Relation.ReflTransGen (fun X Y : Set W =>
      Directed.RelBandIsotopic I (N \ c₁) ξ X Y ∨ Directed.RelBandIsotopic I (N \ c₂) ξ X Y)
      (narrowSet e₀ w₀ (b 0) (a 0)) (narrowSet e₁ w₁ (b 1) (a 1)) := by
  have hu0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hu1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hbc : ∀ i, Continuous fun q : ℝ × ℝ × ℝ => b q.1 i q.2 := fun i => (hb i).continuous
  have hac : ∀ j, ContinuousOn (fun q : ℝ × ℝ × ℝ => a q.1 j q.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)) := fun j => (ha j).continuousOn
  have hper : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s t, b u i (s + 1, t) = b u i (s, t) := fun u hu =>
    (hp u hu).1.2.1
  -- the ends of the rectangles are framed points
  have hend : ∀ c : Set W, (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∉ c) → ∀ u ∈ Icc (0 : ℝ) 1,
      ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, a u j (0, t) ∉ c ∧ a u j (1, t) ∉ c := by
    intro c hc u hu j t ht
    obtain ⟨i, i', hi⟩ := (hp u hu).2.2.2.2.2.2.2.1 j
    rw [(hi t ht).1, (hi t ht).2]
    exact ⟨hc i _ ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩, hc i' t ht⟩
  have hξ₁₂ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∉ c₁ ∪ c₂ := fun i t ht h =>
    h.elim (hξ₁ i t ht) (hξ₂ i t ht)
  -- the two sets of times
  set A₁ : Set ℝ := {u | u ∈ Icc (0 : ℝ) 1 ∧ ¬Disjoint (relCoreSet (b u) (a u)) c₁} with hA₁
  set A₂ : Set ℝ := {u | u ∈ Icc (0 : ℝ) 1 ∧ ¬Disjoint (relCoreSet (b u) (a u)) c₂} with hA₂
  have hA₁c : IsClosed A₁ := isClosed_setOf_not_disjoint_relCoreSet hbc hac hper hc₁
  have hA₂c : IsClosed A₂ := isClosed_setOf_not_disjoint_relCoreSet hbc hac hper hc₂
  have hd : Disjoint A₁ A₂ := by
    rw [disjoint_left]
    rintro u ⟨hu, h1⟩ ⟨-, h2⟩
    exact (hdisj u hu).elim h1 h2
  have hcore₁₂ : ∀ u ∈ Icc (0 : ℝ) 1, u ∉ A₁ ∪ A₂ →
      Disjoint (relCoreSet (b u) (a u)) (c₁ ∪ c₂) := by
    intro u hu huA
    refine Disjoint.union_right ?_ ?_
    · by_contra h
      exact huA (Or.inl ⟨hu, h⟩)
    · by_contra h
      exact huA (Or.inr ⟨hu, h⟩)
  have h0A : (0 : ℝ) ∉ A₁ ∪ A₂ := by
    have h := hd₀.mono_left (relCoreSet_subset_narrowSet ht₀)
    rintro (⟨-, h1⟩ | ⟨-, h1⟩)
    · exact h1 (h.mono_right subset_union_left)
    · exact h1 (h.mono_right subset_union_right)
  have h1A : (1 : ℝ) ∉ A₁ ∪ A₂ := by
    have h := hd₁.mono_left (relCoreSet_subset_narrowSet ht₁)
    rintro (⟨-, h1⟩ | ⟨-, h1⟩)
    · exact h1 (h.mono_right subset_union_left)
    · exact h1 (h.mono_right subset_union_right)
  -- one piece of the isotopy, along which the cores miss the closed set `c`
  have hpiece : ∀ c : Set W, IsClosed c → (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∉ c) →
      c ⊆ c₁ ∪ c₂ → ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x ∉ A₁ ∪ A₂ →
      (∀ u ∈ uIcc x y, Disjoint (relCoreSet (b u) (a u)) c) →
      ∀ (e : ℝ) (w : ℝ → ℝ), IsTaper e w → Disjoint (narrowSet e w (b y) (a y)) (c₁ ∪ c₂) →
      ∃ (e' : ℝ) (w' : ℝ → ℝ), IsTaper e' w' ∧
        Disjoint (narrowSet e' w' (b x) (a x)) (c₁ ∪ c₂) ∧
        ∃ Z : Set W, Directed.RelBandIsotopic I (N \ c) ξ (narrowSet e' w' (b x) (a x)) Z ∧
          Directed.RelBandIsotopic I (N \ c) ξ Z (narrowSet e w (b y) (a y)) := by
    intro c hc hξc hcsub x hx y hy hxA hcore e w ht hdy
    have hsub : uIcc x y ⊆ Icc (0 : ℝ) 1 := ordConnected_Icc.uIcc_subset hx hy
    obtain ⟨ε, wε, htε, hdε⟩ := exists_isTaper_forall_disjoint hbc hac
      (J := uIcc x y) isCompact_uIcc (fun u hu => hper u (hsub hu)) hc
      (fun u hu => hend c hξc u (hsub hu)) hcore
    obtain ⟨εx, wx, htx, hdx⟩ := exists_isTaper_forall_disjoint hbc hac
      (J := {x}) isCompact_singleton (fun u hu => hper u (by rw [mem_singleton_iff.1 hu]; exact hx))
      (hc₁.union hc₂)
      (fun u hu => hend _ hξ₁₂ u (by rw [mem_singleton_iff.1 hu]; exact hx))
      (fun u hu => by rw [mem_singleton_iff.1 hu]; exact hcore₁₂ x hx hxA)
    have hT : IsTaper (ε * εx) fun s => wε s * wx s := htε.mul htx
    have hsubε : ∀ u : ℝ, narrowSet (ε * εx) (fun s => wε s * wx s) (b u) (a u) ⊆
        narrowSet ε wε (b u) (a u) := fun u =>
      narrowSet_subset_narrowSet hT htε (mul_le_of_le_one_right htε.pos.le htx.le_one)
        fun s hs => mul_le_of_le_one_right (htε.width_pos s hs).le (htx.width_le_one s hs)
    have hsubx : ∀ u : ℝ, narrowSet (ε * εx) (fun s => wε s * wx s) (b u) (a u) ⊆
        narrowSet εx wx (b u) (a u) := fun u =>
      narrowSet_subset_narrowSet hT htx (mul_le_of_le_one_left htx.pos.le htε.le_one)
        fun s hs => mul_le_of_le_one_left (htx.width_pos s hs).le (htε.width_le_one s hs)
    refine ⟨ε * εx, fun s => wε s * wx s, hT, (hdx x rfl).mono_left (hsubx x),
      narrowSet (ε * εx) (fun s => wε s * wx s) (b y) (a y), ?_, ?_⟩
    · exact relBandIsotopic_narrowSet_of_time hb ha (t₀ := x) (t₁ := y)
        (fun u hu => hp u (hsub hu)) hT hc fun u hu => (hdε u hu).mono_left (hsubε u)
    · exact (hp y hy).relBandIsotopic_narrowSet hT ht hc
        ((hdε y right_mem_uIcc).mono_left (hsubε y)) (hdy.mono_right hcsub)
  -- the induction along the times
  have key := induction_Icc_of_disjoint_isClosed hA₁c hA₂c hd
    (P := fun t => ∀ (e : ℝ) (w : ℝ → ℝ), IsTaper e w →
      Disjoint (narrowSet e w (b t) (a t)) (c₁ ∪ c₂) →
      Relation.ReflTransGen (fun X Y : Set W =>
        Directed.RelBandIsotopic I (N \ c₁) ξ X Y ∨ Directed.RelBandIsotopic I (N \ c₂) ξ X Y)
        (narrowSet e₀ w₀ (b 0) (a 0)) (narrowSet e w (b t) (a t))) ?_ h0A h1A ?_
  · exact key e₁ w₁ ht₁ hd₁
  · intro x hx y hy hxA _ hdis hPx e w ht hdy
    have hsub : uIcc x y ⊆ Icc (0 : ℝ) 1 := ordConnected_Icc.uIcc_subset hx hy
    rcases hdis with hdis | hdis
    · obtain ⟨e', w', ht', hd', Z, hZ1, hZ2⟩ := hpiece c₁ hc₁ hξ₁ subset_union_left x hx y hy hxA
        (fun u hu => by
          by_contra h
          exact disjoint_left.1 hdis hu ⟨hsub hu, h⟩) e w ht hdy
      exact ((hPx e' w' ht' hd').tail (Or.inl hZ1)).tail (Or.inl hZ2)
    · obtain ⟨e', w', ht', hd', Z, hZ1, hZ2⟩ := hpiece c₂ hc₂ hξ₂ subset_union_right x hx y hy hxA
        (fun u hu => by
          by_contra h
          exact disjoint_left.1 hdis hu ⟨hsub hu, h⟩) e w ht hdy
      exact ((hPx e' w' ht' hd').tail (Or.inr hZ1)).tail (Or.inr hZ2)
  · intro e w ht hd'
    exact Relation.ReflTransGen.single (Or.inl ((hp 0 hu0).relBandIsotopic_narrowSet ht₀ ht hc₁
      (hd₀.mono_right subset_union_left) (hd'.mono_right subset_union_left)))

end Skein
