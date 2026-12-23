/-
The sheets of a map to the strip at its two ends.
-/
import Canon.Lemmas.RiemannSurface.StripCover

/-!
# Sheets at the ends of a map to the strip

Far up, a map of a compact surface to the strip consists of one sheet at each puncture of the upper
end, and this sheet converges to the puncture; likewise far down.  So there are continuous inverse
maps of the half strips, one for each puncture, which between them take all points of that height.

## Main results

* `StripCover.IsStripMap.exists_lifts_top`, `StripCover.IsStripMap.exists_lifts_bot`: the sheets.
-/

noncomputable section

open Complex Set Filter Topology Function
open scoped Manifold

namespace StripCover

/-- An inverse of a continuous injective map of a compact set is continuous. -/
theorem continuousOn_of_rightInvOn {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [T2Space β] {f : α → β} {g : β → α} {K : Set α} {B : Set β} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hinj : InjOn f K) (hg : ∀ w ∈ B, g w ∈ K ∧ f (g w) = w) :
    ContinuousOn g B := by
  refine continuousOn_iff_isClosed.2 fun C hC => ⟨f '' (K ∩ C),
    ((hK.inter_right hC).image_of_continuousOn (hf.mono inter_subset_left)).isClosed, ?_⟩
  ext w
  refine ⟨fun ⟨h, hw⟩ => ⟨⟨g w, ⟨(hg w hw).1, h⟩, (hg w hw).2⟩, hw⟩,
    fun ⟨⟨r, hr, hrw⟩, hw⟩ => ⟨?_, hw⟩⟩
  have h := hinj hr.1 (hg w hw).1 (hrw.trans (hg w hw).2.symm)
  rw [mem_preimage, ← h]
  exact hr.2

/-- The part of the closed strip of heights, multiplied by `ε`, at least `R`. -/
def endStrip (ε R : ℝ) : Set ℂ := {w | w.re ∈ Icc (0 : ℝ) 1 ∧ R ≤ ε * w.im}

namespace IsStripMap

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X] {v : X → ℂ} {P Q : Set X}
  (hv : IsStripMap v P Q) {ε : ℝ} {A : Set X}
include hv

/-- If every point of large height is near one of finitely many points, at each of which the map is
injective and onto the points of large height, then there are sheets there. -/
theorem exists_lifts
    (hloc : ∀ q ∈ A, ∀ N ∈ 𝓝 q, ∃ U ⊆ N, IsOpen U ∧ q ∈ U ∧ InjOn v (U \ {q}) ∧
      ∃ R : ℝ, ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → R < ε * w.im →
        ∃ p ∈ U \ {q}, p ∉ P ∪ Q ∧ v p = w)
    (hesc : ∀ O : Set X, IsOpen O → A ⊆ O →
      ∃ R : ℝ, ∀ r ∉ P ∪ Q, R ≤ ε * (v r).im → r ∈ O)
    (hA : A.Finite) (hAP : A ⊆ P ∪ Q) :
    ∃ (R : ℝ) (N : A → Set X) (σ : A → ℂ → X),
      (∀ a, IsOpen (N a) ∧ (a : X) ∈ N a) ∧ Pairwise (Disjoint on N) ∧
      (∀ a, ContinuousOn (σ a) (endStrip ε R)) ∧
      (∀ a, ∀ w ∈ endStrip ε R, σ a w ∉ P ∪ Q ∧ σ a w ∈ N a ∧ v (σ a w) = w) ∧
      (∀ r ∉ P ∪ Q, R ≤ ε * (v r).im → ∃ a, σ a (v r) = r) ∧
      ∀ a : A, ∀ O ∈ 𝓝 (a : X), ∃ R', ∀ w ∈ endStrip ε R, R' ≤ ε * w.im → σ a w ∈ O := by
  classical
  have := hA.to_subtype
  obtain ⟨W, hW, hWd⟩ := hA.t2_separation
  choose U hU hUo hqU hinj S hS using fun a : A => hloc a a.2 (W a)
    ((hW a).2.mem_nhds (hW a).1)
  have hd : Pairwise (Disjoint on U) := fun a b hab =>
    (hWd a.2 b.2 fun h => hab (Subtype.ext h)).mono (hU a) (hU b)
  obtain ⟨R₀, hR₀⟩ := hesc (⋃ a, U a) (isOpen_iUnion hUo)
    fun q hq => mem_iUnion.2 ⟨⟨q, hq⟩, hqU _⟩
  obtain ⟨R₁, hR₁⟩ := (Set.finite_range S).bddAbove
  set R := max R₀ (R₁ + 1)
  have hex : ∀ a, ∀ w ∈ endStrip ε R, ∃ p ∈ U a \ {(a : X)}, p ∉ P ∪ Q ∧ v p = w := fun a w hw =>
    hS a w hw.1 (by linarith [hR₁ (mem_range_self a), (le_max_right R₀ (R₁ + 1)).trans hw.2])
  let σ : A → ℂ → X := fun a w => if h : w ∈ endStrip ε R then (hex a w h).choose else (a : X)
  have hσ : ∀ a, ∀ w ∈ endStrip ε R,
      σ a w ∈ U a \ {(a : X)} ∧ σ a w ∉ P ∪ Q ∧ v (σ a w) = w := fun a w hw => by
    simp only [σ, dif_pos hw]
    exact ⟨(hex a w hw).choose_spec.1, (hex a w hw).choose_spec.2⟩
  -- a point of large height in one of the neighbourhoods is on the sheet there
  have huniq : ∀ a, ∀ r ∈ U a, r ∉ P ∪ Q → R ≤ ε * (v r).im → σ a (v r) = r :=
    fun a r hr hrP hrR => by
      obtain ⟨h1, -, h3⟩ := hσ a (v r) ⟨hv.strip r hrP, hrR⟩
      exact hinj a h1 ⟨hr, fun h => hrP (hAP (h ▸ a.2))⟩ h3
  refine ⟨R, U, σ, fun a => ⟨hUo a, hqU a⟩, hd, fun a w₀ hw₀ => ?_,
    fun a w hw => ⟨(hσ a w hw).2.1, (hσ a w hw).1.1, (hσ a w hw).2.2⟩,
    fun r hr hrR => ?_, fun a O hO => ?_⟩
  · -- continuity, on bounded pieces
    set M := |w₀.im| + 1
    set K := {r | r ∈ U a ∧ r ∉ P ∪ Q ∧ R ≤ ε * (v r).im ∧ |(v r).im| ≤ M}
    have hK : IsCompact K := by
      refine IsClosed.isCompact ?_
      set B := {r | r ∉ P ∪ Q ∧
        v r ∈ {w : ℂ | w.re ∈ Icc (0 : ℝ) 1 ∧ R ≤ ε * w.im ∧ |w.im| ≤ M}}
      have hbox : IsCompact {w : ℂ | w.re ∈ Icc (0 : ℝ) 1 ∧ R ≤ ε * w.im ∧ |w.im| ≤ M} := by
        refine (isCompact_Icc.reProdIm (isCompact_Icc (a := -M) (b := M))).of_isClosed_subset
          ((isClosed_Icc.preimage continuous_re).inter ((isClosed_le continuous_const
            (continuous_const.mul continuous_im)).inter (isClosed_le continuous_im.abs
              continuous_const))) fun w hw => ⟨hw.1, abs_le.1 hw.2.2⟩
      have hB : IsClosed B := by
        have hd : ContinuousOn toDisc {w : ℂ | w.re ∈ Icc (0 : ℝ) 1} := fun w hw =>
          (ContinuousAt.div (f := fun z => exp (I * Real.pi * z) - I) (g := fun z => exp (I * Real.pi * z) + I)
            (by fun_prop) (by fun_prop) (exp_add_I_ne_zero hw)).continuousWithinAt
        convert (hbox.image_of_continuousOn (hd.mono fun w hw => hw.1)).isClosed.preimage
          hv.continuous_completion using 1
        ext r
        refine ⟨fun h => ⟨v r, h.2, (completion_of_notMem h.1).symm⟩, fun ⟨w, hw, hwr⟩ => ?_⟩
        obtain ⟨h1, h2⟩ := (hv.completion_fibre hw.1).subset hwr.symm
        exact ⟨h1, h2 ▸ hw⟩
      have hKB : K = B \ ⋃ b ∈ ({a}ᶜ : Set A), U b := by
        ext r
        simp only [K, B, Set.mem_sdiff, mem_ofPred_eq, mem_compl_iff, mem_singleton_iff]
        refine ⟨fun h => ⟨⟨h.2.1, hv.strip r h.2.1, h.2.2.1, h.2.2.2⟩,
          fun hu => ?_⟩, fun ⟨⟨h1, _, h2, h3⟩, h4⟩ => ?_⟩
        · obtain ⟨b, hb, hrb⟩ := mem_iUnion₂.1 hu
          exact disjoint_left.1 (hd (Ne.symm hb)) h.1 hrb
        obtain ⟨b, hb⟩ := mem_iUnion.1 (hR₀ r h1 ((le_max_left _ _).trans h2))
        rcases eq_or_ne b a with rfl | hne
        · exact ⟨hb, h1, h2, h3⟩
        · exact absurd (mem_iUnion₂.2 ⟨b, hne, hb⟩) h4
      rw [hKB]
      exact hB.sdiff (isOpen_biUnion fun b _ => hUo b)
    have hc := continuousOn_of_rightInvOn (f := v) (g := σ a) (K := K)
      (B := endStrip ε R ∩ {w | |w.im| ≤ M}) hK
      (hv.continuousOn.mono fun r hr => hr.2.1)
      ((hinj a).mono (show K ⊆ U a \ {(a : X)} from fun r hr =>
        ⟨hr.1, fun h => hr.2.1 (hAP ((mem_singleton_iff.1 h).symm ▸ a.2))⟩))
      fun w hw => by
        obtain ⟨h1, h2, h3⟩ := hσ a w hw.1
        refine ⟨⟨h1.1, h2, ?_, ?_⟩, h3⟩ <;> rw [h3]
        exacts [hw.1.2, hw.2]
    refine (hc w₀ ⟨hw₀, by simp [M]⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds ?_))
    exact (continuous_im.abs.continuousAt.eventually_lt continuousAt_const
      (lt_add_one |w₀.im|)).mono fun w hw => le_of_lt hw
  · obtain ⟨a, ha⟩ := mem_iUnion.1 (hR₀ r hr ((le_max_left _ _).trans hrR))
    exact ⟨a, huniq a r ha hr hrR⟩
  · obtain ⟨O', hO'O, hO'o, haO'⟩ := mem_nhds_iff.1 hO
    obtain ⟨R', hR'⟩ := hesc ((O' ∩ U a) ∪ ⋃ b ∈ ({a}ᶜ : Set A), U b)
      ((hO'o.inter (hUo a)).union (isOpen_biUnion fun b _ => hUo b)) fun q hq => by
        rcases eq_or_ne (⟨q, hq⟩ : A) a with rfl | hne
        · exact .inl ⟨haO', hqU _⟩
        · exact .inr (mem_biUnion (x := ⟨q, hq⟩) hne (hqU _))
    refine ⟨R', fun w hw hwR => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hσ a w hw
    rcases hR' _ h2 (by rw [h3]; exact hwR) with h | h
    · exact hO'O h.1
    · obtain ⟨b, hb, hb'⟩ := mem_iUnion₂.1 h
      exact (disjoint_left.1 (hd hb) hb' h1.1).elim

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X]
  [CompactSpace X] hv in
/-- Near one end the completion is near the point of the disc of that end. -/
theorem exists_forall_completion_mem {c : ℂ} {l : Filter ℝ}
    (hl : Tendsto toDisc (comap Complex.im l) (𝓝 c)) {W : Set ℂ} (hW : W ∈ 𝓝 c) :
    ∃ s ∈ l, ∀ r ∉ P ∪ Q, (v r).im ∈ s → completion v P Q r ∈ W := by
  obtain ⟨s, hs, hs'⟩ := mem_comap.1 (hl hW)
  exact ⟨s, hs, fun r hr h => by rw [completion_of_notMem hr]; exact hs' h⟩

/-- **The sheets at the upper end.** -/
theorem exists_lifts_top :
    ∃ (R : ℝ) (N : Q → Set X) (σ : Q → ℂ → X),
      (∀ a, IsOpen (N a) ∧ (a : X) ∈ N a) ∧ Pairwise (Disjoint on N) ∧
      (∀ a, ContinuousOn (σ a) (endStrip 1 R)) ∧
      (∀ a, ∀ w ∈ endStrip 1 R, σ a w ∉ P ∪ Q ∧ σ a w ∈ N a ∧ v (σ a w) = w) ∧
      (∀ r ∉ P ∪ Q, R ≤ 1 * (v r).im → ∃ a, σ a (v r) = r) ∧
      ∀ a : Q, ∀ O ∈ 𝓝 (a : X), ∃ R', ∀ w ∈ endStrip 1 R, R' ≤ 1 * w.im → σ a w ∈ O := by
  refine hv.exists_lifts (fun q hq N hN => ?_) (fun O hO hQ => ?_)
    (hv.finite.subset subset_union_right) subset_union_right
  · obtain ⟨U, h1, h2, h3, h4, R, hR⟩ := hv.exists_injOn_top hq hN
    exact ⟨U, h1, h2, h3, h4, R, fun w hw h => hR w hw (by simpa using h)⟩
  · have hK : IsClosed (completion v P Q '' Oᶜ) :=
      (hO.isClosed_compl.isCompact.image hv.continuous_completion).isClosed
    obtain ⟨s, hs, hs'⟩ := exists_forall_completion_mem
      (tendsto_toDisc_atTop (v := id) (l := comap Complex.im atTop) tendsto_comap)
      (hK.isOpen_compl.mem_nhds fun ⟨r, hr, he⟩ => hr (hQ (hv.completion_eq_neg_one_iff.1 he)))
    obtain ⟨R, hR⟩ := mem_atTop_sets.1 hs
    exact ⟨R, fun r hr h => by_contra fun hrO =>
      hs' r hr (hR _ (by simpa using h)) ⟨r, hrO, rfl⟩⟩

/-- **The sheets at the lower end.** -/
theorem exists_lifts_bot :
    ∃ (R : ℝ) (N : P → Set X) (σ : P → ℂ → X),
      (∀ a, IsOpen (N a) ∧ (a : X) ∈ N a) ∧ Pairwise (Disjoint on N) ∧
      (∀ a, ContinuousOn (σ a) (endStrip (-1) R)) ∧
      (∀ a, ∀ w ∈ endStrip (-1) R, σ a w ∉ P ∪ Q ∧ σ a w ∈ N a ∧ v (σ a w) = w) ∧
      (∀ r ∉ P ∪ Q, R ≤ (-1) * (v r).im → ∃ a, σ a (v r) = r) ∧
      ∀ a : P, ∀ O ∈ 𝓝 (a : X), ∃ R', ∀ w ∈ endStrip (-1) R, R' ≤ (-1) * w.im → σ a w ∈ O := by
  refine hv.exists_lifts (fun q hq N hN => ?_) (fun O hO hP => ?_)
    (hv.finite.subset subset_union_left) subset_union_left
  · obtain ⟨U, h1, h2, h3, h4, R, hR⟩ := hv.exists_injOn_bot hq hN
    exact ⟨U, h1, h2, h3, h4, -R, fun w hw h => hR w hw (by linarith)⟩
  · have hK : IsClosed (completion v P Q '' Oᶜ) :=
      (hO.isClosed_compl.isCompact.image hv.continuous_completion).isClosed
    obtain ⟨s, hs, hs'⟩ := exists_forall_completion_mem
      (tendsto_toDisc_atBot (v := id) (l := comap Complex.im atBot) tendsto_comap)
      (hK.isOpen_compl.mem_nhds fun ⟨r, hr, he⟩ => hr (hP (hv.completion_eq_one_iff.1 he)))
    obtain ⟨R, hR⟩ := mem_atBot_sets.1 hs
    exact ⟨-R, fun r hr h => by_contra fun hrO =>
      hs' r hr (hR _ (by linarith)) ⟨r, hrO, rfl⟩⟩

end IsStripMap

end StripCover
