import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.BarPosition
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Path.BarFamily
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Thin
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Transport
import Canon.Other.Proofs.Lemmas.FiniteType.Tree.Word

/-!
# Moves with equal data on isotopic tangles

Moves with equal data on isotopic tangles are congruent modulo heavier moves: a bar is moved
along the isotopy from the one box to the other and put in general position; between two
meetings the thin boxes carry the move along, and each meeting is an event.

## Main results

* `Canon.SlabTangle.IsIsotopic.joined`: isotopic tangles are joined by one family;
* `Canon.SlabTangle.BarFamily.eventually_isCongruent`: moves at the two ends of a motion in
  general position;
* `Canon.SlabTangle.isCongruent_of_isDataMove`: moves with equal data, from the congruence
  across a single event.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n h N : ℕ}

/-- Isotopic tangles are congruent. -/
theorem IsIsotopic.isCongruent {γ γ' : SlabTangle n h} (hi : γ.IsIsotopic γ') (w : ℕ) :
    IsCongruent w γ γ' :=
  Relation.EqvGen.mono (fun _ _ hj => Or.inr hj) _ _ hi

/-- The arcs of a tangle are vertical outside the unit interval, so they are known from their
values on it. -/
theorem toFun_eq_of_eqOn {γ γ' : SlabTangle n h}
    (he : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun i t = γ'.toFun i t) (i : Fin n) (t : ℝ) :
    γ.toFun i t = γ'.toFun i t := by
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact he i t ht
  obtain ⟨δ, hδ, hv⟩ := γ.vertical
  obtain ⟨δ', hδ', hv'⟩ := γ'.vertical
  have hout : t < 0 ∨ 1 < t := by
    rcases not_and_or.1 ht with h | h <;> [exact .inl (not_le.1 h); exact .inr (not_le.1 h)]
  rw [hv i t (hout.imp (fun h => h.trans hδ) fun h => by linarith),
    hv' i t (hout.imp (fun h => h.trans hδ') fun h => by linarith)]

theorem Joined.symm {γ γ' : SlabTangle n h} (hj : Joined γ γ') : Joined γ' γ := by
  obtain ⟨Ψ, hs, ⟨δ, hδ, hv⟩, he⟩ := hj
  refine ⟨fun u => Ψ (1 - u), fun i => (hs i).comp (f := fun q : ℝ × ℝ => (1 - q.1, q.2))
    ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd), ⟨δ, hδ, fun u => hv _⟩,
    fun i t ht => ⟨?_, ?_⟩⟩
  · simpa using (he i t ht).2
  · simpa using (he i t ht).1

/-- Two families, the first arrested before the second starts, make one. -/
theorem Joined.trans {γ γ' γ'' : SlabTangle n h} (hj : Joined γ γ') (hj' : Joined γ' γ'') :
    Joined γ γ'' := by
  obtain ⟨Ψ, hs, ⟨δ, hδ, hv⟩, he⟩ := hj
  obtain ⟨Φ, hs', ⟨δ', hδ', hv'⟩, he'⟩ := hj'
  classical
  set f : ℝ → ℝ := fun u => Real.smoothTransition (3 * u) with hf
  set g : ℝ → ℝ := fun u => Real.smoothTransition (3 * u - 2) with hg
  have hfs : ContDiff ℝ ∞ f := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hgs : ContDiff ℝ ∞ g := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  let Ω : ℝ → SlabTangle n h := fun u => if u < 1 / 2 then Ψ (f u) else Φ (g u)
  have hmid : ∀ u, 1 / 3 ≤ u → u ≤ 2 / 3 → ∀ i t,
      (Ω u).toFun i t = γ'.toFun i t := fun u h1 h2 i t => by
    have e1 : f u = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have e2 : g u = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    by_cases hu : u < 1 / 2
    · simp only [Ω, if_pos hu, e1]
      exact toFun_eq_of_eqOn (fun i t ht => (he i t ht).2) i t
    · simp only [Ω, if_neg hu, e2]
      exact toFun_eq_of_eqOn (fun i t ht => (he' i t ht).1) i t
  refine ⟨Ω, fun i => contDiff_iff_contDiffAt.2 fun q => ?_,
    ⟨min δ δ', lt_min hδ hδ', fun u i t ht => ?_⟩, fun i t ht => ⟨?_, ?_⟩⟩
  · rcases lt_trichotomy q.1 (1 / 2) with hq | hq | hq
    · refine ((hs i).comp ((hfs.comp contDiff_fst).prodMk contDiff_snd)).contDiffAt
        |>.congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.eventually (eventually_lt_nhds hq)] with r hr
      show (if r.1 < 1 / 2 then _ else _ : SlabTangle n h).toFun i r.2 = _
      rw [if_pos hr]
      rfl
    · refine ((γ'.smooth i).comp contDiff_snd).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.eventually (Icc_mem_nhds
        (show (1 / 3 : ℝ) < q.1 by linarith) (show q.1 < 2 / 3 by linarith))] with r hr
      exact hmid r.1 hr.1 hr.2 i r.2
    · refine ((hs' i).comp ((hgs.comp contDiff_fst).prodMk contDiff_snd)).contDiffAt
        |>.congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.eventually (eventually_gt_nhds hq)] with r hr
      show (if r.1 < 1 / 2 then _ else _ : SlabTangle n h).toFun i r.2 = _
      rw [if_neg (not_lt.2 hr.le)]
      rfl
  · by_cases hu : u < 1 / 2
    · simp only [Ω, if_pos hu]
      exact hv _ i t (ht.imp (fun h => h.trans_le (min_le_left _ _))
        fun h => by linarith [min_le_left δ δ'])
    · simp only [Ω, if_neg hu]
      exact hv' _ i t (ht.imp (fun h => h.trans_le (min_le_right _ _))
        fun h => by linarith [min_le_right δ δ'])
  · simpa [Ω, f] using (he i t ht).1
  · have e : ¬((1 : ℝ) < 1 / 2) := by norm_num
    simp only [Ω, if_neg e, g]
    rw [Real.smoothTransition.one_of_one_le (by norm_num)]
    exact (he' i t ht).2

/-- Isotopic tangles are joined by one family. -/
theorem IsIsotopic.joined {γ γ' : SlabTangle n h} (hi : γ.IsIsotopic γ') : Joined γ γ' := by
  induction hi with
  | rel _ _ hj => exact hj
  | refl γ =>
    obtain ⟨δ, hδ, hv⟩ := γ.vertical
    exact ⟨fun _ => γ, fun i => (γ.smooth i).comp contDiff_snd, ⟨δ, hδ, fun _ => hv⟩,
      fun i t _ => ⟨rfl, rfl⟩⟩
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The braid of the data is pure. -/
theorem MoveData.toPerm_word (d : MoveData n h N) :
    BraidGroup.toPerm (BraidGroup.ofWord d.word) = 1 := by
  rcases d.isTreeWord with hw | hw
  · exact hw.isPure
  · simpa [BraidWord.braid_invWord] using hw.isPure

namespace BarFamily

variable {d : MoveData n h N} {X : Fin (N + 2) → Set V}

/-- While the bar has no meetings, moves with one insertion in thin boxes at the two ends are
isotopic. -/
theorem eventually_isIsotopic (hX : IsInsertion d.obstacles (BraidGroup.ofWord d.word) X)
    (F : BarFamily d) {a b : ℝ} (hab : a ≤ b) (hm : ∀ q ∈ F.meetings, q.1 ∉ Icc a b) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x y,
      IsInserted (F.chart a ∘ barShrink δ) d.obstacles X (F.tangle a) x →
      IsInserted (F.chart b ∘ barShrink δ) d.obstacles X (F.tangle b) y → x.IsIsotopic y := by
  filter_upwards [F.eventually_exists_insertions hab hm] with δ hex x y hx hy
  obtain ⟨x', y', hx', hy', hxy⟩ := hex _ d.toPerm_word X hX
  exact .trans _ _ _ (hx.isIsotopic d.toPerm_word hX hx')
    (.trans _ _ _ hxy (hy'.isIsotopic d.toPerm_word hX hy))

/-- Moves with one insertion in thin boxes at the two ends of a motion in general position are
congruent modulo heavier moves, a single transverse meeting being an event. -/
theorem eventually_isCongruent (hX : IsInsertion d.obstacles (BraidGroup.ofWord d.word) X)
    (hevent : ∀ (F : BarFamily d) {a b : ℝ} {q}, q.1 ∈ Ioo a b →
      {r ∈ F.meetings | r.1 ∈ Icc a b} = {q} → q.2.1 ∈ Ioo (0 : ℝ) (N + 2 + 1) →
      q.2.2.2 ∈ Ioo (0 : ℝ) 1 → F.IsTransverse q →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x y,
        IsInserted (F.chart a ∘ barShrink δ) d.obstacles X (F.tangle a) x →
        IsInserted (F.chart b ∘ barShrink δ) d.obstacles X (F.tangle b) y →
        IsCongruent (d.weight + 1) x y)
    (F : BarFamily d) {a b : ℝ} (hab : a ≤ b) (ha : ∀ q ∈ F.meetings, q.1 ≠ a)
    (hb : ∀ q ∈ F.meetings, q.1 ≠ b) (hfin : {q ∈ F.meetings | q.1 ∈ Icc a b}.Finite)
    (hgen : ∀ q ∈ F.meetings, q.1 ∈ Icc a b → F.IsTransverse q ∧
      q.2.1 ∈ Ioo (0 : ℝ) (N + 2 + 1) ∧ q.2.2.2 ∈ Ioo (0 : ℝ) 1 ∧
      ∀ q' ∈ F.meetings, q'.1 = q.1 → q' = q) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x y,
      IsInserted (F.chart a ∘ barShrink δ) d.obstacles X (F.tangle a) x →
      IsInserted (F.chart b ∘ barShrink δ) d.obstacles X (F.tangle b) y →
      IsCongruent (d.weight + 1) x y := by
  induction hk : hfin.toFinset.card using Nat.strong_induction_on generalizing b with
  | _ k ih =>
    rcases eq_empty_or_nonempty {q ∈ F.meetings | q.1 ∈ Icc a b} with h0 | hne
    · have hm : ∀ q ∈ F.meetings, q.1 ∉ Icc a b := fun q hq hqi =>
        (eq_empty_iff_forall_notMem.1 h0) q ⟨hq, hqi⟩
      exact (F.eventually_isIsotopic hX hab hm).mono fun δ hδ x y hx hy =>
        (hδ x y hx hy).isCongruent _
    obtain ⟨q, ⟨hqm, hqI⟩, hmax⟩ := hfin.exists_maximalFor (fun q => q.1) _ hne
    have hlast : ∀ r ∈ F.meetings, r.1 ∈ Icc a b → r = q ∨ r.1 < q.1 := fun r hr hrI =>
      (lt_trichotomy r.1 q.1).elim Or.inr fun h => Or.inl (h.elim
        ((hgen q hqm hqI).2.2.2 r hr) fun h => absurd (hmax ⟨hr, hrI⟩ h.le) (not_le.2 h))
    -- a time after the earlier meetings and before the last
    obtain ⟨c, hac, hcq, hc⟩ : ∃ c, a ≤ c ∧ c < q.1 ∧
        ∀ r ∈ F.meetings, r.1 ∈ Icc a b → r.1 < q.1 → r.1 < c := by
      have haq : a < q.1 := hqI.1.lt_of_ne (ha q hqm).symm
      have hev : ∀ᶠ c in 𝓝[<] q.1, ∀ r ∈ {q ∈ F.meetings | q.1 ∈ Icc a b},
          r.1 < q.1 → r.1 < c := (eventually_all_finite hfin).2 fun r _ => by
        by_cases hr : r.1 < q.1
        · exact (eventually_gt_nhds hr).filter_mono nhdsWithin_le_nhds |>.mono fun c hc _ => hc
        · exact .of_forall fun c h => absurd h hr
      obtain ⟨c, hc, hcI⟩ := (hev.and (Ioo_mem_nhdsLT haq)).exists
      exact ⟨c, hcI.1.le, hcI.2, fun r h1 h2 h3 => hc r ⟨h1, h2⟩ h3⟩
    have hcb : c ≤ b := hcq.le.trans hqI.2
    have hnc : ∀ r ∈ F.meetings, r.1 ≠ c := fun r hr hrc => by
      rcases hlast r hr ⟨hrc ▸ hac, hrc ▸ hcb⟩ with rfl | hlt
      · exact hcq.ne' hrc
      · exact (hc r hr ⟨hrc ▸ hac, hrc ▸ hcb⟩ hlt).ne hrc
    have hone : {r ∈ F.meetings | r.1 ∈ Icc c b} = {q} := by
      ext r
      refine ⟨fun ⟨hr, hrI⟩ => ?_, fun hr => hr ▸ ⟨hqm, hcq.le, hqI.2⟩⟩
      have hrI' : r.1 ∈ Icc a b := ⟨hac.trans hrI.1, hrI.2⟩
      rcases hlast r hr hrI' with h | h
      · exact h
      · exact absurd hrI.1 (not_le.2 (hc r hr hrI' h))
    have hsub : {r ∈ F.meetings | r.1 ∈ Icc a c} ⊆ {r ∈ F.meetings | r.1 ∈ Icc a b} :=
      fun r ⟨hr, hrI⟩ => ⟨hr, hrI.1, hrI.2.trans hcb⟩
    have hcard : (hfin.subset hsub).toFinset.card < k := hk ▸ Finset.card_lt_card (by
      refine Set.Finite.toFinset_ssubset_toFinset.2 ⟨hsub, fun hh => ?_⟩
      exact absurd (hh ⟨hqm, hqI⟩).2.2 (not_le.2 hcq))
    have h1 := ih _ hcard hac hnc (hfin.subset hsub)
      (fun r hr hrI => hgen r hr ⟨hrI.1, hrI.2.trans hcb⟩) rfl
    obtain ⟨htr, hx0, ht0, -⟩ := hgen q hqm hqI
    have h2 := hevent F ⟨hcq, hqI.2.lt_of_ne (hb q hqm)⟩ hone hx0 ht0 htr
    have h3 := F.eventually_exists_insertions (le_refl c)
      (fun r hr hrI => hnc r hr (le_antisymm hrI.2 hrI.1))
    filter_upwards [h1, h2, h3] with δ h1 h2 h3 x y hx hy
    obtain ⟨z, -, hz, -, -⟩ := h3 _ d.toPerm_word X hX
    exact .trans _ _ _ (h1 x z hx hz) (h2 z y hz hy)

end BarFamily

/-- Moves with equal data on isotopic tangles are congruent modulo heavier moves, given that one
insertion of their braid passes every event up to heavier moves. -/
theorem isCongruent_of_isDataMove {d : MoveData n h N} {X : Fin (N + 2) → Set V}
    (hX : IsInsertion d.obstacles (BraidGroup.ofWord d.word) X)
    (hevent : ∀ (F : BarFamily d) {a b : ℝ} {q}, q.1 ∈ Ioo a b →
      {r ∈ F.meetings | r.1 ∈ Icc a b} = {q} → q.2.1 ∈ Ioo (0 : ℝ) (N + 2 + 1) →
      q.2.2.2 ∈ Ioo (0 : ℝ) 1 → F.IsTransverse q →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x y,
        IsInserted (F.chart a ∘ barShrink δ) d.obstacles X (F.tangle a) x →
        IsInserted (F.chart b ∘ barShrink δ) d.obstacles X (F.tangle b) y →
        IsCongruent (d.weight + 1) x y)
    {γ γ' δ δ' : SlabTangle n h} (hi : γ.IsIsotopic δ) (hγ : IsDataMove d γ γ')
    (hδ : IsDataMove d δ δ') : IsCongruent (d.weight + 1) γ' δ' := by
  obtain ⟨γ₁, e₀, r₀, hi₀, hc₀, hfree₀, hx₀⟩ := hγ.exists_thin d.toPerm_word hX
  obtain ⟨δ₁, e₁, r₁, hi₁, hc₁, hfree₁, hx₁⟩ := hδ.exists_thin d.toPerm_word hX
  obtain ⟨F, hends, -, ε, hε, hFe⟩ := exists_barFamily
    (IsIsotopic.joined (.trans _ _ _ hi₀ (.trans _ _ _ hi (.symm _ _ hi₁)))) hc₀ hc₁
  have hF0 := toFun_eq_of_eqOn fun i t ht => (hends i t ht).1
  have hF1 := toFun_eq_of_eqOn fun i t ht => (hends i t ht).2
  have hblock : ∀ x ∈ Icc (0 : ℝ) (N + 2 + 1), barPoint x ∈ barBlock N ε := fun x hx => by
    simp [barBlock, barPoint, hε.le]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hmeet0 : ∀ q ∈ F.meetings, q.1 ≠ 0 := by
    rintro ⟨s, x, k, t⟩ ⟨hx, ht, hne, he⟩ rfl
    obtain ⟨p, hp⟩ := hfree₀ x hx k t ht (by
      rw [← (hFe _ (hblock x hx)).1, he]
      rcases k with i | j
      · exact hF0 i t
      · rfl)
    exact hne p hp
  have hmeet1 : ∀ q ∈ F.meetings, q.1 ≠ 1 := by
    rintro ⟨s, x, k, t⟩ ⟨hx, ht, hne, he⟩ rfl
    obtain ⟨p, hp⟩ := hfree₁ x hx k t ht (by
      rw [← (hFe _ (hblock x hx)).2, he]
      rcases k with i | j
      · exact hF1 i t
      · rfl)
    exact hne p hp
  obtain ⟨G, hGt, -, hGc, hfin, hgen⟩ := F.exists_generalPosition hmeet0 hmeet1
  have hc0 : G.chart 0 = F.chart 0 := hGc 0 fun h => lt_irrefl _ h.1
  have hc1 : G.chart 1 = F.chart 1 := hGc 1 fun h => lt_irrefl _ h.2
  have hmeet : ∀ {s : ℝ}, G.chart s = F.chart s → (∀ q ∈ F.meetings, q.1 ≠ s) →
      ∀ q ∈ G.meetings, q.1 ≠ s := by
    rintro s hs hF ⟨s', x, k, t⟩ ⟨hx, ht, hne, he⟩ rfl
    exact hF (s', x, k, t) ⟨hx, ht, hne, by rw [← hs, ← hGt]; exact he⟩ rfl
  -- thin boxes about the bar lie where the charts agree
  have hsmall : ∀ᶠ D in 𝓝[>] (0 : ℝ), ∀ z ∈ slotBox (N + 2), barShrink D z ∈ barBlock N ε := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ε / 2 by linarith)] with D hD z ⟨h0, h1, h2⟩
    have e1 : |z 1| ≤ 2 := abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have e2 : |z 2 - 1 / 2| ≤ 2 := abs_le.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩
    push_cast at h0
    simp [barBlock, barShrink, abs_mul, abs_of_pos hD.1]
    refine ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, by nlinarith [hD.1, hD.2], ?_⟩
    norm_num at e2
    nlinarith [hD.1, hD.2]
  have hmove : ∀ {e c : V → V} {g T x : SlabTangle n h} {D : ℝ},
      (∀ i t, T.toFun i t = g.toFun i t) → Skein.IsPositiveEmbedding (standardOrientation 3) c →
      0 < D → (∀ z ∈ slotBox (N + 2), c (barShrink D z) = e (barShrink D z)) →
      IsInserted (e ∘ barShrink D) d.obstacles X g x →
      IsInserted (c ∘ barShrink D) d.obstacles X T x := by
    intro e c g T x D hT hpos hD hce hI
    obtain ⟨-, hs, hl, hg, hx, hout⟩ := id hI
    obtain ⟨A, hA, hXA⟩ := hX.exists_arcs d.toPerm_word
    have heq : EqOn (c ∘ barShrink D) (e ∘ barShrink D) (slotBox (N + 2)) := hce
    have hsub : ∀ S : Set V, S ⊆ slotBox (N + 2) →
        (c ∘ barShrink D) '' S = (e ∘ barShrink D) '' S := fun S hS =>
      image_congr fun z hz => heq (hS hz)
    have hslot : ∀ o : Fin (N + 2) → Prop, (⋃ (p) (_ : o p), slot p) ⊆ slotBox (N + 2) := fun o =>
      iUnion₂_subset fun p _ => image_subset_iff.2 fun z hz => strand_mem_slotBox _ p hz
    have hXbox : (⋃ p ∉ d.obstacles, X p) ⊆ slotBox (N + 2) := iUnion₂_subset fun p _ =>
      hXA p ▸ image_subset_iff.2 (hA.mem p)
    have himg : T.image = g.image := iUnion_congr fun i => image_congr fun t _ => hT i t
    refine ⟨isPositiveEmbedding_comp_barShrink hpos hD, fun z hz => ?_, ?_, ?_, ?_, fun i => ?_⟩
    · rw [heq hz]
      exact hs z hz
    · rw [hsub _ Subset.rfl, hsub _ (hslot fun p => p ∈ d.obstacles)]
      exact hl
    · rw [hsub _ Subset.rfl, himg, hsub _ (hslot fun p => p ∉ d.obstacles)]
      exact hg
    · rw [hsub _ Subset.rfl, hsub _ hXbox]
      exact hx
    · rw [hsub _ Subset.rfl, image_congr fun t _ => hT i t]
      exact hout i
  obtain ⟨D, hD, ⟨x, hx, hxi⟩, ⟨y, hy, hyi⟩, hcong, hblk⟩ := (eventually_mem_nhdsWithin.and
    (hx₀.and (hx₁.and ((G.eventually_isCongruent hX hevent zero_le_one (hmeet hc0 hmeet0)
      (hmeet hc1 hmeet1) hfin hgen).and hsmall)))).exists
  refine .trans _ _ _ ((IsIsotopic.isCongruent (.symm _ _ hxi) _)) (.trans _ _ _
    (hcong x y ?_ ?_) (hyi.isCongruent _))
  · refine hmove (fun i t => by rw [hGt]; exact hF0 i t) (G.isPositiveEmbedding 0) hD
      (fun z hz => ?_) hx
    rw [hc0, (hFe _ (hblk z hz)).1]
  · refine hmove (fun i t => by rw [hGt]; exact hF1 i t) (G.isPositiveEmbedding 1) hD
      (fun z hz => ?_) hy
    rw [hc1, (hFe _ (hblk z hz)).2]

end Canon.SlabTangle
