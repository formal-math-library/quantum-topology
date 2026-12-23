/-
The transverse Markov theorem for polygonal links: any two chains on one edge.
-/
import Canon.Lemmas.PLMarkov.Transverse.Split

/-!
# Any two chains on one edge give one class

Every tooth is cut, by splitting it from the outside towards its level, into teeth over fine
cells; two chains of teeth over fine cells are compared cell by cell.

* `PolyLink.EdgeContext.tSameClass_chainLink`: all chains on the edge give links of one class.
-/

open Set Filter Topology Knot

namespace PolyLink

variable {n : ℕ} {E : PolyLink n → PolyLink n → Prop} {Q : PolyLink n} {i : Fin n} {A B : R3}
  {l : List R3}

/-- The list `c` is a chain of good teeth over fine cells from `s` to `t`. -/
def FineChain (Q : PolyLink n) (A B : R3) : ℝ → ℝ → List (R3 × ℝ) → Prop
  | s, t, [] => s = t
  | s, t, a :: c => FineCell Q A B s a.2 ∧ GoodTooth Q A B s a.2 a.1 ∧ FineChain Q A B a.2 t c

/-- A chain over fine cells is a chain. -/
theorem FineChain.chainTo {s t : ℝ} {c : List (R3 × ℝ)} (h : FineChain Q A B s t c) :
    ChainTo Q A B s t c := by
  induction c generalizing s with
  | nil => exact h
  | cons a c ih => exact ⟨h.2.1, ih h.2.2⟩

/-- Chains over fine cells can be put together. -/
theorem FineChain.append {s u t : ℝ} {c c' : List (R3 × ℝ)} (h : FineChain Q A B s u c)
    (h' : FineChain Q A B u t c') : FineChain Q A B s t (c ++ c') := by
  induction c generalizing s with
  | nil => exact (show s = u from h) ▸ h'
  | cons a c ih => exact ⟨h.1, h.2.1, ih h.2.2⟩

namespace EdgeContext

variable (h : EdgeContext E Q i A B l)
include h

/-- Two chains over fine cells of which the first starts with the shorter cell: cut the first
cell of the second one there. -/
private theorem exists_midRel_cut {s u u' : ℝ} (hu : s < u) (huu : u < u')
    (hF' : FineCell Q A B s u') {D' : R3} (hD' : GoodTooth Q A B s u' D') :
    ∃ D₁ D₂, FineCell Q A B s u ∧ GoodTooth Q A B s u D₁ ∧ FineCell Q A B u u' ∧
      GoodTooth Q A B u u' D₂ ∧ h.MidRel s u' [(D', u')] [(D₁, u), (D₂, u')] := by
  have hI := h.increment_pos
  obtain ⟨η, hη, h₁⟩ := hF'.exists_good (ℓ := (s + u) / 2) (by constructor <;> linarith)
  have hF₂ := hF'.sub hI h.neg hu.le huu le_rfl
  obtain ⟨η₂, -, h₂⟩ := hF₂.exists_good (ℓ := (u + u') / 2) (by constructor <;> linarith)
  exact ⟨_, _, hF'.sub hI h.neg le_rfl hu huu.le,
    h₁.sub hI h.neg hη le_rfl (by linarith) (by linarith) huu.le, hF₂, h₂,
    h.midRel_trans (m' := [(_, u')]) ⟨h₁, rfl⟩ (h.midRel_fineCell hF' hD' h₁)
      (h.midRel_split_right hη h₁ (by linarith) (by linarith) hF₂ h₂)⟩

/-- **Two chains over fine cells give one class.** -/
theorem midRel_fineChains {s t : ℝ} {c c' : List (R3 × ℝ)} (hc : FineChain Q A B s t c)
    (hc' : FineChain Q A B s t c') : h.MidRel s t c c' := by
  obtain ⟨k, hk⟩ : ∃ k, c.length + c'.length = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing s c c' with
  | _ k ih =>
  rcases c with - | ⟨⟨D, u⟩, c⟩ <;> rcases c' with - | ⟨⟨D', u'⟩, c'⟩
  · exact h.midRel_refl hc
  · exact absurd (show s = t from hc) (hc'.1.lt.trans_le hc'.2.2.chainTo.le).ne
  · exact absurd (show s = t from hc') (hc.1.lt.trans_le hc.2.2.chainTo.le).ne
  obtain ⟨hF, hD, hrest⟩ := hc
  obtain ⟨hF', hD', hrest'⟩ := hc'
  simp only [List.length_cons] at hk
  rcases lt_trichotomy u u' with hlt | rfl | hlt
  · obtain ⟨D₁, D₂, -, h₁, hF₂, h₂, hcut⟩ := h.exists_midRel_cut hF.lt hlt hF' hD'
    have e1 := h.midRel_append (m₁ := [(D', u')]) (m₁' := [(D₁, u), (D₂, u')]) (m₂ := c')
      (m₂' := c') ⟨h₁, h₂, rfl⟩ hrest'.chainTo hcut (h.midRel_refl hrest'.chainTo)
    have e2 := h.midRel_append (m₁ := [(D, u)]) (m₁' := [(D₁, u)]) (m₂ := c)
      (m₂' := (D₂, u') :: c') ⟨h₁, rfl⟩ hrest.chainTo (h.midRel_fineCell hF hD h₁)
      (ih (c.length + (c'.length + 1)) (by omega) hrest ⟨hF₂, h₂, hrest'⟩ (by simp))
    exact h.midRel_trans (m' := (D₁, u) :: (D₂, u') :: c') ⟨h₁, h₂, hrest'.chainTo⟩ e2
      (h.midRel_symm e1)
  · exact h.midRel_append (m₁ := [(D, u)]) (m₁' := [(D', u)]) ⟨hD', rfl⟩ hrest.chainTo
      (h.midRel_fineCell hF hD hD') (ih (c.length + c'.length) (by omega) hrest hrest' rfl)
  · obtain ⟨D₁, D₂, -, h₁, hF₂, h₂, hcut⟩ := h.exists_midRel_cut hF'.lt hlt hF hD
    have e1 := h.midRel_append (m₁ := [(D, u)]) (m₁' := [(D₁, u'), (D₂, u)]) (m₂ := c)
      (m₂' := c) ⟨h₁, h₂, rfl⟩ hrest.chainTo hcut (h.midRel_refl hrest.chainTo)
    have e2 := h.midRel_append (m₁ := [(D₁, u')]) (m₁' := [(D', u')]) (m₂ := (D₂, u) :: c)
      (m₂' := c') ⟨hD', rfl⟩ ⟨h₂, hrest.chainTo⟩ (h.midRel_fineCell
        (hF.sub h.increment_pos h.neg le_rfl hF'.lt hlt.le) h₁ hD')
      (ih ((c.length + 1) + c'.length) (by omega) ⟨hF₂, h₂, hrest⟩ hrest' (by simp))
    exact h.midRel_trans (m' := (D₁, u') :: (D₂, u) :: c) ⟨h₁, h₂, hrest.chainTo⟩ e1 e2

/-- The level of a standard tooth can be moved a little. -/
private theorem exists_midRel_level {s t η ℓ : ℝ}
    (hD : GoodTooth Q A B s t (apexAt η (AffineMap.lineMap A B ℓ))) (hℓ : ℓ < t) :
    ∃ ℓ' ∈ Ioo ℓ t, GoodTooth Q A B s t (apexAt η (AffineMap.lineMap A B ℓ')) ∧
      h.MidRel s t [(apexAt η (AffineMap.lineMap A B ℓ), t)]
        [(apexAt η (AffineMap.lineMap A B ℓ'), t)] := by
  have hcont : Continuous fun x : ℝ => apexAt η (AffineMap.lineMap A B x) := by
    unfold apexAt axisPt
    fun_prop
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (GoodTooth.eventually h.admissible.embedded h.admissible.transverse h.mem_negEdges
      (s := fun _ : ℝ => s) (t := fun _ => t) (x₀ := ℓ) continuous_const continuous_const hcont hD)
  obtain ⟨ℓ', h1, h2⟩ := exists_between (lt_min hℓ (lt_add_of_pos_right ℓ hε))
  have hgood : ∀ x ∈ Icc ℓ ℓ', GoodTooth Q A B s t (apexAt η (AffineMap.lineMap A B x)) :=
    fun x hx => hball (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hx.1)]
      linarith [hx.2, h2.trans_le (min_le_right _ _)]) hD.nonneg hD.le_one
  refine ⟨ℓ', ⟨h1, h2.trans_le (min_le_left _ _)⟩, hgood ℓ' ⟨h1.le, le_rfl⟩, ?_⟩
  simpa using h.midRel_of_family (s := s) (t := t)
    [((fun x => apexAt η (AffineMap.lineMap A B x)), fun _ => t)]
    (by simpa using ⟨hcont, continuous_const⟩) isPreconnected_Icc
    (fun x hx => ⟨hgood x hx, rfl⟩) (left_mem_Icc.2 h1.le) (right_mem_Icc.2 h1.le)

/-- **Every tooth is a chain over fine cells**, up to its class. -/
theorem exists_fineChain_of_tooth {G : Finset ℝ}
    (hG : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → (∀ g ∈ G, g ∉ Ioo s t) → FineCell Q A B s t)
    {s t : ℝ} {D : R3} (hD : GoodTooth Q A B s t D) :
    ∃ c, FineChain Q A B s t c ∧ h.MidRel s t [(D, t)] c := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, (G.filter fun g => g ∈ Ioo s t).card = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing s t D with
  | _ k ih =>
  by_cases hnone : ∀ g ∈ G, g ∉ Ioo s t
  · exact ⟨[(D, t)], ⟨hG s t hD.nonneg hD.lt hD.le_one hnone, hD, rfl⟩,
      h.midRel_refl ⟨hD, rfl⟩⟩
  have hI := h.increment_pos
  push Not at hnone
  obtain ⟨g₀, hg₀, hg₀'⟩ := hnone
  obtain ⟨ℓ, hℓ, hev⟩ := hD.exists_standard hI h.neg
  obtain ⟨η, ⟨hstd, hmem⟩, hη⟩ := (hev.and eventually_mem_nhdsWithin).exists
  have hη : 0 < η := hη
  have e0 := h.midRel_lineMap_apex hD hstd hmem
  -- the number of grid points drops in a part that leaves one out
  have hcard : ∀ a b g : ℝ, s ≤ a → b ≤ t → g ∈ G → g ∈ Ioo s t → g ∉ Ioo a b →
      (G.filter fun g => g ∈ Ioo a b).card < k := fun a b g ha hb hg hgst hgab => by
    rw [← hk]
    refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => hgab ?_⟩
    · rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, ha.trans_lt hx.2.1, hx.2.2.trans_le hb⟩
    · exact (Finset.mem_filter.1 (hsub (Finset.mem_filter.2 ⟨hg, hgst⟩))).2
  by_cases hright : (G.filter fun g => g ∈ Ioo ℓ t).Nonempty
  · obtain ⟨g, hgmem, hgmax⟩ := (G.filter fun g => g ∈ Ioo ℓ t).exists_max_image id hright
    obtain ⟨hgG, hgℓ⟩ := Finset.mem_filter.1 hgmem
    have hF : FineCell Q A B g t := hG g t (by linarith [hD.nonneg, hℓ.1, hgℓ.1]) hgℓ.2 hD.le_one
      fun x hx hx' => absurd (hgmax x (Finset.mem_filter.2 ⟨hx, hgℓ.1.trans hx'.1, hx'.2⟩))
        (not_le.2 hx'.1)
    obtain ⟨η', -, hD'⟩ := hF.exists_good (ℓ := (g + t) / 2)
      (by constructor <;> linarith [hgℓ.2])
    have hsg := hstd.sub hI h.neg hη le_rfl hℓ.1 hgℓ.1 hgℓ.2.le
    obtain ⟨c, hc, e2⟩ := ih _ (hcard s g g le_rfl hgℓ.2.le hgG ⟨hℓ.1.trans hgℓ.1, hgℓ.2⟩
      fun hh => lt_irrefl g hh.2) hsg rfl
    refine ⟨c ++ [(_, t)], hc.append ⟨hF, hD', rfl⟩, h.midRel_trans (m' := [(_, t)]) ⟨hstd, rfl⟩ e0
      (h.midRel_trans (m' := [(_, g), (_, t)]) ⟨hsg, hD', rfl⟩
        (h.midRel_split_right hη hstd hℓ.1 hgℓ.1 hF hD') ?_)⟩
    exact h.midRel_append (m₁ := [(_, g)]) (m₂ := [(_, t)]) hc.chainTo ⟨hD', rfl⟩ e2
      (h.midRel_refl ⟨hD', rfl⟩)
  by_cases hleft : (G.filter fun g => g ∈ Ioo s ℓ).Nonempty
  · obtain ⟨g, hgmem, hgmin⟩ := (G.filter fun g => g ∈ Ioo s ℓ).exists_min_image id hleft
    obtain ⟨hgG, hgℓ⟩ := Finset.mem_filter.1 hgmem
    have hF : FineCell Q A B s g := hG s g hD.nonneg hgℓ.1 (by linarith [hD.le_one, hℓ.2, hgℓ.2])
      fun x hx hx' => absurd (hgmin x (Finset.mem_filter.2 ⟨hx, hx'.1, hx'.2.trans hgℓ.2⟩))
        (not_le.2 hx'.2)
    obtain ⟨η', -, hD'⟩ := hF.exists_good (ℓ := (s + g) / 2)
      (by constructor <;> linarith [hgℓ.1])
    have hgt := hstd.sub hI h.neg hη hgℓ.1.le hgℓ.2 hℓ.2 le_rfl
    obtain ⟨c, hc, e2⟩ := ih _ (hcard g t g hgℓ.1.le le_rfl hgG ⟨hgℓ.1, hgℓ.2.trans hℓ.2⟩
      fun hh => lt_irrefl g hh.1) hgt rfl
    refine ⟨(_, g) :: c, ⟨hF, hD', hc⟩, h.midRel_trans (m' := [(_, t)]) ⟨hstd, rfl⟩ e0
      (h.midRel_trans (m' := [(_, g), (_, t)]) ⟨hD', hgt, rfl⟩
        (h.midRel_split_left hη hstd hℓ.2 hgℓ.2 hF hD') ?_)⟩
    exact h.midRel_append (m₁ := [(_, g)]) (m₁' := [(_, g)]) (m₂ := [(_, t)]) ⟨hD', rfl⟩
      ⟨hgt, rfl⟩ (h.midRel_refl ⟨hD', rfl⟩) e2
  -- the level is the only grid point: move it
  have honly : ∀ x ∈ G, x ∈ Ioo s t → x = ℓ := fun x hx hx' => by
    rcases lt_trichotomy x ℓ with hlt | heq | hlt
    · exact absurd ⟨x, Finset.mem_filter.2 ⟨hx, hx'.1, hlt⟩⟩ hleft
    · exact heq
    · exact absurd ⟨x, Finset.mem_filter.2 ⟨hx, hlt, hx'.2⟩⟩ hright
  obtain rfl := honly g₀ hg₀ hg₀'
  obtain ⟨ℓ', hℓ', hstd', e1⟩ := h.exists_midRel_level hstd hℓ.2
  have hF₁ : FineCell Q A B s g₀ := hG s g₀ hD.nonneg hℓ.1 (hℓ.2.le.trans hD.le_one)
    fun x hx hx' => hx'.2.ne (honly x hx ⟨hx'.1, hx'.2.trans hℓ.2⟩)
  have hF₂ : FineCell Q A B g₀ t := hG g₀ t (hD.nonneg.trans hℓ.1.le) hℓ.2 hD.le_one
    fun x hx hx' => hx'.1.ne' (honly x hx ⟨hℓ.1.trans hx'.1, hx'.2⟩)
  obtain ⟨η', -, hD'⟩ := hF₁.exists_good (ℓ := (s + g₀) / 2) (by constructor <;> linarith [hℓ.1])
  have hgt := hstd'.sub hI h.neg hη hℓ.1.le hℓ'.1 hℓ'.2 le_rfl
  exact ⟨[(_, g₀), (_, t)], ⟨hF₁, hD', hF₂, hgt, rfl⟩,
    h.midRel_trans (m' := [(_, t)]) ⟨hstd, rfl⟩ e0
      (h.midRel_trans (m' := [(_, t)]) ⟨hstd', rfl⟩ e1
        (h.midRel_split_left hη hstd' hℓ'.2 hℓ'.1 hF₁ hD'))⟩

/-- **Every chain is a chain over fine cells**, up to its class. -/
theorem exists_fineChain {G : Finset ℝ}
    (hG : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → (∀ g ∈ G, g ∉ Ioo s t) → FineCell Q A B s t)
    {s t : ℝ} {c : List (R3 × ℝ)} (hc : ChainTo Q A B s t c) :
    ∃ c', FineChain Q A B s t c' ∧ h.MidRel s t c c' := by
  induction c generalizing s with
  | nil => exact ⟨[], hc, h.midRel_refl hc⟩
  | cons a c ih =>
    obtain ⟨c₁, hc₁, e1⟩ := h.exists_fineChain_of_tooth hG hc.1
    obtain ⟨c₂, hc₂, e2⟩ := ih hc.2
    exact ⟨c₁ ++ c₂, hc₁.append hc₂, h.midRel_append (m₁ := [a]) hc₁.chainTo hc.2 e1 e2⟩

/-- **All chains on the edge give links of one class.** -/
theorem tSameClass_chainLink {c c' : List (R3 × ℝ)} (hc : ChainTo Q A B 0 1 c)
    (hc' : ChainTo Q A B 0 1 c') :
    TSameClass E (chainLink Q i A B l c) (chainLink Q i A B l c') := by
  obtain ⟨G, hG⟩ := exists_grid h.admissible.embedded h.admissible.transverse
    h.admissible.axisGeneric h.mem_negEdges h.unshaded
  obtain ⟨f, hf, e⟩ := h.exists_fineChain hG hc
  obtain ⟨f', hf', e'⟩ := h.exists_fineChain hG hc'
  simpa using h.midRel_trans hf.chainTo e
    (h.midRel_trans hf'.chainTo (h.midRel_fineChains hf hf') (h.midRel_symm e')) [] [] rfl rfl

end EdgeContext

end PolyLink
