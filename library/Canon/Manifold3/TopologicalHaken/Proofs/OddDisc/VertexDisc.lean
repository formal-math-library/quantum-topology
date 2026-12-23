/-
Layerings over the flows of a complex with a labelling with even involutions.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.FlowLift
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Key

/-!
# Layerings of patterns in a complex with a disc labelling

The flows of least support of an acyclic pattern lift also when the complex is not exact but has a
disc labelling, and layerings over the lifts are then built as over an exact complex.

## Main results

* `NormalSurfaces.Haken.exists_layering_of_discLabelling`.

This file contains auxiliary lemmas only.
-/

open Canon Canon.TetraComplex Canon.TetraComplex.Pattern

namespace NormalSurfaces.Haken

variable {V G : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern} [Group G]
  {a : V → V → G} {M U : Finset (Finset (Finset V))}
  {z : Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2}

/-- An essential pattern has a point on a boundary triangle. -/
theorem exists_boundary_incidence
    (hS : P.IsEssential M U) (hM : K.HasEqualParity M) (hne : M.Nonempty) :
    ∃ F x, P.IsIncidence F x ∧ K.IsBoundaryTriangle F := by
  obtain ⟨μ, hμ⟩ := hne
  have h1 : P.countOn μ ≠ 0 := fun h => by simpa [h] using hS.odd μ hμ
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h1)
  obtain ⟨hxp, hxe⟩ := Finset.mem_filter.1 hx
  obtain ⟨F, hF, hF1⟩ := hM.isBoundaryEdge μ hμ _ hxe
  exact ⟨F, x, isIncidence_of_mem_trianglesAt hxp hF, (Finset.mem_filter.1 hF).1, hF1⟩

omit [LinearOrder V] in
/-- Equal facings of the two chosen points of a gap are opposite sides. -/
theorem coor_add_eq_one_of_facing_eq {t : Finset V × ℤ → ZMod 2}
    {u : (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2} {g : (Finset V × ℤ) × (Finset V × ℤ)}
    (h : facing t u 1 g = facing t u 0 g) : t g.1 + t g.2 = 1 := by
  simp only [facing, liftPoint, chosen] at h
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (u g) with e | e <;>
    simp only [e, add_zero, zero_add, one_ne_zero, if_true, if_false,
      (show (1 : ZMod 2) + 1 = 0 from rfl)] at h <;>
    revert h <;> generalize t g.1 = p, t g.2 = q <;> revert p q <;> decide

open Classical in
/-- Gaps on different sides never choose one point when every point is the side of one gap. -/
theorem liftPoint_ne {t : Finset V × ℤ → ZMod 2} (ht : P.IsCoorientation t) (hR : P.IsReduced)
    (hz : P.IsMinimalFlow z) (hdis : ∀ F g, z F g ≠ 0 → t g.1 + t g.2 = 1)
    {u : (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2} :
    ∀ c d : ZMod 2, c ≠ d → ∀ g ∈ P.nodes z, ∀ h ∈ P.nodes z,
      liftPoint u c h ≠ liftPoint u d g := by
  have hzf := hz.1
  have hside : ∀ g c, g.1 = liftPoint u c g ∨ g.2 = liftPoint u c g := fun g c => by
    unfold liftPoint chosen
    split_ifs <;> simp
  intro c d hcd g hg h hh he
  obtain ⟨F, hF⟩ := (mem_nodes hzf).1 hg
  obtain ⟨G, hG⟩ := (mem_nodes hzf).1 hh
  obtain rfl := eq_of_side ht hR hz hdis hG hF (hside h c) (he ▸ hside g d)
  have hlt := (isAdjacent_gap (Finset.mem_filter.1 hh).1).ne
  simp only [liftPoint, chosen] at he
  split_ifs at he with e₁ e₂ e₂
  · exact hcd (add_left_cancel (e₁.trans e₂.symm))
  · exact hlt he
  · exact hlt he.symm
  · exact hcd ((by decide : ∀ a c d : ZMod 2, ¬ a + c = 0 → ¬ a + d = 0 → c = d) _ _ _ e₁ e₂)

open Classical in
/-- A region constant at the chosen points vanishes there when its constant is cancelled by the
whole region. -/
theorem apply_liftPoint_eq_zero {u : (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2} {c : ZMod 2}
    {W : Finset V → Finset V × ℤ → ZMod 2} (hW : W ∈ P.regions) {a : ZMod 2}
    (hα : ∀ g ∈ P.nodes z, ∀ s ∈ K.tetsAt g.1.1, W s (liftPoint u c g) = a)
    {k : ZMod 2} (hk : a + k = 0) {g : (Finset V × ℤ) × (Finset V × ℤ)} (hg : g ∈ P.nodes z)
    (s : Finset V) : (if k = 0 then W else W + P.wholeRegion) s (liftPoint u c g) = 0 := by
  obtain ⟨hp, he⟩ := liftPoint_spec (u := u) (Finset.mem_filter.1 hg).1 c
  by_cases hs : s ∈ K.tetsAt g.1.1
  · rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) k with rfl | rfl
    · simpa [hα g hg s hs] using hk
    · simp only [one_ne_zero, if_false]
      rw [add_wholeRegion_apply hp (he.symm ▸ hs), hα g hg s hs, hk]
  · have hreg : (if k = 0 then W else W + P.wholeRegion) ∈ P.regions := by
      split_ifs
      exacts [hW, add_mem hW wholeRegion_mem]
    refine hreg.1 s _ (not_and_or.1 fun h => hs ?_)
    exact Finset.mem_filter.2 ⟨h.1, he ▸ (Finset.mem_filter.1 h.2).2⟩

open Classical in
/-- The sum of two regions is that of their complements. -/
theorem add_wholeRegion_add_add_wholeRegion (X Y : Finset V → Finset V × ℤ → ZMod 2) :
    X + P.wholeRegion + (Y + P.wholeRegion) = X + Y :=
  funext fun s => funext fun x =>
    (add_add_add_comm _ _ _ _).trans (by simp [CharTwo.add_self_eq_zero])

open Classical in
/-- Over every flow of least support there is a layering with regions complementary at the
meridians, and either its complement is one too or its two regions are disjoint. -/
theorem exists_layering_of_discLabelling (hK : K.IsPseudoManifold) {ε : Finset V → ZMod 2}
    (hε : K.IsOrientation ε) (ha : IsDiscLabelling K a) (hM : K.HasEqualParity M) (hne : M.Nonempty)
    (hS : P.IsEssential M U) (hR : P.IsReduced) (hc : P.IsConnected)
    (hz : P.IsMinimalFlow z) :
    ∃ L : P.Layering, L.flow = z ∧ L.IsComplementary M ∧
      ((∃ L' : P.Layering, L'.flow = z ∧ L'.lift = L.lift ∧ L'.IsComplementary M ∧
          ∀ c, L'.region c = L.region c + P.wholeRegion) ∨
        ∀ s x, L.region 0 s x = 0 ∨ L.region 1 s x = 0) := by
  obtain ⟨t, ht⟩ := exists_coorientation hS.isAcyclic
  obtain ⟨p, hp⟩ := exists_isGapPotential hK hS.isAcyclic hc (exists_boundary_incidence hS hM hne)
    ha.labelling
  obtain ⟨u, hu⟩ := exists_flowLift hK hε ha hS.isAcyclic hR hp ht hz
  obtain ⟨X, hX, Y, hY, hfX, hfY, hcompl⟩ := hS.exists_regions hK hM hne hR hc hz hu
  have hzf := hz.1
  have whole : ∀ F x, P.IsIncidence F x → ¬ K.IsBoundaryTriangle F →
      P.frontier P.wholeRegion F x = 0 := fun F x hi hb => by
    rw [frontier_wholeRegion hK hi, if_neg hb]
  let X' := X + P.wholeRegion
  let Y' := Y + P.wholeRegion
  let member (k : ZMod 2) : (Finset V → Finset V × ℤ → ZMod 2) ×
      (Finset V → Finset V × ℤ → ZMod 2) := if k = 0 then (X, Y) else (X', Y')
  have hmember : ∀ k, (member k).1 ∈ P.regions ∧ (member k).2 ∈ P.regions ∧
      (∀ F x, P.IsIncidence F x → ¬ K.IsBoundaryTriangle F →
        P.frontier (member k).1 F x = P.pushFlow u 0 z F x) ∧
      (∀ F x, P.IsIncidence F x → ¬ K.IsBoundaryTriangle F →
        P.frontier (member k).2 F x = P.pushFlow u 1 z F x) ∧
      ∀ μ ∈ M, ∀ t : Finset V → Finset V, (∀ e ∈ μ, t e ∈ K.tetsAt e) →
        ∑ e ∈ μ, P.edgeTotal ((member k).1 + (member k).2) (t e) e = 1 := by
    intro k
    simp only [member]
    split_ifs
    · exact ⟨hX, hY, hfX, hfY, hcompl⟩
    · exact ⟨add_mem hX wholeRegion_mem, add_mem hY wholeRegion_mem,
        fun F x hi hb => by simp [X', hfX F x hi hb, whole F x hi hb],
        fun F x hi hb => by simp [Y', hfY F x hi hb, whole F x hi hb],
        fun μ hμ τ hτ => by rw [add_wholeRegion_add_add_wholeRegion]; exact hcompl μ hμ τ hτ⟩
  let mk (k η : ZMod 2)
      (h₁ : ∀ g ∈ P.nodes z, facing t u 0 g = η ∨ ∀ s, (member k).2 s (liftPoint u 0 g) = 0)
      (h₂ : ∀ g ∈ P.nodes z, facing t u 1 g = η + 1 ∨ ∀ s, (member k).1 s (liftPoint u 1 g) = 0) :
      P.Layering :=
    { flow := z, lift := u, coor := t, fst := (member k).1, snd := (member k).2, push := η
      isPseudoManifold := hK, isReduced := hR, isMinimalFlow := hz, isLift := hu
      isCoorientation := ht, fst_mem := (hmember k).1, snd_mem := (hmember k).2.1
      frontier_fst := (hmember k).2.2.1, frontier_snd := (hmember k).2.2.2.1
      nearest_fst := h₁, nearest_snd := h₂ }
  have reg0 : ∀ k η h₁ h₂, (mk k η h₁ h₂).region 0 = (member k).1 := fun _ _ _ _ => if_pos rfl
  have reg1 : ∀ k η h₁ h₂, (mk k η h₁ h₂).region 1 = (member k).2 := fun _ _ _ _ =>
    if_neg one_ne_zero
  have mk_compl : ∀ k η h₁ h₂, (mk k η h₁ h₂).IsComplementary M := fun k η h₁ h₂ => by
    intro μ hμ τ hτ
    rw [reg0, reg1]
    exact (hmember k).2.2.2.2 μ hμ τ hτ
  have pair : ∀ η₀ η₁ a b c d, ∃ L : P.Layering, L.flow = z ∧ L.IsComplementary M ∧
      ((∃ L' : P.Layering, L'.flow = z ∧ L'.lift = L.lift ∧ L'.IsComplementary M ∧
          ∀ c, L'.region c = L.region c + P.wholeRegion) ∨
        ∀ s x, L.region 0 s x = 0 ∨ L.region 1 s x = 0) := fun η₀ η₁ a b c d =>
    ⟨mk 0 η₀ a b, rfl, mk_compl _ _ _ _, Or.inl ⟨mk 1 η₁ c d, rfl, rfl, mk_compl _ _ _ _,
      fun e => by
        rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) e with rfl | rfl
        · rw [reg0, reg0]; rfl
        · rw [reg1, reg1]; rfl⟩⟩
  obtain ⟨g₀, hg₀⟩ := hz.nodes_nonempty
  have hfc : ∀ c, ∀ g ∈ P.nodes z, facing t u c g = facing t u c g₀ := fun c g hg =>
    facing_eq hz hR ht hu c hg hg₀
  by_cases hτ : facing t u 1 g₀ = facing t u 0 g₀ + 1
  · exact pair (facing t u 0 g₀) (facing t u 0 g₀) (fun g hg => Or.inl (hfc 0 g hg))
      (fun g hg => Or.inl ((hfc 1 g hg).trans hτ)) (fun g hg => Or.inl (hfc 0 g hg))
      (fun g hg => Or.inl ((hfc 1 g hg).trans hτ))
  -- otherwise every point is the side of one gap at most
  have hsame : facing t u 1 g₀ = facing t u 0 g₀ :=
    (by decide : ∀ a b : ZMod 2, a ≠ b + 1 → a = b) _ _ hτ
  have hdis : ∀ F g, z F g ≠ 0 → t g.1 + t g.2 = 1 := fun F g hne => by
    have hg := (mem_nodes hzf).2 ⟨F, hne⟩
    exact coor_add_eq_one_of_facing_eq ((hfc 1 g hg).trans (hsame.trans (hfc 0 g hg).symm))
  have hsep := liftPoint_ne (u := u) ht hR hz hdis
  obtain ⟨a, hα⟩ := eq_on_lift hK hz hu (hsep 0 1 (by decide)) hX hfX
  obtain ⟨b, hb⟩ := eq_on_lift hK hz hu (hsep 1 0 (by decide)) hY hfY
  have zeroX : ∀ k, a + k = 0 → ∀ g ∈ P.nodes z, ∀ s, (member k).1 s (liftPoint u 1 g) = 0 :=
    fun k hk g hg s => by
      have := apply_liftPoint_eq_zero hX hα hk hg s
      by_cases h : k = 0 <;> simpa [member, X', h] using this
  have zeroY : ∀ k, b + k = 0 → ∀ g ∈ P.nodes z, ∀ s, (member k).2 s (liftPoint u 0 g) = 0 :=
    fun k hk g hg s => by
      have := apply_liftPoint_eq_zero hY hb hk hg s
      by_cases h : k = 0 <;> simpa [member, Y', h] using this
  set η := facing t u 0 g₀
  have p₁ : ∀ k, a + k = 0 → (∀ g ∈ P.nodes z, facing t u 0 g = η ∨
      ∀ s, (member k).2 s (liftPoint u 0 g) = 0) ∧ ∀ g ∈ P.nodes z, facing t u 1 g = η + 1 ∨
      ∀ s, (member k).1 s (liftPoint u 1 g) = 0 :=
    fun k hk => ⟨fun g hg => Or.inl (hfc 0 g hg), fun g hg => Or.inr (zeroX k hk g hg)⟩
  have p₂ : ∀ k, b + k = 0 → (∀ g ∈ P.nodes z, facing t u 0 g = η + 1 ∨
      ∀ s, (member k).2 s (liftPoint u 0 g) = 0) ∧ ∀ g ∈ P.nodes z, facing t u 1 g = η + 1 + 1 ∨
      ∀ s, (member k).1 s (liftPoint u 1 g) = 0 :=
    fun k hk => ⟨fun g hg => Or.inr (zeroY k hk g hg), fun g hg => Or.inl (((hfc 1 g hg).trans
      hsame).trans ((by decide : ∀ x : ZMod 2, x = x + 1 + 1) η))⟩
  rcases (by decide : ∀ a b : ZMod 2, a + 0 = 0 ∧ b + 1 = 0 ∨ b + 0 = 0 ∧ a + 1 = 0 ∨ a = b) a b
    with ⟨h, h'⟩ | ⟨h, h'⟩ | hab
  · exact pair η (η + 1) (p₁ 0 h).1 (p₁ 0 h).2 (p₂ 1 h').1 (p₂ 1 h').2
  · exact pair (η + 1) η (p₂ 0 h).1 (p₂ 0 h).2 (p₁ 1 h').1 (p₁ 1 h').2
  · have hk : a + a = 0 := CharTwo.add_self_eq_zero a
    refine ⟨mk a η (p₁ a hk).1 (p₁ a hk).2, rfl, mk_compl _ _ _ _, Or.inr fun s x => ?_⟩
    rw [reg0, reg1]
    exact disjoint_of_eq_zero_on_lift hK hc hz (hmember a).1 (hmember a).2.1 (hmember a).2.2.1
      (hmember a).2.2.2.1 (fun g hg s _ => zeroX a hk g hg s)
      (fun g hg s _ => zeroY a (hab ▸ hk) g hg s) s x

end NormalSurfaces.Haken
