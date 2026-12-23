/-
Lists of slabs between chosen heights and their refinements, for the locality of skein
categories in Cooke, Excision of skein categories and factorisation homology.
-/
import Canon.Lemmas.RibbonGraph.Surface.Locality.Value

/-!
# Common refinements of lists of slabs

Between finitely many heights with slabs over members there is a list of slabs through all of
them, and it refines every list of slabs at some of these heights whose members contain the new
ones.

## Main definitions

* `RibbonGraphB.slabs`: the slabs of a list, with their two ends.

## Main statements

* `RibbonGraphB.SurfaceDiagram.exists_isSlabList`
* `RibbonGraphB.SurfaceDiagram.IsSlabList.refines_of_slabs`
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {M : Type*} [TopologicalSpace M]

/-- The slabs of a list that starts at `a`: lower end, open subset and upper end. -/
def slabs : ℝ → List (Opens M × ℝ) → List (ℝ × Opens M × ℝ)
  | _, [] => []
  | a, (W, c) :: l => (a, W, c) :: slabs c l

/-- The slabs of a list split at each of its heights. -/
theorem slabs_split {c : ℝ} : ∀ (l₁ : List (Opens M × ℝ)) (a : ℝ) (W : Opens M)
    (l₂ : List (Opens M × ℝ)),
    slabs a (l₁ ++ (W, c) :: l₂) = slabs a (l₁ ++ [(W, c)]) ++ slabs c l₂
  | [], _, _, _ => rfl
  | (_, _) :: l₁, _, W, l₂ => congrArg (List.cons _) (slabs_split l₁ _ W l₂)

/-- Every entry of a list is the upper part of one of its slabs. -/
theorem exists_mem_slabs : ∀ (l : List (Opens M × ℝ)) (a : ℝ) {p : Opens M × ℝ}, p ∈ l →
    ∃ t ∈ slabs a l, t.2 = p
  | (W, c) :: l, a, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨t, ht, e⟩ := exists_mem_slabs l c hp
      exact ⟨t, List.mem_cons_of_mem _ ht, e⟩

/-- The upper part of a slab is an entry of the list. -/
theorem mem_of_mem_slabs : ∀ (l : List (Opens M × ℝ)) (a : ℝ) {t : ℝ × Opens M × ℝ},
    t ∈ slabs a l → t.2 ∈ l
  | (W, c) :: l, a, t, ht => by
    rcases List.mem_cons.1 ht with rfl | ht
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_mem_slabs l c ht)

/-- Refinement is kept when the heights are moved. -/
theorem SlabRefines.map (σ : ℝ → ℝ) : ∀ {l l' : List (Opens M × ℝ)}, SlabRefines l l' →
    SlabRefines (l.map (Prod.map id σ)) (l'.map (Prod.map id σ))
  | [], _, h => by
    obtain rfl := h
    rfl
  | (W, c) :: _, _, ⟨l₁, W', l₂, e, hle, h⟩ =>
    ⟨l₁.map (Prod.map id σ), W', l₂.map (Prod.map id σ), by simp [e], fun p hp => by
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        exact hle q (List.mem_append_left _ hq)
      · rw [List.mem_singleton.1 hp]
        exact hle (W', c) (List.mem_append_right _ List.mem_cons_self), SlabRefines.map σ h⟩

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U : Opens M}
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {S : SurfaceDiagram U A B} {P : Opens M → Prop}
  {Q : ℝ → Prop}

namespace SurfaceDiagram

/-- The slabs of a list of slabs. -/
theorem IsSlabList.of_mem_slabs : ∀ {l : List (Opens M × ℝ)} {a b : ℝ},
    S.IsSlabList P Q a l b → ∀ {t}, t ∈ slabs a l → P t.2.1 ∧ a ≤ t.1 ∧ t.1 < t.2.2 ∧
      t.2.2 ≤ b ∧ 0 ≤ t.1 ∧ t.2.2 ≤ 1 ∧ Q t.1 ∧ Q t.2.2 ∧
      ∀ x ∈ S.support, x.2 ∈ Icc t.1 t.2.2 → x.1 ∈ t.2.1
  | (W, c) :: l, a, b, ⟨h1, h2, h3, h4, h5, h6, h7, h⟩, t, ht => by
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨h1, le_rfl, h3, h.le, h2, h4, h5, h6, h7⟩
    · obtain ⟨g1, g2, g⟩ := IsSlabList.of_mem_slabs h ht
      exact ⟨g1, h3.le.trans g2, g⟩

/-- **Existence of lists of slabs.** Between finitely many heights with the property, with slabs
over members between successive ones, there is a list of slabs through all of them. -/
theorem exists_isSlabList (L : Finset ℝ) (R : ℝ → Opens M → ℝ → Prop)
    (hL : ∀ h ∈ L, h ∈ Icc (0 : ℝ) 1 ∧ Q h)
    (hstep : ∀ h ∈ L, ∀ h' ∈ L, h < h' → (∀ x ∈ L, x ∉ Ioo h h') →
      ∃ W, P W ∧ (∀ x ∈ S.support, x.2 ∈ Icc h h' → x.1 ∈ W) ∧ R h W h')
    {a b : ℝ} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≤ b) :
    ∃ l, S.IsSlabList P Q a l b ∧ (∀ t ∈ slabs a l, R t.1 t.2.1 t.2.2) ∧
      ∀ h ∈ L, a < h → h ≤ b → ∃ W, (W, h) ∈ l := by
  classical
  induction hn : (L.filter fun x => a < x ∧ x ≤ b).card using Nat.strong_induction_on
    generalizing a with
  | _ n ih =>
    rcases hab.eq_or_lt with rfl | hlt
    · exact ⟨[], rfl, fun t ht => (List.not_mem_nil ht).elim,
        fun h _ h1 h2 => absurd (h1.trans_le h2) (lt_irrefl _)⟩
    set N := L.filter fun x => a < x ∧ x ≤ b with hN
    have hne : N.Nonempty := ⟨b, Finset.mem_filter.2 ⟨hb, hlt, le_rfl⟩⟩
    set c := N.min' hne with hc
    obtain ⟨hcL, hac, hcb⟩ := Finset.mem_filter.1 (N.min'_mem hne)
    have hgap : ∀ x ∈ L, x ∉ Ioo a c := fun x hx hxI =>
      absurd (N.min'_le x (Finset.mem_filter.2 ⟨hx, hxI.1, (hxI.2.le.trans hcb)⟩))
        (not_le.2 hxI.2)
    obtain ⟨W, hW, hover, hR⟩ := hstep a ha c hcL hac hgap
    have hcard : (L.filter fun x => c < x ∧ x ≤ b).card < n := by
      rw [← hn]
      refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
      · obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hx
        exact Finset.mem_filter.2 ⟨h1, hac.trans h2, h3⟩
      · exact lt_irrefl c (Finset.mem_filter.1 (hsub (Finset.mem_filter.2 ⟨hcL, hac, hcb⟩))).2.1
    obtain ⟨l, hl, hlR, hlL⟩ := ih _ hcard hcL hcb rfl
    refine ⟨(W, c) :: l, ⟨hW, (hL a ha).1.1, hac, (hL c hcL).1.2, (hL a ha).2, (hL c hcL).2,
      hover, hl⟩, fun t ht => ?_, fun h hh h1 h2 => ?_⟩
    · rcases List.mem_cons.1 ht with rfl | ht
      · exact hR
      · exact hlR t ht
    · rcases lt_trichotomy c h with hch | rfl | hch
      · obtain ⟨W', hW'⟩ := hlL h hh hch h2
        exact ⟨W', List.mem_cons_of_mem _ hW'⟩
      · exact ⟨W, List.mem_cons_self⟩
      · exact absurd ⟨h1, hch⟩ (hgap h hh)

/-- **A criterion for refinement.** A list of slabs through all the heights of another one refines
it when each of its members lies in the members of the slabs that contain its slab. -/
theorem IsSlabList.refines_of_slabs {Q' : ℝ → Prop} :
    ∀ {l l' : List (Opens M × ℝ)} {a b : ℝ}, S.IsSlabList P Q a l b →
      S.IsSlabList P Q' a l' b → (∀ p ∈ l, ∃ W, (W, p.2) ∈ l') →
      (∀ t ∈ slabs a l, ∀ t' ∈ slabs a l', t.1 ≤ t'.1 → t'.2.2 ≤ t.2.2 → t'.2.1 ≤ t.2.1) →
      SlabRefines l l'
  | [], l', a, b, h, h', _, _ => by
    obtain rfl : a = b := h
    cases l' with
    | nil => rfl
    | cons p l' => exact absurd h'.lt (lt_irrefl _)
  | (W, c) :: l, l', a, b, h, h', hmem, hle => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, hl⟩ := h
    obtain ⟨W', hW'⟩ := hmem (W, c) List.mem_cons_self
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hW'
    obtain ⟨hl₁, hl₂⟩ := h'.split
    refine ⟨l₁, W', l₂, rfl, fun p hp => ?_,
      IsSlabList.refines_of_slabs hl hl₂ (fun p hp => ?_) fun t ht t' ht' => ?_⟩
    · obtain ⟨t', ht', rfl⟩ := exists_mem_slabs _ a hp
      obtain ⟨-, g2, -, g4, -⟩ := hl₁.of_mem_slabs ht'
      exact hle _ List.mem_cons_self t' (slabs_split l₁ a W' l₂ ▸ List.mem_append_left _ ht') g2 g4
    · obtain ⟨t, ht, rfl⟩ := exists_mem_slabs _ c hp
      obtain ⟨-, g2, g3, -⟩ := hl.of_mem_slabs ht
      obtain ⟨V, hV⟩ := hmem t.2 (List.mem_cons_of_mem _ hp)
      refine ⟨V, ?_⟩
      rcases List.mem_append.1 hV with hV | hV
      · obtain ⟨t', ht', e⟩ := exists_mem_slabs _ a (List.mem_append_left [(W', c)] hV)
        have g4 := (hl₁.of_mem_slabs ht').2.2.2.1
        rw [e] at g4
        exact absurd (g2.trans_lt g3) (not_lt.2 g4)
      · rcases List.mem_cons.1 hV with hV | hV
        · exact absurd (g2.trans_lt g3) (by rw [(Prod.ext_iff.1 hV).2]; exact lt_irrefl _)
        · exact hV
    · exact hle t (List.mem_cons_of_mem _ ht) t' (slabs_split l₁ a W' l₂ ▸ List.mem_append_right _ ht')

/-- A list of slabs covers the heights from its start to its end. -/
theorem IsSlabList.cover : ∀ {l : List (Opens M × ℝ)} {a b : ℝ}, S.IsSlabList P Q a l b →
    l ≠ [] → ∀ h ∈ Icc a b, ∃ t ∈ slabs a l, h ∈ Icc t.1 t.2.2
  | (W, c) :: l, a, b, ⟨_, _, _, _, _, _, _, hl⟩, _, h, hh => by
    rcases le_or_gt h c with hc | hc
    · exact ⟨_, List.mem_cons_self, hh.1, hc⟩
    · cases l with
      | nil => exact absurd (show h ≤ c from (show c = b from hl) ▸ hh.2) (not_le.2 hc)
      | cons p l =>
        obtain ⟨t, ht, htI⟩ := IsSlabList.cover hl (List.cons_ne_nil _ _) h ⟨hc.le, hh.2⟩
        exact ⟨t, List.mem_cons_of_mem _ ht, htI⟩

/-- The first and the last end of a non-empty list of slabs are ends of slabs. -/
theorem IsSlabList.exists_ends {l : List (Opens M × ℝ)} {a b : ℝ}
    (h : S.IsSlabList P Q a l b) (hne : l ≠ []) :
    (∃ t ∈ slabs a l, t.1 = a) ∧ ∃ t ∈ slabs a l, t.2.2 = b := by
  refine ⟨?_, ?_⟩
  · cases l with
    | nil => exact absurd rfl hne
    | cons p l => exact ⟨_, List.mem_cons_self, rfl⟩
  · obtain ⟨t, ht, htI⟩ := h.cover hne b ⟨h.le, le_rfl⟩
    exact ⟨t, ht, le_antisymm (h.of_mem_slabs ht).2.2.2.1 htI.2⟩

/-- The slabs of a refined list are covered by slabs of the refinement with smaller members, and
their ends are ends of these. -/
theorem IsSlabList.exists_slab_of_refines : ∀ {l₀ l : List (Opens M × ℝ)} {a b : ℝ},
    S.IsSlabList P Q a l b → SlabRefines l₀ l → ∀ t ∈ slabs a l₀,
      t.1 < t.2.2 ∧ (∃ t' ∈ slabs a l, t'.1 = t.1) ∧ (∃ t' ∈ slabs a l, t'.2.2 = t.2.2) ∧
        ∀ h ∈ Icc t.1 t.2.2, ∃ t' ∈ slabs a l, h ∈ Icc t'.1 t'.2.2 ∧ t'.2.1 ≤ t.2.1
  | (W, c) :: l₀, _, a, b, hl, ⟨l₁, W', l₂, e, hle, hr⟩, t, ht => by
    subst e
    obtain ⟨h₁, h₂⟩ := hl.split
    have hsub₁ : ∀ t' ∈ slabs a (l₁ ++ [(W', c)]), t' ∈ slabs a (l₁ ++ (W', c) :: l₂) :=
      fun t' h => slabs_split l₁ a W' l₂ ▸ List.mem_append_left _ h
    have hsub₂ : ∀ t' ∈ slabs c l₂, t' ∈ slabs a (l₁ ++ (W', c) :: l₂) :=
      fun t' h => slabs_split l₁ a W' l₂ ▸ List.mem_append_right _ h
    rcases List.mem_cons.1 ht with rfl | ht
    · have hne : l₁ ++ [(W', c)] ≠ [] := by simp
      obtain ⟨⟨u, hu, eu⟩, ⟨v, hv, ev⟩⟩ := h₁.exists_ends hne
      obtain ⟨-, g1, g2, g3, -⟩ := h₁.of_mem_slabs hu
      refine ⟨(g1.trans_lt g2).trans_le g3, ⟨u, hsub₁ u hu, eu⟩, ⟨v, hsub₁ v hv, ev⟩,
        fun h hh => ?_⟩
      obtain ⟨t', ht', htI⟩ := h₁.cover hne h hh
      exact ⟨t', hsub₁ t' ht', htI, hle _ (mem_of_mem_slabs _ a ht')⟩
    · obtain ⟨g0, ⟨u, hu, eu⟩, ⟨v, hv, ev⟩, g⟩ := IsSlabList.exists_slab_of_refines h₂ hr t ht
      exact ⟨g0, ⟨u, hsub₂ u hu, eu⟩, ⟨v, hsub₂ v hv, ev⟩, fun h hh =>
        let ⟨t', ht', e⟩ := g h hh
        ⟨t', hsub₂ t' ht', e⟩⟩

/-- A list refined by a list of slabs is a list of slabs. -/
theorem IsSlabList.of_refines : ∀ {l₀ l : List (Opens M × ℝ)} {a b : ℝ},
    S.IsSlabList P Q a l b → SlabRefines l₀ l → (∀ p ∈ l₀, P p.1) → S.IsSlabList P Q a l₀ b
  | [], _, a, b, hl, hr, _ => by
    obtain rfl := hr
    exact hl
  | (W, c) :: l₀, _, a, b, hl, ⟨l₁, W', l₂, e, hle, hr⟩, hm => by
    subst e
    obtain ⟨h₁, h₂⟩ := hl.split
    have hne : l₁ ++ [(W', c)] ≠ [] := by simp
    obtain ⟨⟨u, hu, eu⟩, ⟨v, hv, ev⟩⟩ := h₁.exists_ends hne
    obtain ⟨-, g1, g2, g3, g4, -, g6, -⟩ := h₁.of_mem_slabs hu
    obtain ⟨-, -, -, -, -, f5, -, f7, -⟩ := h₁.of_mem_slabs hv
    refine ⟨hm _ List.mem_cons_self, eu ▸ g4, (g1.trans_lt g2).trans_le g3, ev ▸ f5, eu ▸ g6,
      ev ▸ f7, fun x hx hxI => ?_, IsSlabList.of_refines h₂ hr
        fun p hp => hm p (List.mem_cons_of_mem _ hp)⟩
    obtain ⟨t', ht', htI⟩ := h₁.cover hne _ hxI
    exact hle _ (mem_of_mem_slabs _ a ht') ((h₁.of_mem_slabs ht').2.2.2.2.2.2.2.2 x hx htI)

/-- A property of the ends may be weakened. -/
theorem IsSlabList.mono {Q' : ℝ → Prop} (hQ : ∀ h, Q h → Q' h) :
    ∀ {l : List (Opens M × ℝ)} {a b : ℝ}, S.IsSlabList P Q a l b → S.IsSlabList P Q' a l b
  | [], _, _, h => h
  | _ :: _, _, _, ⟨h1, h2, h3, h4, h5, h6, h7, h⟩ =>
    ⟨h1, h2, h3, h4, hQ _ h5, hQ _ h6, h7, IsSlabList.mono hQ h⟩

end SurfaceDiagram

end RibbonGraphB

end
