import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.CriticalBox
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.PushDown
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.RelativeVanishing

/-!
# Relative two-cycles of sublevels

Passing a value without critical points adds no relative two-cycle to a sublevel, a critical
point of index two adds at most one, and one of another index none. So a closed cochain vanishing
on relative cycles below `s` vanishes on those below `t` as soon as it does on one cycle for each
critical point of index two in between.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  {g : M → ℝ} {F B O : Set M} {a : SingularSimplex M 2 → ℝ}

/-- Below an interval of regular values nothing changes. -/
theorem vanishesOnRelCycles_of_regular (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) (hF : IsClosed F)
    (hkeep : ∀ Φ, IsPush g F Φ → ∀ x ∈ B, ∀ u, Φ (x, u) ∈ B) {s t : ℝ} (hst : s ≤ t)
    (hO : {x | g x < t} ⊆ O)
    (hreg : ∀ x, g x ∈ Ico s t → x ∉ F ∧ I.IsInteriorPoint x ∧ ¬ IsCriticalPoint I g x)
    (ha : IsClosedOn a O) (hB : ∀ σ : SingularSimplex M 2, range σ ⊆ B → a σ = 0)
    (hs : VanishesOnRelCycles a B {x | g x < s}) : VanishesOnRelCycles a B {x | g x < t} := by
  let A := {u | u ∈ Icc s t ∧ VanishesOnRelCycles a B {x | g x < u}}
  have hA : s ∈ A := ⟨left_mem_Icc.2 hst, hs⟩
  have hAb : BddAbove A := ⟨t, fun u hu ↦ hu.1.2⟩
  set c := sSup A
  have hsc : s ≤ c := le_csSup hAb hA
  have hct : c ≤ t := csSup_le ⟨s, hA⟩ fun u hu ↦ hu.1.2
  have hc : VanishesOnRelCycles a B {x | g x < c} := by
    refine .of_isCompact fun C hC hCc ↦ ?_
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exact hs.mono (empty_subset _)
    obtain ⟨x₀, hx₀, hmax⟩ := hC.exists_isMaxOn hne hg.continuous.continuousOn
    obtain ⟨u, hu, hxu⟩ := exists_lt_of_lt_csSup ⟨s, hA⟩ (show g x₀ < c from hCc hx₀)
    exact hu.2.mono fun x hx ↦ lt_of_le_of_lt (hmax hx) hxu
  rcases hct.eq_or_lt with e | hlt
  · exact e ▸ hc
  obtain ⟨ε, hε, Φ, hΦ, hlow⟩ := exists_push_below hg hF (t := c) (Q := ∅) isOpen_empty
    fun x hx _ ↦ hreg x (by rw [hx]; exact ⟨hsc, hlt⟩)
  have hmem : min (c + ε) t ∈ A := by
    refine ⟨⟨le_min (by linarith) hst, min_le_right _ _⟩, ?_⟩
    exact hc.of_deformation ha hB Φ hΦ.apply_zero
      (fun x hx ↦ ((hlow x ((show g x < _ from hx).trans_le (min_le_left _ _)))).resolve_right
        (notMem_empty _))
      (fun x hx u ↦ hO ((hΦ.le x u).trans_lt ((show g x < _ from hx).trans_le (min_le_right _ _))))
      (hkeep Φ hΦ)
  have := le_csSup hAb hmem
  exact absurd this (not_le.2 (lt_min (by linarith) hlt))

open scoped Classical in
/-- One critical point adds at most one relative two-cycle, and only if its index is two. -/
theorem exists_relCycle_of_critical (hg : IsMorseFunction I g) (hF : IsClosed F)
    (hkeep : ∀ Φ, IsPush g F Φ → ∀ x ∈ B, ∀ u, Φ (x, u) ∈ B) {x₀ : M}
    (hx₀ : IsCriticalPoint I g x₀) {t : ℝ} (ht : g x₀ < t) (hO : {x | g x < t} ⊆ O)
    (hlevel : ∀ x, g x = g x₀ → x ∉ F ∧ I.IsInteriorPoint x ∧ (IsCriticalPoint I g x → x = x₀))
    (hBU : B ⊆ {x | g x < g x₀}) :
    ∃ (u : ℝ) (𝒟 : Finset (singularChains M 2)), g x₀ < u ∧ u ≤ t ∧
      𝒟.card ≤ (if hessianIndex I g x₀ = 2 then 1 else 0) ∧
      (∀ D ∈ 𝒟, D ∈ chainsWithin {x | g x < t} 2 ∧
        singularBoundary M 1 D ∈ chainsWithin B 1) ∧
      ∀ a : SingularSimplex M 2 → ℝ, IsClosedOn a O →
        (∀ σ : SingularSimplex M 2, range σ ⊆ B → a σ = 0) →
        VanishesOnRelCycles a B {x | g x < g x₀} → (∀ D ∈ 𝒟, evalChain a D = 0) →
        VanishesOnRelCycles a B {x | g x < u} := by
  have hopen : ∀ u, IsOpen {x | g x < u} := fun u ↦ isOpen_lt hg.1.continuous continuous_const
  obtain ⟨V, hV, hxV, hVt, hcontr, hne, heq⟩ :=
    exists_criticalBox (hg.2 x₀ hx₀) ((hopen t).mem_nhds ht)
  obtain ⟨ε, hε, Φ, hΦ, hlow⟩ := exists_push_below hg.1 hF (t := g x₀) hV fun x hx hxQ ↦
    ⟨(hlevel x hx).1, (hlevel x hx).2.1, fun hc ↦ hxQ ((hlevel x hx).2.2 hc ▸ hxV)⟩
  set u := min (g x₀ + ε) t
  have hU : {x | g x < g x₀} ∪ V ⊆ {x | g x < t} :=
    union_subset (fun x hx ↦ (show g x < g x₀ from hx).trans ht) hVt
  have finish : ∀ a : SingularSimplex M 2 → ℝ, IsClosedOn a O →
      (∀ σ : SingularSimplex M 2, range σ ⊆ B → a σ = 0) →
      VanishesOnRelCycles a B ({x | g x < g x₀} ∪ V) →
      VanishesOnRelCycles a B {x | g x < u} := fun a ha hB h ↦
    h.of_deformation ha hB Φ hΦ.apply_zero
      (fun x hx ↦ hlow x ((show g x < _ from hx).trans_le (min_le_left _ _)))
      (fun x hx v ↦ hO ((hΦ.le x v).trans_lt ((show g x < _ from hx).trans_le (min_le_right _ _))))
      (hkeep Φ hΦ)
  have hu : g x₀ < u := lt_min (by linarith) ht
  by_cases hi : hessianIndex I g x₀ = 2
  · have := heq hi
    obtain ⟨D, hD, hDB, hDa⟩ :=
      exists_relCycle_union_of_contractible (n := 1) (hopen (g x₀)) hV (hU.trans hO) hBU
    refine ⟨u, {D}, hu, min_le_right _ _, by simp [hi], fun D' hD' ↦ ?_,
      fun a ha hB h hzero ↦ finish a ha hB (hDa a ha h (hzero D (Finset.mem_singleton_self D)))⟩
    obtain rfl := Finset.mem_singleton.1 hD'
    exact ⟨chainsWithin_mono hU hD, hDB⟩
  · have := hne hi
    exact ⟨u, ∅, hu, min_le_right _ _, by simp, by simp, fun a ha hB h _ ↦
      finish a ha hB (h.union_of_contractible ha (hopen (g x₀)) hV (hU.trans hO) hBU)⟩

open scoped Classical in
/-- Between two values the relative two-cycles are spanned by those below and one for each
critical point of index two in between. -/
theorem exists_relCycles_sublevel (hg : IsMorseFunction I g)
    (hfin : {x | IsCriticalPoint I g x}.Finite) (hinj : InjOn g {x | IsCriticalPoint I g x})
    (hF : IsClosed F) (hkeep : ∀ Φ, IsPush g F Φ → ∀ x ∈ B, ∀ u, Φ (x, u) ∈ B) {s t : ℝ}
    (hst : s ≤ t) (hO : {x | g x < t} ⊆ O)
    (hint : ∀ x, g x ∈ Ico s t → x ∉ F ∧ I.IsInteriorPoint x) (hBU : B ⊆ {x | g x < s}) :
    ∃ 𝒟 : Finset (singularChains M 2),
      𝒟.card ≤ {x | IsCriticalPoint I g x ∧ g x ∈ Ico s t ∧ hessianIndex I g x = 2}.ncard ∧
      (∀ D ∈ 𝒟, D ∈ chainsWithin {x | g x < t} 2 ∧
        singularBoundary M 1 D ∈ chainsWithin B 1) ∧
      ∀ a : SingularSimplex M 2 → ℝ, IsClosedOn a O →
        (∀ σ : SingularSimplex M 2, range σ ⊆ B → a σ = 0) →
        VanishesOnRelCycles a B {x | g x < s} → (∀ D ∈ 𝒟, evalChain a D = 0) →
        VanishesOnRelCycles a B {x | g x < t} := by
  induction hn : {x | IsCriticalPoint I g x ∧ g x ∈ Ico s t}.ncard using Nat.strong_induction_on
    generalizing s with
  | _ n ih =>
  subst hn
  set S := {x | IsCriticalPoint I g x ∧ g x ∈ Ico s t}
  have hS : S.Finite := hfin.subset fun x hx ↦ hx.1
  rcases S.eq_empty_or_nonempty with he | hne
  · refine ⟨∅, by simp, by simp, fun a ha hB h _ ↦ vanishesOnRelCycles_of_regular hg.1 hF hkeep hst
      hO (fun x hx ↦ ⟨(hint x hx).1, (hint x hx).2, fun hc ↦ ?_⟩) ha hB h⟩
    exact he.le (show x ∈ S from ⟨hc, hx⟩)
  obtain ⟨x₀, ⟨hc₀, hx₀⟩, hmin⟩ := hS.exists_minimalFor g S hne
  obtain ⟨u, 𝒟₁, hu, hut, hcard₁, hD₁, hspan₁⟩ :=
    exists_relCycle_of_critical hg hF hkeep hc₀ hx₀.2 hO
      (fun x hx ↦ ⟨(hint x (hx ▸ hx₀)).1, (hint x (hx ▸ hx₀)).2, fun hc ↦ hinj hc hc₀ hx⟩)
      fun x hx ↦ (show g x < s from hBU hx).trans_le hx₀.1
  have hlow : ∀ x, g x ∈ Ico s (g x₀) → ¬ IsCriticalPoint I g x := fun x hx hc ↦
    absurd (hmin ⟨hc, hx.1, hx.2.trans hx₀.2⟩ hx.2.le) (not_le.2 hx.2)
  have hsub : {x | IsCriticalPoint I g x ∧ g x ∈ Ico u t} ⊂ S := by
    refine ⟨fun x hx ↦ ⟨hx.1, hx₀.1.trans (hu.le.trans hx.2.1), hx.2.2⟩, fun h ↦ ?_⟩
    exact absurd (h (show x₀ ∈ S from ⟨hc₀, hx₀⟩)).2.1 (not_le.2 hu)
  obtain ⟨𝒟₂, hcard₂, hD₂, hspan₂⟩ := ih _ (ncard_lt_ncard hsub hS) hut
    (fun x hx ↦ hint x ⟨hx₀.1.trans (hu.le.trans hx.1), hx.2⟩)
    (fun x hx ↦ (show g x < s from hBU hx).trans_le (hx₀.1.trans hu.le)) rfl
  refine ⟨𝒟₁ ∪ 𝒟₂, ?_, fun D hD ↦ (Finset.mem_union.1 hD).elim (hD₁ D) (hD₂ D),
    fun a ha hB h hzero ↦ hspan₂ a ha hB ?_ fun D hD ↦ hzero D (Finset.mem_union_right _ hD)⟩
  · refine (Finset.card_union_le _ _).trans ((add_le_add hcard₁ hcard₂).trans ?_)
    have hfin' : {x | IsCriticalPoint I g x ∧ g x ∈ Ico s t ∧ hessianIndex I g x = 2}.Finite :=
      hfin.subset fun x hx ↦ hx.1
    split_ifs with hi
    · rw [add_comm, ← ncard_insert_of_notMem (a := x₀) (fun h ↦ absurd h.2.1.1 (not_le.2 hu))
        (hfin.subset fun x hx ↦ hx.1)]
      refine ncard_le_ncard ?_ hfin'
      rintro x (rfl | hx)
      · exact ⟨hc₀, hx₀, hi⟩
      · exact ⟨hx.1, ⟨hx₀.1.trans (hu.le.trans hx.2.1.1), hx.2.1.2⟩, hx.2.2⟩
    · rw [zero_add]
      exact ncard_le_ncard (fun x hx ↦
        ⟨hx.1, ⟨hx₀.1.trans (hu.le.trans hx.2.1.1), hx.2.1.2⟩, hx.2.2⟩) hfin'
  · refine hspan₁ a ha hB (vanishesOnRelCycles_of_regular hg.1 hF hkeep hx₀.1
      (fun x hx ↦ hO ((show g x < g x₀ from hx).trans hx₀.2))
      (fun x hx ↦ ⟨(hint x ⟨hx.1, hx.2.trans hx₀.2⟩).1, (hint x ⟨hx.1, hx.2.trans hx₀.2⟩).2,
        hlow x hx⟩) ha hB h) fun D hD ↦ hzero D (Finset.mem_union_left _ hD)

end Canon

end
