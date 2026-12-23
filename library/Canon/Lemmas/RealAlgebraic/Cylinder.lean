/-
Cells of a cylinder over a cell.
-/
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# Graphs and bands over a set

Over a subset `C` of a space `X` a finite family of continuous functions cuts the cylinder
`ℝ × C` into graphs and bands.  A band is connected when `C` is, its closure is given by the weak
inequalities over the closure of `C`, it is locally connected at the points of its closure where
`C` is, and a retraction onto the closure of `C` gives one onto the closure of the band.

## Main results

* `RealAlgebraic.isPreconnected_band`, `RealAlgebraic.mem_closure_band`,
  `RealAlgebraic.exists_isPreconnected_inter_band`, `RealAlgebraic.exists_retraction_band`;
* the corresponding results for graphs.
-/

open Set Topology Filter

namespace RealAlgebraic

variable {X : Type*}

/-- The graph of `f` over `C`. -/
def graphCell (f : X → ℝ) (C : Set X) : Set (ℝ × X) :=
  {p | p.2 ∈ C ∧ p.1 = f p.2}

/-- The band over `C` above the functions of `L` and below those of `U`. -/
def band (L U : Finset (X → ℝ)) (C : Set X) : Set (ℝ × X) :=
  {p | p.2 ∈ C ∧ (∀ l ∈ L, l p.2 < p.1) ∧ ∀ h ∈ U, p.1 < h p.2}

theorem mem_band {L U : Finset (X → ℝ)} {C : Set X} {p : ℝ × X} :
    p ∈ band L U C ↔ p.2 ∈ C ∧ (∀ l ∈ L, l p.2 < p.1) ∧ ∀ h ∈ U, p.1 < h p.2 :=
  Iff.rfl

variable [TopologicalSpace X]

/-- The least common upper bound of a point and finitely many continuous functions is
continuous. -/
theorem exists_lub {Y : Type*} [TopologicalSpace Y] {C : Set Y} (F : Finset (Y → ℝ)) {u : Y → ℝ}
    (hu : ContinuousOn u C) (hF : ∀ l ∈ F, ContinuousOn l C) :
    ∃ g : Y → ℝ, ContinuousOn g C ∧ ∀ y, u y ≤ g y ∧ (∀ l ∈ F, l y ≤ g y) ∧
      ∀ b, u y ≤ b → (∀ l ∈ F, l y ≤ b) → g y ≤ b := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨u, hu, fun y => ⟨le_rfl, by simp, fun b hb _ => hb⟩⟩
  | insert a s _ ih =>
    obtain ⟨g, hg, hgs⟩ := ih fun l hl => hF l (Finset.mem_insert_of_mem hl)
    refine ⟨fun y => max (g y) (a y), continuous_max.comp_continuousOn (hg.prodMk (hF a (Finset.mem_insert_self a s))), fun y => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hgs y
    refine ⟨h1.trans (le_max_left _ _), fun l hl => ?_, fun b hb hbl => ?_⟩
    · rcases Finset.mem_insert.1 hl with rfl | hl
      · exact le_max_right _ _
      · exact (h2 l hl).trans (le_max_left _ _)
    · exact max_le (h3 b hb fun l hl => hbl l (Finset.mem_insert_of_mem hl))
        (hbl a (Finset.mem_insert_self a s))

/-- The greatest common lower bound of a point and finitely many continuous functions is
continuous. -/
theorem exists_glb {Y : Type*} [TopologicalSpace Y] {C : Set Y} (F : Finset (Y → ℝ)) {u : Y → ℝ}
    (hu : ContinuousOn u C) (hF : ∀ l ∈ F, ContinuousOn l C) :
    ∃ g : Y → ℝ, ContinuousOn g C ∧ ∀ y, g y ≤ u y ∧ (∀ l ∈ F, g y ≤ l y) ∧
      ∀ b, b ≤ u y → (∀ l ∈ F, b ≤ l y) → b ≤ g y := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨u, hu, fun y => ⟨le_rfl, by simp, fun b hb _ => hb⟩⟩
  | insert a s _ ih =>
    obtain ⟨g, hg, hgs⟩ := ih fun l hl => hF l (Finset.mem_insert_of_mem hl)
    refine ⟨fun y => min (g y) (a y), continuous_min.comp_continuousOn (hg.prodMk (hF a (Finset.mem_insert_self a s))), fun y => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hgs y
    refine ⟨(min_le_left _ _).trans h1, fun l hl => ?_, fun b hb hbl => ?_⟩
    · rcases Finset.mem_insert.1 hl with rfl | hl
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h2 l hl)
    · exact le_min (h3 b hb fun l hl => hbl l (Finset.mem_insert_of_mem hl))
        (hbl a (Finset.mem_insert_self a s))

/-- A band has a continuous section. -/
theorem exists_section {L U : Finset (X → ℝ)} {C : Set X} (hL : ∀ l ∈ L, ContinuousOn l C)
    (hU : ∀ h ∈ U, ContinuousOn h C) (hlt : ∀ s ∈ C, ∀ l ∈ L, ∀ h ∈ U, l s < h s) :
    ∃ m : X → ℝ, ContinuousOn m C ∧ ∀ s ∈ C, (m s, s) ∈ band L U C := by
  by_cases hLe : L.Nonempty
  · obtain ⟨l₀, hl₀⟩ := hLe
    obtain ⟨lo, hlo, hlo'⟩ := exists_lub L (hL l₀ hl₀) hL
    by_cases hUe : U.Nonempty
    · obtain ⟨h₀, hh₀⟩ := hUe
      obtain ⟨hi, hhi, hhi'⟩ := exists_glb U (hU h₀ hh₀) hU
      refine ⟨fun s => (lo s + hi s) / 2, (hlo.add hhi).div_const 2, fun s hs => ?_⟩
      have key : lo s < hi s := by
        obtain ⟨-, -, h3⟩ := hlo' s
        obtain ⟨-, -, k3⟩ := hhi' s
        obtain ⟨a, ha, hamax⟩ := L.exists_max_image (fun l => l s) ⟨l₀, hl₀⟩
        obtain ⟨b, hb, hbmin⟩ := U.exists_min_image (fun l => l s) ⟨h₀, hh₀⟩
        calc lo s ≤ a s := h3 _ (hamax l₀ hl₀) hamax
          _ < b s := hlt s hs a ha b hb
          _ ≤ hi s := k3 _ (hbmin h₀ hh₀) hbmin
      refine ⟨hs, fun l hl => ?_, fun h hh => ?_⟩ <;> dsimp only
      · linarith [(hlo' s).2.1 l hl]
      · linarith [(hhi' s).2.1 h hh]
    · refine ⟨fun s => lo s + 1, hlo.add continuousOn_const,
        fun s hs => ⟨hs, fun l hl => ?_, fun h hh => (hUe ⟨h, hh⟩).elim⟩⟩
      dsimp only
      linarith [(hlo' s).2.1 l hl]
  · by_cases hUe : U.Nonempty
    · obtain ⟨h₀, hh₀⟩ := hUe
      obtain ⟨hi, hhi, hhi'⟩ := exists_glb U (hU h₀ hh₀) hU
      refine ⟨fun s => hi s - 1, hhi.sub continuousOn_const,
        fun s hs => ⟨hs, fun l hl => (hLe ⟨l, hl⟩).elim, fun h hh => ?_⟩⟩
      dsimp only
      linarith [(hhi' s).2.1 h hh]
    · exact ⟨fun _ => 0, continuousOn_const,
        fun s hs => ⟨hs, fun l hl => (hLe ⟨l, hl⟩).elim, fun h hh => (hUe ⟨h, hh⟩).elim⟩⟩

/-- A band over a connected set is connected. -/
theorem isPreconnected_band {L U : Finset (X → ℝ)} {C : Set X} (hC : IsPreconnected C)
    (hL : ∀ l ∈ L, ContinuousOn l C) (hU : ∀ h ∈ U, ContinuousOn h C)
    (hlt : ∀ s ∈ C, ∀ l ∈ L, ∀ h ∈ U, l s < h s) : IsPreconnected (band L U C) := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · convert isPreconnected_empty
    exact eq_empty_of_forall_notMem fun p hp => hp.1
  obtain ⟨m, hm, hmem⟩ := exists_section hL hU hlt
  refine isPreconnected_of_forall (m s₀, s₀) fun p hp => ?_
  have hfibre : IsPreconnected {u : ℝ | (u, p.2) ∈ band L U C} := by
    refine Convex.isPreconnected ?_
    rw [convex_iff_ordConnected]
    refine ⟨fun a ha b hb c hc => ⟨hp.1, fun l hl => ?_, fun h hh => ?_⟩⟩
    · exact lt_of_lt_of_le (ha.2.1 l hl) hc.1
    · exact lt_of_le_of_lt hc.2 (hb.2.2 h hh)
  refine ⟨(fun s => (m s, s)) '' C ∪ (fun u => (u, p.2)) '' {u | (u, p.2) ∈ band L U C},
    union_subset ?_ ?_, Or.inl ⟨s₀, hs₀, rfl⟩, Or.inr ⟨p.1, hp, rfl⟩, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact hmem s hs
  · rintro _ ⟨u, hu, rfl⟩
    exact hu
  · exact IsPreconnected.union' (⟨(m p.2, p.2), ⟨p.2, hp.1, rfl⟩, ⟨m p.2, hmem _ hp.1, rfl⟩⟩)
      (hC.image _ (hm.prodMk continuousOn_id))
      (hfibre.image _ (continuous_id.prodMk continuous_const).continuousOn)

variable {L U : Finset (X → ℝ)} {C : Set X}

/-- Near a point of its closure a band is connected and not empty if its base is. -/
theorem exists_isPreconnected_inter_band (hL : ∀ l ∈ L, ContinuousOn l (closure C))
    (hU : ∀ h ∈ U, ContinuousOn h (closure C)) (hlt : ∀ s ∈ C, ∀ l ∈ L, ∀ h ∈ U, l s < h s)
    {x : X} (hx : x ∈ closure C) {u₀ : ℝ} (hlo : ∀ l ∈ L, l x ≤ u₀) (hhi : ∀ h ∈ U, u₀ ≤ h x)
    {W : Set (ℝ × X)} (hW : W ∈ 𝓝 (u₀, x)) :
    ∃ A : Set X, A ∈ 𝓝 x ∧ ∀ B ∈ 𝓝 x, B ⊆ A →
      ∃ V ∈ 𝓝 (u₀, x), V ⊆ W ∧ (IsPreconnected (B ∩ C) → IsPreconnected (V ∩ band L U C)) ∧
        ((B ∩ C).Nonempty → (V ∩ band L U C).Nonempty) := by
  classical
  rw [nhds_prod_eq] at hW
  obtain ⟨I, hI, A₀, hA₀, hIA⟩ := mem_prod_iff.1 hW
  obtain ⟨ε, hε, hεI⟩ := Metric.mem_nhds_iff.1 hI
  have hnear : ∀ᶠ s in 𝓝[closure C] x,
      (∀ l ∈ L, l s < u₀ + ε) ∧ ∀ h ∈ U, u₀ - ε < h s := by
    refine ((eventually_all_finset L).2 fun l hl => ?_).and
      ((eventually_all_finset U).2 fun h hh => ?_)
    · exact ((hL l hl) x hx).eventually_lt_const (by linarith [hlo l hl])
    · exact ((hU h hh) x hx).eventually_const_lt (by linarith [hhi h hh])
  obtain ⟨A₁, hA₁, hA₁'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hnear
  refine ⟨A₀ ∩ A₁, inter_mem hA₀ hA₁, fun B hB hBA => ?_⟩
  refine ⟨Ioo (u₀ - ε) (u₀ + ε) ×ˢ B,
    prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) hB, fun p hp => hIA ⟨hεI (by
      rw [Real.ball_eq_Ioo]; exact hp.1), (hBA hp.2).1⟩, ?_⟩
  set L' := insert (fun _ : X => u₀ - ε) L with hL'
  set U' := insert (fun _ : X => u₀ + ε) U with hU'
  have heq : Ioo (u₀ - ε) (u₀ + ε) ×ˢ B ∩ band L U C = band L' U' (B ∩ C) := by
    ext p
    simp only [mem_inter_iff, mem_prod, mem_Ioo, mem_band, hL', hU', Finset.forall_mem_insert]
    tauto
  have hc : B ∩ C ⊆ closure C := inter_subset_right.trans subset_closure
  have hL'' : ∀ l ∈ L', ContinuousOn l (B ∩ C) := fun l hl => by
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact continuousOn_const
    · exact (hL l hl).mono hc
  have hU'' : ∀ l ∈ U', ContinuousOn l (B ∩ C) := fun l hl => by
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact continuousOn_const
    · exact (hU l hl).mono hc
  have hlt' : ∀ s ∈ B ∩ C, ∀ l ∈ L', ∀ h ∈ U', l s < h s := fun s hs l hl h hh => by
    obtain ⟨hn1, hn2⟩ := hA₁' ⟨(hBA hs.1).2, subset_closure hs.2⟩
    rcases Finset.mem_insert.1 hl with rfl | hl <;> rcases Finset.mem_insert.1 hh with rfl | hh
    · linarith
    · exact hn2 h hh
    · exact hn1 l hl
    · exact hlt s hs.2 l hl h hh
  rw [heq]
  refine ⟨fun hconn => isPreconnected_band hconn hL'' hU'' hlt', fun hne => ?_⟩
  obtain ⟨m, -, hm⟩ := exists_section hL'' hU'' hlt'
  exact ⟨_, hm _ hne.some_mem⟩

/-- **The closure of a band** is given by the weak inequalities over the closure of the base. -/
theorem mem_closure_band (hL : ∀ l ∈ L, ContinuousOn l (closure C))
    (hU : ∀ h ∈ U, ContinuousOn h (closure C)) (hlt : ∀ s ∈ C, ∀ l ∈ L, ∀ h ∈ U, l s < h s)
    {p : ℝ × X} :
    p ∈ closure (band L U C) ↔
      p.2 ∈ closure C ∧ (∀ l ∈ L, l p.2 ≤ p.1) ∧ ∀ h ∈ U, p.1 ≤ h p.2 := by
  constructor
  · intro hp
    have h2 : p.2 ∈ closure C := map_mem_closure continuous_snd hp fun q hq => hq.1
    have hmaps : MapsTo Prod.snd (band L U C) (closure C) := fun q hq => subset_closure hq.1
    have hne : (𝓝[band L U C] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hp
    have h1 : Tendsto Prod.fst (𝓝[band L U C] p) (𝓝 p.1) :=
      continuous_fst.continuousWithinAt.tendsto
    refine ⟨h2, fun l hl => ?_, fun h hh => ?_⟩
    · refine le_of_tendsto_of_tendsto (((hL l hl) p.2 h2).comp continuous_snd.continuousWithinAt
        hmaps) h1 ?_
      filter_upwards [self_mem_nhdsWithin] with q hq using (hq.2.1 l hl).le
    · refine le_of_tendsto_of_tendsto h1 (((hU h hh) p.2 h2).comp
        continuous_snd.continuousWithinAt hmaps) ?_
      filter_upwards [self_mem_nhdsWithin] with q hq using (hq.2.2 h hh).le
  · rintro ⟨h2, hlo, hhi⟩
    rw [mem_closure_iff_nhds]
    intro W hW
    obtain ⟨A, hA, hA'⟩ := exists_isPreconnected_inter_band hL hU hlt h2 hlo hhi hW
    obtain ⟨V, -, hVW, -, hne⟩ := hA' A hA subset_rfl
    exact (hne (mem_closure_iff_nhds.1 h2 A hA)).mono
      (inter_subset_inter_left _ hVW)

/-- A retraction onto the closure of the base gives one onto the closure of a band. -/
theorem exists_retraction_band (hL : ∀ l ∈ L, ContinuousOn l (closure C))
    (hU : ∀ h ∈ U, ContinuousOn h (closure C)) (hlt : ∀ s ∈ C, ∀ l ∈ L, ∀ h ∈ U, l s < h s)
    {r : X → X} (hr : Continuous r) (hrm : ∀ x, r x ∈ closure C) (hrid : EqOn r id (closure C)) :
    ∃ R : ℝ × X → ℝ × X, Continuous R ∧ (∀ p, R p ∈ closure (band L U C)) ∧
      EqOn R id (closure (band L U C)) := by
  classical
  have hweak : ∀ x ∈ closure C, ∀ l ∈ L, ∀ h ∈ U, l x ≤ h x := fun x hx l hl h hh =>
    have : (𝓝[C] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
    le_of_tendsto_of_tendsto ((hL l hl x hx).mono subset_closure)
      ((hU h hh x hx).mono subset_closure)
      (by filter_upwards [self_mem_nhdsWithin] with s hs using (hlt s hs l hl h hh).le)
  have hc : ∀ F : Finset (X → ℝ), (∀ l ∈ F, ContinuousOn l (closure C)) →
      ∀ l' ∈ F.image (fun l (p : ℝ × X) => l (r p.2)), ContinuousOn l' univ := fun F hF l' hl' => by
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hl'
    exact ((hF l hl).comp_continuous (hr.comp continuous_snd) fun p => hrm p.2).continuousOn
  obtain ⟨g, hg, hg'⟩ := exists_lub (C := univ) _ (u := Prod.fst) continuous_fst.continuousOn
    (hc L hL)
  obtain ⟨v, hv, hv'⟩ := exists_glb (C := univ) _ (u := g) hg (hc U hU)
  simp only [Finset.forall_mem_image] at hg' hv'
  refine ⟨fun p => (v p, r p.2), (continuousOn_univ.1 hv).prodMk (hr.comp continuous_snd),
    fun p => (mem_closure_band hL hU hlt).2 ⟨hrm p.2, fun l hl => ?_, fun h hh => (hv' p).2.1 hh⟩,
    fun p hp => ?_⟩
  · exact (hv' p).2.2 _ ((hg' p).2.1 hl) fun h hh => hweak _ (hrm p.2) l hl h hh
  · obtain ⟨h2, hlo, hhi⟩ := (mem_closure_band hL hU hlt).1 hp
    have hr2 : r p.2 = p.2 := hrid h2
    have hgp : g p = p.1 := le_antisymm
      ((hg' p).2.2 _ le_rfl fun l hl => by rw [hr2]; exact hlo l hl) (hg' p).1
    refine Prod.ext (le_antisymm ((hv' p).1.trans hgp.le) ?_) hr2
    exact (hv' p).2.2 _ hgp.ge fun h hh => by rw [hr2]; exact hhi h hh

variable {f : X → ℝ}

/-- A graph over a connected set is connected. -/
theorem isPreconnected_graphCell (hC : IsPreconnected C) (hf : ContinuousOn f C) :
    IsPreconnected (graphCell f C) := by
  have : graphCell f C = (fun s => (f s, s)) '' C := by
    ext ⟨u, s⟩
    simp [graphCell, eq_comm, and_comm]
  rw [this]
  exact hC.image _ (hf.prodMk continuousOn_id)

/-- The closure of a graph of a function continuous on the closure of the base. -/
theorem mem_closure_graphCell (hf : ContinuousOn f (closure C)) {p : ℝ × X} :
    p ∈ closure (graphCell f C) ↔ p.2 ∈ closure C ∧ p.1 = f p.2 := by
  constructor
  · intro hp
    have h2 : p.2 ∈ closure C := map_mem_closure continuous_snd hp fun q hq => hq.1
    have hne : (𝓝[graphCell f C] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hp
    have h1 : Tendsto Prod.fst (𝓝[graphCell f C] p) (𝓝 p.1) :=
      continuous_fst.continuousWithinAt.tendsto
    refine ⟨h2, tendsto_nhds_unique h1 ?_⟩
    refine ((hf p.2 h2).comp continuous_snd.continuousWithinAt
      fun q hq => subset_closure hq.1).tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq using hq.2.symm
  · rintro ⟨h2, h1⟩
    have hm : ContinuousWithinAt (fun s => (f s, s)) C p.2 :=
      ((hf p.2 h2).mono subset_closure).prodMk continuousWithinAt_id
    have := hm.mem_closure_image h2
    refine closure_mono ?_ (show p ∈ closure _ by rwa [← h1] at this)
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨hs, rfl⟩

/-- A graph is locally connected at the points of its closure where its base is. -/
theorem exists_isPreconnected_inter_graphCell (hf : ContinuousOn f (closure C))
    (hloc : ∀ x ∈ closure C, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V ∩ C)) {p : ℝ × X}
    (hp : p ∈ closure (graphCell f C)) {W : Set (ℝ × X)} (hW : W ∈ 𝓝 p) :
    ∃ V ∈ 𝓝 p, V ⊆ W ∧ IsPreconnected (V ∩ graphCell f C) := by
  obtain ⟨h2, h1⟩ := (mem_closure_graphCell hf).1 hp
  rw [nhds_prod_eq] at hW
  obtain ⟨I, hI, A₀, hA₀, hIA⟩ := mem_prod_iff.1 hW
  obtain ⟨A₁, hA₁, hA₁'⟩ :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.1 ((hf p.2 h2) (h1 ▸ hI))
  obtain ⟨B, hB, hBA, hBc⟩ := hloc p.2 h2 (A₀ ∩ A₁) (inter_mem hA₀ hA₁)
  refine ⟨I ×ˢ B, prod_mem_nhds hI hB, fun q hq => hIA ⟨hq.1, (hBA hq.2).1⟩, ?_⟩
  have heq : I ×ˢ B ∩ graphCell f C = graphCell f (B ∩ C) := by
    ext q
    refine ⟨fun h => ⟨⟨h.1.2, h.2.1⟩, h.2.2⟩, fun h => ⟨⟨?_, h.1.1⟩, h.1.2, h.2⟩⟩
    rw [h.2]
    exact hA₁' ⟨(hBA h.1.1).2, subset_closure h.1.2⟩
  rw [heq]
  exact isPreconnected_graphCell hBc (hf.mono (inter_subset_right.trans subset_closure))

/-- A retraction onto the closure of the base gives one onto the closure of a graph. -/
theorem exists_retraction_graphCell (hf : ContinuousOn f (closure C)) {r : X → X}
    (hr : Continuous r) (hrm : ∀ x, r x ∈ closure C) (hrid : EqOn r id (closure C)) :
    ∃ R : ℝ × X → ℝ × X, Continuous R ∧ (∀ p, R p ∈ closure (graphCell f C)) ∧
      EqOn R id (closure (graphCell f C)) := by
  refine ⟨fun p => (f (r p.2), r p.2),
    ((hf.comp_continuous hr hrm).comp continuous_snd).prodMk (hr.comp continuous_snd),
    fun p => (mem_closure_graphCell hf).2 ⟨hrm p.2, rfl⟩, fun p hp => ?_⟩
  obtain ⟨h2, h1⟩ := (mem_closure_graphCell hf).1 hp
  have hr2 : r p.2 = p.2 := hrid h2
  exact Prod.ext (show f (r p.2) = p.1 by rw [hr2, h1]) hr2

end RealAlgebraic
