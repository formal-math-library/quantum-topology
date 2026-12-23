/-
Gluing data or a splitting of an efficient representative.
-/
import Canon.Lemmas.Surface.FatGraph.Efficient.Chains
import Canon.Lemmas.Surface.FatGraph.Efficient.Covered
import Canon.Lemmas.Surface.FatGraph.Efficient.Cusps
import Canon.Lemmas.Surface.FatGraph.Efficient.Positions
import Canon.Lemmas.Surface.FatGraph.Efficient.Split
import Canon.Lemmas.Surface.FatGraph.Growth

/-!
# Existence of gluing data

An irreducible tight representative of growth above one all of whose iterates are immersed either
has chords which fill and then gluing data, or it is split by its chords.

* `Surface.FatGraph.exists_solution_of_bijOn`: the lengths of the folds.
* `Surface.FatGraph.Represents.nonempty_gluingData_or_exists_isSplit`: the alternative.
-/

noncomputable section

open Classical
open scoped Manifold

namespace Surface

namespace FatGraph

/-- The fold lengths are the fixed point of an expansion. -/
theorem exists_solution_of_bijOn {α : Type*} [Finite α] {P : Set α} {π : α → α}
    (hπ : Set.MapsTo π P P) {δ : α → ℝ} (hδ : ∀ c ∈ P, 0 ≤ δ c)
    (hpos : ∀ c ∈ P, ∃ k, 0 < δ (π^[k] c)) {r : ℝ} (hr : 1 < r) :
    ∃ h : α → ℝ, (∀ c ∈ P, 0 < h c) ∧ ∀ c ∈ P, h (π c) = r * h c - δ c := by
  cases nonempty_fintype α
  have h0 : (0 : ℝ) < r := one_pos.trans hr
  have hsum : ∀ c, Summable fun k => δ (π^[k] c) / r ^ (k + 1) := fun c => by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (inv_nonneg.2 h0.le) (inv_lt_one_of_one_lt₀ hr)).mul_left
        (∑ a, |δ a|)) fun k => ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos h0 _), inv_pow, ← div_eq_mul_inv]
    exact div_le_div₀ (Finset.sum_nonneg fun a _ => abs_nonneg _)
      (Finset.single_le_sum (f := fun a => |δ a|) (fun a _ => abs_nonneg _) (Finset.mem_univ _))
      (pow_pos h0 _) (pow_le_pow_right₀ hr.le (Nat.le_succ k))
  refine ⟨fun c => ∑' k, δ (π^[k] c) / r ^ (k + 1), fun c hc => ?_, fun c _ => ?_⟩
  · obtain ⟨k, hk⟩ := hpos c hc
    exact (hsum c).tsum_pos (fun j => div_nonneg (hδ _ (hπ.iterate j hc)) (pow_pos h0 _).le) k
      (div_pos hk (pow_pos h0 _))
  · show ∑' k, δ (π^[k] (π c)) / r ^ (k + 1) = r * ∑' k, δ (π^[k] c) / r ^ (k + 1) - δ c
    rw [(hsum c).tsum_eq_zero_add, mul_add, ← tsum_mul_left, Function.iterate_zero_apply,
      zero_add, pow_one, mul_div_cancel₀ _ h0.ne', add_sub_cancel_left]
    refine tsum_congr fun k => ?_
    rw [Function.iterate_succ_apply, pow_succ' r (k + 1)]
    field_simp

/-- An expansion of a finite set fixes nothing but zero. -/
theorem eq_zero_of_mapsTo {α : Type*} {P : Set α} (hP : P.Finite) {π : α → α}
    (hπ : Set.MapsTo π P P) {E : α → ℝ} {r : ℝ} (hr : 1 < r)
    (hE : ∀ c ∈ P, E (π c) = r * E c) {c : α} (hc : c ∈ P) : E c = 0 := by
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image P (fun a => |E a|) hP ⟨c, hc⟩
  have h1 : r * |E m| ≤ |E m| := by
    have h := hmax _ (hπ hm)
    rwa [hE m hm, abs_mul, abs_of_pos (one_pos.trans hr)] at h
  have h2 := hmax c hc
  exact abs_eq_zero.1 (le_antisymm (by nlinarith [abs_nonneg (E m)]) (abs_nonneg _))

variable {G : FatGraph}

namespace FatMap

variable {g : FatMap G G}

theorem sum_flatMap_strandList {w : G.Dart → ℝ} {r : ℝ} (hst : ∀ d, g.stretch w d = r * w d)
    (l : List G.Dart) :
    ((l.flatMap g.strandList).map (w ·.over)).sum = r * (l.map w).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons,
      mul_add, ← hst]
    rw [show (fun s : g.Strands => w s.over) = w ∘ Strand.over from rfl, ← List.map_map,
      g.map_over_strandList]
    rfl

theorem sum_map_eq_of_forall₂ {w : G.Dart → ℝ} (hw : ∀ d, w (G.τ d) = w d)
    {l m : List g.Strands}
    (h : List.Forall₂ (fun b f => g.IsLtSucc (g.strandRev b) f) l m) :
    (l.map (w ·.over)).sum = (m.map (w ·.over)).sum := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih,
      ← g.lt_over _ _ h.1, g.over_strandRev, hw]

end FatMap

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S]

open FatMap in
/-- **Gluing data or a splitting.** -/
theorem Represents.nonempty_gluingData_or_exists_isSplit [PreconnectedSpace S] {g : FatMap G G}
    {o : Manifold.Orientation (𝓡 2) S} {f : HomeoMod o (∅ : Set S)} (h : Represents g f)
    (hirr : g.IsIrreducible) (hr : 1 < g.growth)
    (him : ∀ k, (g.iter k).IsImmersed) (ht : g.IsTight) :
    Nonempty g.GluingData ∨ ∃ E, g.IsSplit E := by
  have : Nonempty G.Dart := by
    by_contra hne
    have := not_nonempty_iff.1 hne
    rw [g.growth_eq_zero] at hr
    norm_num at hr
  have hg : g.IsLegal := isLegal_of_isImmersed_iter him
  obtain ⟨w, hw, hst⟩ := hirr.exists_lengths
  obtain ⟨v, hv, hv'⟩ := hirr.exists_widths
  have hsum : ∀ a, ∑ s ∈ Finset.univ.filter (fun s : g.Strands => s.over = a), v s.1 =
      g.growth * v a := fun a => (sum_filter_over v a).trans (hv' a)
  have hall : ∀ a, ∃ r, (a, r) ∈ g.takenEnds := hg.exists_mem_takenEnds hv.1 hr hsum
  by_cases hfill : G.IsFilling g.takenEnds
  swap
  · exact Or.inr ⟨g.takenEnds, fun _ => hg.isChordEnd, fun _ => hg.mate_mem,
      hg.isNoncrossing_takenEnds, hall, fun s hs => ⟨s, hs, 0, rfl⟩,
      fun _ => endImage_mem_takenEnds, hfill⟩
  refine Or.inl ?_
  obtain ⟨chain, hne, hhead, hstep, hlast, htwo⟩ := hfill.exists_chains hg.isNoncrossing_takenEnds
    (fun _ => hg.isChordEnd) (fun _ => hg.mate_mem) hall
  have hx : ∀ a r, 0 < g.weight v g.growth a r ↔ (a, r) ∈ g.takenEnds :=
    weight_pos_iff hv.1 hr
  have hx0 : ∀ a r, (a, r) ∉ g.takenEnds → g.weight v g.growth a r = 0 :=
    fun a r => weight_eq_zero hv.1 hr
  obtain ⟨run, hF⟩ := exists_isFolding h ht hg hall
  -- the cusps, their runs and their segments
  choose! cm hcm hcmem hcuniq using fun c (hc : g.IsCusp c) => hF.exists_isCusp_run hg hc
  choose! pre bk fw hpre htail hlastc hfold hplain using
    fun c (hc : g.IsCusp c) => hF.exists_block hg hc
  have hseg' : ∀ c, g.IsCusp c → ∃ n, 0 < n ∧ g.IsCusp (G.next^[n] c) ∧
      ∀ i, 0 < i → i < n → ¬ g.IsCusp (G.next^[i] c) := fun c hc => by
    have hex : ∃ n, 0 < n ∧ g.IsCusp (G.next^[n] c) :=
      ⟨G.cyclePeriod c, cyclePeriod_pos c, by rwa [cyclePeriod, Function.iterate_minimalPeriod]⟩
    exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
      fun i hi hlt hc' => Nat.find_min hex hlt ⟨hi, hc'⟩⟩
  choose! seg hseg0 hsegc hsegmin using hseg'
  have hprem : ∀ x, g.IsCusp x → g.lastStrand (pre x) ∈ (run x).strands := fun x hx' => by
    show _ ∈ (run x).head :: (run x).tail
    rw [htail x hx', ← List.cons_append, ← hlastc x hx']
    exact List.mem_append_left _ (List.getLast_mem _)
  have hprecm : ∀ c, g.IsCusp c → pre (cm c) = c := fun c hc =>
    hcuniq c hc _ (hpre _ (hcm c hc)) (hprem _ (hcm c hc))
  have hcmpre : ∀ x, g.IsCusp x → cm (pre x) = x := fun x hx' =>
    hF.eq_of_mem (hcmem _ (hpre x hx')) (hprem x hx')
  -- the strands of a segment
  have hsegeq : ∀ c, g.IsCusp c → cm (G.next^[seg c] c) = G.next^[seg (cm c)] (cm c) ∧
      (G.boundarySegment c (seg c)).flatMap g.strandList = fw (cm c) ++
        (G.boundarySegment (cm c) (seg (cm c))).map (fun a => (run a).head) ++
          bk (cm (G.next^[seg c] c)) := fun c hc => by
    have hx' := hcm c hc
    have hx'' := hsegc _ hx'
    obtain ⟨he, heq⟩ := hF.segment_eq hg hc hx' (htail _ hx')
      ((hlastc _ hx').trans (congrArg _ (hprecm c hc))) (hseg0 c hc) (hsegc c hc) (hsegmin c hc)
      (hseg0 _ hx') hx'' (hsegmin _ hx') ⟨_, htail _ hx''⟩ (hpre _ hx'') (hlastc _ hx'')
    have hcn : cm (G.next^[seg c] c) = G.next^[seg (cm c)] (cm c) := he ▸ hcmpre _ hx''
    exact ⟨hcn, by rw [hcn]; exact heq⟩
  -- the lengths of the folds
  have hδ : ∀ c, g.IsCusp c → 0 ≤ ((fw (cm c)).map (w ·.over)).sum := fun c _ =>
    List.sum_nonneg fun y hy => by
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 hy
      exact (hw.1 _).le
  have hδpos : ∀ c, g.IsCusp c → ∃ k, 0 < ((fw (cm (cm^[k] c))).map (w ·.over)).sum := by
    have key : ∀ k c, (g.endImage^[k] (G.τ c, 1)).2 = 0 →
        ∃ k, 0 < ((fw (cm (cm^[k] c))).map (w ·.over)).sum := by
      intro k
      induction k with
      | zero => exact fun c hc => absurd hc one_ne_zero
      | succ k ih =>
        intro c hk
        have hc : g.IsCusp c := ⟨k + 1, hk⟩
        by_cases hfw : fw (cm c) = []
        · have he := hplain _ (hcm c hc) hfw
          rw [hprecm c hc] at he
          rw [Function.iterate_succ_apply, he] at hk
          obtain ⟨j, hj⟩ := ih (cm c) hk
          exact ⟨j + 1, by rwa [Function.iterate_succ_apply]⟩
        · refine ⟨0, List.sum_pos _ (fun y hy => ?_) (by simpa using hfw)⟩
          obtain ⟨s, -, rfl⟩ := List.mem_map.1 hy
          exact hw.1 _
    exact fun c ⟨k, hk⟩ => key k c hk
  obtain ⟨len, hlenpos, hleneq⟩ := exists_solution_of_bijOn (P := {c | g.IsCusp c}) (π := cm)
    (fun c hc => hcm c hc) hδ hδpos hr
  have hsegment : ∀ c, g.IsCusp c →
      ((G.boundarySegment c (seg c)).map w).sum = len c + len (G.next^[seg c] c) := by
    intro c hc
    refine sub_eq_zero.1 (eq_zero_of_mapsTo (P := {c | g.IsCusp c}) (Set.toFinite _) (π := cm)
      (fun c hc => hcm c hc) hr
      (E := fun c => ((G.boundarySegment c (seg c)).map w).sum -
        (len c + len (G.next^[seg c] c))) (fun c hc => ?_) hc)
    have h1 := sum_flatMap_strandList hst (G.boundarySegment c (seg c))
    rw [(hsegeq c hc).2, List.map_append, List.map_append, List.sum_append, List.sum_append,
      List.map_map] at h1
    have hheads : ((G.boundarySegment (cm c) (seg (cm c))).map
        ((fun s : g.Strands => w s.over) ∘ fun a => (run a).head)) =
        (G.boundarySegment (cm c) (seg (cm c))).map w :=
      List.map_congr_left fun a _ => congrArg w (hF.over_head a)
    have hback : ((bk (cm (G.next^[seg c] c))).map (w ·.over)).sum =
        ((fw (cm (G.next^[seg c] c))).map (w ·.over)).sum := by
      rw [← sum_map_eq_of_forall₂ hw.2 (hfold _ (hcm _ (hsegc c hc))), List.map_reverse,
        List.sum_reverse]
    rw [hheads, hback] at h1
    have h2 := hleneq c hc
    have h3 := hleneq _ (hsegc c hc)
    rw [← (hsegeq c hc).1]
    linarith
  -- a corner without chord which is no cusp comes from one with the outermost strand
  have hlift : ∀ c, ¬ g.IsCusp c → (G.τ c, 1) ∉ g.takenEnds →
      ∃ x, ¬ g.IsCusp x ∧ (G.τ x, 1) ∉ g.takenEnds ∧ g.lastStrand c = (run x).head := by
    have key : ∀ x : {x // ¬ g.IsCusp x ∧ (G.τ x, 1) ∉ g.takenEnds},
        ∃ c : {c // ¬ g.IsCusp c ∧ (G.τ c, 1) ∉ g.takenEnds},
          g.lastStrand c.1 = (run x.1).head := by
      rintro ⟨x, hxc, hxn⟩
      have hc := hF.cornerTurn_head x (hF.tail_eq_nil hg hxc)
      set s := (run x).head
      have h0 : ((g.strandRev s).2 : ℕ) = 0 := by
        by_contra h0
        refine hxn ⟨g.strandRev s, h0, 0, ?_⟩
        rw [← hc, cornerTurn, g.unit_endImage_inner h0]
        rfl
      have e : g.lastStrand s.1 = s := by
        show g.subdivision.τ (g.first (g.subdivision.τ s).1) = s
        rw [← g.eq_first h0, g.subdivision.τ_τ]
      have himg : g.endImage (G.τ s.1, 1) = (G.τ x, 1) :=
        (cornerTurn_lastStrand g s.1).symm.trans ((congrArg g.cornerTurn e).trans hc)
      exact ⟨⟨s.1, fun h' => hxc ((isCusp_iff_of_endImage himg).1 h'),
        fun h' => hxn (himg ▸ endImage_mem_takenEnds h')⟩, e⟩
    choose ψ hψ using key
    have hinj : Function.Injective ψ := fun a b e => Subtype.ext <| by
      have := congrArg Strand.over
        ((hψ a).symm.trans ((congrArg (g.lastStrand ·.1) e).trans (hψ b)))
      rwa [hF.over_head, hF.over_head] at this
    intro c hc hn
    obtain ⟨x, hx'⟩ := Finite.injective_iff_surjective.1 hinj ⟨c, hc, hn⟩
    refine ⟨x.1, x.2.1, x.2.2, ?_⟩
    rw [← hψ x, hx']
  -- such corners go to such corners, at distances multiplied by the growth
  let P : Set (G.Dart × ℕ) := {p | g.IsCusp p.1 ∧ 0 < p.2 ∧ p.2 < seg p.1 ∧
    (G.τ (G.next^[p.2] p.1), 1) ∉ g.takenEnds}
  have hstep' : ∀ p ∈ P, ∃ j, (cm p.1, j) ∈ P ∧
      g.growth * ((G.boundarySegment p.1 p.2).map w).sum =
        ((fw (cm p.1)).map (w ·.over)).sum + ((G.boundarySegment (cm p.1) j).map w).sum := by
    rintro ⟨c, i⟩ ⟨hc, hi0, hin, hn⟩
    dsimp only at *
    obtain ⟨x₀, hx₀c, hx₀n, hx₀⟩ := hlift _ (hsegmin c hc i hi0 hin) hn
    set s := (run x₀).head
    have hs₀ : s ∈ (run x₀).strands := List.mem_cons_self
    have hne : ∀ x, g.IsCusp x → s ∉ (run x).tail := fun x hx' hs =>
      hx₀c (hF.eq_of_mem hs₀ (List.mem_cons_of_mem _ hs) ▸ hx')
    have hcusp := hcm c hc
    have hcusp' := hcm _ (hsegc c hc)
    -- the strands before the corner
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have hper : seg c ≤ G.cyclePeriod c := by
      by_contra hlt
      exact hsegmin c hc _ (cyclePeriod_pos c) (not_le.1 hlt)
        (by rwa [cyclePeriod, Function.iterate_minimalPeriod])
    obtain ⟨lst, hlst⟩ : ∃ lst, g.strandList (G.next^[i + 1] c) = lst ++ [s] ∧ s ∉ lst := by
      have hne' : g.strandList (G.next^[i + 1] c) ≠ [] := by
        obtain ⟨l, hl⟩ := g.strandList_eq_cons (G.next^[i + 1] c)
        rw [hl]
        exact List.cons_ne_nil _ _
      have hls : (g.strandList (G.next^[i + 1] c)).getLast hne' = s := by
        rw [← hx₀, List.getLast_eq_getElem, g.getElem_strandList]
        have := g.length_word_reverse (G.next^[i + 1] c)
        refine strand_ext (g.lastStrand_fst _).symm ?_
        simp only [strandList, lastStrand, strandRev, first, List.length_map, List.length_finRange]
        omega
      refine ⟨_, (hls ▸ List.dropLast_append_getLast hne').symm, fun hm => ?_⟩
      have hnd : (g.strandList (G.next^[i + 1] c)).Nodup := (List.nodup_finRange _).map
        fun a b e => Fin.ext (congrArg (fun t : g.Strands => (t.2 : ℕ)) e)
      rw [← List.dropLast_append_getLast hne', hls] at hnd
      exact (List.nodup_append.1 hnd).2.2 _ hm _ (List.mem_singleton_self _) rfl
    set A := (G.boundarySegment c i).flatMap g.strandList ++ lst with hA
    have hsA : s ∉ A := fun hm => (List.mem_append.1 hm).elim (fun hm => by
      obtain ⟨a, ha, hsa⟩ := List.mem_flatMap.1 hm
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
      obtain ⟨j, -, hj⟩ := List.mem_map.1 hsa
      have he : G.next^[k + 1] c = G.next^[i + 1] c := by
        have := congrArg Sigma.fst (hj.trans hx₀.symm)
        simpa using this
      have hk' : k < i := List.mem_range.1 hk
      have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
        (show k + 1 < Function.minimalPeriod G.next c by change _ < G.cyclePeriod c; omega)
        (show i + 1 < Function.minimalPeriod G.next c by change _ < G.cyclePeriod c; omega)).1 he
      omega) hlst.2
    have hpre' : G.boundarySegment c (i + 1) <+: G.boundarySegment c (seg c) := by
      refine List.IsPrefix.map _ (List.prefix_iff_eq_take.2 ?_)
      rw [List.take_range, List.length_range, min_eq_left hin.le]
    obtain ⟨B, hB⟩ : ∃ B, (G.boundarySegment c (seg c)).flatMap g.strandList = A ++ s :: B := by
      obtain ⟨R, hR⟩ := hpre'
      refine ⟨R.flatMap g.strandList, ?_⟩
      rw [← hR, show G.boundarySegment c (i + 1) = G.boundarySegment c i ++ [G.next^[i + 1] c] by
        simp [boundarySegment, List.range_succ]]
      rw [List.flatMap_append, List.flatMap_append, List.flatMap_singleton, hlst.1, hA]
      simp
    have hA' : A ++ [s] = (G.boundarySegment c (i + 1)).flatMap g.strandList := by
      rw [show G.boundarySegment c (i + 1) = G.boundarySegment c i ++ [G.next^[i + 1] c] by
        simp [boundarySegment, List.range_succ]]
      rw [List.flatMap_append, List.flatMap_singleton, hlst.1, hA]
      simp
    -- the first place of the strand among those which are left
    have hY := (hsegeq c hc).2
    have hmem : s ∈ (G.boundarySegment c (seg c)).flatMap g.strandList := by simp [hB]
    rw [hY] at hmem hB
    have hfw : s ∉ fw (cm c) := fun hm => hne _ hcusp
      (by rw [htail _ hcusp]; exact List.mem_append_right _ hm)
    have hex : ∃ j, j < seg (cm c) ∧ (run (G.next^[j + 1] (cm c))).head = s := by
      rcases List.mem_append.1 hmem with hm | hm
      · rcases List.mem_append.1 hm with hm | hm
        · exact absurd hm hfw
        · obtain ⟨a, ha, hsa⟩ := List.mem_map.1 hm
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
          exact ⟨j, List.mem_range.1 hj, hsa⟩
      · exact absurd (by rw [htail _ hcusp']; exact List.mem_append_left _ hm) (hne _ hcusp')
    obtain ⟨j, ⟨hj, hjs⟩, hjmin⟩ : ∃ j, (j < seg (cm c) ∧
        (run (G.next^[j + 1] (cm c))).head = s) ∧
        ∀ k < j, (run (G.next^[k + 1] (cm c))).head ≠ s :=
      ⟨Nat.find hex, Nat.find_spec hex, fun k hk e => Nat.find_min hex hk
        ⟨hk.trans (Nat.find_spec hex).1, e⟩⟩
    have hjx : G.next^[j + 1] (cm c) = x₀ :=
      hF.eq_of_mem (hjs ▸ List.mem_cons_self) hs₀
    have hjlt : j + 1 < seg (cm c) := lt_of_le_of_ne hj fun e => hx₀c <| by
      rw [← hjx]
      exact (congrArg (fun n => G.next^[n] (cm c)) e).symm ▸ hsegc _ hcusp
    refine ⟨j + 1, ⟨hcusp, j.succ_pos, hjlt, hjx.symm ▸ hx₀n⟩, ?_⟩
    obtain ⟨R, hR⟩ : G.boundarySegment (cm c) j ++ [x₀] <+:
        G.boundarySegment (cm c) (seg (cm c)) := by
      rw [show G.boundarySegment (cm c) j ++ [x₀] = G.boundarySegment (cm c) (j + 1) by
        simp [boundarySegment, List.range_succ, ← hjx]]
      refine List.IsPrefix.map _ (List.prefix_iff_eq_take.2 ?_)
      rw [List.take_range, List.length_range, min_eq_left hj]
    rw [← hR] at hB
    set A' := fw (cm c) ++ (G.boundarySegment (cm c) j).map fun a => (run a).head with hA''
    have hsA' : s ∉ A' := fun hm => (List.mem_append.1 hm).elim hfw fun hm => by
      obtain ⟨a, ha, hsa⟩ := List.mem_map.1 hm
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
      exact hjmin k (List.mem_range.1 hk) hsa
    have hAA : A = A' := by
      have htw : ∀ (l r : List g.Strands), s ∉ l → (l ++ s :: r).takeWhile (· ≠ s) = l := by
        intro l r hl
        rw [List.takeWhile_append_of_pos (p := fun a => decide (a ≠ s))
          (fun a ha => decide_eq_true fun e : a = s => hl (e ▸ ha))]
        simp
      have h1 := congrArg (List.takeWhile (· ≠ s)) hB
      rw [htw A B hsA, List.map_append, List.map_append, List.map_singleton] at h1
      rw [← h1]
      simp only [List.append_assoc, List.singleton_append]
      rw [← List.append_assoc]
      exact htw A' _ hsA'
    have h1 := sum_flatMap_strandList hst (G.boundarySegment c (i + 1))
    rw [← hA', hAA, List.map_append, List.sum_append, hA'', List.map_append, List.sum_append,
      List.map_map] at h1
    rw [show G.boundarySegment (cm c) (j + 1) = G.boundarySegment (cm c) j ++ [x₀] by
      simp [boundarySegment, List.range_succ, ← hjx], ← h1]
    simp [Function.comp_def, hF.over_head, add_assoc, s]
  choose! next' hnext' hsum' using hstep'
  have hP : P.Finite := (Set.finite_univ.prod
    (Set.finite_Iio (∑ c, seg c + 1))).subset fun p hp => ⟨Set.mem_univ _,
      Nat.lt_succ_of_le (hp.2.2.1.le.trans (Finset.single_le_sum (fun c _ => Nat.zero_le (seg c))
        (Finset.mem_univ p.1)))⟩
  refine ⟨{
    w := w
    v := v
    one_lt_growth := hr
    isLength_w := hw
    isLength_v := hv
    stretch_w := hst
    sum_over := hsum
    x := g.weight v g.growth
    x_nonneg := weight_nonneg hv.1 hr
    x_eq_zero := fun a r har => hx0 a r fun hm => by
      obtain ⟨h₁, h₂⟩ := hg.isChordEnd hm
      rcases har with rfl | har
      exacts [_root_.lt_irrefl _ h₁, har.not_gt h₂]
    x_mate := fun a r hp => hg.weight_mate hv.2 (hg.isChordEnd ((hx a r).1 hp))
    sum_x := hg.sum_weight hv.1 hr hsum
    x_invariant := fun a q _ => hg.weight_invariant hv.1 hr a q
    noncrossing := fun a r i s ha hs => hg.isNoncrossing_takenEnds a r i s ((hx _ _).1 ha)
      ((hx _ _).1 hs)
    turn_mate := fun s hs => ⟨(hx _ _).2 ⟨s, hs, 0, rfl⟩,
      (hg.iterate_turnEnd hs 0).2.trans (Prod.ext rfl
        (congrArg (g.turnKey (g.nextStrand s)) (g.nextStrand_spec hs).2.2.2.2))⟩
    strandPos_mem := fun s hs => hg.strandPos_mem hv hr hsum hs
    strandPos_turn := fun s hs => hg.strandPos_turn hv hr hsum hs
    endImage_mate := fun a r hp => by
      have hm := (hx a r).1 hp
      exact ⟨(hx _ _).2 (endImage_mem_takenEnds hm),
        ((g.endImage_spec (hg.isChordEnd hm)).2 (hg.imageKey_pos hm).ne').2⟩
    endPos_mem := fun a r hp => hg.endPos_mem hv hr hsum ((hx a r).1 hp)
    endPos_mate := fun a r hp => hg.endPos_mate hv hr hsum ((hx a r).1 hp)
    chain := chain
    chain_ne_nil := hne
    chain_head := fun a e he => ⟨(hhead a e he).1, (hx _ _).2 (hhead a e he).2.1,
      fun r hr' => hx0 _ _ ((hhead a e he).2.2 r hr')⟩
    chain_step := fun a => (hstep a).imp fun e e' he =>
      ⟨he.1, he.2.1, (hx _ _).2 he.2.2.1, fun r h₁ h₂ => hx0 _ _ (he.2.2.2 r h₁ h₂)⟩
    chain_last := fun a e he => ⟨(hlast a e he).1, fun r hr' => hx0 _ _ ((hlast a e he).2 r hr')⟩
    exists_over_corner := fun a ha => by
      obtain ⟨b, i, r, h₁, h₂, h₃, h₄⟩ := hfill.2 a ha
      exact ⟨b, i, r, h₁, h₂, h₃, (hx _ _).2 h₄⟩
    not_isCovered_base := fun a ha hn ⟨b, i, r, h₁, h₂, h₃, h₄, h₅⟩ =>
      hg.not_covered_base ha (fun b' i' r' g₁ g₂ g₃ g₄ g₅ =>
        hn ⟨b', i', r', g₁, g₂, g₃, g₄, (hx _ _).2 g₅⟩) b i r h₁ h₂ h₃ h₄ ((hx _ _).1 h₅)
    cusps := {c | g.IsCusp c}
    exists_cusp := fun d => by
      obtain ⟨i, hi⟩ := hF.exists_isCusp_onCycle hg hr hw.1 hst (G.next d)
      exact ⟨i, by rwa [Set.mem_ofPred_eq, Function.iterate_succ_apply]⟩
    two_le_chain := fun c hc => (htwo _).2 (hg.notMem_takenEnds_of_isCusp hc)
    segLen := seg
    segLen_spec := fun c hc => ⟨hseg0 c hc, hsegc c hc, hsegmin c hc⟩
    cuspMap := cm
    bijOn_cuspMap := ⟨fun c hc => hcm c hc, fun a ha b hb e => by
      rw [← hprecm a ha, ← hprecm b hb, e],
      fun x hx' => ⟨pre x, hpre x hx', hcmpre x hx'⟩⟩
    cuspMap_next := fun c hc => (hsegeq c hc).1
    back := fun c => bk (cm c)
    forth := fun c => fw (cm c)
    rest := fun c => (G.boundarySegment (cm c) (seg (cm c))).map fun a => (run a).head
    segment_eq := fun c hc => (hsegeq c hc).2
    fold := fun c hc => (hfold _ (hcm c hc)).imp
      fun b a hba => ⟨g.strandRev b, (g.isRev_iff _ _).2 rfl, hba⟩
    rest_outer := fun c _ => ⟨fun s hs => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hs
        exact hF.not_lt_head hg a,
      by
        rw [List.map_map]
        exact (List.map_congr_left fun a _ => hF.over_head a).trans (List.map_id' _)⟩
    h := len
    h_pos := hlenpos
    h_cuspMap := hleneq
    h_segment := hsegment
    link := fun c hc i hi hin hlen => by
      have hmem : (c, i) ∈ P := ⟨hc, hi, hin, (htwo _).1 hlen⟩
      refine sub_eq_zero.1 (eq_zero_of_mapsTo hP (π := fun p => (cm p.1, next' p))
        (fun p hp => hnext' p hp) hr
        (E := fun p => ((G.boundarySegment p.1 p.2).map w).sum - len p.1) (fun p hp => ?_) hmem)
      rw [mul_sub, hsum' p hp, hleneq p.1 hp.1]
      ring }⟩

end FatGraph

end Surface

end
