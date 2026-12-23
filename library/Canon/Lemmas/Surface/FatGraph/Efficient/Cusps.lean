/-
The cusps of an efficient fat map and the segments between them.
-/
import Canon.Lemmas.Surface.FatGraph.Efficient.Folding
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Cusps

A cusp is the corner at the head of a dart whose iterated images degenerate.  In a folding every
cusp lies in the run over one cusp, and every other run is a single outermost strand.

These are auxiliary definitions; none of them is a notion of a source.

* `Surface.FatGraph.FatMap.lastStrand`, `Surface.FatGraph.FatMap.IsCusp`: cusps.
* `Surface.FatGraph.FatMap.IsFolding.exists_block`: the folded strands at a cusp.
* `Surface.FatGraph.FatMap.IsFolding.not_lt_head`: the strands which are left are outermost.
* `Surface.FatGraph.FatMap.IsFolding.exists_isCusp_onCycle`: every boundary cycle has a cusp.
* `Surface.FatGraph.FatMap.IsFolding.segment_eq`: the strands between two cusps.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G H : FatGraph}

/-- Two lists along a map which start alike and both stop at the first element with a property
are equal. -/
theorem eq_of_isChain_until {α : Type*} {f : α → α} {Q : α → Prop} :
    ∀ {l m : List α} {a b : α}, (l ++ [a]).IsChain (fun s t => t = f s) →
      (m ++ [b]).IsChain (fun s t => t = f s) → (l ++ [a]).head? = (m ++ [b]).head? →
      (∀ s ∈ l, ¬ Q s) → (∀ s ∈ m, ¬ Q s) → Q a → Q b → l ++ [a] = m ++ [b]
  | [], [], a, b, _, _, h, _, _, _, _ => by simpa using h
  | [], x :: m, a, b, _, _, h, _, hm, ha, _ => by
    obtain rfl : a = x := by simpa using h
    exact absurd ha (hm a List.mem_cons_self)
  | x :: l, [], a, b, _, _, h, hl, _, _, hb => by
    obtain rfl : x = b := by simpa using h
    exact absurd hb (hl x List.mem_cons_self)
  | x :: l, y :: m, a, b, hcl, hcm, h, hl, hm, ha, hb => by
    obtain rfl : x = y := by simpa using h
    have h1 : (l ++ [a]).head? = (m ++ [b]).head? := by
      cases hu : l ++ [a] with
      | nil => simp at hu
      | cons u us =>
        cases hv : m ++ [b] with
        | nil => simp at hv
        | cons v vs =>
          rw [List.cons_append, hu] at hcl
          rw [List.cons_append, hv] at hcm
          simp [(List.isChain_cons_cons.1 hcl).1, (List.isChain_cons_cons.1 hcm).1]
    rw [List.cons_append, List.cons_append, eq_of_isChain_until (List.IsChain.tail hcl)
      (List.IsChain.tail hcm) h1 (fun s hs => hl s (List.mem_cons_of_mem _ hs))
      (fun s hs => hm s (List.mem_cons_of_mem _ hs)) ha hb]

namespace FatMap

/-- The last strand of a dart. -/
def lastStrand (g : FatMap G H) (a : G.Dart) : g.Strands :=
  g.strandRev (g.first (G.τ a))

/-- The corner at the head of `c` degenerates under some iterate. -/
def IsCusp (g : FatMap G G) (c : G.Dart) : Prop :=
  ∃ k, (g.endImage^[k] (G.τ c, 1)).2 = 0

@[simp] theorem lastStrand_fst (g : FatMap G H) (a : G.Dart) : (g.lastStrand a).1 = a :=
  G.τ_τ a

theorem lastStrand_injective (g : FatMap G H) : Function.Injective g.lastStrand :=
  fun a b h => by simpa using congrArg Sigma.fst h

theorem next_fst (g : FatMap G H) (s : g.Strands) :
    (g.subdivision.next s).1 = s.1 ∨ (g.subdivision.next s).1 = G.next s.1 := by
  show (g.strandStep G.σ (g.strandRev s)).1 = s.1 ∨ _
  by_cases h : ((g.strandRev s).2 : ℕ) = 0
  · refine Or.inr ?_
    show (g.strandStep G.σ (g.strandRev s)).1 = G.σ (G.τ s.1)
    rw [strandStep, dif_pos h]
    rfl
  · refine Or.inl ?_
    rw [strandStep, dif_neg h]
    exact G.τ_τ s.1

variable {g : FatMap G G}

theorem isCusp_iff_of_endImage {c x : G.Dart} (h : g.endImage (G.τ c, 1) = (G.τ x, 1)) :
    g.IsCusp c ↔ g.IsCusp x := by
  refine ⟨fun ⟨k, hk⟩ => ?_, fun ⟨k, hk⟩ =>
    ⟨k + 1, by rwa [Function.iterate_succ_apply, h]⟩⟩
  cases k with
  | zero => exact absurd hk one_ne_zero
  | succ k =>
    rw [Function.iterate_succ_apply, h] at hk
    exact ⟨k, hk⟩

theorem IsLegal.isCusp_of_cornerTurn (hg : g.IsLegal) {s : g.Strands}
    (h0 : (g.cornerTurn s).2 = 0) : g.IsCusp s.1 ∧ s = g.lastStrand s.1 := by
  have hs := hg.eq_lastStrand h0
  refine ⟨⟨1, ?_⟩, hs⟩
  rwa [Function.iterate_one, ← cornerTurn_lastStrand g s.1, ← hs]

/-- There is no chord over a cusp. -/
theorem IsLegal.notMem_takenEnds_of_isCusp (hg : g.IsLegal) {c : G.Dart} (hc : g.IsCusp c) :
    (G.τ c, 1) ∉ g.takenEnds := fun h => by
  obtain ⟨k, hk⟩ := hc
  have hmem : ∀ k, g.endImage^[k] (G.τ c, 1) ∈ g.takenEnds := fun k => by
    induction k with
    | zero => exact h
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact endImage_mem_takenEnds ih
  exact (hg.isChordEnd (hmem k)).1.ne' hk

variable {run : G.Dart → g.FoldRun}

namespace IsFolding

theorem eq_of_mem (hF : g.IsFolding run) {s : g.Strands} {h h' : G.Dart}
    (hs : s ∈ (run h).strands) (hs' : s ∈ (run h').strands) : h = h' :=
  (hF.existsUnique s).unique hs hs'

/-- The run over a cusp contains a cusp. -/
theorem exists_isCusp_mem (hF : g.IsFolding run) (hg : g.IsLegal) {h : G.Dart}
    (hh : g.IsCusp h) : ∃ c, g.IsCusp c ∧ g.lastStrand c ∈ (run h).strands := by
  by_cases ht : (run h).tail = []
  · have hc := hF.cornerTurn_head h ht
    set s := (run h).head with hs
    by_cases h0 : ((g.strandRev s).2 : ℕ) = 0
    · have e : s = g.lastStrand s.1 := by
        show s = g.subdivision.τ (g.first (g.subdivision.τ s).1)
        rw [← g.eq_first h0, g.subdivision.τ_τ]
      refine ⟨s.1, (isCusp_iff_of_endImage ?_).2 hh, e ▸ List.mem_cons_self⟩
      rw [← cornerTurn_lastStrand]
      exact (congrArg g.cornerTurn e).symm.trans hc
    · refine absurd ⟨g.strandRev s, h0, 0, ?_⟩ (hg.notMem_takenEnds_of_isCusp hh)
      rw [← hc, cornerTurn, g.unit_endImage_inner h0]
      rfl
  · obtain ⟨s, hs, h0⟩ := hF.exists_fold h ht
    obtain ⟨hc, e⟩ := hg.isCusp_of_cornerTurn h0
    exact ⟨s.1, hc, e ▸ hs⟩

/-- Every cusp is in the run over a cusp, alone. -/
theorem exists_isCusp_run (hF : g.IsFolding run) (hg : g.IsLegal) {c : G.Dart}
    (hc : g.IsCusp c) : ∃ h, g.IsCusp h ∧ g.lastStrand c ∈ (run h).strands ∧
      ∀ c', g.IsCusp c' → g.lastStrand c' ∈ (run h).strands → c' = c := by
  choose φ hφ hmem using fun h : {h // g.IsCusp h} => hF.exists_isCusp_mem hg h.2
  let ψ : {h // g.IsCusp h} → {h // g.IsCusp h} := fun h => ⟨φ h, hφ h⟩
  have hinj : Function.Injective ψ := fun a b e => Subtype.ext <| hF.eq_of_mem (hmem a) <| by
    rw [show φ a = φ b from congrArg Subtype.val e]
    exact hmem b
  have hsurj : ∀ {c'}, g.IsCusp c' → ∃ h : {h // g.IsCusp h}, φ h = c' := fun {c'} hc' =>
    (Finite.injective_iff_surjective.1 hinj ⟨c', hc'⟩).imp fun _ e => congrArg Subtype.val e
  obtain ⟨h, rfl⟩ := hsurj hc
  refine ⟨h, h.2, hmem h, fun c' hc' hm => ?_⟩
  obtain ⟨h', rfl⟩ := hsurj hc'
  rw [show h' = h from Subtype.ext (hF.eq_of_mem (hmem h') hm)]

/-- A run which contains a cusp is over a cusp. -/
theorem isCusp_of_mem (hF : g.IsFolding run) (hg : g.IsLegal) {c h : G.Dart} (hc : g.IsCusp c)
    (hm : g.lastStrand c ∈ (run h).strands) : g.IsCusp h := by
  obtain ⟨h', hh', hm', -⟩ := hF.exists_isCusp_run hg hc
  exact hF.eq_of_mem hm hm' ▸ hh'

/-- The runs which are not over cusps are single strands. -/
theorem tail_eq_nil (hF : g.IsFolding run) (hg : g.IsLegal) {h : G.Dart} (hh : ¬ g.IsCusp h) :
    (run h).tail = [] := by
  by_contra ht
  obtain ⟨s, hs, h0⟩ := hF.exists_fold h ht
  obtain ⟨hc, e⟩ := hg.isCusp_of_cornerTurn h0
  exact hh (hF.isCusp_of_mem hg hc (e ▸ hs))

/-- The strands folded at a cusp. -/
theorem exists_block (hF : g.IsFolding run) (hg : g.IsLegal) {h : G.Dart} (hh : g.IsCusp h) :
    ∃ c bk fw, g.IsCusp c ∧ (run h).tail = bk ++ fw ∧
      ((run h).head :: bk).getLast (List.cons_ne_nil _ _) = g.lastStrand c ∧
      List.Forall₂ (fun b f => g.IsLtSucc (g.strandRev b) f) bk.reverse fw ∧
      (fw = [] → g.endImage (G.τ c, 1) = (G.τ h, 1)) := by
  obtain ⟨c, hc, hm⟩ := hF.exists_isCusp_mem hg hh
  have huniq : ∀ c', g.IsCusp c' → g.lastStrand c' ∈ (run h).strands → c' = c :=
      fun c' hc' hm' => by
    obtain ⟨h₀, -, hm₀, hu⟩ := hF.exists_isCusp_run hg hc
    rw [hF.eq_of_mem hm hm₀] at hm'
    exact hu c' hc' hm'
  by_cases ht : (run h).tail = []
  · have hm' : g.lastStrand c = (run h).head := by
      simpa [FoldRun.strands, ht] using hm
    refine ⟨c, [], [], hc, ht, hm'.symm, List.Forall₂.nil, fun _ => ?_⟩
    rw [← cornerTurn_lastStrand]
    exact (congrArg g.cornerTurn hm').trans (hF.cornerTurn_head h ht)
  · obtain ⟨s, hs, h0⟩ := hF.exists_fold h ht
    have hone : (run h).HasOneFold := by
      refine ⟨s, ⟨hs, h0⟩, fun u ⟨hu, hu0⟩ => ?_⟩
      obtain ⟨hc₁, e₁⟩ := hg.isCusp_of_cornerTurn h0
      obtain ⟨hc₂, e₂⟩ := hg.isCusp_of_cornerTurn hu0
      rw [e₁, e₂, huniq _ hc₁ (e₁ ▸ hs), huniq _ hc₂ (e₂ ▸ hu)]
    obtain ⟨bk, fw, htail, hk, hFo⟩ := hF.isBlock h hone
    refine ⟨c, bk, fw, hc, htail, ?_, hFo, fun hfw => ?_⟩
    · obtain ⟨hc₁, e₁⟩ := hg.isCusp_of_cornerTurn hk
      rw [e₁, huniq _ hc₁ ?_]
      rw [← e₁]
      show _ ∈ (run h).head :: (run h).tail
      rw [htail, ← List.cons_append]
      exact List.mem_append_left _ (List.getLast_mem _)
    · subst hfw
      have := hFo.length_eq
      simp only [List.length_reverse, List.length_nil, List.length_eq_zero_iff] at this
      subst this
      exact absurd htail ht

/-- A strand which has been folded is not outermost. -/
theorem exists_lt_of_mem_tail (hF : g.IsFolding run) (hg : g.IsLegal) {h : G.Dart}
    {s : g.Strands} (hs : s ∈ (run h).tail) : ∃ u, g.lt u s := by
  have hh : g.IsCusp h := by
    by_contra hh
    simp [hF.tail_eq_nil hg hh] at hs
  obtain ⟨c, bk, fw, -, htail, -, hFo, -⟩ := hF.exists_block hg hh
  rw [htail, List.mem_append] at hs
  rcases hs with hs | hs
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_reverse.2 hs)
    obtain ⟨hl, hall⟩ := List.forall₂_iff_get.1 hFo
    refine ⟨g.strandRev (fw[i]'(hl ▸ hi)), g.lt_rev _ _ _ _ ((g.isRev_iff _ _).2 ?_)
      ((g.isRev_iff _ _).2 rfl) (hall i hi (hl ▸ hi)).1⟩
    exact g.subdivision.τ_τ _
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    obtain ⟨hl, hall⟩ := List.forall₂_iff_get.1 hFo
    exact ⟨_, (hall i (hl.symm ▸ hi) hi).1⟩

/-- **The strands which are left are outermost.** -/
theorem not_lt_head (hF : g.IsFolding run) (hg : g.IsLegal) (h : G.Dart) (t : g.Strands) :
    ¬ g.lt t (run h).head := fun hlt => by
  haveI : IsTrans g.Strands g.lt := ⟨g.lt_trans⟩
  haveI : Std.Irrefl g.lt := ⟨g.lt_irrefl⟩
  obtain ⟨m, hm, hmin⟩ := (Finite.wellFounded_of_trans_of_irrefl g.lt).has_min
    {u | g.lt u (run h).head} ⟨t, hlt⟩
  obtain ⟨h', hh', -⟩ := hF.existsUnique m
  rcases List.mem_cons.1 hh' with rfl | htail
  · have : h' = h := by
      rw [← hF.over_head h', ← hF.over_head h]
      exact g.lt_over _ _ hm
    subst this
    exact g.lt_irrefl _ hm
  · obtain ⟨u, hu⟩ := hF.exists_lt_of_mem_tail hg htail
    exact hmin u (g.lt_trans _ _ _ hu hm) hu

theorem onCycle_of_isChain : ∀ {a : g.Strands} {l : List g.Strands},
    (a :: l).IsChain (fun s t => t = g.subdivision.next s) → ∀ s ∈ a :: l, G.OnCycle a.1 s.1
  | a, [], _, s, hs => by
    obtain rfl := List.mem_singleton.1 hs
    exact onCycle_refl _
  | a, b :: l, hc, s, hs => by
    obtain ⟨rfl, hc'⟩ := List.isChain_cons_cons.1 hc
    rcases List.mem_cons.1 hs with rfl | hs
    · exact onCycle_refl _
    · refine OnCycle.trans ?_ (onCycle_of_isChain hc' s hs)
      rcases g.next_fst a with e | e <;> rw [e]
      exacts [onCycle_refl _, onCycle_self_next _]

/-- The runs along one cycle lie along one cycle. -/
theorem onCycle_head_iterate (hF : g.IsFolding run) (h : G.Dart) (k : ℕ) :
    G.OnCycle (run h).head.1 (run (G.next^[k] h)).head.1 := by
  induction k with
  | zero => exact onCycle_refl _
  | succ k ih =>
    rw [Function.iterate_succ_apply', hF.head_next]
    refine (ih.trans (onCycle_of_isChain (hF.isChain _) _
      (show (run (G.next^[k] h)).last ∈ _ from List.getLast_mem _))).trans ?_
    rcases g.next_fst (run (G.next^[k] h)).last with e | e <;> rw [e]
    exacts [onCycle_refl _, onCycle_self_next _]

/-- **Every boundary cycle has a cusp.** -/
theorem exists_isCusp_onCycle (hF : g.IsFolding run) (hg : g.IsLegal) {w : G.Dart → ℝ} {r : ℝ}
    (hr : 1 < r) (hw : ∀ d, 0 < w d) (hst : ∀ d, g.stretch w d = r * w d) (d : G.Dart) :
    ∃ i, g.IsCusp (G.next^[i] d) := by
  by_contra hd
  push Not at hd
  let Z : Finset G.Dart := Finset.univ.filter fun a => ∀ i, ¬ g.IsCusp (G.next^[i] a)
  have hdZ : d ∈ Z := Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩
  -- a strand of such a cycle is left alone over such a cycle
  have key : ∀ s : g.Strands, s.1 ∈ Z → (s.over : G.Dart) ∈ Z ∧ s = (run s.over).head := by
    intro s hs
    have hs' := (Finset.mem_filter.1 hs).2
    obtain ⟨h, hm, -⟩ := hF.existsUnique s
    have hh : ∀ k, ¬ g.IsCusp (G.next^[k] h) := fun k hk => by
      obtain ⟨c, hc, hcm⟩ := hF.exists_isCusp_mem hg hk
      have h1 := (hF.onCycle_head_iterate h k).trans (onCycle_of_isChain (hF.isChain _) _ hcm)
      rw [lastStrand_fst] at h1
      obtain ⟨j, hj⟩ := (onCycle_of_isChain (hF.isChain h) _ hm).symm.trans h1
      rw [← hj, cycleDart] at hc
      exact hs' _ hc
    obtain rfl : s = (run h).head := by
      simpa [FoldRun.strands, hF.tail_eq_nil hg (show ¬ g.IsCusp h from hh 0)] using hm
    exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hF.over_head]; exact hh⟩,
      by rw [hF.over_head]⟩
  have h1 : ∑ a ∈ Z, r * w a ≤ ∑ a ∈ Z, w a := by
    calc ∑ a ∈ Z, r * w a = ∑ a ∈ Z, ∑ i : Fin (g.word a).length,
          w (Strand.over (⟨a, i⟩ : g.Strands)) :=
        Finset.sum_congr rfl fun a _ => by rw [← hst, stretch_eq_sum]
      _ = ∑ s ∈ Z.sigma fun a => (Finset.univ : Finset (Fin (g.word a).length)),
          w (Strand.over (s : g.Strands)) :=
        (Finset.sum_sigma Z (fun a => (Finset.univ : Finset (Fin (g.word a).length)))
          fun s => w (Strand.over (s : g.Strands))).symm
      _ ≤ ∑ a ∈ Z, w a := by
        rw [← Finset.sum_image (f := w) (g := fun s : g.Strands => (s.over : G.Dart))
          fun s hs t ht e => ?_]
        · refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun a _ _ => (hw a).le
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ha
          exact (key s (Finset.mem_sigma.1 hs).1).1
        · rw [(key s (Finset.mem_sigma.1 hs).1).2, (key t (Finset.mem_sigma.1 ht).1).2]
          exact congrArg (fun a => (run a).head) e
  have hpos : 0 < ∑ a ∈ Z, w a := Finset.sum_pos (fun a _ => hw a) ⟨d, hdZ⟩
  rw [← Finset.mul_sum] at h1
  nlinarith

theorem isChain_flatMap_run (hF : g.IsFolding run) : ∀ (k : ℕ) (a : G.Dart),
    (((List.range (k + 1)).map (G.next^[·] a)).flatMap fun h => (run h).strands).IsChain
      fun s t => t = g.subdivision.next s
  | 0, a => by simpa using hF.isChain a
  | k + 1, a => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.flatMap_cons,
      show ((G.next^[·] a) ∘ Nat.succ) = (G.next^[·] (G.next a)) from rfl]
    refine List.isChain_append.2 ⟨hF.isChain a, isChain_flatMap_run hF k (G.next a), ?_⟩
    intro x hx y hy
    rw [Option.mem_def, List.getLast?_eq_some_getLast (l := (run (G.next^[0] a)).strands)
      (List.cons_ne_nil _ _)] at hx
    rw [List.range_succ_eq_map, List.map_cons, List.flatMap_cons] at hy
    rw [show y = (run (G.next a)).head by simpa [FoldRun.strands] using hy.symm,
      show x = (run a).last from (Option.some.inj hx).symm]
    exact hF.head_next a

/-- **The strands between two cusps** are folded at both ends and outermost between. -/
theorem segment_eq (hF : g.IsFolding run) (hg : g.IsLegal) {c x c' : G.Dart} {n m : ℕ}
    {bk fw bk' : List g.Strands} (hc : g.IsCusp c) (hx : g.IsCusp x)
    (hblock : (run x).tail = bk ++ fw)
    (hlast : ((run x).head :: bk).getLast (List.cons_ne_nil _ _) = g.lastStrand c)
    (hn : 0 < n) (hcn : g.IsCusp (G.next^[n] c))
    (hcmin : ∀ i, 0 < i → i < n → ¬ g.IsCusp (G.next^[i] c))
    (hm : 0 < m) (hxm : g.IsCusp (G.next^[m] x))
    (hxmin : ∀ i, 0 < i → i < m → ¬ g.IsCusp (G.next^[i] x))
    (hblock' : ∃ fw', (run (G.next^[m] x)).tail = bk' ++ fw') (hc' : g.IsCusp c')
    (hlast' : ((run (G.next^[m] x)).head :: bk').getLast (List.cons_ne_nil _ _) =
      g.lastStrand c') :
    c' = G.next^[n] c ∧ (G.boundarySegment c n).flatMap g.strandList =
      fw ++ (G.boundarySegment x m).map (fun h => (run h).head) ++ bk' := by
  obtain ⟨fw', hblock'⟩ := hblock'
  let Q : g.Strands → Prop := fun s => ∃ a, g.IsCusp a ∧ s = g.lastStrand a
  have hQ : ∀ {h a}, g.IsCusp a → g.lastStrand a ∈ (run h).strands → ∀ b, g.IsCusp b →
      g.lastStrand b ∈ (run h).strands → a = b := by
    intro h a ha hma b hb hmb
    obtain ⟨h₀, -, hm₀, hu⟩ := hF.exists_isCusp_run hg hb
    obtain rfl := hF.eq_of_mem hmb hm₀
    exact hu a ha hma
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  set x' := G.next^[m + 1] x with hx'
  set S : List g.Strands := (G.boundarySegment c (n + 1)).flatMap g.strandList with hS
  -- the segment of the source
  obtain ⟨lst, hlst⟩ : ∃ lst, g.strandList (G.next^[n + 1] c) =
      lst ++ [g.lastStrand (G.next^[n + 1] c)] := by
    obtain ⟨l, hl⟩ := g.strandList_eq_cons (G.next^[n + 1] c)
    have hne : g.strandList (G.next^[n + 1] c) ≠ [] := by rw [hl]; exact List.cons_ne_nil _ _
    refine ⟨(g.strandList (G.next^[n + 1] c)).dropLast, ?_⟩
    conv_lhs => rw [← List.dropLast_append_getLast hne]
    congr 2
    rw [List.getLast_eq_getElem, g.getElem_strandList]
    have := g.length_word_reverse (G.next^[n + 1] c)
    exact strand_ext (g.lastStrand_fst _).symm (by
      simp only [strandList, lastStrand, strandRev, first, List.length_map, List.length_finRange]
      omega)
  have hsegl : G.boundarySegment c (n + 1) = G.boundarySegment c n ++ [G.next^[n + 1] c] := by
    simp [boundarySegment, List.range_succ]
  have hS' : S = (G.boundarySegment c n).flatMap g.strandList ++ lst ++
      [g.lastStrand (G.next^[n + 1] c)] := by
    rw [hS, hsegl, List.flatMap_append, List.flatMap_singleton, hlst, List.append_assoc]
  have hSchain : S.IsChain fun s t => t = g.subdivision.next s := by
    have hch : (G.next c :: ((List.range n).map (fun i => G.next^[i + 2] c) ++
        [G.next^[n + 2] c])).IsChain fun p q => q = G.next p := by
      have : G.next c :: ((List.range n).map (fun i => G.next^[i + 2] c) ++ [G.next^[n + 2] c]) =
          (List.range (n + 2)).map fun i => G.next^[i + 1] c := by
        rw [List.range_succ_eq_map (n := n + 1), List.map_cons, List.map_map,
          List.range_succ, List.map_append, List.map_singleton]
        rfl
      rw [this, List.isChain_map]
      exact (List.isChain_range_succ _ (n + 1)).2 fun i _ =>
        Function.iterate_succ_apply' _ _ _
    have := g.isChain_flatMap_strandList _ _ _ hch
    rw [show G.next c :: (List.range n).map (fun i => G.next^[i + 2] c) =
      G.boundarySegment c (n + 1) by
        simp [boundarySegment, List.range_succ_eq_map, Function.comp_def]] at this
    exact this.prefix (List.prefix_append _ _)
  have hShead : S.head? = some (g.first (G.next c)) := by
    obtain ⟨l, hl⟩ := g.strandList_eq_cons (G.next c)
    simp [hS, boundarySegment, List.range_succ_eq_map, hl]
  have hSQ : ∀ s ∈ (G.boundarySegment c n).flatMap g.strandList ++ lst, ¬ Q s := by
    rintro s hs ⟨a, ha, rfl⟩
    rcases List.mem_append.1 hs with hs | hs
    · obtain ⟨b, hb, hsb⟩ := List.mem_flatMap.1 hs
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
      obtain ⟨j, -, hj⟩ := List.mem_map.1 hsb
      have : G.next^[i + 1] c = a := by simpa using congrArg Sigma.fst hj
      exact hcmin (i + 1) i.succ_pos (by simpa using hi) (this ▸ ha)
    · have hnd : (g.strandList (G.next^[n + 1] c)).Nodup := (List.nodup_finRange _).map
        fun i j h => Fin.ext (congrArg (fun s : g.Strands => (s.2 : ℕ)) h)
      have hsm : g.lastStrand a ∈ g.strandList (G.next^[n + 1] c) :=
        hlst ▸ List.mem_append_left _ hs
      obtain ⟨j, -, hj⟩ := List.mem_map.1 hsm
      obtain rfl : G.next^[n + 1] c = a := by simpa using congrArg Sigma.fst hj
      rw [hlst] at hnd
      exact (List.nodup_append.1 hnd).2.2 _ hs _ (List.mem_singleton_self _) rfl
  -- the runs over the segment of the image
  set T : List g.Strands := fw ++ (G.boundarySegment x (m + 1)).map (fun h => (run h).head) ++ bk'
    with hT
  set mid := (G.boundarySegment x m).map (fun h => (run h).head) with hmid
  have hflat : (G.boundarySegment x m).flatMap (fun h => (run h).strands) = mid := by
    rw [hmid, List.map_eq_flatMap]
    refine List.flatMap_congr fun h hh => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hh
    show (run (G.next^[i + 1] x)).head :: (run (G.next^[i + 1] x)).tail = _
    rw [hF.tail_eq_nil hg (hxmin (i + 1) i.succ_pos (by simpa using hi))]
  have hsegx : G.boundarySegment x (m + 1) = G.boundarySegment x m ++ [x'] := by
    simp [boundarySegment, List.range_succ, hx']
  obtain ⟨pre, hpre⟩ : ∃ pre, (run x').head :: bk' = pre ++ [g.lastStrand c'] :=
    ⟨_, by rw [← hlast', List.dropLast_append_getLast]⟩
  have hT' : T = fw ++ mid ++ pre ++ [g.lastStrand c'] := by
    rw [List.append_assoc _ pre, ← hpre, hT, hsegx, List.map_append, hmid]
    simp
  have hlong := hF.isChain_flatMap_run (m + 1) x
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.flatMap_cons,
    show ((G.next^[·] x) ∘ Nat.succ) = (fun i => G.next^[i + 1] x) from rfl,
    show ((List.range (m + 1)).map fun i => G.next^[i + 1] x) = G.boundarySegment x (m + 1)
      from rfl, hsegx, List.flatMap_append, List.flatMap_singleton, hflat] at hlong
  have hlong' : (((run x).head :: bk) ++ T ++ fw').IsChain
      fun s t => t = g.subdivision.next s := by
    refine cast (congrArg (List.IsChain _) ?_) hlong
    simp [FoldRun.strands, hblock, hblock', hT, hsegx, hmid]
  have h1 := List.isChain_append.1 hlong'.left_of_append
  have hThead : T.head? = some (g.first (G.next c)) := by
    obtain ⟨t, T', hTc⟩ := List.exists_cons_of_ne_nil (show T ≠ [] by rw [hT']; simp)
    have := h1.2.2 _ (List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)) t (by simp [hTc])
    rw [hTc, List.head?_cons, this, hlast]
    exact congrArg some (next_lastStrand g c)
  have hTQ : ∀ s ∈ fw ++ mid ++ pre, ¬ Q s := by
    rintro s hs ⟨a, ha, rfl⟩
    rcases List.mem_append.1 hs with hs | hs
    · rcases List.mem_append.1 hs with hs | hs
      · have hl' : g.lastStrand c ∈ (run x).head :: bk := hlast ▸ List.getLast_mem _
        have hstr : (run x).strands = ((run x).head :: bk) ++ fw := by
          simp [FoldRun.strands, hblock]
        obtain rfl := hQ ha (hstr ▸ List.mem_append_right _ hs) c hc
          (hstr ▸ List.mem_append_left _ hl')
        exact (List.nodup_append.1 (hstr ▸ hF.nodup x)).2.2 _ hl' _ hs rfl
      · obtain ⟨b, hb, hsb⟩ := List.mem_map.1 hs
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
        exact hxmin (i + 1) i.succ_pos (by simpa using hi)
          (hF.isCusp_of_mem hg ha (hsb ▸ List.mem_cons_self))
    · have hstr : (run x').strands = pre ++ [g.lastStrand c'] ++ fw' := by
        rw [← hpre]
        simp [FoldRun.strands, hblock']
      obtain rfl := hQ (h := x') ha (by rw [hstr]; simp [hs]) c' hc' (by rw [hstr]; simp)
      exact (List.nodup_append.1 (List.nodup_append.1 (hstr ▸ hF.nodup x')).1).2.2 _ hs _
        (List.mem_singleton_self _) rfl
  have heq := eq_of_isChain_until (hS' ▸ hSchain) (hT' ▸ h1.2.1)
    (by rw [← hS', ← hT', hShead, hThead]) hSQ hTQ ⟨_, hcn, rfl⟩ ⟨c', hc', rfl⟩
  refine ⟨?_, hS'.trans (heq.trans hT'.symm)⟩
  exact (g.lastStrand_injective (List.singleton_injective (List.append_inj' heq rfl).2)).symm

end IsFolding

end FatMap

end FatGraph

end Surface

end
