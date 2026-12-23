/-
Some components of a drawn tangle, with the word of the diagram read on them.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.DrawnWrithe
import Canon.Lemmas.Kontsevich.Combinatorial.DrawsMarks
import Canon.Lemmas.Kontsevich.Combinatorial.LinkBox

/-!
# Some components of a drawn tangle

Keep some closed curves of a tangle.  The diagram of what is kept reads, window by window, as the
diagram of the tangle: a node stays when all ends of its piece are kept and disappears otherwise,
and the passive strands that are kept stay on their sides of it.

* `SkeinStructure.LoopExpansion.selectCircles`: the tangle of some of the closed curves.
* `SkeinStructure.LoopExpansion.keptSigns`, `SkeinStructure.LoopExpansion.keptSlab`: what is kept
  of a word of signs and of a slab.
* `SkeinStructure.LoopExpansion.isMorseWord_selectCircles`: the word of what is kept.
-/

open Set Filter Topology Autonomous.WordCat TangleB
open Kontsevich Kontsevich.CutWalk

namespace SkeinStructure.LoopExpansion

section select

variable {a c c' : ℕ}

/-- The tangle of the arcs and of some of the closed curves of `T`. -/
def selectCircles (T : TangleB a c) (e : Fin c' ↪ Fin c) : TangleB a c' where
  width := T.width
  height := T.height
  width_pos := T.width_pos
  height_pos := T.height_pos
  arc := T.arc
  circle j := T.circle (e j)
  arc_contDiff := T.arc_contDiff
  circle_contDiff _ := T.circle_contDiff _
  circle_periodic _ := T.circle_periodic _
  arc_deriv_ne_zero := T.arc_deriv_ne_zero
  circle_deriv_ne_zero _ := T.circle_deriv_ne_zero _
  arc_injective := T.arc_injective
  circle_injective j j' t ht t' ht' h :=
    ⟨e.injective (T.circle_injective (e j) (e j') t ht t' ht' h).1,
      (T.circle_injective (e j) (e j') t ht t' ht' h).2⟩
  arc_ne_circle i j := T.arc_ne_circle i (e j)
  arc_mem_openBox := T.arc_mem_openBox
  circle_mem_openBox _ := T.circle_mem_openBox _
  arc_zero_mem := T.arc_zero_mem
  arc_one_mem := T.arc_one_mem

variable (T : TangleB a c) (e : Fin c' ↪ Fin c)

/-- The closed curves that are kept. -/
@[simp]
theorem selectCircles_circle (j : Fin c') : (selectCircles T e).circle j = T.circle (e j) := rfl

/-- The box stays. -/
@[simp]
theorem selectCircles_width : (selectCircles T e).width = T.width := rfl

/-- The box stays. -/
@[simp]
theorem selectCircles_height : (selectCircles T e).height = T.height := rfl

/-- The points that are kept are points of the tangle. -/
theorem jets_selectCircles_subset : (selectCircles T e).jets ⊆ T.jets := fun _ hj =>
  hj.imp id fun ⟨k, t, h⟩ => ⟨e k, t, h⟩

/-- Of a tangle without arcs the points of the chosen curves are kept. -/
theorem mem_jets_selectCircles_iff {T : TangleB 0 c} {κ : Fin c} {τ : ℝ} :
    (T.circle κ τ, deriv (T.circle κ) τ) ∈ (selectCircles T e).jets ↔ κ ∈ range e := by
  constructor
  · rintro (⟨i, -⟩ | ⟨j, t, h⟩)
    · exact i.elim0
    · exact ⟨j, (T.circle_eq_imp (congrArg Prod.fst h)).1.symm⟩
  · rintro ⟨j, rfl⟩
    exact Or.inr ⟨j, τ, rfl⟩

/-- A node of which all branches are kept is a node of what is kept. -/
theorem isNode_selectCircles {T : TangleB 0 c} {q : ℝ × ℝ} {g : Gen RibbonCat.sig}
    (h : T.IsNode q g)
    (hk : ∀ j ∈ T.jets, proj j.1 = q → j ∈ (selectCircles T e).jets) :
    (selectCircles T e).IsNode q g := by
  have hsub := jets_selectCircles_subset T e
  cases g with
  | box g =>
    obtain ⟨j, hj, j', hj', hjq, hjq', hy, hall, hrest⟩ := h
    exact ⟨j, hk j hj hjq, j', hk j' hj' hjq', hjq, hjq', hy,
      fun J hJ => hall J (hsub hJ), hrest⟩
  | cup s | cap s =>
    obtain ⟨κ, t, ht, hq, hd, h2, hx, hs, hall⟩ := h
    rcases κ with i | i
    · exact i.elim0
    · obtain ⟨i', rfl⟩ := (mem_jets_selectCircles_iff e).1
        (hk (T.circle i t, deriv (T.circle i) t) (Or.inr ⟨i, t, rfl⟩) hq)
      exact ⟨Sum.inr i', t, mem_univ _, hq, hd, h2, hx, hs, fun J hJ => hall J (hsub hJ)⟩

end select

/-- The letters of a word at the places in `S`. -/
def keptSigns (S : ℕ → Bool) : List Bool → List Bool
  | [] => []
  | x :: l => if S 0 then x :: keptSigns (fun i => S (i + 1)) l else keptSigns (fun i =>
      S (i + 1)) l

/-- The letters kept of two words after one another. -/
theorem keptSigns_append : ∀ (S : ℕ → Bool) (l l' : List Bool),
    keptSigns S (l ++ l') = keptSigns S l ++ keptSigns (fun i => S (l.length + i)) l'
  | S, [], l' => by simp [keptSigns]
  | S, x :: l, l' => by
    simp only [List.cons_append, keptSigns, keptSigns_append (fun i => S (i + 1)) l l',
      List.length_cons, show ∀ i, l.length + i + 1 = l.length + 1 + i from fun i => by omega]
    split_ifs <;> simp

/-- A word all of whose places are kept stays. -/
theorem keptSigns_eq_self : ∀ {S : ℕ → Bool} {l : List Bool},
    (∀ i < l.length, S i = true) → keptSigns S l = l
  | S, [], _ => rfl
  | S, x :: l, h => by
    simp [keptSigns, h 0 (by simp),
      keptSigns_eq_self (l := l) fun i hi => h (i + 1) (by simp [hi])]

/-- The letters of the kept members of a list. -/
theorem map_filter_eq_keptSigns {α : Type*} (f : α → Bool) (p : α → Bool) :
    ∀ (S : ℕ → Bool) (as : List α), (∀ i (h : i < as.length), p as[i] = S i) →
      (as.filter p).map f = keptSigns S (as.map f)
  | S, [], _ => rfl
  | S, a :: as, h => by
    have h0 : p a = S 0 := h 0 (by simp)
    simp only [List.map_cons, keptSigns, ← h0, List.filter_cons,
      ← map_filter_eq_keptSigns f p (fun i => S (i + 1)) as fun i hi =>
        h (i + 1) (by simp [hi])]
    split_ifs <;> simp

/-- What is kept of a slab: the slab without the strands that are not kept if all ends of its
piece are kept, and nothing otherwise; `Sb` and `St` say which places are kept below and
above. -/
def keptSlab (Sb St : ℕ → Bool) (s : Slab RibbonCat.sig) : List (Slab RibbonCat.sig) :=
  if (∀ i < s.gen.dom.length, Sb (s.left.length + i) = true) ∧
      (∀ i < s.gen.cod.length, St (s.left.length + i) = true) then
    [⟨keptSigns Sb s.left, s.gen,
      keptSigns (fun i => Sb (s.left.length + s.gen.dom.length + i)) s.right⟩]
  else []

/-- A slab with all its strands kept stays. -/
theorem keptSlab_eq_self {Sb St : ℕ → Bool} {s : Slab RibbonCat.sig}
    (hb : ∀ i < s.src.length, Sb i = true) (ht : ∀ i < s.tgt.length, St i = true) :
    keptSlab Sb St s = [s] := by
  simp only [Slab.src, Slab.tgt, List.length_append] at hb ht
  rw [keptSlab, if_pos ⟨fun i hi => hb _ (by omega), fun i hi => ht _ (by omega)⟩,
    keptSigns_eq_self fun i hi => hb i (by omega),
    keptSigns_eq_self fun i hi => hb _ (by omega)]

/-- A slab with an end of its piece below not kept disappears. -/
theorem keptSlab_eq_nil_of_bot {Sb St : ℕ → Bool} {s : Slab RibbonCat.sig} {i : ℕ}
    (hi : i < s.gen.dom.length) (h : Sb (s.left.length + i) = false) : keptSlab Sb St s = [] :=
  if_neg fun hk => Bool.false_ne_true (h ▸ hk.1 i hi)

/-- A slab with an end of its piece above not kept disappears. -/
theorem keptSlab_eq_nil_of_top {Sb St : ℕ → Bool} {s : Slab RibbonCat.sig} {i : ℕ}
    (hi : i < s.gen.cod.length) (h : St (s.left.length + i) = false) : keptSlab Sb St s = [] :=
  if_neg fun hk => Bool.false_ne_true (h ▸ hk.2 i hi)

variable {k k' : ℕ} {T : TangleB 0 k} {e : Fin k' ↪ Fin k}

/-- The list of the points of a level counts the points on the left. -/
theorem ncard_levelJets_getElem {x₀ x₁ z : ℝ} {js : List ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))}
    (hm : ∀ j, j ∈ js ↔ j ∈ T.levelJets x₀ x₁ z)
    (hp : js.Pairwise fun j j' => j.1.1 < j'.1.1) {i : ℕ} (hi : i < js.length) :
    (T.levelJets x₀ js[i].1.1 z).ncard = i := by
  classical
  have hp' := List.pairwise_iff_getElem.1 hp
  have hset : T.levelJets x₀ js[i].1.1 z = ((js.take i).toFinset : Set _) := by
    ext j
    rw [List.coe_toFinset, mem_ofPred_eq, List.mem_take_iff_getElem]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      obtain ⟨m, hm', rfl⟩ := List.getElem_of_mem ((hm j).2
        ⟨h1, h2, h3, h4.trans ((hm _).1 (List.getElem_mem hi)).2.2.2⟩)
      refine ⟨m, lt_min ?_ hm', rfl⟩
      by_contra hle
      rcases (not_lt.1 hle).eq_or_lt with rfl | hlt
      · exact lt_irrefl _ h4
      · exact lt_asymm h4 (hp' _ _ hi hm' hlt)
    · rintro ⟨m, hm', rfl⟩
      have hmi : m < i := hm'.trans_le (min_le_left _ _)
      obtain ⟨h1, h2, h3, -⟩ := (hm _).1 (List.getElem_mem (hmi.trans hi))
      exact ⟨h1, h2, h3, hp' _ _ (hmi.trans hi) hi hmi⟩
  rw [hset, ncard_coe_finset,
    List.toFinset_card_of_nodup ((hp.imp fun hlt he => hlt.ne (by rw [he])).sublist
      (List.take_sublist _ _)), List.length_take, min_eq_left hi.le]

/-- **The kept points of a level.** -/
theorem isStrandWord_selectCircles {x₀ x₁ z : ℝ} {l : List Bool}
    (h : T.IsStrandWord x₀ x₁ z l) (S : ℕ → Bool)
    (hS : ∀ κ τ, (T.circle κ τ).2.2 = z → x₀ < (T.circle κ τ).1 → (T.circle κ τ).1 < x₁ →
      (S (T.levelJets x₀ (T.circle κ τ).1 z).ncard = true ↔ κ ∈ range e)) :
    (selectCircles T e).IsStrandWord x₀ x₁ z (keptSigns S l) := by
  classical
  obtain ⟨js, hm, hp, hr, rfl⟩ := h
  refine ⟨js.filter fun j => decide (j ∈ (selectCircles T e).jets), fun j => ?_, hp.filter _,
    fun j hj => hr j (List.mem_of_mem_filter hj), ?_⟩
  · simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨hj, hk⟩ => ⟨hk, ((hm j).1 hj).2⟩,
      fun hj => ⟨(hm j).2 ⟨jets_selectCircles_subset T e hj.1, hj.2⟩, hj.1⟩⟩
  · refine (map_filter_eq_keptSigns _ _ S js fun i hi => ?_).symm
    obtain ⟨hj, hz, h0, h1⟩ := (hm _).1 (List.getElem_mem hi)
    obtain ⟨κ, τ, hκ⟩ := exists_circle_of_mem_jets hj
    have hn := ncard_levelJets_getElem hm hp hi
    rw [hκ] at hz h0 h1 hn ⊢
    refine Bool.eq_iff_iff.2 ?_
    rw [decide_eq_true_eq, mem_jets_selectCircles_iff e, ← hS κ τ hz h0 h1, hn]

/-- The kept points of a regular level, by their places. -/
theorem isLevelWord_selectCircles {z : ℝ} {l : List Bool} (h : T.IsLevelWord 0 T.width z l)
    {S : ℕ → Bool}
    (hS : ∀ κ τ, circleHeight T κ τ = z → (S (circlePlace T κ τ) = true ↔ κ ∈ range e)) :
    (selectCircles T e).IsLevelWord 0 (selectCircles T e).width z (keptSigns S l) :=
  ⟨fun j hj => h.1 j (jets_selectCircles_subset T e hj),
    isStrandWord_selectCircles h.2 S fun κ τ hz _ _ => by
      rw [← hS κ τ hz, circlePlace, show circleHeight T κ τ = z from hz]⟩

/-- A regular level stays regular. -/
theorem exists_isLevelWord_selectCircles {z : ℝ} {l : List Bool}
    (h : T.IsLevelWord 0 T.width z l) :
    ∃ l', (selectCircles T e).IsLevelWord 0 (selectCircles T e).width z l' := by
  classical
  obtain ⟨hc, hw⟩ := h
  obtain ⟨js, hm, hp, hr, -⟩ := hw
  refine ⟨_, fun j hj => hc j (jets_selectCircles_subset T e hj),
    js.filter fun j => decide (j ∈ (selectCircles T e).jets), fun j => ?_, hp.filter _,
    fun j hj => hr j (List.mem_of_mem_filter hj), rfl⟩
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨hj, hk⟩ => ⟨hk, ((hm j).1 hj).2⟩,
    fun hj => ⟨(hm j).2 ⟨jets_selectCircles_subset T e hj.1, hj.2⟩, hj.1⟩⟩

section layer

variable {lo hi ζ : ℝ} {s : Slab RibbonCat.sig} (hlo : lo < ζ) (hhi : ζ < hi)
  (hlay : T.IsLayerAt 0 T.width ζ s)
  (hreg : ∀ z ∈ Icc lo hi, z ≠ ζ → ∃ l, T.IsLevelWord 0 T.width z l)
include hlo hhi hlay hreg

omit hlo hhi in
/-- A closed curve leaves every window with one node. -/
theorem exists_outside (κ : Fin k) : ∃ σ, circleHeight T κ σ ∉ Ioo lo hi := by
  by_contra! hall
  have hc := (T.contDiff_circleHeight κ).continuous
  have hext : ∀ r, (deriv (T.circle κ) r).2.2 = 0 → circleHeight T κ r = ζ := fun r hr0 => by
    by_contra hne
    obtain ⟨l, hl⟩ := hreg _ (Ioo_subset_Icc_self (hall r)) hne
    exact vert_ne_zero_of_isLevelWord hl hr0
  obtain ⟨r, -, hr⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    (nonempty_Icc.2 zero_le_one) hc.continuousOn
  obtain ⟨r', -, hr'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
    (nonempty_Icc.2 zero_le_one) hc.continuousOn
  have hred : ∀ τ, ∃ u ∈ Icc (0 : ℝ) 1, circleHeight T κ τ = circleHeight T κ u := fun τ => by
    obtain ⟨u, hu, he⟩ := (T.circleHeight_periodic κ).exists_mem_Ico₀ zero_lt_one τ
    exact ⟨u, Ico_subset_Icc_self hu, he⟩
  have hmax : ∀ τ, circleHeight T κ τ ≤ circleHeight T κ r := fun τ => by
    obtain ⟨u, hu, he⟩ := hred τ
    exact he ▸ hr hu
  have hmin : ∀ τ, circleHeight T κ r' ≤ circleHeight T κ τ := fun τ => by
    obtain ⟨u, hu, he⟩ := hred τ
    exact he ▸ hr' hu
  have hconst : ∀ τ, circleHeight T κ τ = ζ := fun τ =>
    le_antisymm ((hmax τ).trans_eq (hext r (IsLocalMax.hasDerivAt_eq_zero
      (Eventually.of_forall hmax) (hasDerivAt_circleHeight T κ r))))
      ((hext r' (IsLocalMin.hasDerivAt_eq_zero
        (Eventually.of_forall hmin) (hasDerivAt_circleHeight T κ r'))).ge.trans (hmin τ))
  have hzero : ∀ τ, (deriv (T.circle κ) τ).2.2 = 0 := fun τ =>
    IsLocalMax.hasDerivAt_eq_zero
      (Eventually.of_forall fun σ => ((hconst σ).trans (hconst τ).symm).le)
      (hasDerivAt_circleHeight T κ τ)
  obtain ⟨-, x, -, -, hn, hL, hR⟩ := hlay
  have hq : ∀ τ, proj (T.circle κ τ) = (x, ζ) := fun τ => by
    obtain ⟨hj, hz, h0, h1⟩ := jet_mem_levelJets T κ τ
    refine Prod.ext ?_ (hconst τ)
    rcases lt_trichotomy (T.circle κ τ).1 x with hlt | heq | hgt
    · obtain ⟨js, hm, -, hr, -⟩ := hL
      exact absurd (hzero τ) (hr _ ((hm _).2 ⟨hj, hconst τ, h0, hlt⟩))
    · exact heq
    · obtain ⟨js, hm, -, hr, -⟩ := hR
      exact absurd (hzero τ) (hr _ ((hm _).2 ⟨hj, hconst τ, hgt, h1⟩))
  cases hg : s.gen with
  | box g =>
    rw [hg] at hn
    obtain ⟨J, hJ, J', hJ', -, -, -, hall', hw, hw', -⟩ := hn
    rcases hall' _ (jet_mem_levelJets T κ 0).1 (hq 0) with h | h
    · exact hw (T.jets_ext (jet_mem_levelJets T κ 0).1 hJ h ▸ hzero 0)
    · exact hw' (T.jets_ext (jet_mem_levelJets T κ 0).1 hJ' h ▸ hzero 0)
  | cup b | cap b =>
    rw [hg] at hn
    obtain ⟨κ', t, -, -, -, -, -, -, hall'⟩ := hn
    obtain ⟨-, n, hn'⟩ := T.circle_eq_imp ((hall' _ (jet_mem_levelJets T κ (1 / 2)).1 (hq _)).trans
      (hall' _ (jet_mem_levelJets T κ 0).1 (hq 0)).symm)
    have h2 : (2 * n : ℝ) = 1 := by linarith
    have h3 : 2 * n = (1 : ℤ) := by exact_mod_cast h2
    omega

/-- A curve through a regular point on the left of the node keeps its place. -/
theorem exists_ends_left {x : ℝ} (hL : T.IsStrandWord 0 x ζ s.left) (hx : ∀ j ∈ T.jets,
      j.1.2.2 = ζ → 0 < j.1.1 → j.1.1 < x → j.2.2.2 ≠ 0)
    {κ : Fin k} {τ₀ : ℝ} (hz : circleHeight T κ τ₀ = ζ) (hlt : (T.circle κ τ₀).1 < x) :
    ∃ t t', circleHeight T κ t = lo ∧ circleHeight T κ t' = hi ∧
      circlePlace T κ t = (T.levelJets 0 (T.circle κ τ₀).1 ζ).ncard ∧
      circlePlace T κ t' = (T.levelJets 0 (T.circle κ τ₀).1 ζ).ncard := by
  have hw : (deriv (T.circle κ) τ₀).2.2 ≠ 0 :=
    hx _ (jet_mem_levelJets T κ τ₀).1 hz (T.circle_mem_openBox κ τ₀).1 hlt
  obtain ⟨σ, hσ⟩ := exists_outside hlay hreg κ
  obtain ⟨t, t', hp, hmem⟩ := exists_passage (hz ▸ hlo) (hz ▸ hhi) hσ
  obtain ⟨u, hu, hux, hfree⟩ := exists_free_left hL.finite_levelJets
    ((T.circle_mem_openBox κ τ₀).1.trans hlt) le_rfl
  have hlu : (T.circle κ τ₀).1 < u := by
    by_contra hle
    exact hfree _ (jet_mem_levelJets T κ τ₀).1 hz (not_lt.1 hle) hlt
  have hcl : T.IsClearLevel 0 u (circleHeight T κ τ₀) := fun j hj hjz =>
    ⟨(T.fst_mem_Ioo_of_mem_jets hj).1.ne',
      fun e => hfree j hj (hjz.trans hz) e.ge (e.trans_lt hux)⟩
  obtain ⟨l, hl⟩ := (hz.symm ▸ hL).exists_restrict le_rfl hux.le
  obtain ⟨L₁, R₁, -, hn, hev⟩ := IsLevelWord.eventually_place (κ := κ) (t := τ₀) ⟨hcl, hl⟩
    (T.circle_mem_openBox κ τ₀).1 hlu
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp.ends_of_eventually hlo hhi hlay hreg hmem hz
    (Pb := fun n => n = L₁.length) (Pa := fun n => n = L₁.length)
    (hev.mono fun τ hτ => ⟨fun _ => hτ, fun _ => hτ⟩)
  have hplace : L₁.length = (T.levelJets 0 (T.circle κ τ₀).1 ζ).ncard := by
    rw [← hz]
    exact hev.self_of_nhds.symm
  have hne := hp.height_ne hlo hhi hlay hreg hmem hz hw
  rw [← hplace]
  rcases hp.left with e | e <;> rcases hp.right with e' | e'
  · exact absurd (e.trans e'.symm) hne
  · exact ⟨t, t', e, e', h1 e, h4 e'⟩
  · exact ⟨t', t, e', e, h3 e', h2 e⟩
  · exact absurd (e.trans e'.symm) hne

variable {Sb St : ℕ → Bool}
  (hb : ∀ κ τ, circleHeight T κ τ = lo → (Sb (circlePlace T κ τ) = true ↔ κ ∈ range e))
  (ht : ∀ κ τ, circleHeight T κ τ = hi → (St (circlePlace T κ τ) = true ↔ κ ∈ range e))
include hb ht

/-- All branches of the node are kept when all ends of its piece are, and conversely. -/
theorem forall_mem_jets_selectCircles_iff {x : ℝ} (hn : T.IsNode (x, ζ) s.gen) :
    (∀ j ∈ T.jets, proj j.1 = (x, ζ) → j ∈ (selectCircles T e).jets) ↔
      (∀ i < s.gen.dom.length, Sb (s.left.length + i) = true) ∧
        ∀ i < s.gen.cod.length, St (s.left.length + i) = true := by
  cases hg : s.gen with
  | box b =>
    rw [hg] at hn
    obtain ⟨J, hJ, J', hJ', hJq, hJq', hy, hall, hw, hw', hslope, -⟩ := hn
    obtain ⟨κ, σ, rfl⟩ := exists_circle_of_mem_jets hJ
    obtain ⟨κ', σ', rfl⟩ := exists_circle_of_mem_jets hJ'
    have hne : T.circle κ σ ≠ T.circle κ' σ' := fun e => hy (by rw [e])
    have hs : circleSlope T κ' σ' < circleSlope T κ σ := hslope
    -- the ends of one branch
    have branch : ∀ {κ κ' : Fin k} {σ σ' : ℝ}, (deriv (T.circle κ) σ).2.2 ≠ 0 →
        proj (T.circle κ σ) = (x, ζ) → proj (T.circle κ' σ') = (x, ζ) →
        T.circle κ' σ' ≠ T.circle κ σ → ∀ d,
        d = (if circleSlope T κ' σ' < circleSlope T κ σ then 0 else 1) →
        (Sb (s.left.length + d) = true ↔ κ ∈ range e) ∧
          (St (s.left.length + (1 - d)) = true ↔ κ ∈ range e) := by
      intro κ κ' σ σ' hw hq hq' hne d hd
      have hz : circleHeight T κ σ = ζ := congrArg Prod.snd hq
      obtain ⟨ρ, hρ⟩ := exists_outside hlay hreg κ
      obtain ⟨t, t', hp, hmem⟩ := exists_passage (hz ▸ hlo) (hz ▸ hhi) hρ
      obtain ⟨⟨a₁, a₂⟩, a₃, a₄⟩ :=
        hp.crossing_branch hlo hhi hlay hreg hg hmem hz (hq'.trans hq.symm) hne
      have hne' := hp.height_ne hlo hhi hlay hreg hmem hz hw
      subst hd
      rcases hp.left with e | e <;> rcases hp.right with e' | e'
      · exact absurd (e.trans e'.symm) hne'
      · exact ⟨a₁ e ▸ hb _ _ e, a₄ e' ▸ ht _ _ e'⟩
      · exact ⟨a₃ e' ▸ hb _ _ e', a₂ e ▸ ht _ _ e⟩
      · exact absurd (e.trans e'.symm) hne'
    obtain ⟨b0, t1⟩ := branch hw hJq hJq' hne.symm 0 (by rw [if_pos hs])
    obtain ⟨b1, t0⟩ := branch hw' hJq' hJq hne 1 (by rw [if_neg hs.not_gt])
    simp only [Gen.dom, Gen.cod, RibbonCat.sig, List.length_cons, List.length_nil]
    constructor
    · intro h
      have h1 := (mem_jets_selectCircles_iff e).1 (h _ hJ hJq)
      have h2 := (mem_jets_selectCircles_iff e).1 (h _ hJ' hJq')
      constructor <;> intro i hi <;> interval_cases i
      exacts [b0.2 h1, b1.2 h2, t0.2 h2, t1.2 h1]
    · rintro ⟨hb', -⟩ j hj hq
      rcases hall j hj hq with h | h
      · rw [T.jets_ext hj hJ h]
        exact (mem_jets_selectCircles_iff e).2 (b0.1 (hb' 0 (by norm_num)))
      · rw [T.jets_ext hj hJ' h]
        exact (mem_jets_selectCircles_iff e).2 (b1.1 (hb' 1 (by norm_num)))
  | cup b | cap b =>
    rw [hg] at hn
    obtain ⟨κ₁, σ, -, hq, hd, -, -, -, hall⟩ := hn
    rcases κ₁ with i₁ | κ
    · exact i₁.elim0
    change (deriv (T.circle κ) σ).2.2 = 0 at hd
    change proj (T.circle κ σ) = (x, ζ) at hq
    change ∀ j ∈ T.jets, proj j.1 = (x, ζ) → j.1 = T.circle κ σ at hall
    have hz : circleHeight T κ σ = ζ := congrArg Prod.snd hq
    have hjet := jet_mem_levelJets T κ σ
    obtain ⟨x', u, v, hu₀, hux, hxv, -, hn', hL', hR', hLu, -, hmid, -, -, -⟩ := hlay.exists_windows
    have hx' : (T.circle κ σ).1 = x' := by
      rw [hz] at hjet
      obtain ⟨hj, -, h0, h1⟩ := hjet
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨js, hm, -, hr, -⟩ := hL'
        exact hr _ ((hm _).2 ⟨hj, hz, h0, hlt⟩) hd
      · obtain ⟨js, hm, -, hr, -⟩ := hR'
        exact hr _ ((hm _).2 ⟨hj, hz, hgt, h1⟩) hd
    rw [hg] at hmid
    have hev := eventually_circlePlace_node (κ := κ) hz hLu hmid hu₀.le
      (hux.trans_eq hx'.symm) (hx'.trans_lt hxv)
    obtain ⟨ρ, hρ⟩ := exists_outside hlay hreg κ
    obtain ⟨t, t', hp, hmem⟩ := exists_passage (hz ▸ hlo) (hz ▸ hhi) hρ
    obtain ⟨⟨a₁, a₂⟩, a₃, a₄⟩ := hp.ends_of_eventually hlo hhi hlay hreg hmem hz
      (Pb := fun n => ∃ i < (s.gen.dom).length, n = s.left.length + i)
      (Pa := fun n => ∃ i < (s.gen.cod).length, n = s.left.length + i)
      (hev.mono fun τ hτ => ⟨fun h => hg ▸ (hτ.1 h).1, fun h => hg ▸ (hτ.2 h).1⟩)
    rw [hg] at a₁ a₂ a₃ a₄
    have hkept : (∀ j ∈ T.jets, proj j.1 = (x, ζ) → j ∈ (selectCircles T e).jets) ↔
        κ ∈ range e :=
      ⟨fun h => (mem_jets_selectCircles_iff e).1 (h _ hjet.1 hq), fun h j hj hjq => by
        rw [T.jets_ext hj hjet.1 (hall j hj hjq)]
        exact (mem_jets_selectCircles_iff e).2 h⟩
    rw [hkept]
    simp only [Gen.dom, Gen.cod, List.length_cons, List.length_nil, Nat.not_lt_zero,
      IsEmpty.forall_iff, false_and, exists_false, implies_true, and_true,
          true_and] at a₁ a₂ a₃ a₄ ⊢
    first
    | (have e1 := hp.left.resolve_left a₁
       have e2 := hp.right.resolve_left a₃
       obtain ⟨i, hi₁, p1⟩ := a₂ e1
       obtain ⟨i', hi₂, p2⟩ := a₄ e2
       have hii := hp.place_ne hlo hhi hreg (e1.trans e2.symm)
       rw [p1, p2] at hii
       have k1 := ht _ _ e1
       have k2 := ht _ _ e2
       rw [p1] at k1
       rw [p2] at k2
       refine ⟨fun h n hn' => ?_, fun h => k1.1 (h i hi₁)⟩
       obtain rfl | rfl : n = i ∨ n = i' := by omega
       exacts [k1.2 h, k2.2 h])
    | (have e1 := hp.left.resolve_right a₂
       have e2 := hp.right.resolve_right a₄
       obtain ⟨i, hi₁, p1⟩ := a₁ e1
       obtain ⟨i', hi₂, p2⟩ := a₃ e2
       have hii := hp.place_ne hlo hhi hreg (e1.trans e2.symm)
       rw [p1, p2] at hii
       have k1 := hb _ _ e1
       have k2 := hb _ _ e2
       rw [p1] at k1
       rw [p2] at k2
       refine ⟨fun h n hn' => ?_, fun h => k1.1 (h i hi₁)⟩
       obtain rfl | rfl : n = i ∨ n = i' := by omega
       exacts [k1.2 h, k2.2 h])

/-- **A window with one node.** -/
theorem isWordIn_selectCircles_layer (h0 : 0 ≤ lo) (h1 : hi ≤ T.height) {lb lt' : List Bool}
    (hlb : T.IsLevelWord 0 T.width lo lb) (hlt' : T.IsLevelWord 0 T.width hi lt') :
    (selectCircles T e).IsWordIn 0 (selectCircles T e).width lo hi [] (keptSlab Sb St s) := by
  classical
  have hone : T.IsWordIn 0 T.width lo hi [] [s] :=
    ⟨[ζ], [[s]], List.pairwise_singleton _ _, fun z hz => List.mem_singleton.1 hz ▸ ⟨hlo, hhi⟩,
      .cons (isItemAt_nil_iff.2 ⟨s, hlay, rfl⟩) .nil, rfl, fun z hz hne =>
        ⟨hreg z hz fun e => hne (List.mem_singleton.2 e),
          fun _ hm => absurd hm List.not_mem_nil⟩⟩
  have hsrc : lb = s.src := (hone.isPath (hlo.trans hhi).le h0 h1 hlb hlt').1
  obtain ⟨hclear, x, hx0, hx1, hn, hL, hR⟩ := id hlay
  have hsub := jets_selectCircles_subset T e
  have hiff := forall_mem_jets_selectCircles_iff hlo hhi hlay hreg hb ht hn
  have hregL : ∀ j ∈ T.jets, j.1.2.2 = ζ → 0 < j.1.1 → j.1.1 < x → j.2.2.2 ≠ 0 := by
    obtain ⟨js, hm, -, hr, -⟩ := id hL
    exact fun j hj hz ha hb' => hr _ ((hm j).2 ⟨hj, hz, ha, hb'⟩)
  have hout : ∀ z ∈ Icc lo hi, z ≠ ζ →
      ∃ l, (selectCircles T e).IsLevelWord 0 (selectCircles T e).width z l := fun z hz hne => by
    obtain ⟨l, hl⟩ := hreg z hz hne
    exact exists_isLevelWord_selectCircles hl
  by_cases hk : ∀ j ∈ T.jets, proj j.1 = (x, ζ) → j ∈ (selectCircles T e).jets
  · obtain ⟨lR, hlR⟩ : ∃ R', (selectCircles T e).IsStrandWord x T.width ζ R' := by
      obtain ⟨js, hm, hp, hr, -⟩ := hR
      refine ⟨_, js.filter fun j => decide (j ∈ (selectCircles T e).jets), fun j => ?_,
        hp.filter _, fun j hj => hr j (List.mem_of_mem_filter hj), rfl⟩
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun ⟨hj, hk⟩ => ⟨hk, ((hm j).1 hj).2⟩,
        fun hj => ⟨(hm j).2 ⟨hsub hj.1, hj.2⟩, hj.1⟩⟩
    have hL' : (selectCircles T e).IsStrandWord 0 x ζ (keptSigns Sb s.left) :=
      isStrandWord_selectCircles hL Sb fun κ τ hz _ hltx => by
        obtain ⟨t, t', e1, -, p1, -⟩ := exists_ends_left hlo hhi hlay hreg hL hregL hz hltx
        exact p1 ▸ hb κ t e1
    have hitem : (selectCircles T e).IsWordIn 0 (selectCircles T e).width lo hi []
        [⟨keptSigns Sb s.left, s.gen, lR⟩] :=
      ⟨[ζ], [[⟨keptSigns Sb s.left, s.gen, lR⟩]], List.pairwise_singleton _ _,
        fun z hz => List.mem_singleton.1 hz ▸ ⟨hlo, hhi⟩,
        .cons (isItemAt_nil_iff.2 ⟨⟨keptSigns Sb s.left, s.gen, lR⟩,
          ⟨fun j hj => hclear j (hsub hj), x, hx0, hx1,
          isNode_selectCircles e hn hk, hL', hlR⟩, rfl⟩) .nil, rfl,
        fun z hz hne => ⟨hout z hz (fun e => hne (List.mem_singleton.2 e)),
          fun _ hm => absurd hm List.not_mem_nil⟩⟩
    have hpath := IsWordIn.isPath (T := selectCircles T e) (hlo.trans hhi).le h0 h1 hitem
      (isLevelWord_selectCircles hlb hb) (isLevelWord_selectCircles hlt' ht)
    obtain ⟨hdom, hcod⟩ := hiff.1 hk
    have hsrc' := hpath.1
    rw [hsrc, Slab.src, keptSigns_append, keptSigns_append] at hsrc'
    simp only [Slab.src, keptSigns_eq_self hdom, List.append_cancel_left_eq] at hsrc'
    rw [keptSlab, if_pos ⟨hdom, hcod⟩]
    simpa [← hsrc', Nat.add_assoc] using hitem
  · rw [keptSlab, if_neg fun h => hk (hiff.2 h)]
    refine ⟨[], [], List.Pairwise.nil, fun z hz => absurd hz List.not_mem_nil, .nil, rfl,
      fun z hz _ => ⟨?_, fun _ hm => absurd hm List.not_mem_nil⟩⟩
    by_cases hne : z = ζ
    swap
    · exact hout z hz hne
    subst hne
    refine (selectCircles T e).exists_isLevelWord_of_alone fun j hj hjz => ?_
    obtain ⟨ha, hb'⟩ := T.fst_mem_Ioo_of_mem_jets (hsub hj)
    rcases lt_trichotomy j.1.1 x with hlt | heq | hgt
    · refine ⟨hregL j (hsub hj) hjz ha hlt, fun j' hj' he => ?_⟩
      obtain ⟨js, hm, hp, -⟩ := hL
      obtain ⟨h1', h2'⟩ := Prod.mk.injEq .. ▸ he
      by_contra hne
      exact fst_ne_of_pairwise_fst_lt hp ((hm _).2 ⟨hsub hj', h2'.trans hjz, h1' ▸ ha, h1' ▸ hlt⟩)
        ((hm _).2 ⟨hsub hj, hjz, ha, hlt⟩) (fun e => hne (congrArg Prod.fst e)) h1'
    · have hjq : proj j.1 = (x, z) := Prod.ext heq hjz
      cases hg : s.gen with
      | box g =>
        rw [hg] at hn
        obtain ⟨J, hJ, J', hJ', hJq, hJq', -, hall, hw, hw', -⟩ := hn
        refine ⟨?_, fun j' hj' he => ?_⟩
        · rcases hall j (hsub hj) hjq with e | e
          · rw [T.jets_ext (hsub hj) hJ e]
            exact hw
          · rw [T.jets_ext (hsub hj) hJ' e]
            exact hw'
        · by_contra hne
          refine hk fun i hi hiq => ?_
          rcases hall j (hsub hj) hjq with e | e <;>
            rcases hall j' (hsub hj') (he.trans hjq) with e' | e'
          all_goals first
            | exact absurd (e'.trans e.symm) hne
            | rcases hall i hi hiq with ei | ei
              all_goals first
                | (rw [T.jets_ext hi (hsub hj) (ei.trans e.symm)]; exact hj)
                | (rw [T.jets_ext hi (hsub hj') (ei.trans e'.symm)]; exact hj')
      | cup b | cap b =>
        rw [hg] at hn
        obtain ⟨κ, t, -, -, -, -, -, -, hall⟩ := hn
        exfalso
        refine hk fun i hi hiq => ?_
        rw [T.jets_ext hi (hsub hj) ((hall i hi hiq).trans (hall j (hsub hj) hjq).symm)]
        exact hj
    · obtain ⟨js, hm, hp, hr, -⟩ := hR
      refine ⟨hr _ ((hm _).2 ⟨hsub hj, hjz, hgt, hb'⟩), fun j' hj' he => ?_⟩
      obtain ⟨h1', h2'⟩ := Prod.mk.injEq .. ▸ he
      by_contra hne
      exact fst_ne_of_pairwise_fst_lt hp
        ((hm _).2 ⟨hsub hj', h2'.trans hjz, h1' ▸ hgt, h1' ▸ hb'⟩)
        ((hm _).2 ⟨hsub hj, hjz, hgt, hb'⟩) (fun e => hne (congrArg Prod.fst e)) h1'

end layer

end SkeinStructure.LoopExpansion

namespace SkeinStructure.LoopExpansion

open Kontsevich.ParenthesizedDiagram

variable {k k' : ℕ} {D : ParenthesizedDiagram k} {T : TangleB 0 k}

/-- **The word of some components of a drawn tangle.** If `S j i` says that the point `i` of the
cut `j` is on a kept component, the tangle of the kept components reads, level by level, as what
is kept of the slabs of the diagram. -/
theorem isMorseWord_selectCircles (hT : D.Draws T) (e : Fin k' ↪ Fin k) {S : ℕ → ℕ → Bool}
    (hS : ∀ j i c, (j, i) ∈ D.walk c → (S j i = true ↔ c ∈ range e)) :
    (selectCircles T e).IsMorseWord
      ((List.range D.levels.length).map fun j =>
        (D.window j).flatMap (keptSlab (S (j + 1)) (S j))).reverse.flatten := by
  obtain ⟨z, hz, hout, hlev⟩ := hT
  set n := D.levels.length
  have hcar : ∀ κ τ, T.circle κ τ ∈ T.carrier := fun κ τ => by
    rw [carrier_eq_image_jets]
    exact ⟨_, (jet_mem_levelJets T κ τ).1, rfl⟩
  have hanti : ∀ i ≤ n, z n ≤ z i := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih => exact ih.trans (hz j hj).le
  have hanti' : ∀ i ≤ n, z i ≤ z 0 := by
    intro i hi
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact (hz i hi).le.trans (ih (Nat.le_of_succ_le hi))
  -- the components at the points of the cuts
  have howner : ∀ j ≤ n, ∀ κ τ, circleHeight T κ τ = z j →
      (S j (circlePlace T κ τ) = true ↔ κ ∈ range e) := by
    intro j hj κ τ hτ
    rcases hj.lt_or_eq with hj | rfl
    swap
    · exact absurd hτ (hout _ (hcar κ τ)).1.ne'
    obtain ⟨hl, -, hwalk⟩ := hlev ⟨j, hj⟩
    obtain ⟨-, L, R, hLR, hlen⟩ := eventually_circlePlace (κ := κ) (τ := τ) (hτ.symm ▸ hl)
    have hlt : circlePlace T κ τ < (D.signs j).length := by
      rw [hLR, ← hlen]
      simp
    have hmem : (j, circlePlace T κ τ) ∈ Level.cutPoints D.dirs D.levels.length := by
      simp only [Level.cutPoints, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨j, hj, _, by simpa [signs] using hlt, rfl⟩
    obtain ⟨l, hl', hml⟩ := List.mem_flatten.1 (D.covers.mem_iff.2 hmem)
    obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hl'
    obtain ⟨p, ⟨r, rfl⟩, hpz, hpm⟩ := hwalk c _ hml
    obtain rfl : c = κ := (T.circle_eq_imp (Plat.eq_of_ncard_left_eq hl (hcar c r) (hcar κ τ) hpz hτ
      (by rw [hpm, circlePlace_eq_ncard_carrier, hτ]))).1
    exact hS j _ c hml
  have hbox : ∀ κ τ, 0 < circleHeight T κ τ ∧ circleHeight T κ τ < T.height := fun κ τ =>
    T.height_circle_mem_Ioo κ τ
  have hwin : ∀ j < n, (selectCircles T e).IsWordIn 0 (selectCircles T e).width (z (j + 1)) (z j)
      [] ((D.window j).flatMap (keptSlab (S (j + 1)) (S j))) := by
    intro j hj
    obtain ⟨hl, hw, -⟩ := hlev ⟨j, hj⟩
    have hwj : D.window j = (D.slab j (D.levels[j]'hj)).toList := by
      simp [ParenthesizedDiagram.window, List.getElem?_eq_getElem hj]
    rw [Fin.getElem_fin, ← hwj] at hw
    have hwlen : D.window j = [] ∨ ∃ s, D.window j = [s] := by
      rw [hwj]
      cases D.slab j (D.levels[j]'hj) <;> simp
    rcases hwlen with h | ⟨s, h⟩
    · rw [h] at hw ⊢
      exact ⟨[], [], List.Pairwise.nil, fun _ hy => absurd hy List.not_mem_nil, .nil, rfl,
        fun y hy _ => ⟨(hw.forall_isLevelWord_of_nil y hy).elim fun _ =>
          exists_isLevelWord_selectCircles, fun _ hm => absurd hm List.not_mem_nil⟩⟩
    rw [h] at hw ⊢
    obtain ⟨ζ, hlo, hhi, hlay, hreg⟩ := hw.exists_layer_of_singleton
    rw [List.flatMap_singleton]
    -- the node lies in the box: clamp the window to the box
    obtain ⟨x, hx0, hx1, hn, -, -⟩ := hlay.2
    obtain ⟨κ, τ, hκ⟩ : ∃ κ τ, circleHeight T κ τ = ζ := by
      cases hg : s.gen with
      | box g =>
        rw [hg] at hn
        obtain ⟨J, hJ, J', -, hJq, -⟩ := hn
        obtain ⟨κ, τ, rfl⟩ := exists_circle_of_mem_jets hJ
        exact ⟨κ, τ, congrArg Prod.snd hJq⟩
      | cup b | cap b =>
        rw [hg] at hn
        obtain ⟨κ₁, τ, -, hq, -⟩ := hn
        rcases κ₁ with i | κ
        · exact i.elim0
        · exact ⟨κ, τ, congrArg Prod.snd hq⟩
    have hζ : 0 < ζ ∧ ζ < T.height := hκ ▸ hbox κ τ
    set lo' := max (z (j + 1)) 0
    set hi' := min (z j) T.height
    have hlo' : lo' < ζ := max_lt hlo hζ.1
    have hhi' : ζ < hi' := lt_min hhi hζ.2
    have hreg' : ∀ y ∈ Icc lo' hi', y ≠ ζ → ∃ l, T.IsLevelWord 0 T.width y l := fun y hy =>
      hreg y ⟨(le_max_left _ _).trans hy.1, hy.2.trans (min_le_left _ _)⟩
    have hb : ∀ κ σ, circleHeight T κ σ = lo' →
        (S (j + 1) (circlePlace T κ σ) = true ↔ κ ∈ range e) := fun κ σ hσ => by
      refine howner (j + 1) hj κ σ ?_
      rcases max_choice (z (j + 1)) 0 with h' | h'
      · exact hσ.trans h'
      · exact absurd (hσ.trans h') (hbox κ σ).1.ne'
    have ht : ∀ κ σ, circleHeight T κ σ = hi' →
        (S j (circlePlace T κ σ) = true ↔ κ ∈ range e) := fun κ σ hσ => by
      refine howner j hj.le κ σ ?_
      rcases min_choice (z j) T.height with h' | h'
      · exact hσ.trans h'
      · exact absurd (hσ.trans h') (hbox κ σ).2.ne
    obtain ⟨lb, hlb⟩ := hreg' lo' ⟨le_rfl, (hlo'.trans hhi').le⟩ hlo'.ne
    obtain ⟨lt', hlt'⟩ := hreg' hi' ⟨(hlo'.trans hhi').le, le_rfl⟩ hhi'.ne'
    refine (isWordIn_selectCircles_layer hlo' hhi' hlay hreg' hb ht (le_max_right _ _)
      (min_le_right _ _) hlb hlt').rewindow (fun p _ h2 h3 => ⟨(le_max_left _ _).trans_lt h2,
        h3.trans_le (min_le_left _ _)⟩) (fun p hp h2 h3 => ?_) (by simp)
    rw [carrier_eq_image_jets] at hp
    obtain ⟨J, hJ, rfl⟩ := hp
    obtain ⟨c, r, rfl⟩ := exists_circle_of_mem_jets (jets_selectCircles_subset T e hJ)
    exact ⟨max_le h2 (hbox c r).1.le, le_min h3 (hbox c r).2.le⟩
  have hall : ∀ j ≤ n, (selectCircles T e).IsWordIn 0 (selectCircles T e).width (z j) (z 0) []
      ((List.range j).map fun i =>
        (D.window i).flatMap (keptSlab (S (i + 1)) (S i))).reverse.flatten := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨[], [], List.Pairwise.nil, fun _ hy => absurd hy List.not_mem_nil, .nil, rfl,
        fun y hy _ => ⟨(selectCircles T e).exists_isLevelWord_of_alone fun J hJ hJz => ?_,
          fun _ hm => absurd hm List.not_mem_nil⟩⟩
      obtain ⟨κ, τ, rfl⟩ := exists_circle_of_mem_jets (jets_selectCircles_subset T e hJ)
      exact absurd (hJz ▸ hy.1) (not_le.2 (hout _ (hcar κ τ)).2)
    | succ j ih =>
      rw [List.range_succ, List.map_append, List.reverse_append, List.map_singleton,
        List.reverse_singleton, List.singleton_append, List.flatten_cons]
      exact (hwin j hj).append (hz j hj).le (hanti' j (Nat.le_of_succ_le hj))
        (ih (Nat.le_of_succ_le hj))
  refine (hall n le_rfl).rewindow (fun p hp _ _ => ?_) (fun p hp _ _ => ?_) (by simp)
  all_goals
    rw [carrier_eq_image_jets] at hp
    obtain ⟨J, hJ, rfl⟩ := hp
    obtain ⟨κ, τ, rfl⟩ := exists_circle_of_mem_jets (jets_selectCircles_subset T e hJ)
  · exact hbox κ τ
  · exact ⟨(hout _ (hcar κ τ)).1.le, (hout _ (hcar κ τ)).2.le⟩

end SkeinStructure.LoopExpansion
