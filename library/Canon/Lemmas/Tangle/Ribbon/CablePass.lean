/-
The class of a framed tangle of vertical strands and a cable of parallel strands that passes in
front of a block of them.
-/
import Canon.Lemmas.Tangle.GraphBraid.Cable
import Canon.Lemmas.Tangle.Ribbon.MoverClass
import Canon.Lemmas.Tangle.Ribbon.CableSlabs
import Canon.Lemmas.Tangle.Ribbon.WordClass

/-!
# A cable passing a block of vertical strands

A framed tangle with the blackboard framing consists of vertical strands and of a cable: the
graphs over the height of the translates `q + (o, 0)` of one plane curve `q` by the offsets `o`
of a list `K` (`TangleB.IsCablePass`). The cable starts on the left of a block of the vertical
strands, ends on its right, and is in front of every vertical strand it passes. The class of the
tangle is the class of the word in which the strands of the cable cross over the strands of the
block (`TangleB.FramedHom.Stacking.isClassOf_braidSlabs`).

The tangle is deformed, by an isotopy of braids with the same order of depths, into one in which
the strands of the cable after the first one pass the block together in the lower half, and the
first strand passes it in the upper half; the lower half is a cable with one strand less, and
the upper half is a single strand passing a block.
-/

open Set Autonomous.WordCat
open scoped ContDiff

namespace TangleB

namespace Curve

variable {p e σ δ H : ℝ}

/-- At every height the abscissa of the curve lies between its two end abscissas. -/
theorem exists_rampPath_fst (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hH : 0 < H) (z : ℝ) :
    ∃ r ∈ Icc (0 : ℝ) 1, (rampPath p e σ δ H z).1 = (1 - r) * p + r * e := by
  rcases le_or_gt z 0 with h0 | h0
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [rampPath_of_le hδ hδ' hH (h0.trans (by positivity))]
    simp
  · rcases le_or_gt H z with h1 | h1
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      rw [rampPath_of_ge hδ hH (le_trans (by nlinarith) h1)]
      simp
    · exact rampPath_fst_mem hH ⟨h0.le, h1.le⟩

/-- Where the curve stands over an abscissa that lies outside the interval between its ends, or
well inside it, the curve lies at the depth `σ`. -/
theorem rampPath_snd_of_fst_eq (hH : 0 < H) (hpe : e ≠ p) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    {x : ℝ} (hτ : (x - p) / (e - p) < 0 ∨ 1 < (x - p) / (e - p) ∨
      (x - p) / (e - p) ∈ Icc δ (1 - δ)) {z : ℝ} (hx : (rampPath p e σ δ H z).1 = x) :
    (rampPath p e σ δ H z).2 = σ := by
  have hne : e - p ≠ 0 := sub_ne_zero.2 hpe
  rcases le_or_gt z 0 with h0 | h0
  · exfalso
    rw [rampPath_of_le hδ hδ' hH (h0.trans (by positivity))] at hx
    have e0 : (x - p) / (e - p) = 0 := by
      rw [← hx]
      simp
    rw [e0] at hτ
    rcases hτ with h | h | h
    · exact lt_irrefl _ h
    · linarith
    · linarith [h.1]
  · rcases le_or_gt H z with h1 | h1
    · exfalso
      rw [rampPath_of_ge hδ hH (le_trans (by nlinarith) h1)] at hx
      have e1 : (x - p) / (e - p) = 1 := by
        rw [← hx]
        exact div_self hne
      rw [e1] at hτ
      rcases hτ with h | h | h
      · linarith
      · exact lt_irrefl _ h
      · linarith [h.2]
    · obtain ⟨hmem, rfl⟩ := IsMover.rampPath_fst_eq (a := (x, false)) hH hpe hδ hδ' hτ
        ⟨h0.le, h1.le⟩ hx
      rw [rampPath_mul hδ hH hmem]

/-- **A curve that passes finitely many abscissas in front.** For abscissas `p < e` there is a
smooth plane curve that stands at `(p, 0)` up to the height `0` and at `(e, 0)` from the height
`η` on, whose abscissa stays between `p` and `e`, whose depth stays between `-1` and `1`, and
which lies in front of the line `y = 0` wherever it stands over one of finitely many given
abscissas strictly between `p` and `e`. -/
theorem exists_pass {η : ℝ} (hpe : p < e) (hη : 0 < η) (S : List ℝ)
    (hS : ∀ x ∈ S, p < x ∧ x < e) :
    ∃ r : ℝ → ℝ × ℝ, ContDiff ℝ ∞ r ∧ (∀ z ≤ 0, r z = (p, 0)) ∧ (∀ z, η ≤ z → r z = (e, 0)) ∧
      (∀ z, p ≤ (r z).1 ∧ (r z).1 ≤ e) ∧ (∀ z, -1 < (r z).2 ∧ (r z).2 < 1) ∧
      ∀ z, ∀ x ∈ S, (r z).1 = x → (r z).2 < 0 := by
  have hep : 0 < e - p := sub_pos.2 hpe
  obtain ⟨δ, hδ, hδ', hm⟩ := exists_unit_margin (fun x : ℝ => (x - p) / (e - p)) S fun x hx =>
    ⟨div_pos (sub_pos.2 (hS x hx).1) hep, (div_lt_one hep).2 (by linarith [(hS x hx).2])⟩
  refine ⟨rampPath p e (-1 / 2) δ η, rampPath_contDiff _ _ _ _ _, fun z hz => ?_, fun z hz => ?_,
    fun z => ?_, fun z => ?_, fun z x hx hzx => ?_⟩
  · exact rampPath_of_le hδ hδ' hη (hz.trans (by positivity))
  · exact rampPath_of_ge hδ hη (le_trans (by nlinarith) hz)
  · obtain ⟨t, ht, hx⟩ := exists_rampPath_fst (p := p) (e := e) (σ := -1 / 2) hδ hδ' hη z
    rw [hx]
    constructor <;> nlinarith [ht.1, ht.2]
  · have h1 := abs_le.1 (abs_rampPath_snd_le p e (-1 / 2) δ η z)
    have h2 : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num [abs_of_neg]
    rw [h2] at h1
    constructor <;> linarith [h1.1, h1.2]
  · rw [rampPath_snd_of_fst_eq hη hpe.ne' hδ hδ' (Or.inr (Or.inr (hm x hx))) hzx]
    norm_num

end Curve

/-- The translates of a list of strands with increasing abscissas have increasing abscissas. -/
theorem pairwise_map_add {K : List (ℝ × Bool)} (hK : K.Pairwise fun a b => a.1 < b.1) (x : ℝ) :
    (K.map fun o => (x + o.1, o.2)).Pairwise fun a b => a.1 < b.1 :=
  List.pairwise_map.2 (hK.imp fun {a b} (h : a.1 < b.1) => by
    show x + a.1 < x + b.1
    linarith)

/-- The strands of a cable of parallel strands: the translates of the plane curve `q` by the
offsets of the list `K`. -/
def cablePaths (K : List (ℝ × Bool)) (q : ℝ → ℝ × ℝ) (j : Fin K.length) (z : ℝ) : ℝ × ℝ :=
  ((q z).1 + (K.get j).1, (q z).2)

/-- The vertical lines over the abscissas of `c` and the translates of the graph of the plane
curve `q` by the offsets of `K` form a braid in the box of width `W` and height `H`, in which
the cable of the translates is in front: the abscissas increase along `c` and lie in the box,
the offsets increase along `K`, `q` is smooth and lies on the line `y = 0` at the heights `0`
and `H`, the translates stay in the open rectangle `(0, W) × (-1, 1)`, and wherever a translate
passes over a vertical line it is in front of it. The second components of the entries of `c`
and `K` are the directions of the strands. -/
structure IsCablePass (W H : ℝ) (c K : List (ℝ × Bool)) (q : ℝ → ℝ × ℝ) : Prop where
  width_pos : 0 < W
  height_pos : 0 < H
  sorted : c.Pairwise fun a b => a.1 < b.1
  strand_mem : ∀ a ∈ c, 0 < a.1 ∧ a.1 < W
  cable_sorted : K.Pairwise fun a b => a.1 < b.1
  contDiff : ContDiff ℝ ∞ q
  mem : ∀ z ∈ Icc (0 : ℝ) H, ∀ o ∈ K,
    0 < (q z).1 + o.1 ∧ (q z).1 + o.1 < W ∧ -1 < (q z).2 ∧ (q z).2 < 1
  bot : (q 0).2 = 0
  top : (q H).2 = 0
  front : ∀ z ∈ Icc (0 : ℝ) H, ∀ a ∈ c, ∀ o ∈ K, (q z).1 + o.1 = a.1 → (q z).2 < 0

namespace IsCablePass

variable {W H : ℝ} {c K : List (ℝ × Bool)} {q : ℝ → ℝ × ℝ}

/-- A cable of parallel strands in front of vertical lines is a cable in front of them. -/
theorem isCable (h : IsCablePass W H c K q) : IsCable W H c (cablePaths K q) where
  width_pos := h.width_pos
  height_pos := h.height_pos
  sorted := h.sorted
  strand_mem := h.strand_mem
  contDiff := fun _ => (h.contDiff.fst.add contDiff_const).prodMk h.contDiff.snd
  mem := fun j z hz => h.mem z hz _ (List.get_mem K j)
  bot := fun _ => h.bot
  top := fun _ => h.top
  ordered := fun j k hjk z _ => by
    show (q z).1 + (K.get j).1 < (q z).1 + (K.get k).1
    linarith [List.pairwise_iff_get.1 h.cable_sorted j k hjk]
  front := fun j z hz a ha hx => h.front z hz a ha _ (List.get_mem K j) hx

/-- The points of the braid of vertical lines and a cable of parallel strands. -/
theorem mem_carrier_tangle (h : IsCablePass W H c K q) (d : Fin (K.length + c.length) → Bool)
    {P : ℝ × ℝ × ℝ} :
    P ∈ (h.isCable.isGraphBraid.tangle d).carrier ↔ P.2.2 ∈ Icc (0 : ℝ) H ∧
      ((∃ a ∈ c, P.1 = a.1 ∧ P.2.1 = 0) ∨
        ∃ o ∈ K, P.1 = (q P.2.2).1 + o.1 ∧ P.2.1 = (q P.2.2).2) := by
  rw [h.isCable.mem_carrier_tangle]
  refine and_congr_right fun _ => or_congr_right ⟨?_, ?_⟩
  · rintro ⟨j, h1, h2⟩
    exact ⟨K.get j, List.get_mem K j, h1, h2⟩
  · rintro ⟨o, ho, h1, h2⟩
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ho
    exact ⟨j, h1, h2⟩

end IsCablePass

namespace IsCable

variable {m : ℕ} {W H : ℝ} {c : List (ℝ × Bool)} {Q Q' : Fin m → ℝ → ℝ × ℝ}

/-- **Cables with the same ends, from the points.** A framed tangle with the blackboard framing
whose image consists of vertical lines and of a cable in front of them is fixed-end isotopic to
the braid of the same vertical lines and of another cable in front of them, with given
directions, when the cables have the same end points and the two tangles have the same words on
the bottom and top lines. -/
theorem fixedEndIsotopic_of_carrier_eq (h : IsCable W H c Q) (h' : IsCable W H c Q')
    (hbot : ∀ j, Q j 0 = Q' j 0) (htop : ∀ j, Q j H = Q' j H)
    (d : Fin (m + c.length) → Bool) {X : FramedTangleB (m + c.length) 0} (hX : X.IsBlackboard)
    (hw : X.width = W) (hh : X.height = H)
    (hcar : X.carrier = (h.isGraphBraid.tangle fun _ => false).carrier)
    (hb : X.botWord = (h'.isGraphBraid.tangle d).botWord)
    (ht : X.topWord = (h'.isGraphBraid.tangle d).topWord) :
    X.FixedEndIsotopic
      (FramedTangleB.graphBraid h'.isGraphBraid (isGraphFraming_zero H) d) := by
  refine (h.fixedEndIsotopic h' hbot htop).transfer hw.symm hh.symm ?_ rfl rfl ?_ hb ht
  · exact FramedTangleB.pairs_eq_of_isBlackboard_of_carrier_eq
      (FramedTangleB.graphBraid_isBlackboard _ _) hX hcar.symm
  · exact FramedTangleB.pairs_eq_of_isBlackboard_of_carrier_eq
      (FramedTangleB.graphBraid_isBlackboard _ _) (FramedTangleB.graphBraid_isBlackboard _ _)
      (h'.isGraphBraid.carrier_tangle_eq _ _)

end IsCable

namespace FramedHom.Stacking

open RibbonCat

variable (G : Stacking)

/-- **The class of a cable passing a block from left to right.** A framed tangle `X` with the
blackboard framing consists of the vertical lines over the abscissas of `L`, `B` and `R` and of
a cable: the graphs over the height of the translates of the plane curve `q` by the offsets of
`K`. The cable starts between the lines of `L` and those of `B`, ends between the lines of `B`
and those of `R`, and is in front of every vertical line it passes. Then `X` is a member of the
class of the word in which the strands of the cable cross over the strands of `B`; the second
components of `L`, `K`, `B`, `R` are the signs of the strands on the bottom line. -/
theorem isClassOf_braidSlabs {a k : ℕ} {X : FramedTangleB a k} (hX : X.IsBlackboard)
    {L B R K : List (ℝ × Bool)} {q : ℝ → ℝ × ℝ}
    (hq : IsCablePass X.width X.height (L ++ B ++ R) K q)
    (hcar : ∀ P : ℝ × ℝ × ℝ, P ∈ X.carrier ↔ P.2.2 ∈ Icc (0 : ℝ) X.height ∧
      ((∃ a ∈ L ++ B ++ R, P.1 = a.1 ∧ P.2.1 = 0) ∨
        ∃ o ∈ K, P.1 = (q P.2.2).1 + o.1 ∧ P.2.1 = (q P.2.2).2))
    (hpe : (q 0).1 < (q X.height).1)
    (hL : ∀ a ∈ L, ∀ o ∈ K, a.1 < (q 0).1 + o.1)
    (hB : ∀ a ∈ B, ∀ o ∈ K, (q 0).1 + o.1 < a.1 ∧ a.1 < (q X.height).1 + o.1)
    (hR : ∀ a ∈ R, ∀ o ∈ K, (q X.height).1 + o.1 < a.1)
    (hbot : X.botWord =
      L.map Prod.snd ++ (K.map Prod.snd ++ (B.map Prod.snd ++ R.map Prod.snd)))
    (htop : X.topWord =
      L.map Prod.snd ++ (B.map Prod.snd ++ (K.map Prod.snd ++ R.map Prod.snd))) :
    (G.wordClass (braidSlabs (L.map Prod.snd) (K.map Prod.snd) (B.map Prod.snd) (R.map Prod.snd))
      (isPath_braidSlabs _ _ _ _)).IsClassOf X := by
  obtain ⟨W, hw⟩ : ∃ W, X.width = W := ⟨_, rfl⟩
  obtain ⟨H, hh⟩ : ∃ H, X.height = H := ⟨_, rfl⟩
  rw [hw, hh] at hq
  rw [hh] at hcar hpe hB hR
  have hcarX : X.carrier = (hq.isCable.isGraphBraid.tangle fun _ => false).carrier :=
    Set.ext fun P => (hcar P).trans (hq.mem_carrier_tangle _).symm
  have hk : k = 0 := hq.isCable.isGraphBraid.eq_zero_of_carrier_subset fun P hP => by
    rw [hcarX, hq.isCable.isGraphBraid.mem_carrier_tangle] at hP
    obtain ⟨i, z, hz, rfl⟩ := hP
    exact ⟨hz, i, rfl⟩
  have ha : a = K.length + (L ++ B ++ R).length := by
    have h2 := X.toTangleB.length_topWord_add_length_botWord
    rw [show X.toTangleB.topWord = _ from htop, show X.toTangleB.botWord = _ from hbot] at h2
    simp only [List.length_append, List.length_map] at h2 ⊢
    omega
  clear hcar
  induction K generalizing a k X L q W H with
  | nil =>
    subst hk ha
    have hQ := hq.isCable
    obtain ⟨d, hd⟩ : ∃ d : Fin (0 + (L ++ B ++ R).length) → Bool,
        d = cableDirs (L ++ B ++ R) (fun j : Fin 0 => j.elim0) := ⟨_, rfl⟩
    have hmem : ∀ (z : ℝ) (a : ℝ × Bool), a ∈ L ++ B ++ R ↔
        a ∈ L ++ B ++ R ∨ ∃ j : Fin 0, a = ((cablePaths [] q j z).1, j.elim0) :=
      fun z a => ⟨Or.inl, fun h => h.elim id fun ⟨j, _⟩ => j.elim0⟩
    have hb : (hQ.isGraphBraid.tangle d).botWord = (L ++ B ++ R).map Prod.snd := by
      rw [hd]
      exact hQ.botWord_tangle_of_list _ hq.sorted (hmem 0)
    have ht : (hQ.isGraphBraid.tangle d).topWord = (L ++ B ++ R).map Prod.snd := by
      rw [hd]
      exact hQ.topWord_tangle_of_list _ hq.sorted (hmem H)
    have hiso := hQ.fixedEndIsotopic_of_carrier_eq hQ (fun _ => rfl) (fun _ => rfl) d hX hw hh
      hcarX (hbot.trans (by rw [hb]; simp)) (htop.trans (by rw [ht]; simp))
    have hS := isClassOf_strands_of_isMorseWord_nil
      (FramedTangleB.graphBraid_isBlackboard hQ.isGraphBraid d)
      (hQ.isMorseWord_tangle_nil (fun j => j.elim0) d)
    have hS' : (G.wordClass [] (rfl : IsPath (S := sig) _ [] _)).IsClassOf
        (FramedTangleB.graphBraid hQ.isGraphBraid (isGraphFraming_zero H) d) := hS
    exact (G.isClassOf_wordClass_cast _ (isPath_braidSlabs _ _ _ _) (by rfl)
      (hb.trans (by simp)) (hb.trans (by simp)) hS').of_freeEndIsotopic
      hiso.symm.isotopic.freeEndIsotopic
  | cons o K ih =>
    subst hk ha
    obtain ⟨η, rfl⟩ : ∃ η, H = η + η := ⟨H / 2, by ring⟩
    have hη : 0 < η := by linarith [hq.height_pos]
    obtain ⟨p, hp⟩ : ∃ p, p = (q 0).1 := ⟨_, rfl⟩
    obtain ⟨e, he⟩ : ∃ e, e = (q (η + η)).1 := ⟨_, rfl⟩
    rw [← hp] at hL hB
    rw [← he] at hB hR
    rw [← hp, ← he] at hpe
    -- the order of the vertical lines
    have hcs : (L ++ (B ++ R)).Pairwise fun a b => a.1 < b.1 := by
      rw [← List.append_assoc]
      exact hq.sorted
    obtain ⟨hLs, hBRs, hLBR⟩ := List.pairwise_append.1 hcs
    obtain ⟨hBs, hRs, hBR⟩ := List.pairwise_append.1 hBRs
    obtain ⟨hoK, hKs⟩ := List.pairwise_cons.1 hq.cable_sorted
    have hpos : ∀ o' ∈ o :: K, 0 < p + o'.1 ∧ e + o'.1 < W := fun o' ho' => by
      have h0 := hq.mem 0 ⟨le_rfl, hq.height_pos.le⟩ o' ho'
      have h1 := hq.mem (η + η) ⟨hq.height_pos.le, le_rfl⟩ o' ho'
      rw [hp, he]
      exact ⟨h0.1, h1.2.1⟩
    -- the curve of the staged cable
    obtain ⟨r, hrc, hr0, hr1, hrx, hry, hrS⟩ := Curve.exists_pass hpe hη
      ((o :: K).flatMap fun o' => B.map fun b => b.1 - o'.1) fun x hx => by
        obtain ⟨o', ho', hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
        have := hB b hb o' ho'
        constructor <;> linarith
    have hr00 : r 0 = (p, 0) := hr0 0 le_rfl
    have hrη : r η = (e, 0) := hr1 η le_rfl
    have hF : ∀ z, ∀ a ∈ L ++ B ++ R, ∀ o' ∈ o :: K, (r z).1 + o'.1 = a.1 → (r z).2 < 0 := by
      intro z a ha o' ho' hx
      rcases List.mem_append.1 ha with ha | ha
      · rcases List.mem_append.1 ha with ha | ha
        · linarith [hL a ha o' ho', (hrx z).1]
        · exact hrS z (a.1 - o'.1)
            (List.mem_flatMap.2 ⟨o', ho', List.mem_map.2 ⟨a, ha, rfl⟩⟩) (by linarith)
      · linarith [hR a ha o' ho', (hrx z).2]
    -- the staged cable: the first strand waits for the others
    obtain ⟨Q', hQ'⟩ : ∃ Q' : Fin (K.length + 1) → ℝ → ℝ × ℝ,
        Q' = Fin.cases (fun z => ((r (z - η)).1 + o.1, (r (z - η)).2)) (cablePaths K r) :=
      ⟨_, rfl⟩
    have hQ0 : ∀ z, Q' 0 z = ((r (z - η)).1 + o.1, (r (z - η)).2) := fun z => by
      rw [hQ']
      rfl
    have hQs : ∀ j z, Q' j.succ z = ((r z).1 + (K.get j).1, (r z).2) := fun j z => by
      rw [hQ']
      rfl
    have hQb : ∀ j : Fin (K.length + 1), Q' j 0 = (p + ((o :: K).get j).1, 0) := fun j => by
      refine Fin.cases ?_ (fun j => ?_) j
      · rw [hQ0, hr0 _ (by linarith)]
        rfl
      · rw [hQs, hr00]
        rfl
    have hQt : ∀ j : Fin (K.length + 1), Q' j (η + η) = (e + ((o :: K).get j).1, 0) :=
      fun j => by
        refine Fin.cases ?_ (fun j => ?_) j
        · rw [hQ0, hr1 _ (by linarith)]
          rfl
        · rw [hQs, hr1 _ (by linarith)]
          rfl
    have hQm0 : Q' 0 η = (p + o.1, 0) := by
      rw [hQ0, hr0 _ (by linarith)]
    have hQms : ∀ j, Q' j.succ η = (e + (K.get j).1, 0) := fun j => by
      rw [hQs, hrη]
    have hY : IsCable W (η + η) (L ++ B ++ R) Q' :=
      { width_pos := hq.width_pos
        height_pos := hq.height_pos
        sorted := hq.sorted
        strand_mem := hq.strand_mem
        contDiff := fun j => by
          refine Fin.cases ?_ (fun j => ?_) j
          · rw [show Q' 0 = fun z => ((r (z - η)).1 + o.1, (r (z - η)).2) from funext hQ0]
            have hc : ContDiff ℝ ∞ fun z : ℝ => r (z - η) :=
              hrc.comp (contDiff_id.sub contDiff_const)
            exact (hc.fst.add contDiff_const).prodMk hc.snd
          · rw [show Q' j.succ = fun z => ((r z).1 + (K.get j).1, (r z).2) from
              funext (hQs j)]
            exact (hrc.fst.add contDiff_const).prodMk hrc.snd
        mem := fun j z _ => by
          refine Fin.cases ?_ (fun j => ?_) j
          · rw [hQ0]
            have h1 := hpos o List.mem_cons_self
            exact ⟨by linarith [(hrx (z - η)).1], by linarith [(hrx (z - η)).2],
              (hry _).1, (hry _).2⟩
          · rw [hQs]
            have h1 := hpos (K.get j) (List.mem_cons_of_mem _ (List.get_mem K j))
            exact ⟨by linarith [(hrx z).1], by linarith [(hrx z).2], (hry _).1, (hry _).2⟩
        bot := fun j => by rw [hQb]
        top := fun j => by rw [hQt]
        ordered := fun j k hjk z _ => by
          revert hjk
          refine Fin.cases ?_ (fun k => ?_) k
          · exact fun h => absurd h (Fin.not_lt_zero j)
          · refine Fin.cases ?_ (fun j => ?_) j
            · intro _
              rw [hQ0, hQs]
              have h1 := hoK _ (List.get_mem K k)
              show (r (z - η)).1 + o.1 < (r z).1 + (K.get k).1
              rcases le_total z η with hz | hz
              · rw [hr0 _ (by linarith)]
                linarith [(hrx z).1]
              · rw [hr1 z hz]
                linarith [(hrx (z - η)).2]
            · intro hjk
              rw [hQs, hQs]
              have h1 := List.pairwise_iff_get.1 hKs j k (Fin.succ_lt_succ_iff.1 hjk)
              show (r z).1 + (K.get j).1 < (r z).1 + (K.get k).1
              linarith
        front := fun j z _ a ha => by
          refine Fin.cases ?_ (fun j => ?_) j
          · rw [hQ0]
            exact hF _ a ha o List.mem_cons_self
          · rw [hQs]
            exact hF _ a ha _ (List.mem_cons_of_mem _ (List.get_mem K j)) }
    have hyη : ∀ j : Fin (K.length + 1), (Q' j η).2 = 0 := fun j => by
      refine Fin.cases ?_ (fun j => ?_) j
      · rw [hQm0]
      · rw [hQms]
    have hV := hY.lower hη.le hη hyη
    have hU := hY.upper hη hη.le hyη
    obtain ⟨d, hd⟩ : ∃ d : Fin (K.length + 1 + (L ++ B ++ R).length) → Bool,
        d = cableDirs (L ++ B ++ R) (fun j : Fin (K.length + 1) => ((o :: K).get j).2) :=
      ⟨_, rfl⟩
    have hprod := hY.isProduct hη hη hyη d
    -- the strands on the bottom line, on the middle line and on the top line
    have hl₀ : (L ++ ((o :: K).map (fun o' => (p + o'.1, o'.2)) ++ (B ++ R))).Pairwise
        fun a b => a.1 < b.1 := by
      refine List.pairwise_append.2 ⟨hLs, List.pairwise_append.2
        ⟨pairwise_map_add hq.cable_sorted p, hBRs, fun a ha b hb => ?_⟩, fun a ha b hb => ?_⟩
      · obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ha
        show p + o'.1 < b.1
        rcases List.mem_append.1 hb with hb | hb
        · exact (hB b hb o' ho').1
        · linarith [hR b hb o' ho']
      · rcases List.mem_append.1 hb with hb | hb
        · obtain ⟨o', ho', rfl⟩ := List.mem_map.1 hb
          exact hL a ha o' ho'
        · exact hLBR a ha b hb
    have hl₂ : (L ++ (B ++ ((o :: K).map (fun o' => (e + o'.1, o'.2)) ++ R))).Pairwise
        fun a b => a.1 < b.1 := by
      refine List.pairwise_append.2 ⟨hLs, List.pairwise_append.2 ⟨hBs, List.pairwise_append.2
        ⟨pairwise_map_add hq.cable_sorted e, hRs, fun a ha b hb => ?_⟩, fun a ha b hb => ?_⟩,
        fun a ha b hb => ?_⟩
      · obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ha
        exact hR b hb o' ho'
      · rcases List.mem_append.1 hb with hb | hb
        · obtain ⟨o', ho', rfl⟩ := List.mem_map.1 hb
          exact (hB a ha o' ho').2
        · exact hBR a ha b hb
      · rcases List.mem_append.1 hb with hb | hb
        · exact hLBR a ha b (List.mem_append_left _ hb)
        · rcases List.mem_append.1 hb with hb | hb
          · obtain ⟨o', ho', rfl⟩ := List.mem_map.1 hb
            show a.1 < e + o'.1
            linarith [hL a ha o' ho']
          · exact hLBR a ha b (List.mem_append_right _ hb)
    have hc₂ : (L ++ (B ++ (K.map (fun o' => (e + o'.1, o'.2)) ++ R))).Pairwise
        fun a b => a.1 < b.1 :=
      hl₂.sublist ((List.Sublist.refl L).append
        ((List.Sublist.refl B).append (List.sublist_cons_self _ _)))
    have hl₁ : (L ++ ((p + o.1, o.2) :: (B ++ (K.map (fun o' => (e + o'.1, o'.2)) ++ R)))).Pairwise
        fun a b => a.1 < b.1 := by
      obtain ⟨-, hBKR, hLBKR⟩ := List.pairwise_append.1 hc₂
      refine List.pairwise_append.2 ⟨hLs, List.pairwise_cons.2 ⟨fun b hb => ?_, hBKR⟩,
        fun a ha b hb => ?_⟩
      · show p + o.1 < b.1
        rcases List.mem_append.1 hb with hb | hb
        · exact (hB b hb o List.mem_cons_self).1
        · rcases List.mem_append.1 hb with hb | hb
          · obtain ⟨o', ho', rfl⟩ := List.mem_map.1 hb
            show p + o.1 < e + o'.1
            linarith [hoK o' ho']
          · linarith [hR b hb o List.mem_cons_self]
      · rcases List.mem_cons.1 hb with rfl | hb
        · exact hL a ha o List.mem_cons_self
        · exact hLBKR a ha b hb
    have hM0 : ∀ a, a ∈ L ++ ((o :: K).map (fun o' => (p + o'.1, o'.2)) ++ (B ++ R)) ↔
        a ∈ L ++ B ++ R ∨ ∃ j, a = ((Q' j 0).1, ((o :: K).get j).2) := by
      intro a
      have e1 : (∃ j, a = ((Q' j 0).1, ((o :: K).get j).2)) ↔
          a ∈ (o :: K).map (fun o' => (p + o'.1, o'.2)) := by
        rw [List.mem_map]
        constructor
        · rintro ⟨j, rfl⟩
          exact ⟨(o :: K).get j, List.get_mem (o :: K) j, by rw [hQb j]⟩
        · rintro ⟨o', ho', rfl⟩
          obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ho'
          exact ⟨j, by rw [hQb j]⟩
      rw [e1]
      simp only [List.mem_append, or_assoc, or_comm, or_left_comm]
    have hM2 : ∀ a, a ∈ L ++ (B ++ ((o :: K).map (fun o' => (e + o'.1, o'.2)) ++ R)) ↔
        a ∈ L ++ B ++ R ∨ ∃ j, a = ((Q' j (η + η)).1, ((o :: K).get j).2) := by
      intro a
      have e1 : (∃ j, a = ((Q' j (η + η)).1, ((o :: K).get j).2)) ↔
          a ∈ (o :: K).map (fun o' => (e + o'.1, o'.2)) := by
        rw [List.mem_map]
        constructor
        · rintro ⟨j, rfl⟩
          exact ⟨(o :: K).get j, List.get_mem (o :: K) j, by rw [hQt j]⟩
        · rintro ⟨o', ho', rfl⟩
          obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ho'
          exact ⟨j, by rw [hQt j]⟩
      rw [e1]
      simp only [List.mem_append, or_assoc, or_comm, or_left_comm]
    have hM1 : ∀ a, a ∈ L ++ ((p + o.1, o.2) :: (B ++ (K.map (fun o' => (e + o'.1, o'.2)) ++ R))) ↔
        a ∈ L ++ B ++ R ∨ ∃ j, a = ((Q' j η).1, ((o :: K).get j).2) := by
      intro a
      have e1 : (∃ j, a = ((Q' j η).1, ((o :: K).get j).2)) ↔
          a = (p + o.1, o.2) ∨ a ∈ K.map (fun o' => (e + o'.1, o'.2)) := by
        rw [Fin.exists_fin_succ, List.mem_map]
        refine or_congr (by rw [hQm0]; rfl) ⟨?_, ?_⟩
        · rintro ⟨j, rfl⟩
          exact ⟨K.get j, List.get_mem _ j, by rw [hQms j]; rfl⟩
        · rintro ⟨o', ho', rfl⟩
          obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ho'
          exact ⟨j, by rw [hQms j]; rfl⟩
      rw [e1]
      simp only [List.mem_append, List.mem_cons, or_assoc, or_comm, or_left_comm]
    have hKe : (K.map fun o' : ℝ × Bool => (e + o'.1, o'.2)).map Prod.snd = K.map Prod.snd := by
      rw [List.map_map]
      rfl
    have hKp : (K.map fun o' : ℝ × Bool => (p + o'.1, o'.2)).map Prod.snd = K.map Prod.snd := by
      rw [List.map_map]
      rfl
    -- the lower part: the strands after the first one pass the block
    have hsplit : ∀ a ∈ L ++ [(p + o.1, o.2)] ++ B ++ R, a ∈ L ++ B ++ R ∨ a = (p + o.1, o.2) := by
      intro a ha
      simp only [List.mem_append, List.mem_singleton] at ha ⊢
      rcases ha with ((ha | ha) | ha) | ha
      · exact Or.inl (Or.inl (Or.inl ha))
      · exact Or.inr ha
      · exact Or.inl (Or.inl (Or.inr ha))
      · exact Or.inl (Or.inr ha)
    have hVcl : (G.wordClass (braidSlabs ((L ++ [(p + o.1, o.2)]).map Prod.snd) (K.map Prod.snd)
        (B.map Prod.snd) (R.map Prod.snd)) (isPath_braidSlabs _ _ _ _)).IsClassOf
        (FramedTangleB.graphBraid hV.isGraphBraid (isGraphFraming_zero η) d) := by
      have hq' : IsCablePass W η (L ++ [(p + o.1, o.2)] ++ B ++ R) K r :=
        { width_pos := hq.width_pos
          height_pos := hη
          sorted := hl₁.sublist (by simp)
          strand_mem := fun a ha => by
            rcases hsplit a ha with ha' | rfl
            · exact hq.strand_mem a ha'
            · have h1 := hpos o List.mem_cons_self
              exact ⟨h1.1, by show p + o.1 < W; linarith⟩
          cable_sorted := hKs
          contDiff := hrc
          mem := fun z _ o' ho' => by
            have h1 := hpos o' (List.mem_cons_of_mem _ ho')
            exact ⟨by linarith [(hrx z).1], by linarith [(hrx z).2], (hry z).1, (hry z).2⟩
          bot := by rw [hr00]
          top := by rw [hrη]
          front := fun z _ a ha o' ho' hx => by
            rcases hsplit a ha with ha' | rfl
            · exact hF z a ha' o' (List.mem_cons_of_mem _ ho') hx
            · have h1 := hoK o' ho'
              have h2 : (r z).1 + o'.1 = p + o.1 := hx
              linarith [(hrx z).1] }
      refine ih (X := FramedTangleB.graphBraid hV.isGraphBraid (isGraphFraming_zero η) d)
        (FramedTangleB.graphBraid_isBlackboard _ d) (L := L ++ [(p + o.1, o.2)]) (q := r)
        ?_ ?_ ?_ W rfl η ?_ ?_ ?_ hq' rfl ?_ rfl ?_
      · intro a ha o' ho'
        rw [hr00]
        show a.1 < p + o'.1
        rcases List.mem_append.1 ha with ha | ha
        · exact hL a ha o' (List.mem_cons_of_mem _ ho')
        · rw [List.mem_singleton.1 ha]
          show p + o.1 < p + o'.1
          linarith [hoK o' ho']
      · show (hV.isGraphBraid.tangle d).botWord = _
        rw [hd, hV.botWord_tangle_of_list _ hl₀ hM0]
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.cons_append, List.nil_append, hKp]
      · show (hV.isGraphBraid.tangle d).topWord = _
        rw [hd, hV.topWord_tangle_of_list _ hl₁ hM1]
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.cons_append, List.nil_append, hKe]
      · intro a ha o' ho'
        rw [hrη]
        exact hR a ha o' (List.mem_cons_of_mem _ ho')
      · intro a ha o' ho'
        rw [hr00, hrη]
        exact hB a ha o' (List.mem_cons_of_mem _ ho')
      · rw [hr00, hrη]
        exact hpe
      · refine Set.ext fun P => ((hV.mem_carrier_tangle d).trans ?_).trans
          (hq'.mem_carrier_tangle _).symm
        refine and_congr_right fun hz => ⟨?_, ?_⟩
        · rintro (⟨a, ha, h1, h2⟩ | ⟨j, h1, h2⟩)
          · refine Or.inl ⟨a, ?_, h1, h2⟩
            simp only [List.mem_append, List.mem_singleton] at ha ⊢
            rcases ha with (ha | ha) | ha
            · exact Or.inl (Or.inl (Or.inl ha))
            · exact Or.inl (Or.inr ha)
            · exact Or.inr ha
          · revert h1 h2
            refine Fin.cases ?_ (fun j => ?_) j
            · rw [hQ0, hr0 _ (by linarith [hz.2])]
              intro h1 h2
              exact Or.inl ⟨(p + o.1, o.2), by simp, h1, h2⟩
            · rw [hQs]
              intro h1 h2
              exact Or.inr ⟨K.get j, List.get_mem K j, h1, h2⟩
        · rintro (⟨a, ha, h1, h2⟩ | ⟨o', ho', h1, h2⟩)
          · rcases hsplit a ha with ha' | rfl
            · exact Or.inl ⟨a, ha', h1, h2⟩
            · refine Or.inr ⟨0, ?_, ?_⟩
              · rw [hQ0, hr0 _ (by linarith [hz.2])]
                exact h1
              · rw [hQ0, hr0 _ (by linarith [hz.2])]
                exact h2
          · obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ho'
            exact Or.inr ⟨j.succ, by rw [hQs]; exact h1, by rw [hQs]; exact h2⟩
      · simp only [List.length_append, List.length_cons, List.length_nil]
        omega
    -- the upper part: the first strand passes the block
    have hUcl : (G.wordClass (strandPass true o.2 (L.map Prod.snd) (B.map Prod.snd)
        ((K.map (fun o' => (e + o'.1, o'.2)) ++ R).map Prod.snd))
        (isPath_strandPass true o.2 _ _ _)).IsClassOf
        (FramedTangleB.graphBraid hU.isGraphBraid (isGraphFraming_zero η) d) := by
      have hUf : ∀ z, ∀ a ∈ L ++ B ++ (K.map (fun o' => (e + o'.1, o'.2)) ++ R),
          (r z).1 + o.1 = a.1 → (r z).2 < 0 := by
        intro z a ha hx
        rcases List.mem_append.1 ha with ha | ha
        · exact hF z a (List.mem_append_left _ ha) o List.mem_cons_self hx
        · rcases List.mem_append.1 ha with ha | ha
          · obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ha
            have h1 := hoK o' ho'
            have h2 : (r z).1 + o.1 = e + o'.1 := hx
            linarith [(hrx z).2]
          · exact hF z a (List.mem_append_right _ ha) o List.mem_cons_self hx
      have hm : IsMover W η (L ++ B ++ (K.map (fun o' => (e + o'.1, o'.2)) ++ R))
          (fun z => ((r z).1 + o.1, (r z).2)) :=
        { width_pos := hq.width_pos
          height_pos := hη
          sorted := by
            rw [List.append_assoc]
            exact hc₂
          strand_mem := fun a ha => by
            rcases List.mem_append.1 ha with ha | ha
            · exact hq.strand_mem a (List.mem_append_left _ ha)
            · rcases List.mem_append.1 ha with ha | ha
              · obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ha
                have h1 := hpos o' (List.mem_cons_of_mem _ ho')
                exact ⟨by show 0 < e + o'.1; linarith, h1.2⟩
              · exact hq.strand_mem a (List.mem_append_right _ ha)
          contDiff := (hrc.fst.add contDiff_const).prodMk hrc.snd
          mem := fun z _ => by
            have h1 := hpos o List.mem_cons_self
            exact ⟨by show 0 < (r z).1 + o.1; linarith [(hrx z).1],
              by show (r z).1 + o.1 < W; linarith [(hrx z).2], (hry z).1, (hry z).2⟩
          bot := by
            show (r 0).2 = 0
            rw [hr00]
          top := by
            show (r η).2 = 0
            rw [hrη]
          clear := fun z _ a ha hx => (hUf z a ha hx).ne }
      have hUc : ∀ P : ℝ × ℝ × ℝ, P ∈ (hU.isGraphBraid.tangle d).carrier ↔
          P.2.2 ∈ Icc (0 : ℝ) η ∧ ((∃ a ∈ L ++ B ++ R, P.1 = a.1 ∧ P.2.1 = 0) ∨
            ∃ j, P.1 = (Q' j (P.2.2 + η)).1 ∧ P.2.1 = (Q' j (P.2.2 + η)).2) :=
        fun P => hU.mem_carrier_tangle d
      refine G.isClassOf_strandPass (FramedTangleB.graphBraid_isBlackboard _ d) (L := L) (B := B)
        (R := K.map (fun o' => (e + o'.1, o'.2)) ++ R) (q := fun z => ((r z).1 + o.1, (r z).2))
        hm true o.2 (fun P => (hUc P).trans (and_congr_right fun hz => ⟨?_, ?_⟩))
        (fun z _ a ha hx => hUf z a ha hx) (fun a ha => ?_) (fun a ha => ?_) (fun a ha => ?_)
        ?_ ?_ ?_
      · rintro (⟨a, ha, h1, h2⟩ | ⟨j, h1, h2⟩)
        · refine Or.inl ⟨a, ?_, h1, h2⟩
          rcases List.mem_append.1 ha with ha | ha
          · exact List.mem_append_left _ ha
          · exact List.mem_append_right _ (List.mem_append_right _ ha)
        · revert h1 h2
          refine Fin.cases ?_ (fun j => ?_) j
          · rw [hQ0, add_sub_cancel_right]
            intro h1 h2
            exact Or.inr ⟨h1, h2⟩
          · rw [hQs, hr1 _ (by linarith [hz.1])]
            intro h1 h2
            exact Or.inl ⟨(e + (K.get j).1, (K.get j).2), List.mem_append_right _
              (List.mem_append_left _ (List.mem_map.2 ⟨K.get j, List.get_mem K j, rfl⟩)), h1, h2⟩
      · rintro (⟨a, ha, h1, h2⟩ | ⟨h1, h2⟩)
        · rcases List.mem_append.1 ha with ha | ha
          · exact Or.inl ⟨a, List.mem_append_left _ ha, h1, h2⟩
          · rcases List.mem_append.1 ha with ha | ha
            · obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ha
              obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ho'
              refine Or.inr ⟨j.succ, ?_, ?_⟩
              · rw [hQs, hr1 _ (by linarith [hz.1])]
                exact h1
              · rw [hQs, hr1 _ (by linarith [hz.1])]
                exact h2
            · exact Or.inl ⟨a, List.mem_append_right _ ha, h1, h2⟩
        · refine Or.inr ⟨0, ?_, ?_⟩
          · rw [hQ0, add_sub_cancel_right]
            exact h1
          · rw [hQ0, add_sub_cancel_right]
            exact h2
      · show a.1 < (r 0).1 + o.1
        rw [hr00]
        exact hL a ha o List.mem_cons_self
      · show (r 0).1 + o.1 < a.1 ∧ a.1 < (r η).1 + o.1
        rw [hr00, hrη]
        exact hB a ha o List.mem_cons_self
      · show (r η).1 + o.1 < a.1
        rw [hrη]
        rcases List.mem_append.1 ha with ha | ha
        · obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ha
          show e + o.1 < e + o'.1
          linarith [hoK o' ho']
        · exact hR a ha o List.mem_cons_self
      · show (r 0).1 + o.1 < (r η).1 + o.1
        rw [hr00, hrη]
        show p + o.1 < e + o.1
        linarith
      · show (hU.isGraphBraid.tangle d).botWord = _
        rw [hd, hU.botWord_tangle_of_list _ hl₁ (by
          rw [zero_add]
          exact hM1)]
        simp only [List.map_append, List.map_cons]
      · show (hU.isGraphBraid.tangle d).topWord = _
        rw [hd, hU.topWord_tangle_of_list _ hl₂ hM2]
        simp only [List.map_append, List.map_cons, List.cons_append]
    -- the two parts together
    have hp₁ : IsPath (S := sig)
        (L.map Prod.snd ++ o.2 :: (K.map Prod.snd ++ (B.map Prod.snd ++ R.map Prod.snd)))
        (braidSlabs (L.map Prod.snd ++ [o.2]) (K.map Prod.snd) (B.map Prod.snd) (R.map Prod.snd))
        (L.map Prod.snd ++ o.2 :: (B.map Prod.snd ++ (K.map Prod.snd ++ R.map Prod.snd))) :=
      isPath_cast (isPath_braidSlabs _ _ _ _) (by simp) (by simp)
    have hp₂ := isPath_strandOver o.2 (L.map Prod.snd) (B.map Prod.snd)
      (K.map Prod.snd ++ R.map Prod.snd)
    have hV₁ := G.isClassOf_wordClass_cast _ hp₁ (by simp) (by simp) (by simp) hVcl
    have hU₂ := G.isClassOf_wordClass_cast _ hp₂ (by rw [strandPass_true, List.map_append, hKe])
      (by rw [List.map_append, hKe]) (by rw [List.map_append, hKe]) hUcl
    have hYcl := G.isClassOf_wordClass_cast _ (isPath_braidSlabs (L.map Prod.snd)
      ((o :: K).map Prod.snd) (B.map Prod.snd) (R.map Prod.snd)) (by rfl) (by simp) (by simp)
      (G.isClassOf_wordClass_append hV₁ hU₂ hprod)
    have hiso := hq.isCable.fixedEndIsotopic_of_carrier_eq hY
      (fun j => by
        rw [hQb]
        exact Prod.ext (by rw [hp]; rfl) hq.bot)
      (fun j => by
        rw [hQt]
        exact Prod.ext (by rw [he]; rfl) hq.top)
      d hX hw hh hcarX (hbot.trans hYcl.1.1.symm) (htop.trans hYcl.1.2.symm)
    exact hYcl.of_freeEndIsotopic hiso.symm.isotopic.freeEndIsotopic

end FramedHom.Stacking

end TangleB
