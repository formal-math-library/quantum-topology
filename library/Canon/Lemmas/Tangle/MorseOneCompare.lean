/-
Two tangles in standard position with the same data are isotopic with free ends.
-/
import Canon.Lemmas.Analysis.MorseReparam
import Canon.Lemmas.Tangle.FramedExamples
import Canon.Lemmas.Tangle.FramedIsotopy
import Canon.Lemmas.Tangle.LineFamily
import Canon.Lemmas.Tangle.MorseOne
import Canon.Lemmas.Tangle.MorseWordWindow
import Canon.Lemmas.Tangle.ProductClass
import Canon.Lemmas.Tangle.StrandArc

/-!
# Two tangles in standard position with the same word are isotopic

A tangle with at most one node is in standard position (`TangleB.IsStd`) when its arcs are
numbered from left to right: the strands on the left of the node, the arcs through the node, the
strands on its right.  Two such tangles with the same data `L`, `R`, `g` are isotopic with free
ends.

The proof compares the two tangles arc by arc.  A rescaling `(x, y, z) ↦ (f x, y, G z)` carries
the box of the first tangle to the box of the second and the height of its node to the height of
the node of the second.  Each arc of the second tangle is then reparametrised so that its height
is that of the rescaled arc of the first: a strand by the change of parameter between two
monotone functions, an arc with a turning point by the change of parameter between two functions
with one nondegenerate extremum.  The two tangles so obtained have the same height functions,
turn in the same horizontal direction and have their points in the same order on every level, so
that the straight-line family between them consists of tangles
(`TangleB.freeEndIsotopic_of_height_eq`).

## Main results

* `TangleB.IsStrandArc.exists_reparam`, `TangleB.IsTurnArcAt.exists_reparam`: the change of
  parameter between two strands with the same direction, and between two arcs with one turning
  point of the same kind.
* `TangleB.IsStd.strand_or_turn`, `TangleB.IsStd.arcLT_or_isCrossPair`: the arcs, and the pairs of
  arcs, of two tangles in standard position with the same data are of the same kind.
* `TangleB.IsStd.freeEndIsotopic`: two tangles in standard position with the same data are
  isotopic with free ends.
* `FramedTangleB.freeEndIsotopic_of_isStd`: the same for framed tangles with the blackboard
  framing.
-/

open Set Autonomous.WordCat
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-! ### The height along an arc -/

/-- The derivative of the rescaled height along an arc. -/
private theorem deriv_comp_arc_height (T : TangleB a c) (i : Fin a) {G : ℝ → ℝ}
    (hG : IsIncrDiffeo G) (t : ℝ) :
    deriv (fun s => G (T.arc i s).2.2) t =
      deriv G (T.arc i t).2.2 * (deriv (T.arc i) t).2.2 :=
  ((hG.hasDerivAt _).comp t (T.hasDerivAt_arc_snd_snd i t)).deriv

/-! ### Strands -/

section Strand

variable {T T' : TangleB a c} {i : Fin a} {d : Bool}

/-- The vertical velocity does not vanish on a strand. -/
theorem IsStrandArc.deriv_ne_zero (h : T.IsStrandArc i d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (deriv (T.arc i) t).2.2 ≠ 0 := by
  have := h t ht
  cases d
  · exact ne_of_gt (by simpa using this)
  · exact ne_of_lt (by simpa using this)

/-- Two strands with the same direction in two boxes differ by a change of parameter, after the
heights of the first box have been rescaled to those of the second. -/
theorem IsStrandArc.exists_reparam (h : T.IsStrandArc i d) (h' : T'.IsStrandArc i d)
    {G : ℝ → ℝ} (hG : IsIncrDiffeo G) (hG0 : G 0 = 0) (hGh : G T.height = T'.height) :
    ∃ φ : ℝ → ℝ, IsIncrDiffeo φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, G (T.arc i t).2.2 = (T'.arc i (φ t)).2.2 := by
  have hf : ContDiff ℝ ∞ fun t => G (T.arc i t).2.2 :=
    hG.contDiff.comp (T.arc_contDiff i).snd.snd
  have hg : ContDiff ℝ ∞ fun t => (T'.arc i t).2.2 := (T'.arc_contDiff i).snd.snd
  obtain ⟨e0, e1⟩ := h.height_zero_one
  obtain ⟨e0', e1'⟩ := h'.height_zero_one
  cases d
  · refine MorseReparam.exists_isIncrDiffeo_comp_eq_of_deriv_pos hf hg zero_le_one zero_le_one
      (fun t ht => ?_) (fun t ht => ?_) ?_ ?_
    · rw [deriv_comp_arc_height T i hG]
      exact mul_pos (hG.deriv_pos _) (by simpa using h t ht)
    · rw [(T'.hasDerivAt_arc_snd_snd i t).deriv]
      simpa using h' t ht
    · show G (T.arc i 0).2.2 = (T'.arc i 0).2.2
      rw [e0, e0']
      simpa using hG0
    · show G (T.arc i 1).2.2 = (T'.arc i 1).2.2
      rw [e1, e1']
      simpa using hGh
  · refine MorseReparam.exists_isIncrDiffeo_comp_eq_of_deriv_neg hf hg zero_le_one zero_le_one
      (fun t ht => ?_) (fun t ht => ?_) ?_ ?_
    · rw [deriv_comp_arc_height T i hG]
      exact mul_neg_of_pos_of_neg (hG.deriv_pos _) (by simpa using h t ht)
    · rw [(T'.hasDerivAt_arc_snd_snd i t).deriv]
      simpa using h' t ht
    · show G (T.arc i 0).2.2 = (T'.arc i 0).2.2
      rw [e0, e0']
      simpa using hGh
    · show G (T.arc i 1).2.2 = (T'.arc i 1).2.2
      rw [e1, e1']
      simpa using hG0

end Strand

/-! ### Arcs with one turning point -/

section Turn

variable {T T' : TangleB a c} {i : Fin a} {top s : Bool} {z₀ z₀' τ τ' : ℝ}

/-- The second derivative at a turning point of the rescaled height along an arc. -/
private theorem deriv_deriv_comp_arc_height (T : TangleB a c) (i : Fin a) {G : ℝ → ℝ}
    (hG : IsIncrDiffeo G) {t : ℝ} (ht : (deriv (T.arc i) t).2.2 = 0) :
    deriv (deriv fun s => G (T.arc i s).2.2) t =
      deriv G (T.arc i t).2.2 * deriv (deriv fun s => (T.arc i s).2.2) t := by
  have h2 : ∀ f : ℝ → ℝ, iteratedDeriv 2 f = deriv (deriv f) := fun f => by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have h := iteratedDeriv_two_comp (t := t) hG.contDiff
    ((T.arc_contDiff i).snd.snd.contDiffAt.of_le ENat.LEInfty.out)
  rw [h2, h2, h2, (T.hasDerivAt_arc_snd_snd i t).deriv, ht] at h
  rw [h]
  ring

/-- The vertical velocity of an arc with one turning point vanishes only there. -/
theorem IsTurnArcAt.eq_of_deriv_eq_zero (h : T.IsTurnArcAt i top s z₀ τ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h0 : (deriv (T.arc i) t).2.2 = 0) : t = τ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := h.before t ⟨ht.1, hlt⟩
    rw [h0] at this
    cases top <;> simp at this
  · have := h.after t ⟨hgt, ht.2⟩
    rw [h0] at this
    cases top <;> simp at this

/-- Two arcs with one turning point of the same kind in two boxes differ by a change of
parameter that matches the turning points, after the heights of the first box have been
rescaled to those of the second. -/
theorem IsTurnArcAt.exists_reparam (h : T.IsTurnArcAt i top s z₀ τ)
    (h' : T'.IsTurnArcAt i top s z₀' τ') {G : ℝ → ℝ} (hG : IsIncrDiffeo G) (hG0 : G 0 = 0)
    (hGh : G T.height = T'.height) (hGz : G z₀ = z₀') :
    ∃ φ : ℝ → ℝ, IsIncrDiffeo φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧ φ τ = τ' ∧
      ∀ t ∈ Icc (0 : ℝ) 1, G (T.arc i t).2.2 = (T'.arc i (φ t)).2.2 := by
  have hf : ContDiff ℝ ∞ fun t => G (T.arc i t).2.2 :=
    hG.contDiff.comp (T.arc_contDiff i).snd.snd
  have hg : ContDiff ℝ ∞ fun t => (T'.arc i t).2.2 := (T'.arc_contDiff i).snd.snd
  have hfc : deriv (fun t => G (T.arc i t).2.2) τ = 0 := by
    rw [deriv_comp_arc_height T i hG, h.deriv_eq, mul_zero]
  have hgc : deriv (fun t => (T'.arc i t).2.2) τ' = 0 := by
    rw [(T'.hasDerivAt_arc_snd_snd i τ').deriv, h'.deriv_eq]
  have hm : G (T.arc i τ).2.2 = (T'.arc i τ').2.2 := by
    rw [h.height_eq, h'.height_eq, hGz]
  have hsec := deriv_deriv_comp_arc_height T i hG h.deriv_eq
  have hG' := hG.deriv_pos (T.arc i τ).2.2
  have e0 := h.zero_eq
  have e1 := h.one_eq
  have e0' := h'.zero_eq
  have e1' := h'.one_eq
  have h2 := h.second
  have h2' := h'.second
  have hb := h.before
  have ha := h.after
  have hb' := h'.before
  have ha' := h'.after
  cases top
  · simp only [Bool.false_eq_true, if_false] at e0 e1 e0' e1' h2 h2' hb ha hb' ha'
    obtain ⟨φ, hφ, p0, pτ, p1, he⟩ := MorseReparam.exists_isIncrDiffeo_comp_eq_of_min hf hg
      h.mem_Ioo.1 h.mem_Ioo.2 h'.mem_Ioo.1 h'.mem_Ioo.2 hfc (by rw [hsec]; exact mul_pos hG' h2)
      (fun t ht => by
        rw [deriv_comp_arc_height T i hG]
        exact mul_neg_of_pos_of_neg (hG.deriv_pos _) (hb t ht))
      (fun t ht => by
        rw [deriv_comp_arc_height T i hG]
        exact mul_pos (hG.deriv_pos _) (ha t ht))
      hgc h2' (fun t ht => by rw [(T'.hasDerivAt_arc_snd_snd i t).deriv]; exact hb' t ht)
      (fun t ht => by rw [(T'.hasDerivAt_arc_snd_snd i t).deriv]; exact ha' t ht) hm
      (by show G (T.arc i 0).2.2 = (T'.arc i 0).2.2; rw [e0, e0', hGh])
      (by show G (T.arc i 1).2.2 = (T'.arc i 1).2.2; rw [e1, e1', hGh])
    exact ⟨φ, hφ, p0, p1, pτ, he⟩
  · simp only [if_true] at e0 e1 e0' e1' h2 h2' hb ha hb' ha'
    obtain ⟨φ, hφ, p0, pτ, p1, he⟩ := MorseReparam.exists_isIncrDiffeo_comp_eq_of_max hf hg
      h.mem_Ioo.1 h.mem_Ioo.2 h'.mem_Ioo.1 h'.mem_Ioo.2 hfc
      (by rw [hsec]; exact mul_neg_of_pos_of_neg hG' h2)
      (fun t ht => by
        rw [deriv_comp_arc_height T i hG]
        exact mul_pos (hG.deriv_pos _) (hb t ht))
      (fun t ht => by
        rw [deriv_comp_arc_height T i hG]
        exact mul_neg_of_pos_of_neg (hG.deriv_pos _) (ha t ht))
      hgc h2' (fun t ht => by rw [(T'.hasDerivAt_arc_snd_snd i t).deriv]; exact hb' t ht)
      (fun t ht => by rw [(T'.hasDerivAt_arc_snd_snd i t).deriv]; exact ha' t ht) hm
      (by show G (T.arc i 0).2.2 = (T'.arc i 0).2.2; rw [e0, e0', hG0])
      (by show G (T.arc i 1).2.2 = (T'.arc i 1).2.2; rw [e1, e1', hG0])
    exact ⟨φ, hφ, p0, p1, pτ, he⟩

end Turn

/-! ### Tangles in standard position -/

section Std

variable {T T' : TangleB a c} {z₀ z₀' : ℝ} {L R : List Bool} {g : Option (Gen RibbonCat.sig)}

/-- In two tangles in standard position with the same data, the arcs with a given number are two
strands with the same direction, or two arcs with one turning point of the same kind. -/
theorem IsStd.strand_or_turn (h : T.IsStd z₀ L R g) (h' : T'.IsStd z₀' L R g) (i : Fin a) :
    (∃ d, T.IsStrandArc i d ∧ T'.IsStrandArc i d) ∨
      (g ≠ none ∧ ∃ top s τ τ', T.IsTurnArcAt i top s z₀ τ ∧ T'.IsTurnArcAt i top s z₀' τ') := by
  rcases lt_or_ge i.val L.length with hi | hi
  · exact Or.inl ⟨L[i.val], h.left i _ (List.getElem?_eq_getElem hi),
      h'.left i _ (List.getElem?_eq_getElem hi)⟩
  rcases le_or_gt (L.length + nodeArcs g) i.val with hi2 | hi2
  · have hlt : i.val - (L.length + nodeArcs g) < R.length := by
      have := h.length_eq
      omega
    exact Or.inl ⟨R[i.val - (L.length + nodeArcs g)],
      h.right i _ hi2 (List.getElem?_eq_getElem hlt),
      h'.right i _ hi2 (List.getElem?_eq_getElem hlt)⟩
  have hn := h.node
  have hn' := h'.node
  rcases g with _ | g | s | s
  · simp only [nodeArcs] at hi2
    omega
  · obtain ⟨hA, hB, h1, h2, -⟩ := hn
    obtain ⟨_, _, h1', h2', -⟩ := hn'
    have hi3 : i.val = L.length ∨ i.val = L.length + 1 := by
      simp only [nodeArcs] at hi2
      omega
    rcases hi3 with e | e
    · obtain rfl : i = ⟨L.length, hA⟩ := Fin.ext e
      exact Or.inl ⟨_, h1, h1'⟩
    · obtain rfl : i = ⟨L.length + 1, hB⟩ := Fin.ext e
      exact Or.inl ⟨_, h2, h2'⟩
  · obtain ⟨hA, τ, h1⟩ := hn
    obtain ⟨_, τ', h1'⟩ := hn'
    have e : i.val = L.length := by
      simp only [nodeArcs] at hi2
      omega
    obtain rfl : i = ⟨L.length, hA⟩ := Fin.ext e
    exact Or.inr ⟨by simp, false, s, τ, τ', h1, h1'⟩
  · obtain ⟨hA, τ, h1⟩ := hn
    obtain ⟨_, τ', h1'⟩ := hn'
    have e : i.val = L.length := by
      simp only [nodeArcs] at hi2
      omega
    obtain rfl : i = ⟨L.length, hA⟩ := Fin.ext e
    exact Or.inr ⟨by simp, true, s, τ, τ', h1, h1'⟩

/-- In two tangles in standard position with the same data, two arcs are in the order from left
to right in both, or they are the two arcs of the crossing in both. -/
theorem IsStd.arcLT_or_isCrossPair (h : T.IsStd z₀ L R g) (h' : T'.IsStd z₀' L R g)
    {i j : Fin a} (hij : i < j) :
    (T.ArcLT i j ∧ T'.ArcLT i j) ∨
      (g ≠ none ∧ ∃ p, T.IsCrossPair i j p z₀ ∧ T'.IsCrossPair i j p z₀') := by
  by_cases hc : nodeArcs g = 2 ∧ i.val = L.length ∧ j.val = L.length + 1
  · obtain ⟨hg, ei, ej⟩ := hc
    have hn := h.node
    have hn' := h'.node
    rcases g with _ | g | s | s
    · simp [nodeArcs] at hg
    · obtain ⟨hA, hB, -, -, h3⟩ := hn
      obtain ⟨_, _, -, -, h3'⟩ := hn'
      obtain rfl : i = ⟨L.length, hA⟩ := Fin.ext ei
      obtain rfl : j = ⟨L.length + 1, hB⟩ := Fin.ext ej
      exact Or.inr ⟨by simp, g.1, h3, h3'⟩
    · simp [nodeArcs] at hg
    · simp [nodeArcs] at hg
  · exact Or.inl ⟨h.lt i j hij hc, h'.lt i j hij hc⟩

/-- The change of parameter of one arc between two tangles in standard position with the same
data: it matches the heights after the rescaling `G` of the heights, the two arcs pass their
turning point in the same horizontal direction, and two points of the arc at the same height
are in the same horizontal order in both tangles. -/
private theorem IsStd.exists_arc_reparam (h : T.IsStd z₀ L R g) (h' : T'.IsStd z₀' L R g)
    {G : ℝ → ℝ} (hG : IsIncrDiffeo G) (hG0 : G 0 = 0) (hGh : G T.height = T'.height)
    (hGz : g ≠ none → G z₀ = z₀') (i : Fin a) :
    ∃ φ : ℝ → ℝ, IsIncrDiffeo φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, G (T.arc i t).2.2 = (T'.arc i (φ t)).2.2) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (deriv (T.arc i) t).2.2 = 0 →
        0 < (deriv (T.arc i) t).1 * (deriv (T'.arc i) (φ t)).1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, t < t' →
        (T.arc i t).2.2 = (T.arc i t').2.2 →
        0 < ((T.arc i t).1 - (T.arc i t').1) * ((T'.arc i (φ t)).1 - (T'.arc i (φ t')).1) := by
  rcases h.strand_or_turn h' i with ⟨d, hs, hs'⟩ | ⟨hg, top, s, τ, τ', ht, ht'⟩
  · obtain ⟨φ, hφ, p0, p1, he⟩ := hs.exists_reparam hs' hG hG0 hGh
    exact ⟨φ, hφ, p0, p1, he, fun t ht h0 => absurd h0 (hs.deriv_ne_zero ht),
      fun t ht t' ht' hlt heq => absurd (hs.eq_of_height_eq ht ht' heq) hlt.ne⟩
  · obtain ⟨φ, hφ, p0, p1, pτ, he⟩ := ht.exists_reparam ht' hG hG0 hGh (hGz hg)
    refine ⟨φ, hφ, p0, p1, he, fun t htm h0 => ?_, fun t htm t' htm' hlt heq => ?_⟩
    · obtain rfl := ht.eq_of_deriv_eq_zero htm h0
      rw [pτ]
      have f1 := ht.fst_deriv
      have f2 := ht'.fst_deriv
      cases s
      · simp only [Bool.false_eq_true, if_false] at f1 f2
        exact mul_pos_of_neg_of_neg f1 f2
      · simp only [if_true] at f1 f2
        exact mul_pos f1 f2
    · have m := hφ.mem_Icc p0 p1 htm
      have m' := hφ.mem_Icc p0 p1 htm'
      have heq' : (T'.arc i (φ t)).2.2 = (T'.arc i (φ t')).2.2 := by
        rw [← he t htm, ← he t' htm', heq]
      have l1 := ht.legs t htm t' htm' hlt heq
      have l2 := ht'.legs (φ t) m (φ t') m' (hφ.strictMono hlt) heq'
      cases s
      · simp only [Bool.false_eq_true, if_false] at l1 l2
        exact mul_pos (sub_pos.2 l1) (sub_pos.2 l2)
      · simp only [if_true] at l1 l2
        exact mul_pos_of_neg_of_neg (sub_neg.2 l1) (sub_neg.2 l2)

/-- A strictly increasing map keeps the sign of a difference. -/
private theorem mul_pos_of_strictMono {f : ℝ → ℝ} (hf : StrictMono f) {x y D : ℝ}
    (h : 0 < (x - y) * D) : 0 < (f x - f y) * D := by
  rcases mul_pos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact mul_pos (sub_pos.2 (hf (sub_pos.1 h1))) h2
  · exact mul_pos_of_neg_of_neg (sub_neg.2 (hf (sub_neg.1 h1))) h2

/-- A rescaling of the heights between the boxes of two tangles in standard position with the
same data, matching the heights of the nodes. -/
private theorem IsStd.exists_isIncrDiffeo_height (h : T.IsStd z₀ L R g)
    (h' : T'.IsStd z₀' L R g) :
    ∃ G : ℝ → ℝ, IsIncrDiffeo G ∧ G 0 = 0 ∧ G T.height = T'.height ∧
      (g ≠ none → G z₀ = z₀') := by
  by_cases hg : g = none
  · obtain ⟨G, hG, hG0, hm⟩ := exists_isIncrDiffeo_map_eq [T.height] [T'.height] 0 rfl
      (by simp [T.height_pos]) (by simp [T'.height_pos])
    exact ⟨G, hG, hG0 0 le_rfl, by simpa using hm, fun hne => absurd hg hne⟩
  · obtain ⟨hz1, hz2⟩ := h.mem_Ioo hg
    obtain ⟨hz1', hz2'⟩ := h'.mem_Ioo hg
    obtain ⟨G, hG, hG0, hm⟩ := exists_isIncrDiffeo_map_eq [z₀, T.height] [z₀', T'.height] 0 rfl
      (by simp [hz1, hz2, T.height_pos]) (by simp [hz1', hz2', T'.height_pos])
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hm
    exact ⟨G, hG, hG0 0 le_rfl, hm.2, fun _ => hm.1⟩

/-- The comparison of two tangles in standard position with the same data: a rescaling
`(x, y, z) ↦ (f x, y, G z)` between their boxes and changes of parameter `φ i` of the arcs of
the second, such that the rescaled first tangle and the reparametrised second tangle satisfy
the hypotheses of `TangleB.freeEndIsotopic_of_height_eq`. -/
private theorem IsStd.exists_comparison (h : T.IsStd z₀ L R g) (h' : T'.IsStd z₀' L R g) :
    ∃ (f G : ℝ → ℝ) (φ : Fin a → ℝ → ℝ), IsIncrDiffeo f ∧ IsIncrDiffeo G ∧ f 0 = 0 ∧ G 0 = 0 ∧
      f T.width = T'.width ∧ G T.height = T'.height ∧
      (∀ i, IsIncrDiffeo (φ i) ∧ φ i 0 = 0 ∧ φ i 1 = 1) ∧
      ∀ T₁ T₂ : TangleB a c,
        (∀ i t, T₁.arc i t = (f (T.arc i t).1, (T.arc i t).2.1, G (T.arc i t).2.2)) →
        (∀ i t, T₂.arc i t = T'.arc i (φ i t)) →
        (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T₁.arc i t).2.2 = (T₂.arc i t).2.2) ∧
        (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (deriv (T₁.arc i) t).2.2 = 0 →
          0 < (deriv (T₁.arc i) t).1 * (deriv (T₂.arc i) t).1) ∧
        ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
          (T₁.arc i t).2.2 = (T₁.arc j t').2.2 → (i ≠ j ∨ t ≠ t') →
          0 < ((T₁.arc i t).1 - (T₁.arc j t').1) * ((T₂.arc i t).1 - (T₂.arc j t').1) ∨
          ((T₁.arc i t).1 = (T₁.arc j t').1 ∧ (T₂.arc i t).1 = (T₂.arc j t').1 ∧
            0 < ((T₁.arc i t).2.1 - (T₁.arc j t').2.1) *
              ((T₂.arc i t).2.1 - (T₂.arc j t').2.1)) := by
  obtain ⟨f, hf, hf0, hfm⟩ := exists_isIncrDiffeo_map_eq [T.width] [T'.width] 0 rfl
    (by simp [T.width_pos]) (by simp [T'.width_pos])
  obtain ⟨G, hG, hG0, hGh, hGz⟩ := h.exists_isIncrDiffeo_height h'
  choose φ hφ p0 p1 hz hturn hself using h.exists_arc_reparam h' hG hG0 hGh hGz
  -- two points at the same height, in the coordinates of the two given tangles
  have key : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      (T.arc i t).2.2 = (T.arc j t').2.2 → (i ≠ j ∨ t ≠ t') →
      0 < ((T.arc i t).1 - (T.arc j t').1) * ((T'.arc i (φ i t)).1 - (T'.arc j (φ j t')).1) ∨
      ((T.arc i t).1 = (T.arc j t').1 ∧ (T'.arc i (φ i t)).1 = (T'.arc j (φ j t')).1 ∧
        0 < ((T.arc i t).2.1 - (T.arc j t').2.1) *
          ((T'.arc i (φ i t)).2.1 - (T'.arc j (φ j t')).2.1)) := by
    intro i j t ht t' ht' heq hne
    have m := (hφ i).mem_Icc (p0 i) (p1 i) ht
    have m' := (hφ j).mem_Icc (p0 j) (p1 j) ht'
    have heq' : (T'.arc i (φ i t)).2.2 = (T'.arc j (φ j t')).2.2 := by
      rw [← hz i t ht, ← hz j t' ht', heq]
    rcases lt_trichotomy i j with hij | hij | hij
    · rcases h.arcLT_or_isCrossPair h' hij with ⟨l1, l2⟩ | ⟨hg, p, c1, c2⟩
      · exact Or.inl (mul_pos_of_neg_of_neg (sub_neg.2 (l1 t ht t' ht' heq))
          (sub_neg.2 (l2 _ m _ m' heq')))
      · obtain ⟨a1, a2, a3⟩ := c1 t ht t' ht' heq
        obtain ⟨b1, b2, b3⟩ := c2 _ m _ m' heq'
        have hGz' := hGz hg
        rcases lt_trichotomy (T.arc i t).2.2 z₀ with hz0 | hz0 | hz0
        · have hz0' : (T'.arc i (φ i t)).2.2 < z₀' := by
            rw [← hz i t ht, ← hGz']
            exact hG.strictMono hz0
          exact Or.inl (mul_pos_of_neg_of_neg (sub_neg.2 (a1 hz0)) (sub_neg.2 (b1 hz0')))
        · have hz0' : (T'.arc i (φ i t)).2.2 = z₀' := by rw [← hz i t ht, ← hGz', hz0]
          obtain ⟨x1, y1⟩ := a3 hz0
          obtain ⟨x2, y2⟩ := b3 hz0'
          refine Or.inr ⟨x1, x2, ?_⟩
          cases p
          · simp only [Bool.false_eq_true, if_false] at y1 y2
            exact mul_pos (sub_pos.2 y1) (sub_pos.2 y2)
          · simp only [if_true] at y1 y2
            exact mul_pos_of_neg_of_neg (sub_neg.2 y1) (sub_neg.2 y2)
        · have hz0' : z₀' < (T'.arc i (φ i t)).2.2 := by
            rw [← hz i t ht, ← hGz']
            exact hG.strictMono hz0
          exact Or.inl (mul_pos (sub_pos.2 (a2 hz0)) (sub_pos.2 (b2 hz0')))
    · subst hij
      have hne' : t ≠ t' := hne.resolve_left (by simp)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact Or.inl (hself i t ht t' ht' hlt heq)
      · have hs := hself i t' ht' t ht hgt heq.symm
        have e : ((T.arc i t).1 - (T.arc i t').1) *
            ((T'.arc i (φ i t)).1 - (T'.arc i (φ i t')).1) =
            ((T.arc i t').1 - (T.arc i t).1) *
              ((T'.arc i (φ i t')).1 - (T'.arc i (φ i t)).1) := by ring
        exact Or.inl (e ▸ hs)
    · rcases h.arcLT_or_isCrossPair h' hij with ⟨l1, l2⟩ | ⟨hg, p, c1, c2⟩
      · exact Or.inl (mul_pos (sub_pos.2 (l1 t' ht' t ht heq.symm))
          (sub_pos.2 (l2 _ m' _ m heq'.symm)))
      · obtain ⟨a1, a2, a3⟩ := c1 t' ht' t ht heq.symm
        obtain ⟨b1, b2, b3⟩ := c2 _ m' _ m heq'.symm
        have hGz' := hGz hg
        rcases lt_trichotomy (T.arc j t').2.2 z₀ with hz0 | hz0 | hz0
        · have hz0' : (T'.arc j (φ j t')).2.2 < z₀' := by
            rw [← hz j t' ht', ← hGz']
            exact hG.strictMono hz0
          exact Or.inl (mul_pos (sub_pos.2 (a1 hz0)) (sub_pos.2 (b1 hz0')))
        · have hz0' : (T'.arc j (φ j t')).2.2 = z₀' := by rw [← hz j t' ht', ← hGz', hz0]
          obtain ⟨x1, y1⟩ := a3 hz0
          obtain ⟨x2, y2⟩ := b3 hz0'
          refine Or.inr ⟨x1.symm, x2.symm, ?_⟩
          cases p
          · simp only [Bool.false_eq_true, if_false] at y1 y2
            exact mul_pos_of_neg_of_neg (sub_neg.2 y1) (sub_neg.2 y2)
          · simp only [if_true] at y1 y2
            exact mul_pos (sub_pos.2 y1) (sub_pos.2 y2)
        · have hz0' : z₀' < (T'.arc j (φ j t')).2.2 := by
            rw [← hz j t' ht', ← hGz']
            exact hG.strictMono hz0
          exact Or.inl (mul_pos_of_neg_of_neg (sub_neg.2 (a2 hz0)) (sub_neg.2 (b2 hz0')))
  refine ⟨f, G, φ, hf, hG, hf0 0 le_rfl, hG0, by simpa using hfm, hGh,
    fun i => ⟨hφ i, p0 i, p1 i⟩, fun T₁ T₂ e₁ e₂ => ?_⟩
  have d₁ : ∀ i t, deriv (T₁.arc i) t = (deriv f (T.arc i t).1 * (deriv (T.arc i) t).1,
      (deriv (T.arc i) t).2.1, deriv G (T.arc i t).2.2 * (deriv (T.arc i) t).2.2) := by
    intro i t
    rw [show T₁.arc i = fun t => (f (T.arc i t).1, (T.arc i t).2.1, G (T.arc i t).2.2) from
      funext (e₁ i)]
    exact (hasDerivAt_scale (hf.hasDerivAt _) (hG.hasDerivAt _)
      (((T.arc_contDiff i).differentiable (by simp)) t).hasDerivAt).deriv
  have d₂ : ∀ i t, deriv (T₂.arc i) t = deriv (φ i) t • deriv (T'.arc i) (φ i t) := by
    intro i t
    rw [show T₂.arc i = fun t => T'.arc i (φ i t) from funext (e₂ i)]
    exact ((((T'.arc_contDiff i).differentiable (by simp)) (φ i t)).hasDerivAt.scomp t
      ((hφ i).hasDerivAt t)).deriv
  refine ⟨fun i t ht => ?_, fun i t ht h0 => ?_, fun i j t ht t' ht' heq hne => ?_⟩
  · rw [e₁, e₂]
    exact hz i t ht
  · rw [d₁] at h0 ⊢
    rw [d₂]
    have h0' : (deriv (T.arc i) t).2.2 = 0 :=
      (mul_eq_zero.1 h0).resolve_left (hG.deriv_pos _).ne'
    have e : deriv f (T.arc i t).1 * (deriv (T.arc i) t).1 *
        (deriv (φ i) t * (deriv (T'.arc i) (φ i t)).1) =
        (deriv f (T.arc i t).1 * deriv (φ i) t) *
          ((deriv (T.arc i) t).1 * (deriv (T'.arc i) (φ i t)).1) := by ring
    show 0 < deriv f (T.arc i t).1 * (deriv (T.arc i) t).1 *
        (deriv (φ i) t * (deriv (T'.arc i) (φ i t)).1)
    rw [e]
    exact mul_pos (mul_pos (hf.deriv_pos _) ((hφ i).deriv_pos t)) (hturn i t ht h0')
  · rw [e₁ i t, e₁ j t'] at heq
    have heq0 : (T.arc i t).2.2 = (T.arc j t').2.2 := hG.strictMono.injective heq
    rw [e₁ i t, e₁ j t', e₂ i t, e₂ j t']
    rcases key i j t ht t' ht' heq0 hne with k | ⟨k1, k2, k3⟩
    · exact Or.inl (mul_pos_of_strictMono hf.strictMono k)
    · exact Or.inr ⟨congrArg f k1, k2, k3⟩

end Std

/-- **Tangles in standard position with the same data are isotopic with free ends.** -/
theorem IsStd.freeEndIsotopic {a : ℕ} {T T' : TangleB a 0} {z₀ z₀' : ℝ} {L R : List Bool}
    {g : Option (Gen RibbonCat.sig)} (h : T.IsStd z₀ L R g) (h' : T'.IsStd z₀' L R g) :
    T.FreeEndIsotopic T' := by
  obtain ⟨f, G, φ, hf, hG, hf0, hG0, hfw, hGh, hφ, hc⟩ := h.exists_comparison h'
  have harc : ∀ i, ContDiff ℝ ∞ fun t => T'.arc i (φ i t) := fun i =>
    (T'.arc_contDiff i).comp (hφ i).1.contDiff
  have hR : T'.IsReparamOf T'.width T'.height (fun i t => T'.arc i (φ i t)) T'.circle :=
    ⟨Equiv.refl _, Equiv.refl _, φ, fun _ t => t, rfl, rfl,
      fun i => ⟨(hφ i).1, (hφ i).2.1, (hφ i).2.2, fun _ _ => rfl⟩, fun j => j.elim0⟩
  have r1 : T.IsRescaling (T.rescale f G hf hG hf0 hG0) :=
    ⟨f, G, isRescalingVia_rescale T hf hG hf0 hG0⟩
  have r2 := isReparam_mkOfReparam harc ⟨T', hR⟩ hR
  obtain ⟨hz, hturn, hpair⟩ := hc (T.rescale f G hf hG hf0 hG0)
    (mkOfReparam T'.width T'.height _ T'.circle harc ⟨T', hR⟩) (fun _ _ => rfl) (fun _ _ => rfl)
  have h2 : (T.rescale f G hf hG hf0 hG0).FreeEndIsotopic
      (mkOfReparam T'.width T'.height _ T'.circle harc ⟨T', hR⟩) :=
    freeEndIsotopic_of_height_eq hfw hGh hz hturn hpair
  exact (r1.isotopic.freeEndIsotopic.trans h2).trans
    r2.symm.fixedEndIsotopic.isotopic.freeEndIsotopic

end TangleB

namespace FramedTangleB

/-- **Framed tangles with the blackboard framing whose underlying tangles are in standard
position with the same data are isotopic with free ends.** -/
theorem freeEndIsotopic_of_isStd {a : ℕ} {T T' : FramedTangleB a 0} (hT : T.IsBlackboard)
    (hT' : T'.IsBlackboard) {z₀ z₀' : ℝ} {L R : List Bool}
    {g : Option (Gen TangleB.RibbonCat.sig)}
    (h : T.toTangleB.IsStd z₀ L R g) (h' : T'.toTangleB.IsStd z₀' L R g) :
    T.FreeEndIsotopic T' := by
  obtain ⟨f, G, φ, hf, hG, hf0, hG0, hfw, hGh, hφ, hc⟩ := h.exists_comparison h'
  have harc : ∀ i, ContDiff ℝ ∞ fun t => T'.arc i (φ i t) := fun i =>
    (T'.arc_contDiff i).comp (hφ i).1.contDiff
  have hframe : ∀ i, ContDiff ℝ ∞ fun t => T'.arcFrame i (φ i t) := fun i =>
    (T'.arcFrame_contDiff i).comp (hφ i).1.contDiff
  have hR : T'.IsReparamOf T'.width T'.height (fun i t => T'.arc i (φ i t)) T'.circle
      (fun i t => T'.arcFrame i (φ i t)) T'.circleFrame :=
    ⟨Equiv.refl _, Equiv.refl _, φ, fun _ t => t, rfl, rfl,
      fun i => ⟨(hφ i).1, (hφ i).2.1, (hφ i).2.2, fun _ _ => ⟨rfl, rfl⟩⟩, fun j => j.elim0⟩
  have r1 := isRescaling_rescale T hf hG hf0 hG0
  have r2 := isReparam_mkOfReparam harc hframe ⟨T', hR⟩ hR
  obtain ⟨hz, hturn, hpair⟩ := hc (T.rescale f G hf hG hf0 hG0).toTangleB
    (mkOfReparam T'.width T'.height _ T'.circle _ T'.circleFrame harc hframe ⟨T', hR⟩).toTangleB
    (fun _ _ => rfl) (fun _ _ => rfl)
  exact (r1.isotopic.freeEndIsotopic.trans
    (freeEndIsotopic_of_height_eq (r1.isBlackboard hT) (r2.isBlackboard hT') hfw hGh hz hturn
      hpair)).trans r2.symm.fixedEndIsotopic.isotopic.freeEndIsotopic

end FramedTangleB
