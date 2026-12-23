/-
End points and boundary words of the elementary tangles: parallel strands, crossings, the cap
and the cup; and the isotopy classes of the crossings, the cap and the cup: each of them is
fixed-end isotopic to every tangle that fits its description, so that the particular curves by
which they are drawn do not matter; the sign of a crossing as a crossing of a diagram; a crossing
put on top of the opposite crossing, which is isotopic to two parallel strands; and the products
and tensor products of parallel strands.
-/
import Canon.Tangle.Elementary
import Canon.Tangle.Diagram
import Canon.Lemmas.Tangle.DiagramExamples
import Canon.Lemmas.Tangle.EndWord
import Canon.Lemmas.Tangle.EndInvariants
import Canon.Lemmas.Tangle.Isotopy
import Canon.Lemmas.Tangle.OfStrands
import Canon.Lemmas.Tangle.Product
import Canon.Lemmas.Tangle.Rescale
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set
open scoped ContDiff

namespace TangleB

/-! ### Parallel strands -/

/-- The points of a strand of `strands w`. -/
theorem strands_arc (w : List Bool) (i : Fin w.length) (t : ℝ) :
    (strands w).arc i t = ((1 / 2 + (i : ℕ) : ℝ), (0 : ℝ), if w.get i then 1 - t else t) := by
  simp [strands, Curve.strand]

/-- The initial point of a strand of `strands w`. -/
theorem strands_arc_zero (w : List Bool) (i : Fin w.length) :
    (strands w).arc i 0 = ((1 / 2 + (i : ℕ) : ℝ), (0 : ℝ), if w.get i then (1 : ℝ) else 0) :=
  Curve.strand_zero _ _ _

/-- The final point of a strand of `strands w`. -/
theorem strands_arc_one (w : List Bool) (i : Fin w.length) :
    (strands w).arc i 1 = ((1 / 2 + (i : ℕ) : ℝ), (0 : ℝ), if w.get i then (0 : ℝ) else 1) :=
  Curve.strand_one _ _ _

/-- The end points of `strands w`. -/
theorem strands_endPoint (w : List Bool) (i : Fin w.length) (b : Bool) :
    (strands w).endPoint (i, b) =
      ((1 / 2 + (i : ℕ) : ℝ), (0 : ℝ), if b = w.get i then (0 : ℝ) else 1) := by
  change (strands w).arc i (if b then 1 else 0) = _
  rw [strands_arc]
  cases b <;> cases w.get i <;> simp

/-- The end point of a strand of `strands w` that lies on the top face is its initial point when
the strand is directed downwards and its final point otherwise. -/
theorem strands_isTopEnd (w : List Bool) (i : Fin w.length) (b : Bool) :
    (strands w).IsTopEnd (i, b) ↔ b = !w.get i := by
  rw [IsTopEnd, strands_endPoint]
  change (if b = w.get i then (0 : ℝ) else 1) = 1 ↔ _
  cases b <;> cases w.get i <;> simp

/-- Both end points of a strand of `strands w` carry the sign of its letter. -/
theorem strands_endSign (w : List Bool) (i : Fin w.length) (b : Bool) :
    (strands w).endSign (i, b) = w.get i := by
  unfold endSign
  simp only [strands_isTopEnd]
  cases b <;> cases w.get i <;> simp

/-- The words of `strands w` on the top and on the bottom. -/
theorem strands_faceWord (w : List Bool) (top : Bool) : (strands w).faceWord top = w := by
  have key := faceWord_eq_map (strands w) top
    (L := (List.finRange w.length).map fun i => (i, xor top (w.get i))) ?_ ?_
  · rw [key, List.map_map]
    conv_rhs => rw [← List.map_get_finRange w]
    refine List.map_congr_left fun i _ => ?_
    simp [strands_endSign]
  · rintro ⟨i, b⟩
    rw [strands_isTopEnd]
    simp only [List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨j, rfl, rfl⟩
      cases top <;> cases w.get j <;> simp
    · intro h
      refine ⟨i, rfl, ?_⟩
      cases top <;> cases hb : b <;> cases hw : w.get i <;> simp_all
  · rw [List.pairwise_map]
    refine (List.pairwise_lt_finRange _).imp fun {i j} hij => ?_
    rw [strands_endPoint, strands_endPoint]
    have : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
    change (1 / 2 + ((i : ℕ) : ℝ)) < 1 / 2 + ((j : ℕ) : ℝ)
    linarith

/-- The word of `strands w` on the top line is `w`. -/
theorem strands_topWord (w : List Bool) : (strands w).topWord = w :=
  strands_faceWord w true

/-- The word of `strands w` on the bottom line is `w`. -/
theorem strands_botWord (w : List Bool) : (strands w).botWord = w :=
  strands_faceWord w false

/-! ### Crossings -/

/-- The end points of arc `0` of a crossing: the upper right end point is its final point when
the arc is directed upwards and its initial point otherwise. -/
theorem crossing_endPoint_zero (pos up₀ up₁ b : Bool) :
    (crossing pos up₀ up₁).endPoint (0, b) =
      if b = up₀ then ((3 / 2 : ℝ), (0 : ℝ), (1 : ℝ)) else (1 / 2, 0, 0) := by
  change Curve.directed up₀ (Curve.crossArc (1 / 2) 1 (crossSign pos)) (if b then 1 else 0) = _
  cases b <;> cases up₀ <;>
    simp [Curve.directed, Curve.crossArc_zero, Curve.crossArc_one] <;> norm_num

/-- The end points of arc `1` of a crossing: the upper left end point is its final point when
the arc is directed upwards and its initial point otherwise. -/
theorem crossing_endPoint_one (pos up₀ up₁ b : Bool) :
    (crossing pos up₀ up₁).endPoint (1, b) =
      if b = up₁ then ((1 / 2 : ℝ), (0 : ℝ), (1 : ℝ)) else (3 / 2, 0, 0) := by
  change Curve.directed up₁ (Curve.crossArc (3 / 2) (-1) (-crossSign pos))
    (if b then 1 else 0) = _
  cases b <;> cases up₁ <;>
    simp [Curve.directed, Curve.crossArc_zero, Curve.crossArc_one] <;> norm_num

/-- The end points of a crossing on the top face. -/
theorem crossing_isTopEnd (pos up₀ up₁ : Bool) (i : Fin 2) (b : Bool) :
    (crossing pos up₀ up₁).IsTopEnd (i, b) ↔ b = if i = 0 then up₀ else up₁ := by
  fin_cases i
  · rw [IsTopEnd]
    change ((crossing pos up₀ up₁).endPoint (0, b)).2.2 = 1 ↔ _
    rw [crossing_endPoint_zero]
    cases b <;> cases up₀ <;> simp
  · rw [IsTopEnd]
    change ((crossing pos up₀ up₁).endPoint (1, b)).2.2 = 1 ↔ _
    rw [crossing_endPoint_one]
    cases b <;> cases up₁ <;> simp

/-- Both end points of an arc of a crossing carry the sign `+` when the arc is directed
downwards and the sign `-` when it is directed upwards. -/
theorem crossing_endSign (pos up₀ up₁ : Bool) (i : Fin 2) (b : Bool) :
    (crossing pos up₀ up₁).endSign (i, b) = if i = 0 then !up₀ else !up₁ := by
  unfold endSign
  simp only [crossing_isTopEnd]
  fin_cases i
  · cases b <;> cases up₀ <;> simp
  · cases b <;> cases up₁ <;> simp

/-- The word of a crossing on the bottom line. -/
theorem crossing_botWord (pos up₀ up₁ : Bool) :
    (crossing pos up₀ up₁).botWord = [!up₀, !up₁] := by
  have key := faceWord_eq_map (crossing pos up₀ up₁) false
    (L := [((0 : Fin 2), !up₀), ((1 : Fin 2), !up₁)]) ?_ ?_
  · rw [botWord, key]
    simp [crossing_endSign]
  · rintro ⟨i, b⟩
    rw [crossing_isTopEnd]
    fin_cases i
    · cases b <;> cases up₀ <;> simp
    · cases b <;> cases up₁ <;> simp
  · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
    rw [crossing_endPoint_zero, crossing_endPoint_one]
    cases up₀ <;> cases up₁ <;> norm_num

/-- The word of a crossing on the top line. -/
theorem crossing_topWord (pos up₀ up₁ : Bool) :
    (crossing pos up₀ up₁).topWord = [!up₁, !up₀] := by
  have key := faceWord_eq_map (crossing pos up₀ up₁) true
    (L := [((1 : Fin 2), up₁), ((0 : Fin 2), up₀)]) ?_ ?_
  · rw [topWord, key]
    simp [crossing_endSign]
  · rintro ⟨i, b⟩
    rw [crossing_isTopEnd]
    fin_cases i
    · cases b <;> cases up₀ <;> simp
    · cases b <;> cases up₁ <;> simp
  · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
    rw [crossing_endPoint_zero, crossing_endPoint_one]
    cases up₀ <;> cases up₁ <;> norm_num

/-! ### The cap and the cup -/

/-- The end points of a cap: the right foot is its final point when it is directed rightwards
and its initial point otherwise. -/
theorem cap_endPoint (rightward b : Bool) :
    (cap rightward).endPoint (0, b) =
      if b = rightward then ((3 / 2 : ℝ), (0 : ℝ), (0 : ℝ)) else (1 / 2, 0, 0) := by
  change Curve.directed rightward (Curve.bendArc (1 / 2) 1 false) (if b then 1 else 0) = _
  cases b <;> cases rightward <;>
    simp [Curve.directed, Curve.bendArc_zero, Curve.bendArc_one] <;> norm_num

/-- The end points of a cup: the right end point is its final point when it is directed
rightwards and its initial point otherwise. -/
theorem cup_endPoint (rightward b : Bool) :
    (cup rightward).endPoint (0, b) =
      if b = rightward then ((3 / 2 : ℝ), (0 : ℝ), (1 : ℝ)) else (1 / 2, 0, 1) := by
  change Curve.directed rightward (Curve.bendArc (1 / 2) 1 true) (if b then 1 else 0) = _
  cases b <;> cases rightward <;>
    simp [Curve.directed, Curve.bendArc_zero, Curve.bendArc_one] <;> norm_num

/-- No end point of a cap lies on the top face. -/
theorem cap_not_isTopEnd (rightward : Bool) (e : Fin 1 × Bool) : ¬ (cap rightward).IsTopEnd e := by
  obtain ⟨i, b⟩ := e
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  rw [IsTopEnd, cap_endPoint]
  change ¬ (if b = rightward then ((3 / 2 : ℝ), (0 : ℝ), (0 : ℝ)) else (1 / 2, 0, 0)).2.2 = 1
  split_ifs <;> norm_num

/-- Both end points of a cup lie on the top face. -/
theorem cup_isTopEnd (rightward : Bool) (e : Fin 1 × Bool) : (cup rightward).IsTopEnd e := by
  obtain ⟨i, b⟩ := e
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  rw [IsTopEnd, cup_endPoint]
  change (if b = rightward then ((3 / 2 : ℝ), (0 : ℝ), (1 : ℝ)) else (1 / 2, 0, 1)).2.2 = 1
  split_ifs <;> rfl

/-- The word of a cap on the bottom line: the sign `-` at the foot where it starts and the sign
`+` at the foot where it ends. -/
theorem cap_botWord (rightward : Bool) : (cap rightward).botWord = [!rightward, rightward] := by
  have key := faceWord_eq_map (cap rightward) false
    (L := [((0 : Fin 1), !rightward), ((0 : Fin 1), rightward)]) ?_ ?_
  · rw [botWord, key]
    simp [endSign, cap_not_isTopEnd]
  · rintro ⟨i, b⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp only [cap_not_isTopEnd, Bool.false_eq_true, iff_true]
    cases b <;> cases rightward <;> simp
  · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
    rw [cap_endPoint, cap_endPoint]
    cases rightward <;> norm_num

/-- A cap has no end point on the top line. -/
theorem cap_topWord (rightward : Bool) : (cap rightward).topWord = [] := by
  have key := faceWord_eq_map (cap rightward) true (L := []) ?_ List.Pairwise.nil
  · rw [topWord, key]; rfl
  · intro e
    simp [cap_not_isTopEnd]

/-- The word of a cup on the top line: the sign `+` at the end point where it starts and the
sign `-` at the end point where it ends. -/
theorem cup_topWord (rightward : Bool) : (cup rightward).topWord = [rightward, !rightward] := by
  have key := faceWord_eq_map (cup rightward) true
    (L := [((0 : Fin 1), !rightward), ((0 : Fin 1), rightward)]) ?_ ?_
  · rw [topWord, key]
    simp [endSign, cup_isTopEnd]
  · rintro ⟨i, b⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp only [cup_isTopEnd, iff_true]
    cases b <;> cases rightward <;> simp
  · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
    rw [cup_endPoint, cup_endPoint]
    cases rightward <;> norm_num

/-- A cup has no end point on the bottom line. -/
theorem cup_botWord (rightward : Bool) : (cup rightward).botWord = [] := by
  have key := faceWord_eq_map (cup rightward) false (L := []) ?_ List.Pairwise.nil
  · rw [botWord, key]; rfl
  · intro e
    simp [cup_isTopEnd]

/-! ### The sign of a crossing -/

/-- The double point of the diagram of a crossing is a positive crossing exactly for `X₊` with
both arcs directed the same way and for `X₋` with the arcs directed opposite ways. -/
theorem isPositiveCrossing_crossing_iff (pos up₀ up₁ : Bool) :
    (crossing pos up₀ up₁).IsPositiveCrossing (1, 1 / 2) ↔ (pos = true ↔ up₀ = up₁) := by
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  constructor
  · rintro ⟨j, hj, j', hj', hc, ⟨hp, hy⟩, hd⟩
    rcases hj with ⟨i, t, ht, rfl⟩ | ⟨k, -⟩
    swap
    · exact k.elim0
    rcases hj' with ⟨i', t', ht', rfl⟩ | ⟨k, -⟩
    swap
    · exact k.elim0
    have e1 : t = 1 / 2 := crossing_arc_height_eq_half pos up₀ up₁ i (congrArg Prod.snd hc)
    have e2 : t' = 1 / 2 :=
      crossing_arc_height_eq_half pos up₀ up₁ i' (congrArg Prod.snd (hp.symm.trans hc))
    subst e1 e2
    fin_cases i <;> fin_cases i'
    · exact absurd hy (lt_irrefl _)
    · simp only [Fin.zero_eta, Fin.mk_one, crossing_arc_zero_half, crossing_arc_one_half,
        deriv_crossing_arc_zero_half, deriv_crossing_arc_one_half] at hy hd
      cases pos <;> cases up₀ <;> cases up₁ <;>
        first
        | (norm_num [crossSign] at hy; done)
        | (norm_num [proj, det2] at hd; done)
        | simp
    · simp only [Fin.zero_eta, Fin.mk_one, crossing_arc_zero_half, crossing_arc_one_half,
        deriv_crossing_arc_zero_half, deriv_crossing_arc_one_half] at hy hd
      cases pos <;> cases up₀ <;> cases up₁ <;>
        first
        | (norm_num [crossSign] at hy; done)
        | (norm_num [proj, det2] at hd; done)
        | simp
    · exact absurd hy (lt_irrefl _)
  · intro h
    have key : (pos = true ∧ up₀ = up₁) ∨ (pos = false ∧ up₀ ≠ up₁) := by
      cases pos <;> cases up₀ <;> cases up₁ <;> simp at h ⊢
    rcases key with ⟨rfl, rfl⟩ | ⟨rfl, hne⟩
    · refine ⟨_, Or.inl ⟨0, 1 / 2, hm, rfl⟩, _, Or.inl ⟨1, 1 / 2, hm, rfl⟩, ?_, ⟨?_, ?_⟩, ?_⟩
      all_goals simp only [crossing_arc_zero_half, crossing_arc_one_half,
        deriv_crossing_arc_zero_half, deriv_crossing_arc_one_half]
      · rfl
      · rfl
      · norm_num [crossSign]
      · cases up₀ <;> norm_num [proj, det2]
    · refine ⟨_, Or.inl ⟨1, 1 / 2, hm, rfl⟩, _, Or.inl ⟨0, 1 / 2, hm, rfl⟩, ?_, ⟨?_, ?_⟩, ?_⟩
      all_goals simp only [crossing_arc_zero_half, crossing_arc_one_half,
        deriv_crossing_arc_zero_half, deriv_crossing_arc_one_half]
      · rfl
      · rfl
      · norm_num [crossSign]
      · cases up₀ <;> cases up₁ <;> first | exact absurd rfl hne | norm_num [proj, det2]

/-! ### Isotopies from paths of curves -/

/-- A smooth path of systems of arcs, each of which is a tangle in the box of `T` with the end
points of `T`, that starts at the arcs of `T` and ends at the arcs of `T'`, shows that the
tangles `T` and `T'` without closed components are fixed-end isotopic. -/
theorem fixedEndIsotopic_of_path {a : ℕ} {T T' : TangleB a 0} (G : ℝ → Fin a → ℝ → ℝ × ℝ × ℝ)
    (hw : T.width = T'.width) (hh : T.height = T'.height)
    (hG : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (G s i) t ≠ 0)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      G s i t = G s i' t' → i = i' ∧ t = t')
    (hbox : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, G s i t ∈ openBox T.width T.height)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, G s i 0 = T.arc i 0)
    (h1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, G s i 1 = T.arc i 1)
    (hT : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, G 0 i t = T.arc i t)
    (hT' : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, G 1 i t = T'.arc i t) : T.FixedEndIsotopic T' := by
  have hc : ∀ s : ℝ, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hGs : ∀ s i, ContDiff ℝ ∞ (G s i) := fun s i =>
    (hG i).comp (contDiff_const.prodMk contDiff_id)
  let F : ℝ → TangleB a 0 := fun s =>
    { width := T.width
      height := T.height
      width_pos := T.width_pos
      height_pos := T.height_pos
      arc := G (Real.smoothTransition s)
      circle := fun j => j.elim0
      arc_contDiff := hGs _
      circle_contDiff := fun j => j.elim0
      circle_periodic := fun j => j.elim0
      arc_deriv_ne_zero := hd _ (hc s)
      circle_deriv_ne_zero := fun j => j.elim0
      arc_injective := hinj _ (hc s)
      circle_injective := fun j => j.elim0
      arc_ne_circle := fun _ j => j.elim0
      arc_mem_openBox := hbox _ (hc s)
      circle_mem_openBox := fun j => j.elim0
      arc_zero_mem := fun i => by rw [h0 _ (hc s)]; exact T.arc_zero_mem i
      arc_one_mem := fun i => by rw [h1 _ (hc s)]; exact T.arc_one_mem i }
  refine ⟨F, IsSmoothFamily.of_forall (fun _ => rfl) (fun _ => rfl) (fun i => ?_)
    (fun j => j.elim0), HasFixedEnds.of_forall (fun s i => ?_) (fun s i => ?_), ?_, ?_⟩
  · exact (hG i).comp
      (((Real.smoothTransition.contDiff (n := ⊤)).comp contDiff_fst).prodMk contDiff_snd)
  · exact (h0 _ (hc s) i).trans (h0 _ (hc 0) i).symm
  · exact (h1 _ (hc s) i).trans (h1 _ (hc 0) i).symm
  · refine isReparam_of_eqOn rfl rfl (fun i t ht => ?_) (fun j => j.elim0)
    change G (Real.smoothTransition 0) i t = T.arc i t
    rw [Real.smoothTransition.zero]
    exact hT i t ht
  · refine isReparam_of_eqOn hw hh (fun i t ht => ?_) (fun j => j.elim0)
    change T'.arc i t = G (Real.smoothTransition 1) i t
    rw [Real.smoothTransition.one]
    exact (hT' i t ht).symm

/-! ### The crossings and the cap up to isotopy -/

/-- Two tangles of two arcs parametrised by the height, with the same end points, are
fixed-end isotopic when in both of them arc `0` is nowhere on the far side of arc `1` (the case
`e = -1`), or in both nowhere on the near side (the case `e = 1`). -/
theorem fixedEndIsotopic_of_sides {e : ℝ} (he : e * e = 1) (T T' : TangleB 2 0)
    (hw : T.width = T'.width) (hh : T.height = T'.height)
    (h0 : ∀ i, T.arc i 0 = T'.arc i 0) (h1 : ∀ i, T.arc i 1 = T'.arc i 1)
    (hz : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t).2.2 = t)
    (hz' : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T'.arc i t).2.2 = t)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ e * ((T.arc 0 t).2.1 - (T.arc 1 t).2.1))
    (hy' : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ e * ((T'.arc 0 t).2.1 - (T'.arc 1 t).2.1)) :
    T.FixedEndIsotopic T' := by
  have habs : |e| ≤ 1 :=
    abs_le.2 ⟨by nlinarith [sq_nonneg (e + 1)], by nlinarith [sq_nonneg (e - 1)]⟩
  have habs' : |-e| ≤ 1 := by rw [abs_neg]; exact habs
  refine fixedEndIsotopic_of_path
    (fun s => ![Curve.pushPath e (T.arc 0) (T'.arc 0) s, Curve.pushPath (-e) (T.arc 1) (T'.arc 1) s])
    hw hh ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact Fin.forall_fin_two.2 ⟨Curve.pushPath_contDiff _ (T.arc_contDiff 0) (T'.arc_contDiff 0),
      Curve.pushPath_contDiff _ (T.arc_contDiff 1) (T'.arc_contDiff 1)⟩
  · intro s _
    exact Fin.forall_fin_two.2
      ⟨fun t ht => Curve.pushPath_deriv_ne_zero_of_height _ (T.arc_contDiff 0)
          (T'.arc_contDiff 0) (hz 0) (hz' 0) s ht,
        fun t ht => Curve.pushPath_deriv_ne_zero_of_height _ (T.arc_contDiff 1)
          (T'.arc_contDiff 1) (hz 1) (hz' 1) s ht⟩
  · intro s hs
    have hne : ∀ t ∈ Icc (0 : ℝ) 1, Curve.pushPath e (T.arc 0) (T'.arc 0) s t ≠
        Curve.pushPath (-e) (T.arc 1) (T'.arc 1) s t := fun t ht =>
      Curve.pushPath_ne he hs ht (h0 0) (h1 0) (h0 1) (h1 1)
        (fun h => absurd (T.arc_injective 0 1 t ht t ht h).1 (by decide))
        (fun h => absurd (T'.arc_injective 0 1 t ht t ht h).1 (by decide)) (hy t ht) (hy' t ht)
    have hpar : ∀ (e₁ e₂ : ℝ) (i i' : Fin 2), ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
        Curve.pushPath e₁ (T.arc i) (T'.arc i) s t = Curve.pushPath e₂ (T.arc i') (T'.arc i') s t' →
        t = t' := by
      intro e₁ e₂ i i' t ht t' ht' h
      have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
      rwa [Curve.pushPath_height e₁ (hz i t ht) (hz' i t ht),
        Curve.pushPath_height e₂ (hz i' t' ht') (hz' i' t' ht')] at h2
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · exact fun t ht t' ht' h => ⟨rfl, hpar _ _ 0 0 t ht t' ht' h⟩
    · intro t ht t' ht' h
      have htt := hpar _ _ 0 1 t ht t' ht' h
      subst htt
      exact absurd h (hne t ht)
    · intro t ht t' ht' h
      have htt := hpar _ _ 1 0 t ht t' ht' h
      subst htt
      exact absurd h.symm (hne t ht)
    · exact fun t ht t' ht' h => ⟨rfl, hpar _ _ 1 1 t ht t' ht' h⟩
  · intro s hs
    refine Fin.forall_fin_two.2 ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have hb' := T'.arc_mem_openBox 0 t ht
      rw [← hw, ← hh] at hb'
      exact Curve.pushPath_mem_box habs hs ⟨ht.1.le, ht.2.le⟩ (T.arc_mem_openBox 0 t ht) hb'
    · have hb' := T'.arc_mem_openBox 1 t ht
      rw [← hw, ← hh] at hb'
      exact Curve.pushPath_mem_box habs' hs ⟨ht.1.le, ht.2.le⟩ (T.arc_mem_openBox 1 t ht) hb'
  · intro s _
    exact Fin.forall_fin_two.2
      ⟨Curve.pushPath_apply_zero _ (h0 0) s, Curve.pushPath_apply_zero _ (h0 1) s⟩
  · intro s _
    exact Fin.forall_fin_two.2
      ⟨Curve.pushPath_apply_one _ (h1 0) s, Curve.pushPath_apply_one _ (h1 1) s⟩
  · exact Fin.forall_fin_two.2 ⟨fun t _ => congrFun (Curve.pushPath_zero _ _ _) t,
      fun t _ => congrFun (Curve.pushPath_zero _ _ _) t⟩
  · exact Fin.forall_fin_two.2 ⟨fun t _ => congrFun (Curve.pushPath_one _ _ _) t,
      fun t _ => congrFun (Curve.pushPath_one _ _ _) t⟩

/-- The square of the side of a crossing is `1`. -/
theorem crossSign_mul_self (pos : Bool) : crossSign pos * crossSign pos = 1 := by
  cases pos <;> norm_num [crossSign]

/-- In `crossing pos true true` arc `0` is nowhere on the side opposite to `crossSign pos` of
arc `1`. -/
theorem crossing_sides (pos : Bool) (t : ℝ) :
    0 ≤ crossSign pos *
      (((crossing pos true true).arc 0 t).2.1 - ((crossing pos true true).arc 1 t).2.1) := by
  have h := Curve.smoothStep_mul_one_sub_nonneg t
  change 0 ≤ crossSign pos * (crossSign pos * (Curve.smoothStep t * (1 - Curve.smoothStep t)) -
    -crossSign pos * (Curve.smoothStep t * (1 - Curve.smoothStep t)))
  have e : crossSign pos * (crossSign pos * (Curve.smoothStep t * (1 - Curve.smoothStep t)) -
      -crossSign pos * (Curve.smoothStep t * (1 - Curve.smoothStep t))) =
      2 * (crossSign pos * crossSign pos) * (Curve.smoothStep t * (1 - Curve.smoothStep t)) := by
    ring
  rw [e, crossSign_mul_self]
  linarith

/-- A crossing is determined up to isotopy by its description. Let `T` be a tangle of two arcs
in the box of width `2` and height `1`, both parametrised by the height, of which arc `0` joins
the lower left end point to the upper right one and arc `1` the lower right end point to the
upper left one. If arc `0` is nowhere on the far side of arc `1` (for `pos = true`; nowhere on
the near side for `pos = false`), then `T` is fixed-end isotopic to `crossing pos true true`. -/
theorem fixedEndIsotopic_crossing (pos : Bool) (T : TangleB 2 0) (hw : T.width = 2)
    (hh : T.height = 1) (h00 : T.arc 0 0 = (1 / 2, 0, 0)) (h01 : T.arc 0 1 = (3 / 2, 0, 1))
    (h10 : T.arc 1 0 = (3 / 2, 0, 0)) (h11 : T.arc 1 1 = (1 / 2, 0, 1))
    (hz : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t).2.2 = t)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ crossSign pos * ((T.arc 0 t).2.1 - (T.arc 1 t).2.1)) :
    T.FixedEndIsotopic (crossing pos true true) := by
  refine fixedEndIsotopic_of_sides (crossSign_mul_self pos) T (crossing pos true true) hw hh
    (Fin.forall_fin_two.2 ⟨?_, ?_⟩) (Fin.forall_fin_two.2 ⟨?_, ?_⟩) hz
    (Fin.forall_fin_two.2 ⟨fun _ _ => rfl, fun _ _ => rfl⟩) hy (fun t _ => crossing_sides pos t)
  · rw [h00]
    exact (Curve.crossArc_zero _ _ _).symm
  · rw [h10]
    exact (Curve.crossArc_zero _ _ _).symm
  · rw [h01]
    refine Eq.trans ?_ (Curve.crossArc_one (1 / 2) 1 (crossSign pos)).symm
    norm_num
  · rw [h11]
    refine Eq.trans ?_ (Curve.crossArc_one (3 / 2) (-1) (-crossSign pos)).symm
    norm_num

/-- An arc that runs from left to right between the end points of an arch is isotopic to it.
Let `T` and `T'` be tangles of one arc in the box of width `2` and height `1`, where the arc of
`T'` is the arch with feet over `x = 1/2` and `x = 3/2` on the bottom line (`top = false`) or on
the top line (`top = true`). If the arc of `T` joins the same end points and its `x`-coordinate
has positive derivative in between, then `T` is fixed-end isotopic to `T'`. -/
theorem fixedEndIsotopic_of_bendArc (top : Bool) (T T' : TangleB 1 0) (hw : T.width = 2)
    (hh : T.height = 1) (hw' : T'.width = 2) (hh' : T'.height = 1)
    (hT' : ∀ t, T'.arc 0 t = Curve.bendArc (1 / 2) 1 top t)
    (h0 : T.arc 0 0 = (1 / 2, 0, if top then 1 else 0))
    (h1 : T.arc 0 1 = (3 / 2, 0, if top then 1 else 0))
    (hx : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < deriv (fun u => (T.arc 0 u).1) t) :
    T.FixedEndIsotopic T' := by
  have hcs : ContDiff ℝ ∞ (Curve.bendArc (1 / 2) 1 top) := Curve.bendArc_contDiff _ _ _
  have e0 : T.arc 0 0 = Curve.bendArc (1 / 2) 1 top 0 := by
    rw [h0, Curve.bendArc_zero]
  have e1 : T.arc 0 1 = Curve.bendArc (1 / 2) 1 top 1 := by
    rw [h1, Curve.bendArc_one]; norm_num
  have hmono : StrictMonoOn (fun u => (T.arc 0 u).1) (Icc (0 : ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) (T.arc_contDiff 0).fst.continuous.continuousOn
      (by rw [interior_Icc]; exact hx)
  have hcm : Monotone fun u => (Curve.bendArc (1 / 2) 1 top u).1 := fun a b hab => by
    have := Curve.smoothStep_monotone hab
    change 1 / 2 + 1 * Curve.smoothStep a ≤ 1 / 2 + 1 * Curve.smoothStep b
    linarith
  have hdz : ∀ t, DifferentiableAt ℝ (fun u => (T.arc 0 u).2.2) t :=
    (T.arc_contDiff 0).snd.snd.differentiable (by simp)
  have hbox : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (T.arc 0 t).2.2 ∧ (T.arc 0 t).2.2 < 1 := fun t ht => by
    have hb := T.arc_mem_openBox 0 t ht
    rw [hh] at hb
    exact ⟨hb.2.2.2.2.1, hb.2.2.2.2.2⟩
  -- the arc of `T` leaves its first end point into the box and reaches the second from inside
  have hz0 : 0 ≤ (if top then (-1 : ℝ) else 1) * deriv (fun u => (T.arc 0 u).2.2) 0 := by
    cases top
    · simp only [Bool.false_eq_true, if_false, one_mul]
      exact Curve.deriv_nonneg_of_pos_right zero_lt_one (hdz 0) (by rw [h0]; simp)
        (fun t ht => (hbox t ht).1)
    · simp only [if_true, neg_mul, one_mul]
      have h := Curve.deriv_nonneg_of_pos_right (f := fun u => 1 - (T.arc 0 u).2.2) zero_lt_one
        ((hdz 0).const_sub 1) (by rw [h0]; simp) (fun t ht => by linarith [(hbox t ht).2])
      rwa [deriv_const_sub] at h
  have hz1 : (if top then (-1 : ℝ) else 1) * deriv (fun u => (T.arc 0 u).2.2) 1 ≤ 0 := by
    cases top
    · simp only [Bool.false_eq_true, if_false, one_mul]
      exact Curve.deriv_nonpos_of_pos_left zero_lt_one (hdz 1) (by rw [h1]; simp)
        (fun t ht => (hbox t ht).1)
    · simp only [if_true, neg_mul, one_mul]
      have h := Curve.deriv_nonpos_of_pos_left (f := fun u => 1 - (T.arc 0 u).2.2) zero_lt_one
        ((hdz 1).const_sub 1) (by rw [h1]; simp) (fun t ht => by linarith [(hbox t ht).2])
      rw [deriv_const_sub] at h
      linarith
  have hc0 : deriv (fun u => (Curve.bendArc (1 / 2) 1 top u).2.2) 0 =
      if top then (-1 : ℝ) else 1 := by
    cases top
    · exact Curve.deriv_smoothHump_zero
    · change deriv (fun u => 1 - Curve.smoothHump u) 0 = -1
      rw [deriv_const_sub, Curve.deriv_smoothHump_zero]
  have hc1 : deriv (fun u => (Curve.bendArc (1 / 2) 1 top u).2.2) 1 =
      -(if top then (-1 : ℝ) else 1) := by
    cases top
    · exact Curve.deriv_smoothHump_one
    · change deriv (fun u => 1 - Curve.smoothHump u) 1 = - -1
      rw [deriv_const_sub, Curve.deriv_smoothHump_one]
  have hε : (if top then (-1 : ℝ) else 1) * (if top then (-1 : ℝ) else 1) = 1 := by
    cases top <;> norm_num
  refine fixedEndIsotopic_of_path
    (fun s _ => Curve.pushPath 0 (T.arc 0) (Curve.bendArc (1 / 2) 1 top) s)
    (hw.trans hw'.symm) (hh.trans hh'.symm) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun _ => Curve.pushPath_contDiff _ (T.arc_contDiff 0) hcs
  · intro s hs _ t ht
    rcases eq_or_lt_of_le hs.2 with hs1 | hs1
    · rw [hs1, Curve.pushPath_one]
      exact Curve.bendArc_deriv_ne_zero _ one_ne_zero _ t
    rcases eq_or_lt_of_le hs.1 with hs0 | hs0
    · rw [← hs0, Curve.pushPath_zero]
      exact T.arc_deriv_ne_zero 0 t ht
    intro hd
    have hzero : ((0 : ℝ × ℝ × ℝ)).2.2 = 0 := rfl
    rcases eq_or_lt_of_le ht.1 with ht0 | ht0
    · have h := Curve.deriv_pushPath_height 0 (T.arc_contDiff 0) hcs s t
      rw [hd, ← ht0, hc0, hzero] at h
      have key : (1 - s) * ((if top then (-1 : ℝ) else 1) *
          deriv (fun u => (T.arc 0 u).2.2) 0) +
          s * ((if top then (-1 : ℝ) else 1) * (if top then (-1 : ℝ) else 1)) = 0 := by
        linear_combination (-(if top then (-1 : ℝ) else 1)) * h
      rw [hε] at key
      have := mul_nonneg (sub_nonneg.2 hs1.le) hz0
      linarith
    rcases eq_or_lt_of_le ht.2 with ht1 | ht1
    · have h := Curve.deriv_pushPath_height 0 (T.arc_contDiff 0) hcs s t
      rw [hd, ht1, hc1, hzero] at h
      have key : (1 - s) * ((if top then (-1 : ℝ) else 1) *
          deriv (fun u => (T.arc 0 u).2.2) 1) -
          s * ((if top then (-1 : ℝ) else 1) * (if top then (-1 : ℝ) else 1)) = 0 := by
        linear_combination (-(if top then (-1 : ℝ) else 1)) * h
      rw [hε] at key
      have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hs1.le) hz1
      linarith
    · have h := Curve.deriv_pushPath_fst 0 (T.arc_contDiff 0) hcs s t
      rw [hd] at h
      have : ((0 : ℝ × ℝ × ℝ)).1 = 0 := rfl
      rw [this] at h
      have a := hx t ⟨ht0, ht1⟩
      have b := hcm.deriv_nonneg (x := t)
      nlinarith
  · intro s hs i i' t ht t' ht' h
    refine ⟨Subsingleton.elim _ _, ?_⟩
    rcases eq_or_lt_of_le hs.2 with hs1 | hs1
    · rw [hs1, Curve.pushPath_one] at h
      exact Curve.bendArc_injective _ one_ne_zero _ t t' h
    · exact Curve.pushPath_injOn_of_fst 0 hmono (hcm.monotoneOn _) ⟨hs.1, hs1⟩ ht ht' h
  · intro s hs _ t ht
    have hb := T.arc_mem_openBox 0 t ht
    rw [hw, hh] at hb ⊢
    exact Curve.pushPath_mem_box (by simp) hs ⟨ht.1.le, ht.2.le⟩ hb
      (Curve.bendArc_mem_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) top ht)
  · intro s _
    exact Fin.forall_fin_one.2 (Curve.pushPath_apply_zero 0 e0 s)
  · intro s _
    exact Fin.forall_fin_one.2 (Curve.pushPath_apply_one 0 e1 s)
  · exact Fin.forall_fin_one.2 fun t _ => congrFun (Curve.pushPath_zero _ _ _) t
  · exact Fin.forall_fin_one.2 fun t _ =>
      (congrFun (Curve.pushPath_one _ _ _) t).trans (hT' t).symm

/-- The cap is determined up to isotopy by its description: every tangle of one arc in the box
of width `2` and height `1` that runs from the point over `x = 1/2` of the bottom line to the
point over `x = 3/2` of the bottom line, with `x`-coordinate of positive derivative in between,
is fixed-end isotopic to `cap true`. -/
theorem fixedEndIsotopic_cap (T : TangleB 1 0) (hw : T.width = 2) (hh : T.height = 1)
    (h0 : T.arc 0 0 = (1 / 2, 0, 0)) (h1 : T.arc 0 1 = (3 / 2, 0, 0))
    (hx : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < deriv (fun u => (T.arc 0 u).1) t) :
    T.FixedEndIsotopic (cap true) :=
  fixedEndIsotopic_of_bendArc false T (cap true) hw hh rfl rfl (fun _ => rfl) (by simpa using h0)
    (by simpa using h1) hx

/-- The cup is determined up to isotopy by its description: every tangle of one arc in the box
of width `2` and height `1` that runs from the point over `x = 1/2` of the top line to the
point over `x = 3/2` of the top line, with `x`-coordinate of positive derivative in between, is
fixed-end isotopic to `cup true`. -/
theorem fixedEndIsotopic_cup (T : TangleB 1 0) (hw : T.width = 2) (hh : T.height = 1)
    (h0 : T.arc 0 0 = (1 / 2, 0, 1)) (h1 : T.arc 0 1 = (3 / 2, 0, 1))
    (hx : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < deriv (fun u => (T.arc 0 u).1) t) :
    T.FixedEndIsotopic (cup true) :=
  fixedEndIsotopic_of_bendArc true T (cup true) hw hh rfl rfl (fun _ => rfl) (by simpa using h0)
    (by simpa using h1) hx

/-! ### A crossing is not a pair of parallel strands -/

/-- A crossing cannot be deformed into two parallel strands, whatever their directions, even if
the end points are allowed to move: the arc that starts on the left of the bottom line ends on
the right of the top line. -/
theorem crossing_not_freeEndIsotopic_strands (pos up₀ up₁ a b : Bool) :
    ¬ (crossing pos up₀ up₁).FreeEndIsotopic (strands [a, b]) := by
  intro h
  obtain ⟨σ, hσ⟩ := h.exists_endsMatch
  have hbot := hσ.2 (0, !up₀) (1, !up₁)
    (by rw [crossing_isTopEnd, crossing_isTopEnd]; cases up₀ <;> cases up₁ <;> simp)
    (by
      rw [crossing_endPoint_zero, crossing_endPoint_one]
      cases up₀ <;> cases up₁ <;> norm_num)
  have htop := hσ.2 (1, up₁) (0, up₀)
    (by rw [crossing_isTopEnd, crossing_isTopEnd]; simp)
    (by
      rw [crossing_endPoint_zero, crossing_endPoint_one]
      norm_num)
  rw [strands_endPoint, strands_endPoint] at hbot htop
  change (1 / 2 + ((σ 0 : Fin 2) : ℕ) : ℝ) < 1 / 2 + ((σ 1 : Fin 2) : ℕ) at hbot
  change (1 / 2 + ((σ 1 : Fin 2) : ℕ) : ℝ) < 1 / 2 + ((σ 0 : Fin 2) : ℕ) at htop
  linarith

/-! ### A crossing on top of the opposite crossing -/

/-- The oriented image of a strand that moves sideways and back consists of that of its first
half and of that of its second half moved up by `1`. -/
theorem curveRays_turnArc (a d e : ℝ) {b d' : ℝ} (hb : a + d = b) (hd : -d = d') :
    curveRays (Curve.turnArc a d e) (Icc 0 1) =
      curveRays (Curve.crossArc a d e) (Icc 0 1) ∪
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, 1), q.2)) ''
          curveRays (Curve.crossArc b d' e) (Icc 0 1) := by
  subst hb hd
  have hsplit : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
    (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  have hlow : curveRays (Curve.turnArc a d e) (Icc 0 (1 / 2)) =
      curveRays (Curve.crossArc a d e) (Icc 0 1) := by
    rw [curveRays_congr (γ := fun u => Curve.crossArc a d e (2 * u + 0))
      (fun t ht => by rw [Curve.turnArc_of_le a d e (by linarith [ht.2]), add_zero])
      (fun t ht => Curve.deriv_turnArc_of_lt a d e (by linarith [ht.2])),
      curveRays_comp_affine (Curve.crossArc a d e) (by norm_num : (0 : ℝ) < 2) 0,
      image_affine_Icc' (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hhigh : curveRays (Curve.turnArc a d e) (Icc (1 / 2) 1) =
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, 1), q.2)) ''
        curveRays (Curve.crossArc (a + d) (-d) e) (Icc 0 1) := by
    rw [image_add_curveRays, curveRays_congr
      (γ := fun u => (fun v => Curve.crossArc (a + d) (-d) e v + (0, 0, 1)) (2 * u + -1))
      (fun t ht => by
        rw [Curve.turnArc_of_ge a d e (by linarith [ht.1])]
        rfl)
      (fun t ht => Curve.deriv_turnArc_of_gt a d e (by linarith [ht.1])),
      curveRays_comp_affine (fun v => Curve.crossArc (a + d) (-d) e v + (0, 0, 1))
        (by norm_num : (0 : ℝ) < 2) (-1),
      image_affine_Icc' (by norm_num : (0 : ℝ) < 2)]
    norm_num
  conv_lhs => rw [hsplit]
  rw [curveRays_union, hlow, hhigh]

/-- The oriented image of a tangle with two arcs and no closed curve. -/
theorem orientedCarrier_of_two_arcs (T : TangleB 2 0) :
    T.orientedCarrier = curveRays (T.arc 0) (Icc 0 1) ∪ curveRays (T.arc 1) (Icc 0 1) := by
  rw [orientedCarrier_eq_iUnion, iUnion_of_empty fun j => curveRays (T.circle j) univ,
    union_empty]
  ext q
  simp only [mem_iUnion, mem_union, Fin.exists_fin_two]

/-- The opposite crossing has the opposite side. -/
theorem crossSign_not (pos : Bool) : crossSign (!pos) = -crossSign pos := by
  cases pos <;> simp [crossSign]

/-- The points of the oriented image of a crossing on the bottom face: the two lower end points,
where both arcs start straight upwards. -/
theorem crossing_mem_orientedCarrier_bottom (pos : Bool) (x : ℝ) (v : ℝ × ℝ × ℝ) :
    ((x, 0, 0), v) ∈ (crossing pos true true).orientedCarrier ↔
      (x = 1 / 2 ∨ x = 3 / 2) ∧ ∃ k : ℝ, 0 < k ∧ v = (0, 0, k) := by
  have d0 : deriv ((crossing pos true true).arc 0) 0 = (0, 0, 1) :=
    Curve.deriv_crossArc_of_lt _ _ _ (by norm_num)
  have d1 : deriv ((crossing pos true true).arc 1) 0 = (0, 0, 1) :=
    Curve.deriv_crossArc_of_lt _ _ _ (by norm_num)
  have p00 : (crossing pos true true).arc 0 0 = (1 / 2, 0, 0) := Curve.crossArc_zero _ _ _
  have p10 : (crossing pos true true).arc 1 0 = (3 / 2, 0, 0) := Curve.crossArc_zero _ _ _
  have p01 : ((crossing pos true true).arc 0 1).2.2 = 1 := rfl
  have p11 : ((crossing pos true true).arc 1 1).2.2 = 1 := rfl
  rw [mem_orientedCarrier_face_iff _ (Or.inl rfl)]
  constructor
  · rintro ⟨i, t, ht, hp, k, hk, rfl⟩
    have hpz : ((crossing pos true true).arc i t).2.2 = 0 := by rw [hp]
    have hpx : ((crossing pos true true).arc i t).1 = x := by rw [hp]
    fin_cases i <;> rcases ht with rfl | rfl
    · refine ⟨Or.inl ?_, k, hk, ?_⟩
      · rw [← hpx]; change ((crossing pos true true).arc 0 0).1 = _; rw [p00]
      · change k • deriv ((crossing pos true true).arc 0) 0 = _
        rw [d0]; simp
    · exact absurd (p01.symm.trans hpz) one_ne_zero
    · refine ⟨Or.inr ?_, k, hk, ?_⟩
      · rw [← hpx]; change ((crossing pos true true).arc 1 0).1 = _; rw [p10]
      · change k • deriv ((crossing pos true true).arc 1) 0 = _
        rw [d1]; simp
    · exact absurd (p11.symm.trans hpz) one_ne_zero
  · rintro ⟨hx | hx, k, hk, rfl⟩
    · exact ⟨0, 0, Or.inl rfl, by rw [p00, hx], k, hk, by rw [d0]; simp⟩
    · exact ⟨1, 0, Or.inl rfl, by rw [p10, hx], k, hk, by rw [d1]; simp⟩

/-- The points of the oriented image of a crossing on the top face: the two upper end points,
where both arcs arrive straight upwards. -/
theorem crossing_mem_orientedCarrier_top (pos : Bool) (x : ℝ) (v : ℝ × ℝ × ℝ) :
    ((x, 0, 1), v) ∈ (crossing pos true true).orientedCarrier ↔
      (x = 1 / 2 ∨ x = 3 / 2) ∧ ∃ k : ℝ, 0 < k ∧ v = (0, 0, k) := by
  have d0 : deriv ((crossing pos true true).arc 0) 1 = (0, 0, 1) :=
    Curve.deriv_crossArc_of_gt _ _ _ (by norm_num)
  have d1 : deriv ((crossing pos true true).arc 1) 1 = (0, 0, 1) :=
    Curve.deriv_crossArc_of_gt _ _ _ (by norm_num)
  have p01 : (crossing pos true true).arc 0 1 = (3 / 2, 0, 1) := by
    refine (Curve.crossArc_one _ _ _).trans ?_
    norm_num
  have p11 : (crossing pos true true).arc 1 1 = (1 / 2, 0, 1) := by
    refine (Curve.crossArc_one _ _ _).trans ?_
    norm_num
  have p00 : ((crossing pos true true).arc 0 0).2.2 = 0 := rfl
  have p10 : ((crossing pos true true).arc 1 0).2.2 = 0 := rfl
  rw [mem_orientedCarrier_face_iff _ (Or.inr rfl)]
  constructor
  · rintro ⟨i, t, ht, hp, k, hk, rfl⟩
    have hpz : ((crossing pos true true).arc i t).2.2 = 1 := by rw [hp]
    have hpx : ((crossing pos true true).arc i t).1 = x := by rw [hp]
    fin_cases i <;> rcases ht with rfl | rfl
    · exact absurd (p00.symm.trans hpz) zero_ne_one
    · refine ⟨Or.inr ?_, k, hk, ?_⟩
      · rw [← hpx]; change ((crossing pos true true).arc 0 1).1 = _; rw [p01]
      · change k • deriv ((crossing pos true true).arc 0) 1 = _
        rw [d0]; simp
    · exact absurd (p10.symm.trans hpz) zero_ne_one
    · refine ⟨Or.inl ?_, k, hk, ?_⟩
      · rw [← hpx]; change ((crossing pos true true).arc 1 1).1 = _; rw [p11]
      · change k • deriv ((crossing pos true true).arc 1) 1 = _
        rw [d1]; simp
  · rintro ⟨hx | hx, k, hk, rfl⟩
    · exact ⟨1, 1, Or.inr rfl, by rw [p11, hx], k, hk, by rw [d1]; simp⟩
    · exact ⟨0, 1, Or.inr rfl, by rw [p01, hx], k, hk, by rw [d0]; simp⟩

/-- The crossing `X₊` or `X₋` with both strands directed upwards, put on top of the opposite
crossing: two strands that pass each other twice, on the same side. -/
noncomputable def doubleCrossing (pos : Bool) : TangleB 2 0 :=
  ofStrands 2 2 two_pos two_pos
    ![Curve.turnArc (1 / 2) 1 (-crossSign pos), Curve.turnArc (3 / 2) (-1) (crossSign pos)]
    (Fin.forall_fin_two.2 ⟨Curve.turnArc_contDiff _ _ _, Curve.turnArc_contDiff _ _ _⟩)
    (Fin.forall_fin_two.2
      ⟨fun t _ => Curve.turnArc_deriv_ne_zero _ _ _ t, fun t _ => Curve.turnArc_deriv_ne_zero _ _ _ t⟩)
    (by
      have hne : ∀ s t : ℝ, Curve.turnArc (1 / 2) 1 (-crossSign pos) s ≠
          Curve.turnArc (3 / 2) (-1) (crossSign pos) t :=
        Curve.turnArc_ne (by norm_num) (by norm_num) (crossSign_ne_neg pos).symm
      refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
      · exact fun t _ t' _ h => ⟨rfl, Curve.turnArc_injective _ _ _ _ _ h⟩
      · exact fun t _ t' _ h => absurd h (hne t t')
      · exact fun t _ t' _ h => absurd h.symm (hne t' t)
      · exact fun t _ t' _ h => ⟨rfl, Curve.turnArc_injective _ _ _ _ _ h⟩)
    (Fin.forall_fin_two.2
      ⟨fun _ ht => Curve.turnArc_mem_box (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by rw [abs_neg]; exact abs_crossSign_le pos) ht,
        fun _ ht => Curve.turnArc_mem_box (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (abs_crossSign_le pos) ht⟩)
    (Fin.forall_fin_two.2 ⟨by
        show Curve.turnArc (1 / 2) 1 (-crossSign pos) 0 ∈ endLines 2 2
        rw [Curve.turnArc_zero]
        exact ⟨by norm_num, by norm_num, rfl, Or.inl rfl⟩, by
        show Curve.turnArc (3 / 2) (-1) (crossSign pos) 0 ∈ endLines 2 2
        rw [Curve.turnArc_zero]
        exact ⟨by norm_num, by norm_num, rfl, Or.inl rfl⟩⟩)
    (Fin.forall_fin_two.2 ⟨by
        show Curve.turnArc (1 / 2) 1 (-crossSign pos) 1 ∈ endLines 2 2
        rw [Curve.turnArc_one]
        exact ⟨by norm_num, by norm_num, rfl, Or.inr rfl⟩, by
        show Curve.turnArc (3 / 2) (-1) (crossSign pos) 1 ∈ endLines 2 2
        rw [Curve.turnArc_one]
        exact ⟨by norm_num, by norm_num, rfl, Or.inr rfl⟩⟩)

/-- `doubleCrossing pos` is a product of the crossing `crossing pos true true`, on top, and the
opposite crossing `crossing (!pos) true true`, below. -/
theorem isProduct_doubleCrossing (pos : Bool) :
    (crossing pos true true).IsProduct (crossing (!pos) true true) (doubleCrossing pos) := by
  refine ⟨rfl, rfl, ?_, fun x v => ?_, ?_⟩
  · show (2 : ℝ) = 1 + 1
    norm_num
  · exact (crossing_mem_orientedCarrier_bottom pos x v).trans
      (crossing_mem_orientedCarrier_top (!pos) x v).symm
  · rw [orientedCarrier_of_two_arcs, orientedCarrier_of_two_arcs, orientedCarrier_of_two_arcs]
    show curveRays (Curve.turnArc (1 / 2) 1 (-crossSign pos)) (Icc 0 1) ∪
        curveRays (Curve.turnArc (3 / 2) (-1) (crossSign pos)) (Icc 0 1) =
      (curveRays (Curve.crossArc (1 / 2) 1 (crossSign (!pos))) (Icc 0 1) ∪
        curveRays (Curve.crossArc (3 / 2) (-1) (-crossSign (!pos))) (Icc 0 1)) ∪
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, 1), q.2)) ''
        (curveRays (Curve.crossArc (1 / 2) 1 (crossSign pos)) (Icc 0 1) ∪
          curveRays (Curve.crossArc (3 / 2) (-1) (-crossSign pos)) (Icc 0 1))
    rw [curveRays_turnArc (1 / 2) 1 (-crossSign pos) (b := 3 / 2) (d' := -1) (by norm_num) rfl,
      curveRays_turnArc (3 / 2) (-1) (crossSign pos) (b := 1 / 2) (d' := 1) (by norm_num)
        (by norm_num),
      crossSign_not, neg_neg, image_union]
    ac_rfl

/-- A crossing put on top of the opposite crossing is isotopic to two parallel strands: the
second Reidemeister move, Turaev's move `T2`. -/
theorem isotopic_doubleCrossing (pos : Bool) :
    (doubleCrossing pos).IsotopicB (strands [false, false]) := by
  have hg : IsIncrDiffeo fun z : ℝ => 1 / 2 * z :=
    ⟨contDiff_const.mul contDiff_id, fun t => by simp, fun y => ⟨2 * y, by ring⟩⟩
  refine IsotopicB.of_rescaling (T₁ := (doubleCrossing pos).rescale (fun x => x)
    (fun z => 1 / 2 * z) isIncrDiffeo_id hg rfl (mul_zero _))
    ⟨_, _, isRescalingVia_rescale _ _ _ _ _⟩ ?_
  refine fixedEndIsotopic_of_sides (e := -crossSign pos)
    (by rw [neg_mul_neg]; exact crossSign_mul_self pos) _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show (2 : ℝ) = max 1 ((2 : ℕ) : ℝ)
    norm_num
  · show (1 / 2 : ℝ) * 2 = 1
    norm_num
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · show ((Curve.turnArc (1 / 2) 1 (-crossSign pos) 0).1,
        (Curve.turnArc (1 / 2) 1 (-crossSign pos) 0).2.1,
        1 / 2 * (Curve.turnArc (1 / 2) 1 (-crossSign pos) 0).2.2) = _
      rw [Curve.turnArc_zero, strands_arc_zero]
      simp
    · show ((Curve.turnArc (3 / 2) (-1) (crossSign pos) 0).1,
        (Curve.turnArc (3 / 2) (-1) (crossSign pos) 0).2.1,
        1 / 2 * (Curve.turnArc (3 / 2) (-1) (crossSign pos) 0).2.2) = _
      rw [Curve.turnArc_zero, strands_arc_zero]
      norm_num
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · show ((Curve.turnArc (1 / 2) 1 (-crossSign pos) 1).1,
        (Curve.turnArc (1 / 2) 1 (-crossSign pos) 1).2.1,
        1 / 2 * (Curve.turnArc (1 / 2) 1 (-crossSign pos) 1).2.2) = _
      rw [Curve.turnArc_one, strands_arc_one]
      simp
    · show ((Curve.turnArc (3 / 2) (-1) (crossSign pos) 1).1,
        (Curve.turnArc (3 / 2) (-1) (crossSign pos) 1).2.1,
        1 / 2 * (Curve.turnArc (3 / 2) (-1) (crossSign pos) 1).2.2) = _
      rw [Curve.turnArc_one, strands_arc_one]
      norm_num
  · refine Fin.forall_fin_two.2 ⟨fun t _ => ?_, fun t _ => ?_⟩
    · show 1 / 2 * (2 * t) = t
      ring
    · show 1 / 2 * (2 * t) = t
      ring
  · intro i t _
    rw [strands_arc]
    fin_cases i <;> simp
  · intro t _
    have n1 := Curve.smoothStep_mul_one_sub_nonneg (2 * t)
    have n2 := Curve.smoothStep_mul_one_sub_nonneg (2 * t - 1)
    have he := crossSign_mul_self pos
    show 0 ≤ -crossSign pos *
      (-crossSign pos * (Curve.smoothStep (2 * t) * (1 - Curve.smoothStep (2 * t)) +
          Curve.smoothStep (2 * t - 1) * (1 - Curve.smoothStep (2 * t - 1))) -
        crossSign pos * (Curve.smoothStep (2 * t) * (1 - Curve.smoothStep (2 * t)) +
          Curve.smoothStep (2 * t - 1) * (1 - Curve.smoothStep (2 * t - 1))))
    have : -crossSign pos *
      (-crossSign pos * (Curve.smoothStep (2 * t) * (1 - Curve.smoothStep (2 * t)) +
          Curve.smoothStep (2 * t - 1) * (1 - Curve.smoothStep (2 * t - 1))) -
        crossSign pos * (Curve.smoothStep (2 * t) * (1 - Curve.smoothStep (2 * t)) +
          Curve.smoothStep (2 * t - 1) * (1 - Curve.smoothStep (2 * t - 1)))) =
      2 * (crossSign pos * crossSign pos) *
        (Curve.smoothStep (2 * t) * (1 - Curve.smoothStep (2 * t)) +
          Curve.smoothStep (2 * t - 1) * (1 - Curve.smoothStep (2 * t - 1))) := by ring
    rw [this, he]
    linarith
  · intro t _
    rw [strands_arc, strands_arc]
    simp

/-! ### Products and tensor products of parallel strands -/

/-- The oriented image of a tangle without closed curves is the union of those of its arcs. -/
theorem orientedCarrier_eq_iUnion_arc {a : ℕ} (T : TangleB a 0) :
    T.orientedCarrier = ⋃ i, curveRays (T.arc i) (Icc 0 1) := by
  rw [orientedCarrier_eq_iUnion, iUnion_of_empty fun j => curveRays (T.circle j) univ,
    union_empty]

/-- The oriented image of parallel strands: the points of the vertical segments over the points
`x = 1/2 + n`, each with the vertical rays pointing downwards when the `n`-th letter is `true`
and upwards otherwise. -/
theorem mem_orientedCarrier_strands (w : List Bool) (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    q ∈ (strands w).orientedCarrier ↔ ∃ (n : ℕ) (hn : n < w.length),
      q.1.1 = 1 / 2 + n ∧ q.1.2.1 = 0 ∧ q.1.2.2 ∈ Icc (0 : ℝ) 1 ∧ q.2.1 = 0 ∧ q.2.2.1 = 0 ∧
        if w[n] then q.2.2.2 < 0 else 0 < q.2.2.2 := by
  rw [orientedCarrier_eq_iUnion_arc, mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    have h := (curveRays_strand (1 / 2 + ((i : ℕ) : ℝ)) one_pos (w.get i)).subset hi
    exact ⟨i, i.2, h⟩
  · rintro ⟨n, hn, h⟩
    exact ⟨⟨n, hn⟩, (curveRays_strand (1 / 2 + (n : ℝ)) one_pos w[n]).superset h⟩

/-- The strands of a word `u ++ v` are the strands of `u` with the strands of `v` placed to
their right, when neither word is empty. -/
theorem isTensor_strands (u v : List Bool) (hu : u ≠ []) (hv : v ≠ []) :
    (strands u).IsTensor (strands v) (strands (u ++ v)) := by
  have hu1 : (1 : ℝ) ≤ (u.length : ℝ) := by exact_mod_cast List.length_pos_iff.2 hu
  have hv1 : (1 : ℝ) ≤ (v.length : ℝ) := by exact_mod_cast List.length_pos_iff.2 hv
  have hwu : (strands u).width = u.length := max_eq_right hu1
  refine ⟨rfl, rfl, ?_, ?_⟩
  · show max 1 (((u ++ v).length : ℕ) : ℝ) = max 1 (u.length : ℝ) + max 1 (v.length : ℝ)
    rw [List.length_append, Nat.cast_add, max_eq_right hu1, max_eq_right hv1,
      max_eq_right (by linarith)]
  · ext ⟨p, d⟩
    rw [mem_union, mem_image_add_iff, mem_orientedCarrier_strands, mem_orientedCarrier_strands,
      mem_orientedCarrier_strands, hwu]
    constructor
    · rintro ⟨n, hn, h1, h2, h3, h4, h5, h6⟩
      by_cases hnu : n < u.length
      · refine Or.inl ⟨n, hnu, h1, h2, h3, h4, h5, ?_⟩
        rwa [List.getElem_append_left hnu] at h6
      · have hle : u.length ≤ n := not_lt.1 hnu
        have hn' : n - u.length < v.length := by
          rw [List.length_append] at hn
          omega
        refine Or.inr ⟨n - u.length, hn', ?_, by simpa using h2, by simpa using h3, h4, h5, ?_⟩
        · simp only [Prod.fst_sub]
          rw [h1, Nat.cast_sub hle]
          ring
        · rwa [List.getElem_append_right hle] at h6
    · rintro (⟨n, hn, h1, h2, h3, h4, h5, h6⟩ | ⟨n, hn, h1, h2, h3, h4, h5, h6⟩)
      · have hn' : n < (u ++ v).length := by
          rw [List.length_append]
          omega
        refine ⟨n, hn', h1, h2, h3, h4, h5, ?_⟩
        rwa [List.getElem_append_left hn]
      · have hn' : u.length + n < (u ++ v).length := by
          rw [List.length_append]
          omega
        refine ⟨u.length + n, hn', ?_, by simpa using h2, by simpa using h3, h4, h5, ?_⟩
        · simp only [Prod.fst_sub] at h1
          rw [Nat.cast_add]
          linarith
        · rw [List.getElem_append_right (Nat.le_add_right _ _)]
          simpa using h6

/-- The parallel strands of a word, put on top of themselves, are isotopic to themselves: the
strands stretched to the height `2` are such a product. -/
theorem exists_isProduct_strands_isotopic (w : List Bool) :
    ∃ T : TangleB w.length 0, (strands w).IsProduct (strands w) T ∧ T.IsotopicB (strands w) := by
  have hg : IsIncrDiffeo fun z : ℝ => 2 * z :=
    ⟨contDiff_const.mul contDiff_id, fun t => by simp, fun y => ⟨y / 2, by ring⟩⟩
  refine ⟨(strands w).rescale (fun x => x) (fun z => 2 * z) isIncrDiffeo_id hg rfl (mul_zero _),
    ⟨rfl, rfl, ?_, fun x v => ?_, ?_⟩,
    (IsRescaling.symm ⟨_, _, isRescalingVia_rescale _ _ _ _ _⟩).isotopic⟩
  · show (2 : ℝ) * 1 = 1 + 1
    norm_num
  · rw [mem_orientedCarrier_strands, mem_orientedCarrier_strands]
    constructor
    · rintro ⟨n, hn, h1, h2, -, h4⟩
      exact ⟨n, hn, h1, h2, ⟨zero_le_one, le_rfl⟩, h4⟩
    · rintro ⟨n, hn, h1, h2, -, h4⟩
      exact ⟨n, hn, h1, h2, ⟨le_rfl, zero_le_one⟩, h4⟩
  · have harc : ∀ i : Fin w.length,
        ((strands w).rescale (fun x => x) (fun z => 2 * z) isIncrDiffeo_id hg rfl
          (mul_zero _)).arc i = Curve.strand (1 / 2 + ((i : ℕ) : ℝ)) 2 (w.get i) := by
      intro i
      funext t
      show (((strands w).arc i t).1, ((strands w).arc i t).2.1, 2 * ((strands w).arc i t).2.2) = _
      rw [strands_arc]
      cases w.get i <;> simp [Curve.strand]
    ext ⟨p, d⟩
    rw [mem_union, mem_image_add_iff, mem_orientedCarrier_strands, mem_orientedCarrier_strands,
      orientedCarrier_eq_iUnion_arc, mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      rw [harc, curveRays_strand _ two_pos] at hi
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hi
      by_cases hz : p.2.2 ≤ 1
      · exact Or.inl ⟨i, i.2, h1, h2, ⟨h3.1, hz⟩, h4, h5, h6⟩
      · refine Or.inr ⟨i, i.2, by simpa using h1, by simpa using h2, ?_, h4, h5, h6⟩
        have h32 : p.2.2 ≤ 2 := h3.2
        show (0 : ℝ) ≤ p.2.2 - 1 ∧ p.2.2 - 1 ≤ 1
        constructor <;> linarith
    · rintro (⟨n, hn, h1, h2, h3, h4, h5, h6⟩ | ⟨n, hn, h1, h2, h3, h4, h5, h6⟩)
      · refine ⟨⟨n, hn⟩, ?_⟩
        rw [harc, curveRays_strand _ two_pos]
        exact ⟨h1, h2, ⟨h3.1, by linarith [h3.2]⟩, h4, h5, h6⟩
      · refine ⟨⟨n, hn⟩, ?_⟩
        rw [harc, curveRays_strand _ two_pos]
        have h31 : (0 : ℝ) ≤ p.2.2 - 1 := h3.1
        have h32 : p.2.2 - 1 ≤ 1 := h3.2
        exact ⟨by simpa using h1, by simpa using h2, ⟨by linarith, by linarith⟩, h4, h5, h6⟩

end TangleB
