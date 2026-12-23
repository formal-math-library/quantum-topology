/-
The number of crossings of a tangle diagram that reads as a word.
-/
import Canon.Lemmas.Tangle.GraphDiagram
import Canon.Lemmas.Tangle.MorseBridge

/-!
# The crossings of a diagram with a word

When a tangle diagram reads as a word of slabs, each slab with a crossing contributes one crossing
of the diagram, and there are no others.

## Main results

* `StatementNotions.KirbyDrawing.encard_crossings_of_isMorseWord`.
-/

open Set TangleB Autonomous.WordCat

namespace StatementNotions.KirbyDrawing

variable {a c : ℕ} {T : TangleB a c}

/-- The node of the slab `s` is a crossing. -/
def isCrossing (s : Slab RibbonCat.sig) : Bool :=
  match s.gen with
  | .box _ => true
  | _ => false

/-- The strands of a window with a word do not cross each other at the level of the word. -/
theorem notMem_crossings_of_isStrandWord {x₀ x₁ : ℝ} {q : ℝ × ℝ} {l : List Bool}
    (h : T.IsStrandWord x₀ x₁ q.2 l) (h₀ : x₀ < q.1) (h₁ : q.1 < x₁) : q ∉ T.crossings := by
  rw [crossings, carrier_eq_image_jets]
  rintro ⟨_, ⟨j, hj, rfl⟩, _, ⟨j', hj', rfl⟩, hne, rfl, hq⟩
  exact hne ((h.ne_zero_and_alone ⟨hj, rfl, h₀, h₁⟩).2 j' hj' hq).symm

/-- A crossing lies inside the box. -/
theorem mem_box_of_mem_crossings {q : ℝ × ℝ} (hq : q ∈ T.crossings) :
    q.1 ∈ Ioo 0 T.width ∧ q.2 ∈ Icc 0 T.height := by
  rw [crossings, carrier_eq_image_jets] at hq
  obtain ⟨_, ⟨j, hj, rfl⟩, -, -, -, rfl, -⟩ := hq
  exact ⟨T.fst_mem_Ioo_of_mem_jets hj, T.height_mem_Icc_of_mem_jets hj⟩

/-- The level of one node has one crossing if the node is a crossing, and none otherwise. -/
theorem encard_crossings_of_isLayerAt {z : ℝ} {s : Slab RibbonCat.sig}
    (h : T.IsLayerAt 0 T.width z s) :
    {q ∈ T.crossings | q.2 = z}.encard = if isCrossing s then 1 else 0 := by
  obtain ⟨-, x, -, -, hx, hl, hr⟩ := h
  have key : ∀ q ∈ T.crossings, q.2 = z → q = (x, z) := by
    rintro q hq rfl
    refine Prod.ext (by_contra fun hne => ?_) rfl
    have hb := (mem_box_of_mem_crossings hq).1
    rcases lt_or_gt_of_ne hne with h | h
    · exact notMem_crossings_of_isStrandWord hl hb.1 h hq
    · exact notMem_crossings_of_isStrandWord hr h hb.2 hq
  rcases s with ⟨l, g, r⟩
  cases g with
  | box g =>
    obtain ⟨j, hj, j', hj', hq, hq', hne, -⟩ := hx
    refine encard_eq_one.2 ⟨(x, z), Subset.antisymm (fun q hq => key q hq.1 hq.2) ?_⟩
    rintro _ rfl
    rw [crossings, carrier_eq_image_jets]
    exact ⟨⟨_, ⟨j, hj, rfl⟩, _, ⟨j', hj', rfl⟩, fun e => hne (by rw [e]), hq, hq'⟩, rfl⟩
  | cup | cap =>
    obtain ⟨κ, t, -, -, -, -, -, -, hall⟩ := hx
    refine encard_eq_zero.2 (eq_empty_of_forall_notMem fun q hq => ?_)
    have e := key q hq.1 hq.2
    rw [crossings, carrier_eq_image_jets] at hq
    obtain ⟨⟨_, ⟨j, hj, rfl⟩, _, ⟨j', hj', rfl⟩, hne, hq, hq'⟩, -⟩ := hq
    exact hne ((hall j hj (hq.trans e)).trans (hall j' hj' (hq'.trans e)).symm)

/-- **A diagram that reads as a word has one crossing for each crossing of the word.** -/
theorem encard_crossings_of_isMorseWord {W : List (Slab RibbonCat.sig)} (h : T.IsMorseWord W) :
    T.crossings.encard = W.countP isCrossing := by
  obtain ⟨zs, ws, hlt, -, hitem, rfl, hreg⟩ := h
  have hzs : T.crossings = {q ∈ T.crossings | q.2 ∈ zs} := by
    refine (sep_eq_self_iff_mem_true.2 fun q hq => ?_).symm
    by_contra hz
    obtain ⟨hb, hb'⟩ := mem_box_of_mem_crossings hq
    obtain ⟨l, -, hl⟩ := (hreg q.2 hb' hz).1
    exact notMem_crossings_of_isStrandWord hl hb.1 hb.2 hq
  rw [hzs]
  clear hzs hreg
  induction hitem with
  | nil => simp
  | @cons z w zs ws h _ ih =>
    obtain ⟨hz, hlt⟩ := List.pairwise_cons.1 hlt
    obtain ⟨s, hs, rfl⟩ := isItemAt_nil_iff.1 h
    have hu : {q ∈ T.crossings | q.2 ∈ z :: zs} =
        {q ∈ T.crossings | q.2 ∈ zs} ∪ {q ∈ T.crossings | q.2 = z} := by
      ext q
      simp only [List.mem_cons, mem_sep_iff, mem_union]
      tauto
    rw [hu, encard_union_eq, ih hlt, encard_crossings_of_isLayerAt hs, List.flatten_cons,
      List.singleton_append, List.countP_cons]
    · push_cast
      rfl
    · exact disjoint_left.2 fun q hq hq' => (hz q.2 hq.2).ne hq'.2.symm

end StatementNotions.KirbyDrawing
