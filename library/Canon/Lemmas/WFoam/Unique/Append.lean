import Canon.Lemmas.WFoam.Unique.Value
import Canon.Lemmas.WFoam.Unique.StrandsPush
import Canon.Lemmas.WFoam.Eval.Series

/-!
# Values of composites along strands

A series on strands placed on parallel strands is the series inserted in the frame with one slot
on each strand. When a diagram whose value is a series `S` on `n` strands is wired to a diagram
whose value is a series `T` on `k` strands, the strand `j` of `T` being appended to the strand
`f j` of `S`, the value of the composite is `S` times `T` drawn on the strands `f j`.

## Main definitions

* `WFoamB.StrandsPush.StrandShape.frame`, `WFoamB.appendRewire`.

## Main results

* `WFoamB.ArrowSpace.fill_frame`: a slot on each strand is the placing on parallel strands.
* `WFoamB.FoamValue.HasValue.append`, `HasValue.place`, `hasValue_bare`.
-/

namespace WFoamB

open Diagram

namespace StrandsPush

variable {n : ℕ}

/-- Parallel strands with the slot `j` on the strand `j`. -/
def StrandShape.frame (sh : StrandShape n) : Diagram Unit :=
  Diagram.mk sh.ends [] sh.caps
    ((List.finRange n).map fun j => (End.tangle j.1, [Mark.over j.1], sh.top j)) []
    (List.replicate n ())

/-- The frame of parallel strands is a frame. -/
theorem StrandShape.isFrame_frame (sh : StrandShape n) (hv : sh.skeleton.Valid) :
    sh.frame.IsFrame n := by
  refine ⟨?_, List.length_replicate, ?_⟩
  · unfold HasSkeleton
    have h := hv.1
    unfold StrandShape.skeleton at h
    unfold StrandShape.frame
    simpa [strandEnds, skeletonEnds, List.flatMap_map] using h
  · have h : sh.frame.marks = (List.range n).map Mark.over := by
      unfold StrandShape.frame marks words
      simp only [strands_mk, loops_mk, List.map_map, List.append_nil]
      rw [← List.map_coe_finRange_eq_range, List.map_map]
      induction List.finRange n with
      | nil => rfl
      | cons a l ih => simp [ih]
    rw [h]
    refine List.Perm.of_eq (List.filter_eq_self.2 fun x hx => ?_)
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact decide_eq_true fun e => by cases e

/-- A diagram on strands inserted in that frame is the diagram placed on the strands. -/
theorem fillIn_frame (sh : StrandShape n) (D : StrandDiagram n) :
    D.fillIn sh.frame =
      StrandDiagram.place sh.skeleton (fun i : Fin n => End.tangle i.1) D := by
  have hw : (D.fillIn sh.frame).strands =
      (List.finRange n).map fun j =>
        (End.tangle j.1, placedWord (Function.Embedding.refl (Fin n)) D j, sh.top j) := by
    unfold StrandDiagram.fillIn StrandShape.frame Diagram.reword
    simp only [strands_mk, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    have hc : collect (Function.Embedding.refl (Fin n)) j = [j] :=
      collect_apply (f := fun i : Fin n => i) Function.injective_id j
    simp only [Function.comp, placedWord, hc, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, slotWord]
    rw [dif_pos j.2]
    rfl
  have hs := strands_place (sh := sh) (Function.Embedding.refl (Fin n)) D
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext (hw.trans hs.symm) (Prod.ext rfl ?_))))
  exact rfl

end StrandsPush

/-- The rewiring that appends the strand `j` of the last `k` strands to the strand `f j` of the
first `n`. -/
def appendRewire {n k : ℕ} (f : Fin k → Fin n) (q : Fin n) : List (Fin (n + k)) :=
  Fin.castAdd k q :: (collect f q).map (Fin.natAdd n)

theorem appendRewire_eq_comp {n k : ℕ} (f : Fin k → Fin n) :
    appendRewire f = fun q => (mergeRewire n q).flatMap (sumRewire (fun i => [i]) (collect f)) := by
  funext q
  simp only [appendRewire, mergeRewire, sumRewire, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, Fin.addCases_left, Fin.addCases_right, List.map_cons, List.map_nil,
    List.singleton_append]

theorem isRewiring_appendRewire {n k : ℕ} (f : Fin k → Fin n) :
    IsRewiring (appendRewire f) := by
  rw [appendRewire_eq_comp]
  exact (isRewiring_sumRewire (IsRewiring.refl n) (isRewiring_collect f)).comp
    (isRewiring_mergeRewire n)

namespace ArrowAlgebra

variable {K : Type*} [Field K] {n k : ℕ}

/-- Appending strands is the product with the placed element. -/
theorem reword_appendRewire_tensor (f : Fin k → Fin n) (hf : Function.Injective f)
    (x : ArrowAlgebra K n) (y : ArrowAlgebra K k) :
    reword K (appendRewire f) (isRewiring_appendRewire f) (tensor K x y) =
      x * placeHom K f hf y := by
  rw [mul_eq_reword_tensor, placeHom_apply]
  conv_rhs => rw [← reword_id' x, ← reword_tensor (IsRewiring.refl n) (isRewiring_collect f),
    reword_reword']
  exact reword_congr _ (appendRewire_eq_comp f) _

end ArrowAlgebra

namespace ArrowSpace

open StrandsPush

variable (K : Type*) [Field K] (o : Bool) {n : ℕ}

/-- One slot on each of the parallel strands is the placing on them. -/
theorem fill_frame (sh : StrandShape n) (hv : sh.skeleton.Valid) (x : ArrowAlgebra K n) :
    fill K o sh.frame x = placeMap K o sh.skeleton (fun i => End.tangle i.1) hv bare_skeleton
      (skeleton_start (Function.Embedding.refl (Fin n))) x := by
  induction x using ArrowAlgebra.induction_of with
  | h0 => rw [map_zero, map_zero]
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hof c D =>
    rw [map_smul, map_smul, fill_of K o (sh.isFrame_frame hv), fillIn_frame]
    congr 1
    change _ = mk K o (Finsupp.mapDomain _ (MonoidAlgebra.single D (1 : K)).coeff)
    rw [MonoidAlgebra.coeff_single, Finsupp.mapDomain_single]
    rfl

/-- One slot on each of the open parallel strands is the placing on them. -/
theorem fill_frame_parallel (x : ArrowAlgebra K n) :
    fill K o (parallel false n).frame x = strandsPlace K o n false x := by
  induction x using ArrowAlgebra.induction_of with
  | h0 => rw [map_zero, map_zero]
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hof c D =>
    have hv : (parallel false n).skeleton.Valid := by
      rw [skeleton_parallel]
      exact valid_strands false n
    rw [map_smul, map_smul, fill_of K o ((parallel false n).isFrame_frame hv), fillIn_frame,
      skeleton_parallel, strandsPlace_of]

end ArrowSpace

namespace FoamValue

open ArrowSpace ArrowAlgebra

variable {κ γ : Type} {M : Diagram Bool → Diagram Bool → Prop}
  {u : κ → Diagram Bool → Diagram Bool} {G : γ → Diagram Bool} {K : Type*} [Field K] {o : Bool}
  {c : κ → (End ⊕ End ⊕ End) ⊕ Unit}
  {Z : ∀ β : (presentedSig M u G).Kind, (presented M u G).Obj β → ℕ → Raw K o}
  {allowed : κ → Prop} (hZ : IsOpCompatible c allowed Z) {n k : ℕ}

include hZ

/-- The value of a composite in which the strands of the second diagram are appended to strands
of the first. -/
theorem HasValue.append {d d' : Diagram Bool} {F F' F'' : Diagram Unit} (hF : F.IsFrame n)
    (hF' : F'.IsFrame k) (hF'' : F''.IsFrame n) {ins : List (List Bool)} {out : List Bool}
    (W : WiringDiagram ins out) (f : Fin k → Fin n) (hf : Function.Injective f)
    (hW : Diagram.rewire W (Diagram.juxt F F') = F''.regroup (appendRewire f))
    {S : Series K n} {T : Series K k} (h : HasValue Z d (fillSeries K o F S))
    (h' : HasValue Z d' (fillSeries K o F' T)) :
    HasValue Z (properOp (Diagram.rewire W) (properJuxt d d'))
      (fillSeries K o F'' (S * placeSeries K f hf T)) := by
  convert h.rewire_two hZ W h' using 1
  funext m
  simp only [fillSeries, GradedCompletion.component_mul, map_sum, component_placeSeries]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← fill_juxt K o hF hF', ← fill_rewire K o (isFrame_juxt hF hF'), hW,
    fill_regroup K o hF'' (isRewiring_appendRewire f), reword_appendRewire_tensor f hf]

/-- The value of a diagram whose strands are drawn on some of `n` strands. -/
theorem HasValue.place {d : Diagram Bool} {F F'' : Diagram Unit} (hF : F.IsFrame k)
    (hF'' : F''.IsFrame n) {ins : List (List Bool)} {out : List Bool}
    (W : WiringDiagram ins out) (f : Fin k → Fin n) (hf : Function.Injective f)
    (hW : Diagram.rewire W F = F''.regroup (collect f))
    {T : Series K k} (h : HasValue Z d (fillSeries K o F T)) :
    HasValue Z (properOp (Diagram.rewire W) d)
      (fillSeries K o F'' (placeSeries K f hf T)) := by
  convert h.rewire hZ W using 1
  funext m
  simp only [fillSeries, component_placeSeries, placeHom_apply]
  rw [← fill_rewire K o hF, hW, fill_regroup K o hF'' (isRewiring_collect f)]

/-- The value of a wiring diagram without inputs is the unit. -/
theorem hasValue_bare {F : Diagram Unit} (hF : F.IsFrame n) {out : List Bool}
    (W : WiringDiagram [] out)
    (hW : Diagram.rewire W Diagram.empty = (StrandDiagram.empty n).fillIn F) :
    HasValue Z (properOp (Diagram.rewire W) Diagram.empty)
      (fillSeries K o F (1 : Series K n)) := by
  convert hasValue_rewire_empty hZ W using 1
  funext m
  simp only [fillSeries, GradedCompletion.component_one]
  split_ifs with hm
  · have h1 : (1 : ArrowAlgebra K n) = ArrowAlgebra.of K (1 : StrandDiagram n) := by
      rw [ArrowAlgebra.of, ← MonoidAlgebra.one_def, map_one]
    rw [h1, fill_of K o hF, ArrowSpace.rewire_of K o W valid_empty, hW]
    rfl
  · exact map_zero _

end FoamValue

end WFoamB
