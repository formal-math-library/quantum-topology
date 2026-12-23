import Canon.Lemmas.SharedLemmasB.Proofs.RibbonElement
import Canon.Lemmas.Links3.Hopf.BeadDecoration
import Canon.Lemmas.Links3.Proofs.Diagram.BottomTangle
import Canon.Lemmas.Links3.Proofs.QuantumInvariant.DiagramBeads

/-!
# The elements of a ribbon Hopf algebra on the strands of a diagram

`Canon.BeadCalculus.decorate` puts elements of a ribbon Hopf algebra on the numbered strands of a
path of directed slices, `Published3.Links.BeadDecoration.componentProducts` on the strands of a
word of rows of elementary pieces that are followed from given ends. Both put the same elements on a
crossing, on a minimum and on a maximum, and when the word draws the path of slices their products
along the components agree.

## Main definitions

* `Published3.Links.LinkBeads.IsStart`: ends that give one starting point on every component.

## Main results

* `Published3.Links.LinkBeads.map_addCup`: the elements at minima agree.
* `Published3.Links.LinkBeads.addCrossing_eq`: the elements at crossings agree.
* `Published3.Links.LinkBeads.exists_componentProducts_eq`: the decorations of diagrams agree.
-/

noncomputable section

namespace Published3.Links.LinkBeads

open Canon.BeadCalculus Canon.SlicedTangle Canon.SlicedTangle.StrandTrace
open Diagram Diagram.Sliced DirectedStrands
open scoped TensorProduct

universe u₁ u₂

variable {w : List (List Elementary)} {n : ℕ} {κ : Type*} {s : List (Canon.TangleEnd κ)}

/-- The ends `g` of pieces of the word `w` give one starting point on every component of the
diagram: the strands followed from them pass every strand of every piece exactly once. -/
structure IsStart (w : List (List Elementary)) {n : ℕ} (g : Fin n → ℕ × Bool × ℕ) : Prop where
  /-- The starting points are ends of pieces. -/
  isEnd : ∀ i, IsEnd w (g i)
  /-- Every strand of a piece is passed once. -/
  countP_eq_one : ∀ y, IsEnd w y → (List.ofFn fun i => orbit w (g i)).flatten.countP
    (fun x => decide (x = y ∨ x = Sliced.exit w y)) = 1

namespace IsStart

variable {g : Fin n → ℕ × Bool × ℕ} {b t : ℕ}

/-- The strands run through ends of pieces. -/
theorem isEnd_of_mem (hw : IsSliced w b t) (hg : IsStart w g) (i : Fin n) :
    ∀ x ∈ orbit w (g i), IsEnd w x :=
  ((hg.isEnd i).orbit_strand hw).1

/-- No end is met twice. -/
theorem nodup (hw : IsSliced w b t) (hg : IsStart w g) :
    (List.ofFn fun i => orbit w (g i)).flatten.Nodup := by
  refine List.nodup_iff_count_le_one.2 fun y => ?_
  by_cases hy : y ∈ (List.ofFn fun i => orbit w (g i)).flatten
  · have hyE : IsEnd w y := by
      obtain ⟨l, hl, hy⟩ := List.mem_flatten.1 hy
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
      exact hg.isEnd_of_mem hw i y hy
    rw [← hg.countP_eq_one y hyE]
    exact List.countP_mono_left fun x _ hx => by simpa using Or.inl (eq_of_beq hx)
  · rw [List.count_eq_zero_of_not_mem hy]
    exact Nat.zero_le 1

/-- The components do not meet. -/
theorem eq_of_mem (hw : IsSliced w b t) (hg : IsStart w g) {y : ℕ × Bool × ℕ} {i j : Fin n}
    (hi : y ∈ orbit w (g i)) (hj : y ∈ orbit w (g j)) : i = j := by
  by_contra hne
  have h := List.pairwise_ofFn.1 (List.nodup_flatten.1 (hg.nodup hw)).2
  rcases lt_or_gt_of_ne hne with hlt | hlt
  exacts [h hlt hi hj, h hlt hj hi]

/-- Of the two ends of a strand of a piece, exactly one is met. -/
theorem exists_mem_iff (hg : IsStart w g) {y : ℕ × Bool × ℕ} (hy : IsEnd w y) :
    (∃ i, y ∈ orbit w (g i)) ↔ ¬ ∃ i, Sliced.exit w y ∈ orbit w (g i) := by
  have hone := hg.countP_eq_one y hy
  have hmem : ∀ z, (∃ i, z ∈ orbit w (g i)) ↔
      z ∈ (List.ofFn fun i => orbit w (g i)).flatten := fun z => by
    simp only [List.mem_flatten, List.mem_ofFn]
    exact ⟨fun ⟨i, hi⟩ => ⟨_, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hi⟩ => ⟨i, hi⟩⟩
  rw [hmem, hmem]
  refine ⟨fun h₁ h₂ => ?_, fun h => ?_⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h₁
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h₂
    obtain rfl := Hopf.eq_of_countP_eq_one hone hi hj (by simp) (by simp)
    exact hy.exit_ne (Option.some.inj (hj.symm.trans hi))
  · obtain ⟨x, hx, hx'⟩ := List.countP_pos_iff.1 (hone ▸ Nat.one_pos)
    rcases of_decide_eq_true hx' with rfl | rfl
    exacts [hx, absurd hx h]

end IsStart

/-- The product of the letters along a list of ends is that of the beads there. -/
private theorem readFrom_word {k H : Type*} [CommRing k] [Ring H] [Algebra k H] (D : BeadData k H)
    (φ : ℕ × ℕ → H × H) (l : List (ℕ × Bool × ℕ)) :
    readFrom 0 (D.word w φ l) = (((l.flatMap (Hopf.tangleBeadAt w)).reverse).map
      (Hopf.beadValue D.twist D.minBead D.maxBead φ)).prod := by
  rw [readFrom_zero, BeadData.word, AlgHom.toLinearMap_apply, map_list_prod, List.map_map]
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.reverse_cons, List.flatMap_cons, List.reverse_append, List.map_append,
      List.map_append, List.prod_append, List.prod_append, ih]
    congr 1
    simp only [BeadData.lit, Hopf.tangleBeadAt, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, Function.comp_apply]
    rcases pieceAt w x with _ | ⟨p, e, loc⟩
    · simp
    · cases e <;> rcases loc with _ | loc <;>
        simp [BeadData.leg, Hopf.beadValue]

section Pieces

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}
  (hv : Canon.IsRibbonElement R v)

/-- The bead of a minimum, which runs from left to right if its left end points down. -/
theorem readFrom_cupBead (a : Canon.TangleEnd κ) :
    readFrom 0 (cupBead hv a) = extremumBead k R v true (!a.2) := by
  have hv' := SharedLemmasB.isRibbonElement_iff.1 hv
  rw [readFrom_zero, cupBead, extremumBead, Hopf.balancingElement_eq_balancedElement hv']
  cases a.2 <;> simp

/-- The bead of a maximum, which runs from left to right if its left end points up. -/
theorem readFrom_capBead (a : Canon.TangleEnd κ) :
    readFrom 0 (capBead hv a) = extremumBead k R v false a.2 := by
  have hv' := SharedLemmasB.isRibbonElement_iff.1 hv
  rw [readFrom_zero, capBead, extremumBead, hv'.ringInverse_balancingElement,
    Hopf.balancingElement_eq_balancedElement hv']
  cases a.2 <;> simp

/-- **Beads of minima agree.** A minimum adds a strand that carries the element which the universal
invariant puts on it; the other strands keep their elements. -/
theorem map_addCup (l r : List (Canon.TangleEnd κ)) (a : Canon.TangleEnd κ)
    (p : Canon.SlicedTangle.StrandTrace s (l ++ ([] ++ r)))
    (f : Fin p.numPieces → TensorAlgebra k H) :
    PiTensorProduct.map (fun _ => readFrom 0)
        (Canon.BeadCalculus.addCup (cupBead hv) l r a p (PiTensorProduct.tprod k f)) =
      PiTensorProduct.tprod k (Fin.snoc (fun i => readFrom 0 (f i))
        (extremumBead k R v true (!a.2)) : Fin (p.numPieces + 1) → H) := by
  rw [addCup_elementary]
  refine (PiTensorProduct.map_tprod _ _).trans (congrArg _ (funext fun i => ?_))
  induction i using Fin.lastCases with
  | last => simpa using readFrom_cupBead hv a
  | cast i => simp

/-- **Beads of crossings agree.** A crossing puts the first factor of the two-tensor of the
universal invariant on the strand that passes under and the second factor on the strand that passes
over. The strand from the lower left to the upper right passes over if `o` holds. -/
theorem addCrossing_eq (l r : List (Canon.TangleEnd κ)) (a b : Canon.TangleEnd κ) (o : Bool)
    (p : Canon.SlicedTangle.StrandTrace s (l ++ ([a, b] ++ r))) :
    Canon.BeadCalculus.addCrossing (legBead k) (crossingElement hv) l r a b o p =
      if o then
        putLegs k (fun _ => TensorAlgebra.ι k) (p.top (middle l [a, b] r ⟨1, by simp⟩))
          (p.top (middle l [a, b] r ⟨0, by simp⟩)) b.2 a.2 (tangleCrossingBeads k R o b.2 a.2)
      else
        putLegs k (fun _ => TensorAlgebra.ι k) (p.top (middle l [a, b] r ⟨0, by simp⟩))
          (p.top (middle l [a, b] r ⟨1, by simp⟩)) a.2 b.2 (tangleCrossingBeads k R o a.2 b.2) := by
  have key : ∀ {n : ℕ} (i j : Fin n) (upi upj : Bool) (z : H ⊗[k] H),
      putLegs k (legBead k) i j upi upj z = putLegs k (fun _ => TensorAlgebra.ι k) i j upi upj
        (TensorProduct.map (if upi then HopfAlgebra.antipode k else LinearMap.id)
          (if upj then HopfAlgebra.antipode k else LinearMap.id) z) := by
    intro n i j upi upj z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [putLegs, legBead]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  cases o
  · exact (key _ _ _ _ _).trans (by
      rw [if_neg Bool.false_ne_true, tangleCrossingBeads, if_neg Bool.false_ne_true,
        Ring.inverse_of_isUnit hv.isUniversalRMatrix.isUnit]
      rfl)
  · exact key _ _ _ _ _

end Pieces

section Decoration

variable {k : Type u₁} {H : Type u₂} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}

/-- The elements on the components, as a sum over a summand at each crossing. -/
private theorem componentProducts_eq_keySum {b t : ℕ} (hw : IsSliced w b t)
    {g : Fin n → ℕ × Bool × ℕ} (hg : IsStart w g) {ι : Type*} (S : Bool → Finset ι)
    (x y : Bool → ι → H) (hR : R = ∑ e ∈ S true, x true e ⊗ₜ[k] y true e)
    (hRinv : Ring.inverse R = ∑ e ∈ S false, x false e ⊗ₜ[k] y false e) (φ : ℕ × ℕ → H × H) :
    BeadDecoration.componentProducts k R v w g = keySum S x y (wordPieces 0 w)
      (fun φ' => PiTensorProduct.tprod k fun i =>
        (((orbit w (g i)).flatMap (Hopf.tangleBeadAt w)).reverse.map
          (Hopf.beadValue (HopfAlgebra.antipode k) (Hopf.balancingElement k R v)
            (Ring.inverse (Hopf.balancingElement k R v)) φ')).prod) φ := by
  refine Hopf.beadProduct_eq_keySum R _ _ S x y hR hRinv _ (nodup_key_wordPieces w 0)
    (fun P hP hk second => ?_) (fun i c s' inv anti h => ?_) φ
  · exact BeadDecoration.countP_isLeg_eq_one (hg.isEnd_of_mem hw) hg.countP_eq_one
      (mem_of_mem_wordPieces hP) hk second
  · obtain ⟨j, s₁, s₂, e, hrow, he, rfl, rfl⟩ :=
      BeadDecoration.exists_row_of_mem_beadSlots (hg.isEnd_of_mem hw) h
    refine ⟨⟨j, s₁, e, s₂⟩, by simpa using mem_wordPieces_of_getElem? (j := 0) hrow, rfl, ?_⟩
    cases e <;> simp [Elementary.isCross] at he <;> simp [BeadDecoration.isNeg, hrow]

end Decoration

/-- The decorations agree, for a word with given directions that draws the diagram. The strands
followed from the starting points enter the pieces where the directions do. -/
theorem exists_componentProducts_eq_of_oriented {dir : ℕ × ℕ → Canon.TangleEnd Unit}
    (hw : IsSliced w s.length 0) (ho : ∀ P ∈ wordPieces 0 w, P.Oriented dir)
    (hb : (linePoints w.length s.length).map dir = s.map (Prod.map (fun _ => ()) id))
    (d : Canon.SlicedTangle κ (NoCoupon κ) s [])
    (hd : toSlices dir (wordPieces 0 w) = d.slices.map (Slice.colourStrands fun _ => ())) :
    ∃ g : Fin d.strandTrace.numPieces → ℕ × Bool × ℕ, IsStart w g ∧
      (∀ x ∈ (wordPieces 0 w).flatMap (entrances dir), ∃ i, x ∈ orbit w (g i)) ∧
      ∀ {k : Type u₁} {H : Type u₂} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}
        (hv : Canon.IsRibbonElement R v),
        PiTensorProduct.map (fun _ => readFrom 0)
          (decorate (legBead k) (crossingElement hv) (cupBead hv) (capBead hv) d) =
        BeadDecoration.componentProducts k R v w g := by
  obtain ⟨g, hperm, hmem, hf⟩ := DiagramBeads.exists_walks.{u₁, u₂, u₂} hw ho hb hd
  have hg : IsStart w g := by
    refine ⟨fun i => DiagramBeads.isEnd_of_mem_entrances (dir := dir)
      (hperm.mem_iff.1 (List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, hmem i⟩)),
      fun y hy => ?_⟩
    rw [hperm.countP_eq]
    exact countP_flatMap_entrances dir hy
  refine ⟨g, hg, fun x hx => ?_, fun {k H} _ _ _ {R v} hv => ?_⟩
  · obtain ⟨l, hl, hx⟩ := List.mem_flatten.1 (hperm.mem_iff.2 hx)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
    exact ⟨i, hx⟩
  obtain ⟨S₁, hS₁⟩ := TensorProduct.exists_finset R
  obtain ⟨S₂, hS₂⟩ := TensorProduct.exists_finset (Ring.inverse R)
  let S : Bool → Finset (H × H) := fun o => if o then S₁ else S₂
  have hcr : ∀ o, crossingElement hv o = ∑ e ∈ S o, e.1 ⊗ₜ[k] e.2 := fun o => by
    cases o
    · exact (Ring.inverse_of_isUnit hv.isUniversalRMatrix.isUnit).symm.trans hS₂
    · exact hS₁
  rw [componentProducts_eq_keySum hw hg S (fun _ e => e.1) (fun _ e => e.2) hS₁ hS₂ fun _ => (0, 0),
    show decorate (legBead k) (crossingElement hv) (cupBead hv) (capBead hv) d = _ from
      hf (BeadData.ofRibbon hv) (crossingElement hv) S (fun _ e => e.1) (fun _ e => e.2) hcr
        fun _ => (0, 0)]
  refine (map_keySum S _ _ (PiTensorProduct.map fun _ => readFrom 0).toAddMonoidHom _ _ _).trans ?_
  refine congrArg (keySum S _ _ _ · _) (funext fun φ => ?_)
  refine (PiTensorProduct.map_tprod _ _).trans (congrArg _ (funext fun i => ?_))
  have hv' := SharedLemmasB.isRibbonElement_iff.1 hv
  rw [readFrom_word, hv'.ringInverse_balancingElement, Hopf.balancingElement_eq_balancedElement hv']
  rfl

/-- **Decorations agree.** If the word `w` draws a sliced diagram without end points on its upper
line, then there is one starting point on each component, such that for every ribbon Hopf algebra
the products of the elements that the two decorations put on the components agree. -/
theorem exists_componentProducts_eq (d : Canon.SlicedTangle κ (NoCoupon κ) s [])
    (hw : Draws w (d.colourStrands fun _ => ())) :
    ∃ g : Fin d.strandTrace.numPieces → ℕ × Bool × ℕ, IsStart w g ∧
      ∀ {k : Type u₁} {H : Type u₂} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}
        (hv : Canon.IsRibbonElement R v),
        PiTensorProduct.map (fun _ => readFrom 0)
          (decorate (legBead k) (crossingElement hv) (cupBead hv) (capBead hv) d) =
        BeadDecoration.componentProducts k R v w g := by
  obtain ⟨hsl, dir, ho, hb, hd⟩ := hw
  rw [List.length_map] at hsl hb
  obtain ⟨g, hg, -, hf⟩ := exists_componentProducts_eq_of_oriented.{u₁, u₂} hsl ho hb d hd
  exact ⟨g, hg, hf⟩

end Published3.Links.LinkBeads

end
