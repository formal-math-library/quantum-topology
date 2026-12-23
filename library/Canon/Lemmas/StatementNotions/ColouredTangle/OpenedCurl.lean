/-
A curl with boxes as the partial trace of a crossing with boxes.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.BaseMoves
import Canon.Lemmas.FurtherTheory.ColouredLink.SlideThrough
import Canon.Lemmas.StatementNotions.ColouredTangle.TraceClasses

/-!
# Opened curls

The cable of a curl, with a box on each of its three arcs, is cut open along the arc of the curl.
What is left is a crossing of two cables with one box below it and two above it, drawn in four
layers, and joining the ends of the second cable gives the curl back.

## Main definitions

* `StatementNotions.ColouredTangle.openKink`: the crossing of a curl with its boxes.
* `StatementNotions.ColouredTangle.openComplex`: the complex of its cable.

## Main results

* `StatementNotions.ColouredTangle.mk_layers`: the cable of a diagram drawn in layers.
* `StatementNotions.ColouredTangle.mk_kink`: the curl is the trace of the opened curl.
-/

open BarNatan BarNatan.ArcDiagram CategoryTheory FurtherTheory.ColouredLink OrientedTangleDiagram

noncomputable section

namespace StatementNotions

namespace ColouredTangle

attribute [local instance] additive_mapMat

section Layers

variable {R : Type} [CommRing R] {s : List Bool} (T : OrientedTangleDiagram s) {r m N : ℕ}

/-- **The cable of a diagram drawn in layers** is the product of its layers.  The diagram has the
crossings and the boxes of `T`, but it may join them in another way. -/
theorem mk_layers (hN : N = m * r) {C : BddTangleComplex R m} (hL : LetterMoves R N)
    (hC : C.IsProjectorLike) {L : ℕ} (l : Fin (L + 1) → T.PlanLayer r)
    (hl : Function.Bijective fun i => T.layerHole (l i))
    {G : ArcDiagram (Fin T.numCrossings ⊕ₗ T.ArcBox) (cutSizes (fun _ => 4) fun _ => 1) (r + r)}
    (hG : (T.tanglePlan l hl).Draws G) (hloops : G.loops = 0) (hk : (r + r) * m = N + N)
    (hD : ((G.cable m (T.colouredSizes_eq m)).castOuter hk).IsDrawable) :
    StackClass.mk (⟨((G.cable m (T.colouredSizes_eq m)).castOuter hk).aboveComplexOp hD
        (Or.inl rfl) (T.colouredSlots R m C.1) (T.boundedAbove_colouredSlots R m C.1 C.2),
      boundedAbove_aboveComplexOp _ _ _ _⟩ : BddTangleComplex R N) =
      (List.ofFn fun i => T.layerClass hN C hL (l i)).prod := by
  have hKK' : ∀ i, HEq (T.layerContent R C (l i))
      (T.colouredSlots R m C.1 ((T.tanglePlan l hl).hole i)) := fun i => by
    show HEq (T.layerContent R C (l i)) (T.colouredSlots R m C.1 (T.layerHole (l i)))
    generalize l i = x
    rcases x with c | x
    · exact (heq_of_eq (gridBrackets_eq_cast R m _)).trans (rec_heq_self (four_mul_eq_add m) _)
    · exact HEq.rfl
  obtain ⟨e⟩ := (T.tanglePlan l hl).nonempty_iso_tower (T.colouredSizes_eq m) hN hk
    (fun i => T.layerSize_eq m (l i)) (fun i => T.layerDiagram hN (l i))
    (fun i => T.fits_layerDiagram hN (l i)) hG hloops
    (fun i => T.isDrawable_layerDiagram hN (l i)) hD
    (T.colouredSlots R m C.1) (T.boundedAbove_colouredSlots R m C.1 C.2)
    (fun i => T.layerContent R C (l i)) (fun i => T.boundedAbove_layerContent R C (l i)) hKK'
    L.succ_pos (isDrawable_towerArcs L)
  rw [← congrArg List.prod (congrArg List.ofFn (funext fun i => T.mk_layerSlot hN C hL hC (l i))),
    ← mk_tower L fun i => T.layerSlot R hN C (l i)]
  exact StackClass.mk_eq_mk.2 ⟨HomotopyEquiv.ofIso e⟩

end Layers

section Opened

variable (b a : Bool)

/-- The marked points of a curl as those of the disk of its crossing, the arc of the curl being
given by its end at the outer point `2`. -/
def openEnd : ArcEnd (Fin 1) (fun _ => 4) 2 → ArcEnd (Fin 1) (fun _ => 4) 4
  | Sum.inl q => Sum.inl (if q = 0 then 0 else 3)
  | Sum.inr ⟨i, p⟩ => if p = 1 then Sum.inl 2 else Sum.inr ⟨i, p⟩

/-- The arcs of the disk that carry the boxes of the curl. -/
def openArc (j : (kink b a).ArcBox) : Option (Fin 1 → ArcEnd (Fin 1) (fun _ => 4) 4) :=
  ((kink b a).boxArc j).map fun f p => openEnd (f p)

/-- They are parallel, as each band is one arc. -/
theorem isParallel_openArc : IsParallel (radial 4) (openArc b a) where
  isCut := by
    unfold IsCut
    constructor <;> cases b <;> cases a <;> decide +kernel
  next p p' _ h := absurd h (by omega)
  side_ne p p' _ h := absurd h (by omega)

/-- **The opened curl**: the disk of the crossing with the boxes of the curl. -/
def openKink : ArcDiagram (Fin 1 ⊕ₗ (kink b a).ArcBox) (cutSizes (fun _ => 4) fun _ => 1) 4 :=
  cutBands (radial 4) (openArc b a) (isParallel_openArc b a).isCut

/-- The layers of the opened curl, from the top. -/
def kinkLayers : Fin 4 → (kink b a).PlanLayer 2 :=
  ![Sum.inr (Sum.inr ⟨(0 : Fin 1), (3 : Fin 4)⟩, 0),
    Sum.inr (Sum.inr ⟨(0 : Fin 1), (2 : Fin 4)⟩, 1), Sum.inl ((0 : Fin 1), 0),
    Sum.inr (Sum.inl (0 : Fin 2), 0)]

/-- Every hole has one layer. -/
theorem bijective_kinkLayers :
    Function.Bijective fun i => (kink b a).layerHole (kinkLayers b a i) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩ <;>
    (cases b <;> cases a <;> decide +kernel)

set_option synthInstance.maxSize 4096 in
/-- The layers draw the opened curl. -/
theorem draws_openKink :
    ((kink b a).tanglePlan (kinkLayers b a) (bijective_kinkLayers b a)).Draws (openKink b a) := by
  constructor <;> (cases b <;> cases a <;> decide +kernel)

/-- The curl with its boxes. -/
abbrev boxedKink :
    ArcDiagram (Fin 1 ⊕ₗ (kink b a).ArcBox) (cutSizes (fun _ => 4) fun _ => 1) 2 :=
  cutBands (kink b a).arcs (kink b a).boxArc (kink b a).isParallel_boxArc.isCut

/-- The arcs of a curl. -/
def kinkArcs : ArcDiagram (Fin 1) (fun _ => 4) 2 := (TangleDiagram.kink true).arcs

/-- The holes when a diagram is put into the only hole of another. -/
def onlySlots (κ : Type) : {i : Fin 1 // i ≠ 0} ⊕ κ ≃ κ :=
  haveI : IsEmpty {i : Fin 1 // i ≠ 0} := ⟨fun i => i.2 (Subsingleton.elim i.1 0)⟩
  Equiv.emptySum _ κ

/-- Their sizes. -/
theorem onlySlots_sizes {κ : Type} (ls : κ → ℕ) :
    ∀ x, Sum.elim (fun _ : {i : Fin 1 // i ≠ 0} => 4) ls x = ls (onlySlots κ x)
  | Sum.inl i => absurd (Subsingleton.elim i.1 0) i.2
  | Sum.inr _ => rfl

/-- Where the outer arcs of the opened curl end. -/
def openPin (p : Fin 4) :
    Σ j : Fin 1 ⊕ₗ (kink b a).ArcBox, Fin (cutSizes (fun _ => 4) (fun _ => 1) j) :=
  match (openKink b a).pair (Sum.inl p) with
  | Sum.inl _ => ⟨toLex (Sum.inl 0), (0 : Fin 4)⟩
  | Sum.inr y => y

set_option synthInstance.maxSize 4096 in
/-- They end in the hole or in the boxes. -/
theorem openKink_pair_outer :
    ∀ p, (openKink b a).pair (Sum.inl p) = Sum.inr (openPin b a p) := by
  cases b <;> cases a <;> decide +kernel

set_option synthInstance.maxSize 4096 in
/-- The opened curl in the hole of the curl: the arcs to the outside. -/
theorem boxedKink_pair_refinedEnd : ∀ x, (boxedKink b a).pair
      (refinedEnd (i₀ := (0 : Fin 1)) (onlySlots _) (onlySlots_sizes _) (openPin b a) x) =
    refinedEnd (i₀ := (0 : Fin 1)) (onlySlots _) (onlySlots_sizes _) (openPin b a)
      (kinkArcs.pair x) := by
  cases b <;> cases a <;> decide +kernel

set_option synthInstance.maxSize 4096 in
/-- The opened curl in the hole of the curl: the arcs inside. -/
theorem boxedKink_pair_newEnd : ∀ y y', (openKink b a).pair (Sum.inr y) = Sum.inr y' →
    (boxedKink b a).pair
        (newEnd (i₀ := (0 : Fin 1)) (ks := fun _ => 4) (onlySlots _) (onlySlots_sizes _) y) =
      newEnd (i₀ := (0 : Fin 1)) (ks := fun _ => 4) (onlySlots _) (onlySlots_sizes _) y' := by
  cases b <;> cases a <;> decide +kernel

end Opened

section Trace

variable (m : ℕ)

/-- The cable of the arcs of a curl. -/
abbrev kinkCable : ArcDiagram (Fin 1) (traceSizes m m m) (2 * m) :=
  kinkArcs.cable m fun _ => (four_mul_eq_add m).symm

/-- A point of this cable between the edges of a square. -/
def kinkEnd (y : ArcEnd (Fin 1) (fun _ => 4) 2) (t : Fin m) :
    ArcEnd (Fin 1) (traceSizes m m m) (m + m) :=
  Sum.map (Fin.cast (two_mul m)) _root_.id
    (cableEnd m (fun _ => (four_mul_eq_add m).symm) (y, t))

/-- The place of an outer point. -/
theorem traceKey_kinkEnd_inl (q : Fin 2) (t : Fin m) :
    traceKey m m m (kinkEnd m (Sum.inl q) t) = (0, (t.rev : ℕ) + m * q) := rfl

/-- The place of a point of the hole. -/
theorem traceKey_kinkEnd_inr (p : Σ _ : Fin 1, Fin 4) (t : Fin m) :
    traceKey m m m (kinkEnd m (Sum.inr p) t) = (1, (t : ℕ) + m * p.2) := rfl

/-- **The cable of the arcs of a curl** joins the ends of the second of two cables. -/
theorem castOuter_kinkCable : (kinkCable m).castOuter (two_mul m) = traceArcs m m m := by
  refine ArcDiagram.ext (fun x => ?_) ((castOuter_loops _ _).trans (Nat.mul_zero m))
  obtain ⟨y, t, rfl⟩ : ∃ y t, x = kinkEnd m y t := by
    obtain ⟨⟨y, t⟩, h⟩ := (cableEnd m (k := 2) (ks := fun _ : Fin 1 => 4)
      (ks' := traceSizes m m m) fun _ => (four_mul_eq_add m).symm).surjective
        (Sum.map (Fin.cast (two_mul m).symm) _root_.id x)
    exact ⟨y, t, by rw [kinkEnd, h]; rcases x with q | p <;> rfl⟩
  have h : ((kinkCable m).castOuter (two_mul m)).pair (kinkEnd m y t) =
      kinkEnd m (kinkArcs.pair y) t.rev := by
    rw [kinkEnd, castOuter_pair, cable_pair_cableEnd]
    rfl
  have key : ∀ {z i p i' p'}, kinkArcs.pair y = z →
      traceKey m m m (kinkEnd m z t.rev) = (i', p') →
      traceKey m m m (kinkEnd m y t) = (i, p) →
      ((i', p') = if i = 0 then if p < m then (1, p) else (1, p + 2 * m)
        else if p < m then (0, p) else if p < m + 2 * m then (1, 2 * m + 2 * m - 1 - p)
        else (0, p - 2 * m)) →
      traceKey m m m (kinkEnd m (kinkArcs.pair y) t.rev) =
        traceKey m m m (tracePair m m m (kinkEnd m y t)) := fun hz h' h e => by
    rw [hz, h', traceKey_tracePair, h]
    exact e
  refine traceKey_injective m m m (h.symm ▸ ?_)
  have ht := t.isLt
  rcases y with q | ⟨i, p⟩
  · fin_cases q
    · refine key (z := Sum.inr ⟨0, 0⟩) rfl (traceKey_kinkEnd_inr ..) (traceKey_kinkEnd_inl ..) ?_
      rw [if_pos rfl, if_pos (by simp; omega)]
      simp
    · refine key (z := Sum.inr ⟨0, 3⟩) rfl (traceKey_kinkEnd_inr ..) (traceKey_kinkEnd_inl ..) ?_
      rw [if_pos rfl, if_neg (by simp)]
      simp
      omega
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    fin_cases p
    · refine key (z := Sum.inl 0) rfl (traceKey_kinkEnd_inl ..) (traceKey_kinkEnd_inr ..) ?_
      rw [if_neg one_ne_zero, if_pos (by simp)]
      simp
    · refine key (z := Sum.inr ⟨0, 2⟩) rfl (traceKey_kinkEnd_inr ..) (traceKey_kinkEnd_inr ..) ?_
      rw [if_neg one_ne_zero, if_neg (by simp), if_pos (by simp; omega)]
      simp
      omega
    · refine key (z := Sum.inr ⟨0, 1⟩) rfl (traceKey_kinkEnd_inr ..) (traceKey_kinkEnd_inr ..) ?_
      rw [if_neg one_ne_zero, if_neg (by simp; omega), if_pos (by simp; omega)]
      simp
      omega
    · refine key (z := Sum.inl 1) rfl (traceKey_kinkEnd_inl ..) (traceKey_kinkEnd_inr ..) ?_
      rw [if_neg one_ne_zero, if_neg (by simp; omega), if_neg (by simp; omega)]
      simp
      omega

end Trace

section Complex

variable {R : Type} [CommRing R] {m : ℕ} (b a : Bool) (C : BddTangleComplex R m)

/-- The cable of the opened curl. -/
def openCable (m : ℕ) (b a : Bool) : ArcDiagram (Fin 1 ⊕ₗ (kink b a).ArcBox)
    ((kink b a).colouredSizes m) ((m + m) + (m + m)) :=
  ((openKink b a).cable m ((kink b a).colouredSizes_eq m)).castOuter (four_mul_eq_add m)

/-- It can be drawn. -/
theorem isDrawable_openCable (m : ℕ) (b a : Bool) : (openCable m b a).IsDrawable :=
  (isDrawable_cable _
    (isDrawable_cutBands (isParallel_openArc b a) (isDrawable_radial 4))).castOuter _

/-- **The complex of the opened curl** with `C` in the boxes. -/
def openComplex : BddTangleComplex R (m + m) :=
  ⟨(openCable m b a).aboveComplexOp (isDrawable_openCable m b a) (Or.inl rfl)
    ((kink b a).colouredSlots R m C.1) ((kink b a).boundedAbove_colouredSlots R m C.1 C.2),
    boundedAbove_aboveComplexOp _ _ _ _⟩

/-- The arcs of the curl with the complex of the opened curl in their hole. -/
theorem nonempty_boxedBracket_kink : Nonempty (HomotopyEquiv ((kink b a).boxedBracket R m C.1 C.2)
    ((kinkCable m).aboveComplexOp (isDrawable_cable _ (kink b a).isRegions.1) (Or.inl rfl)
      (fun _ => (openComplex b a C).1) fun _ => (openComplex b a C).2)) := by
  have hB : ∀ {k : ℕ} (h : 4 * m = k) (D : ArcDiagram (Fin 1 ⊕ₗ (kink b a).ArcBox)
      ((kink b a).colouredSizes m) (4 * m)), HEq (D.castOuter h) D := by
    rintro _ rfl D
    rfl
  exact nonempty_homotopyEquiv_refineCable (R := R) (m := m) (ks := fun _ => 4) (i₀ := (0 : Fin 1))
    (fun _ => (four_mul_eq_add m).symm) ((kink b a).colouredSizes_eq m)
    ((kink b a).colouredSizes_eq m) (onlySlots _) (onlySlots_sizes _) kinkArcs
    (isDrawable_cable _ (kink b a).isRegions.1) (openKink b a) (openCable m b a)
    (hB (four_mul_eq_add m) _) (isDrawable_openCable m b a) (openPin b a)
    (openKink_pair_outer b a) (boxedKink b a) ((kink b a).isDrawable_colouredArcs m)
    (boxedKink_pair_refinedEnd b a) (boxedKink_pair_newEnd b a) rfl (Or.inl rfl)
    (fun _ => (openComplex b a C).1) (fun _ => (openComplex b a C).2)
    ((kink b a).colouredSlots R m C.1) ((kink b a).boundedAbove_colouredSlots R m C.1 C.2)
    ((kink b a).colouredSlots R m C.1) ((kink b a).boundedAbove_colouredSlots R m C.1 C.2)
    (fun i => absurd (Subsingleton.elim i.1 0) i.2) (fun _ => HEq.rfl) ⟨HomotopyEquiv.refl _⟩

/-- **A curl is the trace of the opened curl.** -/
theorem mk_kink (h : 2 * m = m + m) :
    StackClass.mk (⟨h ▸ (kink b a).boxedBracket R m C.1 C.2,
      boundedAbove_rec h (boundedAbove_boxedBracket _ C)⟩ : BddTangleComplex R m) =
      partialTrace m (StackClass.mk (openComplex b a C)) := by
  obtain ⟨e⟩ := (nonempty_homotopyEquiv_rec h).2 (nonempty_boxedBracket_kink b a C)
  have : (Functor.pi' (fun _ : Fin 1 => 𝟭 (ShiftedDotted R ((m + m) + (m + m)))) ⋙
      (traceArcs m m m).shiftedDotOp (isDrawable_traceArcs m m m)).Additive :=
    traceFunctor_additive m m m R
  obtain ⟨f⟩ := nonempty_boundedAboveOperation_unique
    (isSlotAdditive_shiftedDotOp R _ (isDrawable_traceArcs m m m)) (Or.inl rfl)
    (openComplex b a C).1 (openComplex b a C).2
  exact StackClass.mk_eq_mk.2 ⟨e.trans (HomotopyEquiv.ofIso (eqToIso (eq_of_heq
    ((rec_heq_self h _).trans (boundedAboveOperation_castOuter_heq h _ _
      (isDrawable_traceArcs m m m) (castOuter_kinkCable m).symm _ _))) ≪≫ f))⟩

end Complex

end ColouredTangle

end StatementNotions

end
