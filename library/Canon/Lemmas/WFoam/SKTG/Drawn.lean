import Canon.Lemmas.WFoam.SKTG.AssociatorChords
import Canon.Lemmas.WFoam.SKTG.BalloonZigzag
import Canon.Lemmas.WFoam.SKTG.ChordFill
import Canon.Lemmas.WFoam.SKTG.Uniqueness

/-!
# Values of an expansion drawn in frames

The values of a homomorphic expansion on a knotted graph are drawn in a frame with a series when
they are classes of diagrams in its slots with that series under `α`. Insertion and unzip take
the series to their side by side union and to their cabling, two frames for one graph give one
foam series, and the term of degree `k` of a graph with `k` double points is its symbol.

## Main definitions

* `WFoamB.SKTG.IsDrawn`.

## Main results

* `WFoamB.SKTG.IsDrawn.insert`, `WFoamB.SKTG.IsDrawn.unzip`, `WFoamB.SKTG.IsDrawn.fillSeries_eq`.
* `WFoamB.SKTG.isDrawn_associatorDiagram`, `WFoamB.SKTG.extend_resolution`.
-/

namespace WFoamB

open Diagram StrandDiagram
open IsFoamOf (toFoam)
open GradedCompletion (component)

namespace SKTG

variable {K : Type*} [Field K]

/-- The values of `Z` on the graph of the diagram `d` are drawn in `F` with the series `X`. -/
def IsDrawn {n : ℕ} (Z : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m)
    (d : Diagram Bool) (F : Diagram Unit) (X : ArrowAlgebra.Series K n) : Prop :=
  ∀ (α : sKTGSig.Kind) (x : sKTG.Obj α), x.1 = Quot.mk _ d →
    ChordSpace.HasSeries (fun m => (Z α x m).1) F X

variable {Z : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m} {n p q : ℕ}
  {a b c : Diagram Bool} {F F₁ F₂ : Diagram Unit}

/-- The same graph given by another diagram. -/
theorem IsDrawn.congr {X : ArrowAlgebra.Series K n} (h : IsDrawn Z a F X)
    (e : (Quot.mk _ a : Class) = Quot.mk _ b) : IsDrawn Z b F X :=
  fun α x hx => h α x (hx.trans e.symm)

/-- The values on two objects of one graph. -/
theorem coe_apply_eq {α β : sKTGSig.Kind} (x : sKTG.Obj α) (y : sKTG.Obj β) (h : x.1 = y.1)
    (m : ℕ) : (Z α x m).1 = (Z β y m).1 := by
  obtain rfl : α = β := Subtype.ext (x.2.2.symm.trans ((congrArg _ h).trans y.2.2))
  rw [Subtype.ext h]

/-- **Insertion.** -/
theorem IsDrawn.insert {X : ArrowAlgebra.Series K p} {Y : ArrowAlgebra.Series K q}
    (hZ : IsHomomorphicExpansionU K Z) (hX : IsDrawn Z a F₁ X) (hY : IsDrawn Z b F₂ Y) (ε : End)
    (ha : IsDiagram a) (hb : IsDiagram b)
    (hf : Fits (Sum.inl (Sum.inl ε)) (a.skeleton : Diagram Unit) (b.skeleton : Diagram Unit))
    (hc : glue (Sum.inl (Sum.inl ε)) a b = c) (h₁ : ChordSpace.IsChordFrame F₁ p)
    (h₂ : ChordSpace.IsChordFrame F₂ q) (hε : (F₁.strandAt ε).isSome) (hi : Insertable F₂)
    (hF : SKTG.insert ε F₁ F₂ = F) :
    IsDrawn Z c F (ArrowAlgebra.tensorSeries X Y) := by
  intro α y hy
  subst hF
  let i : Sym₂ := ⟨(Sum.inl (Sum.inl ε), (ofDiagram a ha).1, (ofDiagram b hb).1),
    applies_ofDiagram ha hb hf⟩
  let x : sKTG.Obj (sKTGSig.cod (Sum.inr i)) := sKTG.op (Sum.inr i)
    (fun l => match l with | ⟨0, _⟩ => (ofDiagram a ha).2 | ⟨1, _⟩ => (ofDiagram b hb).2)
  have e : x.1 = y.1 := ((Class.binary_mk _ ha hb).trans
    (congrArg (Quot.mk _) hc)).trans hy.symm
  have h := (hX _ (ofDiagram a ha).2 rfl).insert
    (hY _ (ofDiagram b hb).2 rfl) h₁ h₂ ε hε hi
  intro d
  obtain ⟨w, hw, hw'⟩ := h d
  exact ⟨w, ((coe_apply_eq x y e d).symm.trans ((hZ.intertwines d).binary i _)).trans hw, hw'⟩

/-- **Unzip.** -/
theorem IsDrawn.unzip [CharZero K] {X : ArrowAlgebra.Series K n}
    (hZ : IsHomomorphicExpansionU K Z) (hX : IsDrawn Z a F X) (ha : IsDiagram a) {v v' : ℕ}
    (hc : gaussUnary (Sum.inr (End.leg v 0)) a = c)
    (h₁ : ChordSpace.IsChordFrame F n) {w : List Mark}
    (hs : F.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0))
    (hu : Unzippable v v' F) {m : ℕ} {f : Fin m → Fin n} (c₀ c₁ : Fin n → Fin m)
    (hfib : ∀ i j, f j = i ↔ j = c₀ i ∨ j = c₁ i)
    (hne : ∀ i : Fin n, Mark.over i.1 ∈ w → c₀ i ≠ c₁ i)
    (heq : ∀ i : Fin n, Mark.over i.1 ∉ w → c₀ i = c₁ i) {G : Diagram Unit}
    (hG : unzipWith v v' (w.flatMap (renameSlots c₀)) (w.flatMap (renameSlots c₁))
      (F.reword (fun u => u.flatMap (renameSlots c₀)) (List.replicate m ())) = G) :
    IsDrawn Z c G (ArrowAlgebra.cableSeries K f X) := by
  intro α y hy
  subst hG
  let i : Op₁ × Kind := (Sum.inr (End.leg v 0), (ofDiagram a ha).1)
  let x : sKTG.Obj (sKTGSig.cod (Sum.inl i)) :=
    sKTG.op (Sum.inl i) (fun l => match l with | ⟨0, _⟩ => (ofDiagram a ha).2)
  have e : x.1 = Quot.mk _ c := congrArg (Quot.mk _) hc
  have h := (hX _ (ofDiagram a ha).2 rfl).unzip h₁ hs hu c₀ c₁
    hfib hne heq
  intro d
  obtain ⟨w', hw, hw'⟩ := h d
  exact ⟨w', ((coe_apply_eq x y (e.trans hy.symm) d).symm.trans
    ((hZ.intertwines d).unary i _)).trans
    hw, hw'⟩

/-- **Two frames for one graph** give one series of foam classes. -/
theorem IsDrawn.fillSeries_eq {X : ArrowAlgebra.Series K p} {Y : ArrowAlgebra.Series K q}
    (hX : IsDrawn Z a F₁ X) (hY : IsDrawn Z a F₂ Y) (ha : IsDiagram a)
    (h₁ : ChordSpace.IsChordFrame F₁ p) (h₁' : (toFoam F₁).IsFrame p)
    (h₂ : ChordSpace.IsChordFrame F₂ q) (h₂' : (toFoam F₂).IsFrame q) :
    ArrowSpace.fillSeries K true (toFoam F₁) X = ArrowSpace.fillSeries K true (toFoam F₂) Y := by
  funext d
  obtain ⟨c, hc⟩ := Submodule.mkQ_surjective (ChordRel K) (Z _ (ofDiagram a ha).2 d).1
  rw [← (hX _ _ rfl).mk_alphaLin h₁ h₁' hc,
    ← (hY _ _ rfl).mk_alphaLin h₂ h₂' hc]

/-- The image under `α` of a class drawn in a frame. -/
theorem mk_alphaLin_fillChord (h₁ : ChordSpace.IsChordFrame F n) (h₁' : (toFoam F).IsFrame n)
    {c : ChordRel.Diag →₀ K} {d : ℕ} {x : StrandDiagram n →₀ K}
    (hx : ChordSpace.sumDirs K x ∈ ArrowAlgebra.degreePart K n d)
    (hc : ChordSpace.mk K c = ChordSpace.fillChord K F x) :
    ArrowSpace.mk K true (IsCompatible.alphaLin K c) =
      ArrowSpace.fill K true (toFoam F) (ChordSpace.sumDirs K x) := by
  let X : ArrowAlgebra.Series K n := GradedCompletion.mk _ fun e =>
    if h : e = d then ⟨ChordSpace.sumDirs K x, h ▸ hx⟩ else 0
  have hX : ChordSpace.HasSeries (fun e => if e = d then ChordSpace.fillChord K F x else 0) F X :=
    fun e => by
      by_cases h : e = d
      · exact ⟨x, by simp [h], by rw [GradedCompletion.component_mk, dif_pos h]⟩
      · exact ⟨0, by simp [h], by rw [GradedCompletion.component_mk, dif_neg h, map_zero]; rfl⟩
  rw [hX.mk_alphaLin h₁ h₁' (hc.trans (if_pos rfl).symm), ArrowSpace.fillSeries,
    GradedCompletion.component_mk, dif_pos rfl]

/-- The term of a series drawn in a frame, from the value in that degree. -/
theorem IsDrawn.fill_component {X : ArrowAlgebra.Series K n} (hX : IsDrawn Z a F X)
    (h₁ : ChordSpace.IsChordFrame F n) (h₁' : (toFoam F).IsFrame n) {α : sKTGSig.Kind}
    {y : sKTG.Obj α} (hy : y.1 = Quot.mk _ a) {d : ℕ} {x : StrandDiagram n →₀ K}
    (hx : ChordSpace.sumDirs K x ∈ ArrowAlgebra.degreePart K n d)
    (h : (Z α y d).1 = ChordSpace.fillChord K F x) :
    ArrowSpace.fill K true (toFoam F) (component (ArrowAlgebra.degreePart K n) d X) =
      ArrowSpace.fill K true (toFoam F) (ChordSpace.sumDirs K x) := by
  obtain ⟨c, hc⟩ := Submodule.mkQ_surjective (ChordRel K) (Z α y d).1
  rw [← mk_alphaLin_fillChord h₁ h₁' hx (hc.trans h), (hX α y hy).mk_alphaLin h₁ h₁' hc]
  rfl

open IsHomomorphicExpansionU in
/-- **The symbol**: the resolution of a diagram with `k` double points has its chord diagram as
term of degree `k`. -/
theorem extend_resolution (hZ : IsHomomorphicExpansionU K Z) {k : ℕ} {α : sKTGSig.Kind}
    (g : Singular k α.1) :
    (sKTG.extend K Z α (resolution K k α.1 g) k).1 = ChordSpace.of K (chords g.1.1 g.1.2) := by
  obtain ⟨⟨π, hs, -, hπ⟩, -⟩ := hZ
  obtain ⟨hg, hp⟩ := hs k α g
  exact congrArg Subtype.val ((hπ k α ⟨_, hg⟩).2 _ hp)

/-- The right associator of chords, with a slot on each middle edge. -/
def wordFrame : Diagram Unit :=
  Diagram.mk 2 [false, false, true, true] 0
    [(End.tangle 0, [], End.leg 0 0), (End.leg 0 2, [], End.leg 1 0),
      (End.leg 0 1, [Mark.over 2], End.leg 2 2), (End.leg 1 2, [Mark.over 0], End.leg 3 1),
      (End.leg 1 1, [Mark.over 1], End.leg 2 1), (End.leg 2 0, [], End.leg 3 2),
      (End.leg 3 0, [], End.tangle 1)] [] (List.replicate 3 ())

theorem isChordFrame_wordFrame : ChordSpace.IsChordFrame wordFrame 3 :=
  ⟨⟨by unfold HasSkeleton; decide, by decide, by decide⟩, rfl, by decide, Or.inr rfl⟩

/-- **The value on the right associator** is drawn with the series `Φ` in the chords. -/
theorem isDrawn_associatorDiagram {y : Fin 3 → ArrowAlgebra.degreePart K 3 1}
    (hy : ∀ i, (y i : ArrowAlgebra K 3) =
      ArrowAlgebra.of K (StrandDiagram.arrow ((![0, 0, 1] : Fin 3 → Fin 3) i)
          ((![1, 2, 2] : Fin 3 → Fin 3) i)) +
        ArrowAlgebra.of K (StrandDiagram.arrow ((![1, 2, 2] : Fin 3 → Fin 3) i)
          ((![0, 0, 1] : Fin 3 → Fin 3) i)))
    {Φ : KV.Ass K (Fin 3)} (h : IsHorizontalSeries K (Z _ sKTG.rightAssociator.2) Φ) :
    IsDrawn Z associatorDiagram wordFrame (KV.Ass.evalGen y Φ) := by
  intro α x hx m
  refine ⟨∑ w : Fin m → Fin 3, KV.Ass.coeff (List.ofFn w) Φ •
    Finsupp.single (StrandDiagram.ofWord (directedWord ∅ (List.ofFn w))) 1, ?_, ?_⟩
  · beta_reduce
    rw [coe_apply_eq x sKTG.rightAssociator.2
      hx m, h m,
      map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_smul, ChordSpace.fillChord, Finsupp.linearCombination_single, one_smul]
    obtain ⟨hv, hd⟩ := (prod_chord_eq_sum (fun i => (y i : ArrowAlgebra K 3)) hy
      (List.ofFn w)).1 ∅ (Finset.empty_mem_powerset _)
    refine congrArg _ (congrArg (ChordSpace.of K) ?_)
    have he : ∀ k, (directedWord ∅ (List.ofFn w) k).map endMark =
        IsHorizontalSeries.strandWord k (List.ofFn w) := fun k => by
      rw [directedWord, List.map_map]
      refine (List.map_congr_left fun x hx => ?_).trans (List.map_id _)
      obtain ⟨c, -, rfl | rfl⟩ := strandWord_mem hx <;> simp [flipMark, markLetter, endMark]
    rw [StrandDiagram.fillIn, StrandDiagram.degree, StrandDiagram.ofWord_val hv, hd]
    simp only [he]
    simp only [Diagram.reword, wordFrame, IsHorizontalSeries.wordDiagram, strands_mk, loops_mk,
      ends_mk, vertices_mk, caps_mk, List.map_cons, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_ofFn]
    rfl
  · rw [KV.Ass.component_evalGen, map_sum]
    refine Eq.trans ?_ (StrandWords.map_eq_sum_repr
      (FreeAlgebra.lift K fun i => (y i : ArrowAlgebra K 3)).toLinearMap
      (KV.Ass.component_mem m Φ)).symm
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_smul, AlgHom.toLinearMap_apply, FreeAlgebra.basisFreeMonoid_apply,
      FreeMonoid.lift_apply, FreeMonoid.toList_ofList, map_list_prod, List.map_map,
      KV.Ass.coeff_eq_repr_component, List.length_ofFn]
    obtain ⟨hv, hs⟩ := prod_chord_eq_sum (fun i => (y i : ArrowAlgebra K 3)) hy (List.ofFn w)
    rw [show ((FreeAlgebra.lift K fun i => (y i : ArrowAlgebra K 3)) ∘ FreeAlgebra.ι K) =
      fun i => (y i : ArrowAlgebra K 3) from funext fun i => FreeAlgebra.lift_ι_apply _ i, hs]
    congr 1
    obtain ⟨hv₀, hd₀⟩ := hv ∅ (Finset.empty_mem_powerset _)
    rw [ChordSpace.sumDirs, Finsupp.linearCombination_single, one_smul, StrandDiagram.degree,
      StrandDiagram.ofWord_val hv₀, hd₀]
    refine Finset.sum_congr rfl fun T hT => congrArg _ (Subtype.ext ?_)
    rw [StrandDiagram.ofWord_val (hv T hT).1]
    change (fun k => ((StrandDiagram.ofWord (directedWord ∅ (List.ofFn w))).1 k).map
      (StrandDiagram.flipEnd T)) = _
    rw [StrandDiagram.ofWord_val hv₀]
    funext k
    rw [directedWord, directedWord, List.map_map]
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨c, -, rfl | rfl⟩ := strandWord_mem hx <;>
      by_cases hc : c ∈ T <;> simp [flipMark, markLetter, StrandDiagram.flipEnd, hc]

end SKTG

end WFoamB
