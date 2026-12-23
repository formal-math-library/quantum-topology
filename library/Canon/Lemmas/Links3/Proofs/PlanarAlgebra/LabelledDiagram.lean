import Canon.Lemmas.Links3.Proofs.PlanarAlgebra.PlanarArcDiagram
import Canon.Lemmas.Links3.Proofs.PlanarAlgebra.TangleCode

/-!
# Labelled diagrams are oriented tangle diagrams

A labelled diagram `Canon.VirtualTangleDiagram.LabelledDiagram` is an oriented planar arc diagram
with signed crossings in its holes, the points of a hole being counted from the incoming lower
strand. This is a record of an oriented tangle diagram, `BarNatan.OrientedTangleDiagram`, whose
darts are numbered in this way. Every oriented tangle diagram has such a record, and two of them
are records of one diagram exactly when they differ by the names of the crossings and a planar
isotopy.

## Main definitions and results

* `Published3.Links.LabelledDiagram.record`: the record of a drawing of signed crossings;
* `Published3.Links.LabelledDiagram.record_iso_iff`: the records of one diagram;
* `Published3.Links.LabelledDiagram.toTangleDiagram`: the diagram drawn by a labelled diagram, with
  `exists_toTangleDiagram_eq`, `toTangleDiagram_eq_iff`;
* `Published3.Links.LabelledDiagram.isOrientedCodeOf_toTangleDiagram`: both have the same code.
-/

namespace Published3.Links

open BarNatan BarNatan.ArcDiagram

/-- The regions of a picture are those of the picture with the marked points renamed, when the order
round the circles is kept. -/
theorem isRegions_rename {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    {ks : ι → ℕ} {k : ℕ} {ks' : ι' → ℕ} {k' : ℕ} {D : ArcDiagram ι ks k}
    {D' : ArcDiagram ι' ks' k'} (φ : ArcEnd ι ks k ≃ ArcEnd ι' ks' k')
    (hrot : ∀ x, φ (rotPerm ι ks k x) = rotPerm ι' ks' k' (φ x))
    (hpair : ∀ x, φ (D.pair x) = D'.pair (φ x)) (π : Fin D'.loops ≃ Fin D.loops) {n : ℕ}
    {region : ArcEnd ι ks k → Fin n} {base : Option ι → Fin n} {sides : Fin D.loops → Sym2 (Fin n)}
    (h : D.IsRegions n region base sides) {base' : Option ι' → Fin n}
    (hbase : (∀ q : Fin k', (q : ℕ) + 1 = k' → region (φ.symm (Sum.inl q)) = base' none) ∧
      ∀ (i : ι') (p : Fin (ks' i)), (p : ℕ) = 0 →
        region (φ.symm (Sum.inr ⟨i, p⟩)) = base' (some i)) :
    D'.IsRegions n (fun x => region (φ.symm x)) base' (fun l => sides (π l)) := by
  obtain ⟨hd, hface, -, hconn, hcount⟩ := h
  obtain ⟨hF, hP⟩ := numFaces_congr φ hrot hpair
  have hcyc : ∀ (f : Equiv.Perm (ArcEnd ι ks k)) (g : Equiv.Perm (ArcEnd ι' ks' k')),
      (∀ x, φ (f x) = g (φ x)) → Diagram.numCycles g = Diagram.numCycles f := fun f g hfg => by
    have hg : g = φ.permCongr f := by
      ext y
      rw [Equiv.permCongr_apply, hfg, Equiv.apply_symm_apply]
    rw [Diagram.numCycles_eq_numOrbits, Diagram.numCycles_eq_numOrbits, hg,
      ← CombinatorialMapB.numOrbits_image_permCongr φ {f}, Set.image_singleton]
  have hloops : D'.loops = D.loops := by simpa using Fintype.card_congr π
  refine ⟨?_, fun x => ?_, hbase, fun f hf hl => hconn f (fun x => ?_) fun l => ?_, ?_⟩
  · show Diagram.numCycles _ + _ = Diagram.numCycles _ + _
    rw [hF, hP, hcyc _ _ hrot, hcyc D.pairPerm D'.pairPerm hpair]
    exact hd
  · obtain ⟨x, rfl⟩ := φ.surjective x
    beta_reduce
    rw [← hpair, ← hrot, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hface]
  · have := hf (φ x)
    beta_reduce at this
    rwa [← hpair, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
  · have := hl (π.symm l)
    beta_reduce at this
    rwa [Equiv.apply_symm_apply] at this
  · rw [hF, hP, hloops]
    exact hcount

namespace LabelledDiagram

open Canon.ArcCode (crossingString)

variable {s : List Bool} {n n' : ℕ}

/-- New names for the crossings as new names for the marked points round them and on the rim. -/
def place (l : ℕ) (e : Fin n ≃ Fin n') :
    Canon.ArcCode.Point (fun _ : Fin n => 4) l → Canon.ArcCode.Point (fun _ : Fin n' => 4) l :=
  Sum.map (Sigma.map e fun _ => id) id

/-- The record of a drawing of signed crossings, in whose holes the points are counted from the
incoming lower strand. -/
def record (ε : Fin n → Bool) {D : Canon.ArcCode (fun _ : Fin n => 4) s.length}
    (hD : D.IsDirected (crossingString ε) s.get) (t : D.Regions) : OrientedTangleDiagram s where
  toTangleDiagram := .ofOutside (PlanarArc.record D t) fun _ => true
  start := Sum.elim s.get fun y => !crossingString ε y.1 y.2
  start_pair x := by
    have key : ∀ x : ArcEnd (Fin n) (fun _ => 4) s.length,
        Sum.elim s.get (fun y => !crossingString ε y.1 y.2) x =
          Sum.elim (fun y => !crossingString ε y.1 y.2) s.get x.swap := by
      rintro (q | y) <;> rfl
    refine (key _).trans ((congrArg _ (Sum.swap_swap _)).trans ((hD x.swap).trans ?_))
    exact congrArg _ (key x).symm
  start_opp c p := by
    show (!crossingString ε c (p + 2)) = !!crossingString ε c p
    simp only [crossingString]
    generalize ε c = b
    revert b p
    decide
  start_outer _ := rfl
  left i := t.circleRegion i true
  left_mem _ := Sym2.mem_mk_right _ _

/-- Two drawings of signed crossings are one picture, whose crossing `c` has the name `e c` in the
second: the signs, the arcs, the regions at the marked points and at the base point of the rim and
the sides of the closed arcs correspond. -/
def IsRenaming (ε : Fin n → Bool) (ε' : Fin n' → Bool)
    {D : Canon.ArcCode (fun _ : Fin n => 4) s.length}
    {D' : Canon.ArcCode (fun _ : Fin n' => 4) s.length} (t : D.Regions) (t' : D'.Regions)
    (e : Fin n ≃ Fin n') : Prop :=
  (∀ c, ε' (e c) = ε c) ∧ (∀ x, D'.arc (place _ e x) = place _ e (D.arc x)) ∧
    ∃ (σ : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles)
      (ρ : Fin t.numRegions ≃ Fin t'.numRegions),
      (∀ x, t'.region (place _ e x) = ρ (t.region x)) ∧
      PlanarArc.baseRegion t' none = ρ (PlanarArc.baseRegion t none) ∧
      ∀ i u, t'.circleRegion (σ i) u = ρ (t.circleRegion i u)

/-- A numbering of the darts of a crossing that begins at the incoming lower strand is unique, and
shows the sign. -/
theorem rotation_eq_zero (ρ : Fin 4) (a b : Bool) (h : true = (true != decide (ρ = 1 ∨ ρ = 3)))
    (h' : ∀ p : Fin 4, not (![true, !b, false, b] (p + ρ)) = not (![true, !a, false, a] p)) :
    ρ = 0 ∧ b = a := by
  revert ρ a b
  decide

theorem relabel_swap (e : Fin n ≃ Fin n') (l : ℕ) (x : Canon.ArcCode.Point (fun _ : Fin n => 4) l) :
    TangleDiagram.relabel e (fun _ => 0) x.swap = (place l e x).swap := by
  rcases x with ⟨c, p⟩ | q
  · exact congrArg (fun p : Fin 4 => (Sum.inr ⟨e c, p⟩ : ArcEnd (Fin n') (fun _ => 4) l))
      (add_zero p)
  · rfl

/-- **Two drawings of signed crossings are records of one oriented tangle diagram exactly when they
are one picture with the crossings named differently.** -/
theorem record_iso_iff {ε : Fin n → Bool} {ε' : Fin n' → Bool}
    {D : Canon.ArcCode (fun _ : Fin n => 4) s.length}
    {D' : Canon.ArcCode (fun _ : Fin n' => 4) s.length}
    {hD : D.IsDirected (crossingString ε) s.get} {hD' : D'.IsDirected (crossingString ε') s.get}
    {t : D.Regions} {t' : D'.Regions} :
    (record ε hD t).Iso (record ε' hD' t') ↔ ∃ e, IsRenaming ε ε' t t' e := by
  constructor
  · rintro ⟨(e : Fin n ≃ Fin n'), (r : Fin n → Fin 4), σ, ρ, hpair, hover, hstart, hregion, hbase,
      hsides, hleft⟩
    have h := fun c => rotation_eq_zero (r c) (ε c) (ε' (e c)) (hover c)
      fun p => hstart (Sum.inr ⟨c, p⟩)
    obtain rfl : r = fun _ => 0 := funext fun c => (h c).1
    refine ⟨e, fun c => (h c).2, fun x => ?_, σ, ρ, fun x => ?_, hbase, fun i u => ?_⟩
    · have h : (D'.arc (TangleDiagram.relabel e (fun _ => 0) x.swap).swap).swap =
        TangleDiagram.relabel e (fun _ => 0) (D.arc x.swap.swap).swap := hpair x.swap
      rw [relabel_swap, Sum.swap_swap, Sum.swap_swap, relabel_swap] at h
      exact (Equiv.sumComm _ _).injective h
    · have h : t'.region (TangleDiagram.relabel e (fun _ => 0) x.swap).swap =
        ρ (t.region x.swap.swap) := hregion x.swap
      rwa [relabel_swap, Sum.swap_swap, Sum.swap_swap] at h
    · have h₁ : t'.circleRegion (σ i) true = ρ (t.circleRegion i true) := hleft i
      have h₀ : s(t'.circleRegion (σ i) false, t'.circleRegion (σ i) true) =
        s(ρ (t.circleRegion i false), ρ (t.circleRegion i true)) := hsides i
      rw [h₁] at h₀
      cases u
      exacts [Sym2.congr_left.1 h₀, h₁]
  · rintro ⟨e, hε, harc, σ, ρ, hregion, hbase, hcircle⟩
    have hrel : ∀ x : ArcEnd (Fin n) (fun _ => 4) s.length,
        (TangleDiagram.relabel e (fun _ => 0) x).swap = place _ e x.swap := fun x => by
      rw [← Sum.swap_swap x, relabel_swap, Sum.swap_swap, Sum.swap_swap]
    refine ⟨e, fun _ => 0, σ, ρ, fun x => ?_, fun c => rfl, fun x => ?_, fun x => ?_, hbase,
      fun i => ?_, fun i => hcircle i true⟩
    · refine (congrArg (fun y => (D'.arc y).swap) (hrel x)).trans ?_
      exact (congrArg Sum.swap (harc _)).trans (relabel_swap e _ _).symm
    · rcases x with q | ⟨c, p⟩
      · rfl
      · exact congrArg₂ (fun b p => not (![true, !b, false, b] p)) (hε c) (add_zero p)
    · exact (congrArg t'.region (hrel x)).trans (hregion _)
    · exact congrArg₂ (fun a b => s(a, b)) (hcircle i false) (hcircle i true)

/-- The code of the record of a drawing is the code of the drawing. -/
theorem orientedCode_record (ε : Fin n → Bool) {D : Canon.ArcCode (fun _ : Fin n => 4) s.length}
    (hD : D.IsDirected (crossingString ε) s.get) (t : D.Regions) :
    orientedCode (record ε hD t) = D.orientedTangleCode ε s.get hD := by
  have hpoint : ∀ x : Canon.ArcCode.Point (fun _ : Fin n => 4) s.length,
      codePoint s.length (fun _ => 0) (Canon.ArcCode.crossingPointEquiv n s.length x) = x.swap := by
    rintro (⟨c, p⟩ | q)
    · exact congrArg (fun p : Fin 4 => (Sum.inr ⟨c, p⟩ : ArcEnd (Fin n) (fun _ => 4) s.length))
        (add_zero p)
    · rfl
  refine virtualTangleDiagram_ext (virtualTangleCode_ext rfl (Equiv.ext fun x => ?_))
    (fun c => ?_) rfl
  · obtain ⟨x, rfl⟩ := (Canon.ArcCode.crossingPointEquiv n s.length).surjective x
    refine (codePoint s.length fun _ : Fin n => 0).injective
      ((codePoint_crossingEdge _ _ _).trans ?_)
    refine Eq.trans ?_ ((congrArg _ (D.toTangleCode_edge x)).trans (hpoint _)).symm
    exact congrArg (fun y => (D.arc y).swap)
      ((congrArg Sum.swap (hpoint x)).trans (Sum.swap_swap x))
  · show ε c = ((false == !!ε c) != true)
    cases ε c <;> rfl

/-- The oriented tangle diagram drawn by a labelled diagram. -/
def toTangleDiagram (T : Canon.VirtualTangleDiagram.LabelledDiagram s.get) :
    TangleSpace false (Sum.inr s) :=
  Quotient.lift (fun t => TangleSpace.mkOriented false (record T.1.2 T.2.1.2 t))
    (fun t t' h => TangleSpace.mkOriented_false_eq_iff.2 (record_iso_iff.2 (by
      obtain ⟨ρ, σ, hr, hb, hs⟩ := h
      have hplace : ∀ x, place s.length (Equiv.refl (Fin T.1.1)) x = x := by
        rintro (x | q) <;> rfl
      refine ⟨Equiv.refl _, fun _ => rfl, fun x => ?_, σ, ρ, fun x => ?_,
        (PlanarArc.baseRegion_eq_iff hr).2 hb none, fun i u => ?_⟩
      · rw [hplace, hplace]
      · rw [hplace, hr]
      · rw [hs, Bool.xor_false]))) T.2.2

/-- The diagram is drawn by the record of any drawing of the labelled diagram. -/
theorem toTangleDiagram_eq {T : Canon.VirtualTangleDiagram.LabelledDiagram s.get}
    {t : T.2.toArcCode.Regions} (h : T.2.IsDrawnWith t) :
    toTangleDiagram T = TangleSpace.mkOriented false (record T.1.2 T.2.1.2 t) :=
  congrArg (Quotient.lift _ _) h.symm

/-- The code of a labelled diagram is a code of the diagram that it draws. -/
theorem isOrientedCodeOf_toTangleDiagram (T : Canon.VirtualTangleDiagram.LabelledDiagram s.get) :
    IsOrientedCodeOf T.code (toTangleDiagram T) := by
  obtain ⟨t, ht⟩ := Quotient.exists_rep T.2.2
  refine ⟨_, (toTangleDiagram_eq ht).symm, ?_⟩
  rw [orientedCode_record]
  exact Canon.VirtualTangleDiagram.isIso_refl _

/-- Two labelled diagrams are one diagram with the crossings named differently. -/
def SameDiagram (T T' : Canon.VirtualTangleDiagram.LabelledDiagram s.get) : Prop :=
  ∃ (t : T.2.toArcCode.Regions) (t' : T'.2.toArcCode.Regions), T.2.IsDrawnWith t ∧
    T'.2.IsDrawnWith t' ∧ ∃ e, IsRenaming T.1.2 T'.1.2 t t' e

/-- **Labelled diagrams draw the same oriented tangle diagram exactly when they differ by the names
of the crossings.** -/
theorem toTangleDiagram_eq_iff {T T' : Canon.VirtualTangleDiagram.LabelledDiagram s.get} :
    toTangleDiagram T = toTangleDiagram T' ↔ SameDiagram T T' := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := Quotient.exists_rep T.2.2
    obtain ⟨t', ht'⟩ := Quotient.exists_rep T'.2.2
    rw [toTangleDiagram_eq ht, toTangleDiagram_eq ht'] at h
    exact ⟨t, t', ht, ht', record_iso_iff.1 (TangleSpace.mkOriented_false_eq_iff.1 h)⟩
  · rintro ⟨t, t', ht, ht', h⟩
    rw [toTangleDiagram_eq ht, toTangleDiagram_eq ht']
    exact TangleSpace.mkOriented_false_eq_iff.2 (record_iso_iff.2 h)

/-- The marked points of an oriented tangle diagram, those round a crossing being counted from the
dart at which the strand underneath enters. -/
def entryPoint (T : OrientedTangleDiagram s) :
    ArcEnd (Fin T.numCrossings) (fun _ => 4) s.length ≃
      ArcEnd (Fin T.numCrossings) (fun _ => 4) s.length :=
  TangleDiagram.relabelEquiv (Equiv.refl _) (entryDart T)

theorem entryPoint_rotPerm (T : OrientedTangleDiagram s)
    (x : ArcEnd (Fin T.numCrossings) (fun _ => 4) s.length) :
    entryPoint T (rotPerm _ _ _ x) = rotPerm _ _ _ (entryPoint T x) := by
  rcases x with q | ⟨c, p⟩
  · rfl
  · show (Sum.inr ⟨c, finRotate 4 p + entryDart T c⟩ : ArcEnd _ (fun _ => 4) s.length) =
      Sum.inr ⟨c, finRotate 4 (p + entryDart T c)⟩
    rw [finRotate_apply, finRotate_apply, add_right_comm]

/-- The arcs of an oriented tangle diagram between the marked points counted in this way. -/
def entryArcs (T : OrientedTangleDiagram s) :
    ArcDiagram (Fin T.numCrossings) (fun _ => 4) s.length where
  pair x := (entryPoint T).symm (T.arcs.pair (entryPoint T x))
  pair_pair x := by simp [T.arcs.pair_pair]
  pair_ne x h := T.arcs.pair_ne _ ((Equiv.symm_apply_eq _).1 h)
  loops := T.arcs.loops

/-- The regions at the base points of the discs round the crossings. -/
def entryBase (T : OrientedTangleDiagram s) : Option (Fin T.numCrossings) → Fin T.regions :=
  fun c => c.elim (T.base none) fun c => T.region (entryPoint T (Sum.inr ⟨c, (0 : Fin 4)⟩))

theorem isRegions_entryArcs (T : OrientedTangleDiagram s) :
    (entryArcs T).IsRegions T.regions (fun x => T.region (entryPoint T x)) (entryBase T) T.sides :=
  isRegions_rename (D := T.arcs) (D' := entryArcs T) (entryPoint T).symm
    (fun x => by
      obtain ⟨x, rfl⟩ := (entryPoint T).surjective x
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_eq, entryPoint_rotPerm])
    (fun x => congrArg (fun y => (entryPoint T).symm (T.arcs.pair y))
      ((entryPoint T).apply_symm_apply x).symm)
    (Equiv.refl _) T.isRegions ⟨T.isRegions.2.2.1.1, fun c p hp => by
      obtain rfl : p = (0 : Fin 4) := Fin.ext hp
      rfl⟩

/-- **Every oriented tangle diagram is drawn by a labelled one.** -/
theorem exists_toTangleDiagram_eq (T : OrientedTangleDiagram s) :
    ∃ L : Canon.VirtualTangleDiagram.LabelledDiagram s.get,
      toTangleDiagram L = TangleSpace.mkOriented false T := by
  let P : PlanarArcCode (Fin T.numCrossings) (fun _ => 4) s.length :=
    .mk (entryArcs T) T.regions _ (entryBase T) T.sides (isRegions_entryArcs T)
  have hP : ArcCode.toArcDiagram (PlanarArc.code P) = entryArcs T := PlanarArc.toArcDiagram_code P
  let f : Fin (PlanarArc.code P).numFreeCircles → Bool → Fin P.regions := fun i u =>
    bif u then T.left i else Sym2.Mem.other (T.left_mem i)
  have hf : ∀ i, s(f i false, f i true) = P.sides i := fun i =>
    Sym2.eq_swap.trans (Sym2.other_spec (T.left_mem i))
  have hstart : ∀ x, T.start (entryPoint T x) =
      Sum.elim s.get (fun y => !crossingString (isPositive T) y.1 y.2) x := by
    rintro (q | ⟨c, p⟩)
    · exact T.start_outer q
    · have key : ∀ (p : Fin 4) (b : Bool),
        ![false, b, true, !b] p = not (![true, !b, false, b] p) := by decide
      exact (apply_add_entry (T.oddOver c) (fun p => T.start (Sum.inr ⟨c, p⟩))
        (T.start_opp c) p).trans (key p (isPositive T c))
  have hdir : (PlanarArc.code P).IsDirected (crossingString (isPositive T)) s.get := fun x => by
    have key : ∀ y : Canon.ArcCode.Point (fun _ : Fin T.numCrossings => 4) s.length,
        Sum.elim (fun y => !crossingString (isPositive T) y.1 y.2) s.get y =
          T.start (entryPoint T y.swap) := fun y => by
      rw [hstart]
      rcases y with y | q <;> rfl
    rw [key, key, ← congrFun (ArcCode.swap_pair_swap (PlanarArc.code P)) x, hP, Sum.swap_swap]
    exact (congrArg T.start ((entryPoint T).apply_symm_apply _)).trans (T.start_pair _)
  have h := PlanarArc.isRenaming_drawing P f hf
  refine ⟨⟨⟨T.numCrossings, isPositive T⟩, .ofRegions _ hdir (PlanarArc.drawing P f hf)⟩,
    TangleSpace.mkOriented_false_eq_iff.2 ⟨Equiv.refl _, entryDart T, Equiv.refl _, Equiv.refl _,
      fun x => ?_, fun c => ?_, hstart, fun x => ?_, ?_, fun i => ?_, fun i => ?_⟩⟩
  · refine Eq.symm ((congrArg (entryPoint T) (congrFun (congrArg ArcDiagram.pair hP) x)).trans ?_)
    exact (entryPoint T).apply_symm_apply _
  · have key : ∀ a b : Bool, a = (true != decide
        (((if a then 0 else 1) + if b then 2 else 0 : Fin 4) = 1 ∨
          ((if a then 0 else 1) + if b then 2 else 0 : Fin 4) = 3)) := by decide
    exact key _ _
  · exact congrArg P.region (Sum.swap_swap x).symm
  · exact h.2.2.1 none
  · exact h.2.2.2 i
  · rfl

end LabelledDiagram

end Published3.Links
