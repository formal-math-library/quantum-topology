import Canon.Lemmas.CombinatorialMap.OrbitCount
import Canon.Lemmas.Links3.Proofs.Tangle.CrossingDirections
import Canon.Lemmas.Tangle.Pieces
import Canon.Other.Proofs.Knot.Tangle.SlicedCode

/-!
# Codes of the part of a diagram below a line

The code `Canon.SlicedTangle.PartialCode s t` of the part of a sliced diagram below a line has the
data of a code `TangleB.PD` of an oriented plane tangle diagram whose ends run as the two lines
say: the crossings, their signs, the circles without crossings and the arcs between the crossings
and the end points. `Published3.Links.PartialCode.ofPD` reads an oriented official code as a partial
code.  The partial codes so obtained are the planar ones, and two oriented official codes have
one partial code exactly when they differ by the names of the darts at each crossing and by the
directions of the circles without crossings.

## Main results

* `Published3.Links.PartialCode.exists_ofPD_eq_iff`: the partial codes of plane diagrams are the
  planar ones.
* `Published3.Links.PartialCode.ofPD_eq_ofPD_iff`: when two diagrams have one partial code.
-/

namespace Published3.Links.PartialCode

open Canon.SlicedTangle CombinatorialMapB TangleB

universe u

variable {a b : ℕ}

/-- Two codes whose darts correspond, arcs to arcs and turns to turns, are planar together. -/
theorem isPlanar_iff_of_equiv {R R' : RawPD a b} (e : R.Dart ≃ R'.Dart)
    (hedge : ∀ x, e (R.edge x) = R'.edge (e x)) (hrot : ∀ x, e (R.rotPerm x) = R'.rotPerm (e x)) :
    R.IsPlanar ↔ R'.IsPlanar := by
  have h₁ : e.permCongr R.edgePerm = R'.edgePerm := Equiv.ext fun y =>
    (hedge (e.symm y)).trans (congrArg R'.edge (e.apply_symm_apply y))
  have h₂ : e.permCongr R.rotPerm = R'.rotPerm := Equiv.ext fun y =>
    (hrot (e.symm y)).trans (congrArg R'.rotPerm (e.apply_symm_apply y))
  have h₃ : e.permCongr (R.rotPerm * R.edgePerm) = R'.rotPerm * R'.edgePerm := by
    rw [← h₁, ← h₂]
    exact Equiv.ext fun x => by simp
  have hn := numOrbits_image_permCongr e
  rw [R.isPlanar_iff_euler, R'.isPlanar_iff_euler, ← hn, ← hn, ← hn, ← hn, Set.image_singleton,
    Set.image_singleton, Set.image_singleton, Set.image_pair, h₁, h₂, h₃]

section Reading

variable (D : PD a b) (O : D.Orientation)

/-- The dart at which the strand underneath enters a crossing. -/
def entryDart (c : D.Crossing) : ZMod 4 :=
  (if D.oddOver c then 0 else 1) +
    if O.out (Sum.inl (c, if D.oddOver c then 0 else 1)) then 2 else 0

/-- Whether a crossing is positive. -/
def isPositive (c : D.Crossing) : Bool :=
  (O.out (Sum.inl (c, 0)) == O.out (Sum.inl (c, 1))) != D.oddOver c

/-- The slots of the crossings, counted from the dart at which the strand underneath enters, and
the end points. -/
def slotPlace : (Fin D.numCrossings × Fin 4) ⊕ (Fin a ⊕ Fin b) ≃ D.Dart :=
  Equiv.sumCongr (Equiv.prodShear (Equiv.refl _) fun c => Equiv.addRight (entryDart D O c : Fin 4))
    (Equiv.refl _)

/-- The arcs between the slots of the crossings and the end points. -/
def slotEdge : Equiv.Perm ((Fin D.numCrossings × Fin 4) ⊕ (Fin a ⊕ Fin b)) :=
  (slotPlace D O).symm.permCongr D.edgePerm

theorem slotPlace_slotEdge (x : (Fin D.numCrossings × Fin 4) ⊕ (Fin a ⊕ Fin b)) :
    slotPlace D O (slotEdge D O x) = D.edge (slotPlace D O x) :=
  (slotPlace D O).apply_symm_apply _

theorem slotEdge_slotEdge (x : (Fin D.numCrossings × Fin 4) ⊕ (Fin a ⊕ Fin b)) :
    slotEdge D O (slotEdge D O x) = x :=
  (slotPlace D O).injective (by rw [slotPlace_slotEdge, slotPlace_slotEdge, D.edge_edge])

/-- The arcs between the slots are planar. -/
theorem isPlanar_slotEdge : PD.IsPlanar (slotEdge D O) := by
  let R : RawPD a b :=
    { numCrossings := D.numCrossings
      edge := slotEdge D O
      edge_edge := slotEdge_slotEdge D O
      edge_ne := fun x h => D.edge_ne (slotPlace D O x)
        ((slotPlace_slotEdge D O x).symm.trans (congrArg (slotPlace D O) h))
      oddOver := fun _ => true
      loops := D.loops }
  refine R.isPlanar_iff.1 ((isPlanar_iff_of_equiv (R' := D.toRaw) (slotPlace D O)
    (slotPlace_slotEdge D O) fun x => ?_).2 D.isPlanar_toRaw)
  rcases x with ⟨c, p⟩ | q
  · refine (congrArg (slotPlace D O) (R.rotPerm_apply_inl (c, p))).trans
      (Eq.trans ?_ (D.toRaw.rotPerm_apply_inl _).symm)
    exact congrArg Sum.inl (Prod.ext rfl (add_right_comm (p : ZMod 4) 1 (entryDart D O c)))
  · rfl

end Reading

variable {κ : Type u} {s t : List (Canon.TangleEnd κ)}

/-- The ends of the strands of an oriented diagram run as the line `s` below and the line `t`
above say. -/
def RunsAs (s t : List (Canon.TangleEnd κ)) (D : PD s.length t.length) (O : D.Orientation) :
    Prop :=
  (∀ i, O.out (Sum.inr (Sum.inl i)) = !downwards s i) ∧
    ∀ j, O.out (Sum.inr (Sum.inr j)) = downwards t j

/-- The directions at the slots of the crossings and at the end points. -/
theorem out_slotPlace {D : PD s.length t.length} {O : D.Orientation} (h : RunsAs s t D O)
    (x : (Fin D.numCrossings × Fin 4) ⊕ (Fin s.length ⊕ Fin t.length)) :
    Sum.elim (slotLeaves (isPositive D O)) (Sum.elim (fun i => !downwards s i) (downwards t)) x =
      O.out (slotPlace D O x) := by
  rcases x with ⟨c, p⟩ | i | j
  · exact (apply_add_entry (D.oddOver c) (fun p => O.out (Sum.inl (c, p)))
      (fun p => O.out_opp (c, p)) p).symm
  · exact (h.1 i).symm
  · exact (h.2 j).symm

/-- The partial code of an oriented plane diagram whose ends run as the lines `s` and `t` say. -/
def ofPD (D : PD s.length t.length) (O : D.Orientation) (h : RunsAs s t D O) : PartialCode s t :=
  ⟨D.numCrossings, isPositive D O, D.loops, slotEdge D O, slotEdge_slotEdge D O, fun x => by
    rw [out_slotPlace h, out_slotPlace h, slotPlace_slotEdge]
    exact O.out_edge _⟩

/-- Partial codes with the same crossings, signs, circles and arcs are equal. -/
theorem partialCode_ext {n m m' : ℕ} {e e' : Fin n → Bool} {σ : Pairing (Sum.elim (slotLeaves e)
      (Sum.elim (fun i => !downwards s i) (downwards t)))}
    {σ' : Pairing (Sum.elim (slotLeaves e') (Sum.elim (fun i => !downwards s i) (downwards t)))}
    (he : e = e') (hm : m = m') (hσ : σ.1 = σ'.1) :
    (⟨n, e, m, σ⟩ : PartialCode s t) = ⟨n, e', m', σ'⟩ := by
  subst he hm
  obtain rfl : σ = σ' := Subtype.ext hσ
  rfl

/-- **The partial codes of plane diagrams are the planar ones.** -/
theorem exists_ofPD_eq_iff (p : PartialCode s t) :
    (∃ D O h, ofPD D O h = p) ↔ PD.IsPlanar p.2.2.2.1 := by
  constructor
  · rintro ⟨D, O, h, rfl⟩
    exact isPlanar_slotEdge D O
  · obtain ⟨n, e, m, σ, hσ, hout⟩ := p
    intro hp
    let D : PD s.length t.length :=
      { numCrossings := n
        edge := σ
        edge_edge := hσ
        edge_ne := fun x h => by simpa [h] using hout x
        oddOver := fun _ => true
        loops := m
        planar := hp }
    let O : D.Orientation :=
      { out := Sum.elim (slotLeaves e) (Sum.elim (fun i => !downwards s i) (downwards t))
        out_edge := hout
        out_opp := fun x => (by decide : ∀ (b : Bool) (q : Fin 4),
          ![false, b, true, !b] (q + 2) = !(![false, b, true, !b] q)) (e x.1) x.2
        loopDir := fun _ => true }
    refine ⟨D, O, ⟨fun _ => rfl, fun _ => rfl⟩, partialCode_ext (funext fun c => ?_) rfl ?_⟩
    · show ((false == e c) != true) = e c
      cases e c <;> rfl
    · have hid : ∀ x, slotPlace D O x = x := by
        rintro (⟨c, q⟩ | q)
        · exact congrArg Sum.inl (Prod.ext rfl (add_zero (q : ZMod 4)))
        · rfl
      exact Equiv.ext fun x => (hid _).symm.trans ((slotPlace_slotEdge D O x).trans
        (congrArg σ (hid x)))

/-- Two oriented codes of plane diagrams differ by the names of the darts: the darts of each
crossing `c` are turned by `r c`, and this carries arcs to arcs, the strands in front to the strands
in front and directions to directions; the circles without crossings are equally many, and their
directions are disregarded. -/
def IsTurnedBy {D : PD a b} (O : D.Orientation) {D' : PD a b} (O' : D'.Orientation)
    (h : D.numCrossings = D'.numCrossings) (r : D.Crossing → ZMod 4) : Prop :=
  let φ : D.Dart → D'.Dart := Sum.map (fun x => (Fin.cast h x.1, x.2 + r x.1)) id
  D.loops = D'.loops ∧ (∀ x, D'.edge (φ x) = φ (D.edge x)) ∧
    (∀ c, D'.oddOver (Fin.cast h c) = (D.oddOver c != decide (r c = 1 ∨ r c = 3))) ∧
    ∀ x, O'.out (φ x) = O.out x

/-- Equal partial codes have the same signs, circles and arcs. -/
theorem partialCode_inj {n m m' : ℕ} {e e' : Fin n → Bool} {σ : Pairing (Sum.elim (slotLeaves e)
      (Sum.elim (fun i => !downwards s i) (downwards t)))}
    {σ' : Pairing (Sum.elim (slotLeaves e') (Sum.elim (fun i => !downwards s i) (downwards t)))}
    (h : (⟨n, e, m, σ⟩ : PartialCode s t) = ⟨n, e', m', σ'⟩) : e = e' ∧ m = m' ∧ σ.1 = σ'.1 := by
  obtain ⟨rfl, h⟩ := Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq h)
  exact ⟨rfl, rfl, rfl⟩

/-- **Two oriented plane diagrams have one partial code exactly when they differ by the names of the
darts.** -/
theorem ofPD_eq_ofPD_iff {D : PD s.length t.length} {O : D.Orientation} (hO : RunsAs s t D O)
    {D' : PD s.length t.length} {O' : D'.Orientation} (hO' : RunsAs s t D' O') :
    ofPD D O hO = ofPD D' O' hO' ↔ ∃ h r, IsTurnedBy O O' h r := by
  constructor
  · intro h
    have hn : D.numCrossings = D'.numCrossings := congrArg Sigma.fst h
    obtain ⟨n, edge, h₁, h₂, o, m, hp⟩ := D
    obtain ⟨n', edge', h₁', h₂', o', m', hp'⟩ := D'
    obtain rfl : n = n' := hn
    obtain ⟨hsign, hm, hσ⟩ := partialCode_inj h
    have hφ : ∀ x, slotPlace _ O' x = Sum.map (fun x => (x.1, x.2 +
        (entryDart _ O' x.1 - entryDart _ O x.1))) id (slotPlace _ O x) := by
      rintro (⟨c, p⟩ | q)
      · exact congrArg Sum.inl (Prod.ext rfl (add_add_sub_cancel (p : ZMod 4) _ _).symm)
      · rfl
    refine ⟨rfl, fun c => entryDart _ O' c - entryDart _ O c, hm, fun x => ?_, fun c => ?_,
      fun x => ?_⟩
    · obtain ⟨y, rfl⟩ := (slotPlace _ O).surjective x
      exact (congrArg edge' (hφ y)).symm.trans ((slotPlace_slotEdge _ O' y).symm.trans
        ((congrArg (slotPlace _ O') (Equiv.congr_fun hσ y).symm).trans
          ((hφ _).trans (congrArg _ (slotPlace_slotEdge _ O y)))))
    · exact (by decide : ∀ o o' f f' : Bool, o' = (o != decide
        (((if o' then 0 else 1) + (if f' then 2 else 0) -
          ((if o then 0 else 1) + if f then 2 else 0) : ZMod 4) = 1 ∨
        ((if o' then 0 else 1) + (if f' then 2 else 0) -
          ((if o then 0 else 1) + if f then 2 else 0) : ZMod 4) = 3))) _ _ _ _
    · obtain ⟨y, rfl⟩ := (slotPlace _ O).surjective x
      refine (congrArg O'.out (hφ y)).symm.trans ((out_slotPlace hO' y).symm.trans
        (Eq.trans ?_ (out_slotPlace hO y)))
      exact congrArg (fun e => Sum.elim (slotLeaves e)
        (Sum.elim (fun i => !downwards s i) (downwards t)) y) hsign.symm
  · rintro ⟨hn, r, hm, hedge, hover, hout⟩
    obtain ⟨n, edge, h₁, h₂, o, m, hp⟩ := D
    obtain ⟨n', edge', h₁', h₂', o', m', hp'⟩ := D'
    obtain rfl : n = n' := hn
    have hr := fun c => entry_add (o c) (o' c) (fun p => O.out (Sum.inl (c, p)))
      (fun p => O'.out (Sum.inl (c, p))) (fun p => O.out_opp (c, p)) (r c)
      (fun p => hout (Sum.inl (c, p))) (hover c)
    have hφ : ∀ x, slotPlace _ O' x = Sum.map (fun x => (x.1, x.2 + r x.1)) id
        (slotPlace _ O x) := by
      rintro (⟨c, p⟩ | q)
      · exact congrArg Sum.inl (Prod.ext rfl
          ((congrArg ((p : ZMod 4) + ·) (hr c).1).trans (add_assoc _ _ _).symm))
      · rfl
    refine partialCode_ext (funext fun c => (hr c).2.symm) hm (Equiv.ext fun x =>
      (slotPlace _ O').injective ?_)
    exact (hφ _).trans ((congrArg _ (slotPlace_slotEdge _ O x)).trans ((hedge _).symm.trans
      ((congrArg edge' (hφ x)).symm.trans (slotPlace_slotEdge _ O' x).symm)))

end Published3.Links.PartialCode
