/-
The switched arrangement of a naming in a simply connected space.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.Colour
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.CurveTraces
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.RegionPotential
import Canon.Lemmas.NormalSurfaces.Haken.StraightForest
import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# The switched arrangement

The lines are the crossing curves, with a first trace chosen in each; the walls are the components
of the surface of `x`.  When the edge cocycles modulo two are exact, the colour that changes at
every region gives every patch two sides, and every even set of patches bounds.  When the surface
of `x` is exact, every trace curve disconnects its wall.  If the twins lie in different walls,
these make a switched arrangement.

## Main definitions

* `NormalSurfaces.Haken.Naming.PatchClass`, `Naming.LineClass`: the patches and the curves.
* `NormalSurfaces.Haken.Naming.traceEnd`: the patch beside a trace.
* `NormalSurfaces.Haken.Naming.switched`: the switched arrangement.

## Main results

* `NormalSurfaces.Haken.Naming.exists_linePend`: every trace is one of the two of its line.
* `NormalSurfaces.Haken.Naming.exists_separation`: a trace curve disconnects.
-/

open NormalSurface TetrahedralGluing FlagSurface

namespace NormalSurfaces.Haken

variable {τ : Type} {x : τ × Fin 10 → ℕ}

namespace Naming

variable {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} (N : Naming g hx)

/-- Regions with one patch. -/
def regionSetoid : Setoid {p : CellFlag x × ℕ // N.IsRegion p.1 p.2} :=
  N.patchSetoid.comap Subtype.val

/-- The patches. -/
abbrev PatchClass : Type := Quotient N.regionSetoid

/-- Traces on one curve. -/
def lineSetoid : Setoid {p : CellFlag x × ℕ // N.IsTrace p.1 p.2} :=
  N.curveSetoid.comap Subtype.val

/-- The crossing curves. -/
abbrev LineClass : Type := Quotient N.lineSetoid

/-- The patch beside the trace `p` on the side of the summand `j`. -/
def traceEnd (p : {p : CellFlag x × ℕ // N.IsTrace p.1 p.2}) (j : Bool) : N.PatchClass :=
  Quotient.mk _ ⟨traceSide p.1 j, N.isRegion_traceSide p.2 j⟩

/-- Traces on one trace curve have one pair of patches. -/
theorem traceEnd_congr {p q : {p : CellFlag x × ℕ // N.IsTrace p.1 p.2}}
    (h : N.traceSetoid p.1 q.1) (j : Bool) : N.traceEnd p j = N.traceEnd q j :=
  Quotient.sound (N.patchSetoid_traceSide h j)

/-- The trace `k` of a line: the chosen one, or for `true` its twin. -/
noncomputable def lineTrace (ℓ : N.LineClass) (k : Bool) :
    {p : CellFlag x × ℕ // N.IsTrace p.1 p.2} :=
  if k then ⟨N.twin ℓ.out.1, N.isTrace_twin ℓ.out.2⟩ else ℓ.out

/-- The two traces of a line are twins. -/
theorem twin_lineTrace (ℓ : N.LineClass) (k : Bool) :
    N.twin (N.lineTrace ℓ k).1 = (N.lineTrace ℓ (!k)).1 := by
  cases k
  · rfl
  · exact N.twin_twin ℓ.out.2

/-- **Every trace is one of the two of its line.** -/
theorem exists_linePend (p : {p : CellFlag x × ℕ // N.IsTrace p.1 p.2}) :
    ∃ k, N.traceSetoid (N.lineTrace (Quotient.mk _ p) k).1 p.1 ∧
      N.traceSetoid (N.lineTrace (Quotient.mk _ p) (!k)).1 (N.twin p.1) := by
  set ℓ : N.LineClass := Quotient.mk _ p with hℓ
  have hcur : N.lineSetoid ℓ.out p := Quotient.exact ((Quotient.out_eq ℓ).trans hℓ)
  have h := (N.traceSetoid_or_of_curve hcur).2 ℓ.out.2
  have key : ∀ k, N.traceSetoid (N.lineTrace ℓ k).1 p.1 →
      N.traceSetoid (N.lineTrace ℓ (!k)).1 (N.twin p.1) := fun k hk => by
    have := N.twin_traceSetoid hk
    rwa [N.twin_lineTrace] at this
  rcases h with h | h
  · exact ⟨false, h, key false h⟩
  · exact ⟨true, h, key true h⟩

/-- A parity on patches as a parity on the pairs of a flag and a number. -/
noncomputable def patchParity (U : N.PatchClass → Bool) (p : CellFlag x × ℕ) : ZMod 2 :=
  open scoped Classical in
  if h : N.IsRegion p.1 p.2 then (if U (Quotient.mk _ ⟨p, h⟩) then 1 else 0) else 0

/-- A region has regions alone in its patch. -/
theorem isRegion_iff_of_patch {p q : CellFlag x × ℕ} (h : N.patchSetoid p q) :
    N.IsRegion p.1 p.2 ↔ N.IsRegion q.1 q.2 := by
  induction h with
  | rel p q h =>
    rcases h with h | h | h
    · exact iff_of_true (isRegion_of_endStep h).1 (isRegion_of_endStep h).2
    · exact iff_of_true (isRegion_of_sideStep h).1 (isRegion_of_sideStep h).2
    · exact iff_of_true (isRegion_of_sheetStep h).1 (isRegion_of_sheetStep h).2
  | refl p => rfl
  | symm p q _ ih => exact ih.symm
  | trans p q r _ _ ih ih' => exact ih.trans ih'

/-- A parity of patches that is even at every line is even at every curve. -/
theorem isEvenParity_patchParity (U : N.PatchClass → Bool)
    (hU : ∀ ℓ, ((U (N.traceEnd (N.lineTrace ℓ false) false) ^^
        U (N.traceEnd (N.lineTrace ℓ false) true)) ^^
      (U (N.traceEnd (N.lineTrace ℓ true) false) ^^
        U (N.traceEnd (N.lineTrace ℓ true) true))) = false) :
    N.IsEvenParity (N.patchParity U) := by
  classical
  refine ⟨fun p q h => ?_, fun φ v ht => ?_⟩
  · by_cases hp : N.IsRegion p.1 p.2
    · have hq := (N.isRegion_iff_of_patch h).1 hp
      have e : (Quotient.mk _ ⟨p, hp⟩ : N.PatchClass) = Quotient.mk _ ⟨q, hq⟩ := Quotient.sound h
      rw [patchParity, dif_pos hp, patchParity, dif_pos hq, e]
    · rw [patchParity, dif_neg hp, patchParity,
        dif_neg fun hq => hp ((N.isRegion_iff_of_patch h).2 hq)]
  · have hpair : ∀ p : {p : CellFlag x × ℕ // N.IsTrace p.1 p.2},
        N.patchParity U p.1 + N.patchParity U (p.1.1, p.1.2 + 1) =
          if U (N.traceEnd p false) ^^ U (N.traceEnd p true) then 1 else 0 := by
      intro p
      have hval : ∀ j, N.patchParity U (traceSide p.1 j) =
          if U (N.traceEnd p j) then 1 else 0 := fun j =>
        dif_pos (N.isRegion_traceSide p.2 j)
      have h : N.patchParity U p.1 + N.patchParity U (p.1.1, p.1.2 + 1) =
          N.patchParity U (traceSide p.1 false) + N.patchParity U (traceSide p.1 true) := by
        rcases Nat.mod_two_eq_zero_or_one p.1.2 with h | h <;> simp [traceSide, h, add_comm]
      rw [h, hval, hval]
      cases U (N.traceEnd p false) <;> cases U (N.traceEnd p true) <;> rfl
    have e₁ := hpair ⟨(φ, v), ht⟩
    have e₂ := hpair ⟨N.twin (φ, v), N.isTrace_twin ht⟩
    dsimp only at e₁ e₂
    rw [add_assoc (_ + _), e₁, e₂]
    obtain ⟨k, hk, hk'⟩ := N.exists_linePend ⟨(φ, v), ht⟩
    set ℓ : N.LineClass := Quotient.mk _ ⟨(φ, v), ht⟩
    rw [← N.traceEnd_congr (q := ⟨(φ, v), ht⟩) hk, ← N.traceEnd_congr (q := ⟨(φ, v), ht⟩) hk,
      ← N.traceEnd_congr (q := ⟨N.twin (φ, v), N.isTrace_twin ht⟩) hk',
      ← N.traceEnd_congr (q := ⟨N.twin (φ, v), N.isTrace_twin ht⟩) hk']
    have h := hU ℓ
    revert h
    cases k <;> simp only [Bool.not_false, Bool.not_true] <;>
      cases U (N.traceEnd (N.lineTrace ℓ false) false) <;>
      cases U (N.traceEnd (N.lineTrace ℓ false) true) <;>
      cases U (N.traceEnd (N.lineTrace ℓ true) false) <;>
      cases U (N.traceEnd (N.lineTrace ℓ true) true) <;> decide

variable (hexact : ∀ c : τ → Fin 4 → Fin 4 → ZMod 2, IsEdgeCocycle g c → IsExactCocycle g c)

include hexact

/-- Some colour of the cells changes at every region. -/
theorem exists_sideColour : ∃ col : Quotient N.cellSetoid → Bool, ∀ φ h, N.IsRegion φ h →
    col (Quotient.mk _ (sideNode (φ, h) true)) ≠ col (Quotient.mk _ (sideNode (φ, h) false)) := by
  obtain ⟨col, hcol⟩ := N.exists_cellColour hexact (U := fun _ => 1)
    ⟨fun _ _ _ => rfl, fun _ _ _ => (by decide : (1 + 1 + 1 + 1 : ZMod 2) = 0)⟩
  refine ⟨fun z => decide (col z = 1), fun φ h hr => ?_⟩
  show decide (col _ = 1) ≠ decide (col _ = 1)
  have := hcol φ h hr
  revert this
  generalize col (Quotient.mk _ (sideNode (φ, h) true)) = a
  generalize col (Quotient.mk _ (sideNode (φ, h) false)) = b
  exact (by decide : ∀ a b : ZMod 2, a + b = 1 → decide (a = 1) ≠ decide (b = 1)) a b

/-- A colour of the cells that changes at every region. -/
noncomputable def sideColour : Quotient N.cellSetoid → Bool := (N.exists_sideColour hexact).choose

/-- The cell of colour `b` beside a region. -/
noncomputable def regionCell (p : CellFlag x × ℕ) (b : Bool) : Quotient N.cellSetoid :=
  if N.sideColour hexact (Quotient.mk _ (sideNode p true)) = b then
    Quotient.mk _ (sideNode p true)
  else Quotient.mk _ (sideNode p false)

/-- The two cells beside a region differ in colour. -/
theorem sideColour_ne {p : CellFlag x × ℕ} (hp : N.IsRegion p.1 p.2) (up : Bool) :
    N.sideColour hexact (Quotient.mk _ (sideNode p (!up))) =
      !N.sideColour hexact (Quotient.mk _ (sideNode p up)) := by
  have h := (N.exists_sideColour hexact).choose_spec p.1 p.2 hp
  change N.sideColour hexact _ ≠ N.sideColour hexact _ at h
  cases up <;> simp only [Bool.not_false, Bool.not_true] <;> revert h <;>
    cases N.sideColour hexact (Quotient.mk _ (sideNode p true)) <;>
    cases N.sideColour hexact (Quotient.mk _ (sideNode p false)) <;> simp

/-- The cell of a colour beside a region. -/
theorem regionCell_sideColour {p : CellFlag x × ℕ} (hp : N.IsRegion p.1 p.2) (up : Bool) :
    N.regionCell hexact p (N.sideColour hexact (Quotient.mk _ (sideNode p up))) =
      Quotient.mk _ (sideNode p up) := by
  have h := N.sideColour_ne hexact hp false
  unfold regionCell
  cases up
  · rw [if_neg fun e => ?_]
    rw [Bool.not_false] at h
    rw [h] at e
    exact Bool.not_ne_self _ e
  · exact if_pos rfl

/-- A patch has one pair of cells. -/
theorem regionCell_congr {p q : CellFlag x × ℕ} (h : N.patchSetoid p q) (b : Bool) :
    N.regionCell hexact p b = N.regionCell hexact q b := by
  induction h with
  | refl p => rfl
  | symm p q _ ih => exact ih.symm
  | trans p q r _ _ ih ih' => exact ih.trans ih'
  | rel p q h =>
    obtain ⟨hp, hq, σ, hσ⟩ : N.IsRegion p.1 p.2 ∧ N.IsRegion q.1 q.2 ∧
        ∃ σ : Bool → Bool, ∀ up, (Quotient.mk _ (sideNode p up) : Quotient N.cellSetoid) =
          Quotient.mk _ (sideNode q (σ up)) := by
      rcases h with h | h | h
      · exact ⟨(isRegion_of_endStep h).1, (isRegion_of_endStep h).2, id,
          fun up => Quotient.sound (N.sideNode_endStep h up)⟩
      · exact ⟨(isRegion_of_sideStep h).1, (isRegion_of_sideStep h).2,
          fun up => if p.1.sideFlip.corner = p.1.corner then up else !up,
          fun up => Quotient.sound (N.sideNode_sideStep h up)⟩
      · exact ⟨(isRegion_of_sheetStep h).1, (isRegion_of_sheetStep h).2, id,
          fun up => Quotient.sound (N.sideNode_sheetStep h up)⟩
    obtain ⟨up, rfl⟩ : ∃ up, N.sideColour hexact (Quotient.mk _ (sideNode p up)) = b := by
      by_cases h : N.sideColour hexact (Quotient.mk _ (sideNode p true)) = b
      · exact ⟨true, h⟩
      · refine ⟨false, ?_⟩
        have e := N.sideColour_ne hexact hp true
        rw [Bool.not_true] at e
        rw [e]
        revert h
        cases N.sideColour hexact (Quotient.mk _ (sideNode p true)) <;> cases b <;> simp
    rw [N.regionCell_sideColour hexact hp up, hσ up, N.regionCell_sideColour hexact hq]

omit hexact

variable (hsurf : IsExactSurface (endPerm x) (sidePerm x) (g.sheetPerm hx))

include hsurf

/-- **A trace curve disconnects**: some colouring of the patches changes across it alone. -/
theorem exists_separation (p : {p : CellFlag x × ℕ // N.IsTrace p.1 p.2}) :
    ∃ χ : N.PatchClass → Bool, (∀ j, χ (N.traceEnd p j) = j) ∧
      ∀ q, ¬ N.traceSetoid p.1 q.1 → χ (N.traceEnd q false) = χ (N.traceEnd q true) := by
  classical
  let lam : CellFlag x → ℕ → Multiplicative (ZMod 2) := fun φ v =>
    Multiplicative.ofAdd (if N.traceSetoid p.1 (φ, v) then 1 else 0)
  have hinv : ∀ a : Multiplicative (ZMod 2), a⁻¹ = a := by decide
  have hlam : ∀ {r s : CellFlag x × ℕ}, N.TraceStep r s → lam r.1 r.2 = lam s.1 s.2 :=
    fun {r s} h => by
      have e : N.traceSetoid p.1 (r.1, r.2) ↔ N.traceSetoid p.1 (s.1, s.2) :=
        ⟨fun h' => Setoid.trans' _ h' (Relation.EqvGen.rel _ _ h),
          fun h' => Setoid.trans' _ h' (Setoid.symm' _ (Relation.EqvGen.rel _ _ h))⟩
      simp only [lam, e]
  have hcross : ∀ {a b : CellFlag x → Bool} {φ : CellFlag x} {v : ℕ},
      Surrounds φ a b v → Surrounds φ a b (v + 1) → CrossesSide φ a b v := fun h h' => by
    unfold CrossesSide
    unfold Surrounds at h h'
    omega
  obtain ⟨q, hend, hside, hsheet, hsucc⟩ := N.exists_regionPotential hsurf lam (fun _ _ => 1)
    (fun _ => 1)
    (fun φ v h h' => by
      have hs := hlam (r := (φ, v)) (Or.inr (Or.inl ⟨hcross h h', rfl⟩))
      refine ⟨fun hc => ?_, fun hc => ?_⟩
      · rw [traceHeight, if_pos hc] at hs
        exact hs.symm
      · rw [traceHeight, if_neg hc] at hs
        dsimp only at hs
        rw [hinv]
        exact (congrArg (lam φ.sideFlip) (by omega)).trans hs.symm)
    (fun φ v h h' => (hlam (r := (φ, v)) (Or.inr (Or.inr ⟨hcross h h', rfl⟩))).symm)
    (fun φ v h h' => by
      rw [mul_one, one_mul]
      exact hlam (r := (φ, v)) (Or.inl ⟨hcross h h', rfl⟩))
    (fun _ => rfl) (fun _ => rfl) (fun _ => by simp)
  simp only [mul_one] at hend
  have hq : ∀ r s, N.patchSetoid r s → q r.1 r.2 = q s.1 s.2 := by
    intro r s h
    induction h with
    | rel r s h =>
      obtain ⟨φ, v⟩ := r
      rcases h with ⟨hs, rfl⟩ | ⟨hs, rfl⟩ | ⟨hs, rfl⟩ <;> dsimp only at hs ⊢
      · rw [hend φ v hs]
      · rw [hside φ v hs]
      · rw [hsheet φ v hs]
    | refl r => rfl
    | symm r s _ ih => exact ih.symm
    | trans r s w _ _ ih ih' => exact ih.trans ih'
  let c := q (traceSide p.1 false).1 (traceSide p.1 false).2
  refine ⟨Quotient.lift (fun r => decide (q r.1.1 r.1.2 ≠ c)) fun r s h => by
    simp only [hq _ _ h], fun j => ?_, fun r hr => ?_⟩
  · have hp : lam p.1.1 p.1.2 = Multiplicative.ofAdd 1 := by
      simp only [lam, if_pos (Setoid.refl' N.traceSetoid p.1)]
    have hs := hsucc p.1.1 p.1.2
    rw [hp] at hs
    show decide (q (traceSide p.1 j).1 (traceSide p.1 j).2 ≠ c) = j
    have key : ∀ a : Multiplicative (ZMod 2),
        a * Multiplicative.ofAdd 1 ≠ a ∧ a ≠ a * Multiplicative.ofAdd 1 := by decide
    rcases Nat.mod_two_eq_zero_or_one p.1.2 with h | h <;>
      cases j <;> simp [c, traceSide, h, hs, key]
  · have h1 : lam r.1.1 r.1.2 = 1 := by
      simp only [lam, if_neg hr, ofAdd_zero]
    have hs := hsucc r.1.1 r.1.2
    rw [h1, mul_one] at hs
    show decide (q (traceSide r.1 false).1 (traceSide r.1 false).2 ≠ c) =
      decide (q (traceSide r.1 true).1 (traceSide r.1 true).2 ≠ c)
    rcases Nat.mod_two_eq_zero_or_one r.1.2 with h | h <;> simp [traceSide, h, hs]

omit hsurf

/-- The component of a patch. -/
def patchWall : N.PatchClass → Quotient (flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx)) :=
  Quotient.lift (fun p => Quotient.mk _ p.1.1) fun _ _ h =>
    Quotient.sound (flagSetoid_of_patchSetoid h)

/-- Two patches are joined when a walk along lines leads from one to the other. -/
private def Joined (P Q : N.PatchClass) : Prop :=
  ∃ l, IsEdgeWalk (fun t : N.LineClass × Bool => N.traceEnd (N.lineTrace t.1 t.2)) P l Q

variable {N} in
private theorem Joined.trans {A B C : N.PatchClass} (h : N.Joined A B) (h' : N.Joined B C) :
    N.Joined A C := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨m, hm⟩ := h'
  exact ⟨l ++ m, hl.append hm⟩

/-- The patches at the two ends of a line are joined. -/
private theorem joined_traceEnd (p : {p : CellFlag x × ℕ // N.IsTrace p.1 p.2}) (j : Bool) :
    N.Joined (N.traceEnd p (!j)) (N.traceEnd p j) := by
  obtain ⟨k, hk, -⟩ := N.exists_linePend p
  refine ⟨[((Quotient.mk _ p, k), j)], ?_, ?_⟩
  · exact N.traceEnd_congr (q := p) hk (!j)
  · exact N.traceEnd_congr (q := p) hk j

/-- The patches of the regions at one flag are joined. -/
private theorem joined_column (φ : CellFlag x) (v w : ℕ) (hv : N.IsRegion φ v)
    (hw : N.IsRegion φ w) :
    N.Joined (Quotient.mk _ ⟨(φ, v), hv⟩) (Quotient.mk _ ⟨(φ, w), hw⟩) ∧
      N.Joined (Quotient.mk _ ⟨(φ, w), hw⟩) (Quotient.mk _ ⟨(φ, v), hv⟩) := by
  revert hv hw
  let mk : ∀ φ v, N.IsRegion φ v → N.PatchClass := fun φ v hv => Quotient.mk _ ⟨(φ, v), hv⟩
  have hsucc : ∀ φ v (hv : N.IsRegion φ v) (hv' : N.IsRegion φ (v + 1)),
      N.Joined (mk φ v hv) (mk φ (v + 1) hv') ∧ N.Joined (mk φ (v + 1) hv') (mk φ v hv) := by
    intro φ v hv hv'
    have ht : N.IsTrace φ v := ⟨hv.1, hv'.2.imp fun _ hs => hs⟩
    have e : ∀ j, N.traceEnd ⟨(φ, v), ht⟩ j =
        if decide (v % 2 = 1) = j then mk φ v hv else mk φ (v + 1) hv' := fun j => by
      by_cases hj : decide (v % 2 = 1) = j
      · rw [if_pos hj]
        exact congrArg (Quotient.mk _) (Subtype.ext (Prod.ext rfl (if_pos hj)))
      · rw [if_neg hj]
        exact congrArg (Quotient.mk _) (Subtype.ext (Prod.ext rfl (if_neg hj)))
    have h₁ := N.joined_traceEnd ⟨(φ, v), ht⟩ (decide (v % 2 = 1))
    have h₂ := N.joined_traceEnd ⟨(φ, v), ht⟩ (!decide (v % 2 = 1))
    rw [e, e, if_pos rfl, if_neg (Bool.not_ne_self _).symm] at h₁
    rw [Bool.not_not, e, e, if_pos rfl, if_neg (Bool.not_ne_self _).symm] at h₂
    exact ⟨h₂, h₁⟩
  wlog hvw : v ≤ w generalizing v w
  · exact fun hv hw => (this w v (by omega) hw hv).symm
  induction w, hvw using Nat.le_induction with
  | base => exact fun hv _ => ⟨⟨[], rfl⟩, ⟨[], rfl⟩⟩
  | succ w hvw ih =>
    intro hv hw
    have hw' : N.IsRegion φ w :=
      ⟨hv.1.imp fun _ h => h.trans hvw, hw.2.imp fun _ h => w.le_succ.trans h⟩
    exact ⟨(ih hv hw').1.trans (hsucc φ w hw' hw).1,
      (hsucc φ w hw' hw).2.trans (ih hv hw').2⟩

/-- The lines join neighbouring patches of a component. -/
theorem exists_walk_of_wall (P Q : N.PatchClass) (h : N.patchWall P = N.patchWall Q) :
    ∃ l, IsEdgeWalk (fun t : N.LineClass × Bool => N.traceEnd (N.lineTrace t.1 t.2)) P l Q := by
  let mk : ∀ φ v, N.IsRegion φ v → N.PatchClass := fun φ v hv => Quotient.mk _ ⟨(φ, v), hv⟩
  have hflag : ∀ φ v w (hv : N.IsRegion φ v) (hw : N.IsRegion φ w),
      N.Joined (mk φ v hv) (mk φ w hw) ∧ N.Joined (mk φ w hw) (mk φ v hv) := N.joined_column
  let T : Setoid (CellFlag x) :=
    { r := fun φ ψ => ∀ v w (hv : N.IsRegion φ v) (hw : N.IsRegion ψ w),
        N.Joined (mk φ v hv) (mk ψ w hw) ∧ N.Joined (mk ψ w hw) (mk φ v hv)
      iseqv := ⟨fun φ => hflag φ, fun h v w hv hw => (h w v hw hv).symm,
        fun {a b c} h h' v w hv hw => by
        have hb : N.IsRegion b (flagHeight (N.names 0) b) := ⟨⟨0, le_rfl⟩, 0, le_rfl⟩
        exact ⟨(h v _ hv hb).1.trans (h' _ w hb hw).1,
          (h' _ w hb hw).2.trans (h v _ hv hb).2⟩⟩ }
  have hstep : ∀ φ ψ v w (hv : N.IsRegion φ v) (hw : N.IsRegion ψ w),
      N.patchSetoid (φ, v) (ψ, w) → T φ ψ := fun φ ψ v w hv hw h a b ha hb => by
    have e : mk φ v hv = mk ψ w hw := Quotient.sound h
    refine ⟨Joined.trans (hflag φ a v ha hv).1 ?_, Joined.trans (hflag ψ b w hb hw).1 ?_⟩
    · rw [e]
      exact (hflag ψ w b hw hb).1
    · rw [← e]
      exact (hflag φ v a hv ha).1
  have hle : flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx) ≤ T := by
    refine flagSetoid_le (fun φ => ?_) (fun φ => ?_) fun φ => ?_
    · have hs : Surrounds φ N.piece N.arc (flagHeight N.piece φ) :=
        ⟨min_le_left _ _, le_max_left _ _⟩
      have hstp : N.EndStep (φ, flagHeight N.piece φ) (φ.endFlip, flagHeight N.piece φ) := ⟨hs, rfl⟩
      have hr := isRegion_of_endStep hstp
      rw [endPerm_apply]
      exact hstep φ φ.endFlip _ _ hr.1 hr.2 (Relation.EqvGen.rel _ _ (Or.inl hstp))
    · have hs : Surrounds φ N.piece N.point (flagHeight N.piece φ) :=
        ⟨min_le_left _ _, le_max_left _ _⟩
      have hstp : N.SideStep (φ, flagHeight N.piece φ)
          (φ.sideFlip, sideHeight φ (N.total φ) (flagHeight N.piece φ)) := ⟨hs, rfl⟩
      have hr := isRegion_of_sideStep hstp
      rw [sidePerm_apply]
      exact hstep φ φ.sideFlip _ _ hr.1 hr.2 (Relation.EqvGen.rel _ _ (Or.inr (Or.inl hstp)))
    · have hs : Surrounds φ N.arc N.point (flagHeight N.arc φ) :=
        ⟨min_le_left _ _, le_max_left _ _⟩
      have hstp : N.SheetStep (φ, flagHeight N.arc φ) (g.sheetFlip hx φ, flagHeight N.arc φ) :=
        ⟨hs, rfl⟩
      have hr := isRegion_of_sheetStep hstp
      rw [sheetPerm_apply]
      exact hstep φ (g.sheetFlip hx φ) _ _ hr.1 hr.2
        (Relation.EqvGen.rel _ _ (Or.inr (Or.inr hstp)))
  induction P using Quotient.inductionOn with
  | h p =>
    induction Q using Quotient.inductionOn with
    | h q => exact (hle (Quotient.exact h) p.1.2 q.1.2 p.2 q.2).1

/-- **The switched arrangement of a naming**, when the space and the surface of `x` are exact and
the twins lie in different components. -/
noncomputable def switched
    (hexact : ∀ c : τ → Fin 4 → Fin 4 → ZMod 2, IsEdgeCocycle g c → IsExactCocycle g c)
    (hsurf : IsExactSurface (endPerm x) (sidePerm x) (g.sheetPerm hx))
    (hne : ∀ p : CellFlag x × ℕ, N.IsTrace p.1 p.2 →
      ¬ flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx) (N.twin p).1 p.1) :
    SwitchedArrangement N.PatchClass N.LineClass (Quotient N.cellSetoid)
      (Quotient (flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx))) where
  pend ℓ k j := N.traceEnd (N.lineTrace ℓ k) j
  cell := Quotient.lift (fun p b => N.regionCell hexact p.1 b) fun _ _ h =>
    funext fun b => N.regionCell_congr hexact h b
  middle ℓ b := Quotient.mk _ (middleNode ℓ.out.1 b)
  middleSide ℓ k j :=
    N.sideColour hexact (Quotient.mk _ (middleNode (N.lineTrace ℓ k).1 j))
  cell_middleSide ℓ k j := by
    show N.regionCell hexact (traceSide (N.lineTrace ℓ k).1 j) _ = _
    unfold middleNode
    rw [N.regionCell_sideColour hexact (N.isRegion_traceSide (N.lineTrace ℓ k).2 j)]
    cases k
    · refine congrArg (Quotient.mk _) ?_
      cases j <;> rfl
    · refine Quotient.sound ?_
      have h := N.middleNode_twin ℓ.out.2 (!j)
      rw [Bool.not_not] at h
      cases j <;> exact h
  cell_outerSide ℓ k := by
    set p := N.lineTrace ℓ k
    have key : ∀ j, N.regionCell hexact (traceSide p.1 j)
        (!N.sideColour hexact (Quotient.mk _ (middleNode p.1 j))) =
          Quotient.mk _ (sideNode (traceSide p.1 j) (!decide (p.1.2 % 2 = 0))) := fun j => by
      unfold middleNode
      rw [← N.sideColour_ne hexact (N.isRegion_traceSide p.2 j),
        N.regionCell_sideColour hexact (N.isRegion_traceSide p.2 j)]
    show N.regionCell hexact (traceSide p.1 false) _ = N.regionCell hexact (traceSide p.1 true) _
    rw [key false, key true]
    refine congrArg (Quotient.mk _) ?_
    rcases Nat.mod_two_eq_zero_or_one p.1.2 with h | h <;>
      simp [sideNode, traceSide, h] <;> omega
  wall := N.patchWall
  wall_pend ℓ k j := rfl
  wall_ne ℓ h := hne ℓ.out.1 ℓ.out.2 (Quotient.exact h)
  connected := N.exists_walk_of_wall
  separates ℓ k := by
    obtain ⟨χ, hχ, hχ'⟩ := N.exists_separation hsurf (N.lineTrace ℓ k)
    refine ⟨χ, hχ, fun ℓ' k' hne' => hχ' _ fun h => hne' ?_⟩
    have hcur : ∀ m k, N.curveSetoid m.out.1 (N.lineTrace m k).1 := fun m k => by
      cases k
      · exact Setoid.refl' _ _
      · exact Relation.EqvGen.rel _ _ (Or.inr ⟨m.out.2, rfl⟩)
    have hle : ∀ {a b}, N.traceSetoid a b → N.curveSetoid a b := fun {a b} h => by
      induction h with
      | rel a b h => exact Relation.EqvGen.rel _ _ (Or.inl h)
      | refl a => exact Setoid.refl' _ _
      | symm a b _ ih => exact Setoid.symm' _ ih
      | trans a b c _ _ ih ih' => exact Setoid.trans' _ ih ih'
    obtain rfl : ℓ' = ℓ := by
      refine ((Quotient.out_eq ℓ').symm.trans (Eq.trans ?_ (Quotient.out_eq ℓ)))
      exact Quotient.sound (Setoid.trans' _ (hcur ℓ' k')
        (Setoid.trans' _ (Setoid.symm' _ (hle h)) (Setoid.symm' _ (hcur ℓ k))))
    refine Prod.ext rfl ?_
    by_contra hk
    have hk' : k' = !k := by cases k <;> cases k' <;> simp_all
    subst hk'
    have hf := flagSetoid_of_traceSetoid h
    have hn := hne (N.lineTrace ℓ' k).1 (N.lineTrace ℓ' k).2
    rw [N.twin_lineTrace] at hn
    exact hn (Setoid.symm' _ hf)
  exists_colour U hU := by
    obtain ⟨col, hcol⟩ := N.exists_cellColour hexact (N.isEvenParity_patchParity U hU)
    refine ⟨fun z => decide (col z = 1), fun P => ?_⟩
    induction P using Quotient.inductionOn with
    | h p =>
      have hs := hcol p.1.1 p.1.2 p.2
      rw [patchParity, dif_pos p.2] at hs
      show (decide (col (N.regionCell hexact p.1 true) = 1) ^^
        decide (col (N.regionCell hexact p.1 false) = 1)) = _
      revert hs
      have ht := N.sideColour_ne hexact p.2 true
      rw [Bool.not_true] at ht
      unfold regionCell
      generalize U (Quotient.mk _ p) = b
      generalize N.sideColour hexact (Quotient.mk _ (sideNode p.1 true)) = s
      rw [show (p.1.1, p.1.2) = p.1 from rfl]
      cases s
      · rw [if_neg (by decide : ¬(false = true)), if_pos rfl]
        generalize col (Quotient.mk _ (sideNode p.1 true)) = a
        generalize col (Quotient.mk _ (sideNode p.1 false)) = c
        revert a c
        cases b <;> decide
      · rw [if_pos rfl, if_neg (by decide : ¬(true = false))]
        generalize col (Quotient.mk _ (sideNode p.1 true)) = a
        generalize col (Quotient.mk _ (sideNode p.1 false)) = c
        revert a c
        cases b <;> decide

end Naming

end NormalSurfaces.Haken
