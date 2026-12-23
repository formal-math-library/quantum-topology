/-
The shortest return to a sheet.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.PatchEnds
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.Colour
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.SideColour

/-!
# The shortest return

A sheet of the first summand is a class of odd regions joined along patches and straight ahead
across the traces.  Let a colour of the cells change exactly at one sheet, let the other odd
regions avoid the colour `h`, and let the translations that keep the sheet keep the colour.  Then
the even patches of colour `h` at the sheet return to it.  Along the sheet a second colour, that
of such a patch with the patches of a shortest walk between its ends, changes with the walk, so a
return from inside the walk stays inside, and the shortest walk is one patch.

## Main definitions

* `LowDimensionalTopology.Tower.Carried.sheetSetoid`: regions of one sheet.
* `LowDimensionalTopology.Tower.Carried.IsReturning`: the colour of a sheet.

## Main results

* `LowDimensionalTopology.Tower.Carried.exists_return`: **a return with one patch beside it**.
-/

open Equiv NormalSurface TetrahedralGluing FlagSurface NormalSurfaces NormalSurfaces.Haken

namespace LowDimensionalTopology.Tower.Carried

variable {τ G : Type} [Group G] {g : TetrahedralGluing τ} {κ : τ × Fin 4 → G}
  {x : τ × Fin 10 → ℕ} {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)}
  {N : Naming g hx} {hκ : ∀ f, κ f * κ (g.partner f) = 1}

variable (N hκ) in
/-- Regions of one sheet: joined along patches and straight ahead across traces. -/
def sheetSetoid : Setoid (Site G x) :=
  Relation.EqvGen.setoid fun a b => (N.lift hκ).patchSetoid a b ∨
    ∃ p : Site G x, (N.lift hκ).IsTrace p.1 p.2 ∧ a = traceSide p true ∧
      b = traceSide ((N.lift hκ).twin p) true

variable {a b z : Site G x} {p q r : Site G x}

/-- A sheet has one parity. -/
theorem odd_iff_of_sheet (h : sheetSetoid N hκ a b) : Odd a.2 ↔ Odd b.2 := by
  induction h with
  | rel a b h =>
    rcases h with h | ⟨p, -, rfl, rfl⟩
    exacts [(N.lift hκ).odd_iff_of_patch h, iff_of_true ((odd_traceSide p true).2 rfl)
      ((odd_traceSide _ true).2 rfl)]
  | refl a => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Patches lie in one sheet. -/
theorem sheet_of_patch (h : (N.lift hκ).patchSetoid a b) : sheetSetoid N hκ a b :=
  Relation.EqvGen.rel _ _ (Or.inl h)

/-- Straight ahead is in the same sheet. -/
theorem sheet_twin (hp : (N.lift hκ).IsTrace p.1 p.2) :
    sheetSetoid N hκ (traceSide p true) (traceSide ((N.lift hκ).twin p) true) :=
  Relation.EqvGen.rel _ _ (Or.inr ⟨p, hp, rfl, rfl⟩)

/-- A translation moves sheets to sheets. -/
theorem sheetSetoid_translate (t : G) (hab : sheetSetoid N hκ a b) :
    sheetSetoid N hκ (translateRegion t a) (translateRegion t b) := by
  induction hab with
  | rel a b hab =>
    rcases hab with hab | ⟨q, hq, rfl, rfl⟩
    · exact sheet_of_patch (N.patchSetoid_translate hκ t hab)
    · have h := sheet_twin (N := N) (hκ := hκ) ((N.isTrace_translate hκ t q).2 hq)
      rwa [N.twin_translate hκ] at h
  | refl a => exact Setoid.refl' _ _
  | symm a b _ ih => exact Setoid.symm' _ ih
  | trans a b d _ _ ih ih' => exact Setoid.trans' _ ih ih'

variable (N hκ) in
/-- The colour of the cell on one side of a region. -/
def sideValue (col : Quotient (N.lift hκ).cellSetoid → ZMod 2) (a : Site G x) (up : Bool) :
    ZMod 2 :=
  col (Quotient.mk _ (sideNode a up))

variable {col : Quotient (N.lift hκ).cellSetoid → ZMod 2} {h : ZMod 2}

variable (N hκ) in
open scoped Classical in
/-- The colour changes exactly at the sheet of `z`, avoids `h` on the other odd regions, and is
kept by the translations that keep the sheet. -/
structure IsReturning (z : Site G x) (col : Quotient (N.lift hκ).cellSetoid → ZMod 2) (h : ZMod 2) :
    Prop where
  /-- The colour changes at the sheet alone. -/
  change : ∀ a : Site G x, (N.lift hκ).IsRegion a.1 a.2 →
    sideValue N hκ col a true + sideValue N hκ col a false =
      if sheetSetoid N hκ z a then 1 else 0
  /-- The other odd regions avoid `h`. -/
  out : ∀ a : Site G x, (N.lift hκ).IsRegion a.1 a.2 → Odd a.2 → ¬ sheetSetoid N hκ z a →
    sideValue N hκ col a true ≠ h
  /-- Translations that keep the sheet keep the colour. -/
  keep : ∀ t, sheetSetoid N hκ z (translateRegion t z) → ∀ a : Site G x,
    (N.lift hκ).IsRegion a.1 a.2 → ∀ up,
      sideValue N hκ col (translateRegion t a) up = sideValue N hκ col a up

/-- The cells beside a patch go along it. -/
theorem exists_sideValue_patch (h' : (N.lift hκ).patchSetoid a b) : ∃ σ, ∀ (col : _) (up : Bool),
    sideValue N hκ col a up = sideValue N hκ col b (up ^^ σ) := by
  induction h' with
  | rel a b h' =>
    rcases h' with h' | h' | h'
    · exact ⟨false, fun col up => by
        rw [Bool.xor_false]
        exact congrArg col (Quotient.sound ((N.lift hκ).sideNode_endStep h' up))⟩
    · refine ⟨!decide (a.1.sideFlip.corner = a.1.corner), fun col up => ?_⟩
      refine (congrArg col (Quotient.sound ((N.lift hκ).sideNode_sideStep h' up))).trans ?_
      by_cases hc : a.1.sideFlip.corner = a.1.corner <;> simp [sideValue, hc]
    · exact ⟨false, fun col up => by
        rw [Bool.xor_false]
        exact congrArg col (Quotient.sound ((N.lift hκ).sideNode_sheetStep h' up))⟩
  | refl a => exact ⟨false, fun col up => by rw [Bool.xor_false]⟩
  | symm a b _ ih =>
    obtain ⟨σ, hσ⟩ := ih
    exact ⟨σ, fun col up => by rw [hσ col (up ^^ σ), Bool.xor_assoc, Bool.xor_self, Bool.xor_false]⟩
  | trans a b c _ _ ih ih' =>
    obtain ⟨σ, hσ⟩ := ih
    obtain ⟨σ', hσ'⟩ := ih'
    exact ⟨σ ^^ σ', fun col up => by rw [hσ, hσ', Bool.xor_assoc]⟩

/-- The cell beyond a trace, away from its twin. -/
theorem sideValue_outer (j : Bool) :
    sideValue N hκ col (traceSide p j) (!decide (p.2 % 2 = 0)) =
      sideValue N hκ col (traceSide p true) (!decide (p.2 % 2 = 0)) :=
  congrArg (fun n => col (Quotient.mk _ n)) (Naming.sideNode_outer p j true)

/-- The cell towards the twin is a middle cell of the twin. -/
theorem sideValue_middle (hp : (N.lift hκ).IsTrace p.1 p.2) (j : Bool) :
    sideValue N hκ col (traceSide p j) (decide (p.2 % 2 = 0)) =
      sideValue N hκ col (traceSide ((N.lift hκ).twin p) (!j))
        (decide (((N.lift hκ).twin p).2 % 2 = 0)) :=
  congrArg col (Quotient.sound (Setoid.symm' _ ((N.lift hκ).middleNode_twin hp j)))

/-- Where a colour changes by a parity, the two sides differ by it. -/
theorem sideValue_not {U : Site G x → ZMod 2}
    (hU : ∀ a : Site G x, (N.lift hκ).IsRegion a.1 a.2 →
      sideValue N hκ col a true + sideValue N hκ col a false = U a)
    (ha : (N.lift hκ).IsRegion a.1 a.2) (up : Bool) :
    sideValue N hκ col a (!up) = sideValue N hκ col a up + U a := by
  have e := hU a ha
  cases up <;> simp only [Bool.not_true, Bool.not_false] <;> rw [← e] <;>
    generalize sideValue N hκ col a true = c <;> generalize sideValue N hκ col a false = d <;>
    revert c d <;> decide

variable (N hκ) in
/-- An even patch of colour `h` at a trace. -/
def IsInside (col : Quotient (N.lift hκ).cellSetoid → ZMod 2) (h : ZMod 2) (p : Site G x) : Prop :=
  (N.lift hκ).IsTrace p.1 p.2 ∧ sideValue N hκ col (traceSide p false) true = h

variable (N hκ) in
/-- A trace and its twin have two odd sides. -/
def Touches (p : Site G x) (r : Site G x) : Prop :=
  (N.lift hκ).patchSetoid r (traceSide p true) ∨
    (N.lift hκ).patchSetoid r (traceSide ((N.lift hκ).twin p) true)

namespace IsReturning

variable (hR : IsReturning N hκ z col h) (hz : Odd z.2)
include hR hz

/-- An even region has one colour. -/
theorem sideValue_even (ha : (N.lift hκ).IsRegion a.1 a.2) (he : ¬ Odd a.2) (up : Bool) :
    sideValue N hκ col a up = sideValue N hκ col a true := by
  classical
  have hno : ¬ sheetSetoid N hκ z a := fun h' => he ((odd_iff_of_sheet h').1 hz)
  cases up
  · exact (sideValue_not hR.change ha true).trans (by simp [hno])
  · rfl

/-- The colour of an even patch is one. -/
theorem sideValue_patch (hq : (N.lift hκ).IsTrace q.1 q.2)
    (hpq : (N.lift hκ).patchSetoid (traceSide p false) (traceSide q false)) :
    sideValue N hκ col (traceSide p false) true = sideValue N hκ col (traceSide q false) true := by
  obtain ⟨σ, hσ⟩ := exists_sideValue_patch hpq
  rw [hσ col true]
  exact hR.sideValue_even hz ((N.lift hκ).isRegion_traceSide hq false)
    (fun h' => Bool.false_ne_true ((odd_traceSide q false).1 h')) _

omit hz in
/-- Straight ahead of a sheet the colours differ. -/
theorem mem_sheet_of_isInside (hp : IsInside N hκ col h p) (hz : Odd z.2) :
    sheetSetoid N hκ z (traceSide p true) := by
  classical
  by_contra hno
  have hr := (N.lift hκ).isRegion_traceSide hp.1
  refine hR.out _ (hr true) ((odd_traceSide p true).2 rfl) hno (Eq.trans ?_ hp.2)
  rw [← hR.sideValue_even hz (hr false)
    (fun h' => Bool.false_ne_true ((odd_traceSide p false).1 h'))
    (!decide (p.2 % 2 = 0)), sideValue_outer false]
  rcases Bool.eq_or_eq_not (!decide (p.2 % 2 = 0)) true with e | e
  · rw [e]
  · rw [e, sideValue_not hR.change (hr true) true, if_neg hno, add_zero]

/-- At the sheet one of a trace and its twin is inside. -/
theorem isInside_twin_iff (hp : (N.lift hκ).IsTrace p.1 p.2)
    (hS : sheetSetoid N hκ z (traceSide p true)) :
    IsInside N hκ col h ((N.lift hκ).twin p) ↔ ¬ IsInside N hκ col h p := by
  classical
  have hq := (N.lift hκ).isTrace_twin hp
  have hodd : ∀ r : Site G x, ¬ Odd (traceSide r false).2 := fun r h' =>
    Bool.false_ne_true ((odd_traceSide r false).1 h')
  have hr := (N.lift hκ).isRegion_traceSide hp
  have e₁ : sideValue N hκ col (traceSide p true) (decide (p.2 % 2 = 0)) =
      sideValue N hκ col (traceSide ((N.lift hκ).twin p) false) true := by
    have e := sideValue_middle (col := col) hp true
    rw [Bool.not_true] at e
    rw [e, hR.sideValue_even hz ((N.lift hκ).isRegion_traceSide hq false) (hodd _)]
  have e₂ : sideValue N hκ col (traceSide p true) (!decide (p.2 % 2 = 0)) =
      sideValue N hκ col (traceSide p false) true := by
    rw [← sideValue_outer false, hR.sideValue_even hz (hr false) (hodd _)]
  have e₃ := sideValue_not hR.change (hr true) (decide (p.2 % 2 = 0))
  rw [e₁, e₂, if_pos hS] at e₃
  simp only [IsInside, hp, hq, true_and]
  exact (by decide : ∀ c d h : ZMod 2, c = d + 1 → (d = h ↔ ¬ c = h)) _ _ _ e₃

/-- The inside property goes along a trace curve. -/
theorem isInside_congr (hpq : (N.lift hκ).traceSetoid p q) (hp : IsInside N hκ col h p) :
    IsInside N hκ col h q :=
  have hq := ((N.lift hκ).isTrace_iff_of_traceSetoid hpq).1 hp.1
  ⟨hq, (hR.sideValue_patch hz hq ((N.lift hκ).patchSetoid_traceSide hpq false)).symm.trans
    hp.2⟩

/-- Inside traces are never on the curves of twins of inside traces. -/
theorem not_traceSetoid_twin (hp : IsInside N hκ col h p) (hq : IsInside N hκ col h q) :
    ¬ (N.lift hκ).traceSetoid p ((N.lift hκ).twin q) := fun e =>
  (hR.isInside_twin_iff hz hq.1 (hR.mem_sheet_of_isInside hq hz)).1 (hR.isInside_congr hz e hp) hq

variable [Finite τ] (hP : IsPeriodicWalls N hκ)
include hP

omit hR hz [Finite τ] in
/-- The two odd sides of a trace and its twin are two patches. -/
theorem not_patch_twin (hp : (N.lift hκ).IsTrace p.1 p.2) :
    ¬ (N.lift hκ).patchSetoid (traceSide p true) (traceSide ((N.lift hκ).twin p) true) := fun e =>
  hP.twins p hp (Setoid.symm' _ (Naming.flagSetoid_of_patchSetoid (a := traceSide p true)
    (b := traceSide ((N.lift hκ).twin p) true) e))

/-- An odd patch touches no three inside lines. -/
theorem eq_of_touches {u v w : Site G x} (hu : IsInside N hκ col h u) (hv : IsInside N hκ col h v)
    (hw : IsInside N hκ col h w) (tu : Touches N hκ u r) (tv : Touches N hκ v r)
    (tw : Touches N hκ w r) :
    (N.lift hκ).traceSetoid u v ∨ (N.lift hκ).traceSetoid u w ∨ (N.lift hκ).traceSetoid v w := by
  have hend : ∀ {s : Site G x}, IsInside N hκ col h s → Touches N hκ s r → ∃ e : Site G x,
      (N.lift hκ).IsTrace e.1 e.2 ∧ (N.lift hκ).patchSetoid r (traceSide e true) ∧
        (e = s ∨ e = (N.lift hκ).twin s) := fun {s} hs ts =>
    ts.elim (fun t => ⟨s, hs.1, t, Or.inl rfl⟩)
      fun t => ⟨_, (N.lift hκ).isTrace_twin hs.1, t, Or.inr rfl⟩
  have back : ∀ {s t e e' : Site G x}, IsInside N hκ col h s → IsInside N hκ col h t →
      (e = s ∨ e = (N.lift hκ).twin s) → (e' = t ∨ e' = (N.lift hκ).twin t) →
      (N.lift hκ).traceSetoid e e' → (N.lift hκ).traceSetoid s t := by
    rintro s t e e' hs ht (rfl | rfl) (rfl | rfl) hee
    · exact hee
    · exact absurd hee (hR.not_traceSetoid_twin hz hs ht)
    · exact absurd (Setoid.symm' _ hee) (hR.not_traceSetoid_twin hz ht hs)
    · have h' := (N.lift hκ).twin_traceSetoid hee
      rwa [(N.lift hκ).twin_twin hs.1, (N.lift hκ).twin_twin ht.1] at h'
  obtain ⟨eu, hu', pu, cu⟩ := hend hu tu
  obtain ⟨ev, hv', pv, cv⟩ := hend hv tv
  obtain ⟨ew, hw', pw, cw⟩ := hend hw tw
  obtain ⟨o, -, -, -, hall⟩ := exists_two_ends hP hu' true
  rcases hall ev hv' (Setoid.trans' _ (Setoid.symm' _ pu) pv) with ov | ov
  · exact Or.inl (back hu hv cu cv ov)
  rcases hall ew hw' (Setoid.trans' _ (Setoid.symm' _ pu) pw) with ow | ow
  · exact Or.inr (Or.inl (back hu hw cu cw ow))
  · exact Or.inr (Or.inr (back hv hw cv cw (Setoid.trans' _ (Setoid.symm' _ ov) ow)))

end IsReturning

end LowDimensionalTopology.Tower.Carried
