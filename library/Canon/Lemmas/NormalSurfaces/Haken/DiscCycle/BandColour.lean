/-
The colours beside a band.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.MiddleColour
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.PeriodicSide

/-!
# The colours beside a band

Let a parity of regions, one on patches, change exactly at two twin trace curves of one
component.  Colour the cells so that they differ at a region by the parity.  Read on the chosen
side of the surface, with the parity added where the middles of the two curves are chosen, it is
one on the component.  So the parity lies on opposite sides of twins at the curves, and a trace
inside whose middle has the colour of their middles has its twin inside.

## Main results

* `NormalSurfaces.Haken.Naming.middleSign_eq`: middles of one colour are chosen alike.
* `NormalSurfaces.Haken.Naming.band_fold`: opposite sides at the ends.
* `NormalSurfaces.Haken.Naming.band_twin`: twins inside.
-/

open NormalSurface TetrahedralGluing FlagSurface

namespace NormalSurfaces.Haken.Naming

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} {N : Naming g hx}

/-- The twin of a trace is beside it in a component, when one pair is. -/
theorem flagSetoid_twin_of_traceSetoid {p a : CellFlag x × ℕ}
    (hwall : flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx) (N.twin p).1 p.1)
    (h : N.traceSetoid p a) :
    flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx) p.1 a.1 ∧
      flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx) p.1 (N.twin a).1 :=
  ⟨flagSetoid_of_traceSetoid h,
    Setoid.trans' _ (Setoid.symm' _ hwall) (flagSetoid_of_traceSetoid (N.twin_traceSetoid h))⟩

variable (hexact : ∀ c : τ → Fin 4 → Fin 4 → ZMod 2, IsEdgeCocycle g c → IsExactCocycle g c)
  {u : τ → Fin 4 → ZMod 2}

/-- **Middles of one colour in one component are chosen alike.** -/
theorem middleSign_eq (hu : IsVertexColour g x u) {p q : CellFlag x × ℕ}
    (hp : N.IsTrace p.1 p.2) (hq : N.IsTrace q.1 q.2)
    (hW : flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx) p.1 q.1)
    (hm : middleColour u q = middleColour u p) :
    N.middleSign hexact q = N.middleSign hexact p := by
  let gap : Column τ × ℕ × ℕ → ZMod 2 := fun c => u c.1.edge.1.1 c.1.edge.1.2.1 + c.2.1
  let D : Column τ × ℕ × ℕ → ZMod 2 := fun c =>
    (if N.sideColour hexact (Quotient.mk _ c) then 1 else 0) + gap c
  have hDc : ∀ {c c'}, N.cellSetoid c c' → D c = D c' := fun {c c'} h => by
    show _ + gap c = _ + gap c'
    rw [show gap c = gap c' from gapColour_congr hu h, Quotient.sound h]
  have hup : ∀ {r : CellFlag x × ℕ}, N.IsRegion r.1 r.2 → ∀ up,
      D (sideNode r up) = D (sideNode r true) := by
    intro r hr up
    cases up
    · have h := N.sideColour_ne hexact hr true
      rw [Bool.not_true] at h
      show _ + gap _ = _ + gap _
      rw [h, show gap (sideNode r true) = gap (sideNode r false) + 1 by
        simp only [gap, sideNode, if_true, Bool.false_eq_true, if_false, Nat.cast_add,
          Nat.cast_one, add_assoc]]
      generalize gap (sideNode r false) = b
      cases N.sideColour hexact (Quotient.mk _ (sideNode r true)) <;> revert b <;> decide
    · rfl
  let F : CellFlag x × ℕ → ZMod 2 := fun r => D (sideNode r true)
  have hFpatch : ∀ a b, N.patchSetoid a b → F a = F b := by
    intro a b h
    induction h with
    | rel a b h =>
      rcases h with h | h | h
      · exact hDc (N.sideNode_endStep h true)
      · exact (hDc (N.sideNode_sideStep h true)).trans (hup (isRegion_of_sideStep h).2 _)
      · exact hDc (N.sideNode_sheetStep h true)
    | refl a => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hFside : ∀ (a : CellFlag x × ℕ), N.IsTrace a.1 a.2 → ∀ i j,
      F (traceSide a i) = F (traceSide a j) := fun a ha i j => by
    show D _ = D _
    rw [← hup (N.isRegion_traceSide ha i) (!decide (a.2 % 2 = 0)),
      ← hup (N.isRegion_traceSide ha j) (!decide (a.2 % 2 = 0)), sideNode_outer a i j]
  have hFmid : ∀ (a : CellFlag x × ℕ), N.IsTrace a.1 a.2 → F (traceSide a false) =
      (if N.middleSign hexact a then 1 else 0) + middleColour u a := fun a ha => by
    show D _ = _
    rw [← hup (N.isRegion_traceSide ha false) (decide (a.2 % 2 = 0)), middleColour_eq_gapColour]
    rfl
  have h := eq_on_component hFpatch (φ₀ := p.1) (fun φ v _ hv => by
      have h' := hFside (φ, v) hv (decide (v % 2 = 1)) (!decide (v % 2 = 1))
      rwa [traceSide_lower, traceSide_upper] at h')
    (N.isRegion_traceSide hp false) (N.isRegion_traceSide hq false)
    (Setoid.refl' _ _) hW
  rw [hFmid p hp, hFmid q hq, hm, add_left_inj] at h
  revert h
  cases N.middleSign hexact p <;> cases N.middleSign hexact q <;> simp

include hexact

/-- The colour on the chosen side with the parity is one on the component. -/
theorem exists_plusColour_add {p : CellFlag x × ℕ}
    (hp : N.IsTrace p.1 p.2) {U : CellFlag x × ℕ → Bool}
    (hpatch : ∀ a b, N.patchSetoid a b → U a = U b)
    (hjump : ∀ a, N.IsTrace a.1 a.2 →
      (jumpsIn U a ↔ N.traceSetoid p a ∨ N.traceSetoid (N.twin p) a)) :
    ∃ col : Quotient N.cellSetoid → ZMod 2,
      (∀ φ h, N.IsRegion φ h → col (Quotient.mk _ (sideNode (φ, h) true)) +
        col (Quotient.mk _ (sideNode (φ, h) false)) = if U (φ, h) then 1 else 0) ∧
      ∀ r s, N.IsRegion r.1 r.2 → N.IsRegion s.1 s.2 →
        flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx) p.1 r.1 →
        flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx) p.1 s.1 →
        N.plusColour hexact col r + (if N.middleSign hexact p && U r then 1 else 0) =
          N.plusColour hexact col s + if N.middleSign hexact p && U s then 1 else 0 := by
  have htwin : ∀ a, N.IsTrace a.1 a.2 → (jumpsIn U a ↔ jumpsIn U (N.twin a)) := fun a ha => by
    rw [hjump a ha, hjump _ (N.isTrace_twin ha)]
    constructor
    · rintro (h | h)
      · exact Or.inr (N.twin_traceSetoid h)
      · exact Or.inl (by simpa only [N.twin_twin hp] using N.twin_traceSetoid h)
    · rintro (h | h)
      · exact Or.inr (by simpa only [N.twin_twin ha] using N.twin_traceSetoid h)
      · exact Or.inl (by
          simpa only [N.twin_twin hp, N.twin_twin ha] using N.twin_traceSetoid h)
  let U₂ : CellFlag x × ℕ → ZMod 2 := fun r => if U r then 1 else 0
  have heven : N.IsEvenParity U₂ := by
    refine ⟨fun a b h => by simp only [U₂, hpatch a b h], fun φ v hv => ?_⟩
    have h := htwin (φ, v) hv
    simp only [jumpsIn] at h
    simp only [U₂]
    revert h
    cases U (φ, v) <;> cases U (φ, v + 1) <;> cases U (N.twin (φ, v)) <;>
      cases U ((N.twin (φ, v)).1, (N.twin (φ, v)).2 + 1) <;> simp <;> decide
  obtain ⟨col, hcol⟩ := N.exists_cellColour hexact heven
  refine ⟨col, hcol, fun r s hr hs hWr hWs => ?_⟩
  refine eq_on_component (F := fun r => N.plusColour hexact col r +
    if N.middleSign hexact p && U r then 1 else 0) (fun a b h => ?_) (fun φ v _ hv => ?_)
    hr hs hWr hWs
  · simp only [N.plusColour_congr hexact col h, hpatch a b h]
  have h := N.plusColour_cross hexact col hcol (p := (φ, v)) hv (decide (v % 2 = 1))
  rw [traceSide_lower, traceSide_upper] at h
  have hj := hjump (φ, v) hv
  unfold jumpsIn at hj
  simp only [U₂] at h
  by_cases hend : U (φ, v) = U (φ, v + 1)
  · simp only [hend, CharTwo.add_self_eq_zero, ite_self] at h
    simp only [CharTwo.add_eq_zero.1 h, hend]
  · have hm : N.middleSign hexact (φ, v) = N.middleSign hexact p := by
      rcases hj.1 hend with e | e
      · exact (middleSign_congr hexact e).symm
      · exact ((middleSign_congr hexact e).symm).trans (N.middleSign_twin hexact hp)
    rw [hm] at h
    revert h hend
    generalize N.plusColour hexact col (φ, v) = c
    generalize N.plusColour hexact col (φ, v + 1) = c'
    cases N.middleSign hexact p <;> cases U (φ, v) <;> cases U (φ, v + 1) <;> revert c c' <;>
      decide

/-- **The band is on opposite sides of twins at its ends.** -/
theorem band_fold {p : CellFlag x × ℕ} (hp : N.IsTrace p.1 p.2)
    (hwall : flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx) (N.twin p).1 p.1)
    {U : CellFlag x × ℕ → Bool} (hpatch : ∀ a b, N.patchSetoid a b → U a = U b)
    (hjump : ∀ a, N.IsTrace a.1 a.2 →
      (jumpsIn U a ↔ N.traceSetoid p a ∨ N.traceSetoid (N.twin p) a))
    {a : CellFlag x × ℕ} (ha : N.IsTrace a.1 a.2) (hja : jumpsIn U a) {j : Bool}
    (hj : U (traceSide a j) = true) : U (traceSide (N.twin a) (!j)) = true := by
  obtain ⟨col, hcol, hZ⟩ := exists_plusColour_add hexact hp hpatch hjump
  have hWa : flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx) p.1 a.1 ∧
      flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx) p.1 (N.twin a).1 := by
    rcases (hjump a ha).1 hja with e | e
    · exact flagSetoid_twin_of_traceSetoid hwall e
    · have e' := N.twin_traceSetoid e
      rw [N.twin_twin hp] at e'
      obtain ⟨h₁, h₂⟩ := flagSetoid_twin_of_traceSetoid hwall e'
      rw [N.twin_twin ha] at h₂
      exact ⟨h₂, h₁⟩
  have hja' : jumpsIn U (N.twin a) := by
    refine (hjump _ (N.isTrace_twin ha)).2 (((hjump a ha).1 hja).elim (fun e => Or.inr ?_)
      fun e => Or.inl ?_)
    · exact N.twin_traceSetoid e
    · simpa only [N.twin_twin hp] using N.twin_traceSetoid e
  obtain ⟨i, hi, hi'⟩ : ∃ i, U (traceSide (N.twin a) i) = true ∧
      U (traceSide (N.twin a) (!i)) = false :=
    ⟨_, hja'.mem_presentSide⟩
  have hj' : U (traceSide a (!j)) = false := by
    have := (jumpsIn_iff U a j).1 hja
    rw [hj] at this
    exact Bool.eq_false_iff.2 (Ne.symm this)
  have hz := hZ _ _ (N.isRegion_traceSide ha j) (N.isRegion_traceSide (N.isTrace_twin ha) i)
    hWa.1 hWa.2
  rw [hj, hi, add_left_inj] at hz
  have h := N.band_side hexact col (U := fun r => if U r then 1 else 0) hcol ha (i := i) (j := j)
    (by rw [if_pos hj])
    (by rw [hj', if_neg Bool.false_ne_true]) (by rw [if_pos hi])
    (by rw [hi', if_neg Bool.false_ne_true]) hz
  exact h ▸ hi

/-- **The twin of a trace inside is inside**, if their middles have the colour of those of the
ends. -/
theorem band_twin (hu : IsVertexColour g x u) {p : CellFlag x × ℕ} (hp : N.IsTrace p.1 p.2)
    {U : CellFlag x × ℕ → Bool} (hpatch : ∀ a b, N.patchSetoid a b → U a = U b)
    (hjump : ∀ a, N.IsTrace a.1 a.2 →
      (jumpsIn U a ↔ N.traceSetoid p a ∨ N.traceSetoid (N.twin p) a))
    {a : CellFlag x × ℕ} (ha : N.IsTrace a.1 a.2) (hm : middleColour u a = middleColour u p)
    (hWa : flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx) p.1 a.1)
    (hWa' : flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx) p.1 (N.twin a).1)
    (hno : ¬ jumpsIn U a) (hin : U a = true) :
    ¬ jumpsIn U (N.twin a) ∧ U (N.twin a) = true := by
  obtain ⟨col, hcol, hZ⟩ := exists_plusColour_add hexact hp hpatch hjump
  have hno' : ¬ jumpsIn U (N.twin a) := fun h => by
    refine hno ((hjump a ha).2 (((hjump _ (N.isTrace_twin ha)).1 h).elim (fun e => Or.inr ?_)
      fun e => Or.inl ?_))
    · simpa only [N.twin_twin ha] using N.twin_traceSetoid e
    · simpa only [N.twin_twin hp, N.twin_twin ha] using N.twin_traceSetoid e
  have hside : ∀ {b : CellFlag x × ℕ}, ¬ jumpsIn U b → ∀ j, U (traceSide b j) = U b := by
    intro b hb j
    have e : U b = U (b.1, b.2 + 1) := not_not.1 hb
    unfold traceSide
    split_ifs
    exacts [rfl, e.symm]
  refine ⟨hno', ?_⟩
  have h := N.plusColour_twin hexact col (U := fun r => if U r then 1 else 0) hcol ha false
  rw [Bool.not_false] at h
  have hz := hZ _ _ (N.isRegion_traceSide ha false)
    (N.isRegion_traceSide (N.isTrace_twin ha) true) hWa hWa'
  rw [middleSign_eq hexact hu hp ha hWa hm, hside hno, hside hno', hin] at h
  rw [hside hno, hside hno', hin] at hz
  revert h hz
  generalize N.plusColour hexact col (traceSide a false) = c
  generalize N.plusColour hexact col (traceSide (N.twin a) true) = c'
  cases N.middleSign hexact p <;> cases U (N.twin a) <;> revert c c' <;> decide

end NormalSurfaces.Haken.Naming
