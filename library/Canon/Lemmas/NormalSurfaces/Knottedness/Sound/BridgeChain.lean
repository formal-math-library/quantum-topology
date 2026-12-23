/-
The edges with opened bridges as chains of darts with two ends.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Opened
import Canon.Lemmas.NormalSurfaces.Knottedness.TruncateBoundary

/-!
# Chains of opened bridges

An edge that reaches the boundary is a chain: stepping from a glued dart across its region and the
edge of the next cell one arrives at a dart of the boundary. With opened bridges in it the edge
lies at either end in a fan of corners, one for each bridge and one at each side of the fan. When
such fans end at corners with one glued region, a corner is in one fan at most.

## Main definitions

* `PatternedComplex.edgeStep`, `PatternedComplex.ReachesBoundary`: stepping along an edge.
* `PatternedComplex.chainList`, `PatternedComplex.chainLast`: the glued darts passed on the way to
  the boundary and the dart arrived at.
* `PatternedComplex.IsOnFan`: the darts of the fans at their vertices.
* `PatternedComplex.HasSeparateFans`: the fans end at corners with one glued region.

## Main results

* `PatternedComplex.boundaryMate_eq_chainLast`, `PatternedComplex.chainLast_glue`.
* `PatternedComplex.IsOpenedStage.not_isOnFan_rot`: a corner is in one fan at most.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable (C : PatternedComplex)

/-- The dart of the same edge after the region of a dart is crossed. -/
def edgeStep : Perm (Fin C.size) :=
  C.flip * C.glue

/-- The edge of a dart reaches the boundary. -/
def ReachesBoundary (d : Fin C.size) : Prop :=
  ∃ n : ℕ, C.kind ((C.edgeStep ^ n) d) ≠ .glued

/-- The number of regions crossed from a dart to the boundary along its edge. -/
noncomputable def chainLength (d : Fin C.size) : ℕ :=
  sInf {n : ℕ | C.kind ((C.edgeStep ^ n) d) ≠ .glued}

/-- The glued darts passed from a dart to the boundary along its edge. -/
noncomputable def chainList (d : Fin C.size) : List (Fin C.size) :=
  (List.range (C.chainLength d)).map fun n => (C.edgeStep ^ n) d

/-- The dart of the boundary at which the steps along an edge arrive. -/
noncomputable def chainLast (d : Fin C.size) : Fin C.size :=
  (C.edgeStep ^ C.chainLength d) d

/-- A dart at whose tail the fan of an edge with opened bridges lies, in its cell: an opened
bridge, the last glued dart before one, or the end of such an edge. -/
def IsOnFan (d : Fin C.size) : Prop :=
  C.openBridge d = true ∨ C.openBridge (C.glue d) = true ∨
    C.openBridge (C.glue (C.flip d)) = true

/-- The fans of opened bridges end at corners with one glued region. -/
def HasSeparateFans : Prop :=
  ∀ d, C.openBridge (C.glue d) = true → C.kind (C.flip d) ≠ .glued →
    C.kind (C.rot (C.rot d)) ≠ .glued ∧ C.kind (C.rot (C.next d)) ≠ .glued

variable {C} {d : Fin C.size}

/-- The step round an edge, written out. -/
@[simp]
theorem edgeStep_apply (d : Fin C.size) : C.edgeStep d = C.flip (C.glue d) :=
  rfl

/-- Stepping backwards along an edge. -/
theorem edgeStep_glue_flip (d : Fin C.size) : C.edgeStep (C.glue (C.flip d)) = d := by
  rw [edgeStep_apply, C.glue_glue, C.flip_flip]

/-- Edges reach the boundary at darts off the gluing. -/
theorem reachesBoundary_of_ne (h : C.kind d ≠ .glued) : C.ReachesBoundary d :=
  ⟨0, by simpa using h⟩

/-- Reaching the boundary is a matter of the cycle of the steps. -/
theorem reachesBoundary_iff : C.ReachesBoundary d ↔
    ∃ e, C.edgeStep.SameCycle d e ∧ C.kind e ≠ .glued := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨_, ⟨n, by rw [zpow_natCast]⟩, hn⟩
  · rintro ⟨e, he, hk⟩
    obtain ⟨n, rfl⟩ := he.exists_nat_pow_eq
    exact ⟨n, hk⟩

/-- A step keeps reaching. -/
theorem reachesBoundary_edgeStep_iff :
    C.ReachesBoundary (C.edgeStep d) ↔ C.ReachesBoundary d := by
  simp only [reachesBoundary_iff, Perm.sameCycle_apply_left]

/-- The gluing turns the steps round. -/
theorem reachesBoundary_glue (h : C.ReachesBoundary d) : C.ReachesBoundary (C.glue d) := by
  obtain ⟨e, he, hk⟩ := reachesBoundary_iff.1 h
  refine reachesBoundary_iff.2 ⟨e, ?_, hk⟩
  have := he.conj (g := C.glue)
  rw [C.glue_eq_self hk] at this
  refine Perm.sameCycle_inv.1 ?_
  convert this using 1
  refine (inv_eq_of_mul_eq_one_right (Equiv.ext fun x => ?_))
  have hinv : C.glue⁻¹ = C.glue := inv_eq_of_mul_eq_one_right (Equiv.ext C.glue_glue)
  simp [hinv, edgeStep, C.glue_glue, C.flip_flip]

/-- The two directions of an edge reach the boundary together. -/
theorem reachesBoundary_glue_iff : C.ReachesBoundary (C.glue d) ↔ C.ReachesBoundary d :=
  ⟨fun h => C.glue_glue d ▸ reachesBoundary_glue h, reachesBoundary_glue⟩

/-- The two ends of a dart reach the boundary together. -/
theorem reachesBoundary_flip_iff : C.ReachesBoundary (C.flip d) ↔ C.ReachesBoundary d := by
  rw [← reachesBoundary_glue_iff (d := d), ← reachesBoundary_edgeStep_iff (d := C.glue d),
    edgeStep_apply, C.glue_glue]

/-- Reaching the boundary is reaching a dart off the gluing in the class of the edge. -/
theorem reachesBoundary_iff_circleSetoid : C.ReachesBoundary d ↔
    ∃ e, circleSetoid C.flip C.glue d e ∧ C.kind e ≠ .glued := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨_, ?_, hn⟩
    clear hn
    induction n with
    | zero => exact Setoid.refl' _ _
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, edgeStep_apply]
      exact Setoid.trans' _ ih (Setoid.trans' _ (circleSetoid_right C.flip C.glue _)
        (circleSetoid_left C.flip C.glue _))
  · rintro ⟨e, he, hk⟩
    exact Iff.mpr (Iff.of_eq (circleSetoid_le (r := Setoid.ker C.ReachesBoundary)
      (fun x => propext reachesBoundary_flip_iff.symm)
      (fun x => propext reachesBoundary_glue_iff.symm) he)) (reachesBoundary_of_ne hk)

/-- No regions are crossed from a dart off the gluing. -/
theorem chainLength_of_ne (h : C.kind d ≠ .glued) : C.chainLength d = 0 :=
  Nat.sInf_eq_zero.2 (Or.inl (by simpa using h))

/-- From a glued dart one more region is crossed than after a step. -/
theorem chainLength_of_glued (h : C.kind d = .glued) (hr : C.ReachesBoundary d) :
    C.chainLength d = C.chainLength (C.edgeStep d) + 1 := by
  have hne : {n : ℕ | C.kind ((C.edgeStep ^ n) d) ≠ .glued}.Nonempty := hr
  have hne' : {n : ℕ | C.kind ((C.edgeStep ^ n) (C.edgeStep d)) ≠ .glued}.Nonempty :=
    reachesBoundary_edgeStep_iff.2 hr
  have hs : ∀ n, (C.edgeStep ^ (n + 1)) d = (C.edgeStep ^ n) (C.edgeStep d) := fun n => by
    rw [pow_succ, Perm.mul_apply]
  have hmem : C.kind ((C.edgeStep ^ C.chainLength d) d) ≠ .glued := Nat.sInf_mem hne
  obtain ⟨m, hm⟩ : ∃ m, C.chainLength d = m + 1 := by
    cases hm : C.chainLength d with
    | zero =>
      rw [hm, pow_zero, Perm.one_apply] at hmem
      exact absurd h hmem
    | succ m => exact ⟨m, rfl⟩
  refine le_antisymm (Nat.sInf_le ?_) ?_
  · change C.kind ((C.edgeStep ^ _) d) ≠ .glued
    rw [hs]
    exact Nat.sInf_mem hne'
  · rw [hm]
    refine Nat.succ_le_succ (Nat.sInf_le ?_)
    change C.kind ((C.edgeStep ^ m) _) ≠ .glued
    rw [← hs, ← hm]
    exact hmem

/-- No darts are passed from a dart off the gluing. -/
theorem chainList_of_ne (h : C.kind d ≠ .glued) : C.chainList d = [] := by
  simp [chainList, chainLength_of_ne h]

/-- The darts passed from a glued dart. -/
theorem chainList_of_glued (h : C.kind d = .glued) (hr : C.ReachesBoundary d) :
    C.chainList d = d :: C.chainList (C.edgeStep d) := by
  simp only [chainList, chainLength_of_glued h hr, List.range_succ_eq_map, List.map_cons,
    List.map_map, pow_zero, Perm.one_apply]
  congr 1

/-- Steps from a dart off the gluing arrive there. -/
theorem chainLast_of_ne (h : C.kind d ≠ .glued) : C.chainLast d = d := by
  simp [chainLast, chainLength_of_ne h]

/-- Steps from a glued dart arrive where those after the first one do. -/
theorem chainLast_edgeStep (h : C.kind d = .glued) (hr : C.ReachesBoundary d) :
    C.chainLast (C.edgeStep d) = C.chainLast d := by
  simp only [chainLast, chainLength_of_glued h hr, pow_succ, Perm.mul_apply]

/-- The dart arrived at is in the boundary. -/
theorem kind_chainLast (hr : C.ReachesBoundary d) : C.kind (C.chainLast d) ≠ .glued :=
  Nat.sInf_mem (s := {n : ℕ | C.kind ((C.edgeStep ^ n) d) ≠ .glued}) hr

/-- What holds in the boundary and is carried one step back holds at darts reaching it. -/
theorem ReachesBoundary.induction {P : Fin C.size → Prop} (hr : C.ReachesBoundary d)
    (hend : ∀ z, C.kind z ≠ .glued → P z)
    (hstep : ∀ z, C.kind z = .glued → C.ReachesBoundary z → P (C.edgeStep z) → P z) : P d := by
  induction hn : C.chainLength d generalizing d with
  | zero =>
    refine hend d fun h => ?_
    rw [chainLength_of_glued h hr] at hn
    omega
  | succ n ih =>
    by_cases h : C.kind d = .glued
    · refine hstep d h hr (ih (reachesBoundary_edgeStep_iff.2 hr) ?_)
      rw [chainLength_of_glued h hr] at hn
      omega
    · exact hend d h

/-- **The other dart in the boundary** is where the steps from the flipped one arrive. -/
theorem boundaryMate_eq_chainLast (h : C.kind d ≠ .glued) :
    C.boundaryMate d = C.chainLast (C.flip d) := by
  obtain ⟨x, hx, hxe⟩ := exists_apply_eq_chainEnd C.flip_flip C.flip_ne C.glue_glue
    (glue_eq_self_iff.2 h)
    (P := fun x => C.ReachesBoundary (C.flip x) ∧
      C.chainLast (C.flip x) = C.chainLast (C.flip d))
    ⟨reachesBoundary_flip_iff.2 (reachesBoundary_of_ne h), rfl⟩
    fun x ⟨hr, hx⟩ hne => by
      have hg := (C.glue_ne_iff (C.flip x)).1 hne
      exact ⟨reachesBoundary_edgeStep_iff.2 hr, (chainLast_edgeStep hg hr).trans hx⟩
  change chainEnd C.flip C.glue C.flip_flip C.flip_ne C.glue_glue d = _
  rw [← hxe, ← hx.2, chainLast_of_ne]
  rw [hxe]
  exact kind_boundaryMate_ne h

/-- **Crossed back** an edge leads to the other end. -/
theorem chainLast_glue (h : C.kind d = .glued) (hr : C.ReachesBoundary d) :
    C.chainLast (C.glue d) = C.boundaryMate (C.chainLast d) := by
  have key : C.kind d = .glued → C.chainLast (C.glue d) = C.boundaryMate (C.chainLast d) := by
    refine ReachesBoundary.induction (P := fun z => C.kind z = .glued →
      C.chainLast (C.glue z) = C.boundaryMate (C.chainLast z)) hr
      (fun z hz h' => absurd h' hz) fun z hz hrz ih _ => ?_
    rw [← chainLast_edgeStep hz hrz]
    by_cases hs : C.kind (C.edgeStep z) = .glued
    · rw [← ih hs, ← chainLast_edgeStep ((C.kind_glue _).trans hs)
        (reachesBoundary_glue (reachesBoundary_edgeStep_iff.2 hrz))]
      rw [edgeStep_apply, edgeStep_apply, C.glue_glue, C.flip_flip]
    · rw [chainLast_of_ne hs, boundaryMate_eq_chainLast hs, edgeStep_apply, C.flip_flip]
  exact key h

/-- The corner across a glued region. -/
theorem rot_edgeStep (h : C.kind d = .glued) :
    C.rot (C.edgeStep d) = C.glue (C.flip (C.rot (C.rot d))) := by
  have hd : C.next (C.flip (C.rot (C.rot d))) = d := by rw [C.next_flip, C.rot_rot_rot]
  have hk : C.kind (C.flip (C.rot (C.rot d))) = .glued := by
    rw [← kind_rot, C.rot_rot_rot, h]
  rw [← C.next_glue_next _ hk, edgeStep_apply, ← next_apply (C := C) (C.flip _), hd]

namespace IsOpenedStage

variable (hC : C.IsOpenedStage)
include hC

/-- The opened bridges are the edges between glued regions that reach the boundary. -/
theorem openBridge_iff_reaches : C.openBridge d = true ↔
    C.kind d = .glued ∧ C.kind (C.flip d) = .glued ∧ C.ReachesBoundary d := by
  rw [openBridge_iff, reachesBoundary_iff_circleSetoid]
  refine ⟨fun h => ⟨h.1, h.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2.1, ?_, h.2.2⟩⟩
  exact Bool.eq_false_iff.2 fun hm => by simp [(hC.marksOnSeams d hm).1] at h

/-- An edge reaching the boundary is opened where two glued regions meet. -/
theorem openBridge_of_glued (h : C.kind d = .glued) (hf : C.kind (C.flip d) = .glued)
    (hr : C.ReachesBoundary d) : C.openBridge d = true :=
  hC.openBridge_iff_reaches.2 ⟨h, hf, hr⟩

/-- An opened bridge seen from the other end. -/
theorem openBridge_flip (h : C.openBridge d = true) : C.openBridge (C.flip d) = true := by
  obtain ⟨h₁, h₂, h₃⟩ := hC.openBridge_iff_reaches.1 h
  exact hC.openBridge_of_glued h₂ (by rwa [C.flip_flip]) (reachesBoundary_flip_iff.2 h₃)

omit hC in
/-- Opened bridges are glued. -/
theorem kind_of_openBridge (h : C.openBridge d = true) : C.kind d = .glued :=
  (openBridge_iff.1 h).1

/-- Before the end of an edge with an opened bridge there is one. -/
theorem openBridge_glue_flip_chainLast (h : C.openBridge d = true) :
    C.openBridge (C.glue (C.flip (C.chainLast d))) = true := by
  refine ReachesBoundary.induction (P := fun z => C.openBridge z = true →
    C.openBridge (C.glue (C.flip (C.chainLast z))) = true) (hC.openBridge_iff_reaches.1 h).2.2
    (fun z hz hz' => absurd (kind_of_openBridge hz') hz) (fun z hz hrz ih hz' => ?_) h
  rw [← chainLast_edgeStep hz hrz]
  by_cases hs : C.kind (C.edgeStep z) = .glued
  · exact ih (hC.openBridge_of_glued hs (by rw [edgeStep_apply, C.flip_flip, C.kind_glue, hz])
      (reachesBoundary_edgeStep_iff.2 hrz))
  · rwa [chainLast_of_ne hs, edgeStep_apply, C.flip_flip, C.glue_glue]

variable (hF : C.HasSeparateFans)
include hF

/-- **A corner is in one fan at most.** -/
theorem not_isOnFan_rot (h : C.IsOnFan d) : ¬ C.IsOnFan (C.rot d) := by
  have hlake : ∀ {z : Fin C.size}, C.kind z ≠ .glued → ¬ C.openBridge z = true :=
    fun hz h' => hz (kind_of_openBridge h')
  by_cases hd : C.openBridge d = true
  · obtain ⟨h₁, h₂, -⟩ := hC.openBridge_iff_reaches.1 hd
    have h₃ : C.kind (C.flip (C.rot d)) ≠ .glued := by
      rw [← kind_rot, hC.kind_third d hd]; decide
    rintro (h' | h' | h')
    · exact h₃ (hC.openBridge_iff_reaches.1 h').2.1
    · exact (hF _ h' h₃).1 (by rwa [C.rot_rot_rot])
    · rw [C.glue_eq_self h₃] at h'
      exact hlake h₃ h'
  by_cases hg : C.openBridge (C.glue d) = true
  · have h₁ : C.kind d = .glued := (C.kind_glue d).symm.trans (kind_of_openBridge hg)
    have hf : C.kind (C.flip d) ≠ .glued := fun h₂ => hd (hC.openBridge_of_glued h₁ h₂
      (reachesBoundary_glue_iff.1 (hC.openBridge_iff_reaches.1 hg).2.2))
    have hr : C.kind (C.rot d) ≠ .glued := (kind_rot d).trans_ne hf
    have h₃ : C.kind (C.flip (C.rot d)) ≠ .glued := by
      rw [← kind_rot]; exact (hF d hg hf).1
    rintro (h' | h' | h')
    · exact hlake hr h'
    · rw [C.glue_eq_self hr] at h'
      exact hlake hr h'
    · rw [C.glue_eq_self h₃] at h'
      exact hlake h₃ h'
  have hgf : C.openBridge (C.glue (C.flip d)) = true := (h.resolve_left hd).resolve_left hg
  have hk : C.kind (C.flip d) = .glued :=
    (C.kind_glue _).symm.trans (kind_of_openBridge hgf)
  have hdk : C.kind d ≠ .glued := fun h₁ => hd (hC.openBridge_of_glued h₁ hk
    (reachesBoundary_flip_iff.1 (reachesBoundary_glue_iff.1
      (hC.openBridge_iff_reaches.1 hgf).2.2)))
  have h₃ : C.kind (C.flip (C.rot d)) ≠ .glued := by
    have := (hF _ hgf (by rwa [C.flip_flip])).2
    rw [C.next_flip] at this
    rwa [← kind_rot]
  rintro (h' | h' | h')
  · exact h₃ (hC.openBridge_iff_reaches.1 h').2.1
  · have hr : C.kind (C.rot d) = .glued := (kind_rot d).trans hk
    have e : C.rot (C.edgeStep (C.rot d)) = C.glue (C.flip d) := by
      rw [rot_edgeStep hr, C.rot_rot_rot]
    refine (isTruncatable_openBridge hC.capped).rot_false (hC.openBridge_flip h') ?_
    rw [← edgeStep_apply, e]
    exact hgf
  · rw [C.glue_eq_self h₃] at h'
    exact hlake h₃ h'

/-- A corner is in one fan at most, read backwards. -/
theorem not_isOnFan_rot_rot (h : C.IsOnFan d) : ¬ C.IsOnFan (C.rot (C.rot d)) := fun h' =>
  hC.not_isOnFan_rot hF h' (by rwa [C.rot_rot_rot])

end IsOpenedStage

end NormalSurfaces.Knottedness.PatternedComplex
