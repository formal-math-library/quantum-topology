/-
Exactness passes to the complex with plates in place of collapsed groups.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.GroupHeights

/-!
# Exactness and plates

A closed surface of a plated complex fills the collapsed groups without jumps, so it is a closed
surface of the complex. The function of the cells that shows its class to be zero is one on the
chain of each group, and so it passes to the plates.

## Main results

* `PatternedComplex.PlateData.levelJump_plated`: jumps of matching heights agree.
* `PatternedComplex.IsCollapseList.isExact_plated`: exactness passes to the plated complex.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex} {A : Type*} [AddCommGroup A]

namespace PlateData

variable {D : C.PlateData}

/-- The dart before one of a region at a side. -/
theorem IsCorner.prev {i : Fin D.sides} {j : Fin 4} {c : Fin C.size} (h : D.IsCorner (i, j) c) :
    D.IsCorner (i, j - 1) (C.next.symm c) := by
  obtain ⟨e, he, hec⟩ := h
  have h₁ : D.IsCorner (i, j - 1) (C.next^[(j - 1 : Fin 4)] e) := ⟨e, he, rfl⟩
  obtain ⟨e', he', hec'⟩ := h₁.next
  cases he.symm.trans he'
  rw [sub_add_cancel] at hec'
  rwa [← hec, hec', Equiv.symm_apply_apply]

/-- **Matching heights have matching jumps**: on kept darts, and at sides as at the regions glued
to them. -/
theorem levelJump_plated {f : Fin C.size → A} {H : Fin (C.plated D).size → A}
    (hk : ∀ d (hd : d ∈ D.kept), f d = H (D.dartNumber (.old ⟨d, hd⟩)))
    (hc : ∀ x c, D.IsCorner x c → f (C.glue c) = H (D.dartNumber (.side x))) :
    (∀ d (hd : d ∈ D.kept), C.kind d = .glued →
      (C.plated D).levelJump H (D.dartNumber (.old ⟨d, hd⟩)) = C.levelJump f d) ∧
    ∀ x c, D.IsCorner x c →
      (C.plated D).levelJump H (D.dartNumber (.side x)) = C.levelJump f (C.glue c) := by
  refine ⟨fun d hd hg => ?_, fun x c hx => ?_⟩
  · rw [levelJump_of_glued hg, levelJump_of_glued (C := C.plated D)
      ((PlateData.plated_kind_apply (.old ⟨d, hd⟩)).trans hg), plated_glue_apply, ← hk d hd]
    congr 1
    by_cases hx : ∃ x, D.IsCorner x d
    · obtain ⟨⟨i, j⟩, hx⟩ := hx
      rw [D.plateGlue_corner hx, plated_next_apply]
      have hp := hx.prev
      have e : C.next (C.glue (C.next (C.next.symm d))) = C.glue (C.next.symm d) :=
        C.next_glue_next _ hp.kind_eq
      rw [Equiv.apply_symm_apply] at e
      rw [e, hc _ _ hp]
      rfl
    · rw [D.plateGlue_old hd hx, plated_next_apply, hk _ (D.next_mem (D.glue_mem d hd
        fun i e j he hc => hx ⟨(i, j), e, he, hc⟩))]
      rfl
  · have hg : C.kind (C.glue c) = .glued := (C.kind_glue c).trans hx.kind_eq
    rw [levelJump_of_glued hg, levelJump_of_glued (C := C.plated D)
      ((PlateData.plated_kind_apply (.side x)).trans (D.plateKind_side hx)), plated_glue_apply,
      D.plateGlue_side hx, plated_next_apply, C.glue_glue, hc x c hx, hk _ (D.next_mem hx.mem)]
    rfl

end PlateData

variable {V : Finset (Fin C.size)} {rs : List C.CapRecord} {D : C.PlateData}

/-- **Heights from a closed surface of the plates make a closed surface**, when they are constant
at corners and in lakes off the plates and jump alike round a glued region. -/
theorem isClosedLevel_of_plated {H : Fin (C.plated D).size → A} (hH : (C.plated D).IsClosedLevel H)
    {f : Fin C.size → A} (hfk : ∀ d (hd : d ∈ D.kept), f d = H (D.dartNumber (.old ⟨d, hd⟩)))
    (hfree : ∀ d, d ∉ D.kept → f (C.rot d) = f d ∧ (C.kind d ≠ .glued → f (C.next d) = f d))
    (hjump : ∀ d, C.kind d = .glued → C.levelJump f (C.next d) = C.levelJump f d) :
    C.IsClosedLevel f := by
  have hrot : ∀ d, f (C.rot d) = f d := fun d => by
    by_cases hd : d ∈ D.kept
    · rw [hfk d hd, hfk _ (D.rot_mem d hd), ← hH.apply_rot (D.dartNumber (.old ⟨d, hd⟩)),
        PlateData.plated_rot_apply]
      exact congrArg (fun u => H (D.dartNumber (.old u))) (Subtype.ext (C.next_flip d).symm)
    · exact (hfree d hd).1
  have hnext : ∀ d, C.kind d ≠ .glued → f (C.next d) = f d := fun d hg => by
    by_cases hd : d ∈ D.kept
    · rw [hfk d hd, hfk _ (D.next_mem hd)]
      have hk : (C.plated D).kind (D.dartNumber (.old ⟨d, hd⟩)) = C.kind d :=
        PlateData.plated_kind_apply _
      cases hkd : C.kind d with
      | glued => exact absurd hkd hg
      | cap =>
        have := hH.apply_next_cap _ (hk.trans hkd)
        rwa [PlateData.plated_next_apply] at this
      | lake =>
        have := hH.apply_next_lake _ (hk.trans hkd)
        rwa [PlateData.plated_next_apply] at this
    · exact (hfree d hd).2 hg
  exact ⟨⟨hrot, hjump, fun d hd => hnext d (by simp [hd])⟩, fun d hd => hnext d (by simp [hd])⟩

/-- **Exactness passes to plates in place of the groups of a collapse list.** -/
theorem IsCollapseList.isExact_plated (h : C.IsCollapseList V rs) (hs : C.HasSteadyBridges)
    (hcap : C.IsVertexCapped)
    (hm : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake)
    (hV : C.IsProductSet V) (hD : D.IsPlateOf (C.keptDarts rs) (C.receivedPlates rs))
    (hC : C.IsExact A) : (C.plated D).IsExact A := by
  classical
  intro H hH
  obtain ⟨f, hfk, hfc, hfree⟩ := h.exists_groupHeights hs hcap hm hV hD
    hH.apply_rot hH.apply_next_lake
  obtain ⟨hjk, hjc⟩ := PlateData.levelJump_plated hfk hfc
  have hnode : ∀ d, d ∉ D.kept → ∃ k, ∃ hk : k < rs.length, d ∈ rs[k].node := fun d hd => by
    rw [hD.kept_eq, mem_keptDarts] at hd
    push Not at hd
    obtain ⟨r, hr, hdr⟩ := hd
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hr
    exact ⟨k, hk, hdr⟩
  have hcorner : ∀ d, d ∉ D.kept → C.kind d = .glued → C.glue d ∈ D.kept →
      ∃ x, D.IsCorner x (C.glue d) := fun d hd hg hgd => by
    by_contra hx
    have := D.glue_mem _ hgd fun i e j he hc => hx ⟨(i, j), e, he, hc⟩
    rw [C.glue_glue] at this
    exact hd this
  have hback : ∀ {d}, C.kind d = .glued → C.glue (C.next d) ∈ D.kept → C.glue d ∈ D.kept :=
    fun {d} hg e => by
      rw [← C.next_glue_next d hg]
      exact D.next_mem e
  have hzero : ∀ d, d ∉ D.kept → C.kind d = .glued → C.glue d ∉ D.kept →
      C.levelJump f d = 0 := fun d hd hg hgd => by
    rw [levelJump_of_glued hg, (hfree d hd).2.2 hg hgd, sub_self]
  have hjump : ∀ d, C.kind d = .glued → C.levelJump f (C.next d) = C.levelJump f d := by
    intro d hg
    have hg' : C.kind (C.next d) = .glued := (C.kind_next d).trans hg
    by_cases hd : d ∈ D.kept
    · rw [← hjk d hd hg, ← hjk _ (D.next_mem hd) hg',
        ← hH.jump_next _ ((PlateData.plated_kind_apply (.old ⟨d, hd⟩)).trans hg),
        PlateData.plated_next_apply]
      rfl
    have hd' : C.next d ∉ D.kept := fun e => hd (mem_of_next_mem (fun _ he => D.next_mem he) e)
    by_cases hgd : C.glue d ∈ D.kept
    · obtain ⟨⟨i, j⟩, hx⟩ := hcorner d hd hg hgd
      have hp := hx.prev
      have e : C.next.symm (C.glue d) = C.glue (C.next d) :=
        C.next.symm_apply_eq.2 (C.next_glue_next d hg).symm
      rw [e] at hp
      have e₁ := hjc _ _ hx
      have e₂ := hjc _ _ hp
      rw [C.glue_glue] at e₁ e₂
      rw [← e₁, ← e₂, ← hH.jump_next _ ((PlateData.plated_kind_apply (.side (i, j))).trans
        (D.plateKind_side hx)), PlateData.plated_next_apply]
      rfl
    · rw [hzero d hd hg hgd, hzero _ hd' hg' fun e => hgd (hback hg e)]
  have hclosed : C.IsClosedLevel f :=
    isClosedLevel_of_plated hH hfk (fun d hd => ⟨(hfree d hd).1, (hfree d hd).2.1⟩) hjump
  obtain ⟨φ, hφ, hjφ⟩ := hC f hclosed
  have hφn : ∀ d, φ (C.next d) = φ d := fun d => (hφ (C.flip d)).1.trans (hφ d).2
  have hout : ∀ {k} (hk : k < rs.length) {d}, d ∈ rs[k].node → d ∉ D.kept := fun hk d hd e =>
    mem_keptDarts.1 (hD.kept_eq ▸ e) _ (List.getElem_mem hk) hd
  obtain ⟨ψ, hψold, hψrf, hψside⟩ := D.exists_cellFunction hφ fun i k c d hik hc hd => by
    obtain ⟨p, hp, hall⟩ := hD.exists_plate i
    obtain ⟨s, hs', rfl⟩ := List.mem_map.1 hp
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 (hall i c (.refl _ _) hc)
    obtain ⟨o', ho', rfl⟩ := List.mem_map.1 (hall k d hik hd)
    rw [C.glue_glue, C.glue_glue]
    obtain ⟨m, hm', rfl⟩ := List.mem_iff_getElem.1 hs'
    refine (h.collapsible _ (List.getElem_mem hm')).eq_of_invariant hφ (fun y hy hgy => ?_) ho ho'
    by_cases hg : C.kind y = .glued
    · have e := (congrFun hjφ y).symm.trans (hzero y (hout hm' hy) hg (hout hm' hgy))
      rw [levelJump_of_glued hg, sub_eq_zero, hφn] at e
      exact e
    · rw [C.glue_eq_self hg]
  obtain ⟨hψk, hψc⟩ := PlateData.levelJump_plated (f := φ)
    (H := fun z => ψ (D.dartNumber.symm z))
    (fun d hd => by simp [hψold]) fun x c hx => by
      obtain ⟨i, j⟩ := x
      obtain ⟨c₀, hc₀, rfl⟩ := id hx
      simp only [Equiv.symm_apply_apply]
      rw [hψside i c₀ hc₀ j]
      obtain ⟨q₁, q₂, q₃, -⟩ := glue_quad (D.side_glued i c₀ hc₀) (D.rim i c₀ hc₀)
      fin_cases j
      · rfl
      · show φ (C.glue (C.next c₀)) = _
        rw [q₁, hφn, hφn, hφn]
      · show φ (C.glue (C.next (C.next c₀))) = _
        rw [q₂, hφn, hφn]
      · show φ (C.glue (C.next (C.next (C.next c₀)))) = _
        rw [q₃, hφn]
  refine ⟨fun z => ψ (D.dartNumber.symm z), fun z => ?_, funext fun z => ?_⟩
  · obtain ⟨u, rfl⟩ := D.dartNumber.surjective z
    simpa using hψrf u
  obtain ⟨u, rfl⟩ := D.dartNumber.surjective z
  by_cases hu : D.plateKind u = .glued
  swap
  · have hk : (C.plated D).kind (D.dartNumber u) ≠ .glued :=
      (PlateData.plated_kind_apply u).trans_ne hu
    rw [levelJump_of_ne hk, levelJump_of_ne hk]
  rcases u with ⟨d, hd⟩ | x | ⟨i, b⟩
  · rw [hjk d hd hu, hψk d hd hu, hjφ]
  · rcases D.exists_isCorner_or_none x with ⟨c, hx⟩ | hn
    · rw [hjc x c hx, hψc x c hx, hjφ]
    · simp [PlateData.plateKind, hn] at hu
  · cases hu

end NormalSurfaces.Knottedness.PatternedComplex
