/-
The chains of opened bridges and their corners after truncation.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Opened
import Canon.Lemmas.NormalSurfaces.Knottedness.TruncateBoundary

/-!
# Chains of opened bridges

Going through the gluing and the flip leads along an edge of opened bridges from bridge to bridge
and ends at a lake: the bridges get a rank that falls along the way. The tail of a bridge becomes
two corners after truncation, each with one glued dart, and so a vertex there is two corners.

## Main results

* `PatternedComplex.IsTruncatable.exists_rank`: the rank along the chains.
* `PatternedComplex.IsOpenedStage.exists_lake_of_openBridge`,
  `PatternedComplex.IsOpenedStage.hasSeparateCaps`: the chains end at lakes.
* `PatternedComplex.IsOpenedStage.eq_or_eq_of_vertexSetoid_old`: the glued darts at a vertex
  of a truncated tail.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles SteadyLinks

variable {C : PatternedComplex}

/-- A vertex at two linked corners with one glued dart each has no other corner. -/
theorem sameCycle_of_vertexSetoid_of_isSingle {d y : Fin C.size} (hd : IsSingle C d)
    (hd' : IsSingle C (C.next (C.glue d))) (h : C.vertexSetoid d y) :
    C.rot.SameCycle d y ∨ C.rot.SameCycle (C.next (C.glue d)) y := by
  let S : Fin C.size → Prop := fun x =>
    C.rot.SameCycle d x ∨ C.rot.SameCycle (C.next (C.glue d)) x
  have hglued : ∀ x, C.kind x = .glued → S x → x = d ∨ x = C.next (C.glue d) := fun x hx hS =>
    hS.imp (eq_of_isSingle hd hx) (eq_of_isSingle hd' hx)
  suffices C.vertexSetoid ≤ Setoid.ker S from
    (show S d = S y from this h).mp (Or.inl (Perm.SameCycle.refl _ _))
  refine Setoid.eqvGen_le fun u v huv => ?_
  show S u = S v
  rcases huv with rfl | ⟨hu, rfl⟩
  · simp only [S, Perm.sameCycle_apply_right]
  · refine propext ⟨fun hS => ?_, fun hS => ?_⟩
    · rcases hglued u hu hS with rfl | rfl
      · exact Or.inr (Perm.SameCycle.refl _ _)
      · exact Or.inl (by rw [next_glue_next_glue hd.1])
    · rcases hglued _ (kind_next_glue hu) hS with e | e
      · refine Or.inr ?_
        rw [← e, next_glue_next_glue hu]
      · refine Or.inl ?_
        rw [← next_glue_next_glue hu, e, next_glue_next_glue hd.1]

namespace IsTruncatable

/-- **A rank falls along the chains of opened bridges.** -/
theorem exists_rank (hE : C.IsTruncatable C.openBridge) :
    ∃ r : Fin C.size → ℕ, ∀ e, C.openBridge e = true →
    C.openBridge (C.glue e) = true → r (C.flip (C.glue e)) < r e := by
  classical
  set σ : Perm (Fin C.size) := C.flip * C.glue with hσ
  have hex : ∀ e, C.openBridge e = true → ∃ k, C.openBridge ((σ ^ k) e) = false := by
    intro e he
    by_contra hall
    simp only [not_exists, Bool.not_eq_false] at hall
    obtain ⟨-, -, -, z, hz, hzk⟩ := openBridge_iff.1 he
    let S : Fin C.size → Prop := fun x => σ.SameCycle e x ∨ σ.SameCycle e (C.flip x)
    have hS : ∀ x, S x → C.openBridge x = true := by
      rintro x (h | h) <;> obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      · exact hn ▸ hall n
      · rw [← hE.flip x]
        exact hn ▸ hall n
    have hcl : circleSetoid C.flip C.glue ≤ Setoid.ker S := by
      refine circleSetoid_le (fun x => ?_) fun x => ?_
      · show S x = S (C.flip x)
        simp only [S, C.flip_flip, or_comm]
      · show S x = S (C.glue x)
        have key : ∀ x, S x → S (C.glue x) := by
          rintro x (h | h)
          · exact Or.inr (by simpa [hσ] using h.apply_right)
          · refine Or.inl (Perm.sameCycle_apply_right.1 ?_)
            simpa [hσ, C.glue_glue] using h
        exact propext ⟨key x, fun h => by simpa [C.glue_glue] using key _ h⟩
    exact hzk (hE.kind z (hS z ((show S e = S z from hcl hz).mp (Or.inl (.refl _ _)))))
  refine ⟨fun e => if h : C.openBridge e = true then Nat.find (hex e h) else 0, fun e he he' => ?_⟩
  have hσe : C.openBridge (C.flip (C.glue e)) = true := (hE.flip _).trans he'
  simp only [dif_pos he, dif_pos hσe]
  have hspec := Nat.find_spec (hex e he)
  rcases hk : Nat.find (hex e he) with _ | k
  · rw [hk] at hspec
    simp [he] at hspec
  · rw [hk, pow_succ, Perm.mul_apply] at hspec
    exact Nat.lt_succ_of_le (Nat.find_min' _ hspec)

variable {E : Fin C.size → Bool} (hE : C.IsTruncatable E)
include hE

/-- The tail of a truncated dart is followed by its short edge, then by the old lake there. -/
theorem isSingle_old {e : Fin C.size} (he : E e = true) :
    IsSingle (C.truncateSeamed hE) (truncEquiv E (.old e)) := by
  have hr : (C.truncateSeamed hE).rot (truncEquiv E (.old e)) =
      truncEquiv E (.across ⟨e, he⟩) := by
    rw [truncateSeamed_rot]
    simp [truncFlip, he, truncNext]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [truncateSeamed_kind]
    exact hE.kind e he
  · rw [hr, truncateSeamed_kind]
    simp [truncKind]
  · rw [hr, truncateSeamed_rot, truncateSeamed_kind]
    simp [truncFlip, truncNext, truncKind, hE.third e he]

/-- After the dart after a truncated one at its tail comes the short edge in the old lake. -/
theorem rot_old_rot {e : Fin C.size} (he : E e = true) :
    (C.truncateSeamed hE).rot (truncEquiv E (.old (C.rot e))) =
      truncEquiv E (.back ⟨e, he⟩) := by
  rw [truncateSeamed_rot, truncNext_truncFlip_old hE (hE.rot_false he),
    dif_pos (show E (C.rot (C.rot (C.rot e))) = true by rwa [C.rot_rot_rot])]
  exact congrArg _ (congrArg TruncDart.back (Subtype.ext (C.rot_rot_rot _)))

/-- The dart after a truncated one at its tail is glued. -/
theorem kind_rot_of_mem {e : Fin C.size} (he : E e = true) :
    C.kind (C.rot e) = .glued := by
  rw [kind_rot, hE.kind _ ((hE.flip e).trans he)]

/-- The dart after a truncated one at its tail is alone glued at its new corner. -/
theorem isSingle_old_rot {e : Fin C.size} (he : E e = true) :
    IsSingle (C.truncateSeamed hE) (truncEquiv E (.old (C.rot e))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [truncateSeamed_kind]
    exact hE.kind_rot_of_mem he
  · rw [hE.rot_old_rot he, truncateSeamed_kind]
    exact hE.third e he
  · rw [hE.rot_old_rot he, truncateSeamed_rot, truncateSeamed_kind]
    simp [truncFlip, truncNext, truncKind]

/-- Across a glued dart the vertex goes on as before the truncation. -/
theorem next_glue_old {d : Fin C.size} (hd : C.kind d = .glued) :
    (C.truncateSeamed hE).next ((C.truncateSeamed hE).glue (truncEquiv E (.old d))) =
      truncEquiv E (.old (C.next (C.glue d))) := by
  rw [truncateSeamed_glue, truncateSeamed_next]
  exact congrArg _ (truncNext_old_of_glued hE ((C.kind_glue d).trans hd))

end IsTruncatable

namespace IsOpenedStage

section Chains

variable (hC : C.IsOpenedStage) (hE : C.IsTruncatable C.openBridge)
include hC hE

/-- Behind an opened bridge comes another one or a lake. -/
theorem openBridge_glue_or {e : Fin C.size} (he : C.openBridge e = true) :
    C.openBridge (C.glue e) = true ∨ C.kind (C.flip (C.glue e)) = .lake := by
  have h := hC.kind_flip_glue e (hE.kind e he)
  rw [if_pos he] at h
  by_cases hg : C.openBridge (C.glue e) = true
  · exact Or.inl hg
  · rw [if_neg hg] at h
    exact Or.inr h

/-- **The edge of an opened bridge reaches a lake.** -/
theorem exists_lake_of_openBridge {e : Fin C.size} (he : C.openBridge e = true) :
    ∃ x, circleSetoid C.flip C.glue e x ∧ C.kind x = .lake := by
  obtain ⟨r, hr⟩ := hE.exists_rank
  induction h : r e using Nat.strong_induction_on generalizing e with
  | _ n ih =>
    have hstep : circleSetoid C.flip C.glue e (C.flip (C.glue e)) :=
      Setoid.trans' _ (circleSetoid_right _ _ e) (circleSetoid_left _ _ _)
    rcases hC.openBridge_glue_or hE he with hg | hg
    · obtain ⟨x, hx, hk⟩ := ih _ (h ▸ hr e he hg) ((hE.flip _).trans hg) rfl
      exact ⟨x, Setoid.trans' _ hstep hx, hk⟩
    · exact ⟨_, hstep, hg⟩

/-- **Caps are separate** in an opened stage. -/
theorem hasSeparateCaps : C.HasSeparateCaps := by
  intro d hd
  obtain ⟨x, hx, hxe⟩ := exists_apply_eq_chainEnd C.flip_flip C.flip_ne C.glue_glue
    (glue_eq_self_iff.2 (show C.kind d ≠ .glued by rw [hd]; decide))
    (P := fun x => x = d ∨ C.openBridge x = true ∨ C.kind (C.flip x) = .lake) (Or.inl rfl)
    fun x hx hne => by
      have hg : C.kind (C.flip x) = .glued := (C.glue_ne_iff _).1 hne
      have hh := hC.kind_flip_glue _ hg
      rcases hx with rfl | hx | hx
      · have hd' : ¬ C.openBridge (C.flip x) = true := fun h => by
          have := hE.kind x ((hE.flip x).symm.trans h)
          rw [hd] at this
          exact RegionKind.noConfusion this
        rw [if_neg hd', C.flip_flip, hd] at hh
        by_cases hg' : C.openBridge (C.glue (C.flip x)) = true
        · exact Or.inr (Or.inl hg')
        · rw [if_neg hg'] at hh
          exact Or.inr (Or.inr hh)
      · rcases hC.openBridge_glue_or hE ((hE.flip x).trans hx) with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rw [hx] at hg
        exact RegionKind.noConfusion hg
  show C.kind (chainEnd C.flip C.glue C.flip_flip C.flip_ne C.glue_glue d) = .lake
  have hne := kind_boundaryMate_ne (C := C) (d := d) (by rw [hd]; decide)
  rw [← hxe]
  rcases hx with rfl | hx | hx
  · cases hk : C.kind (C.flip x) with
    | lake => rfl
    | cap => exact absurd hk (hC.separateSeams x hd)
    | glued => exact absurd (hxe ▸ hk : C.kind (chainEnd _ _ _ _ _ x) = .glued) hne
  · exact absurd (hxe ▸ hE.kind _ ((hE.flip x).trans hx) :
      C.kind (chainEnd _ _ _ _ _ d) = .glued) hne
  · exact hx

end Chains

section Corners

variable (hC : C.IsOpenedStage) (hE : C.IsTruncatable C.openBridge)
include hC hE

/-- **The glued darts at the vertex of a dart alone at its corner.** -/
theorem eq_or_eq_of_vertexSetoid_old {d y : Fin C.size} (hd : C.kind d = .glued)
    (hs : IsSingle (C.truncateSeamed hE) (truncEquiv _ (.old d))) (hy : C.kind y = .glued)
    (h : (C.truncateSeamed hE).vertexSetoid (truncEquiv _ (.old d)) (truncEquiv _ (.old y))) :
    y = d ∨ y = C.next (C.glue d) := by
  have hs' := isSingle_next_glue (hC.hasSteadyBridges_truncateSeamed hE) hs
  have hy' : (C.truncateSeamed hE).kind (truncEquiv _ (.old y)) = .glued := by
    rw [truncateSeamed_kind]; exact hy
  rcases sameCycle_of_vertexSetoid_of_isSingle hs hs' h with h | h
  · exact Or.inl (TruncDart.old.inj ((truncEquiv _).injective (eq_of_isSingle hs hy' h)))
  · refine Or.inr (TruncDart.old.inj ((truncEquiv C.openBridge).injective ?_))
    rw [← hE.next_glue_old hd]
    exact eq_of_isSingle hs' hy' h

/-- **The marked lake darts at the vertex of a dart alone at its corner.** -/
theorem eq_or_eq_of_mark_old {d : Fin C.size} (hd : C.kind d = .glued)
    (hs : IsSingle (C.truncateSeamed hE) (truncEquiv _ (.old d)))
    {v : Fin (C.truncateSeamed hE).size} (hv : (C.truncateSeamed hE).mark v = true)
    (h : (C.truncateSeamed hE).vertexSetoid (truncEquiv _ (.old d)) v) :
    v = (C.truncateSeamed hE).rot (truncEquiv _ (.old d)) ∨
      v = (C.truncateSeamed hE).rot (truncEquiv _ (.old (C.next (C.glue d)))) := by
  have hs' := isSingle_next_glue (hC.hasSteadyBridges_truncateSeamed hE) hs
  obtain ⟨h1, h2⟩ := hC.marksOnSeams_truncateSeamed hE hv
  have key : ∀ {a}, IsSingle (C.truncateSeamed hE) a →
      (C.truncateSeamed hE).rot.SameCycle a v →
        v = (C.truncateSeamed hE).rot a := fun {a} ha hc => by
    rcases sameCycle_rot_iff.1 hc with rfl | rfl | rfl
    · rw [ha.1] at h1
      exact RegionKind.noConfusion h1
    · rfl
    · rw [← kind_rot, (C.truncateSeamed hE).rot_rot_rot, ha.1] at h2
      exact RegionKind.noConfusion h2
  rcases sameCycle_of_vertexSetoid_of_isSingle hs hs' h with h | h
  · exact Or.inl (key hs h)
  · refine Or.inr ?_
    rw [← hE.next_glue_old hd]
    exact key hs' h

end Corners

end IsOpenedStage

end NormalSurfaces.Knottedness.PatternedComplex
