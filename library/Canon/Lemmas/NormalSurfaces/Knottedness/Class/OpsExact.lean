/-
Exactness passes to restrictions, ungluing and truncations.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Level
import Canon.Lemmas.NormalSurfaces.Knottedness.Restrict
import Canon.Lemmas.NormalSurfaces.Knottedness.Truncate
import Canon.Lemmas.NormalSurfaces.Knottedness.Unglue

/-!
# Exactness and the operations of a purge

A closed surface of a complex with regions unglued, cells left out or bridges truncated is a
closed surface of the complex: the new lakes have one height each. So exactness passes to the
results.

## Main results

* `PatternedComplex.IsExact.unglue`, `PatternedComplex.IsExact.restrict`,
  `PatternedComplex.IsExact.truncate`, `PatternedComplex.IsExact.truncateSeamed`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex} {A : Type*} [AddCommGroup A]

/-- **Exactness passes to ungluing.** -/
theorem IsExact.unglue (hC : C.IsExact A) {W : Finset (Fin C.size)} (hW : C.IsUngluable W) :
    (C.unglue hW).IsExact A := by
  intro (H : Fin C.size → A) hH
  have hkind : ∀ {d}, d ∉ W → (C.unglue hW).kind d = C.kind d := fun h =>
    kind_unglue_of_not_mem hW h
  have hjump : ∀ (f : Fin C.size → A) d, d ∉ W →
      (C.unglue hW).levelJump f d = C.levelJump f d := fun f d h => by
    simp only [levelJump]
    rw [hkind h, glue_unglue, if_neg h]
    rfl
  have hWnext : ∀ d ∈ W, H (C.next d) = H d := fun d hd =>
    hH.apply_next_lake d (kind_unglue_of_mem hW hd)
  have hcl : C.IsClosedLevel H := by
    refine ⟨⟨hH.apply_rot, fun d hd => ?_, fun d hd => ?_⟩, fun d hd => ?_⟩
    · by_cases h : d ∈ W
      · have hd' : C.kind (C.next d) = .glued := (C.kind_next d).trans hd
        have h₂ := hWnext _ (hW.glue_mem d h)
        have h₃ := hWnext _ (hW.glue_mem _ (hW.next_mem d h))
        rw [show C.next (C.glue (C.next d)) = C.glue d from C.next_glue_next d hd] at h₃
        rw [levelJump_of_glued hd', levelJump_of_glued hd,
          show C.next (C.glue (C.next d)) = C.glue d from C.next_glue_next d hd, hWnext d h, h₂]
      · rw [← hjump H d h, ← hjump H (C.next d) (fun e => h ((hW.next_mem_iff d).1 e))]
        exact hH.jump_next d ((hkind h).trans hd)
    · exact hH.apply_next_cap d
        ((hkind fun h => by simp [hW.kind d h] at hd).trans hd)
    · exact hH.apply_next_lake d
        ((hkind fun h => by simp [hW.kind d h] at hd).trans hd)
  obtain ⟨φ, hφ, e⟩ := hC H hcl
  refine ⟨φ, hφ, funext fun d => ?_⟩
  by_cases h : d ∈ W
  · have hk : (C.unglue hW).kind d ≠ .glued := by rw [kind_unglue_of_mem hW h]; decide
    exact (levelJump_of_ne hk).trans (levelJump_of_ne hk).symm
  · exact (hjump H d h).trans ((congrFun e d).trans (hjump φ d h).symm)

/-- **Exactness passes to closed lists of darts.** -/
theorem IsExact.restrict (hC : C.IsExact A) {L : List (Fin C.size)} (hL : C.IsClosedList L) :
    (C.restrict L hL).IsExact A := by
  intro (H : Fin L.length → A) hH
  let h : Fin C.size → A := fun d => if hd : d ∈ L then H (hL.placeEquiv ⟨d, hd⟩) else 0
  have hget : ∀ i, h (L.get i) = H i := fun i => by
    simp only [h, dif_pos (List.get_mem L i)]
    exact congrArg H ((Equiv.eq_symm_apply _).1 (Subtype.ext (hL.placeEquiv_symm i).symm))
  have hout : ∀ {d}, d ∉ L → h d = 0 := fun hd => dif_neg hd
  have hnext : ∀ i, L.get ((C.restrict L hL).next i) = C.next (L.get i) := fun i => by
    rw [next_apply, next_apply]
    exact (get_restrict_rot hL _).trans (congrArg C.rot (get_restrict_flip hL i))
  have hjump : ∀ (f : Fin C.size → A) i,
      C.levelJump f (L.get i) = (C.restrict L hL).levelJump (fun j => f (L.get j)) i :=
    fun f i => by
    simp only [levelJump, restrict_kind]
    rw [hnext, get_restrict_glue]
    rfl
  have hmem : ∀ d, C.next d ∈ L ↔ d ∈ L := fun d =>
    (hL.rot_mem_iff _).trans (hL.flip_mem_iff d)
  have hzero : ∀ {d}, d ∉ L → C.levelJump h d = 0 := fun {d} hd => by
    simp only [levelJump]
    split
    · rw [hout hd, hout fun e => hd ((hL.glue_mem_iff d).1 ((hmem _).1 e)), sub_zero]
    · rfl
  have hfun : (fun j => h (L.get j)) = H := funext hget
  have hjumpH : ∀ i, C.levelJump h (L.get i) = (C.restrict L hL).levelJump H i := fun i =>
    (hjump h i).trans (congrArg (fun f => (C.restrict L hL).levelJump f i) hfun)
  have hcl : C.IsClosedLevel h := by
    refine ⟨⟨fun d => ?_, fun d hd => ?_, fun d hd => ?_⟩, fun d hd => ?_⟩
    all_goals by_cases hdL : d ∈ L
    all_goals try obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hdL
    · exact (congrArg h (get_restrict_rot hL i)).symm.trans
        ((hget _).trans ((hH.apply_rot i).trans (hget i).symm))
    · rw [hout hdL, hout fun e => hdL ((hL.rot_mem_iff d).1 e)]
    · exact (congrArg _ (hnext i)).symm.trans
        ((hjumpH _).trans ((hH.jump_next i hd).trans (hjumpH i).symm))
    · rw [hzero hdL, hzero fun e => hdL ((hmem d).1 e)]
    · exact (congrArg h (hnext i)).symm.trans
        ((hget _).trans ((hH.apply_next_cap i hd).trans (hget i).symm))
    · rw [hout hdL, hout fun e => hdL ((hmem d).1 e)]
    · exact (congrArg h (hnext i)).symm.trans
        ((hget _).trans ((hH.apply_next_lake i hd).trans (hget i).symm))
    · rw [hout hdL, hout fun e => hdL ((hmem d).1 e)]
  obtain ⟨φ, hφ, e⟩ := hC h hcl
  refine ⟨fun i => φ (L.get i), fun i => ⟨?_, ?_⟩, funext fun i => ?_⟩
  · exact (congrArg φ (get_restrict_rot hL i)).trans (hφ _).1
  · exact (congrArg φ (get_restrict_flip hL i)).trans (hφ _).2
  · exact (hjumpH i).symm.trans ((congrFun e _).trans (hjump φ i))

/-- **Exactness passes to truncations.** -/
theorem IsExact.truncate (hC : C.IsExact A) {E : Fin C.size → Bool} (hE : C.IsTruncatable E) :
    (truncate hE).IsExact A := by
  intro H₀ hH₀
  let H : C.TruncDart E → A := fun u => H₀ (truncEquiv E u)
  have hrot : ∀ u, H (truncNext hE (truncFlip u)) = H u := fun u =>
    (congrArg H₀ (truncate_rot hE u)).symm.trans (hH₀.apply_rot _)
  have hflip : ∀ u, H (truncFlip u) = H (truncNext hE u) := fun u =>
    ((congrArg H₀ (truncate_flip hE u)).symm.trans (hH₀.toIsLevel.apply_flip _)).trans
      (congrArg H₀ (truncate_next hE u))
  have hlake : ∀ u, truncKind u = .lake → H (truncNext hE u) = H u := fun u hu =>
    (congrArg H₀ (truncate_next hE u)).symm.trans
      (hH₀.apply_next_lake _ ((truncate_kind hE u).trans hu))
  have hside : ∀ e, H (.side e) = H (.across e) := fun e => (hlake (.side e) rfl).symm
  have hback : ∀ e, H (.back e) = H (.across e) := fun e =>
    (hflip (.across e)).trans (hlake (.across e) rfl)
  have hnext : ∀ e : {d // E d = true}, H (.old (C.rot (C.rot e.1))) = H (.old e.1) := fun e => by
    have h₁ : H (.across e) = H (truncNext hE (.back e)) := hflip (.back e)
    have h₂ : H (truncNext hE (truncFlip (.old e.1))) = H (.old e.1) := hrot _
    rw [show truncFlip (.old e.1) = TruncDart.side e from dif_pos e.2] at h₂
    exact h₁.symm.trans h₂
  have hold : ∀ d, H (truncNext hE (.old d)) = H (.old (C.next d)) := fun d => by
    by_cases h : E (C.rot (C.next d)) = true
    · rw [show truncNext hE (.old d) = TruncDart.back ⟨_, h⟩ from dif_pos h]
      have h₂ : H (truncNext hE (truncFlip (.old (C.rot (C.next d))))) =
          H (.old (C.rot (C.next d))) :=
        hrot _
      rw [show truncFlip (.old (C.rot (C.next d))) = TruncDart.side ⟨_, h⟩ from dif_pos h] at h₂
      have h₃ := hnext ⟨_, h⟩
      rw [show C.rot (C.rot (C.rot (C.next d))) = C.next d from C.rot_rot_rot _] at h₃
      rw [hback, h₃]
      exact h₂
    · rw [show truncNext hE (.old d) = TruncDart.old (C.next d) from dif_neg h]
  let h : Fin C.size → A := fun d => H (.old d)
  have hh : ∀ d, h (C.rot d) = h d := fun d => by
    by_cases h₀ : E d = true
    · -- the next dart at a truncated tail starts at the short edge
      have h₁ := hrot (.old (C.rot d))
      rw [truncNext_truncFlip_old hE (hE.rot_false h₀),
        dif_pos (show E (C.rot (C.rot (C.rot d))) = true by rwa [C.rot_rot_rot])] at h₁
      have h₂ := hrot (.old d)
      rw [show truncFlip (.old d) = TruncDart.side ⟨d, h₀⟩ from dif_pos h₀] at h₂
      show H (.old (C.rot d)) = H (.old d)
      rw [← h₁, ← h₂, hback]
      exact congrArg (fun e => H (.across e)) (Subtype.ext (C.rot_rot_rot d))
    · by_cases h₂ : E (C.rot (C.rot d)) = true
      · have h₁ := hrot (.old d)
        rw [truncNext_truncFlip_old hE h₀, dif_pos h₂] at h₁
        have h₃ := hnext ⟨_, h₂⟩
        rw [show C.rot (C.rot (C.rot (C.rot d))) = C.rot d from C.rot_rot_rot (C.rot d)] at h₃
        have h₄ := hrot (.old (C.rot (C.rot d)))
        rw [show truncFlip (.old (C.rot (C.rot d))) = TruncDart.side ⟨_, h₂⟩ from dif_pos h₂] at h₄
        show H (.old (C.rot d)) = H (.old d)
        rw [h₃, ← h₄, ← h₁, hback]
        rfl
      · have h₁ := hrot (.old d)
        rwa [truncNext_truncFlip_old hE h₀, dif_neg h₂] at h₁
  have hjump : ∀ d, (PatternedComplex.truncate hE).levelJump H₀ (truncEquiv E (.old d)) =
      C.levelJump h d := fun d => by
    simp only [levelJump, truncate_kind, truncKind, truncate_glue, truncate_next]
    exact if_congr Iff.rfl (congrArg (· - h d) (hold (C.glue d))) rfl
  have hcl : C.IsClosedLevel h := by
    refine ⟨⟨hh, fun d hd => ?_, fun d hd => ?_⟩, fun d hd => ?_⟩
    · rw [← hjump, ← hjump, ← truncNext_old_of_glued hE hd, ← truncate_next]
      exact hH₀.jump_next _ ((truncate_kind hE _).trans hd)
    · exact (hold d).symm.trans ((congrArg H₀ (truncate_next hE _)).symm.trans
        (hH₀.apply_next_cap _ ((truncate_kind hE _).trans hd)))
    · exact (hold d).symm.trans ((congrArg H₀ (truncate_next hE _)).symm.trans
        (hH₀.apply_next_lake _ ((truncate_kind hE _).trans hd)))
  obtain ⟨φ, hφ, e⟩ := hC h hcl
  have hφn := hφ.apply_next
  let ψ : C.TruncDart E → A := fun u => φ (truncOrigin u)
  have hψn : ∀ u, ψ (truncNext hE u) = ψ u := by
    rintro (d | e | e | e)
    · by_cases h₀ : E (C.rot (C.next d)) = true
      · rw [show truncNext hE (.old d) = TruncDart.back ⟨_, h₀⟩ from dif_pos h₀]
        exact (hφ _).1.trans (hφn d)
      · rw [show truncNext hE (.old d) = TruncDart.old (C.next d) from dif_neg h₀]
        exact hφn d
    · rfl
    · exact (hφ _).2
    · exact (hφ _).1.trans (hφ _).1
  have hψf : ∀ u, ψ (truncFlip u) = ψ u := by
    rintro (d | e | e | e)
    · by_cases h₀ : E d = true
      · rw [show truncFlip (.old d) = TruncDart.side ⟨d, h₀⟩ from dif_pos h₀]
        rfl
      · rw [show truncFlip (.old d) = TruncDart.old (C.flip d) from dif_neg h₀]
        exact (hφ d).2
    all_goals rfl
  refine ⟨fun d => ψ ((truncEquiv E).symm d), fun d => ?_, funext fun d => ?_⟩
  all_goals obtain ⟨u, rfl⟩ := (truncEquiv E).surjective d
  · simp only [truncate_rot, truncate_flip, symm_apply_apply]
    exact ⟨(hψn _).trans (hψf u), hψf u⟩
  · rcases u with d | e' | e' | e'
    · rw [hjump, e]
      simp only [levelJump, truncate_kind, truncKind, truncate_glue, truncate_next,
        symm_apply_apply]
      exact if_congr Iff.rfl
        (congrArg (· - φ d) ((hψn (.old (C.glue d))).trans (hφn (C.glue d)).symm)).symm rfl
    all_goals
      exact (levelJump_of_ne (by rw [truncate_kind]; simp [truncKind, hE.third _ e'.2])).trans
        (levelJump_of_ne (by rw [truncate_kind]; simp [truncKind, hE.third _ e'.2])).symm

/-- **Exactness passes to seamed truncations**, which differ in the marks only. -/
theorem IsExact.truncateSeamed (hC : C.IsExact A) {E : Fin C.size → Bool}
    (hE : C.IsTruncatable E) : (truncateSeamed hE).IsExact A :=
  fun H hH => hC.truncate hE H ⟨⟨hH.apply_rot, hH.jump_next, hH.apply_next_cap⟩, hH.apply_next_lake⟩

end NormalSurfaces.Knottedness.PatternedComplex
