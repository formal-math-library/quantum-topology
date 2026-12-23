/-
End balls of one curve.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.Part

/-!
# End balls of one curve

If no side of an end ball has both ends inside, all its sides are at the frontier, so it is one
curve round one lake with a quad across each edge of the rim. Its part in the cut complex is then
the prism between the two: the lower copy, the quads and the lake, whose rim is all in the band.

## Main results

* `PatternedComplex.Pattern.IsEndPart.isEndNode_of_not`: the part of such a ball is a node.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool} {b : Bool}
  {K : Finset (Fin C.size)} {U : Point P.count → Prop}

/-- A dart of the prism between the lower points and the lakes: on an edge of a rim, a quad or a
lower copy. -/
private def IsPrismDart (P : C.Pattern) (s : Point P.count → Bool) (b : Bool)
    (K : Finset (Fin C.size)) (U : Point P.count → Prop) (u : P.CutDart) : Prop :=
  (∃ e ∈ K, u = .seg ⟨e, 0⟩) ∨ P.IsEndQuadDart K U u ∨
    ∃ p, P.IsLowerPoint s b U p ∧ u = .beside p

namespace IsEndBall

variable (h : P.IsEndBall s K b U) (hs : P.IsCoorientation s)
  (hdeg : ∀ p, U p → ¬ U (P.gluePoint p))
include h hs hdeg

/-- The lower points are those over the edges of the rims. -/
private theorem exists_endPoint_eq {p : Point P.count} (hp : P.IsLowerPoint s b U p) :
    ∃ e, P.IsExit K U e ∧ ∃ a : 0 < P.count (C.rot e), p = ⟨C.rot e, ⟨0, a⟩⟩ :=
  h.isExit_of_isFrontier hs ⟨hp.1, hdeg p hp.1⟩ hp.2

/-- Each edge of the rims is under a frontier side. -/
private theorem isExit_of_mem {e : Fin C.size} (he : e ∈ K) : P.IsExit K U e := by
  obtain ⟨e', he', a', heq⟩ :=
    exists_endPoint_eq h hs hdeg (h.isLowerPoint_endPoint he (h.count_rot_pos he))
  rwa [C.rot.injective (congrArg Sigma.fst heq)]

/-- The far end of the edge at a point is that of the arc over the edge before it. -/
private theorem exists_prev {e : Fin C.size} (he : e ∈ K) (a : 0 < P.count (C.rot e)) :
    ∃ e', P.IsExit K U e' ∧ C.next e' = e ∧ ∃ a' : 0 < P.count (C.rot e'),
      P.arc ⟨C.rot e', ⟨0, a'⟩⟩ = P.flipPoint ⟨C.rot e, ⟨0, a⟩⟩ := by
  obtain ⟨e', he', a', heq⟩ := exists_endPoint_eq h hs hdeg
    ((isLowerPoint_arc_flipPoint hs h.arc h.flip _).2 (h.isLowerPoint_endPoint he a))
  have harc : P.arc ⟨C.rot e', ⟨0, a'⟩⟩ = P.flipPoint ⟨C.rot e, ⟨0, a⟩⟩ := by
    rw [← heq, P.arc_arc]
  refine ⟨e', he', ?_, a', harc⟩
  rw [h.arc_endPoint he'.1 a'] at harc
  exact C.rot.injective (congrArg Sigma.fst (P.flipPoint.injective harc))

/-- **There is one lake.** -/
private theorem sameRegion_of_mem {e e' : Fin C.size} (he : e ∈ K) (he' : e' ∈ K) :
    C.SameRegion e e' := by
  let T : Point P.count → Prop := fun x => ∃ d ∈ K, C.SameRegion e d ∧
    ∃ a : 0 < P.count (C.rot d),
      x = ⟨C.rot d, ⟨0, a⟩⟩ ∨ x = P.flipPoint ⟨C.rot d, ⟨0, a⟩⟩
  have hstep : ∀ x y, P.IsPieceStep U x y → T x → T y := by
    rintro x y ⟨hx, hy, rfl | rfl | rfl⟩ ⟨d, hd, hed, a, hT⟩
    · rcases hT with rfl | rfl
      · exact ⟨_, h.isEndLakes.next_mem d hd, hed.trans (Perm.sameCycle_apply_right.2 (.refl _ _)),
          _, Or.inr (h.arc_endPoint hd a)⟩
      · obtain ⟨d', hd', hn, a', harc⟩ := exists_prev h hs hdeg hd a
        refine ⟨d', hd'.1, hed.trans ?_, a', Or.inl ?_⟩
        · rw [← hn]
          exact Perm.sameCycle_apply_left.2 (.refl _ _)
        · rw [← harc, P.arc_arc]
    · exact ⟨d, hd, hed, a, hT.symm.imp (fun e => by rw [e, P.flipPoint_flipPoint]) fun e => by
        rw [e]⟩
    · exact absurd hy (hdeg x hx)
  have hiff : ∀ x y, Relation.EqvGen (P.IsPieceStep U) x y → (T x ↔ T y) := by
    intro x y hxy
    induction hxy with
    | rel x y e =>
      refine ⟨hstep x y e, hstep y x ⟨e.2.1, e.1, ?_⟩⟩
      rcases e.2.2 with rfl | rfl | rfl
      · exact Or.inl (P.arc_arc x).symm
      · exact Or.inr (Or.inl (P.flipPoint_flipPoint x).symm)
      · exact Or.inr (Or.inr (P.gluePoint_gluePoint x).symm)
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hp := h.isLowerPoint_endPoint he (h.count_rot_pos he)
  have hp' := h.isLowerPoint_endPoint he' (h.count_rot_pos he')
  obtain ⟨d, hdK, hed, a, hd | hd⟩ := (hiff _ _ (h.connected _ _ hp.1 hp'.1)).1
    ⟨e, he, Perm.SameCycle.refl _ _, _, Or.inl rfl⟩
  · rwa [C.rot.injective (congrArg Sigma.fst hd)]
  · have h₁ := hp'.2
    rw [hd, hs.flip, h.isEndLakes.sign_eq d hdK a] at h₁
    cases b <;> cases h₁

/-- The darts of the prism are closed along rims, across edges and across the gluings kept. -/
private theorem prism_closed {u : P.CutDart} (hu : IsPrismDart P s b K U u) :
    IsPrismDart P s b K U (P.cutNext u) ∧ IsPrismDart P s b K U (P.cutFlip u) ∧
      (cutEquiv P u ∈ P.frontierRegions K U ∨ P.cutGlue u = u) := by
  rcases hu with ⟨e, he, rfl⟩ | hu | ⟨p, hp, rfl⟩
  · refine ⟨Or.inl ⟨_, h.isEndLakes.next_mem e he, P.cutNext_seg_eq_seg
      (by simp [h.count_eq_zero he]) rfl rfl⟩, Or.inr (Or.inl ⟨e, isExit_of_mem h hs hdeg he,
        h.count_rot_pos he, Or.inl ?_⟩), Or.inr ?_⟩
    · exact congrArg CutDart.seg (Place.ext_val rfl (by simp [h.count_eq_zero he]))
    · rw [cutGlue, if_neg (by rw [(h.isEndLakes.isEndLake e he).kind_eq]; decide)]
  · refine ⟨Or.inr (Or.inl ((h.isEndQuadDart_cutNext_iff u).2 hu)), ?_,
      Or.inl (mem_frontierRegions.2 (Or.inl hu))⟩
    obtain ⟨e, he, a, rfl | rfl | rfl | rfl⟩ := hu
    · refine Or.inl ⟨e, he.1, congrArg CutDart.seg (Place.ext_val (C.flip_flip e) ?_)⟩
      simp [P.count_flip, h.count_eq_zero he.1]
    · obtain ⟨e', he', -, a', harc⟩ := exists_prev h hs hdeg he.1 a
      refine Or.inr (Or.inl ⟨e', he', a', Or.inr (Or.inr (Or.inr ?_))⟩)
      rw [harc]
      refine congrArg CutDart.seg (Place.ext_val (by simp [Point.place]) ?_)
      simp only [Point.place, Fin.val_succ, val_flipPoint, Fin.val_zero]
      omega
    · exact Or.inr (Or.inr ⟨_, h.isLowerPoint_endPoint he.1 a, rfl⟩)
    · have hn := h.isEndLakes.next_mem e he.1
      refine Or.inr (Or.inl ⟨_, isExit_of_mem h hs hdeg hn, h.count_rot_pos hn,
        Or.inr (Or.inl ?_)⟩)
      obtain ⟨h₁, h₂⟩ := h.arc_endPoint_spec he.1 a
      refine congrArg CutDart.seg (Place.ext_val ?_ ?_)
      · show C.flip (P.arc ⟨C.rot e, ⟨0, a⟩⟩).1 = _
        rw [h₁, C.flip_flip]
      · simp only [Point.place, Fin.val_succ, Fin.val_zero, h₁] at h₂ ⊢
        omega
  · obtain ⟨e, he, a, rfl⟩ := exists_endPoint_eq h hs hdeg hp
    exact ⟨Or.inr (Or.inr ⟨_, (isLowerPoint_arc_flipPoint hs h.arc h.flip _).2 hp, rfl⟩),
      Or.inr (Or.inl ⟨e, he, a, Or.inr (Or.inr (Or.inl rfl))⟩), Or.inr rfl⟩

end IsEndBall

namespace IsEndPart

variable {h : P.IsEndBall s K b U} {N : Finset (Fin (C.cut P).size)} (hN : P.IsEndPart h N)
include hN

/-- **The part of an end ball of one curve is a node.** -/
theorem isEndNode_of_not (hs : P.IsCoorientation s) (hdeg : ∀ p, U p → ¬ U (P.gluePoint p)) :
    P.IsEndNode h N := by
  classical
  let G : Fin (C.cut P).size → Prop := fun d => IsPrismDart P s b K U ((cutEquiv P).symm d)
  set X := (C.cut P).unglue h.isUngluable_frontierRegions
  have hnext : ∀ d, G d → G ((C.cut P).next d) := fun d hd => by
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    simp only [G, cut_next, symm_apply_apply] at hd ⊢
    exact (IsEndBall.prism_closed h hs hdeg hd).1
  have hflip : ∀ d, G d → G ((C.cut P).flip d) := fun d hd => by
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    simp only [G, cut_flip, symm_apply_apply] at hd ⊢
    exact (IsEndBall.prism_closed h hs hdeg hd).2.1
  have hglue : ∀ d, G d → G (X.glue d) := fun d hd => by
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    show G (((C.cut P).unglue h.isUngluable_frontierRegions).glue _)
    rw [glue_unglue]
    split_ifs with hW
    · exact hd
    · simp only [G, symm_apply_apply] at hd
      rw [cut_glue, ((IsEndBall.prism_closed h hs hdeg hd).2.2.resolve_left hW)]
      simpa [G] using hd
  have hrot : ∀ d, G d → G ((C.cut P).rot d) := fun d hd => by
    have := hnext _ (hflip d hd)
    rwa [next_apply, (C.cut P).flip_flip] at this
  have hcomp : ∀ d e, X.componentSetoid d e → (G d ↔ G e) := by
    intro d e hde
    induction hde with
    | rel x y hxy =>
      rcases hxy with rfl | rfl | rfl
      · refine ⟨hrot x, fun hy => ?_⟩
        exact (C.cut P).rot_rot_rot x ▸ hrot _ (hrot _ hy)
      · exact ⟨hflip x, fun hy => (C.cut P).flip_flip x ▸ hflip _ hy⟩
      · exact ⟨hglue x, fun hy => X.glue_glue x ▸ hglue _ hy⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  obtain ⟨e₀, he₀⟩ := h.isEndLakes.nonempty
  have hp₀ := h.isLowerPoint_endPoint he₀ (h.count_rot_pos he₀)
  have hlake : ∀ d ∈ N, P.IsOldLakeDart d → ∃ e ∈ K, d = cutEquiv P (.seg ⟨e, 0⟩) := by
    intro d hd ⟨hk, hb⟩
    rcases (hcomp _ d (hN.connected _ ((hN.beside_mem _).2 hp₀) d hd)).1
      (Or.inr (Or.inr ⟨_, hp₀, symm_apply_apply _ _⟩)) with ⟨e, he, hu⟩ | hu | ⟨p, -, hu⟩
    · exact ⟨e, he, by rw [← hu, apply_symm_apply]⟩
    · rw [← (cutEquiv P).apply_symm_apply d, cut_kind, h.cutKind_of_isEndQuadDart hu] at hk
      cases hk
    · exact absurd (by rw [← hu, apply_symm_apply]) (hb p)
  have hmem : ∀ e ∈ K, cutEquiv P (.seg ⟨e, 0⟩) ∈ N ∧
      P.IsOldLakeDart (cutEquiv P (.seg ⟨e, 0⟩)) := fun e he => by
    have hx := IsEndBall.isExit_of_mem h hs hdeg he
    have hq : P.IsEndQuadDart K U (.seg ⟨C.flip e, 0⟩) :=
      ⟨e, hx, h.count_rot_pos he, Or.inl rfl⟩
    refine ⟨?_, by rw [cut_kind]; exact (h.isEndLakes.isEndLake e he).kind_eq,
      fun p => by simp⟩
    rw [← hN.flip_mem, cut_flip, show P.cutFlip (.seg ⟨e, 0⟩) = .seg ⟨C.flip e, 0⟩ from
      congrArg CutDart.seg (Place.ext_val rfl (by simp [h.count_eq_zero he]))]
    exact (hN.quad_mem _ (mem_frontierRegions.2 (Or.inl hq))).2 hq
  have hpow : ∀ (m : ℕ) (e : Fin C.size), e ∈ K →
      (C.next ^ m) e ∈ K ∧ ((C.cut P).next ^ m) (cutEquiv P (.seg ⟨e, 0⟩)) =
        cutEquiv P (.seg ⟨(C.next ^ m) e, 0⟩) ∧
      Relation.EqvGen (fun x y => x ∈ N ∧ P.IsOldLakeDart x ∧
        (y = (C.cut P).next x ∨ (x ∈ P.innerLakeDarts s b K U N ∧ y = X.boundaryMate x)))
        (cutEquiv P (.seg ⟨e, 0⟩)) (cutEquiv P (.seg ⟨(C.next ^ m) e, 0⟩)) := by
    intro m e he
    induction m with
    | zero => exact ⟨he, rfl, .refl _⟩
    | succ m ih =>
      obtain ⟨ih₁, ih₂, ih₃⟩ := ih
      have hn : (C.cut P).next (cutEquiv P (.seg ⟨(C.next ^ m) e, 0⟩)) =
          cutEquiv P (.seg ⟨C.next ((C.next ^ m) e), 0⟩) := by
        rw [cut_next, P.cutNext_seg_eq_seg (y := ⟨C.next ((C.next ^ m) e), 0⟩)
          (by simp [h.count_eq_zero ih₁]) rfl rfl]
      rw [show (C.next ^ (m + 1)) e = C.next ((C.next ^ m) e) by rw [pow_succ', Perm.mul_apply]]
      exact ⟨h.isEndLakes.next_mem _ ih₁, by rw [pow_succ', Perm.mul_apply, ih₂, hn],
        .trans _ _ _ ih₃ (.rel _ _ ⟨(hmem _ ih₁).1, (hmem _ ih₁).2, Or.inl hn.symm⟩)⟩
  have hjoin : ∀ d ∈ N, ∀ e ∈ N, P.IsOldLakeDart d → P.IsOldLakeDart e →
      (C.cut P).next.SameCycle d e ∧
      Relation.EqvGen (fun x y => x ∈ N ∧ P.IsOldLakeDart x ∧
        (y = (C.cut P).next x ∨ (x ∈ P.innerLakeDarts s b K U N ∧ y = X.boundaryMate x))) d e := by
    intro d hd e he hod hoe
    obtain ⟨d', hd', rfl⟩ := hlake d hd hod
    obtain ⟨e', he', rfl⟩ := hlake e he hoe
    obtain ⟨m, hm⟩ := (IsEndBall.sameRegion_of_mem h hs hdeg hd' he').exists_nat_pow_eq
    obtain ⟨-, h₂, h₃⟩ := hpow m d' hd'
    rw [hm] at h₂ h₃
    exact ⟨⟨m, by rw [zpow_natCast, h₂]⟩, h₃⟩
  have hinner : P.innerLakeDarts s b K U N = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro d hd
    obtain ⟨hd, hold, hn⟩ := Finset.mem_filter.1 hd
    obtain ⟨e, he, rfl⟩ := hlake d hd hold
    exact hn ((capBand_cutEquiv _).2 (Or.inl ⟨rfl, Or.inr (Or.inl
      (IsEndBall.isExit_of_mem h hs hdeg he))⟩))
  refine ⟨hN,
    fun d hd e he hod hoe => (hjoin d hd e he hod hoe).2, ?_, ?_, fun A hA _ => ?_,
    fun d e hde => ?_⟩
  · have h₁ : Nat.card (Quotient ((Perm.SameCycle.setoid (C.cut P).next).comap
        (Subtype.val : {d // d ∈ N ∧ P.IsOldLakeDart d} → Fin (C.cut P).size))) = 1 := by
      refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun x y => ?_⟩,
        ⟨Quotient.mk _ ⟨_, hmem e₀ he₀⟩⟩⟩
      induction x using Quotient.inductionOn with | _ x => ?_
      induction y using Quotient.inductionOn with | _ y => ?_
      exact Quotient.sound (hjoin _ x.2.1 _ y.2.1 x.2.2 y.2.2).1
    rw [h₁, hinner, Nat.card_eq_zero.2 (Or.inl ⟨fun q => ?_⟩)]
    · simp
    · induction q using Quotient.inductionOn with
      | _ x => exact absurd x.2.1 (Finset.notMem_empty _)
  · rw [hinner]
    simp
  · exact Set.eq_empty_iff_forall_notMem.2 fun d hd => by simpa [hinner] using (hA d hd).1
  · simpa [hinner] using (hde d (by simp)).1

end IsEndPart

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
