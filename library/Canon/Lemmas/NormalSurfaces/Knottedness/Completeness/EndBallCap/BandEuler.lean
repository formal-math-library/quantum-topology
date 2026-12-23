/-
The Euler characteristic of the cell under an end ball.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.BandFeet

/-!
# The lakes of an end node are a sphere

Each quad at the band of an end ball is a region and has one more segment on a lake at either side
of its rim, and each class of ends that rises at the band has one vertex and two segments.  So the
band changes nothing in the count, and with the open disc inside the lakes of the node have Euler
characteristic two.

## Main results

* `IsEndBall.lakeEuler_eq_two`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool} {b : Bool}
  {K : Finset (Fin C.size)} {U : Point P.count → Prop}

namespace IsEndBall

variable (h : P.IsEndBall s K b U) (hS : C.HasSteadyBridges) (hcap : C.HasSeparateCaps)
  (hs : P.IsCoorientation s) {N : Finset (Fin (C.cut P).size)} (hN : P.IsEndNode h N)

include h hS hcap hs hN

omit hS hcap hs in
/-- Both segments of the rim at a quad are lakes of the node. -/
private theorem rim_mem_lakes {e : Fin C.size} (he : P.IsExit K U e) :
    (cutEquiv P (.seg ⟨C.flip e, 0⟩) ∈ N ∧
      h.opened.kind (cutEquiv P (.seg ⟨C.flip e, 0⟩)) = .lake) ∧
    (cutEquiv P (.seg ⟨e, 0⟩) ∈ N ∧ h.opened.kind (cutEquiv P (.seg ⟨e, 0⟩)) = .lake) := by
  have hq := h.mem_of_isEndQuadDart hN
    (u := .seg ⟨C.flip e, 0⟩) ⟨e, he, h.count_rot_pos he.1, Or.inl rfl⟩
  refine ⟨hq, ?_, ?_⟩
  · have := (hN.flip_mem _).2 hq.1
    rw [cut_flip] at this
    convert this using 3
    exact (congrArg CutDart.seg (Place.ext_val (C.flip_flip e)
      (by simp [P.count_flip, h.count_eq_zero he.1]))).symm
  · have hk : C.kind e = .lake := (h.isEndLakes.isEndLake e he.1).kind_eq
    rw [kind_unglue_of_not_mem _ (h.isUngluable_frontierRegions.not_mem ?_), cut_kind]
    · exact hk
    · rw [cut_kind, show P.cutKind (.seg ⟨e, 0⟩) = .lake from hk]
      decide

open Classical in
omit hS hcap hs in
/-- The lakes inside are segments. -/
private theorem exists_seg_of_mem_innerLakeDarts {u : Fin (C.cut P).size}
    (hu : u ∈ P.innerLakeDarts s b K U N) :
    ∃ x : {x : Place P.count // cutEquiv P (.seg x) ∈ N ∧
      h.opened.kind (cutEquiv P (.seg x)) = .lake}, cutEquiv P (.seg x.1) = u := by
  obtain ⟨w, rfl⟩ := (cutEquiv P).surjective u
  obtain ⟨hm, ⟨hk, hnob⟩, hnb⟩ := Finset.mem_filter.1 hu
  rcases w with x | p | p
  · refine ⟨⟨x, hm, ?_⟩, rfl⟩
    rw [kind_unglue_of_not_mem _ fun hW => ?_, hk]
    have := h.isUngluable_frontierRegions.kind _ hW
    rw [hk] at this
    cases this
  · exact absurd (show P.capBand s b K U (cutEquiv P (.along p)) from
      (capBand_cutEquiv _).2 ((h.mem_along_iff hN p).1 hm)) hnb
  · exact absurd rfl (hnob p)

omit hS hcap hN in
/-- A vertical segment on a lake is in the band and off the quads. -/
private theorem vertical_band (u : {u : Fin (C.cut P).size //
    (u ∈ N ∧ h.opened.kind u = .lake) ∧ ∃ q, IsVerticalAt K U q u}) :
    P.capBand s b K U u.1 ∧ ∃ x : {x : Place P.count // cutEquiv P (.seg x) ∈ N ∧
      h.opened.kind (cutEquiv P (.seg x)) = .lake}, cutEquiv P (.seg x.1) = u.1 ∧
      ∀ e, P.IsExit K U e → x.1.1 ≠ e ∧ x.1.1 ≠ C.flip e := by
  revert u
  rintro ⟨u, hu, q, t, ht, -, rfl | rfl⟩
  · have h0 := h.count_pos_of_exitVertical hs ht
    refine ⟨(capBand_cutEquiv _).2 (Or.inl ⟨rfl, Or.inl ht⟩), ⟨_, hu⟩, rfl,
      fun e he => ⟨?_, ?_⟩⟩ <;>
    · rintro rfl
      simp [P.count_flip, h.count_eq_zero he.1] at h0
  · have h0 := h.count_pos_of_exitVertical hs ht
    simp only [flip_seg_zero] at hu ⊢
    refine ⟨(capBand_cutEquiv _).2 (Or.inr ⟨by simp [P.count_flip],
      Or.inl (by rwa [C.flip_flip])⟩), ⟨_, hu⟩, rfl, fun e he => ⟨?_, ?_⟩⟩ <;>
    · intro (e' : C.flip t = _)
      have := congrArg P.count e'
      simp [P.count_flip, h.count_eq_zero he.1] at this
      omega

/-- **The segments on lakes: those inside, two for each class and two for each quad.** -/
private theorem card_segs :
    Nat.card {x : Place P.count // cutEquiv P (.seg x) ∈ N ∧
        h.opened.kind (cutEquiv P (.seg x)) = .lake} =
      (P.innerLakeDarts s b K U N).card +
        2 * Nat.card {q : Quotient (P.exitSetoid K U) // ∃ t, P.IsExitVertical K U t ∧ ⟦t⟧ = q} +
        2 * Nat.card {e // P.IsExit K U e} := by
  classical
  let M := {u : Fin (C.cut P).size // (u ∈ N ∧ h.opened.kind u = .lake) ∧
    ∃ q, IsVerticalAt K U q u}
  have hMQ : Nat.card M = 2 * Nat.card {q : Quotient (P.exitSetoid K U) //
      ∃ t, P.IsExitVertical K U t ∧ ⟦t⟧ = q} := h.card_verticalSegs hS hcap hs hN
  let ι : (↥(P.innerLakeDarts s b K U N) ⊕ M) ⊕ ({e // P.IsExit K U e} ⊕ {e // P.IsExit K U e}) →
      Fin (C.cut P).size := Sum.elim (Sum.elim (fun u => u.1) fun u => u.1)
    (Sum.elim (fun e => cutEquiv P (.seg ⟨e.1, 0⟩)) fun e => cutEquiv P (.seg ⟨C.flip e.1, 0⟩))
  let S := {x : Place P.count // cutEquiv P (.seg x) ∈ N ∧
    h.opened.kind (cutEquiv P (.seg x)) = .lake}
  have hrim := fun e (he : P.IsExit K U e) => h.rim_mem_lakes hN he
  have hinner : ∀ u ∈ P.innerLakeDarts s b K U N, ∃ x : S, cutEquiv P (.seg x.1) = u :=
    fun u hu => h.exists_seg_of_mem_innerLakeDarts hN hu
  have hvband := fun u : M => h.vertical_band hs u
  have hinj : Function.Injective ι := by
    have hseg : ∀ {x y : Place P.count}, cutEquiv P (.seg x) = cutEquiv P (.seg y) → x.1 = y.1 :=
      fun e => congrArg Sigma.fst (CutDart.seg.inj ((cutEquiv P).injective e))
    have hne : ∀ e e' : {e // P.IsExit K U e}, e.1 ≠ C.flip e'.1 := fun e e' he => by
      have := e'.2.2.1
      rw [← he, (h.isEndLakes.isEndLake _ e.2.1).kind_eq] at this
      cases this
    have hband : ∀ e, P.IsExit K U e → P.capBand s b K U (cutEquiv P (.seg ⟨e, 0⟩)) ∧
        P.capBand s b K U (cutEquiv P (.seg ⟨C.flip e, 0⟩)) := fun e he =>
      ⟨(capBand_cutEquiv _).2 (Or.inl ⟨rfl, Or.inr (Or.inl he)⟩),
        (capBand_cutEquiv _).2 (Or.inl ⟨rfl, Or.inr (Or.inr (by rwa [C.flip_flip]))⟩)⟩
    have hnb : ∀ u : ↥(P.innerLakeDarts s b K U N), ¬ P.capBand s b K U u.1 := fun u =>
      (Finset.mem_filter.1 u.2).2.2
    have hM : ∀ (u : M) (e : {e // P.IsExit K U e}),
        u.1 ≠ cutEquiv P (.seg ⟨e.1, 0⟩) ∧ u.1 ≠ cutEquiv P (.seg ⟨C.flip e.1, 0⟩) := fun u e => by
      obtain ⟨-, x, hx, hxe⟩ := hvband u
      exact ⟨fun he => (hxe e.1 e.2).1 (hseg (hx.trans he)),
        fun he => (hxe e.1 e.2).2 (hseg (hx.trans he))⟩
    refine Function.Injective.sumElim
      (Subtype.val_injective.sumElim Subtype.val_injective fun u v he =>
        hnb u (he ▸ (hvband v).1))
      (Function.Injective.sumElim (fun e e' he => Subtype.ext (hseg he))
        (fun e e' he => Subtype.ext (C.flip.injective (hseg he)))
        fun e e' he => hne e e' (hseg he)) ?_
    rintro (u | u) (e | e) he
    exacts [hnb u (cast (congrArg (P.capBand s b K U) he.symm) (hband e.1 e.2).1),
      hnb u (cast (congrArg (P.capBand s b K U) he.symm) (hband e.1 e.2).2), (hM u e).1 he,
      (hM u e).2 he]
  have hrange : Set.range ι = Set.range fun x : S => cutEquiv P (.seg x.1) := by
    refine Set.ext fun u => ⟨?_, ?_⟩
    · rintro ⟨(i | i) | (e | e), rfl⟩
      · exact hinner i.1 i.2
      · obtain ⟨-, x, hx, -⟩ := hvband i
        exact ⟨x, hx⟩
      · exact ⟨⟨_, (hrim e.1 e.2).2⟩, rfl⟩
      · exact ⟨⟨_, (hrim e.1 e.2).1⟩, rfl⟩
    · rintro ⟨⟨x, hx⟩, rfl⟩
      by_cases hb : P.IsEndBand s b K U (.seg x)
      · rcases hb with ⟨h0, hd | hd | hd⟩ | ⟨hl, hd | hd | hd⟩
        · exact ⟨.inl (.inr ⟨_, hx, _, x.1, hd, rfl, Or.inl
            (congrArg (cutEquiv P ∘ CutDart.seg) (Place.ext_val rfl h0))⟩), rfl⟩
        · exact ⟨.inr (.inl ⟨x.1, hd⟩),
            (congrArg (cutEquiv P ∘ CutDart.seg)
              (Place.ext_val rfl h0 : x = ⟨x.1, 0⟩)).symm⟩
        · exact ⟨.inr (.inr ⟨C.flip x.1, hd⟩),
            (congrArg (cutEquiv P ∘ CutDart.seg) (Place.ext_val (C.flip_flip _).symm h0)).symm⟩
        · refine ⟨.inl (.inr ⟨_, hx, _, C.flip x.1, hd, rfl, Or.inr ?_⟩), rfl⟩
          rw [flip_seg_zero]
          exact congrArg (cutEquiv P ∘ CutDart.seg)
            (Place.ext_val (C.flip_flip _).symm (hl.trans (P.count_flip _).symm))
        · have := h.count_eq_zero hd.1
          rw [P.count_flip] at this
          exact ⟨.inr (.inr ⟨C.flip x.1, hd⟩), (congrArg (cutEquiv P ∘ CutDart.seg)
            (Place.ext_val (C.flip_flip _).symm (hl.trans this))).symm⟩
        · rw [C.flip_flip] at hd
          exact ⟨.inr (.inl ⟨x.1, hd⟩), (congrArg (cutEquiv P ∘ CutDart.seg)
            (Place.ext_val rfl (hl.trans (h.count_eq_zero hd.1)) : x = ⟨x.1, 0⟩)).symm⟩
      · refine ⟨.inl (.inl ⟨_, Finset.mem_filter.2 ⟨hx.1, ⟨?_, fun p hp =>
          nomatch (cutEquiv P).injective hp⟩, by rwa [capBand_cutEquiv]⟩⟩), rfl⟩
        rw [← hx.2, kind_unglue_of_not_mem _ fun hW => ?_]
        exact hb ((capBand_cutEquiv _).1
          (h.capBand_of_isEndQuadDart ((hN.quad_mem _ hW).1 hx.1)))
  have hS' : Nat.card S = Nat.card (Set.range ι) := by
    rw [hrange]
    refine Nat.card_congr (Equiv.ofInjective _ fun x y e => Subtype.ext ?_)
    exact CutDart.seg.inj ((cutEquiv P).injective e)
  rw [hS', ← Nat.card_congr (Equiv.ofInjective ι hinj), Nat.card_sum, Nat.card_sum, Nat.card_sum,
    hMQ, Nat.card_eq_fintype_card (α := ↥(P.innerLakeDarts s b K U N)), Fintype.card_coe]
  omega

omit hS hcap hs hN in
/-- From a quad the region stays in the quad. -/
private theorem exists_iterate_next_quad {e : Fin C.size} (he : P.IsExit K U e) (n : ℕ) :
    ∃ u, h.opened.next^[n] (cutEquiv P (.seg ⟨C.flip e, 0⟩)) = cutEquiv P u ∧
      (u = .seg ⟨C.flip e, 0⟩ ∨ u = .seg ⟨C.rot e, 0⟩ ∨
        u = .along ⟨C.rot e, ⟨0, h.count_rot_pos he.1⟩⟩ ∨
        u = .seg (P.arc ⟨C.rot e, ⟨0, h.count_rot_pos he.1⟩⟩).place) := by
  obtain ⟨q₁, q₂, q₃, q₄⟩ := h.cutNext_quad he.1 (h.count_rot_pos he.1)
  induction n with
  | zero => exact ⟨_, rfl, Or.inl rfl⟩
  | succ n ih =>
    obtain ⟨u, hu, hu'⟩ := ih
    refine ⟨P.cutNext u, (Function.iterate_succ_apply' _ _ _).trans
      ((congrArg _ hu).trans (h.unglue_next u)), ?_⟩
    rcases hu' with rfl | rfl | rfl | rfl
    exacts [Or.inr (Or.inl q₁), Or.inr (Or.inr (Or.inl q₂)), Or.inr (Or.inr (Or.inr q₃)),
      Or.inl q₄]

omit hS hcap hs in
/-- **The regions: the quads and the old lakes.** -/
private theorem card_segRegions :
    Nat.card (Quotient ((Perm.SameCycle.setoid h.opened.next).comap
        (fun x : {x : Place P.count // cutEquiv P (.seg x) ∈ N ∧
          h.opened.kind (cutEquiv P (.seg x)) = .lake} => cutEquiv P (.seg x.1)))) =
      Nat.card {e // P.IsExit K U e} +
        Nat.card (Quotient ((Perm.SameCycle.setoid (C.cut P).next).comap
          (Subtype.val : {d // d ∈ N ∧ P.IsOldLakeDart d} → Fin (C.cut P).size))) := by
  classical
  let S := {x : Place P.count // cutEquiv P (.seg x) ∈ N ∧
    h.opened.kind (cutEquiv P (.seg x)) = .lake}
  let Kb : Set S := {x | cutEquiv P (.seg x.1) ∈ P.frontierRegions K U}
  have hW := h.isUngluable_frontierRegions
  have hsat : ∀ x y, h.opened.SameRegion x y →
      x ∈ P.frontierRegions K U → y ∈ P.frontierRegions K U := by
    intro x y hxy
    obtain ⟨n, rfl⟩ := hxy.exists_iterate
    clear hxy
    intro hx
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hW.next_mem _ ih
  have hstep : ∀ u, h.opened.SameRegion (cutEquiv P u) (cutEquiv P (P.cutNext u)) := fun u => by
    have := (Perm.SameCycle.refl h.opened.next (cutEquiv P u)).apply_right
    rwa [h.unglue_next] at this
  have hsplit := card_quotient_eq_add_of_isSaturated (K := Kb)
    ((Perm.SameCycle.setoid h.opened.next).comap fun x : S => cutEquiv P (.seg x.1))
    fun x y e hx => hsat _ _ e hx
  rw [hsplit]
  refine congrArg₂ (· + ·) (Nat.card_eq_of_bijective (fun e : {e // P.IsExit K U e} =>
    (⟦⟨⟨_, h.mem_of_isEndQuadDart hN ⟨e.1, e.2, h.count_rot_pos e.2.1, Or.inl rfl⟩⟩,
      mem_frontierRegions.2 (Or.inl ⟨e.1, e.2, h.count_rot_pos e.2.1, Or.inl rfl⟩)⟩⟧ :
      Quotient _)) ⟨?_, ?_⟩).symm ?_
  · intro e e' heq
    obtain ⟨n, hn⟩ := SameRegion.exists_iterate
      (Quotient.exact heq : h.opened.SameRegion _ (cutEquiv P (.seg ⟨C.flip e'.1, 0⟩)))
    have a := h.count_rot_pos e.2.1
    obtain ⟨u, hu, hu'⟩ := h.exists_iterate_next_quad e.2 n
    obtain rfl := (cutEquiv P).injective (hn.symm.trans hu)
    have h0 := h.count_eq_zero e'.2.1
    rcases hu' with hu' | hu' | hu' | hu'
    · exact Subtype.ext (C.flip.injective (congrArg Sigma.fst (CutDart.seg.inj hu'))).symm
    · have := congrArg P.count (congrArg Sigma.fst (CutDart.seg.inj hu'))
      simp only [P.count_flip] at this
      omega
    · cases hu'
    · have := congrArg (fun z : Place P.count => (z.2 : ℕ)) (CutDart.seg.inj hu')
      simp [Point.place] at this
  · rintro ⟨⟨⟨x, hxm⟩, hxW⟩⟩
    obtain ⟨e, he, a, hu⟩ := (hN.quad_mem _ hxW).1 hxm.1
    refine ⟨⟨e, he⟩, Quotient.sound ?_⟩
    show h.opened.SameRegion (cutEquiv P (.seg ⟨C.flip e, 0⟩)) (cutEquiv P (.seg x))
    obtain ⟨q₁, q₂, q₃, -⟩ := h.cutNext_quad he.1 a
    rcases hu with hu | hu | hu | hu <;> rw [hu]
    · exact Perm.SameCycle.refl _ _
    · exact q₁ ▸ hstep _
    · cases hu
    · exact ((q₁ ▸ hstep _ : h.opened.SameRegion _ _).trans (q₂ ▸ hstep _)).trans (q₃ ▸ hstep _)
  · -- old lakes
    have hold : ∀ x : (Kbᶜ : Set S), cutEquiv P (.seg x.1.1) ∈ N ∧
        P.IsOldLakeDart (cutEquiv P (.seg x.1.1)) := fun x => by
      refine ⟨x.1.2.1, ?_, fun p hp => nomatch (cutEquiv P).injective hp⟩
      exact (kind_unglue_of_not_mem hW x.2).symm.trans x.1.2.2
    have hlift : ∀ u : {d // d ∈ N ∧ P.IsOldLakeDart d}, ∃ x : (Kbᶜ : Set S),
        h.opened.SameRegion (cutEquiv P (.seg x.1.1)) u.1 := by
      rintro ⟨d, hm, hk, hnb⟩
      obtain ⟨w, rfl⟩ := (cutEquiv P).surjective d
      have hnW : cutEquiv P w ∉ P.frontierRegions K U := hW.not_mem (by simp [hk])
      rcases w with x | q | q
      · exact ⟨⟨⟨x, hm, (kind_unglue_of_not_mem hW hnW).trans hk⟩, hnW⟩, Perm.SameCycle.refl _ _⟩
      · have e : (C.cut P).next (cutEquiv P (.along q)) = cutEquiv P (.seg (P.arc q).place) :=
          cut_next P _
        have hnW' : cutEquiv P (.seg (P.arc q).place) ∉ P.frontierRegions K U := by
          rw [← e]
          exact mt (hW.next_mem_iff _).1 hnW
        refine ⟨⟨⟨_, ?_, ?_⟩, hnW'⟩, (hstep (.along q)).symm⟩
        · show cutEquiv P (.seg (P.arc q).place) ∈ N
          rw [← e, next_apply, hN.rot_mem, hN.flip_mem]
          exact hm
        · show h.opened.kind (cutEquiv P (.seg (P.arc q).place)) = .lake
          rw [kind_unglue_of_not_mem hW hnW', ← e]
          exact ((C.cut P).kind_next _).trans hk
      · exact absurd rfl (hnb q)
    choose g hg using hlift
    exact card_quotient_eq_of_maps (fun x => ⟨_, hold x⟩) g (fun x y e => e)
      (fun x y e => ((hg x).trans (show h.opened.SameRegion x.1 y.1 from e)).trans (hg y).symm)
      (fun u => hg u) fun x => hg ⟨_, hold x⟩

/-- **The lakes of an end node have Euler characteristic two.** -/
theorem lakeEuler_eq_two {X : PatternedComplex} {f : Fin X.size → Fin h.opened.size}
    (hf : IsPartMap f) (hfN : ∀ d, d ∈ N ↔ ∃ x, f x = d)
    (hsep : X.HasSeparateCaps) (hreg : X.HasRegularVertices) : X.lakeEuler = 2 := by
  have arith : ∀ {χ : ℤ} {nVf nS nFs nQ nE nV nI nO : ℕ},
      2 * χ = 2 + 2 * (nVf : ℤ) - nS + 2 * nFs → nVf = nQ + nV → nS = nI + 2 * nQ + 2 * nE →
      nFs = nE + nO → 2 * (nV : ℤ) - nI + 2 * nO = 2 → χ = 2 := by
    intros
    omega
  exact arith (h.two_mul_lakeEuler_lower hN hs hf hfN hsep hreg) (h.card_feet hS hcap hs hN)
    (h.card_segs hS hcap hs hN) (h.card_segRegions hN) hN.inner_euler

end IsEndBall

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
