/-
A useful stage with spheres as boundary passes the final test.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.SideDisc
import Canon.Lemmas.NormalSurfaces.Knottedness.PatternGraph

/-!
# Completeness of the final test

In a good stage whose boundary components with lakes are spheres the pattern on each is connected
and every cut of it by at most three edges leaves a small part: otherwise a circle round one of
the parts would bound a disc with non-trivial boundary.

## Main results

* `PatternedComplex.IsGoodStage.passesEndTest`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles FlagSurface

variable {C : PatternedComplex} {X : List (Fin C.size)} {a : Fin C.size}

/-- A part of the pattern consists of marked darts of lakes. -/
theorem isLineDart_of_lineSetoid {x : Fin C.size} (ha : C.IsLineDart a)
    (h : C.lineSetoid X a x) : C.IsLineDart x := by
  suffices ∀ y z, C.lineSetoid X y z → (C.IsLineDart y ↔ C.IsLineDart z) from (this a x h).1 ha
  intro y z hyz
  induction hyz with
  | rel u v huv => exact iff_of_true huv.1 huv.2.1
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The cut edges are seen from both their darts. -/
theorem isCutDart_boundaryMate_iff (d : Fin C.size) :
    C.IsCutDart X (C.boundaryMate d) ↔ C.IsCutDart X d := by
  refine exists_congr fun x => and_congr_right fun _ => ?_
  constructor <;> rintro (h | h)
  · exact Or.inr (by rw [← h, boundaryMate_boundaryMate])
  · exact Or.inl (C.boundaryMate.injective h)
  · exact Or.inr (by rw [h])
  · exact Or.inl (by rw [h, boundaryMate_boundaryMate])

/-- Lines at one vertex are in one part. -/
theorem lineSetoid_of_vertexSetoid (hreg : C.HasRegularVertices) {x y : Fin C.size}
    (hx : C.IsLineDart x) (hy : C.IsLineDart y) (h : C.vertexSetoid x y) :
    C.lineSetoid X x y :=
  Relation.EqvGen.rel _ _
    ⟨hx, hy, Or.inl ((sameCycle_turn_iff_vertexSetoid hreg hx.kind_ne hy.kind_ne).2 h)⟩

/-- Branch darts by the vertices of the complex. -/
theorem three_le_card_of_isBranchDart (hreg : C.HasRegularVertices) {x : Fin C.size}
    (hx : C.IsLineDart x) (h : C.IsBranchDart x) :
    3 ≤ Nat.card {y // C.IsLineDart y ∧ C.vertexSetoid x y} :=
  h.trans_eq (Nat.card_congr (Equiv.subtypeEquivRight fun _ => and_congr_right fun hy =>
    sameCycle_turn_iff_vertexSetoid hreg hx.kind_ne hy.kind_ne))

namespace IsGoodStage

variable (hC : C.IsGoodStage)
include hC

/-- A part lies on one sphere. -/
theorem onSphere_of_lineSetoid {φ₀ : C.BoundaryFlag} {x : Fin C.size}
    (haK : C.OnSphere φ₀ a) (h : C.lineSetoid X a x) : C.OnSphere φ₀ x := by
  suffices ∀ y z, C.lineSetoid X y z → (C.OnSphere φ₀ y ↔ C.OnSphere φ₀ z) from
    (this a x h).1 haK
  intro y z hyz
  induction hyz with
  | rel u v huv =>
    rcases huv.2.2 with hc | ⟨-, rfl⟩
    · obtain ⟨hv, -⟩ := vertexSetoid_of_sameCycle_turn huv.1.kind_ne hc
      exact ⟨fun hu => hu.of_vertexSetoid hC.regular huv.2.1.kind_ne hv,
        fun hu => hu.of_vertexSetoid hC.regular huv.1.kind_ne (Setoid.symm' _ hv)⟩
    · exact onSphere_boundaryMate_iff.symm
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

omit hC in
/-- A part is joined within any side that holds it. -/
theorem sideJoin_of_lineSetoid {φ₀ : C.BoundaryFlag} {T : Fin C.size → Bool}
    (hT : ∀ d e, C.vertexSetoid d e → T d = T e) {b : Bool} {x : Fin C.size}
    (hK : ∀ y, C.lineSetoid X a y → C.OnSphere φ₀ y ∧ T y = b) (h : C.lineSetoid X a x) :
    C.sideJoin φ₀ T a x := by
  suffices ∀ y z, C.lineSetoid X y z → C.lineSetoid X a y → C.sideJoin φ₀ T y z from
    this a x h (Setoid.refl' _ _)
  intro y z hyz
  induction hyz with
  | rel u v huv =>
    intro hu
    have hv : C.lineSetoid X a v := Setoid.trans' _ hu (Relation.EqvGen.rel _ _ huv)
    rcases huv.2.2 with hc | ⟨-, rfl⟩
    · exact Relation.EqvGen.rel _ _
        (Or.inl (vertexSetoid_of_sameCycle_turn huv.1.kind_ne hc).1)
    · have hn := vertexSetoid_next_of_line huv.1
      refine Setoid.trans' _ (Relation.EqvGen.rel _ _ (Or.inr ⟨(hK u hu).1, ?_, rfl⟩))
        (Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inl hn)))
      rw [← hT _ _ hn, (hK u hu).2, (hK _ hv).2]
  | refl => exact fun _ => Setoid.refl' _ _
  | symm y z hyz ih =>
    exact fun hz => Setoid.symm' _ (ih (Setoid.trans' _ hz (Setoid.symm' _ hyz)))
  | trans y z w hyz _ ih ih' =>
    exact fun hy => Setoid.trans' _ (ih hy) (ih' (Setoid.trans' _ hy hyz))

/-- **A part within a trivial side is small.** -/
theorem isSmallPart_of_isTrivialOn {φ₀ : C.BoundaryFlag} {s : Fin C.size → Bool}
    (hs : C.IsTrivialOn φ₀ s) (hsv : ∀ d e, C.vertexSetoid d e → s d = s e)
    (ha : C.IsLineDart a) (haK : C.OnSphere φ₀ a) (hsK : ∀ x, C.lineSetoid X a x → s x = true) :
    C.IsSmallPart X a := by
  classical
  refine ⟨not_le.1 fun hle => ?_, fun e f he hf hbe hbf => ?_⟩
  · have hl : ∀ {x}, C.lineSetoid X a x → C.IsLineDart x := isLineDart_of_lineSetoid ha
    let E := {e // C.lineSetoid X a e ∧ ¬ C.IsCutDart X e}
    let S := (Perm.SameCycle.setoid C.turn).comap
      (Subtype.val : {e // C.lineSetoid X a e} → Fin C.size)
    have : Nonempty (Quotient S) := ⟨Quotient.mk S ⟨a, Setoid.refl' _ _⟩⟩
    have : 0 < Nat.card (Quotient S) := Nat.card_pos
    have : Nonempty E :=
      (Nat.card_pos_iff.1 (show 0 < Nat.card E by simp only [E, S] at *; omega)).1
    have hmem : ∀ e : E, C.lineSetoid X a (C.boundaryMate e.1) ∧
        ¬ C.IsCutDart X (C.boundaryMate e.1) := fun e =>
      ⟨Setoid.trans' _ e.2.1 (Relation.EqvGen.rel _ _
        ⟨hl e.2.1, (hl e.2.1).boundaryMate, Or.inr ⟨e.2.2, rfl⟩⟩),
        fun h => e.2.2 ((isCutDart_boundaryMate_iff _).1 h)⟩
    obtain ⟨B, hB₀, hBm, hBeven⟩ := exists_even_subset (A := E) (Q := Quotient S)
      (fun e => ⟨C.boundaryMate e.1, hmem e⟩)
      (fun e => Subtype.ext (boundaryMate_boundaryMate _))
      (fun e h => boundaryMate_ne (hl e.2.1).kind_ne (congrArg Subtype.val h))
      (fun e => Quotient.mk S ⟨e.1, e.2.1⟩) hle
    have hA := hs.no_circle (Subtype.val '' B) (fun d hd => ?_) fun d hd => ?_
    · obtain ⟨e, he⟩ := hB₀
      exact (Set.eq_empty_iff_forall_notMem.1 hA e.1) ⟨e, he, rfl⟩
    · obtain ⟨e, he, rfl⟩ := hd
      refine ⟨hC.onSphere_of_lineSetoid haK e.2.1, hl e.2.1, hsK _ e.2.1, ?_, _, hBm e he, rfl⟩
      rw [← hsv _ _ (vertexSetoid_next_of_line (hl e.2.1))]
      exact hsK _ (hmem e).1
    · obtain ⟨e, he, rfl⟩ := hd
      refine Eq.mp (congrArg Even (Nat.card_congr ?_)) (hBeven (Quotient.mk S ⟨e.1, e.2.1⟩))
      refine Equiv.ofBijective (fun x => ⟨x.1.1, ⟨x.1, x.2.1, rfl⟩, ?_⟩) ⟨fun x y h => ?_, ?_⟩
      · exact Setoid.symm' _ ((sameCycle_turn_iff_vertexSetoid hC.regular (hl x.1.2.1).kind_ne
          (hl e.2.1).kind_ne).1 (Quotient.exact x.2.2))
      · exact Subtype.ext (Subtype.ext (congrArg (fun z => z.1) h :))
      · rintro ⟨_, ⟨y, hy, rfl⟩, hey⟩
        exact ⟨⟨y, hy, Quotient.sound ((sameCycle_turn_iff_vertexSetoid hC.regular
          (hl y.2.1).kind_ne (hl e.2.1).kind_ne).2 (Setoid.symm' _ hey))⟩, rfl⟩
  · have hel := isLineDart_of_lineSetoid ha he
    have hfl := isLineDart_of_lineSetoid ha hf
    exact (sameCycle_turn_iff_vertexSetoid hC.regular hel.kind_ne hfl.kind_ne).2
      (hs.branch_unique e f (hC.onSphere_of_lineSetoid haK he) hel (hsK e he)
        (hC.onSphere_of_lineSetoid haK hf) hfl (hsK f hf)
        (three_le_card_of_isBranchDart hC.regular hel hbe)
        (three_le_card_of_isBranchDart hC.regular hfl hbf))

/-- **Of two parts on one sphere with at most six darts of the cut, one is small.** -/
theorem isSmallPart_or {φ₀ : C.BoundaryFlag} (hS : C.IsSphereAt φ₀) {e : Fin C.size}
    (hcard : Nat.card {d // C.IsCutDart X d} ≤ 6)
    (ha : C.IsLineDart a) (haK : C.OnSphere φ₀ a) (he : C.IsLineDart e) (heK : C.OnSphere φ₀ e)
    (hne : ¬ C.lineSetoid X a e) : C.IsSmallPart X a ∨ C.IsSmallPart X e := by
  classical
  have h₀ : C.kind φ₀.1.1 = .lake :=
    (hC.separateCaps.kind_eq_of_flagSetoid haK.2).symm.trans ha.2
  let T : Fin C.size → Bool := fun d => decide (∃ x, C.lineSetoid X a x ∧ C.vertexSetoid d x)
  have hTv : ∀ d d', C.vertexSetoid d d' → T d = T d' := fun d d' h => decide_eq_decide.2
    (exists_congr fun x => and_congr_right fun _ =>
      ⟨Setoid.trans' _ (Setoid.symm' _ h), Setoid.trans' _ h⟩)
  have hTtrue : ∀ x, C.lineSetoid X a x → T x = true := fun x hx =>
    decide_eq_true ⟨x, hx, Setoid.refl' _ _⟩
  have hTmem : ∀ x, C.IsLineDart x → T x = true → C.lineSetoid X a x := fun x hx hT => by
    obtain ⟨y, hy, hxy⟩ := of_decide_eq_true hT
    exact Setoid.trans' _ hy (Setoid.symm' _
      (lineSetoid_of_vertexSetoid hC.regular hx (isLineDart_of_lineSetoid ha hy) hxy))
  have hTfalse : ∀ x, C.lineSetoid X e x → T x = false := fun x hx =>
    Bool.eq_false_iff.2 fun h => hne
      (Setoid.trans' _ (hTmem x (isLineDart_of_lineSetoid he hx) h) (Setoid.symm' _ hx))
  have hkeep : ∀ d, C.IsLineDart d → ¬ C.IsCutDart X d → T d = true →
      T (C.next d) = true := fun d hd hX hT => by
    rw [← hTv _ _ (vertexSetoid_next_of_line hd)]
    exact hTtrue _ (Setoid.trans' _ (hTmem d hd hT)
      (Relation.EqvGen.rel _ _ ⟨hd, hd.boundaryMate, Or.inr ⟨hX, rfl⟩⟩))
  have hcutT : ∀ d, C.IsLineDart d → ¬ C.IsCutDart X d → T d = T (C.next d) := by
    intro d hd hX
    have hback : T (C.next d) = true → T d = true := fun hT => by
      have h := hkeep _ hd.boundaryMate (fun h => hX ((isCutDart_boundaryMate_iff d).1 h))
        ((hTv _ _ (vertexSetoid_next_of_line hd)).trans hT)
      rw [← hTv _ _ (vertexSetoid_next_of_line hd.boundaryMate), boundaryMate_boundaryMate] at h
      exact h
    have hfwd := hkeep d hd hX
    revert hback hfwd
    cases T d <;> cases T (C.next d) <;> simp
  have hTconn : ∀ d, C.OnSphere φ₀ d → T d = true → C.sideJoin φ₀ T d a := fun d _ hd => by
    obtain ⟨x, hx, hdx⟩ := of_decide_eq_true hd
    exact Setoid.trans' _ (Relation.EqvGen.rel _ _ (Or.inl hdx)) (Setoid.symm' _
      (sideJoin_of_lineSetoid hTv (fun y hy => ⟨hC.onSphere_of_lineSetoid haK hy, hTtrue y hy⟩)
        hx))
  obtain ⟨t, htv, htjoin, httrue, htfalse, htcut, d₀, hd₀, hd₀ne⟩ :=
    exists_division hTv haK (hTtrue a (Setoid.refl' _ _)) heK (hTfalse e (Setoid.refl' _ _))
      hTconn
  have hcut : Nat.card {d // C.IsLineDart d ∧ C.OnSphere φ₀ d ∧ t d ≠ t (C.next d)} ≤ 6 := by
    refine le_trans (Nat.card_le_card_of_injective (fun d => (⟨d.1, ?_⟩ : {d // C.IsCutDart X d}))
      fun x y h => Subtype.ext (congrArg (fun z => z.1) h)) hcard
    by_contra hX
    exact htcut d.1 d.2.2.1 d.2.2.2 (hcutT d.1 d.2.1 hX)
  rcases hC.exists_trivialSide h₀ hS htv htjoin hd₀ hd₀ne hcut with hs | hs
  · exact Or.inl (hC.isSmallPart_of_isTrivialOn hs htv ha haK fun x hx => httrue x (hTtrue x hx))
  · refine Or.inr (hC.isSmallPart_of_isTrivialOn hs (fun d d' h => by rw [htv d d' h]) he heK
      fun x hx => ?_)
    show (!t x) = true
    rw [htfalse x (hTfalse x hx) (Setoid.symm' _ (sideJoin_of_lineSetoid hTv
      (fun y hy => ⟨hC.onSphere_of_lineSetoid heK hy, hTfalse y hy⟩) hx))]
    rfl

/-- **A useful stage with spheres as boundary passes the final test.** -/
theorem passesEndTest (hS : ∀ φ : C.BoundaryFlag, C.kind φ.1.1 = .lake → C.IsSphereAt φ) :
    C.PassesEndTest where
  closed := hC.closedMarks
  sphere := hS
  connected φ ψ hφ hψ h := by
    by_contra hne
    have hφK : C.OnSphere φ φ.1.1 := onSphere_of_flag (Setoid.refl' _ φ)
    have hψK : C.OnSphere φ ψ.1.1 := onSphere_of_flag h
    have hcard : Nat.card {d // C.IsCutDart [] d} ≤ 6 := by
      have : IsEmpty {d // C.IsCutDart [] d} := ⟨fun d => by obtain ⟨x, hx, -⟩ := d.2; simp at hx⟩
      rw [Nat.card_of_isEmpty]
      omega
    have hnot : ∀ b, C.IsLineDart b → ¬ C.IsSmallPart [] b := fun b hb hsmall => by
      classical
      have hcirc := hsmall.1
      let S := (Perm.SameCycle.setoid C.turn).comap
        (Subtype.val : {e // C.lineSetoid [] b e} → Fin C.size)
      have h2 : 2 * Nat.card (Quotient S) ≤ Nat.card {e // C.lineSetoid [] b e} := by
        have : Fintype (Quotient S) := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Finset.card_univ,
          ← Finset.card_univ (α := {e // C.lineSetoid [] b e})]
        refine Finset.mul_card_image_le_card_of_maps_to (f := fun x => Quotient.mk S x)
          (fun _ _ => Finset.mem_univ _) 2 fun q _ => ?_
        induction q using Quotient.ind with
        | _ x =>
          obtain ⟨y, hyx, hy, hxy⟩ := hC.closedMarks x.1 (isLineDart_of_lineSetoid hb x.2)
          have hy' : C.lineSetoid [] b y := Setoid.trans' _ x.2 (Relation.EqvGen.rel _ _
            ⟨isLineDart_of_lineSetoid hb x.2, hy, Or.inl hxy⟩)
          refine (Finset.card_pair (a := x) (b := ⟨y, hy'⟩)
            fun e => hyx (congrArg Subtype.val e).symm).symm.le.trans (Finset.card_le_card ?_)
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          rcases hz with rfl | rfl
          · rfl
          · exact Quotient.sound (Perm.SameCycle.symm hxy)
      have heq : Nat.card {e // C.lineSetoid [] b e ∧ ¬ C.IsCutDart [] e} =
          Nat.card {e // C.lineSetoid [] b e} :=
        Nat.card_congr (Equiv.subtypeEquivRight fun e => and_iff_left (by simp [IsCutDart]))
      change _ < 2 * Nat.card (Quotient S) at hcirc
      omega
    rcases hC.isSmallPart_or (hS φ hφ.2) hcard hφ hφK hψ hψK hne with h' | h'
    exacts [hnot _ hφ h', hnot _ hψ h']
  cut a b c ha _ _ hne _ := by
    let φ₀ : C.BoundaryFlag := (⟨a, ha.kind_ne⟩, false)
    have haK : C.OnSphere φ₀ a := ⟨ha.kind_ne, Setoid.refl' _ _⟩
    refine hC.isSmallPart_or (hS φ₀ ha.2) ?_ ha haK ha.boundaryMate
      (onSphere_boundaryMate_iff.2 haK) hne
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine le_trans (Finset.card_le_card (t := {a, C.boundaryMate a, b, C.boundaryMate b,
      c, C.boundaryMate c}) fun d hd => ?_) Finset.card_le_six
    obtain ⟨x, hx, hdx⟩ := (Finset.mem_filter.1 hd).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> rcases hdx with rfl | rfl <;> simp

end IsGoodStage

end NormalSurfaces.Knottedness.PatternedComplex
