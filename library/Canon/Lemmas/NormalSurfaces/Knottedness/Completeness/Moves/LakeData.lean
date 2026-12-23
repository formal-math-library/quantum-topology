/-
Surfaces that agree in the lakes, and the disc in a surface with one circle in them.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Competitor
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Moves.BandSide
import Canon.Lemmas.NormalSurfaces.Knottedness.Disc
import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Surfaces that agree in the lakes

Whether the boundary of a surface is trivial depends on its points and arcs in the lakes only. A
surface whose double has no defect and whose points in the lakes lie on one circle holds a disc
with all of them, and a disc is two-sided.

## Main definitions

* `PatternedComplex.Pattern.IsLakeCopy`: the same points and arcs in the lakes.
* `PatternedComplex.Pattern.LakeJoined`: points joined along the boundary of the surface.
* `PatternedComplex.Pattern.HasDiscBoundary`: no defect of the double and one circle in the lakes.

## Main results

* `PatternedComplex.Pattern.IsLakeCopy.exists_isTrivialSide`,
  `PatternedComplex.Pattern.IsLakeCopy.hasTrivialBoundary`.
* `PatternedComplex.Pattern.HasDiscBoundary.exists_disc`.
* `PatternedComplex.Pattern.IsDisc.exists_isCoorientation`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

variable {C : PatternedComplex}

/-- A dart in a lake is not glued. -/
theorem ne_glued_of_lake {d : Fin C.size} (h : C.kind d = .lake) : C.kind d ≠ .glued := by
  rw [h]
  decide

namespace Pattern

variable (P : C.Pattern)

/-- The same numbers of points in the lakes with the same arcs between them. -/
structure IsLakeCopy (Q P : C.Pattern) : Prop where
  /-- A lake has the same numbers. -/
  count : ∀ d, C.kind d = .lake → Q.count d = P.count d
  /-- The arcs join the same numbers. -/
  arc : ∀ (q : Point Q.count) (p : Point P.count), C.kind p.1 = .lake → q.1 = p.1 →
    q.2.1 = p.2.1 → (Q.arc q).1 = (P.arc p).1 ∧ (Q.arc q).2.1 = (P.arc p).2.1

/-- Points joined along the boundary of the surface. -/
def LakeJoined : Setoid (Point P.count) :=
  Relation.EqvGen.setoid fun x y => C.kind x.1 = .lake ∧ (y = P.arc x ∨ y = P.matePoint x)

/-- The double has no defect and the points in the lakes are on one circle. -/
structure HasDiscBoundary : Prop where
  /-- The double has no defect. -/
  defect : P.doubleDefect = 0
  /-- There is a point in a lake. -/
  exists_lake : ∃ p : Point P.count, C.kind p.1 = .lake
  /-- The points in the lakes are on one circle. -/
  joined : ∀ p q : Point P.count, C.kind p.1 = .lake → C.kind q.1 = .lake → P.LakeJoined p q

variable {P}

/-- Points joined along the boundary lie in one component. -/
theorem component_of_lakeJoined {p q : Point P.count} (h : P.LakeJoined p q) :
    Relation.EqvGen (fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) p q := by
  induction h with
  | rel x y hxy =>
    obtain ⟨hx, rfl | rfl⟩ := hxy
    · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
    · have hm := (P.circleSetoid_iff_matePoint (p := x) (q := P.matePoint x) (ne_glued_of_lake hx)
        (by rw [P.fst_matePoint]; exact kind_boundaryMate_ne (ne_glued_of_lake hx))).2 (Or.inr rfl)
      exact circleSetoid_le (r := Relation.EqvGen.setoid fun x y =>
          y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x)
        (fun z => Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl)))
        (fun z => Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))) hm
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

/-- A disc has no defect and one circle in the lakes. -/
theorem IsDisc.hasDiscBoundary (hP : P.IsDisc) : P.HasDiscBoundary := by
  obtain ⟨p₀, hp₀⟩ := hP.2.2
  refine ⟨?_, ⟨p₀, hp₀⟩, fun p q hp hq => ?_⟩
  · have h := cost_eq_of_isConnected hP.1 (ne_glued_of_lake hp₀)
    rw [cost, hP.2.1] at h
    omega
  have key : ∀ x y : Point P.count, C.kind x.1 = .lake → P.turnPoint.SameCycle x y →
      C.kind y.1 ≠ .glued ∧ (C.kind y.1 = .lake → P.LakeJoined x y) := by
    intro x y hx h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => exact ⟨ne_glued_of_lake hx, fun _ => Setoid.refl' _ _⟩
    | succ n ih =>
      obtain ⟨hk, ih⟩ := ih
      rw [pow_succ', Perm.mul_apply, turnPoint_apply, P.kind_arc]
      generalize (P.turnPoint ^ n) x = z at hk ih
      have hm : C.kind (P.matePoint z).1 ≠ .glued := by
        rw [P.fst_matePoint]
        exact kind_boundaryMate_ne hk
      refine ⟨hm, fun hml => ?_⟩
      have hzl : C.kind z.1 = .lake := by
        rcases hkz : C.kind z.1 with _ | _ | _
        all_goals first
          | rfl
          | exact absurd hkz hk
          | skip
        exfalso
        have h₀ : P.count (P.matePoint z).1 = 0 := by
          rw [P.fst_matePoint, P.count_boundaryMate]
          exact P.count_eq_zero_of_cap _ hkz
        have := (P.matePoint z).2.2
        omega
      exact Setoid.trans' _ (ih hzl) (Setoid.trans' _
        (Relation.EqvGen.rel _ _ ⟨hzl, Or.inr rfl⟩) (Relation.EqvGen.rel _ _ ⟨hml, Or.inl rfl⟩))
  rcases hP.sameCycle_turnPoint_or hp hq with h | h
  · exact (key p q hp h).2 hq
  · refine Setoid.trans' _ (Relation.EqvGen.rel _ _ ⟨hp, Or.inr rfl⟩) ((key _ q ?_ h).2 hq)
    rcases hkm : C.kind (P.matePoint p).1 with _ | _ | _
    all_goals first
      | rfl
      | exact absurd hkm (by rw [P.fst_matePoint]; exact kind_boundaryMate_ne (ne_glued_of_lake hp))
      | skip
    exfalso
    have := P.count_eq_zero_of_cap _ hkm
    have := (P.matePoint p).2.2
    omega

/-- **The disc of a surface with one circle in the lakes.** -/
theorem HasDiscBoundary.exists_disc (h : P.HasDiscBoundary) :
    ∃ Q : C.Pattern, Q.IsDisc ∧ Q.IsLakeCopy P ∧ ∀ d, Q.count d ≤ P.count d := by
  classical
  obtain ⟨p₀, hp₀⟩ := h.exists_lake
  set keep : Point P.count → Prop := fun q =>
    Relation.EqvGen (fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) p₀ q
    with hkeep
  have hpart : P.IsPartition keep := P.isPartition_component p₀
  have hall : ∀ q : Point P.count, C.kind q.1 = .lake → keep q := fun q hq =>
    component_of_lakeJoined (h.joined p₀ q hp₀ hq)
  have hnum : ∀ d, C.kind d = .lake → keptNumbers keep d = Finset.univ := fun d hd =>
    Finset.eq_univ_iff_forall.2 fun i => by simp [keptNumbers, hall ⟨d, i⟩ hd]
  have hold : ∀ q : Point (part hpart).count, C.kind q.1 = .lake →
      (oldPoint keep q).2.1 = q.2.1 := fun q hq => by
    have hc : partCount keep q.1 = P.count q.1 := by
      rw [partCount, hnum q.1 hq, Finset.card_univ, Fintype.card_fin]
    have e := Finset.orderEmbOfFin_unique (s := keptNumbers keep q.1) rfl
      (f := fun i => Fin.cast hc i) (fun i => by rw [hnum q.1 hq]; exact Finset.mem_univ _)
      fun a b hab => hab
    exact (congrArg Fin.val (congrFun e q.2)).symm
  refine ⟨part hpart, ⟨P.isConnected_component p₀, ?_, ?_⟩, ⟨fun d hd => ?_, ?_⟩, fun d => ?_⟩
  rotate_left
  · obtain ⟨q, hq⟩ := exists_oldPoint keep (hall p₀ hp₀)
    exact ⟨q, (congrArg (fun x : Point P.count => C.kind x.1) hq).trans hp₀⟩
  · show partCount keep d = P.count d
    rw [partCount, hnum d hd, Finset.card_univ, Fintype.card_fin]
  · intro q p hp h₁ h₂
    have hq : C.kind q.1 = .lake := h₁ ▸ hp
    have e : oldPoint keep q = p := Point.ext_val h₁ ((hold q hq).trans h₂)
    have e' := congrArg P.arc e
    rw [← oldPoint_partArc hpart q] at e'
    refine ⟨congrArg Sigma.fst e', ?_⟩
    rw [← congrArg (fun x : Point P.count => x.2.1) e']
    refine (hold _ ?_).symm
    show C.kind ((part hpart).arc q).1 = .lake
    rw [(part hpart).kind_arc]
    exact hq
  · show partCount keep d ≤ P.count d
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  · obtain ⟨q, hq⟩ := exists_oldPoint keep (hall p₀ hp₀)
    have hql : C.kind q.1 = .lake :=
      (congrArg (fun x : Point P.count => C.kind x.1) hq).trans hp₀
    have hc := cost_eq_of_isConnected (P.isConnected_component p₀) (ne_glued_of_lake hql)
    have := doubleDefect_eq_add hpart
    have := (part hpart).doubleDefect_nonneg
    have := (part hpart.compl).doubleDefect_nonneg
    have := h.defect
    rw [cost] at hc
    omega

/-- A colouring of a copy in the lakes gives one of the surface. -/
theorem IsLakeCopy.exists_isColouring {Q : C.Pattern} (h : Q.IsLakeCopy P)
    {colQ : Place Q.count → Bool} (hQ : Q.IsColouring colQ) :
    ∃ col, P.IsColouring col ∧ ∀ (x : Place P.count) (hx : C.kind x.1 = .lake),
      col x = colQ ⟨x.1, ⟨x.2.1, by rw [h.count _ hx]; exact x.2.2⟩⟩ := by
  let tr : ∀ x : Place P.count, C.kind x.1 = .lake → Place Q.count := fun x hx =>
    ⟨x.1, ⟨x.2.1, by rw [h.count _ hx]; exact x.2.2⟩⟩
  let f : Place P.count → Bool := fun x =>
    if hx : C.kind x.1 = .lake then colQ (tr x hx) else false
  have hmateQ : ∀ (x : Place P.count) (hx : C.kind x.1 = .lake)
      (hm : C.kind (P.mateGap x).1 = .lake), tr (P.mateGap x) hm = Q.mateGap (tr x hx) :=
    fun x hx hm => Place.ext_val rfl (by
      show (P.mateGap x).2.1 = (Q.mateGap (tr x hx)).2.1
      rw [val_mateGap, val_mateGap]
      show _ = Q.count x.1 - x.2.1
      rw [h.count _ hx])
  obtain ⟨col, hseg, hcol'⟩ := exists_segment_colour (P := P) f fun x hx hm => by
    simp only [f, dif_pos hx, dif_pos hm, hmateQ x hx hm]
    exact hQ.apply_mateGap (x := tr x hx) hx
  have hcol : ∀ (x : Place P.count) (hx : C.kind x.1 = .lake), col x = colQ (tr x hx) :=
    fun x hx => by
      rw [hcol' x hx]
      exact dif_pos hx
  refine ⟨col, isColouring_of_steps hseg
    (fun d hd => by
      rw [hcol _ ((C.kind_next d).trans hd), hcol _ hd]
      refine Eq.trans ?_ ((hQ.corner d hd).trans ?_)
      · exact congrArg colQ (Place.ext_val rfl rfl)
      · exact congrArg colQ (Place.ext_val rfl (by simp [tr, h.count d hd])))
    (fun p hp => by
      rw [hcol _ hp, hcol (P.gapBefore p) hp]
      let q : Point Q.count := ⟨p.1, ⟨p.2.1, by rw [h.count _ hp]; exact p.2.2⟩⟩
      refine Eq.trans ?_ ((hQ.point q hp).trans ?_)
      · exact congrArg colQ (Place.ext_val rfl rfl)
      · exact congrArg (fun y => !colQ y) (Place.ext_val rfl rfl)), hcol⟩

/-- **A trivial side of a copy in the lakes is one of the surface**, with the same colours at the
tails in lakes. -/
theorem IsLakeCopy.exists_isTrivialSide {Q : C.Pattern} (h : Q.IsLakeCopy P)
    (hsep : C.HasSeparateCaps) {colQ : Place Q.count → Bool} (hQ : Q.IsTrivialSide colQ) :
    ∃ col, P.IsTrivialSide col ∧ ∀ d, C.kind d = .lake → col ⟨d, 0⟩ = colQ ⟨d, 0⟩ := by
  classical
  let tr : ∀ x : Place P.count, C.kind x.1 = .lake → Place Q.count := fun x hx =>
    ⟨x.1, ⟨x.2.1, by rw [h.count _ hx]; exact x.2.2⟩⟩
  obtain ⟨col, hcolP, hcol⟩ := h.exists_isColouring hQ.isColouring
  have hzero : ∀ d, C.kind d = .lake → col ⟨d, 0⟩ = colQ ⟨d, 0⟩ := fun d hd =>
    (hcol ⟨d, 0⟩ hd).trans (congrArg colQ (Place.ext_val rfl rfl))
  have hmateQ : ∀ (x : Place P.count) (hx : C.kind x.1 = .lake)
      (hm : C.kind (P.mateGap x).1 = .lake), tr (P.mateGap x) hm = Q.mateGap (tr x hx) :=
    fun x hx hm => Place.ext_val rfl (by
      show (P.mateGap x).2.1 = (Q.mateGap (tr x hx)).2.1
      rw [val_mateGap, val_mateGap]
      show _ = Q.count x.1 - x.2.1
      rw [h.count _ hx])
  let e : P.sideGaps col ≃ Q.sideGaps colQ :=
    { toFun := fun x => ⟨tr x.1 x.2.1, x.2.1, (hcol x.1 x.2.1).symm.trans x.2.2⟩
      invFun := fun y => ⟨⟨y.1.1, ⟨y.1.2.1, by rw [← h.count _ y.2.1]; exact y.1.2.2⟩⟩, y.2.1,
        (hcol _ y.2.1).trans ((congrArg colQ (Place.ext_val rfl rfl)).trans y.2.2)⟩
      left_inv := fun x => Subtype.ext (Place.ext_val rfl rfl)
      right_inv := fun y => Subtype.ext (Place.ext_val rfl rfl) }
  have hgap : ∀ x y : P.sideGaps col, P.gapSetoid x.1 y.1 ↔ Q.gapSetoid (e x).1 (e y).1 := by
    intro x y
    have hg : ∀ u : P.sideGaps col, C.kind u.1.1 ≠ .glued := fun u => ne_glued_of_lake u.2.1
    rw [P.gapSetoid_iff_mateGap (hg x) (hg y),
      Q.gapSetoid_iff_mateGap (x := (e x).1) (y := (e y).1) (hg x) (hg y)]
    have hval : ∀ a b : P.sideGaps col, a.1 = b.1 ↔ (e a).1 = (e b).1 := fun a b =>
      ⟨fun h' => congrArg (fun t => (e t).1) (Subtype.ext h'),
        fun h' => congrArg Subtype.val (e.injective (Subtype.ext h'))⟩
    have hm := hcolP.mem_side_mateGap hsep x
    rw [show Q.mateGap (e x).1 = (e ⟨_, hm⟩).1 from (hmateQ x.1 x.2.1 hm.1).symm]
    exact or_congr (hval y x) (hval y ⟨_, hm⟩)
  have hnext : ∀ x : P.sideGaps col, sidePerm hQ.isColouring (e x) = e (sidePerm hcolP x) := by
    intro x
    refine Subtype.ext ((val_sidePerm hQ.isColouring (e x)).trans ?_)
    show Q.nextGap (tr x.1 x.2.1) = tr (sidePerm hcolP x).1 (sidePerm hcolP x).2.1
    have hv := val_sidePerm hcolP x
    by_cases hlt : x.1.2.1 < P.count x.1.1
    · have hlt' : (tr x.1 x.2.1).2.1 < Q.count (tr x.1 x.2.1).1 := by
        show x.1.2.1 < Q.count x.1.1
        rwa [h.count _ x.2.1]
      rw [nextGap, dif_pos hlt] at hv
      rw [nextGap, dif_pos hlt']
      obtain ⟨a, b⟩ := h.arc ⟨x.1.1, ⟨x.1.2.1, hlt'⟩⟩ ⟨x.1.1, ⟨x.1.2.1, hlt⟩⟩ x.2.1 rfl rfl
      refine Place.ext_val (a.trans (congrArg (fun u : Place P.count => u.1) hv).symm) ?_
      show (Q.arc _).2.1 + 1 = (sidePerm hcolP x).1.2.1
      rw [hv]
      exact congrArg (· + 1) b
    · have hlt' : ¬ (tr x.1 x.2.1).2.1 < Q.count (tr x.1 x.2.1).1 := by
        show ¬ x.1.2.1 < Q.count x.1.1
        rwa [h.count _ x.2.1]
      rw [nextGap, dif_neg hlt] at hv
      rw [nextGap, dif_neg hlt']
      exact Place.ext_val (congrArg (fun u : Place P.count => u.1) hv).symm
        (congrArg (fun u : Place P.count => u.2.1) hv).symm
  have hface : ∀ x y : P.sideGaps col,
      P.faceSetoid x.1 y.1 ↔ Q.faceSetoid (e x).1 (e y).1 := by
    intro x y
    rw [← sameCycle_sidePerm_iff hcolP, ← sameCycle_sidePerm_iff hQ.isColouring]
    constructor <;> intro hh <;> obtain ⟨n, hn⟩ := hh.exists_nat_pow_eq <;> refine ⟨n, ?_⟩ <;>
      rw [zpow_natCast]
    · rw [pow_apply_of_semiconj hnext, hn]
    · rw [pow_apply_of_semiconj hnext] at hn
      exact e.injective hn
  have hiff : ∀ d, C.kind d = .lake ∧ col ⟨d, 0⟩ = true ↔
      C.kind d = .lake ∧ colQ ⟨d, 0⟩ = true := fun d =>
    and_congr_right fun hd => by rw [hzero d hd]
  have hmark : ∀ d, P.IsMarkedTail col d ↔ Q.IsMarkedTail colQ d := fun d =>
    and_congr_right fun _ => hiff d
  refine ⟨col, ⟨hcolP, isDiscSide_iff.2 ⟨?_, ?_⟩, fun d d' hd hd' => ?_, fun A hA hev => ?_⟩,
    hzero⟩
  · refine sideJoined_of_map hQ.isColouring (isDiscSide_iff.1 hQ.isDiscSide).1 e.symm
      (fun x y hxy => ?_) (fun x => ?_) fun z => ⟨e z, by
        rw [e.symm_apply_apply]
        exact Relation.EqvGen.refl _⟩
    · refine Relation.EqvGen.rel _ _ (Or.inl ((hgap _ _).2 ?_))
      rw [e.apply_symm_apply, e.apply_symm_apply, hxy]
      exact Q.gapSetoid_boundaryMate (ne_glued_of_lake x.2.1) _
    · obtain ⟨z, rfl⟩ := e.surjective x
      rw [hnext, e.symm_apply_apply, e.symm_apply_apply]
      exact sideJoined_sidePerm hcolP z
  · rw [← (isDiscSide_iff.1 hQ.isDiscSide).2]
    simp only [sideEuler, innerVertices]
    rw [Nat.card_congr (Quotient.congr e (ra := P.gapSetoid.comap Subtype.val)
        (rb := Q.gapSetoid.comap Subtype.val) hgap),
      Nat.card_congr (Quotient.congr e (ra := P.faceSetoid.comap Subtype.val)
        (rb := Q.faceSetoid.comap Subtype.val) hface),
      Nat.card_congr (Quotient.congr (Equiv.subtypeEquivRight hiff)
        (ra := C.vertexSetoid.comap Subtype.val) (rb := C.vertexSetoid.comap Subtype.val)
        fun _ _ => Iff.rfl)]
  · have hbr : ∀ d, P.IsBranch col d → Q.IsBranch colQ d := fun d hd =>
      ⟨(hmark d).1 hd.1, hd.2.trans_eq (Nat.card_congr (Equiv.subtypeEquivRight fun x =>
        and_congr (hmark x) Iff.rfl))⟩
    exact hQ.branch_unique d d' (hbr d hd) (hbr d' hd')
  · refine hQ.no_circle A (fun d hd => ?_) hev
    obtain ⟨hm, hc, e', he', hne, hg⟩ := hA d hd
    refine ⟨(hmark d).1 hm, (h.count d hm.2.1).trans hc, e', he', hne, ?_⟩
    have hm' := (hA e' he').1
    have := (hgap ⟨⟨d, 0⟩, hm.2⟩ ⟨⟨e', 0⟩, hm'.2⟩).1 hg
    exact (Place.ext_val rfl rfl : (e ⟨⟨d, 0⟩, hm.2⟩).1 = ⟨d, 0⟩) ▸
      (Place.ext_val rfl rfl : (e ⟨⟨e', 0⟩, hm'.2⟩).1 = ⟨e', 0⟩) ▸ this

/-- **The boundary of a copy in the lakes is trivial with that of the surface.** -/
theorem IsLakeCopy.hasTrivialBoundary {Q : C.Pattern} (h : Q.IsLakeCopy P)
    (hsep : C.HasSeparateCaps) : Q.HasTrivialBoundary → P.HasTrivialBoundary :=
  fun ⟨_, hQ⟩ =>
    have ⟨col, hcol, _⟩ := h.exists_isTrivialSide hsep hQ
    ⟨col, hcol⟩

open Classical in
/-- **A disc is two-sided.** -/
theorem IsDisc.exists_isCoorientation (hP : P.IsDisc) :
    ∃ s, P.IsCoorientation s := by
  obtain ⟨κ, hκa, hκf⟩ := exists_alternating P.arc_arc P.arc_ne P.flipPoint_flipPoint
  obtain ⟨ε, hεf, hεg⟩ := exists_alternating C.flip_flip C.flip_ne C.glue_glue
  let z : Bool → ZMod 2 := fun b => if b then 1 else 0
  let ψ : Point P.count → Multiplicative (ZMod 2) := fun p =>
    Multiplicative.ofAdd (z (κ p) + z (ε p.1))
  have hz : ∀ b, z (!b) = z b + 1 := by decide
  have hψ : ∀ p, ψ (P.flipPoint p) = ψ p := fun p => by
    simp only [ψ, hκf p (P.flipPoint_ne p), fst_flipPoint, hεf, hz]
    refine congrArg Multiplicative.ofAdd ?_
    generalize z (κ p) = a
    generalize z (ε p.1) = b
    revert a b
    decide
  have hd : ∀ p, (ψ p)⁻¹ * ψ (P.arc p) =
      Multiplicative.ofAdd (1 + z (ε p.1) + z (ε (P.arc p).1)) := fun p => by
    simp only [ψ, hκa, hz, ← ofAdd_neg, ← ofAdd_add]
    refine congrArg Multiplicative.ofAdd ?_
    generalize z (κ p) = a
    generalize z (ε p.1) = b
    generalize z (ε (P.arc p).1) = c
    revert a b c
    decide
  have hside : ∀ p, (ψ (P.gluePoint p))⁻¹ * ψ (P.arc (P.gluePoint p)) =
      (ψ p)⁻¹ * ψ (P.arc p) := fun p => by
    by_cases hk : C.kind p.1 = .glued
    · have hk' : C.kind (P.arc p).1 = .glued := (P.kind_arc p).trans hk
      rw [hd, hd, P.arc_gluePoint, fst_gluePoint, fst_gluePoint,
        hεg _ ((C.glue_ne_iff p.1).2 hk), hεg _ ((C.glue_ne_iff _).2 hk'), hz, hz]
      refine congrArg Multiplicative.ofAdd ?_
      generalize z (ε p.1) = b
      generalize z (ε (P.arc p).1) = c
      revert b c
      decide
    · rw [P.gluePoint_eq_self hk]
  obtain ⟨p₀, hp₀⟩ := hP.2.2
  obtain ⟨φ, hφ₁, hφ₂, hφ₀⟩ := P.isBorderedSurface.exists_potential hP.1.flags hP.2.1
    ⟨p₀, P.gluePoint_eq_self (ne_glued_of_lake hp₀)⟩ hψ hside
  let v : Point P.count → ZMod 2 := fun p => Multiplicative.toAdd (φ p) + z (ε p.1)
  have hflip : ∀ p, v (P.flipPoint p) = v p + 1 := fun p => by
    simp only [v, hφ₁, fst_flipPoint, hεf, hz, add_assoc]
  refine ⟨fun p => decide (v p = 1), fun p => ?_, fun p => ?_, fun p hp => ?_⟩
  all_goals
    have hb : ∀ a : ZMod 2, decide (a + 1 = 1) = !decide (a = 1) := by decide
  · show decide (v (P.flipPoint p) = 1) = _
    rw [hflip, hb]
  · have h := congrArg Multiplicative.toAdd (hφ₀ p)
    rw [hd, toAdd_mul, toAdd_inv, toAdd_ofAdd, neg_add_eq_iff_eq_add] at h
    show decide (v (P.arc p) = 1) = _
    rw [show v (P.arc p) = v p + 1 by
      simp only [v, h]
      generalize Multiplicative.toAdd (φ p) = a
      generalize z (ε p.1) = b
      generalize z (ε (P.arc p).1) = c
      revert a b c
      decide, hb]
  · show decide (v (P.gluePoint p) = 1) = _
    rw [show v (P.gluePoint p) = v p + 1 by
      simp only [v, hφ₂, fst_gluePoint, hεg _ ((C.glue_ne_iff p.1).2 hp), hz, add_assoc], hb]

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
