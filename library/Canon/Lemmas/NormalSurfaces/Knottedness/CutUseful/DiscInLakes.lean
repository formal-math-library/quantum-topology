/-
A disc of the cut complex in the old lakes has a trivial side away from the cut.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.CutExact
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.CutColour
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.SidePotential
import Canon.Lemmas.NormalSurfaces.Knottedness.GoodStage
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeNull

/-!
# Discs in the old lakes of a cut

In a good stage let a connected two-sided surface have non-zero class and let a disc of the stage
cut along it avoid the cuts and cross the pattern at most three times. The disc is one of the
stage, so it has a trivial side there. It separates the stage and the surface misses it, so the
boundary of the surface is wholly on one side. A surface with all its boundary in a disc of the
boundary has zero class, so the trivial side holds none of it and is a trivial side in the cut.

## Main results

* `PatternedComplex.Pattern.apply_pointGap_arc`: an arc of the pattern stays in one face of the
  lifted surface.
* `PatternedComplex.IsGoodStage.exists_trivialSide_cut`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function

namespace Pattern

variable {C : PatternedComplex} {P : C.Pattern} {Q : (C.cut P).Pattern} (hQ : IsOnSegments Q)

/-- The points of the surface of the cut complex cancel in pairs over closed sets of darts. -/
theorem sum_cutDarts_eq_zero {A : Type*} [AddCommMonoid A] {h : Point Q.count → A}
    (harc : ∀ q, h q + h (Q.arc q) = 0) (S : Finset P.CutDart)
    (hS : ∀ u ∈ S, P.cutNext u ∈ S) : ∑ u ∈ S, ∑ i, h ⟨cutEquiv P u, i⟩ = 0 := by
  refine ((Finset.sum_map S (cutEquiv P).toEmbedding
    fun e => ∑ i, h ⟨e, i⟩).symm).trans (sum_eq_zero_of_pairing Q harc _ fun e he => ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 he
  exact Finset.mem_map.2 ⟨P.cutNext u, hS u hu, (cut_next P u).symm⟩

/-- **An arc of the pattern stays in one face of the lifted surface**: a value constant round the
faces is the same at the gaps of its two ends. -/
theorem apply_pointGap_arc {f : Place (lift hQ).count → ZMod 2}
    (hf : ∀ x, f ((lift hQ).nextGap x) = f x) (r : Point P.count) :
    f (pointGap hQ (P.arc r)) = f (pointGap hQ r) := by
  classical
  let μ : Point Q.count → ZMod 2 := fun q => f (liftPoint hQ q).place
  let h : Point Q.count → ZMod 2 := fun q => μ q + μ (Q.arc q)
  have harc : ∀ q, h q + h (Q.arc q) = 0 := fun q => by
    simp only [h, Q.arc_arc]
    rw [add_comm (μ (Q.arc q)) (μ q), CharTwo.add_self_eq_zero]
  let Δ : P.CutDart → ZMod 2 := fun u => ∑ i, h ⟨cutEquiv P u, i⟩
  let F : Place P.count → ZMod 2 := fun y => f (liftGap hQ ⟨y, 0⟩)
  have hstep : ∀ z : Σ x : Place P.count, Fin (segCount Q x),
      f (liftGap hQ ⟨z.1, z.2.succ⟩) =
        f (liftGap hQ ⟨z.1, z.2.castSucc⟩) + h (segPoint z) := fun z => by
    have hb : f (liftGap hQ ⟨z.1, z.2.castSucc⟩) = μ (Q.arc (segPoint z)) := by
      rw [← gapBefore_liftPoint hQ z, ← hf]
      show f ((lift hQ).nextGap _) = f (liftPoint hQ (Q.arc (segPoint z))).place
      rw [nextGap, dif_pos (show ((lift hQ).gapBefore (liftPoint hQ (segPoint z))).2.1 <
        (lift hQ).count ((lift hQ).gapBefore (liftPoint hQ (segPoint z))).1 from
          (liftPoint hQ (segPoint z)).2.2)]
      exact congrArg (fun p : Point (lift hQ).count => f p.place) (lift_arc hQ (segPoint z))
    have ha : f (liftGap hQ ⟨z.1, z.2.succ⟩) = μ (segPoint z) :=
      (congrArg f (place_liftPoint hQ z)).symm
    simp only [h, ha, hb]
    rw [add_comm (μ (segPoint z)), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have hline : ∀ y, f (liftGap hQ ⟨y, Fin.last _⟩) = F y + Δ (.seg y) := fun y => by
    let a : Fin (segCount Q y + 1) → ZMod 2 := fun j => f (liftGap hQ ⟨y, j⟩)
    have key : ∀ (n : ℕ) (a : Fin (n + 1) → ZMod 2),
        a (Fin.last n) = a 0 + ∑ i : Fin n, (a i.castSucc + a i.succ) := by
      intro n
      induction n with
      | zero => intro a; simp
      | succ n ih =>
        intro a
        rw [Fin.sum_univ_castSucc, ← add_assoc]
        have := ih fun j => a j.castSucc
        simp only [Fin.succ_castSucc, Fin.castSucc_zero] at this ⊢
        rw [← this, ← add_assoc, CharTwo.add_self_eq_zero, zero_add, Fin.succ_last]
    refine (key _ a).trans (congrArg (F y + ·) (Finset.sum_congr rfl fun i _ => ?_))
    show a i.castSucc + a i.succ = h (segPoint ⟨y, i⟩)
    simp only [a, hstep ⟨y, i⟩]
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have hF : ∀ y, F (succPlace P.count y) = F y + Δ (.seg y) := by
    intro y
    rw [← hline]
    by_cases hy : y.2.1 < P.count y.1
    · rw [succPlace, dif_pos hy]
      refine congrArg f (Place.ext_val rfl ?_)
      show segOffset Q _ + 0 = segOffset Q y + segCount Q y
      rw [segOffset_succ (x := y) (y := ⟨y.1, ⟨y.2.1 + 1, by omega⟩⟩) rfl rfl, Nat.add_zero]
    · rw [succPlace, dif_neg hy, ← hf (liftGap hQ ⟨y, Fin.last _⟩)]
      have hyl : y = ⟨y.1, Fin.last _⟩ :=
        Place.ext_val rfl (by have := y.2.2; simp only [Fin.val_last]; omega)
      have hnlt : ¬ (liftGap hQ ⟨y, Fin.last _⟩).2.1 <
          (lift hQ).count (liftGap hQ ⟨y, Fin.last _⟩).1 := by
        show ¬ segOffset Q y + segCount Q y < liftCount Q y.1
        rw [hyl, segOffset_last]
        exact lt_irrefl _
      rw [nextGap, dif_neg hnlt]
      refine congrArg f (Place.ext_val rfl ?_)
      show segOffset Q _ + 0 = 0
      rw [segOffset_zero]
  refine P.height_arc (Δ := Δ) (fun p => ?_) (fun S hS => sum_cutDarts_eq_zero harc S hS) hF r
  have : IsEmpty (Fin (Q.count (cutEquiv P (.along p)))) := by rw [hQ p]; infer_instance
  exact Fintype.sum_empty _

/-- A colouring changes at every point along a lake dart. -/
theorem IsColouring.apply_line {L : C.Pattern} {col : Place L.count → Bool}
    (hcol : L.IsColouring col) {d : Fin C.size} (hd : C.kind d = .lake) (k : ℕ)
    (hk : k < L.count d + 1) :
    (if col ⟨d, ⟨k, hk⟩⟩ then (1 : ZMod 2) else 0) = (if col ⟨d, 0⟩ then 1 else 0) + k := by
  induction k with
  | zero => simp only [Nat.cast_zero, add_zero]; rfl
  | succ k ih =>
    have hβnot : ∀ b : Bool, (if !b then (1 : ZMod 2) else 0) = (if b then 1 else 0) + 1 := by
      decide
    have h := hcol.point ⟨d, ⟨k, by omega⟩⟩ hd
    rw [show (⟨d, ⟨k + 1, hk⟩⟩ : Place L.count) =
      Point.place ⟨d, ⟨k, by omega⟩⟩ from rfl, h, hβnot, Nat.cast_succ, ← add_assoc,
      ← ih (by omega)]
    rfl

/-- The height of a gap of the pattern, from values that change with the lifted surface along the
darts, is the same at the two ends of an arc. -/
theorem segHeight_arc {g : Fin C.size → ZMod 2}
    (hgw : ∀ d, g (C.next d) = g d + ((lift hQ).count d : ZMod 2)) (r : Point P.count) :
    g (P.arc r).place.1 + (segOffset Q (P.arc r).place : ZMod 2) =
      g r.place.1 + (segOffset Q r.place : ZMod 2) := by
  classical
  let F : Place P.count → ZMod 2 := fun y => g y.1 + (segOffset Q y : ZMod 2)
  suffices ∀ r, F (P.arc r).place = F r.place from this r
  refine P.height_arc (Δ := fun u => ∑ _i : Fin (Q.count (cutEquiv P u)), (1 : ZMod 2))
    (fun p => by simp [hQ p]) (fun S hS =>
      sum_cutDarts_eq_zero (h := fun _ => (1 : ZMod 2)) (fun _ => by decide) S hS) ?_
  intro y
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
  by_cases hy : y.2.1 < P.count y.1
  · rw [succPlace, dif_pos hy]
    simp only [F, segOffset_succ (x := y) (y := ⟨y.1, ⟨y.2.1 + 1, by omega⟩⟩) rfl rfl,
      Nat.cast_add, segCount, add_assoc]
  · have hyl : y = ⟨y.1, Fin.last _⟩ :=
      Place.ext_val rfl (by have := y.2.2; simp only [Fin.val_last]; omega)
    have htot : segOffset Q y + Q.count (cutEquiv P (.seg y)) = (lift hQ).count y.1 := by
      rw [hyl]
      exact segOffset_last _
    rw [succPlace, dif_neg hy]
    simp only [F, segOffset_zero, Nat.cast_zero, add_zero, hgw, ← htot, Nat.cast_add,
      add_assoc]

end Pattern

open Pattern

variable {C : PatternedComplex}

/-- A connected pattern whose points all lie in gaps of a trivial side of a lifted disc has null
class. -/
theorem IsGoodStage.isNull_of_forall_pointGap (hC : C.IsGoodStage) {P : C.Pattern}
    {s : Point P.count → Bool} (hs : P.IsCoorientation s) (hconn : P.IsConnected)
    {Q : (C.cut P).Pattern} (hQ : IsOnSegments Q) (hQd : Q.IsDisc)
    {col : Place (lift hQ).count → Bool} (htriv : (lift hQ).IsTrivialSide col)
    (hall : ∀ r : Point P.count, C.kind r.1 = .lake → col (pointGap hQ r) = true) :
    C.IsNull (P.signedCount s) := by
  classical
  have hLd := isDisc_lift hQ hQd
  have hcol := htriv.isColouring
  have hsep := hC.separateCaps
  have hreg := hC.regular
  have hone : ∀ (d : Fin C.size) (i : Fin (P.count d))
      (a : Fin ((lift hQ).count d + 1) → ZMod 2),
      (∑ j : Fin ((lift hQ).count d + 1), if pointGap hQ ⟨d, i⟩ = ⟨d, j⟩ then a j else 0) =
        a (pointGap hQ ⟨d, i⟩).2 := fun d i a => by
    refine (Finset.sum_eq_single (pointGap hQ ⟨d, i⟩).2 (fun j _ hj => if_neg fun e => hj ?_)
      (fun h => absurd (Finset.mem_univ _) h)).trans ?_
    · exact (eq_of_heq (Sigma.ext_iff.1 e).2).symm
    · exact if_pos rfl
  let n : Place (lift hQ).count → ZMod 2 := fun y =>
    ∑ i : Fin (P.count y.1), if pointGap hQ ⟨y.1, i⟩ = y then 1 else 0
  have hmate : ∀ y, C.kind y.1 = .lake → n ((lift hQ).mateGap y) = n y := fun y hy => by
    have hg : C.kind y.1 ≠ .glued := by rw [hy]; decide
    refine (sum_reversePoint C.boundaryMate boundaryMate_boundaryMate P.count_boundaryMate
      (fun r => if pointGap hQ r = (lift hQ).mateGap y then (1 : ZMod 2) else 0)
      (boundaryMate_ne hg)).trans (Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl)
    show pointGap hQ (P.matePoint ⟨y.1, i⟩) = _ ↔ _
    rw [pointGap_matePoint hQ hC.steady hg, (lift hQ).mateGap.injective.eq_iff]
  have hoff : ∀ y, C.kind y.1 = .lake → col y = false → n y = 0 := fun y hy hc =>
    Finset.sum_eq_zero fun i _ => if_neg fun e => by
      have := hall ⟨y.1, i⟩ hy
      rw [e, hc] at this
      cases this
  have hfaces : ∀ f : Place (lift hQ).count → ZMod 2,
      (∀ x, C.kind x.1 = .lake → f ((lift hQ).nextGap x) = f x) →
      ∑ x with C.kind x.1 = .lake ∧ col x = true, f x * n x = 0 := by
    intro f hf
    let f' : Place (lift hQ).count → ZMod 2 := fun x => if C.kind x.1 = .lake then f x else 0
    have hf' : ∀ x, f' ((lift hQ).nextGap x) = f' x := fun x => by
      simp only [f', (lift hQ).kind_nextGap]
      split
      · next hx => exact hf x hx
      · rfl
    have hzero := sum_eq_zero_of_pairing P (h := fun r => f' (pointGap hQ r))
      (fun r => by rw [apply_pointGap_arc hQ hf', CharTwo.add_self_eq_zero]) Finset.univ
      (fun _ _ => Finset.mem_univ _)
    rw [← hzero, Finset.sum_filter, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : C.kind d = .lake
    · have hd' : ∀ i : Fin (P.count d), f' (pointGap hQ ⟨d, i⟩) =
          ∑ j : Fin ((lift hQ).count d + 1),
            if pointGap hQ ⟨d, i⟩ = ⟨d, j⟩ then f ⟨d, j⟩ else 0 := fun i => by
        rw [show f' (pointGap hQ ⟨d, i⟩) = f (pointGap hQ ⟨d, i⟩) from if_pos hd]
        exact (hone d i fun j => f ⟨d, j⟩).symm
      simp only [hd']
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : col ⟨d, j⟩ = true
      · rw [if_pos ⟨hd, hj⟩, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [mul_ite, mul_one, mul_zero]
      · rw [if_neg fun h => hj h.2]
        refine (Finset.sum_eq_zero fun i _ => if_neg fun e => hj ?_).symm
        rw [← e]
        exact hall ⟨d, i⟩ hd
    · simp [f', pointGap, liftGap, Point.place, hd]
  obtain ⟨c', hc'v, -, hc'⟩ :=
    hLd.exists_sidePotential hsep hreg hcol htriv.isDiscSide hmate hoff hfaces
  refine (hs.isNull_signedCount hC.spherical hconn
    (hC.exact.isNull_of_lakePotential hC.spherical hreg hsep P.isCocycle_count
      (fun d hd => by simp [P.count_eq_zero_of_cap d hd]) (c := c') (fun d hd => ?_)
      fun d hd => ?_))
  · rw [turn_apply]
    exact (hc'v _ _ (vertexSetoid_next_boundaryMate (by rw [hd]; decide))).symm
  · have hsum : ∑ j, n ⟨d, j⟩ = (P.count d : ZMod 2) := by
      simp only [n]
      rw [show (P.count d : ZMod 2) = ∑ _i : Fin (P.count d), 1 by simp]
      refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ => hone d i fun _ => (1 : ZMod 2))
      exact Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun (j : Fin ((lift hQ).count d + 1)) (i : Fin (P.count d)) =>
          if pointGap hQ ⟨d, i⟩ = ⟨d, j⟩ then (1 : ZMod 2) else 0)
    have h := hc' d hd
    rw [hsum] at h
    rw [h, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- **A disc in the old lakes of a cut has a trivial side without cuts.** -/
theorem IsGoodStage.exists_trivialSide_cut (hC : C.IsGoodStage) {P : C.Pattern}
    {s : Point P.count → Bool} (hs : P.IsCoorientation s) (hconn : P.IsConnected)
    (hclass : ¬ C.IsNull (P.signedCount s)) {Q : (C.cut P).Pattern} (hQ : IsOnSegments Q)
    (hQd : Q.IsDisc) (hcr : Q.crossings ≤ 3) :
    ∃ col, Q.IsTrivialSide col ∧
      ∀ p i, col ⟨cutEquiv P (.beside p), i⟩ = false := by
  classical
  have hLd := isDisc_lift hQ hQd
  obtain ⟨col, htriv⟩ := hC.useful (lift hQ) hLd ((crossings_lift hQ).trans_le hcr)
  by_cases hfalse : ∀ r : Point P.count, C.kind r.1 = .lake → col (pointGap hQ r) = false
  · exact ⟨cutColour hQ col, isTrivialSide_cutColour hC.steady htriv hfalse,
      fun p i => cutColour_eq_false hQ (u := .beside p) rfl (by simp)⟩
  exfalso
  push Not at hfalse
  obtain ⟨r₀, hr₀, hr₀t⟩ := hfalse
  replace hr₀t : col (pointGap hQ r₀) = true := by simpa using hr₀t
  have hcol := htriv.isColouring
  have hsep := hC.separateCaps
  have hreg := hC.regular
  -- the colour as values at the vertices of the lakes
  let β : Bool → ZMod 2 := fun b => if b then 1 else 0
  have hβnot : ∀ b, β (!b) = β b + 1 := by decide
  have hβinj : ∀ a b, β a = β b → a = b := by decide
  let c : Fin C.size → ZMod 2 := fun d => β (col ⟨d, 0⟩)
  have hline : ∀ d, C.kind d = .lake → ∀ (k : ℕ) (hk : k < (lift hQ).count d + 1),
      β (col ⟨d, ⟨k, hk⟩⟩) = c d + k := fun d hd k hk => hcol.apply_line hd k hk
  have hturn : ∀ d, C.kind d = .lake → c (C.turn d) = c d := fun d hd => by
    refine congrArg β ?_
    rw [← (lift hQ).nextGap_mateGap_zero d,
      hcol.apply_nextGap (x := (lift hQ).mateGap ⟨d, 0⟩) (hsep d hd),
      hcol.apply_mateGap (x := ⟨d, 0⟩) hd]
  have hlake : ∀ d, C.kind d = .lake →
      c (C.next d) = c d + ((lift hQ).count d : ZMod 2) := fun d hd => by
    show β (col ⟨C.next d, 0⟩) = _
    rw [hcol.corner d hd]
    exact hline d hd _ _
  obtain ⟨g, hgv, hgw⟩ := hC.exact.isNull_of_lakePotential hC.spherical hreg hsep
    (lift hQ).isCocycle_count
    (fun d hd => by simp [(lift hQ).count_eq_zero_of_cap d hd]) hturn hlake
  -- the side on which a point of the pattern lies
  let G : Place (lift hQ).count → ZMod 2 := fun y => g y.1 + (y.2.1 : ZMod 2)
  have hGrev : ∀ (f : Perm (Fin C.size))
      (hl : ∀ d, (lift hQ).count (f d) = (lift hQ).count d) (y : Place (lift hQ).count),
      g (f y.1) = g y.1 + ((lift hQ).count y.1 : ZMod 2) →
      G ((lift hQ).reverseGap f hl y) = G y := fun f hl y hy => by
    simp only [G, Pattern.reverseGap, hy, Nat.cast_sub (Nat.le_of_lt_succ y.2.2),
      CharTwo.sub_eq_add]
    generalize g y.1 = a, ((lift hQ).count y.1 : ZMod 2) = n, (y.2.1 : ZMod 2) = k
    revert a n k
    decide
  let F : Place P.count → ZMod 2 := fun y => g y.1 + (segOffset Q y : ZMod 2)
  have hFG : ∀ r, F r.place = G (pointGap hQ r) := fun r => by
    simp only [F, G]
    rfl
  have hFarc : ∀ r, F (P.arc r).place = F r.place := segHeight_arc hQ hgw
  have hgflip : ∀ d, g (C.flip d) = g d + ((lift hQ).count d : ZMod 2) := fun d => by
    rw [← hgw, next_apply]
    exact hgv _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
  have hgglue : ∀ d, C.kind d = .glued →
      g (C.glue d) = g d + ((lift hQ).count d : ZMod 2) := fun d hd => by
    have := hgv (C.next d) _ (Relation.EqvGen.rel _ _ (Or.inr ⟨(C.kind_next d).trans hd, rfl⟩))
    rw [show C.next (C.glue (C.next d)) = C.glue d from C.next_glue_next d hd] at this
    rw [← this, hgw]
  have hconst : ∀ x y : Point P.count,
      F x.place = F y.place ∧ C.componentSetoid x.1 y.1 := by
    suffices ∀ x y, Relation.EqvGen
        (fun a b => b = P.arc a ∨ b = P.flipPoint a ∨ b = P.gluePoint a) x y →
        F x.place = F y.place ∧ C.componentSetoid x.1 y.1 from fun x y => this x y (hconn x y)
    intro x y hxy
    induction hxy with
    | rel a b hab =>
      rcases hab with rfl | rfl | rfl
      · exact ⟨(hFarc a).symm, componentSetoid_of_sameRegion (P.sameRegion_arc a)⟩
      · refine ⟨?_, ?_⟩
        · rw [hFG, hFG, show P.flipPoint a = reversePoint C.flip C.flip_flip P.count_flip a
              from rfl, pointGap_reversePoint hQ C.flip C.flip_flip P.count_flip
              (lift hQ).count_flip (C.flip_ne _) (segCount_flip _)]
          exact (hGrev _ _ (pointGap hQ a) (hgflip _)).symm
        · rw [fst_flipPoint]
          exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))
      · by_cases hk : C.kind a.1 = .glued
        · refine ⟨?_, ?_⟩
          · rw [hFG, hFG, show P.gluePoint a = reversePoint C.glue C.glue_glue P.count_glue a
                from rfl, pointGap_reversePoint hQ C.glue C.glue_glue P.count_glue
                (lift hQ).count_glue ((C.glue_ne_iff _).2 hk) (segCount_glue _ hk)]
            exact (hGrev _ _ (pointGap hQ a) (hgglue _ hk)).symm
          · rw [fst_gluePoint]
            exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))
        · rw [P.gluePoint_eq_self hk]
          exact ⟨rfl, Setoid.refl' _ _⟩
    | refl => exact ⟨rfl, Setoid.refl' _ _⟩
    | symm _ _ _ ih => exact ⟨ih.1.symm, Setoid.symm' _ ih.2⟩
    | trans _ _ _ _ _ ih ih' => exact ⟨ih.1.trans ih'.1, Setoid.trans' _ ih.2 ih'.2⟩
  have hside : ∀ r : Point P.count, C.kind r.1 = .lake →
      β (col (pointGap hQ r)) = F r.place + (g r.1 + c r.1) := fun r hr => by
    rw [hFG]
    refine (hline r.1 hr _ _).trans ?_
    show c r.1 + ((pointGap hQ r).2.1 : ZMod 2) =
      g r.1 + ((pointGap hQ r).2.1 : ZMod 2) + (g r.1 + c r.1)
    generalize c r.1 = a, g r.1 = b, ((pointGap hQ r).2.1 : ZMod 2) = k
    revert a b k
    decide
  have hall : ∀ r : Point P.count, C.kind r.1 = .lake → col (pointGap hQ r) = true :=
    fun r hr => by
      rw [← hr₀t]
      refine hβinj _ _ ?_
      obtain ⟨h₁, h₂⟩ := hconst r r₀
      rw [hside r hr, hside r₀ hr₀, h₁, add_eq_of_boundarySetoid hsep hgv hgw hturn hlake
        (hC.connectedBoundary.2 _ _ hr hr₀ h₂)]
  exact hclass (hC.isNull_of_forall_pointGap hs hconn hQ hQd htriv hall)

end NormalSurfaces.Knottedness.PatternedComplex
