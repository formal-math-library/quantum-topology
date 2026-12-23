/-
The members of two codes of vertical vertices are primitive recursive.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Code
import Canon.Lemmas.NormalSurfaces.Conjugacy.TorusMatrix

/-!
# Computing the members

Division of integers by natural numbers is primitive recursive, hence so are the test of a move
and its family, and the list of members is a primitive recursive function of the two codes.

## Main results

* `LowDimensionalTopology.Fibred.primrec_verticalMembers`.
-/

open LowDimensionalTopology.GraphSystems LowDimensionalTopology.AffineGluing
open Primrec

namespace LowDimensionalTopology.Fibred

/-- The integer of a natural number is primitive recursive. -/
theorem primrec_natCast : Primrec fun k : ℕ => (k : ℤ) :=
  (int_natCast_sub.comp Primrec.id (Primrec.const 0)).of_eq fun k => by simp

/-- Division of an integer by a natural number is primitive recursive. -/
theorem primrec_ediv_nat : Primrec₂ fun (x : ℤ) (k : ℕ) => x / (k : ℤ) := by
  have hneg : Primrec fun p : ℤ × ℕ => (-p.1).toNat := int_toNat.comp (int_neg.comp fst)
  have h : Primrec₂ fun (x : ℤ) (k : ℕ) => if k = 0 then (0 : ℤ)
      else if (-x).toNat = 0 then ((x.toNat / k : ℕ) : ℤ)
      else -((((-x).toNat - 1) / k + 1 : ℕ) : ℤ) :=
    Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const 0)
      (Primrec.ite (Primrec.eq.comp hneg (Primrec.const 0))
        (primrec_natCast.comp (nat_div.comp (int_toNat.comp fst) Primrec.snd))
        (int_neg.comp (primrec_natCast.comp (succ.comp (nat_div.comp
          (nat_sub.comp hneg (Primrec.const 1)) Primrec.snd)))))
  refine h.of_eq fun x k => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rw [if_neg (by omega)]
  rcases x with m | m
  · rw [if_pos (by simp)]
    simp
  · rw [if_neg (by simp)]
    rw [Int.negSucc_ediv _ (by exact_mod_cast hk)]
    simp [Int.div_def, Int.negSucc_eq]

/-- The remainder of an integer by a natural number is primitive recursive. -/
theorem primrec_emod_nat : Primrec₂ fun (x : ℤ) (k : ℕ) => x % (k : ℤ) :=
  (int_sub.comp fst (NormalSurfaces.Conjugacy.primrec_int_mul.comp
    (primrec_natCast.comp snd) primrec_ediv_nat)).of_eq fun _ => (Int.emod_def _ _).symm

/-- The integer of a bit is primitive recursive. -/
theorem primrec_bitInt : Primrec bitInt :=
  Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const (-1))

/-- The data of a circle are primitive recursive. -/
theorem primrec_circle : Primrec₂ VerticalCode.circle :=
  (list_getD _).comp (snd.comp (snd.comp fst)) Primrec.snd

/-- The data of a cone are primitive recursive. -/
theorem primrec_coneData : Primrec₂ VerticalCode.coneData :=
  (list_getD _).comp (fst.comp (snd.comp fst)) Primrec.snd

/-- The ends at a circle are primitive recursive. -/
theorem primrec_circleEnds : Primrec circleEnds :=
  (sumCasesOn Primrec.id (list_cons.comp (fst.comp Primrec.snd) (Primrec.const [])).to₂
    (Primrec.snd.to₂ (α := VerticalCircle) (β := List ℕ))).of_eq fun x => by cases x <;> rfl

/-- The mirror of a circle is primitive recursive. -/
theorem primrec_circleMirror : Primrec circleMirror :=
  (sumCasesOn Primrec.id (snd.comp Primrec.snd).to₂
    (Primrec.const (none : Option ℕ)).to₂).of_eq fun x => by cases x <;> rfl

/-- The number of reflections at a circle is primitive recursive. -/
theorem primrec_circleLen : Primrec circleLen :=
  (sumCasesOn Primrec.id
    (Primrec.cond (option_isSome.comp (snd.comp Primrec.snd)) (Primrec.const 1)
      (Primrec.const 0)).to₂
    (list_length.comp Primrec.snd).to₂).of_eq fun x => by cases x <;> rfl

/-- The end at a position is primitive recursive. -/
theorem primrec_endNum : Primrec fun p : VerticalCode × ℕ × ℕ => p.1.endNum p.2.1 p.2.2 :=
  (list_getD 0).comp (primrec_circleEnds.comp (primrec_circle.comp fst (fst.comp snd)))
    (snd.comp snd)

namespace VerticalMove

/-- The image of a circle is primitive recursive. -/
theorem primrec_circleImage : Primrec₂ circleImage :=
  (list_getD 0).comp (fst.comp (fst.comp (snd.comp fst))) Primrec.snd

/-- The character at a circle is primitive recursive. -/
theorem primrec_bit : Primrec₂ bit :=
  (list_getD true).comp (fst.comp (snd.comp (snd.comp fst))) Primrec.snd

/-- The shift at a circle is primitive recursive. -/
theorem primrec_shift : Primrec₂ shift :=
  (list_getD 0).comp (snd.comp (snd.comp (snd.comp fst))) Primrec.snd

/-- The difference of the invariants at a cone is primitive recursive. -/
theorem primrec_coneDefect :
    Primrec fun p : (VerticalCode × VerticalCode × VerticalMove) × ℕ =>
      coneDefect p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  have hτ : Primrec₂ coneImage := (list_getD 0).comp (snd.comp (fst.comp (snd.comp fst)))
    Primrec.snd
  exact int_sub.comp
    (NormalSurfaces.Conjugacy.primrec_int_mul.comp
      (primrec_bitInt.comp (fst.comp (fst.comp (snd.comp (snd.comp fst)))))
      (snd.comp (primrec_coneData.comp (fst.comp fst) Primrec.snd)))
    (NormalSurfaces.Conjugacy.primrec_int_mul.comp
      (primrec_bitInt.comp (snd.comp (fst.comp (snd.comp (snd.comp fst)))))
      (snd.comp (primrec_coneData.comp (fst.comp (snd.comp fst))
        (hτ.comp (snd.comp (snd.comp fst)) Primrec.snd))))

/-- The test of a move is primitive recursive. -/
theorem primrec_test :
    Primrec fun p : VerticalCode × VerticalCode × VerticalMove => test p.1 p.2.1 p.2.2 := by
  have hc := primrec_circle.comp (fst.comp fst) (Primrec.snd (α := VerticalCode × VerticalCode ×
    VerticalMove) (β := ℕ))
  have hc' := primrec_circle.comp (fst.comp (snd.comp fst)) (primrec_circleImage.comp
    (snd.comp (snd.comp fst)) (Primrec.snd (α := VerticalCode × VerticalCode × VerticalMove)
      (β := ℕ)))
  exact Primrec.and.comp
    (NormalSurfaces.primrec_list_all (list_range.comp (list_length.comp (snd.comp (snd.comp fst))))
      (Primrec.and.comp
        (Primrec.beq.comp (option_isSome.comp (primrec_circleMirror.comp hc))
          (option_isSome.comp (primrec_circleMirror.comp hc')))
        (Primrec.beq.comp (primrec_circleLen.comp hc) (primrec_circleLen.comp hc'))).to₂)
    (NormalSurfaces.primrec_list_all (list_range.comp (list_length.comp (fst.comp (snd.comp fst))))
      (Primrec.and.comp
        (Primrec.beq.comp (fst.comp (primrec_coneData.comp (fst.comp fst) Primrec.snd))
          (fst.comp (primrec_coneData.comp (fst.comp (snd.comp fst))
            ((list_getD 0).comp (snd.comp (fst.comp (snd.comp (snd.comp (snd.comp fst)))))
              Primrec.snd))))
        (Primrec.beq.comp (primrec_emod_nat.comp primrec_coneDefect
          (fst.comp (primrec_coneData.comp (fst.comp fst) Primrec.snd))) (Primrec.const 0))).to₂)

/-- What the twists add up to is primitive recursive. -/
theorem primrec_eulerDefect :
    Primrec fun p : VerticalCode × VerticalCode × VerticalMove =>
      eulerDefect p.1 p.2.1 p.2.2 :=
  list_foldr (list_map (list_range.comp (list_length.comp (fst.comp (snd.comp fst))))
    (primrec_ediv_nat.comp primrec_coneDefect
      (fst.comp (primrec_coneData.comp (fst.comp fst) Primrec.snd))).to₂)
    (Primrec.const 0) (int_add.comp (fst.comp Primrec.snd) (snd.comp Primrec.snd)).to₂

/-- The directions are primitive recursive. -/
theorem primrec_dir : Primrec₂ dir :=
  Primrec.beq.comp (snd.comp (fst.comp fst)) primrec_bit

/-- The signs of the fibre are primitive recursive. -/
theorem primrec_fibreSign : Primrec₂ fibreSign :=
  Primrec.beq.comp (fst.comp (fst.comp fst)) primrec_bit

/-- The image of a pair is primitive recursive. -/
theorem primrec_pairImage :
    Primrec fun p : (VerticalMove × ℕ) × ℕ × ℕ => p.1.1.pairImage p.2.1 p.1.2 p.2.2 := by
  have hs : Primrec fun p : (VerticalMove × ℕ) × ℕ × ℕ => (p.1.1.shift p.1.2 : ℤ) :=
    primrec_natCast.comp (primrec_shift.comp (fst.comp fst) (snd.comp fst))
  have hi : Primrec fun p : (VerticalMove × ℕ) × ℕ × ℕ => (p.2.2 : ℤ) :=
    primrec_natCast.comp (snd.comp Primrec.snd)
  exact int_toNat.comp (primrec_emod_nat.comp
    (Primrec.cond (primrec_dir.comp (fst.comp fst) (snd.comp fst)) (int_add.comp hi hs)
      (int_sub.comp (int_sub.comp hs hi) (Primrec.const 1)))
    (fst.comp Primrec.snd))

/-- The action at a torus is primitive recursive. -/
theorem primrec_torusAction : Primrec fun p : (VerticalCode × VerticalMove) × ℕ × ℕ =>
    torusAction p.1.1 p.1.2 p.2.1 p.2.2 := by
  let P := (VerticalCode × VerticalMove) × ℕ × ℕ
  have hm : Primrec fun p : P => p.1.2 := snd.comp fst
  have hj : Primrec fun p : P => p.2.1 := fst.comp snd
  have hnil : Primrec fun _ : P => ([] : List ℤ) := Primrec.const []
  have hzero : Primrec fun _ : P => (0 : ℤ) := Primrec.const 0
  have hrep : Primrec fun p : P => List.replicate p.2.1 (0 : ℤ) :=
    (list_map (list_range.comp hj) (Primrec.const (0 : ℤ)).to₂).of_eq fun _ => by simp
  exact Primrec.pair
    (Primrec.pair (snd.comp snd) (primrec_endNum.comp (Primrec.pair (fst.comp fst)
      (Primrec.pair (primrec_circleImage.comp hm hj) (Primrec.const 0)))))
    (Primrec.pair
      (Primrec.pair (Primrec.pair hnil (primrec_bitInt.comp (primrec_dir.comp hm hj)))
        (Primrec.pair hnil hzero))
      (Primrec.pair (Primrec.pair (list_append.comp hrep (Primrec.const [1])) hzero)
        (Primrec.pair hnil (primrec_bitInt.comp (primrec_fibreSign.comp hm hj)))))

/-- The action at a pair is primitive recursive. -/
theorem primrec_pairAction :
    Primrec fun p : ((VerticalCode × VerticalMove) × ℕ × List ℕ) × ℕ =>
      pairAction p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2 := by
  let P := ((VerticalCode × VerticalMove) × ℕ × List ℕ) × ℕ
  have hm : Primrec fun p : P => p.1.1.2 := snd.comp (fst.comp fst)
  have hj : Primrec fun p : P => p.1.2.1 := fst.comp (snd.comp fst)
  have hl : Primrec fun p : P => p.1.2.2 := snd.comp (snd.comp fst)
  have hnil : Primrec fun _ : P => ([] : List ℤ) := Primrec.const []
  have hzero : Primrec fun _ : P => (0 : ℤ) := Primrec.const 0
  have hget : Primrec fun p : P => p.1.2.2.getD p.2 0 := (list_getD 0).comp hl Primrec.snd
  have himg := primrec_pairImage.comp
    (Primrec.pair (Primrec.pair hm hj) (Primrec.pair (list_length.comp hl) Primrec.snd))
  have hend := primrec_endNum.comp (Primrec.pair (fst.comp (fst.comp fst) :
    Primrec fun p : P => p.1.1.1) (Primrec.pair (primrec_circleImage.comp hm hj) himg))
  refine Primrec.pair (Primrec.pair hget hend) ?_
  exact (Primrec.pair
      (Primrec.pair (Primrec.pair hnil (primrec_bitInt.comp (primrec_fibreSign.comp hm hj)))
        (Primrec.pair hnil hzero))
      (Primrec.pair (Primrec.pair hnil hzero)
        (Primrec.pair hnil (primrec_bitInt.comp (primrec_dir.comp hm hj)))))

/-- The actions at a circle are primitive recursive. -/
theorem primrec_circleActions :
    Primrec fun p : (VerticalCode × VerticalCode × VerticalMove) × ℕ =>
      circleActions p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  let P := (VerticalCode × VerticalCode × VerticalMove) × ℕ
  have hc : Primrec fun p : P => (p.1.2.1, p.1.2.2) := snd.comp fst
  have hj : Primrec fun p : P => p.2 := Primrec.snd
  have ht := primrec_torusAction.comp (Primrec.pair (hc.comp fst)
    (Primrec.pair (hj.comp fst)
      (fst.comp Primrec.snd : Primrec fun z : P × (ℕ × Option ℕ) => z.2.1)))
  have htor := list_cons.comp ht (Primrec.const [])
  have hp := primrec_pairAction.comp (Primrec.pair (Primrec.pair (hc.comp (fst.comp fst))
    (Primrec.pair (hj.comp (fst.comp fst))
      (snd.comp fst : Primrec fun z : (P × List ℕ) × ℕ => z.1.2))) Primrec.snd)
  have hpair := list_map (list_range.comp (list_length.comp
    (Primrec.snd : Primrec fun z : P × List ℕ => z.2))) hp.to₂
  refine (sumCasesOn (primrec_circle.comp
    (fst.comp fst : Primrec fun p : P => p.1.1) hj) htor.to₂ hpair.to₂).of_eq
    fun p => ?_
  rw [circleActions]
  cases p.1.1.circle p.2 <;> rfl

/-- The member of a move is primitive recursive. -/
theorem primrec_member :
    Primrec fun p : VerticalCode × VerticalCode × VerticalMove => member p.1 p.2.1 p.2.2 := by
  let P := VerticalCode × VerticalCode × VerticalMove
  have hn : Primrec fun p : P => List.range p.1.numCircles :=
    list_range.comp (list_length.comp (snd.comp (snd.comp fst)))
  have hblock : Primrec fun p : P => (((List.range p.1.numCircles).map fun j =>
      bitInt (p.2.2.bit j)), eulerDefect p.1 p.2.1 p.2.2) :=
    Primrec.pair (list_map hn (primrec_bitInt.comp
      (primrec_bit.comp (snd.comp (snd.comp fst)) Primrec.snd)).to₂) primrec_eulerDefect
  exact Primrec.pair
    (Primrec.pair (Primrec.pair (list_length.comp (snd.comp (snd.comp fst)))
      (list_cons.comp hblock (Primrec.const [])))
      (list_flatMap hn primrec_circleActions.to₂))
    (listFilterMap hn (option_map
      (primrec_circleMirror.comp (primrec_circle.comp (fst.comp fst) Primrec.snd))
      (Primrec.pair Primrec.snd ((option_getD.comp (primrec_circleMirror.comp (primrec_circle.comp
        (fst.comp (snd.comp (fst.comp fst))) (primrec_circleImage.comp
          (snd.comp (snd.comp (fst.comp fst))) (snd.comp fst))))
        (Primrec.const 0)))).to₂).to₂)

end VerticalMove

/-- The moves to try are primitive recursive. -/
theorem primrec_moveCandidates : Primrec moveCandidates := by
  have hn : Primrec VerticalCode.numCircles := list_length.comp (snd.comp Primrec.snd)
  have hr : Primrec VerticalCode.numCones := list_length.comp (fst.comp Primrec.snd)
  let bits := [true, false]
  have hu : Primrec fun c : VerticalCode =>
      selections (List.replicate c.numCircles (bif c.1.1 then [true] else bits)) :=
    primrec_selections.comp ((list_map (list_range.comp hn)
      ((Primrec.cond (fst.comp fst) (Primrec.const [true]) (Primrec.const bits)).comp
        fst).to₂).of_eq fun c => by simp)
  have ht : Primrec fun c : VerticalCode => selections ((List.range c.numCircles).map fun j =>
      List.range (max (circleLen (c.circle j)) 1)) :=
    primrec_selections.comp (list_map (list_range.comp hn) (list_range.comp
      (nat_max.comp (primrec_circleLen.comp (primrec_circle.comp fst Primrec.snd))
        (Primrec.const 1))).to₂)
  exact list_flatMap (Primrec.const (bits.flatMap fun s => bits.map fun d => (s, d)))
    (list_flatMap (primrec_vertexMaps.comp (hn.comp fst))
      (list_flatMap (primrec_vertexMaps.comp (hr.comp (fst.comp fst)))
        (list_flatMap (hu.comp (fst.comp (fst.comp fst)))
          (list_map (ht.comp (fst.comp (fst.comp (fst.comp fst))))
            (Primrec.pair (snd.comp (fst.comp (fst.comp (fst.comp fst))))
              (Primrec.pair
                (Primrec.pair (snd.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst)))
                (Primrec.pair (snd.comp fst) Primrec.snd))).to₂).to₂).to₂).to₂).to₂

/-- **The members of two codes are primitive recursive.** -/
theorem primrec_verticalMembers : Primrec₂ verticalMembers := by
  have hmoves : Primrec₂ verticalMoves :=
    Primrec.cond
      (Primrec.and.comp
        (Primrec.and.comp
          ((Primrec.eq.comp (fst.comp fst) (fst.comp Primrec.snd)).decide.of_eq fun _ =>
            Bool.beq_eq_decide_eq _ _ |>.symm)
          (Primrec.beq.comp (list_length.comp (snd.comp (snd.comp fst)))
            (list_length.comp (snd.comp (snd.comp Primrec.snd)))))
        (Primrec.beq.comp (list_length.comp (fst.comp (snd.comp fst)))
          (list_length.comp (fst.comp (snd.comp Primrec.snd)))))
      (NormalSurfaces.primrec_list_filter (primrec_moveCandidates.comp fst)
        (VerticalMove.primrec_test.comp (Primrec.pair (fst.comp fst)
          (Primrec.pair (snd.comp fst) Primrec.snd))).to₂)
      (Primrec.const [])
  exact (list_map hmoves (VerticalMove.primrec_member.comp (Primrec.pair (fst.comp fst)
    (Primrec.pair (snd.comp fst) Primrec.snd))).to₂).to₂

end LowDimensionalTopology.Fibred
