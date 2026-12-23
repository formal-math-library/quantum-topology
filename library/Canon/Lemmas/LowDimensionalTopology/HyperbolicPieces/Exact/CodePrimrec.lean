/-
Primitive recursiveness of the accessors of lattice codes and of the elementary clauses.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Exact.Clauses

/-!
# Computability of codes and elementary clauses

The fields of codes, the computed orbit points and the elementary clauses are primitive recursive.

## Main results

* `LowDimensionalTopology.Exact.primrec_orbit`, `LowDimensionalTopology.Exact.primrec_nullVec`,
  `LowDimensionalTopology.Exact.primrec_powWord`, `LowDimensionalTopology.Exact.primrec_translationEquations`.
-/

open NormalSurfaces.Conjugacy Primrec
open FreeGroup (invRev)

noncomputable section

namespace LowDimensionalTopology.Exact

-- The types of the intermediate tuples are long products.
set_option synthInstance.maxSize 2048

/-- A cusp as a tuple is primitive recursive. -/
theorem primrec_cuspTuple : Primrec CuspCode.equiv :=
  Primrec.of_equiv

/-- A lattice as a tuple is primitive recursive. -/
theorem primrec_latticeTuple : Primrec LatticeCode.equiv :=
  Primrec.of_equiv

theorem primrec_null : Primrec CuspCode.null :=
  (fst.comp fst).comp primrec_cuspTuple

theorem primrec_fstVec : Primrec CuspCode.fstVec :=
  (fst.comp (snd.comp fst)).comp primrec_cuspTuple

theorem primrec_sndVec : Primrec CuspCode.sndVec :=
  (snd.comp (snd.comp fst)).comp primrec_cuspTuple

theorem primrec_fstGen : Primrec CuspCode.fstGen :=
  (fst.comp (fst.comp snd)).comp primrec_cuspTuple

theorem primrec_sndGen : Primrec CuspCode.sndGen :=
  (snd.comp (fst.comp snd)).comp primrec_cuspTuple

theorem primrec_cuspList : Primrec CuspCode.cuspList :=
  (fst.comp (fst.comp (snd.comp snd))).comp primrec_cuspTuple

theorem primrec_coverCusps : Primrec CuspCode.coverCusps :=
  (fst.comp (snd.comp (fst.comp (snd.comp snd)))).comp primrec_cuspTuple

theorem primrec_stabList : Primrec CuspCode.stabList :=
  (snd.comp (snd.comp (fst.comp (snd.comp snd)))).comp primrec_cuspTuple

theorem primrec_bound : Primrec CuspCode.bound :=
  (snd.comp (snd.comp snd)).comp primrec_cuspTuple

theorem primrec_bigRadius : Primrec LatticeCode.bigRadius :=
  (fst.comp fst).comp primrec_latticeTuple

theorem primrec_room : Primrec LatticeCode.room :=
  (fst.comp (snd.comp fst)).comp primrec_latticeTuple

theorem primrec_coverCosh : Primrec LatticeCode.coverCosh :=
  (snd.comp (snd.comp fst)).comp primrec_latticeTuple

theorem primrec_nearList : Primrec LatticeCode.nearList :=
  (fst.comp (fst.comp snd)).comp primrec_latticeTuple

theorem primrec_coverList : Primrec LatticeCode.coverList :=
  (fst.comp (snd.comp (fst.comp snd))).comp primrec_latticeTuple

theorem primrec_shortList : Primrec LatticeCode.shortList :=
  (snd.comp (snd.comp (fst.comp snd))).comp primrec_latticeTuple

theorem primrec_cusps : Primrec LatticeCode.cusps :=
  (fst.comp (snd.comp snd)).comp primrec_latticeTuple

theorem primrec_gridSide : Primrec LatticeCode.gridSide :=
  (fst.comp (snd.comp (snd.comp snd))).comp primrec_latticeTuple

theorem primrec_gridSize : Primrec LatticeCode.gridSize :=
  (snd.comp (snd.comp (snd.comp snd))).comp primrec_latticeTuple

theorem primrec_cuspAt : Primrec₂ LatticeCode.cuspAt :=
  ((list_getD default).comp (primrec_cusps.comp fst) snd).to₂

theorem primrec_stabGens : Primrec CuspCode.stabGens :=
  list_cons.comp primrec_fstGen (list_cons.comp primrec_sndGen primrec_stabList)

/-- Integral constants over natural denominators are primitive recursive. -/
theorem primrec_numConst : Primrec₂ numConst :=
  (Primrec.pair (list_cons.comp fst (Primrec.const [])) snd).to₂

variable {α : Type*} [Primcodable α]

/-- Orbit points are primitive recursive. -/
theorem primrec_orbit {P : α → Presentation} {Ms : α → List Mat} {w : α → GenWord}
    (hP : Primrec P) (hM : Primrec Ms) (hw : Primrec w) :
    Primrec fun a => orbit (P a) (Ms a) (w a) :=
  (primrec_applyWord.comp (Primrec.pair (Primrec.pair hM (primrec_trim.comp (fst.comp hP) hw))
    (Primrec.const unitVecs.1))).of_eq fun _ => rfl

/-- Translated null vectors are primitive recursive. -/
theorem primrec_nullVec {c : α → CuspCode} {P : α → Presentation} {Ms : α → List Mat}
    {f : α → GenWord} (hc : Primrec c) (hP : Primrec P) (hM : Primrec Ms) (hf : Primrec f) :
    Primrec fun a => (c a).nullVec (P a) (Ms a) (f a) :=
  (primrec_applyWord.comp (Primrec.pair (Primrec.pair hM (primrec_trim.comp (fst.comp hP) hf))
    (primrec_null.comp hc))).of_eq fun _ => rfl

/-- Powers are primitive recursive. -/
theorem primrec_powWord {w : α → GenWord} {i b : α → ℕ} (hw : Primrec w) (hi : Primrec i)
    (hb : Primrec b) : Primrec fun a => powWord (w a) (i a) (b a) :=
  list_append.comp
    (list_flatMap (list_range.comp (Primrec.nat_sub.comp hi hb)) (hw.comp fst).to₂)
    (list_flatMap (list_range.comp (Primrec.nat_sub.comp hb hi))
      ((primrec_invRev.comp hw).comp fst).to₂)

/-- Alternatives of inequalities are primitive recursive. -/
theorem primrec_posAlt {xs : α → List Num} (h : Primrec xs) : Primrec fun a => posAlt (xs a) :=
  Primrec.pair (Primrec.pair (Primrec.const []) h) (Primrec.const [])

/-- An alternative of one inequality is primitive recursive. -/
theorem primrec_posAlt_single {x : α → Num} (h : Primrec x) : Primrec fun a => posAlt [x a] :=
  primrec_posAlt (list_cons.comp h (Primrec.const []))

/-- Alternatives of equations are primitive recursive. -/
theorem primrec_zeroAlt {xs : α → List Num} (h : Primrec xs) : Primrec fun a => zeroAlt (xs a) :=
  Primrec.pair (Primrec.pair h (Primrec.const [])) (Primrec.const [])

/-- Alternatives of memberships are primitive recursive. -/
theorem primrec_memAlt {gens : α → List GenWord} {w : α → GenWord} (hg : Primrec gens)
    (hw : Primrec w) : Primrec fun a => memAlt (gens a) (w a) :=
  Primrec.pair (Primrec.const ([], [])) (list_cons.comp (Primrec.pair hg hw) (Primrec.const []))

/-- Clauses of listed values are primitive recursive. -/
theorem primrec_listedAlts {l : α → List GenWord} {w : α → GenWord} (hl : Primrec l)
    (hw : Primrec w) : Primrec fun a => listedAlts (l a) (w a) :=
  list_map hl (primrec_memAlt (Primrec.const [])
    (list_append.comp (hw.comp fst) (primrec_invRev.comp snd))).to₂

/-- Clauses of listed cosets are primitive recursive. -/
theorem primrec_cosetAlts {gens l : α → List GenWord} {w : α → GenWord} (hg : Primrec gens)
    (hl : Primrec l) (hw : Primrec w) : Primrec fun a => cosetAlts (gens a) (l a) (w a) :=
  list_map hl (primrec_memAlt (hg.comp fst)
    (list_append.comp (primrec_invRev.comp (hw.comp fst)) snd)).to₂

/-- Multiples of vectors are primitive recursive. -/
theorem primrec_vecScale : Primrec₂ vecScale :=
  (Primrec.pair (primrec_numMul.comp fst (fst.comp snd))
    (Primrec.pair (primrec_numMul.comp fst (fst.comp (snd.comp snd)))
      (Primrec.pair (primrec_numMul.comp fst (fst.comp (snd.comp (snd.comp snd))))
        (primrec_numMul.comp fst (snd.comp (snd.comp (snd.comp snd))))))).to₂

/-- Sums of vectors are primitive recursive. -/
theorem primrec_vecAdd : Primrec₂ vecAdd :=
  (Primrec.pair (primrec_numAdd.comp (fst.comp fst) (fst.comp snd))
    (Primrec.pair (primrec_numAdd.comp (fst.comp (snd.comp fst)) (fst.comp (snd.comp snd)))
      (Primrec.pair
        (primrec_numAdd.comp (fst.comp (snd.comp (snd.comp fst)))
          (fst.comp (snd.comp (snd.comp snd))))
        (primrec_numAdd.comp (snd.comp (snd.comp (snd.comp fst)))
          (snd.comp (snd.comp (snd.comp snd))))))).to₂

/-- Differences of vectors are primitive recursive. -/
theorem primrec_vecSub : Primrec₂ vecSub :=
  (Primrec.pair (primrec_numSub.comp (fst.comp fst) (fst.comp snd))
    (Primrec.pair (primrec_numSub.comp (fst.comp (snd.comp fst)) (fst.comp (snd.comp snd)))
      (Primrec.pair
        (primrec_numSub.comp (fst.comp (snd.comp (snd.comp fst)))
          (fst.comp (snd.comp (snd.comp snd))))
        (primrec_numSub.comp (snd.comp (snd.comp (snd.comp fst)))
          (snd.comp (snd.comp (snd.comp snd))))))).to₂

/-- The unipotent map is primitive recursive. -/
theorem primrec_translateVec {n b z : α → Vec} (hn : Primrec n) (hb : Primrec b)
    (hz : Primrec z) : Primrec fun a => translateVec (n a) (b a) (z a) :=
  primrec_vecSub.comp
    (primrec_vecAdd.comp hz (primrec_vecScale.comp (primrec_lorentzNum.comp hz hn) hb))
    (primrec_vecScale.comp
      (primrec_numAdd.comp (primrec_lorentzNum.comp hz hb)
        (primrec_numMul.comp
          (primrec_numMul.comp (primrec_lorentzNum.comp hz hn) (primrec_lorentzNum.comp hb hb))
          (Primrec.const (numConst 1 1)))) hn)

/-- The equations of a translation are primitive recursive. -/
theorem primrec_translationEquations {P : α → Presentation} {Ms : α → List Mat} {n b : α → Vec}
    {g : α → GenWord} (hP : Primrec P) (hM : Primrec Ms) (hn : Primrec n) (hb : Primrec b)
    (hg : Primrec g) :
    Primrec fun a => translationEquations (P a) (Ms a) (n a) (b a) (g a) := by
  have ht : Primrec fun y : α × (Vec × Vec) => translateVec (n y.1) (b y.1) y.2.1 :=
    primrec_translateVec (hn.comp fst) (hb.comp fst) (fst.comp snd)
  have hw : Primrec fun y : α × (Vec × Vec) =>
      applyWord (Ms y.1) (trim (P y.1).1 (g y.1)) y.2.1 :=
    (primrec_applyWord.comp (Primrec.pair (Primrec.pair (hM.comp fst)
      (primrec_trim.comp (fst.comp (hP.comp fst)) (hg.comp fst))) (fst.comp snd))).of_eq
      fun _ => rfl
  exact list_flatMap (Primrec.const (columns unitMat)) (primrec_eqObligations.comp hw ht).to₂

end LowDimensionalTopology.Exact
