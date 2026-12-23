/-
The demands of lattice codes are primitive recursive.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Exact.CodePrimrec
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Exact.LatticeTest

/-!
# Computability of the demands of lattice codes

Each family of clauses is primitive recursive in the presentation, the matrices and the code.

## Main results

* `LowDimensionalTopology.Exact.primrec_latticeDemands`.
-/

open NormalSurfaces.Conjugacy Primrec
open FreeGroup (invRev)

noncomputable section

namespace LowDimensionalTopology.Exact

-- The types of the intermediate tuples are long products.
set_option synthInstance.maxSize 2048

variable {α : Type*} [Primcodable α] {P : α → Presentation} {Ms : α → List Mat}
  {L : α → LatticeCode} {c : α → CuspCode}

/-- Gram determinants are primitive recursive. -/
theorem primrec_gramNum : Primrec₂ gramNum :=
  (primrec_numSub.comp
    (primrec_numMul.comp (primrec_lorentzNum.comp fst fst) (primrec_lorentzNum.comp snd snd))
    (primrec_numMul.comp (primrec_lorentzNum.comp fst snd) (primrec_lorentzNum.comp fst snd))).to₂

/-- Sums of squared lengths are primitive recursive. -/
theorem primrec_sumSelfNum : Primrec₂ sumSelfNum :=
  (primrec_numAdd.comp (primrec_numNeg.comp (primrec_lorentzNum.comp fst fst))
    (primrec_numNeg.comp (primrec_lorentzNum.comp snd snd))).to₂

/-- The numbers of far balls are primitive recursive. -/
theorem primrec_farNum : Primrec₂ farNum :=
  (primrec_numSub.comp
    (primrec_numMul.comp
      (primrec_numMul.comp (Primrec.const (numConst 2 0)) (primrec_numMul.comp fst fst)) snd)
    (primrec_numAdd.comp
      (primrec_numMul.comp (primrec_numMul.comp fst fst) (primrec_numMul.comp fst fst))
      (Primrec.const (numConst 1 0)))).to₂

/-- Far alternatives are primitive recursive. -/
theorem primrec_farAlt {w : α → GenWord} (hL : Primrec L) (hP : Primrec P) (hM : Primrec Ms)
    (hw : Primrec w) : Primrec fun a => farAlt (L a) (P a) (Ms a) (w a) :=
  primrec_posAlt_single
    (primrec_farNum.comp (primrec_bigRadius.comp hL) (fst.comp (primrec_orbit hP hM hw)))

/-- High alternatives are primitive recursive. -/
theorem primrec_highAlt {x : α → Num} (hL : Primrec L) (hx : Primrec x) :
    Primrec fun a => highAlt (L a) (x a) :=
  primrec_posAlt_single (primrec_numSub.comp hx (primrec_bigRadius.comp hL))

/-- The equations of a cusp are primitive recursive. -/
theorem primrec_equations (hP : Primrec P) (hM : Primrec Ms) (hc : Primrec c) :
    Primrec fun a => (c a).equations (P a) (Ms a) := by
  have h3 : Primrec fun a => [lorentzNum (c a).null (c a).null,
      lorentzNum (c a).fstVec (c a).null, lorentzNum (c a).sndVec (c a).null] :=
    list_cons.comp (primrec_lorentzNum.comp (primrec_null.comp hc) (primrec_null.comp hc))
      (list_cons.comp (primrec_lorentzNum.comp (primrec_fstVec.comp hc) (primrec_null.comp hc))
        (list_cons.comp (primrec_lorentzNum.comp (primrec_sndVec.comp hc) (primrec_null.comp hc))
          (Primrec.const [])))
  have hfix : Primrec fun a => (c a).stabList.flatMap fun t =>
      eqObligations ((c a).nullVec (P a) (Ms a) t) (c a).null :=
    list_flatMap (primrec_stabList.comp hc) (primrec_eqObligations.comp
      (primrec_nullVec (hc.comp fst) (hP.comp fst) (hM.comp fst) snd)
      (primrec_null.comp (hc.comp fst))).to₂
  exact list_append.comp
    (list_append.comp h3 (list_append.comp
      (primrec_translationEquations hP hM (primrec_null.comp hc) (primrec_fstVec.comp hc)
        (primrec_fstGen.comp hc))
      (primrec_translationEquations hP hM (primrec_null.comp hc) (primrec_sndVec.comp hc)
        (primrec_sndGen.comp hc)))) hfix

/-- The clauses of a cusp are primitive recursive. -/
theorem primrec_cuspClauses (hP : Primrec P) (hM : Primrec Ms) (hc : Primrec c) :
    Primrec fun a => cuspClauses (P a) (Ms a) (c a) := by
  have hpair : Primrec fun a => [(c a).fstGen, (c a).sndGen] :=
    list_cons.comp (primrec_fstGen.comp hc)
      (list_cons.comp (primrec_sndGen.comp hc) (Primrec.const []))
  have hfirst : Primrec fun a => [((((c a).equations (P a) (Ms a),
      [(c a).null.1, gramNum (c a).fstVec (c a).sndVec]),
      [([], ((c a).fstGen ++ (c a).sndGen) ++ invRev ((c a).sndGen ++ (c a).fstGen))]) :
        Alternative)] :=
    list_cons.comp (Primrec.pair (Primrec.pair (primrec_equations hP hM hc)
      (list_cons.comp (fst.comp (primrec_null.comp hc))
        (list_cons.comp (primrec_gramNum.comp (primrec_fstVec.comp hc) (primrec_sndVec.comp hc))
          (Primrec.const []))))
      (list_cons.comp (Primrec.pair (Primrec.const [])
        (list_append.comp
          (list_append.comp (primrec_fstGen.comp hc) (primrec_sndGen.comp hc))
          (primrec_invRev.comp
            (list_append.comp (primrec_sndGen.comp hc) (primrec_fstGen.comp hc)))))
        (Primrec.const []))) (Primrec.const [])
  have hone : Primrec fun a => (c a).stabList.map (memAlt [(c a).fstGen, (c a).sndGen]) :=
    list_map (primrec_stabList.comp hc) (primrec_memAlt (hpair.comp fst) snd).to₂
  have hletters : Primrec fun a => (c a).stabGens ++ (c a).stabGens.map invRev :=
    list_append.comp (primrec_stabGens.comp hc)
      (list_map (primrec_stabGens.comp hc) (primrec_invRev.comp snd).to₂)
  have hinner : Primrec fun z : (α × GenWord) × GenWord => (c z.1.1).stabList.map fun t' =>
      memAlt [(c z.1.1).fstGen, (c z.1.1).sndGen] (z.1.2 ++ z.2 ++ invRev t') :=
    list_map (primrec_stabList.comp (hc.comp (fst.comp fst)))
      (primrec_memAlt (hpair.comp (fst.comp (fst.comp fst)))
        (list_append.comp (list_append.comp (snd.comp (fst.comp fst)) (snd.comp fst))
          (primrec_invRev.comp snd))).to₂
  exact list_cons.comp hfirst (list_cons.comp hone (list_flatMap (primrec_stabList.comp hc)
    (list_map (hletters.comp fst) hinner.to₂).to₂))

/-- The clauses on the list of elements are primitive recursive. -/
theorem primrec_listClauses (hP : Primrec P) (hM : Primrec Ms) (hL : Primrec L) :
    Primrec fun a => listClauses (P a) (Ms a) (L a) := by
  have hnear : Primrec fun a => (L a).nearList := primrec_nearList.comp hL
  have hmul : Primrec fun a => (L a).nearList.flatMap fun u => (L a).nearList.map fun v =>
      farAlt (L a) (P a) (Ms a) (u ++ v) :: listedAlts (L a).nearList (u ++ v) :=
    list_flatMap hnear (list_map (hnear.comp fst)
      (list_cons.comp
        (primrec_farAlt (hL.comp (fst.comp fst)) (hP.comp (fst.comp fst)) (hM.comp (fst.comp fst))
          (list_append.comp (snd.comp fst) snd))
        (primrec_listedAlts (hnear.comp (fst.comp fst))
          (list_append.comp (snd.comp fst) snd))).to₂).to₂
  have hcover : Primrec fun a => (L a).coverList.map fun w =>
      farAlt (L a) (P a) (Ms a) w :: listedAlts (L a).nearList w :=
    list_map (primrec_coverList.comp hL) (list_cons.comp
      (primrec_farAlt (hL.comp fst) (hP.comp fst) (hM.comp fst) snd)
      (primrec_listedAlts (hnear.comp fst) snd)).to₂
  have hinv : Primrec fun a => (L a).nearList.map fun u => listedAlts (L a).nearList (invRev u) :=
    list_map hnear (primrec_listedAlts (hnear.comp fst) (primrec_invRev.comp snd)).to₂
  exact list_append.comp (list_append.comp
    (list_cons.comp (primrec_listedAlts hnear (Primrec.const [])) hinv) hmul) hcover

/-- Words between representatives are primitive recursive. -/
theorem primrec_between {f f' t : α → GenWord} {i k : α → ℕ} (hc : Primrec c) (hf : Primrec f)
    (hf' : Primrec f') (ht : Primrec t) (hi : Primrec i) (hk : Primrec k) :
    Primrec fun a => (c a).between (f a) (f' a) (t a) (i a) (k a) :=
  list_append.comp
    (list_append.comp hf (list_append.comp
      (list_append.comp (primrec_powWord (primrec_fstGen.comp hc) hi (primrec_bound.comp hc))
        (primrec_powWord (primrec_sndGen.comp hc) hk (primrec_bound.comp hc))) ht))
    (primrec_invRev.comp hf')

/-- The clauses on short translations are primitive recursive. -/
theorem primrec_betweenClauses (hP : Primrec P) (hM : Primrec Ms) (hL : Primrec L)
    (hc : Primrec c) : Primrec fun a =>
      (c a).cuspList.flatMap fun f => (c a).cuspList.flatMap fun f' =>
        (c a).stabList.flatMap fun t =>
          (List.range (2 * (c a).bound + 1)).flatMap fun i =>
            (List.range (2 * (c a).bound + 1)).map fun k =>
              farAlt (L a) (P a) (Ms a) ((c a).between f f' t i k) ::
                listedAlts (L a).nearList ((c a).between f f' t i k) := by
  have hrange : Primrec fun a => List.range (2 * (c a).bound + 1) :=
    list_range.comp (Primrec.succ.comp
      (Primrec.nat_mul.comp (Primrec.const 2) (primrec_bound.comp hc)))
  have hw : Primrec fun z : ((((α × GenWord) × GenWord) × GenWord) × ℕ) × ℕ =>
      (c z.1.1.1.1.1).between z.1.1.1.1.2 z.1.1.1.2 z.1.1.2 z.1.2 z.2 :=
    primrec_between (hc.comp (fst.comp (fst.comp (fst.comp (fst.comp fst)))))
      (snd.comp (fst.comp (fst.comp (fst.comp fst)))) (snd.comp (fst.comp (fst.comp fst)))
      (snd.comp (fst.comp fst)) (snd.comp fst) snd
  have hcl : Primrec fun z : ((((α × GenWord) × GenWord) × GenWord) × ℕ) × ℕ =>
      farAlt (L z.1.1.1.1.1) (P z.1.1.1.1.1) (Ms z.1.1.1.1.1)
          ((c z.1.1.1.1.1).between z.1.1.1.1.2 z.1.1.1.2 z.1.1.2 z.1.2 z.2) ::
        listedAlts (L z.1.1.1.1.1).nearList
          ((c z.1.1.1.1.1).between z.1.1.1.1.2 z.1.1.1.2 z.1.1.2 z.1.2 z.2) :=
    list_cons.comp
      (primrec_farAlt (hL.comp (fst.comp (fst.comp (fst.comp (fst.comp fst)))))
        (hP.comp (fst.comp (fst.comp (fst.comp (fst.comp fst)))))
        (hM.comp (fst.comp (fst.comp (fst.comp (fst.comp fst))))) hw)
      (primrec_listedAlts
        (primrec_nearList.comp (hL.comp (fst.comp (fst.comp (fst.comp (fst.comp fst)))))) hw)
  exact list_flatMap (primrec_cuspList.comp hc) (list_flatMap (primrec_cuspList.comp (hc.comp fst))
    (list_flatMap (primrec_stabList.comp (hc.comp (fst.comp fst)))
      (list_flatMap (hrange.comp (fst.comp (fst.comp fst)))
        (list_map (hrange.comp (fst.comp (fst.comp (fst.comp fst)))) hcl.to₂).to₂).to₂).to₂).to₂

/-- The clauses on the lists of a cusp are primitive recursive. -/
theorem primrec_cuspListClauses (hP : Primrec P) (hM : Primrec Ms) (hL : Primrec L)
    (hc : Primrec c) : Primrec fun a => cuspListClauses (P a) (Ms a) (L a) (c a) := by
  have hgens : Primrec fun a => (c a).stabGens := primrec_stabGens.comp hc
  have hlist : Primrec fun a => (c a).cuspList := primrec_cuspList.comp hc
  have h1 : Primrec fun a => (L a).nearList.flatMap fun u => (c a).cuspList.map fun f =>
      farAlt (L a) (P a) (Ms a) u :: highAlt (L a) ((c a).nullVec (P a) (Ms a) (u ++ f)).1 ::
        cosetAlts (c a).stabGens (c a).cuspList (u ++ f) :=
    list_flatMap (primrec_nearList.comp hL) (list_map (hlist.comp fst)
      (list_cons.comp
        (primrec_farAlt (hL.comp (fst.comp fst)) (hP.comp (fst.comp fst)) (hM.comp (fst.comp fst))
          (snd.comp fst))
        (list_cons.comp
          (primrec_highAlt (hL.comp (fst.comp fst))
            (fst.comp (primrec_nullVec (hc.comp (fst.comp fst)) (hP.comp (fst.comp fst))
              (hM.comp (fst.comp fst)) (list_append.comp (snd.comp fst) snd))))
          (primrec_cosetAlts (hgens.comp (fst.comp fst)) (hlist.comp (fst.comp fst))
            (list_append.comp (snd.comp fst) snd)))).to₂).to₂
  have h3 : Primrec fun a => (L a).coverList.map fun w =>
      highAlt (L a) (lorentzNum (orbit (P a) (Ms a) w) (c a).null) ::
        cosetAlts (c a).stabGens (c a).cuspList (invRev w) :=
    list_map (primrec_coverList.comp hL) (list_cons.comp
      (primrec_highAlt (hL.comp fst) (primrec_lorentzNum.comp
        (primrec_orbit (hP.comp fst) (hM.comp fst) snd) (primrec_null.comp (hc.comp fst))))
      (primrec_cosetAlts (hgens.comp fst) (hlist.comp fst) (primrec_invRev.comp snd))).to₂
  have h4 : Primrec fun a => (c a).coverCusps.map fun f =>
      highAlt (L a) ((c a).nullVec (P a) (Ms a) f).1 ::
        cosetAlts (c a).stabGens (c a).cuspList f :=
    list_map (primrec_coverCusps.comp hc) (list_cons.comp
      (primrec_highAlt (hL.comp fst)
        (fst.comp (primrec_nullVec (hc.comp fst) (hP.comp fst) (hM.comp fst) snd)))
      (primrec_cosetAlts (hgens.comp fst) (hlist.comp fst) snd)).to₂
  have h5 : Primrec fun a => [(c a).cuspList.map fun f =>
      posAlt [numSub (L a).bigRadius ((c a).nullVec (P a) (Ms a) f).1]] :=
    list_cons.comp (list_map hlist (primrec_posAlt_single (primrec_numSub.comp
      (primrec_bigRadius.comp (hL.comp fst))
      (fst.comp (primrec_nullVec (hc.comp fst) (hP.comp fst) (hM.comp fst) snd)))).to₂)
      (Primrec.const [])
  exact list_append.comp (list_append.comp (list_append.comp
    (list_append.comp h1 (primrec_betweenClauses hP hM hL hc)) h3) h4) h5

/-- The clauses on the sizes are primitive recursive. -/
theorem primrec_sizeClauses (hP : Primrec P) (hM : Primrec Ms) (hL : Primrec L) (hc : Primrec c) :
    Primrec fun a => sizeClauses (P a) (Ms a) (L a) (c a) := by
  have hS : Primrec fun a => sumSelfNum (c a).fstVec (c a).sndVec :=
    primrec_sumSelfNum.comp (primrec_fstVec.comp hc) (primrec_sndVec.comp hc)
  have he : Primrec fun a => (c a).null.1 := fst.comp (primrec_null.comp hc)
  have hband : Primrec fun a => bandNum (L a) (c a) :=
    primrec_numSub.comp
      (primrec_numMul.comp
        (primrec_numMul.comp (Primrec.const (numConst 4 0)) (primrec_coverCosh.comp hL)) he)
      (primrec_numAdd.comp (Primrec.const (numConst 2 0)) (primrec_numAdd.comp
        (primrec_numMul.comp
          (primrec_numMul.comp (Primrec.const (numConst 2 0)) (primrec_numMul.comp he he))
          (primrec_room.comp hL))
        (primrec_numMul.comp (primrec_numMul.comp he he) hS)))
  let πa : ((α × GenWord) × GenWord) × GenWord → α := fun z => z.1.1.1
  have ha : Primrec πa := fst.comp (fst.comp fst)
  have hlev : Primrec fun z : ((α × GenWord) × GenWord) × GenWord =>
      lorentzNum (orbit (P (πa z)) (Ms (πa z)) (z.2 ++ invRev z.1.2)) (c (πa z)).null :=
    primrec_lorentzNum.comp (primrec_orbit (hP.comp ha) (hM.comp ha)
      (list_append.comp snd (primrec_invRev.comp (snd.comp fst)))) (primrec_null.comp (hc.comp ha))
  have hdist : Primrec fun z : ((α × GenWord) × GenWord) × GenWord =>
      lorentzNum (orbit (P (πa z)) (Ms (πa z)) (invRev z.1.1.2))
        (orbit (P (πa z)) (Ms (πa z)) (z.2 ++ invRev z.1.2)) :=
    primrec_lorentzNum.comp
      (primrec_orbit (hP.comp ha) (hM.comp ha)
        (primrec_invRev.comp (snd.comp (fst.comp fst))))
      (primrec_orbit (hP.comp ha) (hM.comp ha)
        (list_append.comp snd (primrec_invRev.comp (snd.comp fst))))
  have hsq : Primrec fun a => numConst (((((c a).bound : ℤ)) + 1) * (((c a).bound : ℤ) + 1)) 0 := by
    have h1 : Primrec fun a => ((c a).bound : ℤ) + 1 :=
      int_add.comp (StandardForms.JonesTail.primrec_int_natCast.comp (primrec_bound.comp hc))
        (Primrec.const 1)
    exact primrec_numConst.comp (StandardForms.JonesTail.primrec_int_mul.comp h1 h1)
        (Primrec.const 0)
  have hbound : Primrec fun z : ((α × GenWord) × GenWord) × GenWord =>
      boundNum (P (πa z)) (Ms (πa z)) (L (πa z)) (c (πa z)) z.1.1.2 z.1.2 z.2 :=
    primrec_numAdd.comp
      (primrec_numMul.comp
        (primrec_numMul.comp (Primrec.const (numConst 2 0)) (hS.comp ha))
        (primrec_numSub.comp (Primrec.const (numConst 1 0)) (primrec_numMul.comp
          (primrec_numMul.comp (primrec_bigRadius.comp (hL.comp ha))
            (primrec_bigRadius.comp (hL.comp ha))) hdist)))
      (primrec_numMul.comp
        (primrec_numMul.comp (primrec_numMul.comp hlev hlev)
          (primrec_gramNum.comp (primrec_fstVec.comp (hc.comp ha))
            (primrec_sndVec.comp (hc.comp ha)))) (hsq.comp ha))
  exact list_cons.comp (list_cons.comp (primrec_posAlt_single hband) (Primrec.const []))
    (list_flatMap (primrec_cuspList.comp hc) (list_flatMap (primrec_cuspList.comp (hc.comp fst))
      (list_map (primrec_stabList.comp (hc.comp (fst.comp fst)))
        (list_cons.comp (primrec_posAlt_single hbound) (Primrec.const [])).to₂).to₂).to₂)

/-- The clause on the radii is primitive recursive. -/
theorem primrec_radiusClause (hL : Primrec L) : Primrec fun a => radiusClause (L a) := by
  have hQ : Primrec fun a => (L a).bigRadius := primrec_bigRadius.comp hL
  have hq : Primrec fun a => (L a).room := primrec_room.comp hL
  exact list_cons.comp (primrec_posAlt (list_cons.comp
    (primrec_numSub.comp hQ (Primrec.const (numConst 1 0)))
    (list_cons.comp (primrec_numSub.comp hq (Primrec.const (numConst 1 0)))
      (list_cons.comp (primrec_numSub.comp hQ hq)
        (list_cons.comp (primrec_numSub.comp
          (primrec_numMul.comp
            (primrec_numMul.comp (Primrec.const (numConst 2 0)) (primrec_coverCosh.comp hL)) hQ)
          (primrec_numAdd.comp (primrec_numMul.comp hQ hQ) (Primrec.const (numConst 1 0))))
          (Primrec.const [])))))) (Primrec.const [])

/-- The clauses on two cusps are primitive recursive. -/
theorem primrec_apartClauses {i j : α → ℕ} (hP : Primrec P) (hM : Primrec Ms) (hL : Primrec L)
    (hi : Primrec i) (hj : Primrec j) :
    Primrec fun a => apartClauses (P a) (Ms a) (L a) (i a) (j a) := by
  have hci : Primrec fun a => (L a).cuspAt (i a) := primrec_cuspAt.comp hL hi
  have hcj : Primrec fun a => (L a).cuspAt (j a) := primrec_cuspAt.comp hL hj
  let πa : (α × GenWord) × GenWord → α := fun z => z.1.1
  have ha : Primrec πa := fst.comp fst
  have hsame : Primrec fun z : (α × GenWord) × GenWord =>
      bif decide (i (πa z) = j (πa z)) then
        [memAlt ((L (πa z)).cuspAt (i (πa z))).stabGens (invRev z.1.2 ++ z.2)] else [] :=
    Primrec.cond (Primrec.eq.comp (hi.comp ha) (hj.comp ha)).decide
      (list_cons.comp (primrec_memAlt (primrec_stabGens.comp (hci.comp ha))
        (list_append.comp (primrec_invRev.comp (snd.comp fst)) snd)) (Primrec.const []))
      (Primrec.const [])
  have hapart : Primrec fun z : (α × GenWord) × GenWord =>
      posAlt [numSub (lorentzNum
        (((L (πa z)).cuspAt (i (πa z))).nullVec (P (πa z)) (Ms (πa z)) z.1.2)
        (((L (πa z)).cuspAt (j (πa z))).nullVec (P (πa z)) (Ms (πa z)) z.2))
        (numConst 2 0)] :=
    primrec_posAlt_single (primrec_numSub.comp (primrec_lorentzNum.comp
      (primrec_nullVec (hci.comp ha) (hP.comp ha) (hM.comp ha) (snd.comp fst))
      (primrec_nullVec (hcj.comp ha) (hP.comp ha) (hM.comp ha) snd))
      (Primrec.const (numConst 2 0)))
  have hn : Primrec fun z : α × GenWord =>
      ((L z.1).cuspAt (i z.1)).nullVec (P z.1) (Ms z.1) z.2 :=
    primrec_nullVec (hci.comp fst) (hP.comp fst) (hM.comp fst) snd
  have hn' : Primrec fun z : α × GenWord => ((L z.1).cuspAt (j z.1)).null :=
    primrec_null.comp (hcj.comp fst)
  have hcover : Primrec fun a => ((L a).cuspAt (i a)).coverCusps.map fun f =>
      [zeroAlt (eqObligations (((L a).cuspAt (i a)).nullVec (P a) (Ms a) f)
          ((L a).cuspAt (j a)).null),
        posAlt [numSub (lorentzNum (((L a).cuspAt (i a)).nullVec (P a) (Ms a) f)
          ((L a).cuspAt (j a)).null) (numConst 2 0)]] :=
    list_map (primrec_coverCusps.comp hci) (list_cons.comp
      (primrec_zeroAlt (primrec_eqObligations.comp hn hn'))
      (list_cons.comp (primrec_posAlt_single (primrec_numSub.comp
        (primrec_lorentzNum.comp hn hn') (Primrec.const (numConst 2 0))))
        (Primrec.const []))).to₂
  exact list_append.comp
    (list_flatMap (primrec_cuspList.comp hci) (list_map (primrec_cuspList.comp (hcj.comp fst))
      (list_cons.comp hapart hsame).to₂).to₂) hcover

/-- The clauses of generation are primitive recursive. -/
theorem primrec_generationClauses (hP : Primrec P) (hM : Primrec Ms) (hL : Primrec L) :
    Primrec fun a => generationClauses (P a) (Ms a) (L a) :=
  list_append.comp (list_append.comp
    (list_map (primrec_shortList.comp hL) (list_cons.comp (primrec_posAlt_single
      (primrec_numNeg.comp (primrec_farNum.comp (primrec_bigRadius.comp (hL.comp fst))
        (fst.comp (primrec_orbit (hP.comp fst) (hM.comp fst) snd))))) (Primrec.const [])).to₂)
    (list_map (primrec_shortList.comp hL)
      (primrec_listedAlts (primrec_nearList.comp (hL.comp fst)) snd).to₂))
    (list_map (list_range.comp (fst.comp hP)) (list_cons.comp
      (primrec_memAlt (primrec_shortList.comp (hL.comp fst))
        (list_cons.comp (Primrec.pair snd (Primrec.const true)) (Primrec.const [])))
      (Primrec.const [])).to₂)

/-- The clause of faithfulness is primitive recursive. -/
theorem primrec_faithfulClause {u : α → GenWord} (hP : Primrec P) (hM : Primrec Ms)
    (hu : Primrec u) : Primrec fun a => faithfulClause (P a) (Ms a) (u a) := by
  have hw : Primrec fun y : α × (Vec × Vec) =>
      applyWord (Ms y.1) (trim (P y.1).1 (u y.1)) y.2.1 :=
    (primrec_applyWord.comp (Primrec.pair (Primrec.pair (hM.comp fst)
      (primrec_trim.comp (fst.comp (hP.comp fst)) (hu.comp fst))) (fst.comp snd))).of_eq
      fun _ => rfl
  exact list_cons.comp (primrec_memAlt (Primrec.const []) hu)
    (list_map (list_flatMap (Primrec.const (columns unitMat))
      (primrec_eqObligations.comp hw (fst.comp snd)).to₂)
      (primrec_posAlt_single (primrec_numMul.comp snd snd)).to₂)

/-- Corners are primitive recursive. -/
theorem primrec_gridCorner {n N : α → ℕ} {a e : α → ℕ × ℕ × ℕ} (hn : Primrec n) (hN : Primrec N)
    (ha : Primrec a) (he : Primrec e) : Primrec fun x => gridCorner (n x) (N x) (a x) (e x) := by
  have hcoord : ∀ {g : ℕ × ℕ × ℕ → ℕ}, Primrec g → Primrec fun x =>
      numConst ((g (a x) : ℤ) - (N x : ℤ) + (g (e x) : ℤ)) (n x) := fun {g} hg =>
    primrec_numConst.comp (int_add.comp (int_sub.comp
      (StandardForms.JonesTail.primrec_int_natCast.comp (hg.comp ha))
      (StandardForms.JonesTail.primrec_int_natCast.comp hN))
      (StandardForms.JonesTail.primrec_int_natCast.comp (hg.comp he))) hn
  exact Primrec.pair (hcoord fst) (Primrec.pair (hcoord (fst.comp snd)) (hcoord (snd.comp snd)))

/-- Squares of times are primitive recursive. -/
theorem primrec_timeSqNum : Primrec timeSqNum :=
  primrec_numAdd.comp (Primrec.const (numConst 1 0))
    (primrec_numAdd.comp
      (primrec_numAdd.comp (primrec_numMul.comp fst fst)
        (primrec_numMul.comp (fst.comp snd) (fst.comp snd)))
      (primrec_numMul.comp (snd.comp snd) (snd.comp snd)))

/-- Spatial products are primitive recursive. -/
theorem primrec_dotNum : Primrec₂ dotNum :=
  (primrec_numAdd.comp
    (primrec_numAdd.comp (primrec_numMul.comp (fst.comp fst) (fst.comp (snd.comp snd)))
      (primrec_numMul.comp (fst.comp (snd.comp fst)) (fst.comp (snd.comp (snd.comp snd)))))
    (primrec_numMul.comp (snd.comp (snd.comp fst)) (snd.comp (snd.comp (snd.comp snd))))).to₂

/-- Comparisons with multiples of times are primitive recursive. -/
theorem primrec_belowNums {x A : α → Num} {p : α → Triple} (hx : Primrec x) (hA : Primrec A)
    (hp : Primrec p) : Primrec fun a => belowNums (x a) (A a) (p a) :=
  list_cons.comp hA (list_cons.comp
    (primrec_numSub.comp (primrec_numMul.comp hA hA)
      (primrec_numMul.comp (primrec_numMul.comp hx hx) (primrec_timeSqNum.comp hp)))
    (Primrec.const []))

/-- The numbers of a deep ball are primitive recursive. -/
theorem primrec_ballNums {p : α → Triple} {z : α → Vec} (hL : Primrec L) (hp : Primrec p)
    (hz : Primrec z) : Primrec fun a => ballNums (L a) (p a) (z a) := by
  have hQ : Primrec fun a => (L a).bigRadius := primrec_bigRadius.comp hL
  have hq : Primrec fun a => (L a).room := primrec_room.comp hL
  have hm : Primrec fun a => numMul (numConst 2 0) (numMul (L a).bigRadius (L a).room) :=
    primrec_numMul.comp (Primrec.const (numConst 2 0)) (primrec_numMul.comp hQ hq)
  exact primrec_belowNums (primrec_numMul.comp hm (fst.comp hz))
    (primrec_numAdd.comp
      (primrec_numAdd.comp (primrec_numMul.comp hQ hQ) (primrec_numMul.comp hq hq))
      (primrec_numMul.comp hm (primrec_dotNum.comp hp hz))) hp

/-- The numbers of a deep horoball are primitive recursive. -/
theorem primrec_horoNums {p : α → Triple} {z : α → Vec} (hL : Primrec L) (hp : Primrec p)
    (hz : Primrec z) : Primrec fun a => horoNums (L a) (p a) (z a) :=
  primrec_belowNums (primrec_numMul.comp (primrec_room.comp hL) (fst.comp hz))
    (primrec_numAdd.comp (Primrec.const (numConst 1 0))
      (primrec_numMul.comp (primrec_room.comp hL) (primrec_dotNum.comp hp hz))) hp

/-- The clause of a cube is primitive recursive. -/
theorem primrec_cubeClause {k : α → ℕ × ℕ × ℕ} (hP : Primrec P) (hM : Primrec Ms)
    (hL : Primrec L) (hk : Primrec k) :
    Primrec fun a => cubeClause (P a) (Ms a) (L a) (k a) := by
  have hn : Primrec fun a => (L a).gridSide := primrec_gridSide.comp hL
  have hN : Primrec fun a => (L a).gridSize := primrec_gridSize.comp hL
  have hout : Primrec fun a =>
      outsideNum (L a) (gridCorner (L a).gridSide (L a).gridSize (k a) (0, 0, 0)) := by
    have hC : Primrec fun a => numAdd (L a).coverCosh (numConst 4 (L a).gridSide) :=
      primrec_numAdd.comp (primrec_coverCosh.comp hL)
        (primrec_numConst.comp (Primrec.const 4) hn)
    exact primrec_numSub.comp
      (primrec_timeSqNum.comp (primrec_gridCorner hn hN hk (Primrec.const (0, 0, 0))))
      (primrec_numMul.comp hC hC)
  have hcorner : Primrec fun z : (α × GenWord) × (ℕ × ℕ × ℕ) =>
      gridCorner (L z.1.1).gridSide (L z.1.1).gridSize (k z.1.1) z.2 :=
    primrec_gridCorner (hn.comp (fst.comp fst)) (hN.comp (fst.comp fst)) (hk.comp (fst.comp fst))
      snd
  have hball : Primrec fun a => (L a).coverList.map fun w => posAlt (cubeBits.flatMap fun e =>
      ballNums (L a) (gridCorner (L a).gridSide (L a).gridSize (k a) e) (orbit (P a) (Ms a) w)) :=
    list_map (primrec_coverList.comp hL) (primrec_posAlt (list_flatMap (Primrec.const cubeBits)
      (primrec_ballNums (hL.comp (fst.comp fst)) hcorner
        (primrec_orbit (hP.comp (fst.comp fst)) (hM.comp (fst.comp fst)) (snd.comp fst))).to₂)).to₂
  have hcorner' : Primrec fun z : ((α × CuspCode) × GenWord) × (ℕ × ℕ × ℕ) =>
      gridCorner (L z.1.1.1).gridSide (L z.1.1.1).gridSize (k z.1.1.1) z.2 :=
    primrec_gridCorner (hn.comp (fst.comp (fst.comp fst))) (hN.comp (fst.comp (fst.comp fst)))
      (hk.comp (fst.comp (fst.comp fst))) snd
  have hhoro : Primrec fun a => (L a).cusps.flatMap fun c => c.coverCusps.map fun f =>
      posAlt (cubeBits.flatMap fun e => horoNums (L a)
        (gridCorner (L a).gridSide (L a).gridSize (k a) e) (c.nullVec (P a) (Ms a) f)) :=
    list_flatMap (primrec_cusps.comp hL) (list_map (primrec_coverCusps.comp snd)
      (primrec_posAlt (list_flatMap (Primrec.const cubeBits)
        (primrec_horoNums (hL.comp (fst.comp (fst.comp fst))) hcorner'
          (primrec_nullVec (snd.comp (fst.comp fst)) (hP.comp (fst.comp (fst.comp fst)))
            (hM.comp (fst.comp (fst.comp fst))) (snd.comp fst))).to₂)).to₂).to₂
  exact list_append.comp (list_cons.comp (primrec_posAlt_single hout) hball) hhoro

/-- The clauses of the grid are primitive recursive. -/
theorem primrec_gridClauses (hP : Primrec P) (hM : Primrec Ms) (hL : Primrec L) :
    Primrec fun a => gridClauses (P a) (Ms a) (L a) := by
  have hN : Primrec fun a => (L a).gridSize := primrec_gridSize.comp hL
  have hr : Primrec fun a => List.range (2 * (L a).gridSize) :=
    list_range.comp (Primrec.nat_mul.comp (Primrec.const 2) hN)
  have hfirst : Primrec fun a => [posAlt [numSub (numConst ((L a).gridSize : ℤ) (L a).gridSide)
      (numMul (numConst 2 0) (L a).coverCosh)]] :=
    list_cons.comp (primrec_posAlt_single (primrec_numSub.comp
      (primrec_numConst.comp (StandardForms.JonesTail.primrec_int_natCast.comp hN)
        (primrec_gridSide.comp hL))
      (primrec_numMul.comp (Primrec.const (numConst 2 0)) (primrec_coverCosh.comp hL))))
      (Primrec.const [])
  exact list_cons.comp hfirst (list_flatMap hr (list_flatMap (hr.comp fst)
    (list_map (hr.comp (fst.comp fst))
      (primrec_cubeClause (hP.comp (fst.comp (fst.comp fst))) (hM.comp (fst.comp (fst.comp fst)))
        (hL.comp (fst.comp (fst.comp fst)))
        (Primrec.pair (snd.comp (fst.comp fst))
          (Primrec.pair (snd.comp fst) snd))).to₂).to₂).to₂)

/-- **The demands of lattice codes are primitive recursive.** -/
theorem primrec_latticeDemands (hP : Primrec P) (hM : Primrec Ms) (hL : Primrec L) :
    Primrec fun a => latticeDemands (P a) (Ms a) (L a) := by
  have hcusps : Primrec fun a => (L a).cusps.flatMap fun c =>
      cuspClauses (P a) (Ms a) c ++ cuspListClauses (P a) (Ms a) (L a) c ++
        sizeClauses (P a) (Ms a) (L a) c :=
    list_flatMap (primrec_cusps.comp hL) (list_append.comp
      (list_append.comp (primrec_cuspClauses (hP.comp fst) (hM.comp fst) snd)
        (primrec_cuspListClauses (hP.comp fst) (hM.comp fst) (hL.comp fst) snd))
      (primrec_sizeClauses (hP.comp fst) (hM.comp fst) (hL.comp fst) snd)).to₂
  have hlen : Primrec fun a => List.range (L a).cusps.length :=
    list_range.comp (list_length.comp (primrec_cusps.comp hL))
  have hapart : Primrec fun a => (List.range (L a).cusps.length).flatMap fun i =>
      (List.range (L a).cusps.length).flatMap fun j => apartClauses (P a) (Ms a) (L a) i j :=
    list_flatMap hlen (list_flatMap (hlen.comp fst)
      (primrec_apartClauses (hP.comp (fst.comp fst)) (hM.comp (fst.comp fst))
        (hL.comp (fst.comp fst)) (snd.comp fst) snd).to₂).to₂
  have hfaith : Primrec fun a => (L a).nearList.map fun u => faithfulClause (P a) (Ms a) u :=
    list_map (primrec_nearList.comp hL)
      (primrec_faithfulClause (hP.comp fst) (hM.comp fst) snd).to₂
  exact list_append.comp (list_append.comp (list_append.comp (list_append.comp
    (list_append.comp (list_cons.comp (primrec_radiusClause hL) hcusps)
      (primrec_listClauses hP hM hL)) hapart) (primrec_generationClauses hP hM hL)) hfaith)
    (primrec_gridClauses hP hM hL)

end LowDimensionalTopology.Exact
