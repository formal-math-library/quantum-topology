/-
The tests of witnesses are primitive recursive.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphCode.Witness.Graph

/-!
# Computability of witness tests

The tests of the witnesses at vertices and of the witnesses of isomorphisms in a choice are
primitive recursive in the data, the table, the choice and the witness.

## Main results

* `LowDimensionalTopology.GraphData.primrec_vertexTest`, `LowDimensionalTopology.GraphData.primrec_memberTest`.
* `LowDimensionalTopology.GraphData.primrec_witnessTest`.

This file contains auxiliary lemmas only.
-/

open NormalSurfaces.Conjugacy (GenWord primrec_all_range primrec_int_mul)
open Computability.IntegerSystem (eval)
open LowDimensionalTopology.AffineGluing LowDimensionalTopology.GraphSystems

-- The types of the intermediate tuples are long products.
set_option synthInstance.maxSize 4096

namespace LowDimensionalTopology

open Primrec

/-- The listed product of constants is primitive recursive. -/
theorem primrec_mulConstants : Primrec₂ mulConstants := by
  have entry : ∀ {f g f' g' : Constants × Constants → ℤ}, Primrec f → Primrec g → Primrec f' →
      Primrec g' → Primrec fun z => f z * g z + f' z * g' z := fun hf hg hf' hg' =>
    int_add.comp (primrec_int_mul.comp hf hg) (primrec_int_mul.comp hf' hg')
  have a : Primrec fun z : Constants × Constants => z.1 := fst
  have b : Primrec fun z : Constants × Constants => z.2 := snd
  exact (((entry (fst.comp (fst.comp a)) (fst.comp (fst.comp b)) (snd.comp (fst.comp a))
      (fst.comp (snd.comp b))).pair
    (entry (fst.comp (fst.comp a)) (snd.comp (fst.comp b)) (snd.comp (fst.comp a))
      (snd.comp (snd.comp b)))).pair
    ((entry (fst.comp (snd.comp a)) (fst.comp (fst.comp b)) (snd.comp (snd.comp a))
      (fst.comp (snd.comp b))).pair
    (entry (fst.comp (snd.comp a)) (snd.comp (fst.comp b)) (snd.comp (snd.comp a))
      (snd.comp (snd.comp b))))).to₂

/-- The values of an affine matrix are primitive recursive. -/
theorem primrec_valueConstants : Primrec₂ valueConstants := by
  have hval : ∀ {f : Entries × List ℤ → Form}, Primrec f →
      Primrec fun z => formValue (f z) z.2 := fun hf =>
    int_add.comp (Computability.IntegerSystem.primrec_eval.comp (fst.comp hf) snd) (snd.comp hf)
  exact (((hval (fst.comp (fst.comp fst))).pair (hval (snd.comp (fst.comp fst)))).pair
    ((hval (fst.comp (snd.comp fst))).pair (hval (snd.comp (snd.comp fst))))).to₂

/-- The images of a vertex witness are primitive recursive. -/
theorem primrec_vertexImages : Primrec VertexWitness.images :=
  fst.comp (fst.comp (fst.comp (fst.comp fst)))

/-- The witness of an end is primitive recursive. -/
theorem primrec_endWitness : Primrec₂ VertexWitness.endWitness :=
  ((list_getD _).comp (fst.comp (snd.comp fst)) snd).to₂

/-- The witness of a mirror is primitive recursive. -/
theorem primrec_mirrorWitness : Primrec₂ VertexWitness.mirrorWitness :=
  ((list_getD _).comp (fst.comp (snd.comp (snd.comp fst))) snd).to₂

/-- The test of a listed word map is primitive recursive. -/
theorem primrec_liesTest :
    Primrec fun z : ((Presentation × Presentation) × Option (List GenWord) × List GenWord) ×
        GenWord × List Derivation => liesTest z.1.1.1 z.1.1.2 z.1.2.1 z.1.2.2 z.2 := by
  have harg : Primrec fun z : ((Presentation × Presentation) × Option (List GenWord) ×
      List GenWord) × GenWord × List Derivation => ((z.1.1, z.1.2.2, z.1.2.1.getD []), z.2) :=
    ((fst.comp fst).pair ((snd.comp (snd.comp fst)).pair
      (option_getD.comp (fst.comp (snd.comp fst)) (const [])))).pair snd
  exact Primrec.cond (option_isSome.comp (fst.comp (snd.comp fst)))
    (primrec_conjHomTest.comp harg :) (const true)

namespace GraphData

/-- The data, the two vertices and a witness. -/
private abbrev VertexArgs : Type := ((GraphData × GraphData) × ℕ × ℕ) × VertexWitness

/-- The presentations of the two vertices are primitive recursive. -/
private theorem primrec_argPres :
    Primrec fun z : VertexArgs => (z.1.1.1.pres z.1.2.1, z.1.1.2.pres z.1.2.2) :=
  (primrec_pres.comp (fst.comp (fst.comp fst)) (fst.comp (snd.comp fst))).pair
    (primrec_pres.comp (snd.comp (fst.comp fst)) (snd.comp (snd.comp fst)))

/-- **The test of the group data of a vertex is primitive recursive.** -/
theorem primrec_vertexTest :
    Primrec fun z : ((GraphData × GraphData) × ℕ × ℕ) × VertexWitness =>
      vertexTest z.1.1.1 z.1.1.2 z.1.2.1 z.1.2.2 z.2 := by
  have hiso : Primrec fun z : VertexArgs =>
      isoTest (z.1.1.1.pres z.1.2.1) (z.1.1.2.pres z.1.2.2) z.2.1.1 :=
    (primrec_isoTest.comp (primrec_argPres.pair (fst.comp (fst.comp snd))) :)
  have hbits : Primrec fun q : VertexArgs × ℕ => wordParity (q.1.1.1.2.pres q.1.1.2.2).1
      (q.1.1.1.2.bits q.1.1.2.2) (q.1.2.images.getD q.2 []) :=
    (PieceCode.primrec_wordParity.comp ((fst.comp (snd.comp (primrec_argPres.comp fst))).pair
      ((primrec_bits.comp (snd.comp (fst.comp (fst.comp fst)))
        (snd.comp (snd.comp (fst.comp fst)))).pair
        ((list_getD []).comp (primrec_vertexImages.comp (snd.comp fst)) snd))) :)
  have hn : Primrec fun z : VertexArgs => (z.1.1.1.pres z.1.2.1).1 :=
    (fst.comp (fst.comp primrec_argPres) :)
  have hbit : Primrec fun q : VertexArgs × ℕ => (q.1.1.1.1.bits q.1.1.2.1).getD q.2 false :=
    (list_getD false).comp (primrec_bits.comp (fst.comp (fst.comp (fst.comp fst)))
      (fst.comp (snd.comp (fst.comp fst)))) snd
  have hp : Primrec fun q : VertexArgs × ℕ =>
      decide (wordParity (q.1.1.1.2.pres q.1.1.2.2).1 (q.1.1.1.2.bits q.1.1.2.2)
        (q.1.2.images.getD q.2 []) = (q.1.1.1.1.bits q.1.1.2.1).getD q.2 false) :=
    (Primrec.eq.decide.comp hbits hbit :)
  have hall : Primrec fun z : VertexArgs => (List.range (z.1.1.1.pres z.1.2.1).1).all fun k =>
      decide (wordParity (z.1.1.2.pres z.1.2.2).1 (z.1.1.2.bits z.1.2.2)
        (z.2.images.getD k []) = (z.1.1.1.bits z.1.2.1).getD k false) :=
    (primrec_all_range hn hp.to₂ :)
  exact Primrec.and.comp hiso hall

/-- **The test of an end of a vertex is primitive recursive.** -/
theorem primrec_vertexEndTest :
    Primrec fun q : (((GraphData × GraphData) × ℕ × ℕ) × VertexWitness) × ℕ =>
      vertexEndTest q.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2 := by
  have hE : Primrec fun q : VertexArgs × ℕ => q.1.2.endWitness q.2 :=
    primrec_endWitness.comp (snd.comp fst) snd
  have hA : Primrec fun q : VertexArgs × ℕ => q.1.1.1.1 := fst.comp (fst.comp (fst.comp fst))
  have hA' : Primrec fun q : VertexArgs × ℕ => q.1.1.1.2 := snd.comp (fst.comp (fst.comp fst))
  have hv : Primrec fun q : VertexArgs × ℕ => q.1.1.2.1 := fst.comp (snd.comp (fst.comp fst))
  have hw : Primrec fun q : VertexArgs × ℕ => q.1.1.2.2 := snd.comp (snd.comp (fst.comp fst))
  have hj : Primrec fun q : VertexArgs × ℕ => (q.1.2.endWitness q.2).1.1 := fst.comp (fst.comp hE)
  have he : Primrec fun q : VertexArgs × ℕ => (q.1.1.1.1.endAt q.1.1.2.1 q.2).2 :=
    (snd.comp (primrec_endAt.comp (hA.pair (hv.pair snd))) :)
  have he' : Primrec fun q : VertexArgs × ℕ =>
      (q.1.1.1.2.endAt q.1.1.2.2 (q.1.2.endWitness q.2).1.1).2 :=
    (snd.comp (primrec_endAt.comp (hA'.pair (hw.pair hj))) :)
  have htest : Primrec fun q : VertexArgs × ℕ => endTest (q.1.1.1.2.pres q.1.1.2.2) q.1.2.images
      (q.1.2.endWitness q.2).1.2 (q.1.1.1.1.endAt q.1.1.2.1 q.2).2
      (q.1.1.1.2.endAt q.1.1.2.2 (q.1.2.endWitness q.2).1.1).2 (q.1.2.endWitness q.2).2 :=
    (primrec_endTest.comp ((((snd.comp (primrec_argPres.comp fst)).pair
      (primrec_vertexImages.comp (snd.comp fst))).pair
      ((snd.comp (fst.comp hE)).pair (he.pair he'))).pair (snd.comp hE)) :)
  exact Primrec.and.comp
    (Primrec.nat_lt.decide.comp hj (list_length.comp (primrec_ends.comp hA' hw))) htest

/-- **The test of a member is primitive recursive.** -/
theorem primrec_memberTest :
    Primrec fun z : (((GraphData × GraphData) × ℕ × ℕ) × VertexWitness) × Member ×
        Option (List GenWord) =>
      memberTest z.1.1.1.1 z.1.1.1.2 z.1.1.2.1 z.1.1.2.2 z.1.2 z.2.1 z.2.2 := by
  let α := VertexArgs × Member × Option (List GenWord)
  have hA : Primrec fun z : α => z.1.1.1.1 := fst.comp (fst.comp (fst.comp fst))
  have hA' : Primrec fun z : α => z.1.1.1.2 := snd.comp (fst.comp (fst.comp fst))
  have hv : Primrec fun z : α => z.1.1.2.1 := fst.comp (snd.comp (fst.comp fst))
  have hw : Primrec fun z : α => z.1.1.2.2 := snd.comp (snd.comp (fst.comp fst))
  have hx : Primrec fun z : α => z.1.2.1.2 := snd.comp (fst.comp (snd.comp fst))
  have hW : Primrec fun z : α => z.1.2 := snd.comp fst
  have hk : Primrec fun z : α => z.2.1 := fst.comp snd
  have hlen : Primrec fun z : α => (z.1.1.1.1.ends z.1.1.2.1).length :=
    (list_length.comp (primrec_ends.comp hA hv) :)
  have harg : Primrec fun q : α × ℕ => (q.1.1, q.2) := (fst.comp fst).pair snd
  have hend : Primrec fun q : α × ℕ =>
      vertexEndTest q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2.1 q.1.1.1.2.2 q.1.1.2 q.2 :=
    (primrec_vertexEndTest.comp harg :)
  have hends : Primrec fun z : α => (List.range (z.1.1.1.1.ends z.1.1.2.1).length).all
      (vertexEndTest z.1.1.1.1 z.1.1.1.2 z.1.1.2.1 z.1.1.2.2 z.1.2) :=
    (primrec_all_range hlen hend.to₂ :)
  have hs : Primrec fun z : α => z.2.1.1.1.2 := snd.comp (fst.comp (fst.comp hk))
  have hform : Primrec fun q : α × List ℤ × ℤ => q.2.1 := fst.comp snd
  have hrhs : Primrec fun q : α × List ℤ × ℤ => q.2.2 := snd.comp snd
  have hxq : Primrec fun q : α × List ℤ × ℤ => q.1.1.2.1.2 := hx.comp fst
  have hrow : Primrec fun q : α × List ℤ × ℤ => decide (eval q.2.1 q.1.1.2.1.2 = q.2.2) :=
    (Primrec.eq.decide.comp (Computability.IntegerSystem.primrec_eval.comp hform hxq) hrhs :)
  have heval : Primrec fun z : α => z.2.1.1.1.2.all fun e => decide (eval e.1 z.1.2.1.2 = e.2) :=
    (NormalSurfaces.primrec_list_all hs hrow.to₂ :)
  have hz : Primrec fun q : (α × EndAction) × ℕ => q.1.1 := fst.comp fst
  have hi : Primrec fun q : (α × EndAction) × ℕ => q.2 := snd
  have ha : Primrec fun q : (α × EndAction) × ℕ => q.1.2 := snd.comp fst
  have hE : Primrec fun q : (α × EndAction) × ℕ => q.1.1.1.2.endWitness q.2 :=
    (primrec_endWitness.comp (hW.comp hz) hi :)
  have hnum : Primrec fun q : (α × EndAction) × ℕ =>
      decide ((q.1.1.1.1.1.1.endAt q.1.1.1.1.2.1 q.2).1 = q.1.2.1.1) :=
    (Primrec.eq.decide.comp
      (fst.comp (primrec_endAt.comp ((hA.comp hz).pair ((hv.comp hz).pair hi))))
      (fst.comp (fst.comp ha)) :)
  have himg : Primrec fun q : (α × EndAction) × ℕ =>
      decide ((q.1.1.1.1.1.2.endAt q.1.1.1.1.2.2 (q.1.1.1.2.endWitness q.2).1.1).1 = q.1.2.1.2) :=
    (Primrec.eq.decide.comp
      (fst.comp (primrec_endAt.comp ((hA'.comp hz).pair
        ((hw.comp hz).pair (fst.comp (fst.comp hE))))))
      (snd.comp (fst.comp ha)) :)
  have hmat : Primrec fun q : (α × EndAction) × ℕ =>
      decide ((q.1.1.1.2.endWitness q.2).1.2 = valueConstants q.1.2.2 q.1.1.1.2.1.2) :=
    (Primrec.eq.decide.comp (snd.comp (fst.comp hE))
      (primrec_valueConstants.comp (snd.comp ha) (hx.comp hz)) :)
  have hat : Primrec fun q : (α × EndAction) × ℕ =>
      decide ((q.1.1.1.1.1.1.endAt q.1.1.1.1.2.1 q.2).1 = q.1.2.1.1) &&
        decide ((q.1.1.1.1.1.2.endAt q.1.1.1.1.2.2 (q.1.1.1.2.endWitness q.2).1.1).1 =
          q.1.2.1.2) &&
        decide ((q.1.1.1.2.endWitness q.2).1.2 = valueConstants q.1.2.2 q.1.1.1.2.1.2) :=
    (Primrec.and.comp (Primrec.and.comp hnum himg) hmat :)
  have hrange : Primrec fun p : α × EndAction =>
      List.range (p.1.1.1.1.1.ends p.1.1.1.2.1).length := list_range.comp (hlen.comp fst)
  have hfa : Primrec fun p : α × EndAction =>
      (List.range (p.1.1.1.1.1.ends p.1.1.1.2.1).length).any fun i =>
        decide ((p.1.1.1.1.1.endAt p.1.1.1.2.1 i).1 = p.2.1.1) &&
          decide ((p.1.1.1.1.2.endAt p.1.1.1.2.2 (p.1.1.2.endWitness i).1.1).1 = p.2.1.2) &&
          decide ((p.1.1.2.endWitness i).1.2 = valueConstants p.2.2 p.1.1.2.1.2) :=
    (NormalSurfaces.primrec_list_any hrange hat.to₂ :)
  have hks : Primrec fun z : α => z.2.1.1.2 := snd.comp (fst.comp hk)
  have hfam : Primrec fun z : α => z.2.1.1.2.all fun a =>
      (List.range (z.1.1.1.1.ends z.1.1.2.1).length).any fun i =>
        decide ((z.1.1.1.1.endAt z.1.1.2.1 i).1 = a.1.1) &&
          decide ((z.1.1.1.2.endAt z.1.1.2.2 (z.1.2.endWitness i).1.1).1 = a.1.2) &&
          decide ((z.1.2.endWitness i).1.2 = valueConstants a.2 z.1.2.1.2) :=
    (NormalSurfaces.primrec_list_all hks hfa.to₂ :)
  have hz' : Primrec fun q : α × ℕ => q.1 := fst
  have hi' : Primrec fun q : α × ℕ => q.2 := snd
  have hM : Primrec fun q : α × ℕ => q.1.1.2.mirrorWitness q.2 :=
    (primrec_mirrorWitness.comp (hW.comp hz') hi' :)
  have hm : Primrec fun q : α × ℕ => q.1.1.1.1.1.mirrorAt q.1.1.1.2.1 q.2 :=
    (primrec_mirrorAt.comp ((hA.comp hz').pair ((hv.comp hz').pair hi')) :)
  have hm' : Primrec fun q : α × ℕ =>
      q.1.1.1.1.2.mirrorAt q.1.1.1.2.2 (q.1.1.2.mirrorWitness q.2).1 :=
    (primrec_mirrorAt.comp ((hA'.comp hz').pair ((hw.comp hz').pair (fst.comp hM))) :)
  have hkm : Primrec fun q : α × ℕ => q.1.2.1.2 := snd.comp (hk.comp hz')
  have hpair : Primrec fun q : (α × ℕ) × ℕ × ℕ => decide (q.2 =
      ((q.1.1.1.1.1.1.mirrorAt q.1.1.1.1.2.1 q.1.2).1,
        (q.1.1.1.1.1.2.mirrorAt q.1.1.1.1.2.2 (q.1.1.1.2.mirrorWitness q.1.2).1).1)) :=
    Primrec.eq.decide.comp snd ((Primrec.pair (fst.comp hm) (fst.comp hm')).comp fst)
  have hin : Primrec fun q : α × ℕ => q.1.2.1.2.any fun p =>
      decide (p = ((q.1.1.1.1.1.mirrorAt q.1.1.1.2.1 q.2).1,
        (q.1.1.1.1.2.mirrorAt q.1.1.1.2.2 (q.1.1.2.mirrorWitness q.2).1).1)) :=
    (NormalSurfaces.primrec_list_any hkm hpair.to₂ :)
  have hsub : Primrec fun q : α × ℕ =>
      substitute q.1.1.2.images (q.1.1.1.1.1.mirrorAt q.1.1.1.2.1 q.2).2 :=
    (primrec_substitute.comp (primrec_vertexImages.comp (hW.comp hz')) (snd.comp hm) :)
  have hQ : Primrec fun q : α × ℕ => q.1.1.1.1.2.pres q.1.1.1.2.2 :=
    (primrec_pres.comp (hA'.comp hz') (hw.comp hz') :)
  have hconj : Primrec fun q : α × ℕ => conjTest (q.1.1.1.1.2.pres q.1.1.1.2.2)
      (substitute q.1.1.2.images (q.1.1.1.1.1.mirrorAt q.1.1.1.2.1 q.2).2)
      (q.1.1.1.1.2.mirrorAt q.1.1.1.2.2 (q.1.1.2.mirrorWitness q.2).1).2
      (q.1.1.2.mirrorWitness q.2).2 :=
    (primrec_conjTest.comp ((hQ.pair (hsub.pair (snd.comp hm'))).pair (snd.comp hM)) :)
  have hlt : Primrec fun q : α × ℕ =>
      decide ((q.1.1.2.mirrorWitness q.2).1 < (q.1.1.1.1.2.mirrors q.1.1.1.2.2).length) :=
    (Primrec.nat_lt.decide.comp (fst.comp hM)
      (list_length.comp (primrec_mirrors.comp (hA'.comp hz') (hw.comp hz'))) :)
  have hmir : Primrec fun q : α × ℕ =>
      decide ((q.1.1.2.mirrorWitness q.2).1 < (q.1.1.1.1.2.mirrors q.1.1.1.2.2).length) &&
        q.1.2.1.2.any (fun p => decide (p = ((q.1.1.1.1.1.mirrorAt q.1.1.1.2.1 q.2).1,
          (q.1.1.1.1.2.mirrorAt q.1.1.1.2.2 (q.1.1.2.mirrorWitness q.2).1).1))) &&
        conjTest (q.1.1.1.1.2.pres q.1.1.1.2.2)
          (substitute q.1.1.2.images (q.1.1.1.1.1.mirrorAt q.1.1.1.2.1 q.2).2)
          (q.1.1.1.1.2.mirrorAt q.1.1.1.2.2 (q.1.1.2.mirrorWitness q.2).1).2
          (q.1.1.2.mirrorWitness q.2).2 :=
    (Primrec.and.comp (Primrec.and.comp hlt hin) hconj :)
  have hnm : Primrec fun z : α => (z.1.1.1.1.mirrors z.1.1.2.1).length :=
    (list_length.comp (primrec_mirrors.comp hA hv) :)
  have hmirrors : Primrec fun z : α =>
      (List.range (z.1.1.1.1.mirrors z.1.1.2.1).length).all fun i =>
        decide ((z.1.2.mirrorWitness i).1 < (z.1.1.1.2.mirrors z.1.1.2.2).length) &&
          z.2.1.2.any (fun p => decide (p = ((z.1.1.1.1.mirrorAt z.1.1.2.1 i).1,
            (z.1.1.1.2.mirrorAt z.1.1.2.2 (z.1.2.mirrorWitness i).1).1))) &&
          conjTest (z.1.1.1.2.pres z.1.1.2.2)
            (substitute z.1.2.images (z.1.1.1.1.mirrorAt z.1.1.2.1 i).2)
            (z.1.1.1.2.mirrorAt z.1.1.2.2 (z.1.2.mirrorWitness i).1).2
            (z.1.2.mirrorWitness i).2 :=
    (primrec_all_range hnm hmir.to₂ :)
  have hlies : Primrec fun z : α => liesTest (z.1.1.1.1.pres z.1.1.2.1)
      (z.1.1.1.2.pres z.1.1.2.2) z.2.2 z.1.2.images z.1.2.2.2.2.1 :=
    (primrec_liesTest.comp ((((primrec_pres.comp hA hv).pair (primrec_pres.comp hA' hw)).pair
      ((snd.comp (snd (α := VertexArgs) (β := Member × Option (List GenWord)))).pair
        (primrec_vertexImages.comp hW))).pair
      (fst.comp (snd.comp (snd.comp (snd.comp hW))))) :)
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp hends heval) hfam) hmirrors) hlies).of_eq fun _ => rfl

/-- The data, the parameters of the search, a choice and a witness. -/
private abbrev GraphArgs : Type :=
  ((GraphData × GraphData) × (EndsCode × MemberTable × LiesTable) × Choice) × GraphWitness

/-- The word map of a choice is primitive recursive. -/
private theorem primrec_liesAt : Primrec fun q : (LiesTable × Choice) × ℕ =>
    liesAt q.1.1 q.1.2 q.2 :=
  (list_getD none).comp ((list_getD []).comp ((list_getD []).comp (fst.comp fst) snd)
    ((list_getD 0).comp (fst.comp (snd.comp fst)) snd))
    ((list_getD 0).comp (snd.comp (snd.comp fst)) snd)

/-- The member of a choice is primitive recursive. -/
private theorem primrec_memberAt : Primrec fun q : (MemberTable × Choice) × ℕ =>
    memberAt q.1.1 q.1.2 q.2 :=
  (list_getD ((((0, []), []), []) : Member)).comp
    ((list_getD []).comp ((list_getD []).comp (fst.comp fst) snd)
      ((list_getD 0).comp (fst.comp (snd.comp fst)) snd))
    ((list_getD 0).comp (snd.comp (snd.comp fst)) snd)

variable {β : Type} [Primcodable β] {f : β → GraphArgs}

/-- The two vertices with a witness, found from a place. -/
private theorem primrec_vertexArgs {g : β → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun b => (((f b).1.1, g b, (f b).1.2.2.1.getD (g b) 0), (f b).2.vertexAt (g b)) :=
  ((fst.comp (fst.comp hf)).pair (hg.pair
    ((list_getD 0).comp (fst.comp (snd.comp (snd.comp (fst.comp hf)))) hg))).pair
    ((list_getD _).comp (fst.comp (snd.comp (snd.comp hf))) hg)

/-- The test at a vertex is primitive recursive. -/
private theorem primrec_vertexPartTest : Primrec fun q : GraphArgs × ℕ =>
    vertexPartTest q.1.1.1.1 q.1.1.1.2 q.1.1.2.1.1 q.1.1.2.1.2.1 q.1.1.2.1.2.2 q.1.1.2.2
      q.1.2 q.2 := by
  have hf : Primrec fun q : GraphArgs × ℕ => q.1 := fst
  have hi : Primrec fun q : GraphArgs × ℕ => q.2 := snd
  have hV := primrec_vertexArgs hf hi
  have hP : Primrec fun q : GraphArgs × ℕ => q.1.1.2.1 := fst.comp (snd.comp (fst.comp hf))
  have hc : Primrec fun q : GraphArgs × ℕ => q.1.1.2.2 := snd.comp (snd.comp (fst.comp hf))
  have hA : Primrec fun q : GraphArgs × ℕ => q.1.1.1.1 := fst.comp (fst.comp (fst.comp hf))
  have hA' : Primrec fun q : GraphArgs × ℕ => q.1.1.1.2 := snd.comp (fst.comp (fst.comp hf))
  have htab : Primrec fun q : GraphArgs × ℕ => memberAt q.1.1.2.1.2.1 q.1.1.2.2 q.2 :=
    (primrec_memberAt.comp (((fst.comp (snd.comp hP)).pair hc).pair hi) :)
  have hL : Primrec fun q : GraphArgs × ℕ => liesAt q.1.1.2.1.2.2 q.1.1.2.2 q.2 :=
    (primrec_liesAt.comp (((snd.comp (snd.comp hP)).pair hc).pair hi) :)
  have habs : Primrec fun q : GraphArgs × ℕ => isAbsorbing q.1.1.2.1.1 q.2 :=
    (primrec_isAbsorbing.comp (fst.comp hP) hi :)
  have hmemb : Primrec fun q : GraphArgs × ℕ => memberTest q.1.1.1.1 q.1.1.1.2 q.2
      (q.1.1.2.2.1.getD q.2 0) (q.1.2.vertexAt q.2) (memberAt q.1.1.2.1.2.1 q.1.1.2.2 q.2)
      (liesAt q.1.1.2.1.2.2 q.1.1.2.2 q.2) :=
    (primrec_memberTest.comp (hV.pair (htab.pair hL)) :)
  have hor : Primrec fun q : GraphArgs × ℕ => isAbsorbing q.1.1.2.1.1 q.2 ||
      memberTest q.1.1.1.1 q.1.1.1.2 q.2
        (q.1.1.2.2.1.getD q.2 0) (q.1.2.vertexAt q.2) (memberAt q.1.1.2.1.2.1 q.1.1.2.2 q.2)
        (liesAt q.1.1.2.1.2.2 q.1.1.2.2 q.2) :=
    (Primrec.or.comp habs hmemb :)
  have hrange : Primrec fun q : GraphArgs × ℕ => List.range (q.1.1.1.1.pres q.2).1 :=
    (list_range.comp (fst.comp (primrec_pres.comp hA hi)) :)
  have hz : Primrec fun p : (GraphArgs × ℕ) × ℕ => p.1 := fst
  have hk : Primrec fun p : (GraphArgs × ℕ) × ℕ => p.2 := snd
  have hu : Primrec fun p : (GraphArgs × ℕ) × ℕ => substitute
      (p.1.1.1.1.2.inclWords (p.1.1.1.2.2.1.getD p.1.2 0))
      ((p.1.1.2.vertexAt p.1.2).images.getD p.2 []) :=
    (primrec_substitute.comp
      (primrec_inclWords.comp (hA'.comp hz)
        ((list_getD 0).comp (fst.comp (hc.comp hz)) (hi.comp hz)))
      ((list_getD []).comp (primrec_vertexImages.comp (snd.comp (hV.comp hz))) hk) :)
  have hus : Primrec fun q : GraphArgs × ℕ =>
      (List.range (q.1.1.1.1.pres q.2).1).map fun k => substitute
        (q.1.1.1.2.inclWords (q.1.1.2.2.1.getD q.2 0)) ((q.1.2.vertexAt q.2).images.getD k []) :=
    (list_map hrange hu.to₂ :)
  have hwords : Primrec fun q : GraphArgs × ℕ => q.1.2.words :=
    (fst.comp (fst.comp (fst.comp (fst.comp (snd.comp hf)))) :)
  have hv : Primrec fun p : (GraphArgs × ℕ) × ℕ =>
      substitute p.1.1.2.words ((p.1.1.1.1.1.inclWords p.1.2).getD p.2 []) :=
    (primrec_substitute.comp (hwords.comp hz)
      ((list_getD []).comp (primrec_inclWords.comp (hA.comp hz) (hi.comp hz)) hk) :)
  have hvs : Primrec fun q : GraphArgs × ℕ => (List.range (q.1.1.1.1.pres q.2).1).map fun k =>
      substitute q.1.2.words ((q.1.1.1.1.inclWords q.2).getD k []) :=
    (list_map hrange hv.to₂ :)
  have hQ : Primrec fun q : GraphArgs × ℕ => q.1.1.1.2.whole := fst.comp (fst.comp hA')
  have hq : Primrec fun q : GraphArgs × ℕ => (q.1.2.vertexAt q.2).2.2.2.2 :=
    (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hV)))) :)
  exact (Primrec.and.comp (Primrec.and.comp (primrec_vertexTest.comp hV :) hor)
    (primrec_conjImagesTest.comp ((hQ.pair (hus.pair hvs)).pair hq) :)).of_eq fun _ => rfl

section Place

variable {p : β → ℕ × ℕ} (hf : Primrec f) (hp : Primrec p)

include hf hp

/-- The test of an end of a glue is primitive recursive. -/
private theorem primrec_glueEndTest {e : β → ℕ} (he : Primrec e) : Primrec fun b =>
    glueEndTest (f b).1.1.1 (f b).1.1.2 (f b).1.2.1.1 (f b).1.2.2 (f b).2 (p b) (e b) := by
  have hV := primrec_vertexArgs hf (fst.comp hp)
  have hA : Primrec fun b => (f b).1.1.1 := fst.comp (fst.comp (fst.comp hf))
  have h1 : Primrec fun b => decide ((p b).1 < (f b).1.2.1.1.1.length) :=
    (Primrec.nat_lt.decide.comp (fst.comp hp)
      (list_length.comp (fst.comp (fst.comp (fst.comp (snd.comp (fst.comp hf)))))) :)
  have h2 : Primrec fun b => decide ((p b).2 < ((f b).1.1.1.ends (p b).1).length) :=
    (Primrec.nat_lt.decide.comp (snd.comp hp)
      (list_length.comp (primrec_ends.comp hA (fst.comp hp))) :)
  have h3 : Primrec fun b => decide (((f b).1.1.1.endAt (p b).1 (p b).2).1 = e b) :=
    (Primrec.eq.decide.comp
      (fst.comp (primrec_endAt.comp (hA.pair ((fst.comp hp).pair (snd.comp hp))))) he :)
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp h1 h2) h3)
    (primrec_vertexEndTest.comp (hV.pair (snd.comp hp)) :)).of_eq fun _ => rfl

/-- The number of the image at a place is primitive recursive. -/
private theorem primrec_imageNumber : Primrec fun b =>
    imageNumber (f b).1.1.2 (f b).1.2.2 (f b).2 (p b) := by
  have hV := primrec_vertexArgs hf (fst.comp hp)
  have hA' : Primrec fun b => (f b).1.1.2 := snd.comp (fst.comp (fst.comp hf))
  have hj := fst.comp (fst.comp (primrec_endWitness.comp (snd.comp hV) (snd.comp hp)))
  exact (fst.comp (primrec_endAt.comp (hA'.pair ((snd.comp (snd.comp (fst.comp hV))).pair hj)))
    ).of_eq fun _ => rfl

/-- The matrix at a place is primitive recursive. -/
private theorem primrec_placeConstants : Primrec fun b => placeConstants (f b).2 (p b) :=
  (snd.comp (fst.comp (primrec_endWitness.comp (snd.comp (primrec_vertexArgs hf (fst.comp hp)))
    (snd.comp hp)))).of_eq fun _ => rfl

/-- The conjugators at a place are primitive recursive. -/
private theorem primrec_placeWord : Primrec fun b =>
    placeWord (f b).1.1.2 (f b).1.2.2 (f b).2 (p b) := by
  have hV := primrec_vertexArgs hf (fst.comp hp)
  have hA' : Primrec fun b => (f b).1.1.2 := snd.comp (fst.comp (fst.comp hf))
  have h1 := fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hV)))))
  have h2 := primrec_substitute.comp
    (primrec_inclWords.comp hA' (snd.comp (snd.comp (fst.comp hV))))
    (fst.comp (snd.comp (primrec_endWitness.comp (snd.comp hV) (snd.comp hp))))
  exact (list_append.comp h1 h2).of_eq fun _ => rfl

end Place

/-- The test at a glue is primitive recursive. -/
private theorem primrec_gluePartTest : Primrec fun q : GraphArgs × ℕ =>
    gluePartTest q.1.1.1.1 q.1.1.1.2 q.1.1.2.1.1 q.1.1.2.2 q.1.2 q.2 := by
  have hf : Primrec fun q : GraphArgs × ℕ => q.1 := fst
  have hi : Primrec fun q : GraphArgs × ℕ => q.2 := snd
  have hA : Primrec fun q : GraphArgs × ℕ => q.1.1.1.1 := fst.comp (fst.comp (fst.comp hf))
  have hA' : Primrec fun q : GraphArgs × ℕ => q.1.1.1.2 := snd.comp (fst.comp (fst.comp hf))
  have hG : Primrec fun q : GraphArgs × ℕ => q.1.2.glueWitness q.2 :=
    (list_getD _).comp (snd.comp (snd.comp (snd.comp hf))) hi
  have hp1 : Primrec fun q : GraphArgs × ℕ => (q.1.2.glueWitness q.2).1.1 :=
    (fst.comp (fst.comp hG) :)
  have hp2 : Primrec fun q : GraphArgs × ℕ => (q.1.2.glueWitness q.2).1.2.1 :=
    (fst.comp (snd.comp (fst.comp hG)) :)
  have hi' : Primrec fun q : GraphArgs × ℕ => (q.1.2.glueWitness q.2).1.2.2 :=
    (snd.comp (snd.comp (fst.comp hG)) :)
  have hg : Primrec fun q : GraphArgs × ℕ => q.1.1.1.1.glueAt q.2 :=
    (primrec_glueAt.comp hA hi :)
  have hg' : Primrec fun q : GraphArgs × ℕ => q.1.1.1.2.glueAt (q.1.2.glueWitness q.2).1.2.2 :=
    (primrec_glueAt.comp hA' hi' :)
  have h1 := primrec_glueEndTest hf hp1 (fst.comp (fst.comp (fst.comp hg)))
  have h2 := primrec_glueEndTest hf hp2 (snd.comp (fst.comp (fst.comp hg)))
  have hlen : Primrec fun q : GraphArgs × ℕ => q.1.1.1.2.glues.length :=
    (list_length.comp (snd.comp (snd.comp hA')) :)
  have h3 : Primrec fun q : GraphArgs × ℕ =>
      decide ((q.1.2.glueWitness q.2).1.2.2 < q.1.1.1.2.glues.length) :=
    (Primrec.nat_lt.decide.comp hi' hlen :)
  have h4 := Primrec.eq.decide.comp (fst.comp (fst.comp hg'))
    ((primrec_imageNumber hf hp1).pair (primrec_imageNumber hf hp2))
  have h5 := Primrec.eq.decide.comp
    (primrec_mulConstants.comp (snd.comp (fst.comp hg')) (primrec_placeConstants hf hp1))
    (primrec_mulConstants.comp (primrec_placeConstants hf hp2) (snd.comp (fst.comp hg)))
  have hwords : Primrec fun q : GraphArgs × ℕ => q.1.2.words :=
    (fst.comp (fst.comp (fst.comp (fst.comp (snd.comp hf)))) :)
  have hrel : Primrec fun q : GraphArgs × ℕ =>
      glueRelator q.1.1.1.1 q.1.1.1.2 q.1.1.2.2 q.1.2 q.2 :=
    (list_append.comp (primrec_substitute.comp hwords (snd.comp hg))
      (NormalSurfaces.Conjugacy.primrec_invRev.comp (list_append.comp
        (list_append.comp (primrec_placeWord hf hp1) (snd.comp hg'))
        (NormalSurfaces.Conjugacy.primrec_invRev.comp (primrec_placeWord hf hp2))))).of_eq
      fun _ => rfl
  have hQ : Primrec fun q : GraphArgs × ℕ => q.1.1.1.2.whole := fst.comp (fst.comp hA')
  have h6 : Primrec fun q : GraphArgs × ℕ => isTrivialWord q.1.1.1.2.whole
      (glueRelator q.1.1.1.1 q.1.1.1.2 q.1.1.2.2 q.1.2 q.2) (q.1.2.glueWitness q.2).2 :=
    (primrec_isTrivialWord.comp (hQ.pair (hrel.pair (snd.comp hG))) :)
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp h1 h2) h3) h4) h5) h6).of_eq fun _ => rfl

/-- **The test of a witness of an isomorphism in a choice is primitive recursive.** -/
theorem primrec_witnessTest :
    Primrec fun z : ((GraphData × GraphData) × (EndsCode × MemberTable × LiesTable) × Choice) ×
        GraphWitness =>
      witnessTest z.1.1.1 z.1.1.2 z.1.2.1.1 z.1.2.1.2.1 z.1.2.1.2.2 z.1.2.2 z.2 := by
  have hA : Primrec fun z : GraphArgs => z.1.1.1 := fst.comp (fst.comp fst)
  have hA' : Primrec fun z : GraphArgs => z.1.1.2 := snd.comp (fst.comp fst)
  have hiso : Primrec fun z : GraphArgs => isoTest z.1.1.1.whole z.1.1.2.whole z.2.1 :=
    (primrec_isoTest.comp (((fst.comp (fst.comp hA)).pair (fst.comp (fst.comp hA'))).pair
      (fst.comp (snd (α := (GraphData × GraphData) × (EndsCode × MemberTable × LiesTable) ×
        Choice) (β := GraphWitness)))) :)
  have hlen : Primrec fun z : GraphArgs => z.1.1.1.glues.length :=
    (list_length.comp (snd.comp (snd.comp hA)) :)
  have hlen' : Primrec fun z : GraphArgs => z.1.1.2.glues.length :=
    (list_length.comp (snd.comp (snd.comp hA')) :)
  have heq : Primrec fun z : GraphArgs =>
      decide (z.1.1.1.glues.length = z.1.1.2.glues.length) :=
    (Primrec.eq.decide.comp hlen hlen' :)
  have hT : Primrec fun z : GraphArgs => z.1.2.1.1.1.length :=
    list_length.comp (fst.comp (fst.comp (fst.comp (snd.comp fst))))
  have hverts : Primrec fun z : GraphArgs => (List.range z.1.2.1.1.1.length).all
      (vertexPartTest z.1.1.1 z.1.1.2 z.1.2.1.1 z.1.2.1.2.1 z.1.2.1.2.2 z.1.2.2 z.2) :=
    (primrec_all_range hT primrec_vertexPartTest.to₂ :)
  have hglues : Primrec fun z : GraphArgs => (List.range z.1.1.1.glues.length).all
      (gluePartTest z.1.1.1 z.1.1.2 z.1.2.1.1 z.1.2.2 z.2) :=
    (primrec_all_range hlen primrec_gluePartTest.to₂ :)
  have hz : Primrec fun q : (GraphArgs × ℕ) × ℕ => q.1.1.2 := snd.comp (fst.comp fst)
  have hi : Primrec fun q : (GraphArgs × ℕ) × ℕ => q.1.2 := snd.comp fst
  have hj : Primrec fun q : (GraphArgs × ℕ) × ℕ => q.2 := snd
  have hG : ∀ {g : (GraphArgs × ℕ) × ℕ → ℕ}, Primrec g →
      Primrec fun q : (GraphArgs × ℕ) × ℕ => (q.1.1.2.glueWitness (g q)).1.2.2 := fun hg =>
    snd.comp (snd.comp (fst.comp ((list_getD _).comp (snd.comp (snd.comp hz)) hg)))
  have hpair : Primrec fun q : (GraphArgs × ℕ) × ℕ => decide (q.1.2 = q.2) ||
      !decide ((q.1.1.2.glueWitness q.1.2).1.2.2 = (q.1.1.2.glueWitness q.2).1.2.2) :=
    Primrec.or.comp (Primrec.eq.decide.comp hi hj)
      (Primrec.not.comp (Primrec.eq.decide.comp (hG hi) (hG hj)))
  have hlenq : Primrec fun q : GraphArgs × ℕ => q.1.1.1.1.glues.length := hlen.comp fst
  have hrow : Primrec fun q : GraphArgs × ℕ => (List.range q.1.1.1.1.glues.length).all fun j =>
      decide (q.2 = j) ||
        !decide ((q.1.2.glueWitness q.2).1.2.2 = (q.1.2.glueWitness j).1.2.2) :=
    (primrec_all_range hlenq hpair.to₂ :)
  have hinj : Primrec fun z : GraphArgs => (List.range z.1.1.1.glues.length).all fun i =>
      (List.range z.1.1.1.glues.length).all fun j =>
        decide (i = j) || !decide ((z.2.glueWitness i).1.2.2 = (z.2.glueWitness j).1.2.2) :=
    (primrec_all_range hlen hrow.to₂ :)
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hiso heq)
    hverts) hglues) hinj).of_eq fun _ => rfl

end GraphData

end LowDimensionalTopology
