/-
The octagon subdivision on lists in polynomial time.
-/
import Canon.Lemmas.Complexity.PolyTime.NatDiv
import Canon.Lemmas.NormalSurfaces.Verifier.CrushPolyTime
import Canon.Lemmas.NormalSurfaces.Verifier.SubdivideList

/-!
# The octagon subdivision in polynomial time

Each face of the subdivided gluing takes a fixed number of readings of the list of the gluing,
and there are four times seven more faces than before, so the subdivision on lists is computed in
polynomial time.

## Main results

* `NormalSurfaces.polyTime_subdivideList`: subdividing on lists.
-/

open Complexity Complexity.PCode NormalSurface

namespace NormalSurfaces

variable {α : Type} [PCode α] {c : α → List ℕ} {n t p T a u v k : α → ℕ}

/-- The renaming that a number stands for is computed in polynomial time. -/
theorem polyTime_cornerNat (hp : PolyTime p) (hu : PolyTime u) :
    PolyTime fun x => cornerNat (p x) (u x) :=
  polyTime_swapNat (polyTime_const 0) (hp.natMod (polyTime_const 4))
    (polyTime_swapNat (polyTime_const 1)
      ((polyTime_const 1).add ((hp.natDiv (polyTime_const 4)).natMod (polyTime_const 3)))
      (polyTime_swapNat (polyTime_const 2)
        ((polyTime_const 2).add ((hp.natDiv (polyTime_const 12)).natMod (polyTime_const 2))) hu))

/-- The inverse of the renaming is computed in polynomial time. -/
theorem polyTime_cornerInvNat (hp : PolyTime p) (hu : PolyTime u) :
    PolyTime fun x => cornerInvNat (p x) (u x) :=
  polyTime_swapNat (polyTime_const 2)
    ((polyTime_const 2).add ((hp.natDiv (polyTime_const 12)).natMod (polyTime_const 2)))
    (polyTime_swapNat (polyTime_const 1)
      ((polyTime_const 1).add ((hp.natDiv (polyTime_const 4)).natMod (polyTime_const 3)))
      (polyTime_swapNat (polyTime_const 0) (hp.natMod (polyTime_const 4)) hu))

/-- The numbers of the eight are computed in polynomial time. -/
theorem polyTime_cellNat (hn : PolyTime n) (ht : PolyTime t) (hk : PolyTime k) :
    PolyTime fun x => cellNat (n x) (t x) (k x) :=
  PolyTime.bif (polyTime_natBeq hk (polyTime_const 0)) ht
    (hn.add (hk.natSub (polyTime_const 1)))

/-- The place among the eight is computed in polynomial time. -/
theorem polyTime_cellAt (hn : PolyTime n) (ht : PolyTime t) (hT : PolyTime T) :
    PolyTime fun x => cellAt (n x) (t x) (T x) :=
  PolyTime.bif (polyTime_natBeq hT ht) (polyTime_const 0)
    ((hT.add (polyTime_const 1)).natSub hn)

/-- A corner in the new labels is computed in polynomial time. -/
theorem polyTime_frameNat (ht : PolyTime t) (hp : PolyTime p) (hT : PolyTime T) (hu : PolyTime u) :
    PolyTime fun x => frameNat (t x) (p x) (T x) (u x) :=
  PolyTime.bif (polyTime_natBeq hT ht) (polyTime_cornerInvNat hp hu) hu

/-- A corner in the old labels is computed in polynomial time. -/
theorem polyTime_unframeNat (ht : PolyTime t) (hp : PolyTime p) (hT : PolyTime T)
    (hu : PolyTime u) : PolyTime fun x => unframeNat (t x) (p x) (T x) (u x) :=
  PolyTime.bif (polyTime_natBeq hT ht) (polyTime_cornerNat hp hu) hu

/-- A face among the eight is computed in polynomial time. -/
theorem polyTime_innerEntry (hn : PolyTime n) (ht : PolyTime t) (ha : PolyTime a)
    (hv : PolyTime v) : PolyTime fun x => innerEntry (n x) (t x) (a x) (v x) := by
  have hb := (hv.natSub (polyTime_const 1)).natMod (polyTime_const 4)
  exact (polyTime_const 1).cons ((polyTime_cellNat hn ht
    ((hv.natSub (polyTime_const 1)).natDiv (polyTime_const 4))).cons (hb.cons
      (PolyTime.map (polyTime_swapNat (ha.comp PolyTime.fst') (hb.comp PolyTime.fst')
        PolyTime.snd') (polyTime_const (List.range 4)))))

/-- A face from an old one is computed in polynomial time. -/
theorem polyTime_outerEntry (hc : PolyTime c) (ht : PolyTime t) (hp : PolyTime p)
    (hT : PolyTime T) (ha : PolyTime a) :
    PolyTime fun x => outerEntry (c x) (t x) (p x) (T x) (a x) := by
  have hP := polyTime_partnerAt hc hT ha
  have hB := polyTime_partnerFaceAt hc hT ha
  exact (polyTime_const 1).cons ((PolyTime.bif (polyTime_natBeq hP ht)
    (polyTime_cellNat (polyTime_headI hc) ht
      ((polyTime_const 3).natSub (polyTime_cornerInvNat hp hB))) hP).cons
    ((polyTime_frameNat ht hp hP hB).cons
      (PolyTime.map (polyTime_frameNat (ht.comp PolyTime.fst') (hp.comp PolyTime.fst')
        (hP.comp PolyTime.fst') (polyTime_imageAt (hc.comp PolyTime.fst') (hT.comp PolyTime.fst')
          (ha.comp PolyTime.fst') (polyTime_unframeNat (ht.comp PolyTime.fst')
            (hp.comp PolyTime.fst') (hT.comp PolyTime.fst') PolyTime.snd')))
        (polyTime_const (List.range 4)))))

/-- A face of the subdivision is computed in polynomial time. -/
theorem polyTime_subdivideEntry (hc : PolyTime c) (ht : PolyTime t) (hp : PolyTime p)
    (hT : PolyTime T) (ha : PolyTime a) :
    PolyTime fun x => subdivideEntry (c x) (t x) (p x) (T x) (a x) := by
  have hn := polyTime_headI hc
  have hv : PolyTime fun x => neighbourNat (cellAt (c x).headI (t x) (T x)) (a x) :=
    polyTime_getD_nat (polyTime_const _)
      (((polyTime_const 4).mul (polyTime_cellAt hn ht hT)).add ha)
  exact PolyTime.bif
      ((PolyTime.bif (polyTime_natBeq hT ht) (polyTime_const true) (hn.natLE hT)).congr
      fun x => by cases T x == t x <;> rfl)
    (PolyTime.bif (polyTime_natBeq hv (polyTime_const 0))
      (polyTime_outerEntry hc ht hp ht (polyTime_cornerNat hp ha))
      (polyTime_innerEntry hn ht ha hv))
    (polyTime_outerEntry hc ht hp hT ha)

/-- **Subdividing on lists is computed in polynomial time.** -/
theorem polyTime_subdivideList (hc : PolyTime c) (ht : PolyTime t) (hp : PolyTime p)
    (hle : ∀ x, (c x).headI ≤ (c x).length) :
    PolyTime fun x => subdivideList (c x) (t x) (p x) := by
  have hrange : PolyTime fun x => List.range ((c x).headI + 7) :=
    PolyTime.listRange (((polyTime_unary_headI hc hle).append
      (polyTime_const (List.replicate 7 ()))).congr fun x => List.replicate_append_replicate ..)
  -- the variables are `(x, T), a`
  have hx : PolyTime fun r : (α × ℕ) × ℕ => r.1.1 := PolyTime.fst'.comp PolyTime.fst'
  exact ((polyTime_headI hc).add (polyTime_const 7)).cons
    (PolyTime.flatMap (g := fun x T => (List.range 4).flatMap fun a =>
        subdivideEntry (c x) (t x) (p x) T a)
      (PolyTime.flatMap (g := fun (r : α × ℕ) a => subdivideEntry (c r.1) (t r.1) (p r.1) r.2 a)
        (polyTime_subdivideEntry (hc.comp hx) (ht.comp hx) (hp.comp hx)
          (PolyTime.snd'.comp PolyTime.fst') PolyTime.snd') (polyTime_const (List.range 4)))
      hrange)

end NormalSurfaces
