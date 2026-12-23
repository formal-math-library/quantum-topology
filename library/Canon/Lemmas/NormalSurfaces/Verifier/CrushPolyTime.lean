/-
Crushing on lists in polynomial time.
-/
import Canon.Lemmas.Complexity.PolyTime.IntDet
import Canon.Lemmas.NormalSurfaces.Decide.CrushList
import Canon.Lemmas.NormalSurfaces.Verifier.ListTests

/-!
# Crushing in polynomial time

A walk along a chain reads every number it holds from the list of the gluing, so its states are no
larger than five copies of that list, and crushing on lists is computed in polynomial time.

## Main results

* `NormalSurfaces.polyTime_crushList`: crushing on lists.

This file contains lemmas and auxiliary definitions only.
-/

open Complexity Complexity.PCode NormalSurface

namespace NormalSurfaces

variable {α : Type} [PCode α] {c x : α → List ℕ} {t a b u k : α → ℕ}

/-- The type of the squares in a tetrahedron is read in polynomial time. -/
theorem polyTime_squareAt (hx : PolyTime x) (ht : PolyTime t) :
    PolyTime fun q => squareAt (x q) (t q) := by
  have h : ∀ k, PolyTime fun q => !(coordAt (x q) (t q) k == 0) := fun k =>
    (polyTime_natBeq (polyTime_coordAt hx ht (polyTime_const k)) (polyTime_const 0)).bnot
  exact PolyTime.bif (h 4) (polyTime_const 1)
    (PolyTime.bif (h 5) (polyTime_const 2)
        (PolyTime.bif (h 6) (polyTime_const 3) (polyTime_const 0)))

/-- The paired face is read in polynomial time. -/
theorem polyTime_mateNat (hk : PolyTime k) (ha : PolyTime a) :
    PolyTime fun q => mateNat (k q) (a q) :=
  polyTime_getD_nat (polyTime_const _) (((polyTime_const 4).mul hk).add ha)

/-- The exchange of two numbers is computed in polynomial time. -/
theorem polyTime_swapNat (ha : PolyTime a) (hb : PolyTime b) (hu : PolyTime u) :
    PolyTime fun q => swapNat (a q) (b q) (u q) :=
  PolyTime.bif (polyTime_natBeq hu ha) hb (PolyTime.bif (polyTime_natBeq hu hb) ha hu)

/-- A step along a chain is computed in polynomial time. -/
theorem polyTime_walkStep {p : α → ChainPosition} (hc : PolyTime c) (hx : PolyTime x)
    (hp : PolyTime p) : PolyTime fun q => walkStep (c q) (x q) (p q) := by
  have hk := polyTime_squareAt hx hp.fst
  have hm := polyTime_mateNat hk hp.snd.fst
  exact PolyTime.bif (polyTime_natBeq hk (polyTime_const 0)) hp
    ((polyTime_partnerAt hc hp.fst hm).prodMk ((polyTime_partnerFaceAt hc hp.fst hm).prodMk
      (PolyTime.map (polyTime_imageAt (hc.comp PolyTime.fst') (hp.fst.comp PolyTime.fst')
        (hm.comp PolyTime.fst') (polyTime_swapNat (hp.snd.fst.comp PolyTime.fst')
          (hm.comp PolyTime.fst') PolyTime.snd')) hp.snd.snd)))

/-- The states of a walk hold at most six numbers read from the list of the gluing. -/
def IsReadPosition (c : List ℕ) (p : ChainPosition) : Prop :=
  size p.1 ≤ size c ∧ size p.2.1 ≤ size c ∧ p.2.2.length ≤ 4 ∧ ∀ v ∈ p.2.2, size v ≤ size c

/-- The size of a state of a walk. -/
theorem IsReadPosition.size_le {c : List ℕ} {p : ChainPosition} (h : IsReadPosition c p) :
    size p ≤ 6 * size c + 4 := by
  have h₁ := (IntDet.size_list_le p.2.2 _ h.2.2.2).trans (Nat.mul_le_mul_right _ h.2.2.1)
  have h₂ := h.1
  have h₃ := h.2.1
  rw [size_prod, size_prod]
  omega

/-- The end of a walk is computed in polynomial time. -/
theorem polyTime_walkEnd (hc : PolyTime c) (hx : PolyTime x) (ht : PolyTime t) (ha : PolyTime a)
    (hle : ∀ q, (c q).headI ≤ (c q).length) :
    PolyTime fun q => walkEnd (c q) (x q) (t q) (a q) := by
  have hn := polyTime_unary_headI hc hle
  have hsteps : PolyTime fun q => List.replicate (4 * (c q).headI + 1) () :=
    ((hn.append (hn.append (hn.append hn))).append (polyTime_const [()])).congr fun q => by
      change _ ++ List.replicate 1 () = _
      simp only [List.replicate_append_replicate]
      congr 1
      omega
  have hinit := (polyTime_partnerAt hc ht ha).prodMk ((polyTime_partnerFaceAt hc ht ha).prodMk
    (PolyTime.map (g := fun q v => imageAt (c q) (t q) (a q) v)
      (polyTime_imageAt (hc.comp PolyTime.fst') (ht.comp PolyTime.fst') (ha.comp PolyTime.fst')
        PolyTime.snd') (polyTime_const (List.range 4))))
  obtain ⟨q, hq⟩ := hc.size_le
  refine polyTime_iterate_of_invariant (f := fun v p => walkStep (c v) (x v) p)
    (polyTime_walkStep (hc.comp PolyTime.fst') (hx.comp PolyTime.fst') PolyTime.snd')
    hinit hsteps (fun v _ p => IsReadPosition (c v) p) (6 * q + 4) (fun v => ?_) ?_ ?_
  · refine ⟨size_getD_le _ _, size_getD_le _ _, by simp, fun w hw => ?_⟩
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hw
    exact size_getD_le _ _
  · intro v i p _ hp
    rw [walkStep]
    cases squareAt (x v) p.1 == 0
    · refine ⟨size_getD_le _ _, size_getD_le _ _, by simpa using hp.2.2.1, fun w hw => ?_⟩
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hw
      exact size_getD_le _ _
    · exact hp
  · intro v i p _ hp
    have := hp.size_le
    have := hq v
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
    omega

/-- **Crushing on lists is computed in polynomial time.** -/
theorem polyTime_crushList (hc : PolyTime c) (hx : PolyTime x)
    (hle : ∀ q, (c q).headI ≤ (c q).length) :
    PolyTime fun q => crushList (c q) (x q) := by
  have hs : PolyTime fun q => survivorList (c q) (x q) :=
    PolyTime.filter ((polyTime_squareAt (hx.comp PolyTime.fst') PolyTime.snd').natEq
      (polyTime_const 0)) (PolyTime.listRange (polyTime_unary_headI hc hle))
  -- the variables are `(q, t), a`
  have hq : PolyTime fun r : (α × ℕ) × ℕ => r.1.1 := PolyTime.fst'.comp PolyTime.fst'
  have hend := polyTime_walkEnd (hc.comp hq) (hx.comp hq)
    (PolyTime.snd'.comp (PolyTime.fst' (α := α × ℕ) (β := ℕ))) PolyTime.snd' fun r => hle r.1.1
  have hentry : PolyTime fun r : (α × ℕ) × ℕ =>
      crushEntry (c r.1.1) (x r.1.1) r.1.2 r.2 :=
    (polyTime_const 1).cons
      ((polyTime_idxOf (PolyTime.fst'.natEq PolyTime.snd') (hs.comp hq) hend.fst).cons
      (hend.snd.fst.cons hend.snd.snd))
  exact hs.natLength.cons
    (PolyTime.flatMap (g := fun q t => (List.range 4).flatMap fun a =>
        crushEntry (c q) (x q) t a)
      (PolyTime.flatMap (g := fun (r : α × ℕ) a => crushEntry (c r.1) (x r.1) r.2 a)
        hentry (polyTime_const (List.range 4))) hs)

end NormalSurfaces
