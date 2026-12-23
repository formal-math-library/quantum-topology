/-
Marked ends given by words, and the words of glued ends.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.Ends
import Canon.Lemmas.LowDimensionalTopology.Presentation.Basic
import Canon.Lemmas.Computability.WordPrimrec
import Mathlib.Tactic.Group

/-!
# Marked ends given by words

A toral end is marked by two commuting elements, an annular end by an element and two reflections
that commute with it.  In a listed group they are words, and a gluing with a matrix is the list
of the words that the matrix makes of the words of the other end.

## Main definitions

* `LowDimensionalTopology.GraphSystems.torusImages`, `LowDimensionalTopology.GraphSystems.annulusImages`.

## Main results

* `LowDimensionalTopology.GraphSystems.existsUnique_torusMark`,
  `LowDimensionalTopology.GraphSystems.existsUnique_annulusMark`.
* `LowDimensionalTopology.GraphSystems.listedVal_torusImages`,
  `LowDimensionalTopology.GraphSystems.listedVal_annulusImages`.

This file contains lemmas and auxiliary definitions only.
-/

open DihedralGroup LowDimensionalTopology NormalSurfaces.Conjugacy

namespace LowDimensionalTopology.GraphSystems

variable {G : Type*} [Group G]

/-- The two generators of the toral model. -/
def torusGen (j : Fin 2) : TorusEnd := Multiplicative.ofAdd (Pi.single j 1)

/-- An element of the toral model in the generators. -/
theorem torusEnd_eq (v : TorusEnd) :
    v = torusGen 0 ^ v.toAdd 0 * torusGen 1 ^ v.toAdd 1 := by
  refine Multiplicative.toAdd.injective (funext fun j => ?_)
  fin_cases j <;> simp [torusGen]

/-- **A toral end is marked by two commuting elements.** -/
theorem existsUnique_torusMark {a b : G} (hab : Commute a b) :
    ∃! m : TorusEnd →* G, m (torusGen 0) = a ∧ m (torusGen 1) = b := by
  refine ⟨MonoidHom.mk' (fun v => a ^ v.toAdd 0 * b ^ v.toAdd 1) fun u v => ?_,
    ⟨by simp [torusGen], by simp [torusGen]⟩, fun m hm => ?_⟩
  · simp only [toAdd_mul, Pi.add_apply, zpow_add]
    rw [mul_assoc, mul_assoc, ← mul_assoc (b ^ u.toAdd 1), ← (hab.zpow_zpow _ _).eq, mul_assoc]
  · refine MonoidHom.ext fun v => ?_
    conv_lhs => rw [torusEnd_eq v, map_mul, map_zpow, map_zpow, hm.1, hm.2]
    rfl

/-- The central generator of the annular model. -/
def annulusGen : AnnulusEnd := (Multiplicative.ofAdd 1, 1)

/-- **An annular end is marked by an element and two reflections that commute with it.** -/
theorem existsUnique_annulusMark {h a b : G} (ha : Commute h a) (hb : Commute h b)
    (ha2 : a * a = 1) (hb2 : b * b = 1) :
    ∃! m : AnnulusEnd →* G, m annulusGen = h ∧ m (1, sr 0) = a ∧ m (1, sr 1) = b := by
  have hc : Commute h (a * b) := ha.mul_right hb
  have hinv : a * (a * b) * a = (a * b)⁻¹ := by
    rw [← mul_assoc, ha2, one_mul, mul_inv_rev, inv_eq_of_mul_eq_one_right ha2,
      inv_eq_of_mul_eq_one_right hb2]
  have hconj : ∀ i : ℤ, a * (a * b) ^ i * a = (a * b) ^ (-i) := fun i => by
    have := map_zpow (MulAut.conj a) (a * b) i
    rw [MulAut.conj_apply, MulAut.conj_apply, inv_eq_of_mul_eq_one_right ha2, hinv] at this
    rw [this, inv_zpow']
  have hmove : ∀ i : ℤ, (a * b) ^ i * a = a * (a * b) ^ (-i) := fun i => by
    rw [← hconj i, ← mul_assoc, ← mul_assoc, ha2, one_mul]
  let pos : DihedralGroup 0 → G
    | .r i => (a * b) ^ (show ℤ from i)
    | .sr i => a * (a * b) ^ (show ℤ from i)
  have hpos : ∀ x y, pos (x * y) = pos x * pos y := by
    rintro ((i : ℤ) | (i : ℤ)) ((j : ℤ) | (j : ℤ))
    · exact zpow_add (a * b) i j
    · show a * (a * b) ^ ((j : ℤ) - i) = (a * b) ^ (i : ℤ) * (a * (a * b) ^ (j : ℤ))
      rw [← mul_assoc, hmove, mul_assoc, ← zpow_add, sub_eq_neg_add]
    · show a * (a * b) ^ ((i : ℤ) + j) = a * (a * b) ^ (i : ℤ) * (a * b) ^ (j : ℤ)
      rw [zpow_add, mul_assoc]
    · show (a * b) ^ ((j : ℤ) - i) = a * (a * b) ^ (i : ℤ) * (a * (a * b) ^ (j : ℤ))
      rw [← mul_assoc, hconj, ← zpow_add, sub_eq_neg_add]
  have hcomm : ∀ (t : ℤ) (x : DihedralGroup 0), Commute (h ^ t) (pos x) := by
    rintro t ((i : ℤ) | (i : ℤ))
    · exact hc.zpow_zpow _ _
    · exact (ha.zpow_left t).mul_right (hc.zpow_zpow _ _)
  refine ⟨MonoidHom.mk' (fun v => h ^ v.1.toAdd * pos v.2) fun u v => ?_, ⟨?_, ?_, ?_⟩,
    fun m hm => annulusEnd_hom_ext (fun t => ?_) fun i => ?_⟩
  · simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, zpow_add, hpos]
    rw [mul_assoc, mul_assoc, ← mul_assoc (pos u.2), ← (hcomm _ u.2).eq, mul_assoc]
  · show h ^ (1 : ℤ) * (a * b) ^ (0 : ℤ) = h
    simp
  · show h ^ (0 : ℤ) * (a * (a * b) ^ (0 : ℤ)) = a
    simp
  · show h ^ (0 : ℤ) * (a * (a * b) ^ (1 : ℤ)) = b
    rw [zpow_zero, one_mul, zpow_one, ← mul_assoc, ha2, one_mul]
  · show m (t, 1) = h ^ t.toAdd * (a * b) ^ (0 : ℤ)
    rw [show ((t, 1) : AnnulusEnd) = annulusGen ^ t.toAdd by
      ext <;> simp [annulusGen, ← ofAdd_zsmul], map_zpow, hm.1, zpow_zero, mul_one]
  · show m (1, sr i) = h ^ (0 : ℤ) * (a * (a * b) ^ (show ℤ from i))
    obtain ⟨i, rfl⟩ := ZMod.intCast_surjective i
    rw [show ((1, sr (Int.cast i)) : AnnulusEnd) =
        (1, sr 0) * ((1, sr 0) * (1, sr 1)) ^ i by simp, map_mul, map_zpow, map_mul, hm.2.1,
      hm.2.2, zpow_zero, one_mul]
    rfl

/-- The words of the images of the generators of a toral end under a matrix. -/
def torusImages (g : (ℤ × ℤ) × (ℤ × ℤ)) (a b : GenWord) : List GenWord :=
  [FreeGroup.zpowWord a g.1.1 ++ FreeGroup.zpowWord b g.2.1,
    FreeGroup.zpowWord a g.1.2 ++ FreeGroup.zpowWord b g.2.2]

/-- The words of the images of the generators of an annular end under signs. -/
def annulusImages (g : (ℤ × ℤ) × (ℤ × ℤ)) (h a b : GenWord) : List GenWord :=
  [FreeGroup.zpowWord h g.1.1, bif g.2.2 == 1 then a else b, bif g.2.2 == 1 then b else a]

/-- The value of a word for a power. -/
theorem listedVal_zpowWord (P : Presentation) (w : GenWord) (z : ℤ) :
    listedVal P (FreeGroup.zpowWord w z) = listedVal P w ^ z :=
  FreeGroup.hom_mk_zpowWord (PresentedGroup.mk (LowDimensionalTopology.relations P)) w z

/-- **The images of a toral end under a matrix are its mark after the map of the matrix.** -/
theorem listedVal_torusImages {P : Presentation} {a b : GenWord} {m : TorusEnd →* listedGroup P}
    (ha : m (torusGen 0) = listedVal P a) (hb : m (torusGen 1) = listedVal P b)
    (g : (ℤ × ℤ) × (ℤ × ℤ)) (j : Fin 2) :
    listedVal P ((torusImages g a b).getD j []) =
      m (torusMap !![g.1.1, g.1.2; g.2.1, g.2.2] (torusGen j)) := by
  conv_rhs => rw [torusEnd_eq (torusMap _ _), map_mul, map_zpow, map_zpow, ha, hb]
  fin_cases j <;>
    simp [torusImages, listedVal_zpowWord, torusGen, torusMap_apply]

/-- **The images of an annular end under signs are its mark after the map of the signs.** -/
theorem listedVal_annulusImages {P : Presentation} {h a b : GenWord}
    {m : AnnulusEnd →* listedGroup P} (hh : m annulusGen = listedVal P h)
    (ha : m (1, sr 0) = listedVal P a) (hb : m (1, sr 1) = listedVal P b) (s d : ℤˣ) :
    let ws := annulusImages (((s : ℤ), 0), (0, (d : ℤ))) h a b
    listedVal P (ws.getD 0 []) = m (annulusMap s d annulusGen) ∧
      listedVal P (ws.getD 1 []) = m (annulusMap s d (1, sr 0)) ∧
      listedVal P (ws.getD 2 []) = m (annulusMap s d (1, sr 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show annulusMap s d annulusGen = annulusGen ^ (s : ℤ) by
      simp [annulusMap_apply, annulusGen], map_zpow, hh]
    exact listedVal_zpowWord P h s
  all_goals
    rcases Int.units_eq_one_or d with rfl | rfl <;>
      simp [annulusImages, annulusMap_apply, pairMap, ha, hb]

section Computability

open Primrec

/-- The power words are primitive recursive in the word and the exponent. -/
theorem primrec₂_zpowWord :
    Primrec₂ (FreeGroup.zpowWord : GenWord → ℤ → GenWord) := by
  have hrep : Primrec fun p : GenWord × ℕ => (List.replicate p.2 p.1).flatten :=
    (list_flatMap (list_range.comp snd) (fst.comp fst).to₂).of_eq fun p => by
      simp [List.flatMap, List.map_const']
  exact (list_append.comp (hrep.comp (Primrec.pair fst (int_toNat.comp snd)))
    (hrep.comp (Primrec.pair (FreeGroup.primrec_invRev.comp fst)
      (int_toNat.comp (int_neg.comp snd))))).to₂

/-- The images of a toral end are primitive recursive. -/
theorem primrec_torusImages :
    Primrec fun p : ((ℤ × ℤ) × (ℤ × ℤ)) × GenWord × GenWord => torusImages p.1 p.2.1 p.2.2 := by
  have ha := fst.comp (snd (α := (ℤ × ℤ) × (ℤ × ℤ)) (β := GenWord × GenWord))
  have hb := snd.comp (snd (α := (ℤ × ℤ) × (ℤ × ℤ)) (β := GenWord × GenWord))
  exact list_cons.comp (list_append.comp (primrec₂_zpowWord.comp ha (fst.comp (fst.comp fst)))
      (primrec₂_zpowWord.comp hb (fst.comp (snd.comp fst))))
    (list_cons.comp (list_append.comp (primrec₂_zpowWord.comp ha (snd.comp (fst.comp fst)))
      (primrec₂_zpowWord.comp hb (snd.comp (snd.comp fst)))) (Primrec.const []))

/-- The images of an annular end are primitive recursive. -/
theorem primrec_annulusImages :
    Primrec fun p : ((ℤ × ℤ) × (ℤ × ℤ)) × GenWord × GenWord × GenWord =>
      annulusImages p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hd : Primrec fun p : ((ℤ × ℤ) × (ℤ × ℤ)) × GenWord × GenWord × GenWord =>
      p.1.2.2 == (1 : ℤ) := Primrec.beq.comp (snd.comp (snd.comp fst)) (Primrec.const 1)
  exact list_cons.comp (primrec₂_zpowWord.comp (fst.comp snd) (fst.comp (fst.comp fst)))
    (list_cons.comp (Primrec.cond hd (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd)))
      (list_cons.comp (Primrec.cond hd (snd.comp (snd.comp snd)) (fst.comp (snd.comp snd)))
        (Primrec.const [])))

end Computability

end LowDimensionalTopology.GraphSystems
