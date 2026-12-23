/-
Reading a word as a gluing takes polynomial time.
-/
import Canon.Lemmas.NormalSurfaces.Verifier.GluingWord
import Canon.Lemmas.NormalSurfaces.Verifier.ListTests
import Canon.Lemmas.JonesCounting.WriteWord

/-!
# The first checks of a verifier in polynomial time

## Main results

* `NormalSurfaces.polyTime_isGluingList`: the test of gluing lists, on every list.
* `NormalSurfaces.isGluingWord`, `NormalSurfaces.polyTime_isGluingWord`: the word is the word of
  the list of a gluing.
* `NormalSurfaces.exists_partialGluing_code_iff_isGluingWord`: what the test leaves to check.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces

open Complexity Complexity.PCode NormalSurface Computability

attribute [local instance] Complexity.instPCodeMachineLetter

variable {α : Type} [PCode α] {c : α → List ℕ} {t a : α → ℕ}

/-- The test of one face of a list is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_isFaceEntry (hc : PolyTime c) (ht : PolyTime t) (ha : PolyTime a) :
    PolyTime fun x => isFaceEntry (c x) (t x) (a x) := by
  have hm : PolyTime fun x => markAt (c x) (t x) (a x) := by
    unfold markAt
    fun_prop
  have hp := polyTime_partnerAt hc ht ha
  have hf := polyTime_partnerFaceAt hc ht ha
  have hi : PolyTime fun q : α × ℕ => imageAt (c q.1) (t q.1) (a q.1) q.2 :=
    polyTime_imageAt (hc.comp PolyTime.fst') (ht.comp PolyTime.fst') (ha.comp PolyTime.fst')
      PolyTime.snd'
  have hb := (hi.natLT (polyTime_const 4)).band
    (polyTime_natBeq (polyTime_imageAt (hc.comp PolyTime.fst') (hp.comp PolyTime.fst')
      (hf.comp PolyTime.fst') hi) PolyTime.snd')
  exact (polyTime_natBeq hm (polyTime_const 1)).band
    ((hp.natLT (polyTime_headI hc)).band ((hf.natLT (polyTime_const 4)).band
      ((polyTime_natBeq (polyTime_partnerAt hc hp hf) ht).band
        ((polyTime_natBeq (polyTime_partnerFaceAt hc hp hf) ha).band
          ((((polyTime_natBeq hp ht).band (polyTime_natBeq hf ha)).bnot).band
            ((polyTime_natBeq (polyTime_imageAt hc ht ha ha) hf).band
              (polyTime_allBelow (polyTime_const (List.replicate 4 ())) hb)))))))

/-- The test of gluing lists is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_isGluingList (hc : PolyTime c) : PolyTime fun x => isGluingList (c x) := by
  have hn : PolyTime fun x => List.replicate (min (c x).headI (c x).length) () :=
    (polyTime_headI hc).unaryMin hc.length
  have hface : PolyTime fun q : (α × ℕ) × ℕ => isFaceEntry (c q.1.1) q.1.2 q.2 :=
    polyTime_isFaceEntry (hc.comp (PolyTime.fst'.comp PolyTime.fst'))
      (PolyTime.snd'.comp PolyTime.fst') PolyTime.snd'
  have hlen := polyTime_natBeq hc.natLength
    ((polyTime_const 1).add ((polyTime_const 28).mul (polyTime_headI hc)))
  have hinner : PolyTime fun q : α × ℕ => allBelow 4 fun b => isFaceEntry (c q.1) q.2 b :=
    polyTime_allBelow (polyTime_const (List.replicate 4 ())) hface
  have hloop : PolyTime fun x => allBelow (min (c x).headI (c x).length)
      fun s => allBelow 4 fun b => isFaceEntry (c x) s b :=
    polyTime_allBelow hn hinner
  refine (hlen.band hloop).congr fun x => ?_
  simp only [isGluingList]
  by_cases h : (c x).length = 1 + 28 * (c x).headI
  · rw [min_eq_left (by omega)]
  · rw [beq_false_of_ne h]
    rfl

/-- Whether a word is the word of the list of a gluing. -/
def isGluingWord (w : List Γ') : Bool :=
  decide (natListCode (readNatsBits w).1 = w) && isGluingList (readNatsBits w).1

/-- The word of the list of a gluing is recognised in polynomial time. -/
theorem polyTime_isGluingWord : PolyTime isGluingWord := by
  have hread : PolyTime fun w : List Γ' => (readNatsBits w).1 := polyTime_readNatsBits.fst
  have hcode : PolyTime fun w : List Γ' => natListCode (readNatsBits w).1 := by
    have hnum : PolyTime fun q : List Γ' × ℕ => binaryNat q.2 ++ [Γ'.comma] :=
      (polyTime_binaryNat.comp PolyTime.snd').append (polyTime_const _)
    exact PolyTime.flatMap hnum hread
  have hsame : PolyTime fun w : List Γ' =>
      (decide ((natListCode (readNatsBits w).1).length = w.length)) &&
        ((natListCode (readNatsBits w).1).zip w).all fun p => decide (p.1 = p.2) :=
    (hcode.natLength.natEq polyTime_id.natLength).band (PolyTime.all
      ((PolyTime.of_finite fun p : Γ' × Γ' => decide (p.1 = p.2)).comp PolyTime.snd')
      (PolyTime.zip hcode polyTime_id))
  refine (hsame.band (polyTime_isGluingList hread)).congr fun w => ?_
  congr 1
  generalize natListCode (readNatsBits w).1 = u
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall]
  refine ⟨fun ⟨hl, h⟩ => List.ext_getElem hl fun i h₁ h₂ => h _ _ ?_, fun h => ?_⟩
  · exact List.mem_iff_getElem.2 ⟨i, by simp [h₁, h₂], by simp⟩
  · subst h
    refine ⟨rfl, fun x y hxy => ?_⟩
    rw [List.zip_eq_zipWith, List.zipWith_self] at hxy
    obtain ⟨z, -, hz⟩ := List.mem_map.1 hxy
    simp only [Prod.mk.injEq] at hz
    exact hz.1.symm.trans hz.2

variable {X : Type} [TopologicalSpace X]

/-- If `X` is a closed 3-manifold, a word writes gluing data with space homeomorphic to `X`
exactly when it passes `NormalSurfaces.isGluingWord` and the gluing that it writes has a space
homeomorphic to `X`. -/
theorem exists_partialGluing_code_iff_isGluingWord (hX : TopManifold.IsClosedManifold 3 X)
    (w : List Γ') :
    (∃ (n : ℕ) (G : PartialGluing n), G.code = w ∧ Nonempty (G.space ≃ₜ X)) ↔
      isGluingWord w = true ∧ ∀ (n : ℕ) (g : TetrahedralGluing (Fin n)),
        g.numberList = (readNatsBits w).1 → Nonempty (g.space ≃ₜ X) := by
  rw [exists_partialGluing_code_iff_read hX]
  simp [isGluingWord, and_assoc]

end NormalSurfaces
