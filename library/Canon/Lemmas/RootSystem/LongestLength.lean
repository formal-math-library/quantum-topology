/-
The length of the longest reduced words of a Cartan datum is the number of positive roots.
-/
import Canon.Lemmas.RootSystem.WordRootOrder
import Canon.Lemmas.RootSystem.SmallRank
import Mathlib.Data.Set.Card

/-!
# Longest reduced words and the number of positive roots

The roots of a Cartan datum, as defined on `I → ℤ` by chains of simple reflections, are the
images of the simple roots under the word products of the root lattice `I →₀ ℤ`.  The roots
`γ_r = s_{i_1} ⋯ s_{i_{r-1}} (α_{i_r})` of a reduced word are pairwise distinct positive roots,
so a reduced word is at most as long as there are positive roots, and the roots of a longest
reduced word are all the positive roots.  Hence a reduced word is a longest one exactly when
its length is the number of positive roots.

## Main results

* `CartanDatum.mem_roots_iff_exists_wordProd`: the roots are the elements `w(α_i)`.
* `CartanDatum.IsReducedWord.length_le_encard_positiveRoots`: `ℓ(w) ≤ |Φ₊|`.
* `CartanDatum.isLongestWord_iff_length_eq_encard_positiveRoots`: a word is a longest reduced
  word if and only if it is reduced of length `|Φ₊|`.
-/

namespace QuantumGroup
namespace CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The simple reflection of the root lattice `I →₀ ℤ` is, on coefficient functions, the
reflection `β ↦ β - ⟨β, α_i^∨⟩ α_i`. -/
theorem coe_rootLatticeReflection [DecidableEq I] (i : I) (μ : I →₀ ℤ) :
    ⇑(C.rootLatticeReflection i μ) = C.rootReflection i ⇑μ := by
  funext j
  rw [rootLatticeReflection_apply, rootReflection, Finsupp.sub_apply, Pi.sub_apply,
    Pi.smul_apply, simpleCoroot_eq_sum, toWeight_apply, Finsupp.single_apply, Pi.single_apply,
    smul_eq_mul]
  by_cases h : i = j
  · rw [if_pos h, if_pos h.symm, mul_one]
  · rw [if_neg h, if_neg (Ne.symm h), mul_zero]

/-- The image of a simple root under the product of a word, on coefficient functions, is the
root obtained from the simple root by the reflections of the word. -/
theorem coe_wordProd_single [DecidableEq I] (x : List I) (i : I) :
    ⇑(C.wordProd x (Finsupp.single i 1)) = C.rootOfWord (x, i) := by
  induction x with
  | nil =>
    funext j
    simp [rootOfWord, Finsupp.single_apply, Pi.single_apply, eq_comm]
  | cons k x ih =>
    rw [wordProd_cons, AddMonoidHom.comp_apply, coe_rootLatticeReflection, ih]
    rfl

/-- The roots of a Cartan datum are the images of the simple roots under the products of
words of simple reflections. -/
theorem mem_roots_iff_exists_wordProd {β : I → ℤ} :
    β ∈ C.roots ↔ ∃ (x : List I) (i : I), ⇑(C.wordProd x (Finsupp.single i 1)) = β := by
  classical
  constructor
  · intro hβ
    obtain ⟨p, rfl⟩ := C.exists_rootOfWord_of_mem_roots hβ
    exact ⟨p.1, p.2, C.coe_wordProd_single p.1 p.2⟩
  · rintro ⟨x, i, rfl⟩
    rw [coe_wordProd_single]
    exact C.rootOfWord_mem_roots (x, i)

/-- The roots of a reduced word are positive roots. -/
theorem IsReducedWord.coe_wordRoot_mem_positiveRoots {w : List I} (hw : C.IsReducedWord w)
    (r : Fin w.length) : ⇑(C.wordRoot w r) ∈ C.positiveRoots :=
  ⟨C.mem_roots_iff_exists_wordProd.mpr ⟨w.take r, w.get r, rfl⟩,
    fun j => IsReducedWord.wordRoot_nonneg C hw r j⟩

/-- A reduced word is at most as long as there are positive roots. -/
theorem IsReducedWord.length_le_encard_positiveRoots {w : List I} (hw : C.IsReducedWord w) :
    (w.length : ℕ∞) ≤ C.positiveRoots.encard := by
  have hinj : Function.Injective fun r : Fin w.length => (⇑(C.wordRoot w r) : I → ℤ) :=
    fun r s h => IsReducedWord.wordRoot_injective C hw (DFunLike.coe_injective h)
  have hsub : Set.range (fun r : Fin w.length => (⇑(C.wordRoot w r) : I → ℤ)) ⊆
      C.positiveRoots := by
    rintro _ ⟨r, rfl⟩
    exact IsReducedWord.coe_wordRoot_mem_positiveRoots C hw r
  calc (w.length : ℕ∞) = (Set.univ : Set (Fin w.length)).encard := by
        rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    _ = (Set.range fun r : Fin w.length => (⇑(C.wordRoot w r) : I → ℤ)).encard := by
        rw [← Set.image_univ, hinj.encard_image]
    _ ≤ C.positiveRoots.encard := Set.encard_le_encard hsub

/-- The roots of a longest reduced word are all the positive roots. -/
theorem IsLongestWord.range_coe_wordRoot {w : List I} (hw : C.IsLongestWord w) :
    Set.range (fun r : Fin w.length => (⇑(C.wordRoot w r) : I → ℤ)) = C.positiveRoots := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨r, rfl⟩
    exact IsReducedWord.coe_wordRoot_mem_positiveRoots C hw.1 r
  · rintro β ⟨hβ, hpos⟩
    obtain ⟨x, i, rfl⟩ := C.mem_roots_iff_exists_wordProd.mp hβ
    obtain ⟨r, hr⟩ := IsLongestWord.exists_wordRoot_eq C hw x i (fun j => hpos j)
    exact ⟨r, congrArg DFunLike.coe hr⟩

/-- The length of a longest reduced word is the number of positive roots. -/
theorem IsLongestWord.length_eq_encard_positiveRoots {w : List I} (hw : C.IsLongestWord w) :
    (w.length : ℕ∞) = C.positiveRoots.encard := by
  have hinj : Function.Injective fun r : Fin w.length => (⇑(C.wordRoot w r) : I → ℤ) :=
    fun r s h => IsReducedWord.wordRoot_injective C hw.1 (DFunLike.coe_injective h)
  rw [← IsLongestWord.range_coe_wordRoot C hw, ← Set.image_univ, hinj.encard_image,
    Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]

/-- A word is a longest reduced word if and only if it is reduced and its length is the number
of positive roots. -/
theorem isLongestWord_iff_length_eq_encard_positiveRoots {w : List I} :
    C.IsLongestWord w ↔ C.IsReducedWord w ∧ (w.length : ℕ∞) = C.positiveRoots.encard := by
  constructor
  · exact fun hw => ⟨hw.1, IsLongestWord.length_eq_encard_positiveRoots C hw⟩
  · rintro ⟨hred, hlen⟩
    refine ⟨hred, fun w' hw' => ?_⟩
    have h := IsReducedWord.length_le_encard_positiveRoots C hw'
    rw [← hlen] at h
    exact_mod_cast h

end CartanDatum
end QuantumGroup
