import Canon.Lemmas.Soergel.Symmetrizer.WordAction
import Canon.Lemmas.Soergel.PartialTraceModel

/-!
# Chain maps from an extended complex to a braid acting on an extended complex

Let `K` be a complex of graded bimodules over `m + 1` variables and `K[y]` its extension by a
new variable, a complex over `m + 2` variables; write `σ` for the crossing of the last old
strand with the new one.  Suppose that `B_i ⊗ K[y]` is contractible for every crossing `i` of
the old strands.  This file computes the vanishing of the chain maps up to homotopy from `K[y]`
to `w · K[y]` for a braid word `w = w_L σ^{±1} w_R` in which the last crossing occurs once:

* for the positive crossing, the chain maps of bidegree `(a, b)` are all null-homotopic exactly
  when the chain maps `K → K` of bidegree `(a + e + 1, b - e - 1)` are, `e` the exponent sum of
  `w_L w_R` (`nullHom_extend_wordTensor_pos_iff`);
* for the negative crossing they are always null-homotopic (`nullHom_extend_wordTensor_neg`).

The words `w_L`, `w_R` are absorbed by `K[y]`, on the two sides of the group of chain maps, and
the remaining crossing is the second Markov move in Hochschild degree zero.
-/

noncomputable section

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k] {m : ℕ}

/-- The crossing of the last two of `m + 2` strands. -/
def lastCrossing (m : ℕ) : Fin (m + 2 - 1) := ⟨m, by omega⟩

theorem mem_invRev_iff {α : Type*} {w : List (α × Bool)} {x : α × Bool} :
    x ∈ FreeGroup.invRev w ↔ (x.1, !x.2) ∈ w := by
  obtain ⟨i, b⟩ := x
  simp only [FreeGroup.invRev, List.mem_reverse, List.mem_map, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨j, c, hjc, rfl, rfl⟩
    simpa using hjc
  · intro h
    exact ⟨i, !b, h, rfl, by simp⟩

section

variable {K : BimoduleComplex k (m + 1)}
  (hK : ∀ x : Fin (m + 2 - 1), x.val < m → Contractible ((soergel k (m + 2) x).tensor K.extend))
  {wL wR : List (Fin (m + 2 - 1) × Bool)}
  (hL : ∀ x ∈ wL, x.1.val < m) (hR : ∀ x ∈ wR, x.1.val < m)

include hK hL hR

/-- Chain maps from `K[y]` to `w_L σ w_R · K[y]`, for words `w_L`, `w_R` in the crossings of the
old strands, which `K[y]` absorbs, and the positive crossing `σ` of the last old strand with the
new one: those of bidegree `(a, b)` are all null-homotopic exactly when the chain maps `K → K`
of bidegree `(a + e + 1, b - e - 1)` are, where `e` is the exponent sum of `w_L w_R`. -/
theorem nullHom_extend_wordTensor_pos_iff {a b : ℤ} :
    NullHom K.extend (wordTensor (wL ++ (lastCrossing m, true) :: wR) K.extend) a b ↔
      NullHom K K (a + wordExp wL + wordExp wR + 1) (b - wordExp wL - wordExp wR - 1) := by
  have hL' : ∀ x ∈ FreeGroup.invRev wL, Contractible ((soergel k (m + 2) x.1).tensor K.extend) :=
    fun x hx => hK x.1 (hL (x.1, !x.2) (mem_invRev_iff.1 hx))
  have hR' : ∀ x ∈ wR, Contractible ((soergel k (m + 2) x.1).tensor K.extend) :=
    fun x hx => hK x.1 (hR x hx)
  have e1 : HtpyEquiv ((positiveEH k (m + 2) (lastCrossing m)).tensor (wordTensor wR K.extend))
      ((Fp (Fin.last m).castSucc (Fin.last (m + 1)) K.extend).shift
        (-wordExp wR) (wordExp wR)) :=
    (((HtpyEquiv.refl _).tensor (htpyEquiv_wordTensor_of_contractible hR')).trans
      (HtpyEquiv.tensorShift _ _ _ _)).trans
      ((positiveEH_tensor k (m + 2) (lastCrossing m) K.extend).shift _ _)
  rw [wordTensor_append, nullHom_wordTensor_right_iff,
    NullHom.htpyEquiv_left_iff (htpyEquiv_wordTensor_of_contractible hL'),
    NullHom.shift_left_iff, wordExp_invRev]
  change NullHom K.extend ((positiveEH k (m + 2) (lastCrossing m)).tensor
    (wordTensor wR K.extend)) _ _ ↔ _
  rw [NullHom.htpyEquiv_right_iff e1, NullHom.shift_right_iff, nullHom_extend_Fp_extend_iff]
  have h1 : a + - -wordExp wL - -wordExp wR + 1 = a + wordExp wL + wordExp wR + 1 := by ring
  have h2 : b + -wordExp wL - wordExp wR - 1 = b - wordExp wL - wordExp wR - 1 := by ring
  rw [h1, h2]

/-- Chain maps from `K[y]` to `w_L σ⁻¹ w_R · K[y]`, for words `w_L`, `w_R` in the crossings of
the old strands, which `K[y]` absorbs, and the negative crossing `σ⁻¹` of the last old strand
with the new one, are all null-homotopic. -/
theorem nullHom_extend_wordTensor_neg (a b : ℤ) :
    NullHom K.extend (wordTensor (wL ++ (lastCrossing m, false) :: wR) K.extend) a b := by
  have hL' : ∀ x ∈ FreeGroup.invRev wL, Contractible ((soergel k (m + 2) x.1).tensor K.extend) :=
    fun x hx => hK x.1 (hL (x.1, !x.2) (mem_invRev_iff.1 hx))
  have hR' : ∀ x ∈ wR, Contractible ((soergel k (m + 2) x.1).tensor K.extend) :=
    fun x hx => hK x.1 (hR x hx)
  have e1 : HtpyEquiv ((negativeEH k (m + 2) (lastCrossing m)).tensor (wordTensor wR K.extend))
      ((Fm (Fin.last m).castSucc (Fin.last (m + 1)) K.extend).shift
        (-wordExp wR) (wordExp wR)) :=
    (((HtpyEquiv.refl _).tensor (htpyEquiv_wordTensor_of_contractible hR')).trans
      (HtpyEquiv.tensorShift _ _ _ _)).trans
      ((negativeEH_tensor k (m + 2) (lastCrossing m) K.extend).shift _ _)
  rw [wordTensor_append, nullHom_wordTensor_right_iff,
    NullHom.htpyEquiv_left_iff (htpyEquiv_wordTensor_of_contractible hL'),
    NullHom.shift_left_iff]
  change NullHom K.extend ((negativeEH k (m + 2) (lastCrossing m)).tensor
    (wordTensor wR K.extend)) _ _
  rw [NullHom.htpyEquiv_right_iff e1, NullHom.shift_right_iff]
  exact nullHom_extend_Fm_extend K K _ _

end

end Soergel
