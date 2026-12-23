import Canon.Lemmas.Soergel.BlockBimodule.Basic
import Canon.Lemmas.Soergel.BlockBimodule.CableClosing

/-!
# Stabilising a cable next to a complex that absorbs the crossings of the last block

Let `X` be a complex on the old strands with a descent along every crossing of the last block of
`l + 1` strands, as a tensor product beginning with `R ⊗_{R^P} R` has.  Closing `t` new strands
that cross the block once changes the triply graded homology of `F(U) ⊗ X` only by a shift of its
tridegree, for either sign of the crossing: the runs left on the block are absorbed by `X`.

## Main results

* `Soergel.HHH.nonempty_linearEquiv_stabilisation_pos`.
* `Soergel.HHH.nonempty_linearEquiv_stabilisation_neg`.
-/

noncomputable section

namespace Soergel

open BimoduleComplex Symmetrizer Garside FoamCat

variable {k : Type} [CommRing k] {p l : ℕ}

/-- The exponent sum of `t` runs on the last block. -/
theorem wordExp_word_runPower (p l t : ℕ) :
    wordExp (word (p + l + 1) (runPower p l t)) = (t : ℤ) * l := by
  rw [wordExp_word_eq_sum fun x hx => by have := runPower_bound hx; omega]
  simp [runPower, risingNat, List.map_flatten, List.map_map, Function.comp_def]

/-- The exponent sum of `t` inverse runs on the last block. -/
theorem wordExp_word_invWord_runPower (p l t : ℕ) :
    wordExp (word (p + l + 1) (invWord (runPower p l t))) = -((t : ℤ) * l) := by
  rw [← wordExp_word_runPower p l t]
  exact wordExp_word_inv _ _

/-- The letters of the runs on the last block lie in the block. -/
theorem le_of_mem_runPower {p l t : ℕ} {x : ℕ × Bool} (hx : x ∈ runPower p l t) : p ≤ x.1 := by
  obtain ⟨u, hu, hx⟩ := List.mem_flatten.mp hx
  rw [List.eq_of_mem_replicate hu] at hx
  simp only [risingNat, List.mem_map, List.mem_range] at hx
  obtain ⟨j, -, rfl⟩ := hx
  omega

variable {X : BimoduleComplex k (p + l + 1)}

/-- A word in the crossings of the last block is absorbed in the homology. -/
theorem HHH.nonempty_linearEquiv_word_append_of_isDescent
    (hX : ∀ i : Fin (p + l + 1 - 1), p ≤ i.val →
      ∃ D, IsDescent (lo (p + l + 1) i) (hi (p + l + 1) i) X D)
    (U g : List (ℕ × Bool)) (hg : ∀ x ∈ g, p ≤ x.1) (a j b : ℤ) :
    Nonempty (HHH ((rouquierEH k (p + l + 1) (word (p + l + 1) (U ++ g))).tensor X) a j b ≃ₗ[k]
      HHH ((rouquierEH k (p + l + 1) (word (p + l + 1) U)).tensor X)
        (a - wordExp (word (p + l + 1) g)) j b) := by
  have hmem : ∀ x ∈ word (p + l + 1) g, p ≤ x.1.val := fun x hx => by
    simp only [word, List.mem_filterMap] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    by_cases h : y.1 < p + l + 1 - 1
    · rw [dif_pos h, Option.some.injEq] at hyx
      exact hyx ▸ hg y hy
    · rw [dif_neg h] at hyx
      exact absurd hyx (by simp)
  have hd := htpyEquiv_wordTensor_of_isDescent (word (p + l + 1) g)
    fun x hx => hX x.1 (hmem x hx)
  have he : HtpyEquiv ((rouquierEH k (p + l + 1) (word (p + l + 1) (U ++ g))).tensor X)
      (((rouquierEH k (p + l + 1) (word (p + l + 1) U)).tensor X).shift
        (wordExp (word (p + l + 1) g)) 0) :=
    (((htpyEquiv_rouquierEH_word_append (p + l + 1) U g).tensor (HtpyEquiv.refl X)).trans
      (HtpyEquiv.assoc _ _ _)).trans
      (((HtpyEquiv.refl _).tensor ((htpyEquiv_wordTensor X _).symm.trans hd)).trans
        (HtpyEquiv.tensorShift _ _ _ _))
  obtain ⟨e₁⟩ := he.homotopyEquivalent.nonempty_linearEquiv_HHH a j b
  obtain ⟨e₂⟩ := Crossing.HHH_shift_nonempty_linearEquiv
    ((rouquierEH k (p + l + 1) (word (p + l + 1) U)).tensor X)
    (wordExp (word (p + l + 1) g)) 0 a j b
  rw [sub_zero] at e₂
  exact ⟨e₁.trans e₂⟩

variable (hX : ∀ i : Fin (p + l + 1 - 1), p ≤ i.val →
  ∃ D, IsDescent (lo (p + l + 1) i) (hi (p + l + 1) i) X D)

include hX

/-- **Coloured stabilisation, positive crossing.** -/
theorem HHH.nonempty_linearEquiv_stabilisation_pos (hfree : X.RightFreeUpToHtpy)
    (U : List (ℕ × Bool)) (hU : ∀ x ∈ U, x.1 < p + l) (t : ℕ) (a j b : ℤ) :
    Nonempty (HHH ((rouquierEH k (p + l + t + 1)
        (word (p + l + t + 1) (U ++ blockCrossingWord p (l + 1) t))).tensor
          (X.extendTo (p + l + t + 1))) a j b ≃ₗ[k]
      HHH ((rouquierEH k (p + l + 1) (word (p + l + 1) U)).tensor X)
        (a + t - t * l) j (b - t)) := by
  obtain ⟨e₁⟩ := HHH.nonempty_linearEquiv_cableClosing_pos (k := k) hfree hU t []
    (fun x hx => absurd hx (List.not_mem_nil)) a j b
  rw [List.append_nil, List.append_nil] at e₁
  obtain ⟨e₂⟩ := HHH.nonempty_linearEquiv_word_append_of_isDescent hX U (runPower p l t)
    (fun x hx => le_of_mem_runPower hx) (a + t) j (b - t)
  rw [wordExp_word_runPower] at e₂
  exact ⟨e₁.trans e₂⟩

/-- **Coloured stabilisation, negative crossing.** -/
theorem HHH.nonempty_linearEquiv_stabilisation_neg (hfree : X.RightFreeUpToHtpy)
    (U : List (ℕ × Bool)) (hU : ∀ x ∈ U, x.1 < p + l) (t : ℕ) (a j b : ℤ) :
    Nonempty (HHH ((rouquierEH k (p + l + t + 1)
        (word (p + l + t + 1) (U ++ invWord (blockCrossingWord p (l + 1) t)))).tensor
          (X.extendTo (p + l + t + 1))) a j b ≃ₗ[k]
      HHH ((rouquierEH k (p + l + 1) (word (p + l + 1) U)).tensor X)
        (a + 3 * t + t * l) (j - t) b) := by
  obtain ⟨e₁⟩ := HHH.nonempty_linearEquiv_cableClosing_neg (k := k) hfree
    (G := []) (fun x hx => absurd hx (List.not_mem_nil)) t U hU a j b
  rw [List.append_nil, List.append_nil] at e₁
  obtain ⟨e₂⟩ := HHH.nonempty_linearEquiv_word_append_of_isDescent hX U
    (invWord (runPower p l t))
    (fun x hx => by
      obtain ⟨y, hy, e⟩ := exists_mem_of_mem_invWord hx
      exact e ▸ le_of_mem_runPower hy)
    (a + 3 * t) (j - t) b
  rw [wordExp_word_invWord_runPower, sub_neg_eq_add] at e₂
  exact ⟨e₁.trans e₂⟩

end Soergel
