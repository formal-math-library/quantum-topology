/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.EdgeCoaction
import Canon.Lemmas.Skein.StateSum
import Canon.Lemmas.Skein.Wall.Basic
import Canon.Lemmas.QuantumGroup.OqSL2.PlusWord

/-!
# The coaction at a boundary edge, read in a parametrisation

The coaction of `O_{q²}(SL(2))` on the stated skein module at a boundary edge `C`
(`Skein.StatedSkein.exists_edgeCoaction`) is read here on the stated tangles of one
parametrisation by bands: the states `σ` of the ends are replaced by
`Skein.relabelAt C a σ s`, for the words `s` of the length of the list of the ends over `C`.
The sum of the states of the relabelled tangle over `C` is the sum of the letters of `s`, the
states over a set disjoint from `C` are not changed, and the word of signs `+` turns every state
over `C` into `+`.

## Main definitions

* `Skein.edgeLetters C a σ`: the word of the states over `C`, as a family indexed by the
  positions in the list of the ends over `C`.

## Main statements

* `Skein.StatedSkein.edgeCoaction_ofParam`: the coaction on the class of the stated tangle of a
  parametrisation.
* `Skein.paramStateSum_eq_sum_edgeLetters`, `Skein.edgeLetters_relabelAt`,
  `Skein.edgeLetters_relabelAt_of_disjoint`, `Skein.relabelAt_ofFn_one`: the states of the
  relabelled tangles.
-/

open scoped Manifold ContDiff TensorProduct
open Set QuantumGroup

noncomputable section

namespace Skein

section Letters

variable {S : Type*} {C C' : Set S} {m : ℕ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- The word of the states `σ` of the ends of the arcs `a` over `C`, read upwards, as a family
indexed by the positions in the list of the ends over `C`. -/
def edgeLetters (C : Set S) (a : Fin m → ℝ × ℝ → S × ℝ) (σ : Fin m → Bool → ℤˣ) :
    Fin (edgeEndList C a).length → ℤˣ :=
  fun k => σ ((edgeEndList C a).get k).1 ((edgeEndList C a).get k).2

/-- The family of the states over `C` lists the word over `C`. -/
theorem ofFn_edgeLetters (σ : Fin m → Bool → ℤˣ) :
    List.ofFn (edgeLetters C a σ) = edgeWord C a σ := by
  unfold edgeLetters edgeWord
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp

/-- The states over `C` after a replacement are the new word. -/
theorem edgeLetters_relabelAt (σ : Fin m → Bool → ℤˣ) (s : Fin (edgeEndList C a).length → ℤˣ) :
    edgeLetters C a (relabelAt C a σ (List.ofFn s)) = s := by
  have h := edgeWord_relabelAt (C := C) (a := a) σ (s := List.ofFn s) (by simp)
  rw [← ofFn_edgeLetters] at h
  exact List.ofFn_injective h

/-- A replacement of the word over `C` does not change the states over a set disjoint
from `C`. -/
theorem edgeLetters_relabelAt_of_disjoint (hd : Disjoint C C') (σ : Fin m → Bool → ℤˣ)
    (s : List ℤˣ) : edgeLetters C' a (relabelAt C a σ s) = edgeLetters C' a σ := by
  funext k
  unfold edgeLetters
  have hmem : IsEdgeEnd C' a ((edgeEndList C' a).get k) :=
    mem_edgeEndList.1 (List.get_mem _ k)
  exact relabelAt_of_not_isEdgeEnd σ s fun h => Set.disjoint_left.1 hd h hmem

/-- Replacing the word over `C` by the word of signs `+` gives the state `+` to the ends over
`C` and keeps the other states. -/
theorem relabelAt_ofFn_one (σ : Fin m → Bool → ℤˣ) (j : Fin m) (b : Bool) :
    relabelAt C a σ (List.ofFn fun _ : Fin (edgeEndList C a).length => (1 : ℤˣ)) j b =
      open Classical in if IsEdgeEnd C a (j, b) then 1 else σ j b := by
  classical
  by_cases he : IsEdgeEnd C a (j, b)
  · rw [if_pos he, relabelAt_of_isEdgeEnd σ _ he]
    have hlt := List.idxOf_lt_length_of_mem (mem_edgeEndList.2 he)
    rw [List.getD_eq_getElem _ _ (by simpa using hlt)]
    simp
  · rw [if_neg he]
    exact relabelAt_of_not_isEdgeEnd σ _ he

/-- The sum of the states of the ends over `C` is the sum of the letters of the word
over `C`. -/
theorem paramStateSum_eq_sum_edgeLetters (σ : Fin m → Bool → ℤˣ) :
    paramStateSum a σ C = ∑ k, ((edgeLetters C a σ k : ℤˣ) : ℤ) := by
  classical
  unfold paramStateSum edgeLetters
  have h1 : ∀ e : Fin m × Bool, ((a e.1 (endParam e.2, 0)).1 ∈ C) ↔
      e ∈ (edgeEndList C a).toFinset := fun e => by
    rw [List.mem_toFinset, mem_edgeEndList]
    rfl
  simp only [h1]
  rw [Finset.sum_ite_mem, Finset.univ_inter, List.sum_toFinset _ nodup_edgeEndList,
    ← Fin.sum_univ_fun_getElem]
  rfl

end Letters

section Coaction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {R : Type*} [CommRing R] {r : Rˣ} {C : Set S}
  {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- **The coaction at a boundary edge on the stated tangle of a parametrisation.**  A linear
map `Δ` with the values of the coaction of `O_{q²}(SL(2))` at the boundary edge `C` sends the
class of the stated tangle of a parametrisation with the states `σ` to the sum, over the words
`s` of the length of the list of the ends over `C`, of the class of the tangle with the states
over `C` replaced by `s`, tensor the word of `s` and the states over `C` in the generators. -/
theorem StatedSkein.edgeCoaction_ofParam
    {Δ : StatedSkein o R r →ₗ[R] StatedSkein o R r ⊗[R] OqSL2 R (r ^ 4)}
    (hΔ : ∀ (T : StatedSurfaceTangle I S) (n : ℕ) (μ : Fin n → ℤˣ)
      (Ts : (Fin n → ℤˣ) → StatedSurfaceTangle I S),
      (∀ s, StatedTangle.IsRelabelAt C T (Ts s) (List.ofFn μ) (List.ofFn s)) →
      Δ (StatedSkein.mk o R r T) =
        ∑ s : Fin n → ℤˣ, StatedSkein.mk o R r (Ts s) ⊗ₜ[R] OqSL2.signWord s μ)
    (h : IsTangleParam I (I.boundary S) c a) (σ : Fin m → Bool → ℤˣ) :
    Δ (StatedSkein.mk o R r (StatedTangle.ofParam h σ)) =
      ∑ s : Fin (edgeEndList C a).length → ℤˣ,
        StatedSkein.mk o R r (StatedTangle.ofParam h (relabelAt C a σ (List.ofFn s))) ⊗ₜ[R]
          OqSL2.signWord s (edgeLetters C a σ) := by
  refine hΔ _ _ (edgeLetters C a σ)
    (fun s => StatedTangle.ofParam h (relabelAt C a σ (List.ofFn s))) fun s => ?_
  refine ⟨n, m, c, a, σ, h, rfl, ofFn_edgeLetters σ, ?_, rfl⟩
  simp

end Coaction

end Skein
