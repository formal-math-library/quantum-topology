/-
The face and side forms summed over the four faces of a tetrahedron.
-/
import Canon.Lemmas.Ptolemy.BlochCycle
import Canon.Lemmas.Ptolemy.Hexagon.Combinatorics

/-!
# The forms of the four faces of a tetrahedron

With the signs of the boundary, the face forms of the four faces sum to the pairings of the two
entries of the flattenings of the subsimplices, and the side forms cancel.

## Main results

* `Ptolemy.Jet.sum_faceForm_restrict`.
* `Ptolemy.Jet.sum_sideForm_restrict`.
-/

noncomputable section

open Finset

namespace Ptolemy.Jet

variable {n : ℕ} (l : (Fin 4 → ℕ) → Fin 2 → ℂ)

/-- The values on the face opposite `a`, its vertices in increasing order. -/
def faceRestrict (a : Fin 4) (p q r : ℕ) : Fin 2 → ℂ :=
  l (Fin.insertNth (α := fun _ => ℕ) a 0 ![p, q, r])

/-- The pairing of consecutive values along the edge from `i` to `j`. -/
def edgeForm (n : ℕ) (i j : Fin 4) : ℂ :=
  ∑ k ∈ range n, wedge (l (Pi.single i (n - k) + Pi.single j k))
    (l (Pi.single i (n - (k + 1)) + Pi.single j (k + 1)))

lemma insertNth_vecCons (a : Fin 4) (p q r : ℕ) :
    (Fin.insertNth (α := fun _ => ℕ) a 0 ![p, q, r] : Fin 4 → ℕ) =
      Pi.single (a.succAbove 0) p + Pi.single (a.succAbove 1) q + Pi.single (a.succAbove 2) r := by
  funext k
  fin_cases a <;> fin_cases k <;> simp [Fin.insertNth, Fin.succAboveCases, Fin.succAbove] <;> rfl

lemma edgeForm_swap (i j : Fin 4) : edgeForm l n j i = -edgeForm l n i j := by
  rw [edgeForm, edgeForm, ← sum_neg_distrib, ← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [show n - (n - 1 - k) = k + 1 by omega, show n - (n - 1 - k + 1) = k by omega,
    show n - 1 - k = n - (k + 1) by omega, show n - (k + 1) + 1 = n - k by omega,
    add_comm (Pi.single j (k + 1) : Fin 4 → ℕ), add_comm (Pi.single j k : Fin 4 → ℕ)]
  exact wedge_swap _ _

lemma sideForm_faceRestrict (a : Fin 4) :
    sideForm (faceRestrict l a) n = edgeForm l n (a.succAbove 0) (a.succAbove 1) +
      edgeForm l n (a.succAbove 1) (a.succAbove 2) -
      edgeForm l n (a.succAbove 0) (a.succAbove 2) := by
  rw [sub_eq_add_neg, ← edgeForm_swap l (a.succAbove 0) (a.succAbove 2)]
  simp only [sideForm, faceRestrict, edgeForm, insertNth_vecCons, Pi.single_zero, add_zero,
    zero_add]
  congr 1
  exact sum_congr rfl fun k _ => by rw [add_comm (Pi.single (a.succAbove 0) k : Fin 4 → ℕ),
    add_comm (Pi.single (a.succAbove 0) (k + 1) : Fin 4 → ℕ)]

/-- The side forms of the four faces cancel. -/
theorem sum_sideForm_restrict :
    ∑ a : Fin 4, (-1 : ℤ) ^ (a : ℕ) • sideForm (faceRestrict l a) n = 0 := by
  simp only [Fin.sum_univ_four, sideForm_faceRestrict,
    show (0 : Fin 4).succAbove 0 = 1 from rfl, show (0 : Fin 4).succAbove 1 = 2 from rfl,
    show (0 : Fin 4).succAbove 2 = 3 from rfl, show (1 : Fin 4).succAbove 0 = 0 from rfl,
    show (1 : Fin 4).succAbove 1 = 2 from rfl, show (1 : Fin 4).succAbove 2 = 3 from rfl,
    show (2 : Fin 4).succAbove 0 = 0 from rfl, show (2 : Fin 4).succAbove 1 = 1 from rfl,
    show (2 : Fin 4).succAbove 2 = 3 from rfl, show (3 : Fin 4).succAbove 0 = 0 from rfl,
    show (3 : Fin 4).succAbove 1 = 1 from rfl, show (3 : Fin 4).succAbove 2 = 2 from rfl]
  norm_num
  ring

/-- The term of a small triangle as a function of the values at the edges `ij`, `ik`, `jk`. -/
def triangleTerm (u v w : Fin 2 → ℂ) : ℂ := wedge w v + wedge v u + wedge u w

lemma faceForm_faceRestrict (a : Fin 4) :
    faceForm (faceRestrict l a) n = ∑ α ∈ univ.filter fun α : SubsimplexIndex n => (α.1 a : ℕ) = 0,
      faceTerm triangleTerm (fun p => l p.1) α a := by
  rw [faceForm, Finset.sum_sigma']
  refine Finset.sum_bij'
    (i := fun s hs => (⟨fun k => ⟨(Fin.insertNth (α := fun _ => ℕ) a 0
      ![s.1, s.2, n - 2 - s.1 - s.2] : Fin 4 → ℕ) k, ?_⟩, ?_⟩ : SubsimplexIndex n))
    (j := fun α _ => ⟨(α.1 (a.succAbove 0) : ℕ), (α.1 (a.succAbove 1) : ℕ)⟩) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_sigma, mem_range] at hs
    rcases Fin.eq_self_or_eq_succAbove a k with rfl | ⟨i, rfl⟩
    · simp; omega
    · fin_cases i <;> (simp; omega)
  · simp only [mem_sigma, mem_range] at hs
    simp only [Fin.sum_univ_succAbove _ a, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega
  · intro s hs
    simp
  · intro α hα
    have h := α.2
    rw [mem_filter] at hα
    rw [Fin.sum_univ_succAbove _ a, Fin.sum_univ_three, hα.2] at h
    simp only [mem_sigma, mem_range]
    omega
  · intro s _
    simp
  · intro α hα
    have h := α.2
    rw [mem_filter] at hα
    rw [Fin.sum_univ_succAbove _ a, Fin.sum_univ_three, hα.2] at h
    refine Subtype.ext (funext fun k => Fin.ext ?_)
    rcases Fin.eq_self_or_eq_succAbove a k with rfl | ⟨i, rfl⟩
    · simp [hα.2]
    · fin_cases i <;> simp <;> omega
  · intro s hs
    simp only [smallTriangle, faceRestrict, insertNth_vecCons, faceTerm, triangleTerm, edgeValue,
      dif_pos (Fin.succAbove_right_injective.ne (show (0 : Fin 3) ≠ 1 by decide)),
      dif_pos (Fin.succAbove_right_injective.ne (show (0 : Fin 3) ≠ 2 by decide)),
      dif_pos (Fin.succAbove_right_injective.ne (show (1 : Fin 3) ≠ 2 by decide))]
    congr 1
    · congr 1 <;> congr 1 <;> congr 1 <;> funext k <;>
        simp [SubsimplexIndex.point, Pi.single_apply] <;> split_ifs <;> simp_all
    · congr 1 <;> congr 1 <;> funext k <;>
        simp [SubsimplexIndex.point, Pi.single_apply] <;> split_ifs <;> simp_all

/-- The face forms of the four faces give the pairings of the flattenings. -/
theorem sum_faceForm_restrict :
    ∑ a : Fin 4, (-1 : ℤ) ^ (a : ℕ) • faceForm (faceRestrict l a) n =
      ∑ α : SubsimplexIndex n, wedge (flatFst (fun p : Index n => l p.1) α)
        (flatSnd (fun p : Index n => l p.1) α) := by
  have hin := sum_inner_faceTerm (n := n) triangleTerm
    (fun a b c d => by simp only [triangleTerm, wedge]; ring) fun p => l p.1
  have e : ∑ α : SubsimplexIndex n, wedge (flatFst (fun p : Index n => l p.1) α)
        (flatSnd (fun p : Index n => l p.1) α) =
      ∑ a : Fin 4, ∑ α : SubsimplexIndex n,
        (-1 : ℤ) ^ (a : ℕ) • faceTerm triangleTerm (fun p => l p.1) α a := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun α _ => ?_
    rw [sum_faceTerm]
    simp only [triangleTerm, flatFst, flatSnd, wedge, Pi.add_apply, Pi.sub_apply]
    ring
  rw [e, ← add_zero (∑ a : Fin 4, (-1 : ℤ) ^ (a : ℕ) • faceForm _ n), ← hin, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_filter_add_sum_filter_not univ
    (fun α : SubsimplexIndex n => (α.1 a : ℕ) = 0), faceForm_faceRestrict, smul_sum]
  congr 1
  exact (Finset.sum_subtype (p := fun α : SubsimplexIndex n => (α.1 a : ℕ) ≠ 0)
    (univ.filter fun α : SubsimplexIndex n => ¬(α.1 a : ℕ) = 0) (fun α => by simp)
    fun α => (-1 : ℤ) ^ (a : ℕ) • faceTerm triangleTerm (fun p => l p.1) α a).symm

end Ptolemy.Jet
