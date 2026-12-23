/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Lead.CutArcMap
import Canon.Lemmas.Surface.NormalCurve.CutPoints

/-!
# The arcs of a system of cut curves are pairwise disjoint

The pieces of a system of pairwise disjoint simple closed curves, each with a cut structure
(`Surface.IdealTriangulation.IsCutStructure`), give arcs of the model triangle
(`Surface.cutArc`).  This file shows that two such arcs which lie in one face meet only as the
same arc at the same parameter: the arcs of a face are pairwise disjoint and simple.

## Main statements

* `Surface.IdealTriangulation.IsCutStructure.y_stop_ne_y_start`: the end of a piece and the
  start of the next piece in the same face are different points of the triangle.
* `Surface.IdealTriangulation.IsCutStructure.cutArc_eq_imp`: two arcs of pieces in one face
  have a common point only if they are the same arc at the same parameter.
-/

open Set

universe u

namespace Surface

namespace IdealTriangulation

namespace IsCutStructure

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}

section One

variable {γ : ℝ → S} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3}
  {y : ℤ → ℝ → Fin 3 → ℝ}

/-- Two pieces of one curve with a common time are equal or consecutive. -/
theorem le_add_one_of_mem (hc : lam.IsCutStructure γ m t f a b y) {j j' : ℤ} {s : ℝ}
    (hs : s ∈ Icc (t j) (t (j + 1))) (hs' : s ∈ Icc (t j') (t (j' + 1))) : j' ≤ j + 1 :=
  hc.strictMono.le_iff_le.1 (hs'.1.trans hs.2)

/-- The end of a piece and the start of the next piece are different points of the triangles:
two consecutive pieces in one face do not have the same lifted point at their common time. -/
theorem y_stop_ne_y_start (hc : lam.IsCutStructure γ m t f a b y) (j : ℤ)
    (hf : f j = f (j + 1)) : y j (t (j + 1)) ≠ y (j + 1) (t (j + 1)) := by
  intro heq
  obtain ⟨hmem, -⟩ := hc.lift j (t (j + 1)) (right_mem_Icc.2 (hc.strictMono (by omega)).le)
  have h1 : y j (t (j + 1)) (b j + 2) = 0 := hc.stop j
  have h2 : y j (t (j + 1)) (a (j + 1) + 2) = 0 := by
    rw [heq]
    exact hc.start (j + 1)
  exact hc.side_ne j (Prod.ext hf (side_unique hmem h1 h2))

end One

section System

variable {n : ℕ} {γ : Fin n → ℝ → S} {m : Fin n → ℕ} {t : Fin n → ℤ → ℝ} {fc : Fin n → ℤ → F}
  {a b : Fin n → ℤ → Fin 3} {y : Fin n → ℤ → ℝ → Fin 3 → ℝ}

/-- **The arcs of the pieces in one face are pairwise disjoint and simple.**  Two arcs of
pieces in one face, of curves which are simple and pairwise disjoint, have a common point only
if they are the same arc at the same parameter. -/
theorem cutArc_eq_imp {χ : F → ModelTriangle.{u} → S}
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ)
    (hinj : ∀ i i' s s', γ i s = γ i' s' → i = i' ∧ ∃ z : ℤ, s' = s + z)
    (hc : ∀ i, lam.IsCutStructure (γ i) (m i) (t i) (fc i) (a i) (b i) (y i)) {i i' : Fin n}
    {j j' : ℤ} (hj : j ∈ Ico (0 : ℤ) (m i)) (hj' : j' ∈ Ico (0 : ℤ) (m i'))
    (hf : fc i j = fc i' j') {τ τ' : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hτ' : τ' ∈ Icc (0 : ℝ) 1)
    (h : cutArc.{u} (t i) (y i) j τ = cutArc.{u} (t i') (y i') j' τ') :
    i = i' ∧ j = j' ∧ τ = τ' := by
  -- the two times have the same point of the curves
  have hγ : γ i (t i j + τ * (t i (j + 1) - t i j)) =
      γ i' (t i' j' + τ' * (t i' (j' + 1) - t i' j')) := by
    rw [← (hc i).map_cutArc hχ j hτ, ← (hc i').map_cutArc hχ j' hτ', hf, h]
  obtain ⟨rfl, z, hz⟩ := hinj _ _ _ _ hγ
  refine ⟨rfl, ?_⟩
  -- the two lifted points are equal
  obtain ⟨hx, hx1, -⟩ := (hc i).cutArc_eq (j := j) hτ
  obtain ⟨hx', hx1', -⟩ := (hc i).cutArc_eq (j := j') hτ'
  have hy : y i j (t i j + τ * (t i (j + 1) - t i j)) =
      y i j' (t i j' + τ' * (t i (j' + 1) - t i j')) := by
    have := (isHomeomorph_faceMap_unit ModelTriangle.triangulation.{u}).injective
      (hx1.symm.trans (h.trans hx1'))
    exact congrArg Subtype.val this
  set s := t i j + τ * (t i (j + 1) - t i j) with hs
  set s' := t i j' + τ' * (t i (j' + 1) - t i j') with hs'
  have hsm : s ∈ Icc (t i j) (t i (j + 1)) := (hc i).param_mem j hτ
  have hsm' : s' ∈ Icc (t i j') (t i (j' + 1)) := (hc i).param_mem j' hτ'
  -- the piece `j`, moved by `z` periods, contains the time `s'`
  have hsm'' : s' ∈ Icc (t i (j + z * m i)) (t i (j + z * m i + 1)) := by
    rw [show j + z * (m i : ℤ) + 1 = j + 1 + z * m i by ring, (hc i).t_add_mul, (hc i).t_add_mul,
      hz]
    exact ⟨by linarith [hsm.1], by linarith [hsm.2]⟩
  have hy'' : y i (j + z * m i) s' = y i j' s' := by
    have h1 := (hc i).y_add_mul j z s
    rw [← hz] at h1
    exact h1.trans hy
  have hle1 := (hc i).le_add_one_of_mem hsm'' hsm'
  have hle2 := (hc i).le_add_one_of_mem hsm' hsm''
  have hcase : j' = j + z * m i ∨ j' = j + z * m i + 1 ∨ j + z * m i = j' + 1 := by omega
  rcases hcase with hc1 | hc2 | hc3
  · -- the same piece: no period, the same time
    have hz0 : z = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have : z * (m i : ℤ) ≤ -(m i : ℤ) := by nlinarith [hj.1, hj.2]
        linarith [hj.2, hj'.1]
      · have : (m i : ℤ) ≤ z * (m i : ℤ) := by nlinarith [hj.1, hj.2]
        linarith [hj.1, hj'.2]
    subst hz0
    obtain rfl : j' = j := by simpa using hc1
    refine ⟨rfl, ?_⟩
    have hlt : t i j' < t i (j' + 1) := (hc i).strictMono (by omega)
    have h3 : τ * (t i (j' + 1) - t i j') = τ' * (t i (j' + 1) - t i j') := by
      have : s' = s := by simpa using hz
      rw [hs, hs'] at this
      linarith
    exact mul_right_cancel₀ (sub_pos.2 hlt).ne' h3
  · -- the piece `j'` follows the moved piece: the common time is the start of `j'`
    exfalso
    have hst : s' = t i j' := le_antisymm (by rw [hc2]; exact hsm''.2) hsm'.1
    refine (hc i).y_stop_ne_y_start (j + z * m i) ?_ ?_
    · rw [(hc i).f_add_mul, ← hc2]
      exact hf
    · rw [← hc2, ← hst]
      exact hy''
  · -- the moved piece follows the piece `j'`: the common time is the end of `j'`
    exfalso
    have hst : s' = t i (j' + 1) := le_antisymm hsm'.2 (by rw [← hc3]; exact hsm''.1)
    refine (hc i).y_stop_ne_y_start j' ?_ ?_
    · rw [← hc3, (hc i).f_add_mul]
      exact hf.symm
    · rw [← hst, ← hc3]
      exact hy''.symm

end System

end IsCutStructure

end IdealTriangulation

end Surface
