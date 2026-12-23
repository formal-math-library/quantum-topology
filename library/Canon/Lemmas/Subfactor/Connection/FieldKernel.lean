/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.Connection.CellBlock
import Canon.Lemmas.Subfactor.Connection.DefectNorm
import Canon.Lemmas.Subfactor.Connection.FlatHom

/-!
# The kernel of the two-cell defect

For two biunitary connections `γ`, `γ'` from `K` to `L` and two fields `c`, `c₂` on the pairs of
parallel vertical edges, the two-cell defect `Subfactor.Connection.defect` measures how far the
field `c`, moved two levels up, is from the field `c₂`.  On the vertical edges out of the end
points of the two paths it is the double conjugation of `c` by the cells minus `c₂`
(`Subfactor.Connection.defect_eq_cellConj_cellConj_sub`).  Hence, if the defect vanishes on the
two-step paths out of the vertices of one class of the bipartition of `K`, the field `c` agrees
over that class with a flat field (`Subfactor.Connection.exists_flat_of_defect_eq_zero`, and
`Subfactor.Connection.exists_flat_of_defectNorm_eq_zero` in terms of the weighted norm of the
defect): this is the kernel in the stability of the intertwiners.
-/

open Matrix
open scoped ComplexConjugate Kronecker

namespace Subfactor

/-- Along an edge the two classes of the bipartition alternate: the class "initial if and only
if `P`" on one end is its complement on the other. -/
theorem StringGraph.start_iff_iff_not (K : StringGraph) (P : Prop) {a b : K.V}
    (hab : K.adj a b) : (K.start a ↔ P) ↔ ¬ (K.start b ↔ P) := by
  have h1 := K.start_iff_not hab
  tauto

namespace Connection

variable {K L : StringGraph} {γ γ' : Connection K L}

/-- The two-cell defect of a pair of fields, on a pair of vertical edges out of the end points
of the two paths, is the double conjugation of the first field by the cells minus the second
field. -/
theorem defect_eq_cellConj_cellConj_sub (c c₂ : Matrix γ'.E γ.E ℂ) (v u u' : K.V) (f : γ'.E)
    (e : γ.E) :
    defect γ γ' c c₂ v u (γ'.s f) u' (γ.s e) f e =
      cellConj γ γ' u u' (cellConj γ γ' v v c) f e -
        if u = u' ∧ γ'.s f = γ.s e then c₂ f e else 0 := by
  rw [defect, cellConj_apply]
  congr 1
  · by_cases ht : γ'.t f = γ.t e
    · have c1 : γ'.s f = γ'.s f ∧ γ.s e = γ.s e ∧ γ'.t f = γ.t e := ⟨rfl, rfl, ht⟩
      rw [if_pos c1, if_pos ht]
      refine Finset.sum_congr rfl fun f₂ _ => Finset.sum_congr rfl fun e₂ _ => ?_
      rw [cellConj_apply]
      by_cases hs : γ'.s f₂ = u ∧ γ.s e₂ = u'
      · rw [if_pos hs]
        by_cases ht₂ : γ'.t f₂ = γ.t e₂
        · have c2 : γ'.s f₂ = u ∧ γ.s e₂ = u' ∧ γ'.t f₂ = γ.t e₂ := ⟨hs.1, hs.2, ht₂⟩
          rw [if_pos c2, if_pos ht₂]
          congr 2
          refine Finset.sum_congr rfl fun f₁ _ => Finset.sum_congr rfl fun e₁ _ => ?_
          by_cases hv : γ'.s f₁ = v ∧ γ.s e₁ = v
          · rw [if_pos hv, if_pos hv]
          · rw [if_neg hv, if_neg hv, mul_zero, zero_mul]
        · have c2 : ¬ (γ'.s f₂ = u ∧ γ.s e₂ = u' ∧ γ'.t f₂ = γ.t e₂) := fun hh => ht₂ hh.2.2
          rw [if_neg c2, if_neg ht₂]
      · have c2 : ¬ (γ'.s f₂ = u ∧ γ.s e₂ = u' ∧ γ'.t f₂ = γ.t e₂) := fun hh =>
          hs ⟨hh.1, hh.2.1⟩
        rw [if_neg c2, if_neg hs, mul_zero, zero_mul]
    · have c1 : ¬ (γ'.s f = γ'.s f ∧ γ.s e = γ.s e ∧ γ'.t f = γ.t e) := fun hh => ht hh.2.2
      rw [if_neg c1, if_neg ht]
  · by_cases hu : u = u' ∧ γ'.s f = γ.s e
    · have c1 : u = u' ∧ γ'.s f = γ.s e ∧ γ'.s f = γ'.s f ∧ γ.s e = γ'.s f :=
        ⟨hu.1, hu.2, rfl, hu.2.symm⟩
      rw [if_pos hu, if_pos c1]
    · have c1 : ¬ (u = u' ∧ γ'.s f = γ.s e ∧ γ'.s f = γ'.s f ∧ γ.s e = γ'.s f) := fun hh =>
        hu ⟨hh.1, hh.2.1⟩
      rw [if_neg hu, if_neg c1]

/-- **The kernel of the two-cell defect.** If the defect of the fields `c`, `c₂` vanishes on the
two-step paths out of the vertices of one class `P` of the bipartition, then `c` agrees over
that class with a flat field. -/
theorem exists_flat_of_defect_eq_zero (P : K.V → Prop) [DecidablePred P]
    (hP : ∀ a b, K.adj a b → (P a ↔ ¬ P b)) {c c₂ : Matrix γ'.E γ.E ℂ}
    (hc : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c f e = 0)
    (hc₂ : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c₂ f e = 0)
    (h : ∀ v, P v → ∀ u w u' w', K.adj v u → K.adj u w → K.adj v u' → K.adj u' w' →
      ∀ f e, defect γ γ' c c₂ v u w u' w' f e = 0) :
    ∃ g ∈ Flat γ γ', ∀ f e, P (γ.s e) → g f e = c f e := by
  refine exists_mem_flat_of_cellConj_cellConj P hP hc hc₂ fun v hv a a₁ f₃ e₃ ha ha₁ hf he => ?_
  have h1 := h v hv a (γ'.s f₃) a₁ (γ.s e₃) ha hf ha₁ he f₃ e₃
  rw [defect_eq_cellConj_cellConj_sub, sub_eq_zero] at h1
  rw [h1]
  by_cases haa : a = a₁
  · rw [if_pos haa]
    by_cases hs : γ'.s f₃ = γ.s e₃
    · rw [if_pos ⟨haa, hs⟩]
    · rw [if_neg fun hh => hs hh.2, hc₂ f₃ e₃ fun hh => hs hh.1]
  · rw [if_neg haa, if_neg fun hh => haa hh.1]

/-- The kernel in terms of the weighted norm of the defect: if it vanishes at the vertices of one
class of the bipartition, the field `c` agrees over that class with a flat field. -/
theorem exists_flat_of_defectNorm_eq_zero (P : Prop) [Decidable P] {c c₂ : Matrix γ'.E γ.E ℂ}
    (hc : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c f e = 0)
    (hc₂ : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c₂ f e = 0)
    (h : ∀ v, (K.start v ↔ P) → defectNorm γ γ' c c₂ v = 0) :
    ∃ g ∈ Flat γ γ', ∀ f e, (K.start (γ.s e) ↔ P) → g f e = c f e := by
  refine exists_flat_of_defect_eq_zero (fun v => K.start v ↔ P)
    (fun a b hab => K.start_iff_iff_not P hab) hc hc₂
    fun v hv u w u' w' hu hw hu' hw' f e => ?_
  have hfe : ∀ u w u' w', 0 ≤ ∑ f, ∑ e,
      L.μ (γ.t e) * Complex.normSq (defect γ γ' c c₂ v u w u' w' f e) := fun u w u' w' =>
    Finset.sum_nonneg fun f _ => Finset.sum_nonneg fun e _ =>
      mul_nonneg (L.μ_pos _).le (Complex.normSq_nonneg _)
  have hnn : ∀ u w u' w', 0 ≤ (if K.adj v u ∧ K.adj u w ∧ K.adj v u' ∧ K.adj u' w' then
      ∑ f, ∑ e, L.μ (γ.t e) * Complex.normSq (defect γ γ' c c₂ v u w u' w' f e) else 0) := by
    intro u w u' w'
    split_ifs
    · exact hfe u w u' w'
    · exact le_rfl
  have h1 := h v hv
  rw [defectNorm] at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => Finset.sum_nonneg fun w _ =>
    Finset.sum_nonneg fun u' _ => Finset.sum_nonneg fun w' _ => hnn u w u' w').1 h1 u
    (Finset.mem_univ _)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => Finset.sum_nonneg fun u' _ =>
    Finset.sum_nonneg fun w' _ => hnn u w u' w').1 h2 w (Finset.mem_univ _)
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun u' _ =>
    Finset.sum_nonneg fun w' _ => hnn u w u' w').1 h3 u' (Finset.mem_univ _)
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun w' _ => hnn u w u' w').1 h4 w'
    (Finset.mem_univ _)
  rw [if_pos ⟨hu, hw, hu', hw'⟩] at h5
  have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun f _ => Finset.sum_nonneg fun e _ =>
    mul_nonneg (L.μ_pos _).le (Complex.normSq_nonneg _)).1 h5 f (Finset.mem_univ _)
  have h7 := (Finset.sum_eq_zero_iff_of_nonneg fun e _ =>
    mul_nonneg (L.μ_pos _).le (Complex.normSq_nonneg _)).1 h6 e (Finset.mem_univ _)
  exact Complex.normSq_eq_zero.1 ((mul_eq_zero.1 h7).resolve_left (L.μ_pos _).ne')

end Connection

end Subfactor
