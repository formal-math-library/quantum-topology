import Canon.Lemmas.Subfactor.Connection.Defect
import Canon.Lemmas.Subfactor.StringAlgebra.PathSums

/-!
# The norm of the two-cell defect as a sum over the paths

For two biunitary connections `γ`, `γ'` from `K` to `L` and two matrices `c`, `c₂` on the pairs
of vertical edges, the weighted sum of the squares of the entries of
`step (step (cut c)) - cut c₂` at the level `n + 2` is a sum over the paths of `K` of length `n`
of a quantity that depends only on the end of the path: the weighted norm
`Subfactor.Connection.defectNorm` of the two-cell defect over the two-step paths from that
vertex.  In the same way the weighted sum of the squares of the entries of a cut field is the sum
over the paths of the norm `Subfactor.Connection.fieldNorm` of the field over the vertical edges
out of the end of the path.

## Main definitions

* `Subfactor.Connection.defectNorm`.
* `Subfactor.Connection.fieldNorm`.

## Main results

* `Subfactor.Connection.sum_normSq_stepMat_stepMat_sub`.
* `Subfactor.Connection.sum_normSq_cutField`.
-/

open Matrix
open scoped ComplexConjugate Kronecker

namespace Subfactor

namespace Connection

variable {K L : StringGraph} {γ γ' : Connection K L} {n : ℕ}

/-- The weighted norm of the defect over the two-step paths from a vertex. -/
noncomputable def defectNorm (γ γ' : Connection K L) (c c₂ : Matrix γ'.E γ.E ℂ) (v : K.V) :
    ℝ :=
  ∑ u, ∑ w, ∑ u', ∑ w', if K.adj v u ∧ K.adj u w ∧ K.adj v u' ∧ K.adj u' w' then
    ∑ f, ∑ e, L.μ (γ.t e) * Complex.normSq (defect γ γ' c c₂ v u w u' w' f e) else 0

/-- The weighted norm of a field over the vertical edges out of a vertex. -/
noncomputable def fieldNorm (γ γ' : Connection K L) (d : Matrix γ'.E γ.E ℂ) (v : K.V) : ℝ :=
  ∑ f, ∑ e, if γ'.s f = v ∧ γ.s e = v then L.μ (γ.t e) * Complex.normSq (d f e) else 0

/-- The weighted sum of the squares of the entries of the difference, two levels up, between the
cut field of `c` and the cut field of `c₂` is the sum over the paths of length `n` of the norm of
the defect at their ends. -/
theorem sum_normSq_stepMat_stepMat_sub (c c₂ : Matrix γ'.E γ.E ℂ) :
    ∑ p : K.Path (n + 2) × γ'.E, ∑ p' : K.Path (n + 2) × γ.E, L.μ (γ.t p'.2) *
        Complex.normSq
          ((stepMat (stepMat (cutField γ γ' n c)) - cutField γ γ' (n + 2) c₂) p p') =
      ∑ ξ₀ : K.Path n, defectNorm γ γ' c c₂ ξ₀.last := by
  have h1 : ∀ (p : K.Path (n + 2) × γ'.E) (p' : K.Path (n + 2) × γ.E), L.μ (γ.t p'.2) *
        Complex.normSq
          ((stepMat (stepMat (cutField γ γ' n c)) - cutField γ γ' (n + 2) c₂) p p') =
      if p.1.init.init = p'.1.init.init then L.μ (γ.t p'.2) * Complex.normSq
        (defect γ γ' c c₂ p.1.init.init.last p.1.init.last p.1.last p'.1.init.last p'.1.last
          p.2 p'.2) else 0 := by
    intro p p'
    rw [stepMat_stepMat_cutField_sub]
    by_cases h : p.1.init.init = p'.1.init.init
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, map_zero, mul_zero]
  refine (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => h1 p p').trans ?_
  rw [Fintype.sum_prod_type]
  have h2 : ∀ (ξ : K.Path (n + 2)) (f : γ'.E),
      (∑ p' : K.Path (n + 2) × γ.E, if ξ.init.init = p'.1.init.init then L.μ (γ.t p'.2) *
        Complex.normSq (defect γ γ' c c₂ ξ.init.init.last ξ.init.last ξ.last p'.1.init.last
          p'.1.last f p'.2) else 0) =
      ∑ ξ' : K.Path (n + 2), ∑ e, if ξ.init.init = ξ'.init.init then L.μ (γ.t e) *
        Complex.normSq (defect γ γ' c c₂ ξ.init.init.last ξ.init.last ξ.last ξ'.init.last
          ξ'.last f e) else 0 := fun ξ f => Fintype.sum_prod_type _
  refine (Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun f _ => h2 ξ f).trans ?_
  have h3 : ∀ ξ : K.Path (n + 2),
      (∑ f : γ'.E, ∑ ξ' : K.Path (n + 2), ∑ e : γ.E, if ξ.init.init = ξ'.init.init then
        L.μ (γ.t e) * Complex.normSq (defect γ γ' c c₂ ξ.init.init.last ξ.init.last ξ.last
          ξ'.init.last ξ'.last f e) else 0) =
      ∑ ξ' : K.Path (n + 2), if ξ.init.init = ξ'.init.init then
        (fun v u w u' w' => ∑ f : γ'.E, ∑ e : γ.E, L.μ (γ.t e) *
          Complex.normSq (defect γ γ' c c₂ v u w u' w' f e))
        ξ.init.init.last ξ.init.last ξ.last ξ'.init.last ξ'.last else 0 := by
    intro ξ
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ' _ => ?_
    by_cases h : ξ.init.init = ξ'.init.init
    · simp only [if_pos h]
    · simp only [if_neg h, Finset.sum_const_zero]
  refine (Finset.sum_congr rfl fun ξ _ => h3 ξ).trans ?_
  exact K.sum_path_add_two_tail n fun v u w u' w' => ∑ f : γ'.E, ∑ e : γ.E, L.μ (γ.t e) *
    Complex.normSq (defect γ γ' c c₂ v u w u' w' f e)

/-- The weighted sum of the squares of the entries of a cut field is the sum over the paths of
length `n` of the norm of the field at their ends. -/
theorem sum_normSq_cutField (d : Matrix γ'.E γ.E ℂ) :
    ∑ p : K.Path n × γ'.E, ∑ p' : K.Path n × γ.E,
        L.μ (γ.t p'.2) * Complex.normSq (cutField γ γ' n d p p') =
      ∑ ξ₀ : K.Path n, fieldNorm γ γ' d ξ₀.last := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun f _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single ξ]
  · refine Finset.sum_congr rfl fun e _ => ?_
    change L.μ (γ.t e) * Complex.normSq
      (if ξ = ξ ∧ γ'.s f = ξ.last ∧ γ.s e = ξ.last then d f e else 0) = _
    by_cases h : γ'.s f = ξ.last ∧ γ.s e = ξ.last
    · rw [if_pos ⟨rfl, h⟩, if_pos h]
    · rw [if_neg fun hh => h hh.2, if_neg h, map_zero, mul_zero]
  · intro ξ' _ hξ'
    refine Finset.sum_eq_zero fun e _ => ?_
    change L.μ (γ.t e) * Complex.normSq
      (if ξ = ξ' ∧ γ'.s f = ξ.last ∧ γ.s e = ξ.last then d f e else 0) = _
    rw [if_neg fun hh => hξ' hh.1.symm, map_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Connection

end Subfactor
