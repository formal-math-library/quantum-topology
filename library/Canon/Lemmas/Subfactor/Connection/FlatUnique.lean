import Canon.Lemmas.Subfactor.Connection.Flat
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# A flat field is determined by its values over one vertex

A flat field between two biunitary connections of a connected graph `K` that vanishes on the
vertical edges out of one vertex of `K` vanishes: unitarity of the columns of the cells carries
the vanishing from a vertex to its neighbours.  Hence the space of the flat fields has dimension
at most the number of the pairs of parallel vertical edges out of any one vertex.

## Main results

* `Subfactor.Connection.Flat.eq_zero_of_forall`: a flat field that vanishes over one vertex is
  zero.
* `Subfactor.Connection.finrank_flat_le`: the bound of the dimension.
-/

open Matrix
open scoped ComplexConjugate

namespace Subfactor

namespace Connection

variable {K L : StringGraph} {γ γ' : Connection K L}

/-- A flat field that vanishes on the vertical edges out of a vertex vanishes on those out of its
neighbours. -/
theorem Flat.eq_zero_of_adj {c : Matrix γ'.E γ.E ℂ} (hc : c ∈ Flat γ γ') {a a' : K.V}
    (haa : K.adj a a') (h : ∀ f e, γ.s e = a → c f e = 0) (f₀ : γ'.E) (e' : γ.E)
    (he' : γ.s e' = a') : c f₀ e' = 0 := by
  by_cases hp : γ'.s f₀ = γ.s e' ∧ γ'.t f₀ = γ.t e'
  swap
  · exact hc.1 f₀ e' hp
  have h0 : ∀ f, γ'.s f = a → ∑ f', γ'.W f f' * c f' e' = 0 := by
    intro f hf
    rw [← Flat.sum_mul_W hc f e']
    refine Finset.sum_eq_zero fun e _ => ?_
    by_cases hs : γ.s e = a
    · rw [h f e hs, zero_mul]
    · rw [hc.1 f e fun hh => hs (hh.1 ▸ hf), zero_mul]
  have key : ∑ f, (if γ'.s f = a then conj (γ'.W f f₀) * ∑ f', γ'.W f f' * c f' e' else 0) =
      c f₀ e' := by
    calc ∑ f, (if γ'.s f = a then conj (γ'.W f f₀) * ∑ f', γ'.W f f' * c f' e' else 0)
        = ∑ f', (∑ f, if γ'.s f = a then conj (γ'.W f f₀) * γ'.W f f' else 0) * c f' e' := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun f _ => ?_
          by_cases hf : γ'.s f = a
          · simp only [if_pos hf, Finset.mul_sum, mul_assoc]
          · simp only [if_neg hf, zero_mul, Finset.sum_const_zero]
      _ = ∑ f', (if f₀ = f' then 1 else 0) * c f' e' := by
          refine Finset.sum_congr rfl fun f' _ => ?_
          by_cases hp' : γ'.s f' = γ.s e' ∧ γ'.t f' = γ.t e'
          · rw [γ'.unitary_right f₀ f' a (hp.2.trans hp'.2.symm) (by rw [hp.1, he']; exact haa)
              (by rw [hp'.1, he']; exact haa)]
          · rw [hc.1 f' e' hp', mul_zero, mul_zero]
      _ = c f₀ e' := by
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← key]
  refine Finset.sum_eq_zero fun f _ => ?_
  split_ifs with hf
  · rw [h0 f hf, mul_zero]
  · rfl

/-- A flat field of a connected graph that vanishes on the vertical edges out of one vertex is
zero. -/
theorem Flat.eq_zero_of_forall {c : Matrix γ'.E γ.E ℂ} (hK : K.IsConnected) (hc : c ∈ Flat γ γ')
    (v : K.V) (h : ∀ f e, γ.s e = v → c f e = 0) : c = 0 := by
  have hall : ∀ b, Relation.ReflTransGen K.adj v b → ∀ f e, γ.s e = b → c f e = 0 := by
    intro b hb
    induction hb with
    | refl => exact h
    | tail _ hab ih => exact fun f e he => Flat.eq_zero_of_adj hc hab ih f e he
  ext f e
  exact hall _ (hK v (γ.s e)) f e rfl

/-- The bound of the dimension of the flat fields by the pairs of parallel edges out of one
vertex. -/
theorem finrank_flat_le (hK : K.IsConnected) (γ γ' : Connection K L) (v : K.V) :
    Module.finrank ℂ (Flat γ γ') ≤
      Fintype.card {p : γ'.E × γ.E // γ.s p.2 = v ∧ γ'.s p.1 = v ∧ γ'.t p.1 = γ.t p.2} := by
  let φ : Flat γ γ' →ₗ[ℂ]
      ({p : γ'.E × γ.E // γ.s p.2 = v ∧ γ'.s p.1 = v ∧ γ'.t p.1 = γ.t p.2} → ℂ) :=
    { toFun := fun c p => c.1 p.1.1 p.1.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc0
    refine Subtype.ext (Flat.eq_zero_of_forall hK c.2 v fun f e he => ?_)
    by_cases hp : γ'.s f = γ.s e ∧ γ'.t f = γ.t e
    · exact congrFun hc0 ⟨(f, e), he, hp.1.trans he, hp.2⟩
    · exact c.2.1 f e hp
  calc Module.finrank ℂ (Flat γ γ')
      ≤ Module.finrank ℂ
          ({p : γ'.E × γ.E // γ.s p.2 = v ∧ γ'.s p.1 = v ∧ γ'.t p.1 = γ.t p.2} → ℂ) :=
        LinearMap.finrank_le_finrank_of_injective hφ
    _ = Fintype.card {p : γ'.E × γ.E // γ.s p.2 = v ∧ γ'.s p.1 = v ∧ γ'.t p.1 = γ.t p.2} :=
        Module.finrank_fintype_fun_eq_card ℂ

end Connection

end Subfactor
