/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.StringAlgebra.Basic

/-!
# Sums over the paths of a bipartite graph

Further lemmas on the paths of a `Subfactor.StringGraph`: sums over the paths of length `n + 1` of
functions of the initial part and the end point, the paths of length `0`, and the parity of the
end point.

## Main results

* `Subfactor.StringGraph.Path.sum_init_last`, `Subfactor.StringGraph.Path.sum_sum_init_last`.
* `Subfactor.StringGraph.Path.sum_zero`: a sum over the paths of length `0` is a sum over the
  initial vertices.
* `Subfactor.StringGraph.Path.start_last_iff`: the end point of a path of length `n` is an initial
  vertex exactly when `n` is even.
-/

namespace Subfactor

namespace StringGraph

variable {K : StringGraph}

namespace Path

variable {n : ℕ}

/-- The initial segment of a path starts at the same vertex as the path. -/
@[simp] theorem init_apply_zero (p : K.Path (n + 1)) : p.init.1 0 = p.1 0 :=
  rfl

/-- A sum over a subtype as a sum of a dependent `if`. -/
theorem sum_subtype_eq_sum_dite {ι M : Type*} [Fintype ι] [AddCommMonoid M] (P : ι → Prop)
    [DecidablePred P] (g : {w // P w} → M) :
    ∑ y, g y = ∑ w, if h : P w then g ⟨w, h⟩ else 0 := by
  have h1 : ∑ y : {w // P w}, g y = ∑ y : {w // P w}, if h : P y.1 then g ⟨y.1, h⟩ else 0 :=
    Finset.sum_congr rfl fun y _ => by rw [dif_pos y.2]
  rw [h1, ← Finset.sum_subtype (Finset.univ.filter P) (by simp)
    (fun w => if h : P w then g ⟨w, h⟩ else 0)]
  exact Finset.sum_filter_of_ne fun w _ hw => by
    by_contra hP
    exact hw (dif_neg hP)

/-- A sum over the paths of length `n + 1` of a function of the initial part and the end
point. -/
theorem sum_init_last {M : Type*} [AddCommMonoid M] (H : K.Path n → K.V → M) :
    ∑ ξ : K.Path (n + 1), H ξ.init ξ.last =
      ∑ ξ₀ : K.Path n, ∑ w, if K.adj ξ₀.last w then H ξ₀ w else 0 := by
  rw [sum_path_succ]
  refine Finset.sum_congr rfl fun ξ₀ _ => Finset.sum_congr rfl fun w _ => ?_
  by_cases h : K.adj ξ₀.last w
  · rw [dif_pos h, if_pos h, init_snoc, last_snoc]
  · rw [dif_neg h, if_neg h]

/-- A double sum over the paths of length `n + 1` of a function of the initial parts and the end
points. -/
theorem sum_sum_init_last {M : Type*} [AddCommMonoid M]
    (H : K.Path n → K.V → K.Path n → K.V → M) :
    ∑ ξ : K.Path (n + 1), ∑ ξ' : K.Path (n + 1), H ξ.init ξ.last ξ'.init ξ'.last =
      ∑ ξ₀ : K.Path n, ∑ ξ₀' : K.Path n, ∑ w, ∑ w',
        if K.adj ξ₀.last w ∧ K.adj ξ₀'.last w' then H ξ₀ w ξ₀' w' else 0 := by
  rw [sum_init_last fun ξ₀ w => ∑ ξ' : K.Path (n + 1), H ξ₀ w ξ'.init ξ'.last]
  refine Finset.sum_congr rfl fun ξ₀ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : K.adj ξ₀.last w
  · rw [if_pos h, sum_init_last]
    refine Finset.sum_congr rfl fun ξ₀' _ => Finset.sum_congr rfl fun w' _ => ?_
    by_cases h' : K.adj ξ₀'.last w'
    · rw [if_pos h', if_pos ⟨h, h'⟩]
    · rw [if_neg h', if_neg fun hh => h' hh.2]
  · rw [if_neg h]
    symm
    exact Finset.sum_eq_zero fun ξ₀' _ => Finset.sum_eq_zero fun w' _ =>
      if_neg fun hh => h hh.1

/-- The path of length `0` at an initial vertex. -/
def ofVertex (v : K.V) (hv : K.start v) : K.Path 0 :=
  ⟨fun _ => v, hv, fun i => i.elim0⟩

/-- A sum over the paths of length `0` is a sum over the initial vertices. -/
theorem sum_zero {M : Type*} [AddCommMonoid M] (f : K.Path 0 → M) :
    ∑ p, f p = ∑ v, if h : K.start v then f (ofVertex v h) else 0 := by
  rw [← sum_subtype_eq_sum_dite (fun v => K.start v) fun y => f (ofVertex y.1 y.2)]
  refine (Fintype.sum_equiv ⟨fun p : K.Path 0 => (⟨p.last, p.2.1⟩ : {v // K.start v}),
    fun y => ofVertex y.1 y.2, fun p => ?_, fun y => rfl⟩ _ _ fun p => ?_)
  · exact Path.ext fun i => by
      have : i = Fin.last 0 := Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
      rw [this]
      rfl
  · show f p = f (ofVertex p.last p.2.1)
    congr 1
    exact Path.ext fun i => by
      have : i = Fin.last 0 := Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
      rw [this]
      rfl

/-- The end point of a path of length `n` is an initial vertex exactly when `n` is even. -/
theorem start_last_iff (p : K.Path n) : K.start p.last ↔ Even n := by
  induction n with
  | zero => exact ⟨fun _ => Even.zero, fun _ => p.2.1⟩
  | succ n ih =>
    rw [K.start_iff_not (K.adj_symm p.adj_init_last), ih p.init, Nat.even_add_one]

end Path

end StringGraph

end Subfactor
