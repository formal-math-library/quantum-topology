/-
Sums over the two indices at a node.
-/
import Canon.Lemmas.StableMappingClass.Recon.GraphGlue.PairClass
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Basic
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Even

/-!
# Sums over the indices at a node

A node carries two indices, contracted with a matrix; the powers of `ψ` run below a bound.

## Main definitions

* `StableMappingClass.Recon.pairSum K F f`: `∑_{x,y} F(x, y) f(x, y)`.
* `StableMappingClass.Recon.prevTerm G N`: the term before `G N`, zero for `N = 0`.
-/

open DirectSum AlgebraicTopology Finset

noncomputable section

namespace StableMappingClass.Recon

variable {r : ℕ} {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]

/-- The contraction of two indices with a matrix, the powers below `K`. -/
def pairSum (K : ℕ) (F : ℕ × Fin r → ℕ × Fin r → ℂ) (f : ℕ × Fin r → ℕ × Fin r → A) : A :=
  ∑ x ∈ Finset.range K ×ˢ univ, ∑ y ∈ Finset.range K ×ˢ univ, F x y • f x y

variable (K : ℕ) (F : ℕ × Fin r → ℕ × Fin r → ℂ)

/-- Equal terms give equal contractions. -/
theorem pairSum_congr {f f' : ℕ × Fin r → ℕ × Fin r → A} (h : ∀ x y, f x y = f' x y) :
    pairSum K F f = pairSum K F f' := by
  simp only [pairSum, h]

/-- Linear maps pass through. -/
theorem map_pairSum {Φ : Type*} [FunLike Φ A B] [LinearMapClass Φ ℂ A B] (φ : Φ)
    (f : ℕ × Fin r → ℕ × Fin r → A) :
    φ (pairSum K F f) = pairSum K F fun x y => φ (f x y) := by
  simp only [pairSum, map_sum, map_smul]

/-- A sum of terms. -/
theorem pairSum_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ × Fin r → ℕ × Fin r → A) :
    pairSum K F (fun x y => ∑ i ∈ s, f i x y) = ∑ i ∈ s, pairSum K F (f i) := by
  simp only [pairSum, Finset.smul_sum]
  rw [Finset.sum_comm (s := s)]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

/-- A sum of two. -/
theorem pairSum_add (f f' : ℕ × Fin r → ℕ × Fin r → A) :
    pairSum K F (fun x y => f x y + f' x y) = pairSum K F f + pairSum K F f' := by
  simp only [pairSum, smul_add, Finset.sum_add_distrib]

/-- A difference. -/
theorem pairSum_sub (f f' : ℕ × Fin r → ℕ × Fin r → A) :
    pairSum K F (fun x y => f x y - f' x y) = pairSum K F f - pairSum K F f' := by
  simp only [pairSum, smul_sub, Finset.sum_sub_distrib]

/-- A multiple. -/
theorem pairSum_smul (t : ℂ) (f : ℕ × Fin r → ℕ × Fin r → A) :
    pairSum K F (fun x y => t • f x y) = t • pairSum K F f := by
  simp only [pairSum, Finset.smul_sum, smul_comm t]

/-- Two contractions commute. -/
theorem pairSum_comm (L : ℕ) (G : ℕ × Fin r → ℕ × Fin r → ℂ)
    (f : ℕ × Fin r → ℕ × Fin r → ℕ × Fin r → ℕ × Fin r → A) :
    pairSum K F (fun x y => pairSum L G (f x y)) =
      pairSum L G fun u w => pairSum K F fun x y => f x y u w := by
  unfold pairSum
  simp only [Finset.smul_sum]
  refine ((Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans Finset.sum_comm).trans
    (Finset.sum_congr rfl fun u _ => ((Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans
      Finset.sum_comm).trans (Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun y _ => smul_comm _ _ _))

/-- A symmetric matrix does not see the order. -/
theorem pairSum_swap (hF : ∀ x y, F x y = F y x) (f : ℕ × Fin r → ℕ × Fin r → A) :
    pairSum K F (fun x y => f y x) = pairSum K F f := by
  unfold pairSum
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hF y x]

/-- Terms vanishing at large powers do not see the bound. -/
theorem pairSum_eq_of_le {L : ℕ} (hKL : K ≤ L) {f : ℕ × Fin r → ℕ × Fin r → A}
    (h : ∀ x y, K ≤ x.1 ∨ K ≤ y.1 → f x y = 0) : pairSum L F f = pairSum K F f := by
  unfold pairSum
  have hsub : Finset.range K ×ˢ (univ : Finset (Fin r)) ⊆ Finset.range L ×ˢ univ :=
    Finset.product_subset_product_left (Finset.range_subset_range.2 hKL)
  have hout : ∀ x : ℕ × Fin r, x ∉ Finset.range K ×ˢ (univ : Finset (Fin r)) → K ≤ x.1 :=
    fun x hx => by simpa using hx
  refine (Finset.sum_subset hsub fun x _ hx => ?_).symm.trans
    (Finset.sum_congr rfl fun x _ => (Finset.sum_subset hsub fun y _ hy => ?_).symm)
  · exact Finset.sum_eq_zero fun y _ => by rw [h x y (Or.inl (hout x hx)), smul_zero]
  · rw [h x y (Or.inr (hout y hy)), smul_zero]

omit K F

/-- The term before `G N`, zero for `N = 0`. -/
def prevTerm {A : Type*} [Zero A] (G : ℕ → A) : ℕ → A
  | 0 => 0
  | N + 1 => G N

/-- No term before the first. -/
theorem prevTerm_zero {A : Type*} [Zero A] (G : ℕ → A) : prevTerm G 0 = 0 := rfl

/-- The term before a later one. -/
theorem prevTerm_succ {A : Type*} [Zero A] (G : ℕ → A) (N : ℕ) : prevTerm G (N + 1) = G N := rfl

end StableMappingClass.Recon
