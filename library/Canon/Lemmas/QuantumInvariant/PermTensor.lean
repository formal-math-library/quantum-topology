/-
Operators on a tensor power that act on every factor and then permute the factors.
-/
import Canon.Lemmas.QuantumInvariant.LongKnotTrace
import Canon.Lemmas.QuantumInvariant.DropLast

/-!
# Operators that act on the tensor factors and permute them

On the tensor power of a space with basis `I`, with the factors indexed by the sites `κ`, a
permutation `σ` of the sites and a matrix `z m` for every site `m` give the operator
`SiteMatrix.permTensor σ z`: it applies `z m` to the factor at the site `m` and puts the result
at the site `σ m`.  The operator of a braid word, each of whose letters is expanded as a sum of
terms `flip ∘ (A ⊗ B)`, is a sum of such operators, `σ` being the permutation of the braid and
`z m` the product of the matrices met along the strand that starts at the site `m`.

The partial trace over the last factor, after multiplication by a matrix `G` at that factor, of
such an operator is an operator of the same kind on one factor less: the strand that arrives at
the last site is joined, through `G`, to the strand that leaves it.  For a permutation with one
orbit this can be repeated until one factor is left, and the result is the product of the
matrices along the whole closed strand, cut open at the first site.

## Main definitions

* `SiteMatrix.permTensor σ z`: the operator that applies `z m` at the site `m` and moves the
  factor to the site `σ m`.

## Main results

* `SiteMatrix.permTensor_mul`: the product of two such operators.
* `SiteMatrix.pair_eq_permTensor`: the operator on two sites of the flip of `A ⊗ B`.
* `SiteMatrix.ptraceLast_single_mul_permTensor`: the twisted partial trace over the last factor
  is the operator of the permutation `Equiv.Perm.dropLast σ`, which skips the last point.
* `SiteMatrix.longTrace_zero_permTensor`: on one factor the operator is the matrix at the site.
-/

namespace SiteMatrix

open Equiv.Perm

variable {k : Type*} [CommRing k] {I : Type*} [Fintype I] [DecidableEq I]

section PermTensor

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The operator on the tensor power over the sites `κ` that applies the matrix `z m` to the
factor at the site `m` and puts the result at the site `σ m`.  Rows are indexed by the labelling
of the result: the entry in row `f` and column `g` is the product over the sites `m` of the
entries `z m (f (σ m)) (g m)`. -/
def permTensor (σ : Equiv.Perm κ) (z : κ → Matrix I I k) : Matrix (κ → I) (κ → I) k :=
  Matrix.of fun f g => ∏ m, z m (f (σ m)) (g m)

omit [Fintype I] [DecidableEq I] [DecidableEq κ] in
/-- Entries of `permTensor`. -/
theorem permTensor_apply (σ : Equiv.Perm κ) (z : κ → Matrix I I k) (f g : κ → I) :
    permTensor σ z f g = ∏ m, z m (f (σ m)) (g m) :=
  rfl

omit [Fintype I] [DecidableEq κ] in
/-- The identity permutation with the identity matrix at every site gives the identity. -/
theorem permTensor_one : permTensor (1 : Equiv.Perm κ) (fun _ => (1 : Matrix I I k)) = 1 := by
  ext f g
  have h1 : ∀ m : κ, (1 : Matrix I I k) (f ((1 : Equiv.Perm κ) m)) (g m) =
      if f m = g m then 1 else 0 := fun m => by
    rw [Equiv.Perm.one_apply, Matrix.one_apply]
  rw [permTensor_apply, Matrix.one_apply, Finset.prod_congr rfl fun m _ => h1 m,
    Fintype.prod_boole]
  by_cases h : f = g
  · rw [if_pos h, if_pos fun j => congrFun h j]
  · rw [if_neg h, if_neg fun h' => h (funext h')]

omit [DecidableEq I] in
/-- The product of two operators that act on the factors and permute them: the factor at the
site `m` is first acted on by `y m` and moved to the site `τ m`, where `z (τ m)` acts on it
before it is moved to the site `σ (τ m)`. -/
theorem permTensor_mul (σ τ : Equiv.Perm κ) (z y : κ → Matrix I I k) :
    permTensor σ z * permTensor τ y = permTensor (σ * τ) fun m => z (τ m) * y m := by
  ext f g
  rw [Matrix.mul_apply, permTensor_apply]
  simp only [Matrix.mul_apply, Equiv.Perm.coe_mul, Function.comp_apply, permTensor_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Fintype.sum_equiv (Equiv.arrowCongr τ.symm (Equiv.refl I)) _ _ fun h => ?_
  rw [Finset.prod_mul_distrib, ← Equiv.prod_comp τ fun m => z m (f (σ m)) (h m)]
  rfl

omit [Fintype I] in
/-- The operator on the two sites `p`, `q` of the flip of `A ⊗ B`, whose entries are
`A a.1 b.2 * B a.2 b.1`, exchanges the two sites: `B` acts on the factor at `p`, which goes to
`q`, and `A` acts on the factor at `q`, which goes to `p`. -/
theorem pair_eq_permTensor {p q : κ} (hpq : p ≠ q) (A B : Matrix I I k) :
    pair p q (Matrix.of fun a b => A a.1 b.2 * B a.2 b.1) =
      permTensor (Equiv.swap p q) fun m => if m = p then B else if m = q then A else 1 := by
  ext f g
  rw [pair_apply, permTensor_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p),
    ← Finset.mul_prod_erase (Finset.univ.erase p) _
      (Finset.mem_erase.2 ⟨hpq.symm, Finset.mem_univ q⟩)]
  have hrest : ∏ m ∈ (Finset.univ.erase p).erase q,
      (if m = p then B else if m = q then A else (1 : Matrix I I k)) (f (Equiv.swap p q m)) (g m) =
      if ∀ l, l ≠ p → l ≠ q → f l = g l then 1 else 0 := by
    have h1 : ∀ m ∈ (Finset.univ.erase p).erase q,
        (if m = p then B else if m = q then A else (1 : Matrix I I k)) (f (Equiv.swap p q m))
          (g m) = if f m = g m then 1 else 0 := by
      intro m hm
      have hmq : m ≠ q := Finset.ne_of_mem_erase hm
      have hmp : m ≠ p := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
      rw [if_neg hmp, if_neg hmq, Equiv.swap_apply_of_ne_of_ne hmp hmq, Matrix.one_apply]
    rw [Finset.prod_congr rfl h1, Finset.prod_boole]
    by_cases h2 : ∀ l, l ≠ p → l ≠ q → f l = g l
    · rw [if_pos h2, if_pos fun l hl => h2 l
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)) (Finset.ne_of_mem_erase hl)]
    · rw [if_neg h2, if_neg fun h3 => h2 fun l hlp hlq => h3 l
        (Finset.mem_erase.2 ⟨hlq, Finset.mem_erase.2 ⟨hlp, Finset.mem_univ l⟩⟩)]
  rw [hrest, if_pos rfl, if_neg hpq.symm, if_pos rfl, Equiv.swap_apply_left,
    Equiv.swap_apply_right, Matrix.of_apply]
  split_ifs
  · ring
  · ring

end PermTensor

section PartialTrace

variable {m : ℕ}

/-- The partial trace over the last factor, after multiplication by `G` at that factor, of an
operator that acts on the factors and permutes them, when the last site is not fixed: the
strand arriving at the last site is joined through `G` to the strand leaving it. -/
theorem ptraceLast_single_mul_permTensor (σ : Equiv.Perm (Fin (m + 1)))
    (h : σ (Fin.last m) ≠ Fin.last m) (G : Matrix I I k) (z : Fin (m + 1) → Matrix I I k) :
    ptraceLast (single (Fin.last m) G * permTensor σ z) =
      permTensor (dropLast σ) fun j =>
        if σ j.castSucc = Fin.last m then z (Fin.last m) * G * z j.castSucc
        else z j.castSucc := by
  obtain ⟨j0, hj0⟩ : ∃ j0 : Fin m, σ j0.castSucc = Fin.last m := by
    have hne : σ.symm (Fin.last m) ≠ Fin.last m := fun hh =>
      h (by rw [← hh, Equiv.apply_symm_apply, hh])
    obtain ⟨j0, hj0⟩ := Fin.exists_castSucc_eq.2 hne
    exact ⟨j0, by rw [hj0, Equiv.apply_symm_apply]⟩
  have hlast : σ (Fin.last m) = (dropLast σ j0).castSucc := by
    rw [castSucc_dropLast, if_pos hj0]
  have hother : ∀ j : Fin m, j ≠ j0 → σ j.castSucc ≠ Fin.last m := fun j hj hh =>
    hj (Fin.castSucc_injective _ (σ.injective (hh.trans hj0.symm)))
  ext b a
  have hL : ∀ x y : I,
      permTensor σ z (Fin.snoc b y) (Fin.snoc a x) =
        z (Fin.last m) (b (dropLast σ j0)) x * (z j0.castSucc y (a j0) *
          ∏ j ∈ Finset.univ.erase j0, z j.castSucc (b (dropLast σ j)) (a j)) := by
    intro x y
    rw [permTensor_apply, Fin.prod_univ_castSucc, hlast, Fin.snoc_castSucc, Fin.snoc_last,
      mul_comm]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0), hj0, Fin.snoc_last,
      Fin.snoc_castSucc]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have h1 : σ j.castSucc = (dropLast σ j).castSucc := by
      rw [castSucc_dropLast, if_neg (hother j (Finset.ne_of_mem_erase hj))]
    rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc]
  have hR : permTensor (dropLast σ) (fun j =>
        if σ j.castSucc = Fin.last m then z (Fin.last m) * G * z j.castSucc
        else z j.castSucc) b a =
      (z (Fin.last m) * G * z j0.castSucc) (b (dropLast σ j0)) (a j0) *
        ∏ j ∈ Finset.univ.erase j0, z j.castSucc (b (dropLast σ j)) (a j) := by
    rw [permTensor_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0), if_pos hj0]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [if_neg (hother j (Finset.ne_of_mem_erase hj))]
  rw [hR, ptraceLast_apply]
  simp only [single_last_mul_apply, Fin.snoc_last, Fin.init_snoc, hL]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  ring

end PartialTrace

section LongTrace

/-- On one factor nothing is traced out: the operator is the matrix at the one site. -/
theorem longTrace_zero_permTensor (G : Matrix I I k) (σ : Equiv.Perm (Fin 1))
    (z : Fin 1 → Matrix I I k) : longTrace G 0 (permTensor σ z) = z 0 := by
  ext a b
  rw [longTrace_zero, permTensor_apply, Fin.prod_univ_one]

end LongTrace

end SiteMatrix
