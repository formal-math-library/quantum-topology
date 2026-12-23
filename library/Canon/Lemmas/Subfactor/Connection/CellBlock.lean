/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.Connection.FlatCell

/-!
# The blocks of the cells of a biunitary connection

For a `Subfactor.Connection` `γ` from `K` to `L`, a vertex `a` of `K` and a vertex `d` of `L`,
the cells whose left edge starts at `a` and whose right edge ends at `d` form the block
`γ.cellBlock a d`, a partial isometry from the right edges onto the left edges
(`Subfactor.Connection.cellBlock_mul_conjTranspose_cellBlock`).  Conjugation by these blocks,
`Subfactor.Connection.cellConj`, is the step from one level of the string algebra to the next on
the matrices indexed by the vertical edges.

A field `c` whose step over the vertices of one class of the bipartition is again a field `c₁`
satisfies `c * W = W' * c₁` on the rows over that class
(`Subfactor.Connection.sum_mul_W_eq_of_cellConj`), and a field whose double step is a field
agrees over that class with a flat field
(`Subfactor.Connection.exists_mem_flat_of_cellConj_cellConj`): this is the kernel of the two-cell
defect in the stability of the intertwiners.

## Main definitions

* `Subfactor.Connection.cellBlock`, `Subfactor.Connection.rowProj`,
  `Subfactor.Connection.colProj`, `Subfactor.Connection.cellConj`.
-/

open Matrix
open scoped ComplexConjugate

namespace Subfactor

namespace Connection

variable {K L : StringGraph} (γ γ' : Connection K L)

/-- Unitarity of the rows of the cells, with the adjacency of one of the two left edges only. -/
theorem sum_W_mul_conj_W (e₁ e₂ : γ.E) (d : L.V) (hs : γ.s e₁ = γ.s e₂)
    (h : L.adj (γ.t e₁) d ∨ L.adj (γ.t e₂) d) :
    ∑ e', (if γ.t e' = d then γ.W e₁ e' * conj (γ.W e₂ e') else 0) = if e₁ = e₂ then 1 else 0 := by
  by_cases h₁ : L.adj (γ.t e₁) d
  · by_cases h₂ : L.adj (γ.t e₂) d
    · exact γ.unitary_left e₁ e₂ d hs h₁ h₂
    · have hne : ¬ e₁ = e₂ := fun he => h₂ (he ▸ h₁)
      rw [if_neg hne]
      refine Finset.sum_eq_zero fun e' _ => ?_
      by_cases ht : γ.t e' = d
      · have hz : γ.W e₂ e' = 0 := γ.W_eq_zero e₂ e' fun hh => h₂ (ht ▸ hh.2)
        rw [if_pos ht, hz, map_zero, mul_zero]
      · rw [if_neg ht]
  · have h₂ : L.adj (γ.t e₂) d := h.resolve_left h₁
    have hne : ¬ e₁ = e₂ := fun he => h₁ (he ▸ h₂)
    rw [if_neg hne]
    refine Finset.sum_eq_zero fun e' _ => ?_
    by_cases ht : γ.t e' = d
    · have hz : γ.W e₁ e' = 0 := γ.W_eq_zero e₁ e' fun hh => h₁ (ht ▸ hh.2)
      rw [if_pos ht, hz, zero_mul]
    · rw [if_neg ht]

/-- The block of the cells whose left edge starts at `a` and whose right edge ends at `d`. -/
def cellBlock (a : K.V) (d : L.V) : Matrix γ.E γ.E ℂ :=
  Matrix.of fun e e' => if γ.s e = a ∧ γ.t e' = d then γ.W e e' else 0

/-- The entries of a block of the cells. -/
theorem cellBlock_apply (a : K.V) (d : L.V) (e e' : γ.E) :
    γ.cellBlock a d e e' = if γ.s e = a ∧ γ.t e' = d then γ.W e e' else 0 :=
  rfl

/-- The projection onto the vertical edges out of `a` whose lower end is a neighbour of `d`: the
left edges of the cells of the block `(a, d)`. -/
def rowProj (a : K.V) (d : L.V) : Matrix γ.E γ.E ℂ :=
  Matrix.diagonal fun e => if γ.s e = a ∧ L.adj (γ.t e) d then 1 else 0

/-- The projection onto the vertical edges into `d` whose upper end is a neighbour of `a`: the
right edges of the cells of the block `(a, d)`. -/
def colProj (a : K.V) (d : L.V) : Matrix γ.E γ.E ℂ :=
  Matrix.diagonal fun e => if γ.t e = d ∧ K.adj a (γ.s e) then 1 else 0

/-- The blocks of the cells are coisometries onto their left edges, and different blocks over one
vertex of `K` are orthogonal. -/
theorem cellBlock_mul_conjTranspose_cellBlock (a : K.V) (d d' : L.V) :
    γ.cellBlock a d * (γ.cellBlock a d')ᴴ = if d = d' then γ.rowProj a d else 0 := by
  ext e₁ e₂
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, cellBlock_apply]
  by_cases hd : d = d'
  · subst hd
    rw [if_pos rfl, rowProj, Matrix.diagonal_apply]
    by_cases hs : γ.s e₁ = a ∧ γ.s e₂ = a
    · have h1 : ∀ e', (if γ.s e₁ = a ∧ γ.t e' = d then γ.W e₁ e' else 0) *
          star (if γ.s e₂ = a ∧ γ.t e' = d then γ.W e₂ e' else 0) =
          if γ.t e' = d then γ.W e₁ e' * conj (γ.W e₂ e') else 0 := by
        intro e'
        by_cases ht : γ.t e' = d
        · have c1 : γ.s e₁ = a ∧ γ.t e' = d := ⟨hs.1, ht⟩
          have c2 : γ.s e₂ = a ∧ γ.t e' = d := ⟨hs.2, ht⟩
          rw [if_pos c1, if_pos c2, if_pos ht]
          rfl
        · have c1 : ¬ (γ.s e₁ = a ∧ γ.t e' = d) := fun h => ht h.2
          rw [if_neg c1, if_neg ht, zero_mul]
      rw [Finset.sum_congr rfl fun e' _ => h1 e']
      by_cases hadj : L.adj (γ.t e₁) d
      · rw [γ.sum_W_mul_conj_W e₁ e₂ d (hs.1.trans hs.2.symm) (Or.inl hadj)]
        by_cases he : e₁ = e₂
        · have c1 : γ.s e₁ = a ∧ L.adj (γ.t e₁) d := ⟨hs.1, hadj⟩
          rw [if_pos he, if_pos he, if_pos c1]
        · rw [if_neg he, if_neg he]
      · have c1 : ¬ (γ.s e₁ = a ∧ L.adj (γ.t e₁) d) := fun h => hadj h.2
        rw [if_neg c1, ite_self]
        refine Finset.sum_eq_zero fun e' _ => ?_
        by_cases ht : γ.t e' = d
        · have hz : γ.W e₁ e' = 0 := γ.W_eq_zero e₁ e' fun hh => hadj (ht ▸ hh.2)
          rw [if_pos ht, hz, zero_mul]
        · rw [if_neg ht]
    · have h2 : (if e₁ = e₂ then (if γ.s e₁ = a ∧ L.adj (γ.t e₁) d then (1 : ℂ) else 0)
          else 0) = 0 := by
        by_cases he : e₁ = e₂
        · have c1 : ¬ (γ.s e₁ = a ∧ L.adj (γ.t e₁) d) := fun h => hs ⟨h.1, he ▸ h.1⟩
          rw [if_pos he, if_neg c1]
        · rw [if_neg he]
      rw [h2]
      refine Finset.sum_eq_zero fun e' _ => ?_
      by_cases h₁ : γ.s e₁ = a
      · have c2 : ¬ (γ.s e₂ = a ∧ γ.t e' = d) := fun h => hs ⟨h₁, h.1⟩
        rw [if_neg c2, star_zero, mul_zero]
      · have c1 : ¬ (γ.s e₁ = a ∧ γ.t e' = d) := fun h => h₁ h.1
        rw [if_neg c1, zero_mul]
  · rw [if_neg hd, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun e' _ => ?_
    by_cases ht : γ.t e' = d
    · have c2 : ¬ (γ.s e₂ = a ∧ γ.t e' = d') := fun h => hd (ht.symm.trans h.2)
      rw [if_neg c2, star_zero, mul_zero]
    · have c1 : ¬ (γ.s e₁ = a ∧ γ.t e' = d) := fun h => ht h.2
      rw [if_neg c1, zero_mul]

/-- A block of the cells is supported on its left edges. -/
theorem rowProj_mul_cellBlock (a : K.V) (d : L.V) :
    γ.rowProj a d * γ.cellBlock a d = γ.cellBlock a d := by
  ext e e'
  rw [rowProj, Matrix.diagonal_mul, cellBlock_apply]
  by_cases h : γ.s e = a ∧ γ.t e' = d
  · rw [if_pos h]
    by_cases hW : γ.W e e' = 0
    · rw [hW, mul_zero]
    · have c1 : γ.s e = a ∧ L.adj (γ.t e) d := ⟨h.1, h.2 ▸ γ.adj_t_of_W_ne_zero hW⟩
      rw [if_pos c1, one_mul]
  · rw [if_neg h, mul_zero]

/-- A block of the cells is supported on its right edges. -/
theorem cellBlock_mul_colProj (a : K.V) (d : L.V) :
    γ.cellBlock a d * γ.colProj a d = γ.cellBlock a d := by
  ext e e'
  rw [colProj, Matrix.mul_diagonal, cellBlock_apply]
  by_cases h : γ.s e = a ∧ γ.t e' = d
  · rw [if_pos h]
    by_cases hW : γ.W e e' = 0
    · rw [hW, zero_mul]
    · have c1 : γ.t e' = d ∧ K.adj a (γ.s e') := ⟨h.2, h.1 ▸ γ.adj_s_of_W_ne_zero hW⟩
      rw [if_pos c1, mul_one]
  · rw [if_neg h, zero_mul]

variable {γ γ'}

/-- A field on the parallel pairs commutes with the diagonal matrices of functions of the two
ends of the vertical edges. -/
theorem mul_diagonal_eq_diagonal_mul {c : Matrix γ'.E γ.E ℂ}
    (hc : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c f e = 0) (φ : K.V → L.V → ℂ) :
    c * Matrix.diagonal (fun e => φ (γ.s e) (γ.t e)) =
      Matrix.diagonal (fun f => φ (γ'.s f) (γ'.t f)) * c := by
  ext f e
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : γ'.s f = γ.s e ∧ γ'.t f = γ.t e
  · rw [h.1, h.2, mul_comm]
  · rw [hc f e h, zero_mul, mul_zero]

/-- A field on the parallel pairs commutes with the projections onto the left edges of a
block. -/
theorem mul_rowProj {c : Matrix γ'.E γ.E ℂ}
    (hc : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c f e = 0) (a : K.V) (d : L.V) :
    c * γ.rowProj a d = γ'.rowProj a d * c :=
  mul_diagonal_eq_diagonal_mul hc fun x y => if x = a ∧ L.adj y d then 1 else 0

/-- The entries of the product of a field on the parallel pairs with a block of the cells. -/
theorem mul_cellBlock_apply {c : Matrix γ'.E γ.E ℂ}
    (hc : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c f e = 0) (a : K.V) (d : L.V)
    (f : γ'.E) (g : γ.E) :
    (c * γ.cellBlock a d) f g =
      if γ'.s f = a ∧ γ.t g = d then ∑ e, c f e * γ.W e g else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : γ'.s f = a ∧ γ.t g = d
  · rw [if_pos h]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [cellBlock_apply]
    by_cases hp : γ'.s f = γ.s e ∧ γ'.t f = γ.t e
    · have c1 : γ.s e = a ∧ γ.t g = d := ⟨hp.1.symm.trans h.1, h.2⟩
      rw [if_pos c1]
    · rw [hc f e hp, zero_mul, zero_mul]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [cellBlock_apply]
    by_cases hp : γ'.s f = γ.s e ∧ γ'.t f = γ.t e
    · have c1 : ¬ (γ.s e = a ∧ γ.t g = d) := fun hh => h ⟨hp.1.trans hh.1, hh.2⟩
      rw [if_neg c1, mul_zero]
    · rw [hc f e hp, zero_mul]

/-- The entries of the product of a block of the cells with a field on the parallel pairs. -/
theorem cellBlock_mul_apply {c : Matrix γ'.E γ.E ℂ}
    (hc : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c f e = 0) (a : K.V) (d : L.V)
    (f : γ'.E) (g : γ.E) :
    (γ'.cellBlock a d * c) f g =
      if γ'.s f = a ∧ γ.t g = d then ∑ g', γ'.W f g' * c g' g else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : γ'.s f = a ∧ γ.t g = d
  · rw [if_pos h]
    refine Finset.sum_congr rfl fun g' _ => ?_
    rw [cellBlock_apply]
    by_cases hp : γ'.s g' = γ.s g ∧ γ'.t g' = γ.t g
    · have c1 : γ'.s f = a ∧ γ'.t g' = d := ⟨h.1, hp.2.trans h.2⟩
      rw [if_pos c1]
    · rw [hc g' g hp, mul_zero, mul_zero]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun g' _ => ?_
    rw [cellBlock_apply]
    by_cases hp : γ'.s g' = γ.s g ∧ γ'.t g' = γ.t g
    · have c1 : ¬ (γ'.s f = a ∧ γ'.t g' = d) := fun hh => h ⟨hh.1, hp.2.symm.trans hh.2⟩
      rw [if_neg c1, zero_mul]
    · rw [hc g' g hp, mul_zero]

variable (γ γ') in
/-- The conjugation of a matrix on the vertical edges by the cells with left edges out of `a`
(for `γ'`) and out of `a₁` (for `γ`): the step from a level of the string algebra to the next
one, on the pairs of vertical edges. -/
def cellConj (a a₁ : K.V) (M : Matrix γ'.E γ.E ℂ) : Matrix γ'.E γ.E ℂ :=
  ∑ d, (γ'.cellBlock a d)ᴴ * M * γ.cellBlock a₁ d

/-- The entries of the conjugation of a matrix by two blocks of the cells. -/
theorem conjTranspose_cellBlock_mul_mul_cellBlock_apply (a a₁ : K.V) (d : L.V)
    (M : Matrix γ'.E γ.E ℂ) (f : γ'.E) (e : γ.E) :
    ((γ'.cellBlock a d)ᴴ * M * γ.cellBlock a₁ d) f e =
      if γ'.t f = d ∧ γ.t e = d then
        ∑ f₂, ∑ e₂, if γ'.s f₂ = a ∧ γ.s e₂ = a₁ then conj (γ'.W f₂ f) * M f₂ e₂ * γ.W e₂ e
          else 0
      else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cellBlock_apply]
  by_cases h : γ'.t f = d ∧ γ.t e = d
  · rw [if_pos h, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun f₂ _ => ?_
    by_cases h1 : γ'.s f₂ = a
    · by_cases h2 : γ.s e₂ = a₁
      · have c1 : γ'.s f₂ = a ∧ γ'.t f = d := ⟨h1, h.1⟩
        have c2 : γ.s e₂ = a₁ ∧ γ.t e = d := ⟨h2, h.2⟩
        have c3 : γ'.s f₂ = a ∧ γ.s e₂ = a₁ := ⟨h1, h2⟩
        rw [if_pos c1, if_pos c2, if_pos c3]
        rfl
      · have c2 : ¬ (γ.s e₂ = a₁ ∧ γ.t e = d) := fun hh => h2 hh.1
        have c3 : ¬ (γ'.s f₂ = a ∧ γ.s e₂ = a₁) := fun hh => h2 hh.2
        rw [if_neg c2, if_neg c3, mul_zero]
    · have c1 : ¬ (γ'.s f₂ = a ∧ γ'.t f = d) := fun hh => h1 hh.1
      have c3 : ¬ (γ'.s f₂ = a ∧ γ.s e₂ = a₁) := fun hh => h1 hh.1
      rw [if_neg c1, if_neg c3, star_zero, zero_mul, zero_mul]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun e₂ _ => ?_
    by_cases ht : γ.t e = d
    · have c1 : ∀ f₂, ¬ (γ'.s f₂ = a ∧ γ'.t f = d) := fun f₂ hh => h ⟨hh.2, ht⟩
      simp only [if_neg (c1 _), star_zero, zero_mul, Finset.sum_const_zero]
    · have c2 : ¬ (γ.s e₂ = a₁ ∧ γ.t e = d) := fun hh => ht hh.2
      rw [if_neg c2, mul_zero]

/-- The entries of the conjugation of a matrix by the cells. -/
theorem cellConj_apply (a a₁ : K.V) (M : Matrix γ'.E γ.E ℂ) (f : γ'.E) (e : γ.E) :
    cellConj γ γ' a a₁ M f e =
      if γ'.t f = γ.t e then
        ∑ f₂, ∑ e₂, if γ'.s f₂ = a ∧ γ.s e₂ = a₁ then conj (γ'.W f₂ f) * M f₂ e₂ * γ.W e₂ e
          else 0
      else 0 := by
  rw [cellConj, Matrix.sum_apply]
  simp only [conjTranspose_cellBlock_mul_mul_cellBlock_apply]
  by_cases h : γ'.t f = γ.t e
  · rw [if_pos h, Finset.sum_eq_single (γ.t e)]
    · have c1 : γ'.t f = γ.t e ∧ γ.t e = γ.t e := ⟨h, rfl⟩
      rw [if_pos c1]
    · intro d _ hd
      have c1 : ¬ (γ'.t f = d ∧ γ.t e = d) := fun hh => hd hh.2.symm
      rw [if_neg c1]
    · intro hh
      exact absurd (Finset.mem_univ _) hh
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun d _ => ?_
    have c1 : ¬ (γ'.t f = d ∧ γ.t e = d) := fun hh => h (hh.1.trans hh.2.symm)
    rw [if_neg c1]

/-- The conjugation by the cells with left edges out of `a` and `a₁` reads a matrix only on the
pairs of a vertical edge out of `a` and a vertical edge out of `a₁`. -/
theorem cellConj_congr {a a₁ : K.V} {M M' : Matrix γ'.E γ.E ℂ}
    (h : ∀ f₂ e₂, γ'.s f₂ = a → γ.s e₂ = a₁ → M f₂ e₂ = M' f₂ e₂) :
    cellConj γ γ' a a₁ M = cellConj γ γ' a a₁ M' := by
  ext f e
  rw [cellConj_apply, cellConj_apply]
  by_cases ht : γ'.t f = γ.t e
  · rw [if_pos ht, if_pos ht]
    refine Finset.sum_congr rfl fun f₂ _ => Finset.sum_congr rfl fun e₂ _ => ?_
    by_cases hc : γ'.s f₂ = a ∧ γ.s e₂ = a₁
    · rw [if_pos hc, if_pos hc, h f₂ e₂ hc.1 hc.2]
    · rw [if_neg hc, if_neg hc]
  · rw [if_neg ht, if_neg ht]

/-- **From the step of a field to the cells.** If the conjugation of the field `c` by the cells
with left edges out of `v` is the field `c₁` (on the pairs of vertical edges over the neighbours
of `v`), then `c * W = W' * c₁` on the rows over `v`. -/
theorem sum_mul_W_eq_of_cellConj {c c₁ : Matrix γ'.E γ.E ℂ}
    (hc : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c f e = 0)
    (hc₁ : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c₁ f e = 0) (v : K.V)
    (h : ∀ g' g, K.adj v (γ'.s g') → K.adj v (γ.s g) →
      cellConj γ γ' v v c g' g = if γ'.s g' = γ.s g then c₁ g' g else 0)
    (f : γ'.E) (hf : γ'.s f = v) (g : γ.E) :
    ∑ e, c f e * γ.W e g = ∑ g', γ'.W f g' * c₁ g' g := by
  have h1 : (γ'.cellBlock v (γ.t g))ᴴ * c * γ.cellBlock v (γ.t g) =
      γ'.colProj v (γ.t g) * c₁ := by
    ext g' g₀
    rw [conjTranspose_cellBlock_mul_mul_cellBlock_apply, colProj, Matrix.diagonal_mul]
    by_cases ht : γ'.t g' = γ.t g ∧ γ.t g₀ = γ.t g
    · have h2 : cellConj γ γ' v v c g' g₀ = ∑ f₂, ∑ e₂, if γ'.s f₂ = v ∧ γ.s e₂ = v then
          conj (γ'.W f₂ g') * c f₂ e₂ * γ.W e₂ g₀ else 0 := by
        rw [cellConj_apply, if_pos (ht.1.trans ht.2.symm)]
      rw [if_pos ht, ← h2]
      by_cases ha : K.adj v (γ'.s g')
      · have c1 : γ'.t g' = γ.t g ∧ K.adj v (γ'.s g') := ⟨ht.1, ha⟩
        rw [if_pos c1, one_mul]
        by_cases ha₀ : K.adj v (γ.s g₀)
        · rw [h g' g₀ ha ha₀]
          by_cases hs : γ'.s g' = γ.s g₀
          · rw [if_pos hs]
          · rw [if_neg hs, hc₁ g' g₀ fun hh => hs hh.1]
        · rw [hc₁ g' g₀ fun hh => ha₀ (hh.1 ▸ ha), h2]
          refine Finset.sum_eq_zero fun f₂ _ => Finset.sum_eq_zero fun e₂ _ => ?_
          by_cases hcnd : γ'.s f₂ = v ∧ γ.s e₂ = v
          · rw [if_pos hcnd, γ.W_eq_zero e₂ g₀ fun hh => ha₀ (hcnd.2 ▸ hh.1), mul_zero]
          · rw [if_neg hcnd]
      · have c1 : ¬ (γ'.t g' = γ.t g ∧ K.adj v (γ'.s g')) := fun hh => ha hh.2
        rw [if_neg c1, zero_mul, h2]
        refine Finset.sum_eq_zero fun f₂ _ => Finset.sum_eq_zero fun e₂ _ => ?_
        by_cases hcnd : γ'.s f₂ = v ∧ γ.s e₂ = v
        · rw [if_pos hcnd, γ'.W_eq_zero f₂ g' fun hh => ha (hcnd.1 ▸ hh.1), map_zero, zero_mul,
            zero_mul]
        · rw [if_neg hcnd]
    · rw [if_neg ht]
      by_cases ht' : γ'.t g' = γ.t g
      · rw [hc₁ g' g₀ fun hh => ht ⟨ht', hh.2 ▸ ht'⟩, mul_zero]
      · have c1 : ¬ (γ'.t g' = γ.t g ∧ K.adj v (γ'.s g')) := fun hh => ht' hh.1
        rw [if_neg c1, zero_mul]
  have hU : γ'.cellBlock v (γ.t g) * (γ'.cellBlock v (γ.t g))ᴴ = γ'.rowProj v (γ.t g) := by
    rw [cellBlock_mul_conjTranspose_cellBlock, if_pos rfl]
  have h3 : c * γ.cellBlock v (γ.t g) = γ'.cellBlock v (γ.t g) * c₁ := by
    calc c * γ.cellBlock v (γ.t g)
        = c * (γ.rowProj v (γ.t g) * γ.cellBlock v (γ.t g)) := by rw [rowProj_mul_cellBlock]
      _ = γ'.rowProj v (γ.t g) * c * γ.cellBlock v (γ.t g) := by
          rw [← Matrix.mul_assoc, mul_rowProj hc]
      _ = γ'.cellBlock v (γ.t g) *
            ((γ'.cellBlock v (γ.t g))ᴴ * c * γ.cellBlock v (γ.t g)) := by
          rw [← hU]
          simp only [Matrix.mul_assoc]
      _ = γ'.cellBlock v (γ.t g) * c₁ := by
          rw [h1, ← Matrix.mul_assoc, cellBlock_mul_colProj]
  have h4 := congrFun (congrFun h3 f) g
  have c1 : γ'.s f = v ∧ γ.t g = γ.t g := ⟨hf, rfl⟩
  rw [mul_cellBlock_apply hc, cellBlock_mul_apply hc₁, if_pos c1, if_pos c1] at h4
  exact h4

/-- Conjugating back: the conjugation by the cells out of `a`, `a₁` of a matrix, conjugated
back by the blocks `(a, d)` and `(a₁, d)`, is the matrix cut down to the left edges of the two
blocks. -/
theorem cellBlock_mul_cellConj_mul_conjTranspose_cellBlock (a a₁ : K.V) (d : L.V)
    (M : Matrix γ'.E γ.E ℂ) :
    γ'.cellBlock a d * cellConj γ γ' a a₁ M * (γ.cellBlock a₁ d)ᴴ =
      γ'.rowProj a d * M * γ.rowProj a₁ d := by
  rw [cellConj, Matrix.mul_sum, Matrix.sum_mul, Finset.sum_eq_single d]
  · have h1 : γ'.cellBlock a d * ((γ'.cellBlock a d)ᴴ * M * γ.cellBlock a₁ d) *
        (γ.cellBlock a₁ d)ᴴ = γ'.cellBlock a d * (γ'.cellBlock a d)ᴴ * M *
        (γ.cellBlock a₁ d * (γ.cellBlock a₁ d)ᴴ) := by
      simp only [Matrix.mul_assoc]
    rw [h1, cellBlock_mul_conjTranspose_cellBlock, cellBlock_mul_conjTranspose_cellBlock,
      if_pos rfl, if_pos rfl]
  · intro d' _ hd'
    have h1 : γ'.cellBlock a d * ((γ'.cellBlock a d')ᴴ * M * γ.cellBlock a₁ d') *
        (γ.cellBlock a₁ d)ᴴ = γ'.cellBlock a d * (γ'.cellBlock a d')ᴴ * M *
        (γ.cellBlock a₁ d' * (γ.cellBlock a₁ d)ᴴ) := by
      simp only [Matrix.mul_assoc]
    rw [h1, cellBlock_mul_conjTranspose_cellBlock, if_neg (Ne.symm hd'), Matrix.zero_mul,
      Matrix.zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The two-cell identity, conjugated back by the second cells. -/
theorem rowProj_mul_cellConj_mul_rowProj {c c₂ : Matrix γ'.E γ.E ℂ} (v a a₁ : K.V) (d : L.V)
    (h : ∀ f₃ e₃, K.adj a (γ'.s f₃) → K.adj a₁ (γ.s e₃) →
      cellConj γ γ' a a₁ (cellConj γ γ' v v c) f₃ e₃ = if a = a₁ then c₂ f₃ e₃ else 0) :
    γ'.rowProj a d * cellConj γ γ' v v c * γ.rowProj a₁ d =
      if a = a₁ then γ'.cellBlock a d * c₂ * (γ.cellBlock a₁ d)ᴴ else 0 := by
  rw [← cellBlock_mul_cellConj_mul_conjTranspose_cellBlock]
  have h1 : γ'.cellBlock a d * cellConj γ γ' a a₁ (cellConj γ γ' v v c) *
      (γ.cellBlock a₁ d)ᴴ =
      γ'.cellBlock a d * (if a = a₁ then c₂ else 0) * (γ.cellBlock a₁ d)ᴴ := by
    ext g' g
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun e₃ _ => ?_
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f₃ _ => ?_
    rw [Matrix.conjTranspose_apply, cellBlock_apply, cellBlock_apply]
    by_cases c1 : γ'.s g' = a ∧ γ'.t f₃ = d
    · by_cases c2 : γ.s g = a₁ ∧ γ.t e₃ = d
      · rw [if_pos c1, if_pos c2]
        by_cases hW' : γ'.W g' f₃ = 0
        · rw [hW', zero_mul, zero_mul, zero_mul, zero_mul]
        by_cases hW : γ.W g e₃ = 0
        · rw [hW, star_zero, mul_zero, mul_zero]
        have ha : K.adj a (γ'.s f₃) := c1.1 ▸ γ'.adj_s_of_W_ne_zero hW'
        have ha₁ : K.adj a₁ (γ.s e₃) := c2.1 ▸ γ.adj_s_of_W_ne_zero hW
        rw [h f₃ e₃ ha ha₁]
        by_cases haa : a = a₁
        · rw [if_pos haa, if_pos haa]
        · rw [if_neg haa, if_neg haa, Matrix.zero_apply]
      · rw [if_neg c2, star_zero, mul_zero, mul_zero]
    · rw [if_neg c1, zero_mul, zero_mul, zero_mul, zero_mul]
  rw [h1]
  by_cases haa : a = a₁
  · rw [if_pos haa, if_pos haa]
  · rw [if_neg haa, if_neg haa, Matrix.mul_zero, Matrix.zero_mul]

/-- **The kernel of the two-cell defect.** Let `c`, `c₂` be fields on the parallel pairs such
that, over every vertex `v` of the class `P`, the conjugation of `c` by the cells out of `v` and
then by the cells out of two neighbours `a`, `a₁` of `v` is `c₂` if `a = a₁` and zero otherwise.
Then `c` agrees over the class `P` with a flat field. -/
theorem exists_mem_flat_of_cellConj_cellConj (P : K.V → Prop) [DecidablePred P]
    (hP : ∀ a b, K.adj a b → (P a ↔ ¬ P b)) {c c₂ : Matrix γ'.E γ.E ℂ}
    (hc : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c f e = 0)
    (hc₂ : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c₂ f e = 0)
    (h : ∀ v, P v → ∀ a a₁ f₃ e₃, K.adj v a → K.adj v a₁ → K.adj a (γ'.s f₃) →
      K.adj a₁ (γ.s e₃) →
      cellConj γ γ' a a₁ (cellConj γ γ' v v c) f₃ e₃ = if a = a₁ then c₂ f₃ e₃ else 0) :
    ∃ g ∈ Flat γ γ', ∀ f e, P (γ.s e) → g f e = c f e := by
  choose nb hnb using K.exists_adj
  have hPnb : ∀ a, ¬ P a → P (nb a) := fun a ha => by
    by_contra hn
    exact ha ((hP a (nb a) (hnb a)).2 hn)
  let c₁ : Matrix γ'.E γ.E ℂ := Matrix.of fun g' g =>
    if γ'.s g' = γ.s g ∧ γ'.t g' = γ.t g then
      cellConj γ γ' (nb (γ.s g)) (nb (γ.s g)) c g' g else 0
  have hc₁ : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c₁ f e = 0 := fun f e hfe =>
    if_neg hfe
  have hi : ∀ v, P v → ∀ g' g, K.adj v (γ'.s g') → K.adj v (γ.s g) →
      cellConj γ γ' v v c g' g = if γ'.s g' = γ.s g then c₁ g' g else 0 := by
    intro v hv g' g ha ha₁
    by_cases ht : γ'.t g' = γ.t g
    swap
    · rw [cellConj_apply, if_neg ht, hc₁ g' g fun hh => ht hh.2, ite_self]
    obtain ⟨d, hd⟩ := L.exists_adj (γ.t g)
    have key : ∀ v', P v' → K.adj v' (γ'.s g') → K.adj v' (γ.s g) →
        cellConj γ γ' v' v' c g' g =
          (if γ'.s g' = γ.s g then
            γ'.cellBlock (γ'.s g') d * c₂ * (γ.cellBlock (γ.s g) d)ᴴ else 0) g' g := by
      intro v' hv' ha' ha₁'
      have h1 := rowProj_mul_cellConj_mul_rowProj (c := c) (c₂ := c₂) v' (γ'.s g') (γ.s g) d
        fun f₃ e₃ hf he => h v' hv' _ _ f₃ e₃ ha' ha₁' hf he
      have h2 := congrFun (congrFun h1 g') g
      have c1 : γ'.s g' = γ'.s g' ∧ L.adj (γ'.t g') d := ⟨rfl, ht ▸ hd⟩
      have c2 : γ.s g = γ.s g ∧ L.adj (γ.t g) d := ⟨rfl, hd⟩
      rw [rowProj, rowProj, Matrix.mul_diagonal, Matrix.diagonal_mul, if_pos c1, if_pos c2,
        one_mul, mul_one] at h2
      exact h2
    by_cases hs : γ'.s g' = γ.s g
    · have hv' : P (nb (γ.s g)) := hPnb _ ((hP v _ ha₁).1 hv)
      have e1 := key v hv ha ha₁
      have e2 := key (nb (γ.s g)) hv' (hs ▸ K.adj_symm (hnb _)) (K.adj_symm (hnb _))
      have c1 : γ'.s g' = γ.s g ∧ γ'.t g' = γ.t g := ⟨hs, ht⟩
      rw [if_pos hs, e1, ← e2]
      exact (if_pos c1).symm
    · rw [if_neg hs, key v hv ha ha₁, if_neg hs, Matrix.zero_apply]
  have hii : ∀ a, ¬ P a → ∀ f₃ e₃, K.adj a (γ'.s f₃) → K.adj a (γ.s e₃) →
      cellConj γ γ' a a c₁ f₃ e₃ = if γ'.s f₃ = γ.s e₃ then c₂ f₃ e₃ else 0 := by
    intro a ha f₃ e₃ hf he
    have hva : K.adj (nb a) a := K.adj_symm (hnb a)
    have h1 := h (nb a) (hPnb a ha) a a f₃ e₃ hva hva hf he
    have h2 : cellConj γ γ' a a (cellConj γ γ' (nb a) (nb a) c) = cellConj γ γ' a a c₁ :=
      cellConj_congr fun f₂ e₂ hf₂ he₂ => by
        rw [hi (nb a) (hPnb a ha) f₂ e₂ (hf₂ ▸ hva) (he₂ ▸ hva), if_pos (hf₂.trans he₂.symm)]
    rw [← h2, h1, if_pos rfl]
    by_cases hs : γ'.s f₃ = γ.s e₃
    · rw [if_pos hs]
    · rw [if_neg hs, hc₂ f₃ e₃ fun hh => hs hh.1]
  have h1 : ∀ f, P (γ'.s f) → ∀ e', ∑ e, c f e * γ.W e e' = ∑ f', γ'.W f f' * c₁ f' e' :=
    fun f hf e' => sum_mul_W_eq_of_cellConj hc hc₁ (γ'.s f) (hi _ hf) f rfl e'
  have h2 : ∀ f, ¬ P (γ'.s f) → ∀ e', ∑ e, c₁ f e * γ.W e e' = ∑ f', γ'.W f f' * c₂ f' e' :=
    fun f hf e' => sum_mul_W_eq_of_cellConj hc₁ hc₂ (γ'.s f) (hii _ hf) f rfl e'
  exact ⟨_, ite_mem_flat P hP hc hc₁ hc₂ h1 h2, fun f e he => if_pos he⟩

end Connection

end Subfactor
