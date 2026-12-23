import Canon.Lemmas.Links5.Connection.Examples.Star
import Canon.Published5.Connection.Basic
import Mathlib.Analysis.Complex.Norm

/-!
# The connection of a complex Hadamard matrix

The vertical edges join the centre of one star with the leaves of another one, once each. A cell
whose upper left and lower right vertices are leaves has an entry of the matrix as its number.

## Main definitions

* `Links5.hadamardConnection`: the connection of a complex Hadamard matrix.
-/

open scoped ComplexConjugate Matrix

noncomputable section

namespace Links5

open Published5

variable {ι : Type} [Fintype ι]

/-- The number of a cell. The vertices are the upper left, the upper right, the lower left and the
lower right one. -/
def hadamardValue (H : Matrix ι ι ℂ) : Option ι → Option ι → Option ι → Option ι → ℂ
  | some i, none, none, some j => H i j
  | none, some i, some j, none => (√(Fintype.card ι) : ℂ)⁻¹ * conj (H i j)
  | _, _, _, _ => 0

/-- The pairs of consecutive edges from the centre of a star to itself pass through a leaf. -/
def leafEquiv (ι : Type) : ι ≃ Prolong (StarEdge (none : Option ι)) StarEdge none where
  toFun k := ⟨some k, ⟨rfl⟩, ⟨rfl⟩⟩
  invFun p := p.1.get p.2.1.down
  left_inv _ := rfl
  right_inv := by
    rintro ⟨_ | k, ⟨h⟩, _⟩
    · cases h
    · rfl

/-- The pair of consecutive edges from a leaf of a star to another one passes through the centre. -/
abbrev uniqueCentrePair (i j : ι) : Unique (Prolong (StarEdge (some i)) StarEdge (some j)) where
  default := ⟨none, ⟨rfl⟩, ⟨rfl⟩⟩
  uniq := by
    rintro ⟨_ | k, ⟨h⟩, _⟩
    · rfl
    · cases h

/-- The matrices of the numbers of the cells. -/
abbrev hadamardMatrix (H : Matrix ι ι ℂ) (x w : Option ι) :
    Matrix (Prolong (StarEdge x) StarEdge w) (Prolong (StarEdge x) StarEdge w) ℂ :=
  cellMatrix (fun {x y z w} (_ : StarEdge x y) (_ : StarEdge x z) (_ : StarEdge y w)
    (_ : StarEdge z w) => hadamardValue H x y z w) x w

variable [DecidableEq ι] {H : Matrix ι ι ℂ}

theorem conjTranspose_mul_hadamardMatrix [Nonempty ι] (h1 : ∀ i j, ‖H i j‖ = 1)
    (h : Hᴴ * H = (Fintype.card ι : ℂ) • 1) (x w : Option ι) :
    (hadamardMatrix H x w)ᴴ * hadamardMatrix H x w = 1 := by
  have hn : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hs : (√(Fintype.card ι) : ℂ) * √(Fintype.card ι) = Fintype.card ι := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rcases x with _ | i <;> rcases w with _ | j
  · ext p q
    obtain ⟨k, rfl⟩ := (leafEquiv ι).surjective p
    obtain ⟨l, rfl⟩ := (leafEquiv ι).surjective q
    have h2 := congrFun (congrFun h l) k
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h2
    rw [Matrix.mul_apply, ← (leafEquiv ι).sum_comp]
    calc _ = (Fintype.card ι : ℂ)⁻¹ * ∑ i, Hᴴ l i * H i k := by
          rw [Finset.mul_sum, ← hs]
          refine Finset.sum_congr rfl fun i _ => ?_
          change star ((√(Fintype.card ι) : ℂ)⁻¹ * conj (H i k)) *
            ((√(Fintype.card ι) : ℂ)⁻¹ * conj (H i l)) = _
          simp
          ring
      _ = _ := by
          rw [h2, inv_mul_cancel_left₀ hn, Matrix.one_apply, Matrix.one_apply]
          exact if_congr (eq_comm.trans (leafEquiv ι).injective.eq_iff.symm) rfl rfl
  · ext ⟨_ | k, ⟨h⟩, ⟨h'⟩⟩
    · cases h
    · cases h'
  · ext ⟨_ | k, ⟨h⟩, ⟨h'⟩⟩
    · cases h'
    · cases h
  · ext p q
    let _ := uniqueCentrePair i j
    rw [Unique.eq_default p, Unique.eq_default q, Matrix.mul_apply, Fintype.sum_unique,
      Matrix.one_apply_eq]
    change star (H i j) * H i j = 1
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, h1, one_pow,
      Complex.ofReal_one]

variable [Nonempty ι]

/-- The factor by which turning a cell around a vertical axis multiplies its number. -/
theorem sqrt_weight_starGraph (b b' : Option ι) (i j : ι) :
    √((starGraph b).weight (some i) * (starGraph b').weight (some j) /
      ((starGraph b).weight none * (starGraph b').weight none)) = (√(Fintype.card ι))⁻¹ := by
  rw [weight_starGraph_none b i, weight_starGraph_none b' j, mul_mul_mul_comm,
    Real.mul_self_sqrt (Nat.cast_nonneg _), ← Real.sqrt_inv]
  exact congrArg Real.sqrt (div_mul_cancel_right₀
    (mul_pos ((starGraph b).weight_pos _) ((starGraph b').weight_pos _)).ne' _)

/-- **The connection of a complex Hadamard matrix**, from the star based at a leaf to the star based
at the centre. The cell with the leaves `i` and `j` as its upper left and lower right vertices has
the number `H i j`. -/
def hadamardConnection (i₀ : ι) (h1 : ∀ i j, ‖H i j‖ = 1)
    (h : Hᴴ * H = (Fintype.card ι : ℂ) • 1) :
    Connection (starGraph (some i₀)) (starGraph (none : Option ι)) where
  Edge := StarEdge (ι := ι)
  fintypeEdge _ _ := inferInstanceAs (Fintype (PLift _))
  decidableEqEdge _ _ := inferInstanceAs (DecidableEq (PLift _))
  odd_of_edge {x z} e := by
    change (z.isSome ^^ false) = (x.isSome ^^ true)
    rw [e.down, Bool.xor_false, Bool.xor_true]
  val {x y z w} _ _ _ _ := hadamardValue H x y z w
  conjTranspose_mul_matrix := conjTranspose_mul_hadamardMatrix h1 h
  matrix_mul_conjTranspose x w :=
    mul_eq_one_comm.1 (conjTranspose_mul_hadamardMatrix h1 h x w)
  val_rev {x y z w} k m m' l := by
    have hs : (√(Fintype.card ι) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne'
    rcases x with _ | i
    · obtain ⟨i, rfl⟩ := Option.isSome_iff_exists.1 k.down
      obtain ⟨j, rfl⟩ := Option.isSome_iff_exists.1 m.down
      obtain rfl : w = none := Option.isNone_iff_eq_none.1 (Option.isSome_eq_false_iff.1 l.down)
      rw [← inv_div, Real.sqrt_inv, sqrt_weight_starGraph, inv_inv]
      change H i j = √(Fintype.card ι) * conj ((√(Fintype.card ι) : ℂ)⁻¹ * conj (H i j))
      rw [map_mul, Complex.conj_conj, map_inv₀, Complex.conj_ofReal, mul_inv_cancel_left₀ hs]
    · obtain rfl : y = none := Option.isNone_iff_eq_none.1 (Option.isSome_eq_false_iff.1 k.down)
      obtain rfl : z = none := Option.isNone_iff_eq_none.1 (Option.isSome_eq_false_iff.1 m.down)
      obtain ⟨j, rfl⟩ := Option.isSome_iff_exists.1 l.down
      rw [sqrt_weight_starGraph, Complex.ofReal_inv]
      rfl

end Links5
