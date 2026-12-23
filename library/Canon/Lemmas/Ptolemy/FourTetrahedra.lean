/-
Four regular ideal tetrahedra with a point of their Ptolemy variety.
-/
import Canon.Lemmas.ExtendedBloch.RegulatorHom
import Canon.Lemmas.FiniteTypeFoundations.BlochWignerHom
import Canon.Ptolemy.Variety

/-!
# Four regular ideal tetrahedra

Four tetrahedra glued in the order of their vertices, with signs that orient the gluing, and sixth
roots of unity that form a point of its Ptolemy variety for every `n`. All cross-ratios are
`exp (± π i / 3)`, those of the regular ideal tetrahedron and its mirror image, and the regulator of
the signed sum of the flattenings has as its imaginary part the volume `8 Л(π/6)`.

## Main definitions and results

* `Ptolemy.FourTetrahedra.gluing`, `Ptolemy.FourTetrahedra.sign`: the gluing and its signs.
* `Ptolemy.FourTetrahedra.logarithm`: logarithms of the numbers of the point.
* `Ptolemy.FourTetrahedra.exp_logarithm_mem`: they form a point of the variety.
* `Ptolemy.FourTetrahedra.imMod_regulatorHom_single`: the regulator of its flattenings.
-/

noncomputable section

open Complex
open scoped Real

namespace Ptolemy.FourTetrahedra

/-- Four tetrahedra; each face is glued to its partner in the order of the vertices. -/
def gluing : TetrahedralGluing (Fin 4) where
  partner f := (![![1, 3, 3, 1], ![0, 0, 2, 2], ![3, 1, 1, 3], ![2, 2, 0, 0]] f.1 f.2,
    ![![0, 2, 3, 1], ![0, 3, 1, 2], ![0, 2, 3, 1], ![0, 3, 1, 2]] f.1 f.2)
  vertexMap f := (finSuccEquiv' f.2).trans (finSuccEquiv'
    (![![0, 2, 3, 1], ![0, 3, 1, 2], ![0, 2, 3, 1], ![0, 3, 1, 2]] f.1 f.2)).symm
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- The signs of an orientation of the gluing. -/
def sign : Fin 4 → ℤ := ![1, -1, -1, 1]

/-- They are signs, opposite on paired faces. -/
theorem sign_spec : (∀ t, sign t = 1 ∨ sign t = -1) ∧ ∀ f : Fin 4 × Fin 4,
    sign (gluing.partner f).1 * (-1) ^ ((gluing.partner f).2 : ℕ) =
      -(sign f.1 * (-1) ^ (f.2 : ℕ)) := by
  unfold sign
  decide

/-- The gluing preserves the order of the vertices. -/
theorem isOrdered : gluing.IsOrdered := by
  unfold TetrahedralGluing.IsOrdered
  decide

/-- The exponents of the numbers at the edges of the four tetrahedra, as powers of
`exp (π i / 3)`. -/
def exponent : Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![![![0, 0, 0, 2], ![0, 0, 0, 1], ![0, 0, 0, 0], ![2, 1, 0, 0]],
    ![![0, 2, 0, 0], ![2, 0, 0, 1], ![0, 0, 0, 0], ![0, 1, 0, 0]],
    ![![0, 2, 2, 0], ![2, 0, 1, 0], ![2, 1, 0, 1], ![0, 0, 1, 0]],
    ![![0, 0, 2, 2], ![0, 0, 1, 0], ![2, 1, 0, 1], ![2, 0, 1, 0]]]

/-- The logarithms of the numbers of the point: every edge adds its exponent times the product of
the coordinates at its two ends, in units of `π i / 3`. -/
def logarithm {n : ℕ} (t : Fin 4) (p : Index n) : ℂ :=
  (∑ i, ∑ j, exponent t i j * (p.1 i * p.1 j) : ℕ) * (π / 6 * I)

/-- They are equal at identified points. -/
theorem logarithm_glue {n : ℕ} (f : Fin 4 × Fin 4) (p q : Index n) (hp : p.1 f.2 = 0)
    (hq : ∀ k, q.1 (gluing.vertexMap f k) = p.1 k) :
    logarithm f.1 p = logarithm (gluing.partner f).1 q := by
  have key : ∀ (f : Fin 4 × Fin 4) (i j : Fin 4), i ≠ f.2 → j ≠ f.2 → exponent f.1 i j =
      exponent (gluing.partner f).1 (gluing.vertexMap f i) (gluing.vertexMap f j) := by decide
  unfold logarithm
  congr 2
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (Equiv.sum_comp (gluing.vertexMap f) _)
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (Equiv.sum_comp (gluing.vertexMap f) _)
  rw [hq, hq]
  by_cases hi : i = f.2
  · simp [hi, hp]
  by_cases hj : j = f.2
  · simp [hj, hp]
  rw [key f i j hi hj]

/-- The two entries of the flattening of every subsimplex of `t` are `± π i / 3` and `∓ π i / 3`,
the upper signs being those of the tetrahedra with sign `1`. -/
theorem logarithm_point {n : ℕ} (t : Fin 4) (α : SubsimplexIndex n) :
    logarithm t (α.point 0 3 (by decide)) + logarithm t (α.point 1 2 (by decide)) -
          logarithm t (α.point 0 2 (by decide)) - logarithm t (α.point 1 3 (by decide)) =
        sign t * (π / 3 * I) ∧
      logarithm t (α.point 0 1 (by decide)) + logarithm t (α.point 2 3 (by decide)) -
          logarithm t (α.point 0 2 (by decide)) - logarithm t (α.point 1 3 (by decide)) =
        -(sign t * (π / 3 * I)) := by
  fin_cases t <;> constructor <;>
  · simp [logarithm, exponent, sign, SubsimplexIndex.point, Fin.sum_univ_four]
    ring

/-- The sum of the exponentials of `± π i / 3` is `1`. -/
theorem exp_add_exp_eq_one (s : ℤ) (hs : s = 1 ∨ s = -1) :
    exp (s * (π / 3 * I)) + exp (-(s * (π / 3 * I))) = 1 := by
  have h : exp (π / 3 * I) + exp (-(π / 3 * I)) = 1 := by
    rw [← neg_mul, ← two_cos, show (π / 3 : ℂ) = ((π / 3 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cos,
      Real.cos_pi_div_three]
    norm_num
  rcases hs with rfl | rfl
  · simpa using h
  · simpa [add_comm] using h

/-- The exponentials of the logarithms form a point of the variety. -/
theorem exp_logarithm_mem (n : ℕ) :
    (fun t (p : Index n) => exp (logarithm t p)) ∈ variety gluing n := by
  refine ⟨isOrdered, fun t p => exp_ne_zero _,
    fun f p q hp hq => congrArg exp (logarithm_glue f p q hp hq), fun t α => ?_⟩
  obtain ⟨e₁, e₂⟩ := logarithm_point t α
  simp only [← exp_add]
  rw [eq_add_of_sub_eq (eq_add_of_sub_eq e₁), eq_add_of_sub_eq (eq_add_of_sub_eq e₂), add_assoc,
    add_assoc, exp_add, exp_add (-_), ← add_mul, exp_add_exp_eq_one _ (sign_spec.1 t), one_mul,
    add_comm]

/-- The imaginary part of the regulator of the flattening `(± π i / 3, ∓ π i / 3)` is the volume of
the regular ideal tetrahedron with that sign. -/
theorem imMod_regulatorHom_single (w : ExtendedBloch.Cover) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hw : w.1 = (s * (π / 3 * I), -(s * (π / 3 * I)))) :
    FiniteTypeFoundations.imMod (ExtendedBloch.regulatorHom
        (ExtendedBloch.PreBlochGroup.mk (Finsupp.single w 1))) =
      s * (2 * Hyperbolic.lobachevsky (π / 6)) := by
  have h1 : w.1.1 = ((s * (π / 3) : ℝ) : ℂ) * I := by rw [hw]; push_cast; ring
  have h2 : w.1.2 = ((-(s * (π / 3)) : ℝ) : ℂ) * I := by rw [hw]; push_cast; ring
  have hlog : log (1 - w.proj) = ((-(s * (π / 3)) : ℝ) : ℂ) * I := by
    have e : 1 - w.proj = exp w.1.2 := by
      rw [ExtendedBloch.Cover.proj]; linear_combination -w.2
    rw [e, h2, log_exp]
    all_goals
      rcases hs with rfl | rfl <;> simp <;> linarith [Real.pi_pos]
  rw [ExtendedBloch.regulatorHom_mk, Finsupp.sum_single_index (zero_zsmul _), one_zsmul,
    ExtendedBloch.regulator, FiniteTypeFoundations.imMod_mk, hlog, ExtendedBloch.Cover.proj, h1, h2]
  have hd := dilog_exp_mul_I_im (s * (π / 3))
  have hL : Hyperbolic.lobachevsky (s * (π / 3) / 2) = s * Hyperbolic.lobachevsky (π / 6) := by
    rcases hs with rfl | rfl
    · simp; congr 1; ring
    · simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      rw [← Hyperbolic.lobachevsky_neg]; congr 1; ring
  generalize (s : ℝ) * (π / 3) = θ at hd hL ⊢
  simp only [sub_im, add_im, hd, hL]
  simp [pow_two]
  ring

/-- The volume of the regular ideal tetrahedron is not zero. -/
theorem lobachevsky_pi_div_six_pos : 0 < Hyperbolic.lobachevsky (π / 6) :=
  (by norm_num : (0 : ℝ) < 0.43).trans (Hyperbolic.lt_lobachevsky_pi_div_four.trans_le
    (Hyperbolic.lobachevsky_le_pi_div_six (by positivity) (by linarith [Real.pi_pos])))

end Ptolemy.FourTetrahedra

end
