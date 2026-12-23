/-
Coordinates of the compactified pairs from polar parameters.
-/
import Canon.Lemmas.Manifold.PairSpace.Basic

/-!
# The pieces of the compactified pairs from polar parameters

A vector that is not zero has polar coordinates with respect to any of its entries that is not zero.
So the coordinates of a piece of the compactified pairs are smooth functions of the parameters
`(r, t, w, v)` of the two points `r • v` and `r • (v + t • w)`, or `r • t • w` and `r • v`.

## Main definitions

* `Manifold.polarCoords`: the polar coordinates of a multiple of a vector.
* `Manifold.PairPiece.ofPolar`: the coordinates of a piece.
* `Manifold.PairPiece.toPolar`: polar parameters of the coordinates of a piece.
-/

open Set TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The polar coordinates of `t` times the vector `w`, if its entry `w l` has the sign `ε`. -/
def polarCoords (l : Fin 3) (ε : ℤˣ) (t : ℝ) (w : E₃) : E₃ :=
  WithLp.toLp 2 (Fin.cons (t * ((ε : ℤ) * w l))
    fun j : Fin 2 => w (l.succAbove j) / ((ε : ℤ) * w l))

@[simp] theorem polarCoords_apply_zero (l : Fin 3) (ε : ℤˣ) (t : ℝ) (w : E₃) :
    polarCoords l ε t w 0 = t * ((ε : ℤ) * w l) := rfl

@[simp] theorem polarCoords_apply_succ (l : Fin 3) (ε : ℤˣ) (t : ℝ) (w : E₃) (j : Fin 2) :
    polarCoords l ε t w j.succ = w (l.succAbove j) / ((ε : ℤ) * w l) := rfl

theorem sign_mul_self (ε : ℤˣ) : ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) = 1 := by
  exact_mod_cast Int.units_coe_mul_self ε

theorem sign_ne_zero (ε : ℤˣ) : ((ε : ℤ) : ℝ) ≠ 0 := left_ne_zero_of_mul_eq_one (sign_mul_self ε)

theorem normalVector_polarCoords {l : Fin 3} {ε : ℤˣ} {t : ℝ} {w : E₃} (hw : w l ≠ 0) :
    normalVector l ε (polarCoords l ε t w) = (((ε : ℤ) : ℝ) * w l)⁻¹ • w := by
  refine PiLp.ext fun j => Fin.succAboveCases l ?_ (fun j => ?_) j
  · rw [normalVector_apply_same, PiLp.smul_apply, smul_eq_mul, mul_inv, mul_assoc,
      inv_mul_cancel₀ hw, mul_one]
    exact eq_inv_of_mul_eq_one_left (sign_mul_self ε)
  · rw [normalVector_apply_succAbove, polarCoords_apply_succ, PiLp.smul_apply, smul_eq_mul,
      div_eq_inv_mul]

theorem polarVector_polarCoords {l : Fin 3} {ε : ℤˣ} {t : ℝ} {w : E₃} (hw : w l ≠ 0) :
    polarVector l ε (polarCoords l ε t w) = t • w := by
  rw [polarVector, normalVector_polarCoords hw, polarCoords_apply_zero, smul_smul, mul_assoc,
    mul_inv_cancel₀ (mul_ne_zero (sign_ne_zero ε) hw), mul_one]

/-- The polar coordinates of a positive multiple of the direction. -/
theorem polarCoords_smul_normalVector {l : Fin 3} {ε : ℤˣ} {t r : ℝ} {p : E₃} (hr : r ≠ 0)
    (ht : t * r = p 0) : polarCoords l ε t (r • normalVector l ε p) = p := by
  have h : ((ε : ℤ) : ℝ) * (r • normalVector l ε p) l = r := by
    rw [PiLp.smul_apply, normalVector_apply_same, smul_eq_mul, mul_left_comm, sign_mul_self,
      mul_one]
  refine PiLp.ext fun j => Fin.cases ?_ (fun j => ?_) j
  · rw [polarCoords_apply_zero, h, ht]
  · rw [polarCoords_apply_succ, h, PiLp.smul_apply, normalVector_apply_succAbove, smul_eq_mul,
      mul_div_cancel_left₀ _ hr]

theorem contDiffOn_polarCoords (l : Fin 3) (ε : ℤˣ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E₃ => polarCoords l ε q.1 q.2) {q | q.2 l ≠ 0} := by
  have h : ContDiff ℝ ∞ fun q : ℝ × E₃ => ((ε : ℤ) : ℝ) * q.2 l := by fun_prop
  refine contDiffOn_euclidean.2 fun j => Fin.cases ?_ (fun j => ?_) j
  · exact (contDiff_fst.mul h).contDiffOn
  · have h' : ContDiff ℝ ∞ fun q : ℝ × E₃ => q.2 (l.succAbove j) := by fun_prop
    exact h'.contDiffOn.div h.contDiffOn fun q hq => mul_ne_zero (sign_ne_zero ε) hq

/-- The polar coordinates of a smooth multiple of a smooth vector are smooth. -/
theorem contDiffOn_polarCoords_comp {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (l : Fin 3) (ε : ℤˣ) {t : P → ℝ} {w : P → E₃} {U : Set P} (ht : ContDiffOn ℝ ∞ t U)
    (hw : ContDiffOn ℝ ∞ w U) (h : ∀ q ∈ U, w q l ≠ 0) :
    ContDiffOn ℝ ∞ (fun q => polarCoords l ε (t q) (w q)) U :=
  (contDiffOn_polarCoords l ε).comp (ht.prodMk hw) h

namespace PairPiece

variable {M : Type*}

/-- The piece sees the face. -/
def IsAt (s : PairFace) : PairPiece M → Prop
  | apart _ _ _ => False
  | single s' _ _ _ _ => s' = s
  | double s' _ _ _ _ => s' = s

/-- The coordinates of a piece from polar parameters `(r, t, w, v)`: those of the two points with
the vectors `r • t • w` and `r • v`.  If the finite point is seen in a chart, then `r` has to be
one. -/
def ofPolar : PairPiece M → ℝ × ℝ × E₃ × E₃ → E₃ × E₃
  | apart _ _ _, _ => 0
  | single _ _ l ε c, q => (polarCoords l ε q.2.1 q.2.2.1, q.2.2.2 + shift c)
  | double _ k ε' l ε, q =>
    (polarCoords l ε (q.2.1 / ((ε' : ℤ) * q.2.2.2 k)) q.2.2.1, polarCoords k ε' q.1 q.2.2.2)

/-- The polar parameters for which the piece has coordinates. -/
def polarSet : PairPiece M → Set (ℝ × ℝ × E₃ × E₃)
  | apart _ _ _ => ∅
  | single _ _ l ε _ => {q | 0 < ((ε : ℤ) : ℝ) * q.2.2.1 l}
  | double _ k ε' l ε => {q | 0 < ((ε : ℤ) : ℝ) * q.2.2.1 l ∧ 0 < ((ε' : ℤ) : ℝ) * q.2.2.2 k}

theorem isOpen_polarSet (i : PairPiece M) : IsOpen i.polarSet := by
  have h1 : ∀ l (ε : ℤˣ), Continuous fun q : ℝ × ℝ × E₃ × E₃ => ((ε : ℤ) : ℝ) * q.2.2.1 l :=
    fun l ε => by fun_prop
  have h2 : ∀ l (ε : ℤˣ), Continuous fun q : ℝ × ℝ × E₃ × E₃ => ((ε : ℤ) : ℝ) * q.2.2.2 l :=
    fun l ε => by fun_prop
  cases i with
  | apart => exact isOpen_empty
  | single s x₀ l ε c => exact isOpen_lt continuous_const (h1 l ε)
  | double s k ε' l ε =>
    exact (isOpen_lt continuous_const (h1 l ε)).inter (isOpen_lt continuous_const (h2 k ε'))

theorem contDiffOn_ofPolar (i : PairPiece M) : ContDiffOn ℝ ∞ i.ofPolar i.polarSet := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × E₃ × E₃ => q.2.1 := by fun_prop
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × E₃ × E₃ => q.2.2.1 := by fun_prop
  have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ × E₃ × E₃ => q.2.2.2 := by fun_prop
  cases i with
  | apart => exact contDiffOn_const
  | single s x₀ l ε c =>
    exact (contDiffOn_polarCoords_comp l ε h1.contDiffOn h2.contDiffOn fun q hq =>
      right_ne_zero_of_mul (ne_of_gt hq)).prodMk (h3.add contDiff_const).contDiffOn
  | double s k ε' l ε =>
    have h4 : ContDiff ℝ ∞ fun q : ℝ × ℝ × E₃ × E₃ => ((ε' : ℤ) : ℝ) * q.2.2.2 k := by fun_prop
    exact (contDiffOn_polarCoords_comp l ε
      (h1.contDiffOn.div h4.contDiffOn fun q hq => ne_of_gt hq.2) h2.contDiffOn fun q hq =>
        right_ne_zero_of_mul (ne_of_gt hq.1)).prodMk
        (contDiffOn_polarCoords_comp k ε' contDiff_fst.contDiffOn h3.contDiffOn fun q hq =>
          right_ne_zero_of_mul (ne_of_gt hq.2))

/-- The two points with these coordinates near infinity. -/
theorem coords_double_ofPolar {s : PairFace} {k l : Fin 3} {ε' ε : ℤˣ} {q : ℝ × ℝ × E₃ × E₃}
    (hq : q ∈ (double s k ε' l ε : PairPiece M).polarSet) :
    (double s k ε' l ε : PairPiece M).coords ((double s k ε' l ε : PairPiece M).ofPolar q) =
      s.place (q.1 • q.2.1 • q.2.2.1, q.1 • q.2.2.2) := by
  have hk := ne_of_gt hq.2
  show s.place (polarCoords k ε' q.1 q.2.2.2 0 • polarVector l ε
    (polarCoords l ε (q.2.1 / ((ε' : ℤ) * q.2.2.2 k)) q.2.2.1),
      polarVector k ε' (polarCoords k ε' q.1 q.2.2.2)) = _
  rw [polarVector_polarCoords (right_ne_zero_of_mul (ne_of_gt hq.1)),
    polarVector_polarCoords (right_ne_zero_of_mul hk), polarCoords_apply_zero, smul_smul,
    smul_smul, mul_assoc, mul_div_cancel₀ _ hk]

/-- The two points with these coordinates. -/
theorem coords_ofPolar {i : PairPiece M} {s : PairFace} (hi : i.IsAt s) {q : ℝ × E₃ × E₃}
    (hq : (1, q) ∈ i.polarSet) : i.coords (i.ofPolar (1, q)) = s.place (q.1 • q.2.1, q.2.2) := by
  cases i with
  | apart => exact hi.elim
  | single s' x₀ l ε c =>
    obtain rfl : s' = s := hi
    show s'.place (polarVector l ε (polarCoords l ε q.1 q.2.1), q.2.2 + shift c - shift c) = _
    rw [polarVector_polarCoords (right_ne_zero_of_mul (ne_of_gt hq)), add_sub_cancel_right]
  | double s' k ε' l ε =>
    obtain rfl : s' = s := hi
    rw [coords_double_ofPolar hq, one_smul, one_smul]

/-- The coordinate that has to be positive, of the coordinates from polar parameters. -/
def IsPositivePolar : PairPiece M → ℝ × ℝ × E₃ × E₃ → Prop
  | single _ _ _ _ c, q => 0 < q.2.2.2 0 + c
  | _, _ => True

theorem isOpen_isPositivePolar (i : PairPiece M) : IsOpen {q | i.IsPositivePolar q} := by
  cases i with
  | apart => exact isOpen_univ
  | double => exact isOpen_univ
  | single s x₀ l ε c =>
    have h : Continuous fun q : ℝ × ℝ × E₃ × E₃ => q.2.2.2 0 + c := by fun_prop
    exact isOpen_lt continuous_const h

/-- The coordinates from polar parameters with scales that are not negative. -/
theorem exists_pairModel_eq_ofPolar {i : PairPiece M} {q : ℝ × ℝ × E₃ × E₃} (hq : q ∈ i.polarSet)
    (h1 : 0 ≤ q.1) (h2 : 0 ≤ q.2.1) (h3 : i.IsPositivePolar q) :
    ∃ x : PairModel, pairModel x = i.ofPolar q ∧ i.IsPositive x := by
  cases i with
  | apart => exact hq.elim
  | single s x₀ l ε c =>
    have h4 : 0 < (q.2.2.2 + shift c) 0 := by
      have : 0 < q.2.2.2 0 + c := h3
      simpa [shift] using this
    exact ⟨(⟨polarCoords l ε q.2.1 q.2.2.1, mul_nonneg h2 (le_of_lt hq)⟩, ⟨_, h4.le⟩), rfl, h4⟩
  | double s k ε' l ε =>
    exact ⟨(⟨polarCoords l ε (q.2.1 / ((ε' : ℤ) * q.2.2.2 k)) q.2.2.1,
      mul_nonneg (div_nonneg h2 hq.2.le) hq.1.le⟩,
      ⟨polarCoords k ε' q.1 q.2.2.2, mul_nonneg h1 hq.2.le⟩), rfl, trivial⟩

/-- The polar parameters `(t, w, v)` of coordinates with two points that do not both tend to
infinity. -/
def toPolar : PairPiece M → E₃ × E₃ → ℝ × E₃ × E₃
  | apart _ _ _, _ => 0
  | single _ _ l ε c, x => (x.1 0, normalVector l ε x.1, x.2 - shift c)
  | double _ k ε' l ε, x => (x.2 0 * x.1 0, normalVector l ε x.1, polarVector k ε' x.2)

theorem contDiff_toPolar (i : PairPiece M) : ContDiff ℝ ∞ i.toPolar := by
  have h1 : ContDiff ℝ ∞ fun x : E₃ × E₃ => x.1 0 := by fun_prop
  have h2 : ContDiff ℝ ∞ fun x : E₃ × E₃ => x.2 0 := by fun_prop
  cases i with
  | apart => exact contDiff_const
  | single s x₀ l ε c =>
    exact h1.prodMk (((contDiff_normalVector l ε).comp contDiff_fst).prodMk
      (contDiff_snd.sub contDiff_const))
  | double s k ε' l ε =>
    exact (h2.mul h1).prodMk (((contDiff_normalVector l ε).comp contDiff_fst).prodMk
      ((contDiff_polarVector k ε').comp contDiff_snd))

/-- The two points from the polar parameters. -/
theorem coords_eq_place {i : PairPiece M} {s : PairFace} (hi : i.IsAt s) (x : E₃ × E₃) :
    i.coords x = s.place ((i.toPolar x).1 • (i.toPolar x).2.1, (i.toPolar x).2.2) := by
  cases i with
  | apart => exact hi.elim
  | single s' x₀ l ε c =>
    obtain rfl : s' = s := hi
    rfl
  | double s' k ε' l ε =>
    obtain rfl : s' = s := hi
    show s'.place (x.2 0 • x.1 0 • normalVector l ε x.1, _) = _
    rw [smul_smul]
    rfl

/-- The coordinates are those of points that do not both tend to infinity. -/
def IsPartlyFinite : PairPiece M → E₃ × E₃ → Prop
  | double _ _ _ _ _, x => 0 < x.2 0
  | _, _ => True

/-- The coordinates of a piece are determined by the polar parameters, up to a change of the length
of the direction. -/
theorem ofPolar_toPolar {i : PairPiece M} {s : PairFace} (hi : i.IsAt s) {x : E₃ × E₃} {t r : ℝ}
    (hr : 0 < r) (ht : t * r = (i.toPolar x).1) (hx : i.IsPartlyFinite x) :
    (1, t, r • (i.toPolar x).2.1, (i.toPolar x).2.2) ∈ i.polarSet ∧
      i.ofPolar (1, t, r • (i.toPolar x).2.1, (i.toPolar x).2.2) = x := by
  have h1 : ∀ l (ε : ℤˣ) (p : E₃), ((ε : ℤ) : ℝ) * (r • normalVector l ε p) l = r :=
    fun l ε p => by
      rw [PiLp.smul_apply, normalVector_apply_same, smul_eq_mul, mul_left_comm, sign_mul_self,
        mul_one]
  cases i with
  | apart => exact hi.elim
  | single s' x₀ l ε c =>
    refine ⟨?_, Prod.ext (polarCoords_smul_normalVector hr.ne' ht) (sub_add_cancel _ _)⟩
    exact (h1 l ε x.1).symm.subst (motive := fun a => 0 < a) hr
  | double s' k ε' l ε =>
    have hx0 : 0 < x.2 0 := hx
    have h2 : ((ε' : ℤ) : ℝ) * polarVector k ε' x.2 k = x.2 0 := by
      rw [polarVector, PiLp.smul_apply, normalVector_apply_same, smul_eq_mul, mul_left_comm,
        sign_mul_self, mul_one]
    refine ⟨⟨(h1 l ε x.1).symm.subst (motive := fun a => 0 < a) hr,
      h2.symm.subst (motive := fun a => 0 < a) hx0⟩, Prod.ext ?_ ?_⟩
    · show polarCoords l ε (t / ((ε' : ℤ) * polarVector k ε' x.2 k)) (r • normalVector l ε x.1) = _
      refine polarCoords_smul_normalVector hr.ne' ?_
      rw [h2, div_mul_eq_mul_div, ht]
      exact mul_div_cancel_left₀ _ hx0.ne'
    · exact polarCoords_smul_normalVector hx0.ne' (one_mul _)

theorem isPositivePolar_toPolar {i : PairPiece M} {x : PairModel} (hx : i.IsPositive x) (r t : ℝ)
    (w : E₃) : i.IsPositivePolar (r, t, w, (i.toPolar (pairModel x)).2.2) := by
  cases i with
  | apart => trivial
  | double => trivial
  | single s x₀ l ε c =>
    have h : 0 < x.2.1 0 := hx
    show 0 < (x.2.1 - shift c) 0 + c
    simpa [shift] using h

end PairPiece

end Manifold
