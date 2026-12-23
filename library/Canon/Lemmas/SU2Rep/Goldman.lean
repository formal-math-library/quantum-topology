import Canon.Lemmas.SU2Rep.Invariants
import Canon.Lemmas.SU2Rep.SU2
import Canon.SU2Rep.RepSpace

/-!
# The Fox-calculus sum behind the Goldman pairing

For two families `a`, `b` of `g` elements of a group `Γ` and a function `c` of two elements of
`Γ` (a 2-cochain), `SU2Rep.foxSum a b c` is the value of `c` on the chain
`∑ᵢ (∂R/∂aᵢ, aᵢ) + (∂R/∂bᵢ, bᵢ)` given by the Fox derivatives of the product of commutators
`R = ∏ᵢ aᵢ bᵢ aᵢ⁻¹ bᵢ⁻¹`.  On a coboundary `c (x, y) = h (x y) - h x - h y` the sum telescopes to
`h R - h 1`.  For the cup product of two crossed homomorphisms into `su(2)` this gives that the
pairing is alternating and vanishes on principal crossed homomorphisms when `R = 1`.

The file also computes the derivative `(∂ρ/∂xᵢ) ρ⁻¹` of families of representations: it is a
crossed homomorphism, and for the family `SU2Rep.rotationFamily` of representations of `ℤ × ℤ` by
rotations of angles `x₀`, `x₁` it is `(m, n) ↦ (m v₀ + n v₁) J` in the direction `v`.

The statements are in unfolded form, with no reference to the definitions module.
-/

open Matrix

namespace SU2Rep

variable {Γ : Type*} [Group Γ]

/-! ### Partial products of a list given by a function -/

theorem prod_take_ofFn_succ {g : ℕ} (f : Fin g → Γ) (i : Fin g) :
    ((List.ofFn f).take ((i : ℕ) + 1)).prod = ((List.ofFn f).take i).prod * f i := by
  have hi : (i : ℕ) < (List.ofFn f).length := by simp
  rw [List.prod_take_succ _ _ hi, List.getElem_ofFn]

theorem prod_take_ofFn_zero {g : ℕ} (f : Fin g → Γ) : ((List.ofFn f).take 0).prod = 1 := by
  simp

theorem prod_take_ofFn_self {g : ℕ} (f : Fin g → Γ) :
    ((List.ofFn f).take g).prod = (List.ofFn f).prod := by
  rw [List.take_of_length_le (by simp)]

/-! ### The Fox sum -/

/-- The value of a function `c` of two group elements on the chain given by the Fox derivatives
of the product of the commutators of `a i` and `b i`. -/
def foxSum {g : ℕ} (a b : Fin g → Γ) (c : Γ → Γ → ℝ) : ℝ :=
  ∑ i : Fin g,
    (c ((List.ofFn fun j : Fin g => a j * b j * (a j)⁻¹ * (b j)⁻¹).take i).prod (a i)
      - c (((List.ofFn fun j : Fin g => a j * b j * (a j)⁻¹ * (b j)⁻¹).take i).prod
          * a i * b i * (a i)⁻¹) (a i)
      + c (((List.ofFn fun j : Fin g => a j * b j * (a j)⁻¹ * (b j)⁻¹).take i).prod * a i) (b i)
      - c (((List.ofFn fun j : Fin g => a j * b j * (a j)⁻¹ * (b j)⁻¹).take i).prod
          * (a i * b i * (a i)⁻¹ * (b i)⁻¹)) (b i))

theorem foxSum_add {g : ℕ} (a b : Fin g → Γ) (c c' : Γ → Γ → ℝ) :
    foxSum a b (fun x y => c x y + c' x y) = foxSum a b c + foxSum a b c' := by
  unfold foxSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem foxSum_smul {g : ℕ} (a b : Fin g → Γ) (t : ℝ) (c : Γ → Γ → ℝ) :
    foxSum a b (fun x y => t * c x y) = t * foxSum a b c := by
  unfold foxSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem foxSum_neg {g : ℕ} (a b : Fin g → Γ) (c : Γ → Γ → ℝ) :
    foxSum a b (fun x y => -c x y) = -foxSum a b c := by
  unfold foxSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem foxSum_congr {g : ℕ} (a b : Fin g → Γ) {c c' : Γ → Γ → ℝ} (h : ∀ x y, c x y = c' x y) :
    foxSum a b c = foxSum a b c' := by
  have : c = c' := by funext x y; exact h x y
  rw [this]

/-- On a coboundary `(x, y) ↦ h (x y) - h x - h y` the Fox sum telescopes. -/
theorem foxSum_coboundary {g : ℕ} (a b : Fin g → Γ) (h : Γ → ℝ) :
    foxSum a b (fun x y => h (x * y) - h x - h y) =
      h (List.ofFn fun j : Fin g => a j * b j * (a j)⁻¹ * (b j)⁻¹).prod - h 1 := by
  set f : Fin g → Γ := fun j => a j * b j * (a j)⁻¹ * (b j)⁻¹ with hf
  have key : ∀ i : Fin g,
      (h (((List.ofFn f).take i).prod * a i) - h ((List.ofFn f).take i).prod - h (a i))
        - (h (((List.ofFn f).take i).prod * a i * b i * (a i)⁻¹ * a i)
            - h (((List.ofFn f).take i).prod * a i * b i * (a i)⁻¹) - h (a i))
        + (h (((List.ofFn f).take i).prod * a i * b i)
            - h (((List.ofFn f).take i).prod * a i) - h (b i))
        - (h (((List.ofFn f).take i).prod * (a i * b i * (a i)⁻¹ * (b i)⁻¹) * b i)
            - h (((List.ofFn f).take i).prod * (a i * b i * (a i)⁻¹ * (b i)⁻¹)) - h (b i))
      = h ((List.ofFn f).take ((i : ℕ) + 1)).prod - h ((List.ofFn f).take i).prod := by
    intro i
    rw [prod_take_ofFn_succ f i]
    have e1 : ((List.ofFn f).take i).prod * a i * b i * (a i)⁻¹ * a i
        = ((List.ofFn f).take i).prod * a i * b i := by group
    have e2 : ((List.ofFn f).take i).prod * (a i * b i * (a i)⁻¹ * (b i)⁻¹) * b i
        = ((List.ofFn f).take i).prod * a i * b i * (a i)⁻¹ := by group
    rw [e1, e2]
    ring
  unfold foxSum
  rw [Finset.sum_congr rfl fun i _ => key i]
  rw [Fin.sum_univ_eq_sum_range
    (fun k => h ((List.ofFn f).take (k + 1)).prod - h ((List.ofFn f).take k).prod) g,
    Finset.sum_range_sub (fun k => h ((List.ofFn f).take k).prod) g, prod_take_ofFn_self,
    prod_take_ofFn_zero]

/-! ### The trace form and the cup product of crossed homomorphisms -/

/-- The trace of a product is unchanged when both factors are conjugated by a matrix of
`SU(2)`. -/
theorem trace_conj_mul_conj (A : specialUnitaryGroup (Fin 2) ℂ)
    (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    ((A.1 * X * (A⁻¹).1) * (A.1 * Y * (A⁻¹).1)).trace = (X * Y).trace := by
  rw [coe_inv]
  have h : A.1 * X * star A.1 * (A.1 * Y * star A.1) = A.1 * (X * Y) * star A.1 := by
    calc A.1 * X * star A.1 * (A.1 * Y * star A.1)
        = A.1 * X * (star A.1 * A.1) * Y * star A.1 := by simp only [mul_assoc]
      _ = A.1 * (X * Y) * star A.1 := by rw [star_mul_self, mul_one]; simp only [mul_assoc]
  rw [h, trace_mul_cycle, star_mul_self, one_mul]

variable (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)

/-- The cup product of two crossed homomorphisms plus the cup product in the other order is the
coboundary of the function `z ↦ -Re tr (u z * v z)`. -/
theorem cup_add_cup_swap {u v : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : ∀ x y : Γ, u (x * y) = u x + (ρ x).1 * u y * (ρ x)⁻¹.1)
    (hv : ∀ x y : Γ, v (x * y) = v x + (ρ x).1 * v y * (ρ x)⁻¹.1) (x y : Γ) :
    -((u x * ((ρ x).1 * v y * (ρ x)⁻¹.1)).trace).re
        + -((v x * ((ρ x).1 * u y * (ρ x)⁻¹.1)).trace).re
      = -((u (x * y) * v (x * y)).trace).re - -((u x * v x).trace).re
        - -((u y * v y).trace).re := by
  rw [hu x y, hv x y]
  have e : (u x + (ρ x).1 * u y * (ρ x)⁻¹.1) * (v x + (ρ x).1 * v y * (ρ x)⁻¹.1)
      = u x * v x + u x * ((ρ x).1 * v y * (ρ x)⁻¹.1) + (ρ x).1 * u y * (ρ x)⁻¹.1 * v x
        + (ρ x).1 * u y * (ρ x)⁻¹.1 * ((ρ x).1 * v y * (ρ x)⁻¹.1) := by
    rw [add_mul, mul_add, mul_add]
    abel
  rw [e, trace_add, trace_add, trace_add, trace_conj_mul_conj,
    trace_mul_comm ((ρ x).1 * u y * (ρ x)⁻¹.1) (v x)]
  simp only [Complex.add_re]
  ring

/-- The cup product of a principal crossed homomorphism with a crossed homomorphism `v` is the
coboundary of the function `z ↦ Re tr (X * v z)`. -/
theorem cup_coboundary_left (X : Matrix (Fin 2) (Fin 2) ℂ) {v : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hv : ∀ x y : Γ, v (x * y) = v x + (ρ x).1 * v y * (ρ x)⁻¹.1) (x y : Γ) :
    -((((ρ x).1 * X * (ρ x)⁻¹.1 - X) * ((ρ x).1 * v y * (ρ x)⁻¹.1)).trace).re
      = ((X * v (x * y)).trace).re - ((X * v x).trace).re - ((X * v y).trace).re := by
  rw [hv x y, sub_mul, mul_add, trace_sub, trace_add, trace_conj_mul_conj]
  simp only [Complex.add_re, Complex.sub_re]
  ring

/-- For a crossed homomorphism `u`, the cup product `(x, y) ↦ -Re tr (u x * ρ(x) (v y) ρ(x)⁻¹)`
is `(x, y) ↦ Re tr (u x⁻¹ * v y)`. -/
theorem cup_eq_trace_inv_mul {u : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : ∀ x y : Γ, u (x * y) = u x + (ρ x).1 * u y * (ρ x)⁻¹.1)
    (v : Γ → Matrix (Fin 2) (Fin 2) ℂ) (x y : Γ) :
    -((u x * ((ρ x).1 * v y * (ρ x)⁻¹.1)).trace).re = ((u x⁻¹ * v y).trace).re := by
  have h1 : u 1 = 0 := by
    have h := hu 1 1
    simpa using h
  have h2 : u x⁻¹ = -((ρ x)⁻¹.1 * u x * (ρ x).1) := by
    have h := hu x⁻¹ x
    rw [inv_mul_cancel, h1, map_inv, inv_inv] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  rw [h2, neg_mul, trace_neg, Complex.neg_re, neg_inj]
  congr 1
  calc (u x * ((ρ x).1 * v y * (ρ x)⁻¹.1)).trace
      = ((u x * (ρ x).1 * v y) * (ρ x)⁻¹.1).trace := by simp only [mul_assoc]
    _ = ((ρ x)⁻¹.1 * (u x * (ρ x).1 * v y)).trace := trace_mul_comm _ _
    _ = ((ρ x)⁻¹.1 * u x * (ρ x).1 * v y).trace := by simp only [mul_assoc]

/-- The Fox sum of the cup product of two crossed homomorphisms changes sign when they are
exchanged, if the product of the commutators is `1`. -/
theorem foxSum_cup_antisymm {g : ℕ} (a b : Fin g → Γ)
    (hR : (List.ofFn fun j : Fin g => a j * b j * (a j)⁻¹ * (b j)⁻¹).prod = 1)
    {u v : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : ∀ x y : Γ, u (x * y) = u x + (ρ x).1 * u y * (ρ x)⁻¹.1)
    (hv : ∀ x y : Γ, v (x * y) = v x + (ρ x).1 * v y * (ρ x)⁻¹.1) :
    foxSum a b (fun x y => -((u x * ((ρ x).1 * v y * (ρ x)⁻¹.1)).trace).re)
      = -foxSum a b (fun x y => -((v x * ((ρ x).1 * u y * (ρ x)⁻¹.1)).trace).re) := by
  have h := foxSum_coboundary a b (fun z => -((u z * v z).trace).re)
  rw [hR, sub_self] at h
  rw [← foxSum_congr a b (cup_add_cup_swap ρ hu hv), foxSum_add] at h
  linarith

/-- The Fox sum of the cup product of a principal crossed homomorphism with a crossed
homomorphism vanishes, if the product of the commutators is `1`. -/
theorem foxSum_cup_coboundary_left {g : ℕ} (a b : Fin g → Γ)
    (hR : (List.ofFn fun j : Fin g => a j * b j * (a j)⁻¹ * (b j)⁻¹).prod = 1)
    (X : Matrix (Fin 2) (Fin 2) ℂ) {v : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hv : ∀ x y : Γ, v (x * y) = v x + (ρ x).1 * v y * (ρ x)⁻¹.1) :
    foxSum a b (fun x y =>
      -((((ρ x).1 * X * (ρ x)⁻¹.1 - X) * ((ρ x).1 * v y * (ρ x)⁻¹.1)).trace).re) = 0 := by
  have h := foxSum_coboundary a b (fun z => ((X * v z).trace).re)
  rw [hR, sub_self] at h
  rw [← foxSum_congr a b (cup_coboundary_left ρ X hv)] at h
  exact h

/-- A principal crossed homomorphism satisfies the crossed homomorphism identity. -/
theorem coboundary_mul (X : Matrix (Fin 2) (Fin 2) ℂ) (x y : Γ) :
    (ρ (x * y)).1 * X * (ρ (x * y))⁻¹.1 - X
      = ((ρ x).1 * X * (ρ x)⁻¹.1 - X)
        + (ρ x).1 * ((ρ y).1 * X * (ρ y)⁻¹.1 - X) * (ρ x)⁻¹.1 := by
  rw [map_mul, _root_.mul_inv_rev]
  simp only [Submonoid.coe_mul, mul_sub, sub_mul, mul_assoc]
  abel

/-- The cup product is unchanged when the representation and the two functions are conjugated by
a matrix of `SU(2)`. -/
theorem cup_conj (A : specialUnitaryGroup (Fin 2) ℂ) (u v : Γ → Matrix (Fin 2) (Fin 2) ℂ)
    (x y : Γ) :
    -(((A.1 * u x * (A⁻¹).1)
        * ((conj A ρ x).1 * (A.1 * v y * (A⁻¹).1) * (conj A ρ x)⁻¹.1)).trace).re
      = -((u x * ((ρ x).1 * v y * (ρ x)⁻¹.1)).trace).re := by
  have h1 : conj A ρ x = A * ρ x * A⁻¹ := rfl
  have h2 : (conj A ρ x).1 * (A.1 * v y * (A⁻¹).1) * (conj A ρ x)⁻¹.1
      = A.1 * ((ρ x).1 * v y * (ρ x)⁻¹.1) * (A⁻¹).1 := by
    rw [h1, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv]
    simp only [Submonoid.coe_mul]
    have e : (A⁻¹).1 * A.1 = 1 := by rw [coe_inv, star_mul_self]
    calc A.1 * (ρ x).1 * (A⁻¹).1 * (A.1 * v y * (A⁻¹).1) * (A.1 * ((ρ x)⁻¹.1 * (A⁻¹).1))
        = A.1 * (ρ x).1 * ((A⁻¹).1 * A.1) * v y * ((A⁻¹).1 * A.1) * (ρ x)⁻¹.1 * (A⁻¹).1 := by
          simp only [mul_assoc]
      _ = A.1 * ((ρ x).1 * v y * (ρ x)⁻¹.1) * (A⁻¹).1 := by
          rw [e, mul_one, mul_one]; simp only [mul_assoc]
  rw [h2, trace_conj_mul_conj]

omit ρ in
/-- A function `u` that is additive on products vanishes on the partial products of
commutators. -/
theorem additive_prod_take_commutators {g : ℕ} (a b : Fin g → Γ)
    {u : Γ → Matrix (Fin 2) (Fin 2) ℂ} (hu : ∀ x y : Γ, u (x * y) = u x + u y) (k : ℕ)
    (hk : k ≤ g) :
    u ((List.ofFn fun j : Fin g => a j * b j * (a j)⁻¹ * (b j)⁻¹).take k).prod = 0 := by
  have h1 : u 1 = 0 := by
    have := hu 1 1
    rw [mul_one] at this
    exact left_eq_add.mp this
  have hinv : ∀ x : Γ, u x⁻¹ = -u x := by
    intro x
    have := hu x x⁻¹
    rw [mul_inv_cancel, h1] at this
    exact eq_neg_of_add_eq_zero_right this.symm
  induction k with
  | zero => rw [prod_take_ofFn_zero, h1]
  | succ k ih =>
    have hk' : k < g := hk
    have := prod_take_ofFn_succ (fun j : Fin g => a j * b j * (a j)⁻¹ * (b j)⁻¹) ⟨k, hk'⟩
    simp only at this
    rw [this, hu, ih hk'.le, hu, hu, hu, hinv, hinv]
    abel

omit ρ in
/-- The Fox sum of the cup product for the trivial action, when the first function is additive
on products: the sum over `i` of `B (u aᵢ, v bᵢ) - B (u bᵢ, v aᵢ)`. -/
theorem foxSum_of_additive {g : ℕ} (a b : Fin g → Γ)
    {u : Γ → Matrix (Fin 2) (Fin 2) ℂ} (v : Γ → Matrix (Fin 2) (Fin 2) ℂ)
    (hu : ∀ x y : Γ, u (x * y) = u x + u y) :
    foxSum a b (fun x y => -((u x * v y).trace).re)
      = ∑ i : Fin g, (-((u (a i) * v (b i)).trace).re - -((u (b i) * v (a i)).trace).re) := by
  have h1 : u 1 = 0 := by
    have := hu 1 1
    rw [mul_one] at this
    exact left_eq_add.mp this
  have hinv : ∀ x : Γ, u x⁻¹ = -u x := by
    intro x
    have := hu x x⁻¹
    rw [mul_inv_cancel, h1] at this
    exact eq_neg_of_add_eq_zero_right this.symm
  unfold foxSum
  refine Finset.sum_congr rfl fun i _ => ?_
  have hP := additive_prod_take_commutators a b hu i i.2.le
  beta_reduce
  generalize ((List.ofFn fun j : Fin g => a j * b j * (a j)⁻¹ * (b j)⁻¹).take i).prod = P at hP ⊢
  have e1 : u (P * a i * b i * (a i)⁻¹) = u (b i) := by
    rw [hu, hu, hu, hinv, hP]
    abel
  have e2 : u (P * a i) = u (a i) := by rw [hu, hP, zero_add]
  have e3 : u (P * (a i * b i * (a i)⁻¹ * (b i)⁻¹)) = 0 := by
    rw [hu, hu, hu, hu, hinv, hinv, hP]
    abel
  rw [hP, e1, e2, e3]
  simp only [zero_mul, trace_zero, Complex.zero_re, neg_zero]
  ring

/-! ### The parameter space of dimension zero -/

/-- A Euclidean space of dimension zero is a point of volume `1`. -/
theorem volume_univ_euclideanSpace_of_isEmpty (ι : Type*) [Fintype ι] [IsEmpty ι] :
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ ι)) Set.univ = 1 := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι).measure_preimage
    (s := Set.univ) MeasurableSet.univ.nullMeasurableSet
  rw [Set.preimage_univ] at h
  rw [h, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_of_empty]
  simp

/-! ### Derivatives of families of matrices of `SU(2)` -/

section Tangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The product rule for `2 × 2` matrices, entry by entry. -/
theorem of_fderiv_mul {U V : E → Matrix (Fin 2) (Fin 2) ℂ} {x : E}
    (hU : ∀ p q, DifferentiableAt ℝ (fun y => U y p q) x)
    (hV : ∀ p q, DifferentiableAt ℝ (fun y => V y p q) x) (e : E) :
    (Matrix.of fun p q => fderiv ℝ (fun y => (U y * V y) p q) x e)
      = (Matrix.of fun p q => fderiv ℝ (fun y => U y p q) x e) * V x
        + U x * (Matrix.of fun p q => fderiv ℝ (fun y => V y p q) x e) := by
  ext p q
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have h0 := ((hU p 0).hasFDerivAt.mul (hV 0 q).hasFDerivAt).add
    ((hU p 1).hasFDerivAt.mul (hV 1 q).hasFDerivAt)
  have h1 : fderiv ℝ (fun y => U y p 0 * V y 0 q + U y p 1 * V y 1 q) x = _ := h0.fderiv
  rw [h1]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- The derivative of a family of matrices of `SU(2)`, times the inverse of the matrix, lies in
`su(2)`. -/
theorem of_fderiv_mul_inv_mem_su2 {U : E → specialUnitaryGroup (Fin 2) ℂ} {x : E}
    (hU : ∀ p q, DifferentiableAt ℝ (fun y => (U y).1 p q) x) (e : E) :
    (Matrix.of fun p q => fderiv ℝ (fun y => (U y).1 p q) x e) * (U x)⁻¹.1 ∈ su2 := by
  set DU : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun p q => fderiv ℝ (fun y => (U y).1 p q) x e
    with hDU
  have hstar : ∀ p q, DifferentiableAt ℝ (fun y => (star (U y).1) p q) x := by
    intro p q
    exact (hU q p).star
  have hDstar : (Matrix.of fun p q => fderiv ℝ (fun y => (star (U y).1) p q) x e) = DUᴴ := by
    ext p q
    simp only [Matrix.of_apply, conjTranspose_apply, hDU]
    have : (fun y => (star (U y).1) p q) = fun y => star ((U y).1 q p) := rfl
    rw [this, fderiv_star]
    rfl
  have hprod := of_fderiv_mul (U := fun y => (U y).1) (V := fun y => star (U y).1) hU hstar e
  have hzero : (Matrix.of fun p q => fderiv ℝ (fun y => ((U y).1 * star (U y).1) p q) x e) = 0 := by
    ext p q
    have : (fun y => ((U y).1 * star (U y).1) p q) =
        fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ) p q := by
      funext y
      rw [mul_star_self]
    simp only [Matrix.of_apply, this, Matrix.zero_apply]
    rw [fderiv_fun_const]
    rfl
  rw [hzero, hDstar] at hprod
  rw [mem_su2_iff, coe_inv]
  refine ⟨?_, ?_⟩
  · rw [conjTranspose_mul, star_eq_conjTranspose, conjTranspose_conjTranspose]
    rw [← star_eq_conjTranspose (U x).1]
    exact eq_neg_of_add_eq_zero_right hprod.symm
  · obtain ⟨h11, h10, -⟩ := su2_normal_form (U x)
    have hdet : (fun y => (U y).1 0 0 * (U y).1 1 1 - (U y).1 0 1 * (U y).1 1 0)
        = fun _ => (1 : ℂ) := by
      funext y
      rw [← det_fin_two]
      exact (U y).2.2
    have h0 := ((hU 0 0).hasFDerivAt.mul (hU 1 1).hasFDerivAt).sub
      ((hU 0 1).hasFDerivAt.mul (hU 1 0).hasFDerivAt)
    have h1 : fderiv ℝ (fun y => (U y).1 0 0 * (U y).1 1 1 - (U y).1 0 1 * (U y).1 1 0) x = _ :=
      h0.fderiv
    rw [hdet, fderiv_fun_const] at h1
    have hd := congrArg (fun L : E →L[ℝ] ℂ => L e) h1
    simp only [_root_.sub_apply, _root_.add_apply,
      _root_.smul_apply, smul_eq_mul, Pi.zero_apply,
      _root_.zero_apply] at hd
    rw [trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, star_apply, hDU, Matrix.of_apply]
    have e00 : star ((U x).1 0 0) = (U x).1 1 1 := h11.symm
    have e11 : star ((U x).1 1 1) = (U x).1 0 0 := by rw [h11, star_star]
    have e10 : star ((U x).1 1 0) = -(U x).1 0 1 := by rw [h10, star_neg, star_star]
    have e01 : star ((U x).1 0 1) = -(U x).1 1 0 := by rw [h10, neg_neg]
    rw [e00, e11, e10, e01]
    linear_combination (-1 : ℂ) * hd


/-- The derivative of a family of representations at a product of two group elements, times the
inverse: the crossed homomorphism identity. -/
theorem of_fderiv_map_mul_inv (ρ : E → Γ →* specialUnitaryGroup (Fin 2) ℂ) {x : E}
    (hρ : ∀ (γ : Γ) (p q : Fin 2), DifferentiableAt ℝ (fun y => (ρ y γ).1 p q) x) (e : E)
    (γ δ : Γ) :
    (Matrix.of fun p q => fderiv ℝ (fun y => (ρ y (γ * δ)).1 p q) x e) * (ρ x (γ * δ))⁻¹.1
      = (Matrix.of fun p q => fderiv ℝ (fun y => (ρ y γ).1 p q) x e) * (ρ x γ)⁻¹.1
        + (ρ x γ).1 * ((Matrix.of fun p q => fderiv ℝ (fun y => (ρ y δ).1 p q) x e)
            * (ρ x δ)⁻¹.1) * (ρ x γ)⁻¹.1 := by
  have h1 : (fun y => (ρ y (γ * δ)).1) = fun y => (ρ y γ).1 * (ρ y δ).1 := by
    funext y
    rw [map_mul]
    rfl
  have h2 := of_fderiv_mul (U := fun y => (ρ y γ).1) (V := fun y => (ρ y δ).1) (hρ γ) (hρ δ) e
  have h3 : (Matrix.of fun p q => fderiv ℝ (fun y => (ρ y (γ * δ)).1 p q) x e)
      = (Matrix.of fun p q => fderiv ℝ (fun y => ((ρ y γ).1 * (ρ y δ).1) p q) x e) := by
    ext p q
    simp only [Matrix.of_apply]
    rw [show (fun y => (ρ y (γ * δ)).1 p q) = fun y => ((ρ y γ).1 * (ρ y δ).1) p q from by
      funext y; rw [congrFun h1 y]]
  rw [h3, h2, map_mul, _root_.mul_inv_rev]
  simp only [Submonoid.coe_mul]
  have e1 : (ρ x δ).1 * (ρ x δ)⁻¹.1 = 1 := by rw [coe_inv, mul_star_self]
  rw [add_mul]
  congr 1
  · calc (Matrix.of fun p q => fderiv ℝ (fun y => (ρ y γ).1 p q) x e) * (ρ x δ).1
          * ((ρ x δ)⁻¹.1 * (ρ x γ)⁻¹.1)
        = (Matrix.of fun p q => fderiv ℝ (fun y => (ρ y γ).1 p q) x e)
          * ((ρ x δ).1 * (ρ x δ)⁻¹.1) * (ρ x γ)⁻¹.1 := by simp only [mul_assoc]
      _ = _ := by rw [e1, mul_one]
  · simp only [mul_assoc]

end Tangent

/-! ### A family of rotations -/

/-- The derivative of a function of the `i`-th coordinate in the `i`-th coordinate direction. -/
theorem fderiv_comp_apply_single {n : ℕ} (F : ℝ → ℂ) (F' : ℂ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) (h : HasDerivAt F F' (x i)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => F (y i)) x (EuclideanSpace.single i 1) = F' := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => F (y i)) _ x :=
    h.hasFDerivAt.comp x (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt
  rw [h1.fderiv]
  simp

/-- The rotation of angle `θ`, as an element of `SU(2)`: the matrix with rows `(cos θ, sin θ)`
and `(-sin θ, cos θ)`. -/
noncomputable def su2Rotation (θ : ℝ) : specialUnitaryGroup (Fin 2) ℂ :=
  su2Mk (Real.cos θ) (Real.sin θ) (by
    rw [Complex.normSq_ofReal, Complex.normSq_ofReal]
    exact_mod_cast (by nlinarith [Real.cos_sq_add_sin_sq θ] :
      Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1))

theorem coe_su2Rotation (θ : ℝ) :
    (su2Rotation θ).1 =
      !![(Real.cos θ : ℂ), (Real.sin θ : ℂ); -(Real.sin θ : ℂ), (Real.cos θ : ℂ)] := by
  unfold su2Rotation su2Mk
  simp only [Complex.conj_ofReal]

theorem coe_inv_su2Rotation (θ : ℝ) :
    (su2Rotation θ)⁻¹.1 =
      !![(Real.cos θ : ℂ), -(Real.sin θ : ℂ); (Real.sin θ : ℂ), (Real.cos θ : ℂ)] := by
  rw [coe_inv, coe_su2Rotation]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [star_apply, -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- The derivative of the family of representations of `ℤ` sending the generator to the rotation
of angle the parameter, times the inverse, at the generator: the matrix with rows `(0, 1)` and
`(-1, 0)`. -/
theorem of_fderiv_su2Rotation_mul_inv (x : EuclideanSpace ℝ (Fin 1)) :
    (Matrix.of fun p q => fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) =>
        ((zpowersHom (specialUnitaryGroup (Fin 2) ℂ) (su2Rotation (y 0)))
          (Multiplicative.ofAdd 1)).1 p q) x (EuclideanSpace.single 0 1))
      * ((zpowersHom (specialUnitaryGroup (Fin 2) ℂ) (su2Rotation (x 0)))
          (Multiplicative.ofAdd 1))⁻¹.1
      = !![0, 1; -1, 0] := by
  have hz : ∀ t : ℝ, (zpowersHom (specialUnitaryGroup (Fin 2) ℂ) (su2Rotation t))
      (Multiplicative.ofAdd 1) = su2Rotation t := fun t => by simp
  simp only [hz]
  have hcos := fun t : ℝ => (Real.hasDerivAt_cos t).ofReal_comp
  have hsin := fun t : ℝ => (Real.hasDerivAt_sin t).ofReal_comp
  have d00 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) => (su2Rotation (y 0)).1 0 0) x
      (EuclideanSpace.single 0 1) = ((-Real.sin (x 0) : ℝ) : ℂ) := by
    have : (fun y : EuclideanSpace ℝ (Fin 1) => (su2Rotation (y 0)).1 0 0)
        = fun y => (fun t : ℝ => ((Real.cos t : ℝ) : ℂ)) (y 0) := by
      funext y; simp [coe_su2Rotation]
    rw [this]
    exact fderiv_comp_apply_single _ _ x 0 (hcos (x 0))
  have d01 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) => (su2Rotation (y 0)).1 0 1) x
      (EuclideanSpace.single 0 1) = ((Real.cos (x 0) : ℝ) : ℂ) := by
    have : (fun y : EuclideanSpace ℝ (Fin 1) => (su2Rotation (y 0)).1 0 1)
        = fun y => (fun t : ℝ => ((Real.sin t : ℝ) : ℂ)) (y 0) := by
      funext y; simp [coe_su2Rotation]
    rw [this]
    exact fderiv_comp_apply_single _ _ x 0 (hsin (x 0))
  have d10 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) => (su2Rotation (y 0)).1 1 0) x
      (EuclideanSpace.single 0 1) = -((Real.cos (x 0) : ℝ) : ℂ) := by
    have : (fun y : EuclideanSpace ℝ (Fin 1) => (su2Rotation (y 0)).1 1 0)
        = fun y => (fun t : ℝ => -((Real.sin t : ℝ) : ℂ)) (y 0) := by
      funext y; simp [coe_su2Rotation]
    rw [this]
    exact fderiv_comp_apply_single _ _ x 0 (hsin (x 0)).neg
  have d11 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) => (su2Rotation (y 0)).1 1 1) x
      (EuclideanSpace.single 0 1) = ((-Real.sin (x 0) : ℝ) : ℂ) := by
    have : (fun y : EuclideanSpace ℝ (Fin 1) => (su2Rotation (y 0)).1 1 1)
        = fun y => (fun t : ℝ => ((Real.cos t : ℝ) : ℂ)) (y 0) := by
      funext y; simp [coe_su2Rotation]
    rw [this]
    exact fderiv_comp_apply_single _ _ x 0 (hcos (x 0))
  rw [coe_inv_su2Rotation]
  have hcs := Complex.cos_sq_add_sin_sq ((x 0 : ℝ) : ℂ)
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, d00, d01, d10, d11] <;>
    first | linear_combination hcs | linear_combination (-1 : ℂ) * hcs | ring

/-! ### A family of representations of the torus group by rotations -/

/-- The rotation of angle `0` is the identity. -/
theorem su2Rotation_zero : su2Rotation 0 = 1 := by
  apply Subtype.ext
  rw [coe_su2Rotation]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The rotation of angle `θ + θ'` is the product of the rotations of angles `θ` and `θ'`. -/
theorem su2Rotation_add (θ θ' : ℝ) : su2Rotation (θ + θ') = su2Rotation θ * su2Rotation θ' := by
  apply Subtype.ext
  rw [Submonoid.coe_mul, coe_su2Rotation, coe_su2Rotation, coe_su2Rotation]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

/-- Rotations commute with the rotation by a quarter turn: conjugation by a rotation fixes the
matrix with rows `(0, 1)` and `(-1, 0)`. -/
theorem coe_su2Rotation_mul_mul_inv (θ : ℝ) :
    (su2Rotation θ).1 * !![0, 1; -1, 0] * (su2Rotation θ)⁻¹.1 = !![0, 1; -1, 0] := by
  rw [coe_inv_su2Rotation, coe_su2Rotation]
  have hcs := Complex.cos_sq_add_sin_sq ((θ : ℝ) : ℂ)
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | linear_combination hcs | linear_combination (-1 : ℂ) * hcs | ring

/-- The derivative of the composition of a function of a real variable with a continuous linear
functional. -/
theorem fderiv_comp_clm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℝ → ℂ)
    (F' : ℂ) (L : E →L[ℝ] ℝ) (x v : E) (h : HasDerivAt F F' (L x)) :
    fderiv ℝ (fun y : E => F (L y)) x v = (L v) • F' := by
  have h1 : HasFDerivAt (fun y : E => F (L y)) _ x := h.hasFDerivAt.comp x L.hasFDerivAt
  rw [h1.fderiv]
  simp

/-- The derivative of a family of rotations whose angle is a continuous linear functional `L` of
the parameter: the matrix of the derivatives of the entries at `x` in the direction `v` is `L v`
times the product of the matrix with rows `(0, 1)` and `(-1, 0)` and the rotation at `x`. -/
theorem of_fderiv_su2Rotation_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (x v : E) :
    (Matrix.of fun p q => fderiv ℝ (fun y : E => (su2Rotation (L y)).1 p q) x v) =
      (L v) • (!![0, 1; -1, 0] * (su2Rotation (L x)).1) := by
  have hcos := fun t : ℝ => (Real.hasDerivAt_cos t).ofReal_comp
  have hsin := fun t : ℝ => (Real.hasDerivAt_sin t).ofReal_comp
  have d00 : fderiv ℝ (fun y : E => (su2Rotation (L y)).1 0 0) x v
      = (L v) • ((-Real.sin (L x) : ℝ) : ℂ) := by
    have : (fun y : E => (su2Rotation (L y)).1 0 0)
        = fun y => (fun t : ℝ => ((Real.cos t : ℝ) : ℂ)) (L y) := by
      funext y; simp [coe_su2Rotation]
    rw [this]
    exact fderiv_comp_clm_apply _ _ L x v (hcos (L x))
  have d01 : fderiv ℝ (fun y : E => (su2Rotation (L y)).1 0 1) x v
      = (L v) • ((Real.cos (L x) : ℝ) : ℂ) := by
    have : (fun y : E => (su2Rotation (L y)).1 0 1)
        = fun y => (fun t : ℝ => ((Real.sin t : ℝ) : ℂ)) (L y) := by
      funext y; simp [coe_su2Rotation]
    rw [this]
    exact fderiv_comp_clm_apply _ _ L x v (hsin (L x))
  have d10 : fderiv ℝ (fun y : E => (su2Rotation (L y)).1 1 0) x v
      = (L v) • (-((Real.cos (L x) : ℝ) : ℂ)) := by
    have : (fun y : E => (su2Rotation (L y)).1 1 0)
        = fun y => (fun t : ℝ => -((Real.sin t : ℝ) : ℂ)) (L y) := by
      funext y; simp [coe_su2Rotation]
    rw [this]
    exact fderiv_comp_clm_apply _ _ L x v (hsin (L x)).neg
  have d11 : fderiv ℝ (fun y : E => (su2Rotation (L y)).1 1 1) x v
      = (L v) • ((-Real.sin (L x) : ℝ) : ℂ) := by
    have : (fun y : E => (su2Rotation (L y)).1 1 1)
        = fun y => (fun t : ℝ => ((Real.cos t : ℝ) : ℂ)) (L y) := by
      funext y; simp [coe_su2Rotation]
    rw [this]
    exact fderiv_comp_clm_apply _ _ L x v (hcos (L x))
  rw [coe_su2Rotation]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [d00, d01, d10, d11]

/-- The family of representations of the torus group `ℤ × ℤ` in `SU(2)` parametrised by two
angles: `(m, n)` goes to the rotation of angle `m x₀ + n x₁`, so the two generators go to the
rotations of angles `x₀` and `x₁`. -/
noncomputable def rotationFamily (x : EuclideanSpace ℝ (Fin 2)) :
    Multiplicative (ℤ × ℤ) →* specialUnitaryGroup (Fin 2) ℂ where
  toFun γ := su2Rotation ((Multiplicative.toAdd γ).1 * x 0 + (Multiplicative.toAdd γ).2 * x 1)
  map_one' := by simp [su2Rotation_zero]
  map_mul' γ δ := by
    rw [← su2Rotation_add]
    congr 1
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, Int.cast_add]
    ring

/-- The derivative of the family `rotationFamily` after a continuous linear change of parameter
`A`: the matrix of the derivatives of the entries of `y ↦ rotationFamily (A y) (m, n)` at `x` in
the direction `v` is `m (A v)₀ + n (A v)₁` times the product of the matrix with rows `(0, 1)`
and `(-1, 0)` and the value at `A x`. -/
theorem of_fderiv_rotationFamily_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] EuclideanSpace ℝ (Fin 2)) (x v : E) (γ : Multiplicative (ℤ × ℤ)) :
    (Matrix.of fun p q => fderiv ℝ (fun y => (rotationFamily (A y) γ).1 p q) x v) =
      (((Multiplicative.toAdd γ).1 : ℝ) * (A v) 0 + ((Multiplicative.toAdd γ).2 : ℝ) * (A v) 1) •
        (!![0, 1; -1, 0] * (rotationFamily (A x) γ).1) := by
  set L : E →L[ℝ] ℝ :=
    ((((Multiplicative.toAdd γ).1 : ℝ) • EuclideanSpace.proj 0 +
      ((Multiplicative.toAdd γ).2 : ℝ) • EuclideanSpace.proj 1 :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).comp A with hL
  have hLy : ∀ y : E, rotationFamily (A y) γ = su2Rotation (L y) := fun y => by
    simp [rotationFamily, hL]
  simp only [hLy]
  rw [of_fderiv_su2Rotation_clm L x v]
  congr 1

/-- The tangent of the family `rotationFamily` at the parameter `x` in the direction `v`: the
function `(m, n) ↦ (m v₀ + n v₁) J`, with `J` the matrix with rows `(0, 1)` and `(-1, 0)`. -/
theorem of_fderiv_rotationFamily_mul_inv (x v : EuclideanSpace ℝ (Fin 2))
    (γ : Multiplicative (ℤ × ℤ)) :
    (Matrix.of fun p q => fderiv ℝ (fun y => (rotationFamily y γ).1 p q) x v) *
        (rotationFamily x γ)⁻¹.1 =
      (((Multiplicative.toAdd γ).1 : ℝ) * v 0 + ((Multiplicative.toAdd γ).2 : ℝ) * v 1) •
        !![0, 1; -1, 0] := by
  have h := of_fderiv_rotationFamily_comp
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x v γ
  simp only [ContinuousLinearMap.id_apply] at h
  have hinv : (rotationFamily x γ).1 * (rotationFamily x γ)⁻¹.1 = 1 := by
    rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one]
  rw [h, smul_mul_assoc, mul_assoc, hinv, mul_one]

/-! ### The presentation of the torus group -/

/-- The torus group `ℤ × ℤ` is presented by its generators `(1, 0)`, `(0, 1)` and their
commutator: the homomorphism of the free group on two letters that sends them to the generators
is surjective, and its kernel is the normal closure of the commutator of the letters, written as
the product of the list of the one commutator. -/
theorem torus_presentation :
    Function.Surjective (FreeGroup.lift (Sum.elim
        (fun _ : Fin 1 => Multiplicative.ofAdd ((1, 0) : ℤ × ℤ))
        (fun _ : Fin 1 => Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)))) ∧
      (FreeGroup.lift (Sum.elim (fun _ : Fin 1 => Multiplicative.ofAdd ((1, 0) : ℤ × ℤ))
        (fun _ : Fin 1 => Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)))).ker =
        Subgroup.normalClosure {((List.ofFn fun j : Fin 1 =>
          FreeGroup.of (Sum.inl j : Fin 1 ⊕ Fin 1) * FreeGroup.of (Sum.inr j) *
            (FreeGroup.of (Sum.inl j))⁻¹ * (FreeGroup.of (Sum.inr j))⁻¹).take 1).prod} := by
  set x : FreeGroup (Fin 1 ⊕ Fin 1) := FreeGroup.of (Sum.inl 0) with hx
  set y : FreeGroup (Fin 1 ⊕ Fin 1) := FreeGroup.of (Sum.inr 0) with hy
  set f := FreeGroup.lift (Sum.elim (fun _ : Fin 1 => Multiplicative.ofAdd ((1, 0) : ℤ × ℤ))
    (fun _ : Fin 1 => Multiplicative.ofAdd ((0, 1) : ℤ × ℤ))) with hf
  have hfx : f x = Multiplicative.ofAdd ((1, 0) : ℤ × ℤ) := by simp [hf, hx]
  have hfy : f y = Multiplicative.ofAdd ((0, 1) : ℤ × ℤ) := by simp [hf, hy]
  have hr : ((List.ofFn fun j : Fin 1 =>
      FreeGroup.of (Sum.inl j : Fin 1 ⊕ Fin 1) * FreeGroup.of (Sum.inr j) *
        (FreeGroup.of (Sum.inl j))⁻¹ * (FreeGroup.of (Sum.inr j))⁻¹).take 1).prod =
      x * y * x⁻¹ * y⁻¹ := by
    simp [List.ofFn_succ, hx, hy]
  rw [hr]
  refine ⟨fun γ => ⟨x ^ (Multiplicative.toAdd γ).1 * y ^ (Multiplicative.toAdd γ).2, ?_⟩, ?_⟩
  · rw [map_mul, map_zpow, map_zpow, hfx, hfy, ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
    conv_rhs => rw [← ofAdd_toAdd γ]
    congr 1
    ext <;> simp
  set N := Subgroup.normalClosure ({x * y * x⁻¹ * y⁻¹} : Set (FreeGroup (Fin 1 ⊕ Fin 1))) with hN
  apply le_antisymm
  · intro w hw
    have hc : QuotientGroup.mk' N x * QuotientGroup.mk' N y =
        QuotientGroup.mk' N y * QuotientGroup.mk' N x := by
      have h1 : QuotientGroup.mk' N (x * y * x⁻¹ * y⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
      rw [map_mul, map_mul, map_mul, map_inv, map_inv] at h1
      calc QuotientGroup.mk' N x * QuotientGroup.mk' N y
          = QuotientGroup.mk' N x * QuotientGroup.mk' N y * (QuotientGroup.mk' N x)⁻¹ *
            (QuotientGroup.mk' N y)⁻¹ * QuotientGroup.mk' N y * QuotientGroup.mk' N x := by group
        _ = QuotientGroup.mk' N y * QuotientGroup.mk' N x := by rw [h1, one_mul]
    have hcz : ∀ m n : ℤ, Commute (QuotientGroup.mk' N x ^ m) (QuotientGroup.mk' N y ^ n) :=
      fun m n => Commute.zpow_zpow hc m n
    let ψ : Multiplicative (ℤ × ℤ) →* FreeGroup (Fin 1 ⊕ Fin 1) ⧸ N :=
      { toFun := fun γ => QuotientGroup.mk' N x ^ (Multiplicative.toAdd γ).1 *
          QuotientGroup.mk' N y ^ (Multiplicative.toAdd γ).2
        map_one' := by simp
        map_mul' := fun γ δ => by
          simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, _root_.zpow_add]
          rw [mul_assoc, ← mul_assoc (_ ^ (Multiplicative.toAdd δ).1),
            (hcz (Multiplicative.toAdd δ).1 (Multiplicative.toAdd γ).2).eq]
          simp only [mul_assoc] }
    have hψ : ψ.comp f = QuotientGroup.mk' N := by
      ext (j | j)
      · have hj : j = 0 := Subsingleton.elim _ _
        subst hj
        show ψ (f x) = QuotientGroup.mk' N x
        rw [hfx]
        simp [ψ]
      · have hj : j = 0 := Subsingleton.elim _ _
        subst hj
        show ψ (f y) = QuotientGroup.mk' N y
        rw [hfy]
        simp [ψ]
    have h2 : ψ (f w) = QuotientGroup.mk' N w := congrArg (fun φ => φ w) hψ
    rw [MonoidHom.mem_ker.mp hw, map_one] at h2
    exact (QuotientGroup.eq_one_iff w).1 h2.symm
  · refine Subgroup.normalClosure_le_normal ?_
    rw [Set.singleton_subset_iff]
    show f (x * y * x⁻¹ * y⁻¹) = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (f x), mul_inv_cancel_right,
      mul_inv_cancel]

end SU2Rep
