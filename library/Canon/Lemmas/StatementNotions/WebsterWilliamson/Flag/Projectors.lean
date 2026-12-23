import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Smooth.Basic

/-!
# Projectors of rank one

A matrix with the trace one, whose minors of size two vanish, is a projector to a line. Such
matrices lift along ideals with square zero. So the variety of these matrices is smooth.

## Main definitions

* `WebsterWilliamson.LineProjector ι A`: the projectors of rank one.
* `WebsterWilliamson.LineProjector.UniversalRing ι A`: the functions on the variety.

## Main results

* `WebsterWilliamson.LineProjector.exists_map_eq`: projectors lift along ideals with square zero.
* `WebsterWilliamson.LineProjector.formallySmooth_universalRing`
-/

open Matrix

noncomputable section

namespace WebsterWilliamson

/-- A projector of rank one: a matrix with the trace one, whose minors of size two vanish. -/
@[ext]
structure LineProjector (ι : Type) [Fintype ι] (A : Type*) [CommRing A] where
  /-- The matrix. -/
  matrix : Matrix ι ι A
  minor_eq (i j l m : ι) : matrix i j * matrix l m = matrix i m * matrix l j
  trace_eq : matrix.trace = 1

namespace LineProjector

variable {ι : Type} [Fintype ι] {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

/-- The image under a homomorphism of rings. -/
@[simps]
def map (f : A →+* B) (p : LineProjector ι A) : LineProjector ι B where
  matrix := p.matrix.map f
  minor_eq i j l m := by simp only [map_apply, ← map_mul, p.minor_eq i j l m]
  trace_eq := by rw [← AddMonoidHom.map_trace, p.trace_eq, map_one]

theorem map_comp (g : B →+* C) (f : A →+* B) (p : LineProjector ι A) :
    p.map (g.comp f) = (p.map f).map g := rfl

/-- If the minors of a matrix belong to an ideal with square zero, then those of its square
vanish. -/
theorem minor_mul_self {I : Ideal A} (hI : I ^ 2 = ⊥) {M : Matrix ι ι A}
    (hM : ∀ i j l m, M i j * M l m - M i m * M l j ∈ I) (i j l m : ι) :
    (M * M) i j * (M * M) l m = (M * M) i m * (M * M) l j := by
  classical
  have h0 {a b : A} (ha : a ∈ I) (hb : b ∈ I) : a * b = 0 := by
    have := Ideal.mul_mem_mul ha hb
    rwa [← pow_two, hI, Ideal.mem_bot] at this
  rw [← sub_eq_zero]
  simp only [mul_apply, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_involution (fun a _ ↦ a.swap) (fun a _ ↦ ?_) (fun a _ ha h ↦ ha ?_)
    (fun _ _ ↦ Finset.mem_univ _) fun a _ ↦ a.swap_swap
  · dsimp only [Prod.fst_swap, Prod.snd_swap]
    linear_combination h0 (hM i a.1 l a.2) (hM a.1 j a.2 m)
  · have : a.1 = a.2 := congr($h.2)
    rw [this]
    ring

theorem matrix_mul_self (p : LineProjector ι A) : p.matrix * p.matrix = p.matrix := by
  ext i j
  simp only [mul_apply, p.minor_eq i _ _ j, ← Finset.mul_sum]
  exact (congrArg _ p.trace_eq).trans (mul_one _)

/-- Projectors of rank one lift along ideals with square zero. -/
theorem exists_map_eq {I : Ideal A} (hI : I ^ 2 = ⊥) (p : LineProjector ι (A ⧸ I)) :
    ∃ q : LineProjector ι A, q.map (Ideal.Quotient.mk I) = p := by
  classical
  let π := Ideal.Quotient.mk I
  choose M hM using fun i j ↦ Ideal.Quotient.mk_surjective (p.matrix i j)
  have hM : (Matrix.of M).map π = p.matrix := Matrix.ext hM
  let N := Matrix.of M * Matrix.of M
  have hN : N.map π = p.matrix := by rw [Matrix.map_mul, hM, p.matrix_mul_self]
  have ht : π N.trace = 1 := by rw [AddMonoidHom.map_trace, hN, p.trace_eq]
  obtain ⟨u, hu⟩ : IsUnit N.trace := by
    rw [← IsNilpotent.isUnit_quotient_mk_iff (I := I) ⟨2, hI⟩]
    exact ht ▸ isUnit_one
  refine ⟨⟨u⁻¹.1 • N, fun i j l m ↦ ?_, by simp [← hu]⟩, LineProjector.ext ?_⟩
  · have h := minor_mul_self (M := Matrix.of M) hI (fun i j l m ↦ ?_) i j l m
    · change u⁻¹.1 * N i j * (u⁻¹.1 * N l m) = u⁻¹.1 * N i m * (u⁻¹.1 * N l j)
      linear_combination u⁻¹.1 * u⁻¹.1 * h
    · rw [← Ideal.Quotient.eq, map_mul, map_mul]
      exact (congr($hM i j * $hM l m)).trans ((p.minor_eq i j l m).trans
        congr($hM i m * $hM l j).symm)
  · have hu' : π u⁻¹.1 = 1 := by
      have := congrArg π u.inv_mul
      rwa [map_mul, hu, ht, mul_one, map_one] at this
    ext i j
    exact (map_mul π _ _).trans ((congr($hu' * $hN i j)).trans (one_mul _))

/-- The image of a projector under an endomorphism and an automorphism has vanishing minors. -/
theorem minor_mul_mul (p : LineProjector ι A) (X Y : Matrix ι ι A) (i j l m : ι) :
    (X * p.matrix * Y) i j * (X * p.matrix * Y) l m =
      (X * p.matrix * Y) i m * (X * p.matrix * Y) l j := by
  have h (i j l m : ι) : (X * p.matrix) i j * (X * p.matrix) l m =
      (X * p.matrix) i m * (X * p.matrix) l j := by
    simp only [mul_apply, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by
      linear_combination X i a * X l c * p.minor_eq a j c m
  generalize X * p.matrix = N at h ⊢
  simp only [mul_apply, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by
    linear_combination Y a m * Y c j * h i c l a

variable [DecidableEq ι]

/-- Invertible matrices act by conjugation. -/
instance : MulAction (GL ι A) (LineProjector ι A) where
  smul g p :=
    { matrix := g.1 * p.matrix * g⁻¹.1
      minor_eq := p.minor_mul_mul _ _
      trace_eq := by rw [trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul, p.trace_eq] }
  one_smul p := LineProjector.ext (by
    change (1 : GL ι A).1 * p.matrix * (1 : GL ι A)⁻¹.1 = _
    simp)
  mul_smul g h p := LineProjector.ext (by
    change (g * h).1 * p.matrix * (g * h)⁻¹.1 = g.1 * (h.1 * p.matrix * h⁻¹.1) * g⁻¹.1
    simp [mul_assoc])

theorem matrix_smul (g : GL ι A) (p : LineProjector ι A) :
    (g • p).matrix = g.1 * p.matrix * g⁻¹.1 := rfl

theorem map_smul (f : A →+* B) (g : GL ι A) (p : LineProjector ι A) :
    (g • p).map f = GeneralLinearGroup.map f g • p.map f := by
  refine LineProjector.ext ?_
  rw [matrix_smul, map_matrix, matrix_smul, Matrix.map_mul, Matrix.map_mul, ← map_inv]
  rfl

omit [DecidableEq ι]

variable (ι A) in
/-- The equations of the projectors of rank one. -/
def equations : Ideal (MvPolynomial (ι × ι) A) :=
  Ideal.span (insert (∑ i, MvPolynomial.X (i, i) - 1) (Set.range fun q : (ι × ι) × ι × ι ↦
    MvPolynomial.X q.1 * MvPolynomial.X q.2 -
      MvPolynomial.X (q.1.1, q.2.2) * MvPolynomial.X (q.2.1, q.1.2)))

variable (ι A) in
/-- The functions on the variety of the projectors of rank one. -/
abbrev UniversalRing : Type _ := MvPolynomial (ι × ι) A ⧸ equations ι A

variable (ι A) in
/-- The universal projector of rank one. -/
def universal : LineProjector ι (UniversalRing ι A) where
  matrix := .of fun i j ↦ Ideal.Quotient.mk _ (MvPolynomial.X (i, j))
  minor_eq i j l m := by
    simp only [of_apply, ← map_mul]
    exact Ideal.Quotient.eq.2 (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨((i, j), l, m), rfl⟩))
  trace_eq := by
    simp only [Matrix.trace, diag_apply, of_apply, ← map_sum]
    exact Ideal.Quotient.eq.2 (Ideal.subset_span (Set.mem_insert _ _))

variable [Algebra A B] (p : LineProjector ι B)

/-- A projector of rank one satisfies the equations. -/
theorem equations_le : equations ι A ≤
    RingHom.ker (MvPolynomial.aeval (R := A) fun q : ι × ι ↦ p.matrix q.1 q.2) := by
  refine Ideal.span_le.2 (Set.insert_subset ?_ ?_)
  · simpa [sub_eq_zero, Matrix.trace] using p.trace_eq
  · rintro _ ⟨q, rfl⟩
    simpa [sub_eq_zero] using p.minor_eq ..

variable (A) in
/-- The homomorphism that is given by a projector of rank one. -/
def lift : UniversalRing ι A →ₐ[A] B := Ideal.Quotient.liftₐ _ _ p.equations_le

theorem map_lift_universal : (universal ι A).map (lift A p).toRingHom = p :=
  LineProjector.ext (Matrix.ext fun i j ↦ MvPolynomial.aeval_X (R := A)
    (fun q : ι × ι ↦ p.matrix q.1 q.2) (i, j))

theorem hom_ext {f g : UniversalRing ι A →ₐ[A] B}
    (h : (universal ι A).map f.toRingHom = (universal ι A).map g.toRingHom) : f = g :=
  Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun q ↦ congr(($h).matrix q.1 q.2))

variable (ι A) in
/-- The variety of the projectors of rank one is smooth. -/
theorem formallySmooth_universalRing : Algebra.FormallySmooth A (UniversalRing ι A) := by
  refine .of_comp_surjective fun B _ _ I hI f ↦ ?_
  obtain ⟨p, hp⟩ := exists_map_eq hI ((universal ι A).map f.toRingHom)
  refine ⟨lift A p, hom_ext (.trans ?_ hp)⟩
  exact congrArg (map (Ideal.Quotient.mk I)) (map_lift_universal p)

end LineProjector

end WebsterWilliamson
