import Canon.Lemmas.OblomkovRozansky.Cubic
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The symmetry of the cubic relation on three strands

A polynomial in the entries of `X`, `c` and `c⁻¹` that vanishes on all points of the fibre product
of three crossings also vanishes after the reflection of the diagram, which exchanges the two
sides of the cubic relation.

The equations of the fibre product are linear in `X` with unimodular coefficients for the first
two crossings, so the fibre product is a hypersurface in a localised polynomial ring. On it the
lower left entry of `c⁻¹` is a nonzerodivisor, as it is a product of two variables up to a unit,
and where it is invertible the reflected point lifts to the fibre product.
-/

namespace OblomkovRozansky

open Matrix

universe u

/-- The reflection of a matrix in the antidiagonal, an anti-automorphism. -/
def reflect {A : Type*} (M : Matrix (Fin 3) (Fin 3) A) : Matrix (Fin 3) (Fin 3) A :=
  fun i j => M j.rev i.rev

theorem reflect_mul {A : Type*} [CommRing A] (M N : Matrix (Fin 3) (Fin 3) A) :
    reflect (M * N) = reflect N * reflect M := by
  ext i j
  simp only [reflect, Matrix.mul_apply]
  rw [← Equiv.sum_comp Fin.revPerm]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem reflect_one {A : Type*} [CommRing A] :
    reflect (1 : Matrix (Fin 3) (Fin 3) A) = 1 := by
  ext i j
  simp [reflect, Matrix.one_apply, eq_comm]

theorem IsReversed.reflect {A : Type*} [CommRing A] {X Z : Matrix (Fin 3) (Fin 3) A}
    (h : IsReversed X Z) : IsReversed (reflect X) (reflect Z) :=
  ⟨h.k20, h.k10, h.k00, h.k21, h.k11, h.k22⟩

theorem IsReversed.map {A B F : Type*} [CommRing A] [CommRing B] [FunLike F A B]
    [RingHomClass F A B] {X Z : Matrix (Fin 3) (Fin 3) A} (h : IsReversed X Z) (φ : F) :
    IsReversed (X.map φ) (Z.map φ) := by
  constructor <;> simp [h.k20, h.k21, h.k22, h.k10, h.k11, h.k00]

/-- A point of the fibre product of three crossings on three strands: the matrix `X`, the product
`a` of the first two crossings and the third crossing `b`. -/
structure IsTriplePoint {A : Type*} [CommRing A] (X a a' b b' : Matrix (Fin 3) (Fin 3) A) :
    Prop where
  x10 : X 1 0 = 0
  x20 : X 2 0 = 0
  x21 : X 2 1 = 0
  mul_left : a * a' = 1
  mul_right : a' * a = 1
  block_left : b * b' = 1
  block_right : b' * b = 1
  b02 : b 0 2 = 0
  b12 : b 1 2 = 0
  b20 : b 2 0 = 0
  b21 : b 2 1 = 0
  b22 : b 2 2 = 1
  a20 : a 2 0 = 0
  first : (X 0 0 - X 1 1) * a 0 0 + X 0 1 * a 1 0 = 0
  second : a' 2 2 * (X 2 2 - X 0 0) + a' 2 1 * X 1 2 + a' 2 0 * X 0 2 = 0
  third : ((a' * X * a) 0 0 - (a' * X * a) 1 1) * b 0 0 + (a' * X * a) 0 1 * b 1 0 = 0

section

variable {A : Type*} [CommRing A] {X a a' b b' : Matrix (Fin 3) (Fin 3) A}

theorem IsTriplePoint.isReversed (h : IsTriplePoint X a a' b b') :
    IsReversed X (b' * a' * X * (a * b)) := by
  simpa only [Matrix.mul_assoc] using isReversed_of_fibreProduct h.x10 h.x20 h.x21 h.mul_left
    h.mul_right h.block_left h.block_right h.b02 h.b12 h.b20 h.b21 h.b22 h.a20 h.first h.second
    h.third

/-- The equations `k i j` where `c 2 0` is invertible lift to the fibre product. -/
theorem exists_isTriplePoint {c c' : Matrix (Fin 3) (Fin 3) A} (hX10 : X 1 0 = 0)
    (hX20 : X 2 0 = 0) (hX21 : X 2 1 = 0) (hc : c * c' = 1) (hc' : c' * c = 1)
    (hu : IsUnit (c 2 0)) (hk : IsReversed X (c' * X * c)) :
    ∃ a a' b b', IsTriplePoint X a a' b b' ∧ a * b = c ∧ b' * a' = c' := by
  obtain ⟨b, b', hb, hb', b02, b12, b20, b21, b22, b10, ha20, ha21⟩ := exists_block_lift c hu
  have hab : c * b' * b = c := by rw [Matrix.mul_assoc, hb', Matrix.mul_one]
  have hab' : b' * (b * c') = c' := by rw [← Matrix.mul_assoc, hb', Matrix.one_mul]
  have ha : c * b' * (b * c') = 1 := by rw [Matrix.mul_assoc, hab', hc]
  have ha' : b * c' * (c * b') = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc c', hc', Matrix.one_mul, hb]
  have hZ : b' * (b * c' * X * (c * b')) * b = c' * X * c := by
    calc b' * (b * c' * X * (c * b')) * b = (b' * b) * (c' * X * c) * (b' * b) := by
          simp only [Matrix.mul_assoc]
      _ = c' * X * c := by rw [hb', Matrix.one_mul, Matrix.mul_one]
  obtain ⟨h₁, h₂, h₃⟩ := fibreProduct_of_isReversed hX10 hX20 hX21 ha ha' hb hb' b02 b12 b20 b21
    b22 ha20 (ha21 ▸ isUnit_one) (b10 ▸ hu) (hZ.symm ▸ hk)
  exact ⟨_, _, b, b', ⟨hX10, hX20, hX21, ha, ha', hb, hb', b02, b12, b20, b21, b22, ha20, h₁, h₂,
    h₃⟩, hab, hab'⟩

end

/-- A prime that does not divide `l` is a nonzerodivisor modulo `l`. -/
theorem dvd_of_dvd_prime_mul {P : Type*} [CommRing P] [IsDomain P] {p l q : P} (hp : Prime p)
    (hl : ¬p ∣ l) (h : l ∣ p * q) : l ∣ q := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨r', rfl⟩ := (hp.dvd_or_dvd ⟨q, hr.symm⟩).resolve_left hl
  exact ⟨r', mul_left_cancel₀ hp.ne_zero (by rw [hr]; ring)⟩

/-- An entry of `X`, of `c` or of `c⁻¹`. -/
abbrev Entry := (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)

/-- The value of a polynomial in the entries at three matrices. -/
noncomputable def evalEntries {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (X c c' : Matrix (Fin 3) (Fin 3) A) : MvPolynomial Entry k →ₐ[k] A :=
  MvPolynomial.aeval
    (Sum.elim (fun p => X p.1 p.2) (Sum.elim (fun p => c p.1 p.2) fun p => c' p.1 p.2))

theorem map_evalEntries {k A B : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] (φ : A →ₐ[k] B) (X c c' : Matrix (Fin 3) (Fin 3) A)
    (s : MvPolynomial Entry k) :
    φ (evalEntries X c c' s) = evalEntries (X.map φ) (c.map φ) (c'.map φ) s := by
  rw [evalEntries, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2
  funext v
  rcases v with p | p | p <;> rfl

namespace CubicModel

/-- The coordinates of the hypersurface: the entries of `a`, of the block of `b`, and four
parameters of `X`. -/
abbrev Var := (Fin 3 × Fin 3) ⊕ (Fin 2 × Fin 2) ⊕ Fin 4

variable (k : Type u) [CommRing k]

/-- The first two crossings as a polynomial matrix; the entry `2 0` is `0`. -/
noncomputable def aPoly : Matrix (Fin 3) (Fin 3) (MvPolynomial Var k) :=
  fun i j => if i = 2 ∧ j = 0 then 0 else .X (.inl (i, j))

/-- The third crossing as a polynomial matrix. -/
noncomputable def bPoly : Matrix (Fin 3) (Fin 3) (MvPolynomial Var k) :=
  !![.X (.inr (.inl (0, 0))), .X (.inr (.inl (0, 1))), 0;
     .X (.inr (.inl (1, 0))), .X (.inr (.inl (1, 1))), 0; 0, 0, 1]

/-- The product of the two determinants, to be inverted. -/
noncomputable def denom : MvPolynomial Var k := (aPoly k).det * (bPoly k).det

/-- The localised polynomial ring that contains the hypersurface. -/
abbrev Ambient := Localization.Away (denom k)

/-- The first two crossings over the ambient ring. -/
noncomputable def aMat : Matrix (Fin 3) (Fin 3) (Ambient k) :=
  (aPoly k).map (algebraMap _ _)

/-- The third crossing over the ambient ring. -/
noncomputable def bMat : Matrix (Fin 3) (Fin 3) (Ambient k) :=
  (bPoly k).map (algebraMap _ _)

/-- The matrix `X` in the parameters that solve the equations of the first two crossings. -/
noncomputable def xMat : Matrix (Fin 3) (Fin 3) (Ambient k) :=
  let p : Fin 4 → Ambient k := fun i => algebraMap _ _ (MvPolynomial.X (R := k)
    (Sum.inr (Sum.inr i) : Var))
  let a := aMat k
  !![p 3 + a 1 0 * p 0, -(a 0 0 * p 0), a 0 0 * p 1 + a 0 1 * p 2;
     0, p 3, a 1 0 * p 1 + a 1 1 * p 2;
     0, 0, p 3 + a 1 0 * p 0 + a 2 1 * p 2]

/-- The equation of the third crossing in the ambient ring. -/
noncomputable def equation : Ambient k :=
  let Y := (aMat k)⁻¹ * xMat k * aMat k
  (Y 0 0 - Y 1 1) * bMat k 0 0 + Y 0 1 * bMat k 1 0

/-- The coordinate ring of the fibre product. -/
abbrev Coordinates := Ambient k ⧸ Ideal.span {equation k}

/-- The quotient map to the coordinate ring. -/
noncomputable def proj : Ambient k →ₐ[k] Coordinates k := Ideal.Quotient.mkₐ k _

variable {k}

theorem isUnit_det : IsUnit (aMat k).det ∧ IsUnit (bMat k).det := by
  have h : IsUnit (algebraMap _ (Ambient k) (denom k)) :=
    IsLocalization.Away.algebraMap_isUnit _
  have e : algebraMap _ (Ambient k) (denom k) = (aMat k).det * (bMat k).det :=
    (map_mul _ _ _).trans (congr_arg₂ (· * ·) (RingHom.map_det _ _) (RingHom.map_det _ _))
  rwa [e, IsUnit.mul_iff] at h

theorem isTriplePoint : IsTriplePoint ((xMat k).map (proj k)) ((aMat k).map (proj k))
    ((aMat k)⁻¹.map (proj k)) ((bMat k).map (proj k)) ((bMat k)⁻¹.map (proj k)) := by
  obtain ⟨ha, hb⟩ := isUnit_det (k := k)
  have e := congrFun (congrFun (Matrix.nonsing_inv_mul _ ha) 2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [xMat]
  · simp [xMat]
  · simp [xMat]
  · rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ ha, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ ha, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hb, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hb, Matrix.map_one _ (map_zero _) (map_one _)]
  · simp [bMat, bPoly]
  · simp [bMat, bPoly]
  · simp [bMat, bPoly]
  · simp [bMat, bPoly]
  · simp [bMat, bPoly]
  · simp [aMat, aPoly]
  · simp [xMat]
    ring
  · have e0 := e 0
    have e1 := e 1
    have h20 : aMat k 2 0 = 0 := by simp [aMat, aPoly]
    simp only [Matrix.mul_apply, Fin.sum_univ_three, h20, Matrix.one_apply, Fin.reduceEq, if_false,
      mul_zero, add_zero] at e0 e1
    have e0' := congrArg (proj k) e0
    have e1' := congrArg (proj k) e1
    simp only [map_add, map_mul, map_zero] at e0' e1'
    simp [xMat]
    set p : Fin 4 → Coordinates k := fun i => proj k (algebraMap _ _ (MvPolynomial.X (R := k)
      (Sum.inr (Sum.inr i) : Var))) with hp
    linear_combination p 1 * e0' + p 2 * e1'
  · rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply, ← map_mul, ← map_sub, ← map_add]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)

/-- Every point of the fibre product comes from the universal one. -/
theorem exists_hom {A : Type u} [CommRing A] [Algebra k A]
    {X a a' b b' : Matrix (Fin 3) (Fin 3) A} (h : IsTriplePoint X a a' b b') :
    ∃ φ : Coordinates k →ₐ[k] A, ((xMat k).map (proj k)).map φ = X ∧
      ((aMat k).map (proj k)).map φ = a ∧ ((aMat k)⁻¹.map (proj k)).map φ = a' ∧
      ((bMat k).map (proj k)).map φ = b ∧ ((bMat k)⁻¹.map (proj k)).map φ = b' := by
  set w : Fin 3 → A := ![X 0 2, X 1 2, X 2 2 - X 0 0]
  set v : Var → A := Sum.elim (fun p => a p.1 p.2) (Sum.elim
    (fun p => b p.1.castSucc p.2.castSucc)
    ![a' 0 1 * (X 0 0 - X 1 1) - a' 0 0 * X 0 1, a' 0 0 * w 0 + a' 0 1 * w 1 + a' 0 2 * w 2,
      a' 1 0 * w 0 + a' 1 1 * w 1 + a' 1 2 * w 2, X 1 1])
  set g := MvPolynomial.aeval (R := k) v
  have hga : (aPoly k).map g = a := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [aPoly, g, v, h.a20]
  have hgb : (bPoly k).map g = b := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [bPoly, g, v, h.b02, h.b12, h.b20, h.b21, h.b22]
  have hu : IsUnit (g (denom k)) := by
    rw [denom, map_mul, AlgHom.map_det, AlgHom.map_det]
    exact (Matrix.isUnit_det_of_right_inverse (h := hga.symm ▸ h.mul_left)).mul
      (Matrix.isUnit_det_of_right_inverse (h := hgb.symm ▸ h.block_left))
  set L : Ambient k →ₐ[k] A :=
    { toRingHom := IsLocalization.Away.lift (denom k) (g := g.toRingHom) hu
      commutes' := fun r => by
        simp [IsScalarTower.algebraMap_apply k (MvPolynomial Var k) (Ambient k)] }
  have hL : ∀ z, L (algebraMap _ _ z) = g z := fun z =>
    IsLocalization.Away.lift_eq (denom k) (g := g.toRingHom) hu z
  have hLa : (aMat k).map L = a := by
    rw [← hga]; ext i j; simp [aMat, hL]
  have hLb : (bMat k).map L = b := by
    rw [← hgb]; ext i j; simp [bMat, hL]
  have hLi : ∀ {M : Matrix (Fin 3) (Fin 3) (Ambient k)} {m m' : Matrix (Fin 3) (Fin 3) A},
      IsUnit M.det → M.map L = m → m * m' = 1 → M⁻¹.map L = m' := fun {M m m'} hM hm hm' => by
    refine left_inv_eq_right_inv ?_ hm'
    rw [← hm, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ hM,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hLa' := hLi isUnit_det.1 hLa h.mul_left
  have hLb' := hLi isUnit_det.2 hLb h.block_left
  have hLX : (xMat k).map L = X := by
    have c0 := congrFun (congrFun h.mul_right 0) 0
    have r := fun i j => congrFun (congrFun h.mul_left i) j
    simp only [Matrix.mul_apply, Fin.sum_univ_three, h.a20, Matrix.one_apply, if_true, mul_zero,
      add_zero] at c0
    have r00 := r 0 0
    have r01 := r 0 1
    have r02 := r 0 2
    have r10 := r 1 0
    have r11 := r 1 1
    have r12 := r 1 2
    have r20 := r 2 0
    have r21 := r 2 1
    have r22 := r 2 2
    simp only [Matrix.mul_apply, Fin.sum_univ_three, h.a20, Matrix.one_apply, Fin.reduceEq,
      if_false, if_true, zero_mul, zero_add] at r00 r01 r02 r10 r11 r12 r20 r21 r22
    have h2 := h.second
    ext i j
    rw [Matrix.map_apply]
    fin_cases i <;> fin_cases j <;>
      simp [xMat, aMat, hL, g, v, w, aPoly, h.x10, h.x20, h.x21]
    · linear_combination (X 0 0 - X 1 1) * c0 - a' 0 0 * h.first
    · linear_combination X 0 1 * c0 - a' 0 1 * h.first
    · linear_combination X 0 2 * r00 + X 1 2 * r01 + (X 2 2 - X 0 0) * r02 - a 0 2 * h2
    · linear_combination X 0 2 * r10 + X 1 2 * r11 + (X 2 2 - X 0 0) * r12 - a 1 2 * h2
    · linear_combination (X 0 0 - X 1 1) * c0 - a' 0 0 * h.first + X 0 2 * r20 + X 1 2 * r21 +
        (X 2 2 - X 0 0) * r22 - a 2 2 * h2
  have hker : ∀ z ∈ Ideal.span {equation k}, L z = 0 := by
    intro z hz
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    have hY : L (equation k) = 0 := by
      have hY : ((aMat k)⁻¹ * xMat k * aMat k).map L = a' * X * a := by
        rw [Matrix.map_mul, Matrix.map_mul, hLa', hLX, hLa]
      have := h.third
      rw [← hY, ← hLb] at this
      simp only [Matrix.map_apply, ← map_mul, ← map_sub, ← map_add] at this
      exact this
    rw [map_mul, hY, mul_zero]
  refine ⟨Ideal.Quotient.liftₐ _ L hker, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hLX]; ext i j; rfl
  · rw [← hLa]; ext i j; rfl
  · rw [← hLa']; ext i j; rfl
  · rw [← hLb]; ext i j; rfl
  · rw [← hLb']; ext i j; rfl

/-- The variables `a 1 0` and `a 2 1` are nonzerodivisors on the fibre product. -/
theorem eq_zero_of_entry_mul [IsDomain k] (i : Fin 3 × Fin 3) (hi : i = (1, 0) ∨ i = (2, 1))
    {z : Coordinates k} (hz : proj k (aMat k i.1 i.2) * z = 0) : z = 0 := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (Ideal.span {equation k}) z
  rw [← show proj k q = Ideal.Quotient.mkₐ k _ q from rfl, ← map_mul] at hz
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hz' := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hz)
  set o : Var → k := Sum.elim (fun p => if p.1 = p.2 then 1 else 0) (Sum.elim
    (fun p => if p.1 = p.2 then 0 else 1) ![-1, 0, 0, 0])
  set e := MvPolynomial.aeval (R := k) o
  have hea : (aPoly k).map e = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [aPoly, e, o]
  have heb : (bPoly k).map e = !![0, 1, 0; 1, 0, 0; 0, 0, 1] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [bPoly, e, o]
  have hu : IsUnit (e (denom k)) := by
    rw [denom, map_mul, AlgHom.map_det, AlgHom.map_det, show e.mapMatrix (aPoly k) = 1 from hea,
      show e.mapMatrix (bPoly k) = _ from heb]
    simp [Matrix.det_fin_three]
  have hv : MvPolynomial.X (R := k) (Sum.inl i : Var) ∈ RingHom.ker e.toRingHom := by
    rcases hi with rfl | rfl <;> simp [RingHom.mem_ker, e, o]
  have hden : Submonoid.powers (denom k) ≤ nonZeroDivisors (MvPolynomial Var k) :=
    powers_le_nonZeroDivisors_of_noZeroDivisors fun h0 => by simp [h0] at hu
  have : IsDomain (Ambient k) := IsLocalization.isDomain_localization hden
  set ev := IsLocalization.Away.lift (S := Ambient k) (denom k) (g := e.toRingHom) hu
  have hev : ∀ z, ev (algebraMap _ _ z) = e z := fun z =>
    IsLocalization.Away.lift_eq (denom k) (g := e.toRingHom) hu z
  have hentry : aMat k i.1 i.2 = algebraMap _ _ (MvPolynomial.X (R := k) (Sum.inl i : Var)) := by
    rcases hi with rfl | rfl <;> simp [aMat, aPoly]
  rw [hentry] at hz'
  refine dvd_of_dvd_prime_mul ?_ ?_ hz'
  · have hX : Prime (MvPolynomial.X (R := k) (Sum.inl i : Var)) := MvPolynomial.X_prime
    have hne := (Ideal.span_singleton_prime hX.ne_zero).2 hX
    have hdisj : Disjoint (Submonoid.powers (denom k) : Set (MvPolynomial Var k))
        (Ideal.span {MvPolynomial.X (R := k) (Sum.inl i : Var)} : Set _) :=
      Set.disjoint_left.2 fun y hy hy' => by
        obtain ⟨m, rfl⟩ := hy
        have h0 : e (denom k ^ m) = 0 := (Ideal.span_singleton_le_iff_mem _).2 hv hy'
        rw [map_pow] at h0
        exact (hu.pow m).ne_zero h0
    have := IsLocalization.isPrime_of_isPrime_disjoint _ (Ambient k) _ hne hdisj
    rw [Ideal.map_span, Set.image_singleton] at this
    exact (Ideal.span_singleton_prime fun h0 => hX.ne_zero
      (IsLocalization.injective _ hden (by rw [h0, map_zero]))).1 this
  · intro hdvd
    have h0 : ev (equation k) = 0 := by
      obtain ⟨r, hr⟩ := hdvd
      have hX0 : e (MvPolynomial.X (R := k) (Sum.inl i : Var)) = 0 := hv
      rw [hr, map_mul, hev, hX0, zero_mul]
    have hevA : (aMat k).map ev = 1 := by
      rw [← hea]; ext a b; simp [aMat, hev]
    have hevB : (bMat k).map ev = !![0, 1, 0; 1, 0, 0; 0, 0, 1] := by
      rw [← heb]; ext a b; simp [bMat, hev]
    have hevA' : (aMat k)⁻¹.map ev = 1 := by
      refine left_inv_eq_right_inv (a := (aMat k).map ev) ?_ (by rw [hevA, Matrix.one_mul])
      rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ isUnit_det.1,
        Matrix.map_one _ (map_zero _) (map_one _)]
    have hY : ((aMat k)⁻¹ * xMat k * aMat k).map ev = (xMat k).map ev := by
      rw [Matrix.map_mul, Matrix.map_mul, hevA', hevA, Matrix.one_mul, Matrix.mul_one]
    have h00 := congrFun (congrFun hY 0) 0
    have h01 := congrFun (congrFun hY 0) 1
    have h11 := congrFun (congrFun hY 1) 1
    have b00 := congrFun (congrFun hevB 0) 0
    have b10 := congrFun (congrFun hevB 1) 0
    simp only [Matrix.map_apply] at h00 h01 h11 b00 b10
    simp only [equation, map_add, map_sub, map_mul, h00, h01, h11, b00, b10] at h0
    simp [xMat, hev, e, o, aMat, aPoly] at h0

end CubicModel

open CubicModel in
/-- The functions that vanish on the image of the fibre product are stable under the reflection,
which exchanges the two sides of the cubic relation. -/
theorem evalEntries_reflect_eq_zero {k : Type u} [CommRing k] [IsDomain k]
    (s : MvPolynomial Entry k)
    (hs : ∀ (A : Type u) [CommRing A] [Algebra k A] (X a a' b b' : Matrix (Fin 3) (Fin 3) A),
      IsTriplePoint X a a' b b' → evalEntries X (a * b) (b' * a') s = 0)
    {A : Type u} [CommRing A] [Algebra k A] {X a a' b b' : Matrix (Fin 3) (Fin 3) A}
    (h : IsTriplePoint X a a' b b') :
    evalEntries (reflect X) (reflect (b' * a')) (reflect (a * b)) s = 0 := by
  set X₀ := (xMat k).map (proj k) with hX₀
  set a₀ := (aMat k).map (proj k)
  set a₀' := (aMat k)⁻¹.map (proj k)
  set b₀ := (bMat k).map (proj k)
  set b₀' := (bMat k)⁻¹.map (proj k)
  have h₀ : IsTriplePoint X₀ a₀ a₀' b₀ b₀' := CubicModel.isTriplePoint
  suffices key : evalEntries (reflect X₀) (reflect (b₀' * a₀')) (reflect (a₀ * b₀)) s = 0 by
    obtain ⟨φ, hX, ha, ha', hb, hb'⟩ := exists_hom (k := k) h
    have hm : ∀ M : Matrix (Fin 3) (Fin 3) (Coordinates k), (reflect M).map φ = reflect (M.map φ) :=
      fun M => rfl
    have := congrArg φ key
    rw [map_zero, map_evalEntries, hm, hm, hm, Matrix.map_mul, Matrix.map_mul, hX, ha, ha', hb,
      hb'] at this
    exact this
  set u := (b₀' * a₀') 2 0
  have hu : u * a₀.det = a₀ 1 0 * a₀ 2 1 := by
    have e := fun j => congrFun (congrFun h₀.mul_right 2) j
    have r2 := congrFun (congrFun h₀.block_left 2)
    have hb'2 : ∀ j, b₀' 2 j = if j = 2 then 1 else 0 := fun j => by
      have := r2 j
      simp only [Matrix.mul_apply, Fin.sum_univ_three, h₀.b20, h₀.b21, h₀.b22, zero_mul, one_mul,
        zero_add, Matrix.one_apply] at this
      rw [this]
      exact if_congr eq_comm rfl rfl
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    simp only [Matrix.mul_apply, Fin.sum_univ_three, h₀.a20, Matrix.one_apply, Fin.reduceEq,
      if_false, if_true, mul_zero, add_zero] at e0 e1 e2
    simp only [u, Matrix.mul_apply, Fin.sum_univ_three, hb'2, Fin.reduceEq, if_false, if_true,
      zero_mul, one_mul, zero_add, Matrix.det_fin_three, h₀.a20, mul_zero, add_zero, sub_zero]
    linear_combination (a₀ 1 1 * a₀ 2 2 - a₀ 1 2 * a₀ 2 1) * e0 - a₀ 1 0 * a₀ 2 2 * e1
      + a₀ 1 0 * a₀ 2 1 * e2
  have hreg : ∀ z : Coordinates k, u * z = 0 → z = 0 := fun z hz =>
    eq_zero_of_entry_mul (2, 1) (.inr rfl) (eq_zero_of_entry_mul (1, 0) (.inl rfl) (by
      show a₀ 1 0 * (a₀ 2 1 * z) = 0
      linear_combination a₀.det * hz - z * hu))
  set B := Localization.Away u
  set ι : Coordinates k →ₐ[k] B := IsScalarTower.toAlgHom k (Coordinates k) B
  have hι : Function.Injective ι := IsLocalization.injective B (M := Submonoid.powers u) (by
    rintro _ ⟨m, rfl⟩
    exact pow_mem (mem_nonZeroDivisors_iff.2 ⟨hreg, fun z hz => hreg z (by rwa [mul_comm])⟩) m)
  apply hι
  rw [map_zero, map_evalEntries]
  set c := (reflect (b₀' * a₀')).map ι
  set c' := (reflect (a₀ * b₀)).map ι
  have hcc : a₀ * b₀ * (b₀' * a₀') = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc b₀, h₀.block_left, Matrix.one_mul, h₀.mul_left]
  have hcc' : b₀' * a₀' * (a₀ * b₀) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc a₀', h₀.mul_right, Matrix.one_mul, h₀.block_right]
  have hc : c * c' = 1 := by
    rw [← Matrix.map_mul, ← reflect_mul, hcc, reflect_one, Matrix.map_one _ (map_zero _) (map_one _)]
  have hc' : c' * c = 1 := by
    rw [← Matrix.map_mul, ← reflect_mul, hcc', reflect_one,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hk : IsReversed ((reflect X₀).map ι) (c' * (reflect X₀).map ι * c) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← reflect_mul, ← reflect_mul, ← Matrix.mul_assoc]
    exact h₀.isReversed.reflect.map ι
  obtain ⟨a₁, a₁', b₁, b₁', h₁, e₁, e₁'⟩ := exists_isTriplePoint
    (by simp [reflect, h₀.x21]) (by simp [reflect, h₀.x20])
    (by simp [reflect, h₀.x10]) hc hc' (IsLocalization.Away.algebraMap_isUnit u) hk
  rw [← e₁, ← e₁']
  exact hs B _ a₁ a₁' b₁ b₁' h₁

end OblomkovRozansky
