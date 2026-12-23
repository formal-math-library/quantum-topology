import Canon.Lemmas.Semisimple.Faithful
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.SimpleModule.IsAlgClosed

/-!
# Deformation of semisimple algebras

Let `𝒜` be an algebra with a finite basis over a commutative ring `R` of parameters. A fibre of
`𝒜` at a point `φ : R → F` with values in a field is an `F`-algebra `A` with a ring homomorphism
`ψ : 𝒜 → A` that is semilinear over `φ` and carries the basis of `𝒜` to a basis of `A`
(`RegularTrace.IsFibre`).

## Main results

* `RegularTrace.isSemisimpleRing_of_det_gram_ne_zero`, `RegularTrace.det_gram_ne_zero`: over a
  field of characteristic zero a finite-dimensional algebra is semisimple exactly when the trace
  form `(x, y) ↦ tr (L_{x y})` of its regular representation is nondegenerate.
* `RegularTrace.casimir_mem_center`, `RegularTrace.casimir_of_mem_center`: when the trace form is
  nondegenerate, the Casimir map `x ↦ ∑ i, e i * x * e i^*` is a projection onto the centre.
* `RegularTrace.exists_forall_isSemisimpleRing_and_finrank_center`: if one fibre `A₀` is
  semisimple, over a field of characteristic zero, there is a function `f` on the parameters that
  does not vanish at the point of `A₀` such that every fibre at a point where `f` does not vanish
  is semisimple and has a centre of the same dimension as that of `A₀`. The function is the
  product of the discriminant of the trace form, of a determinant that keeps the images of a basis
  of the centre of `A₀` under the Casimir map independent (so the centre does not shrink), and of a
  determinant that keeps a complement of the centre of `A₀` away from the centre (so it does not
  grow).
* `SimpleCount.exists_simple_family`, `SimpleCount.card_eq_finrank_center`: over an algebraically
  closed field, the simple modules of a finite-dimensional semisimple algebra are counted by the
  dimension of its centre (from the Wedderburn–Artin theorem).
-/

open Module Matrix

namespace RegularTrace

section Ring

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι R A)

/-- The trace of left multiplication by `x`, computed in the basis `b`, as a linear form. -/
noncomputable def tr : A →ₗ[R] R :=
  (Matrix.traceLinearMap ι R R).comp (Algebra.leftMulMatrix b).toLinearMap

theorem tr_apply (x : A) : tr b x = Matrix.trace (Algebra.leftMulMatrix b x) := rfl

theorem tr_smul (r : R) (x : A) : tr b (r • x) = r * tr b x := by
  rw [map_smul, smul_eq_mul]

theorem tr_mul_comm (x y : A) : tr b (x * y) = tr b (y * x) := by
  simp only [tr_apply, map_mul]
  exact Matrix.trace_mul_comm _ _

theorem tr_eq_sum_repr (x : A) : tr b x = ∑ i, b.repr (x * b i) i := by
  simp [tr_apply, Matrix.trace, Algebra.leftMulMatrix_eq_repr_mul]

/-- The Gram matrix of the trace form in the basis `b`. -/
noncomputable def gram : Matrix ι ι R := Matrix.of fun i j => tr b (b i * b j)

theorem gram_apply (i j : ι) : gram b i j = tr b (b i * b j) := rfl

/-- The trace of `x * b j` in terms of the coordinates of `x` and the Gram matrix. -/
theorem tr_mul_basis (x : A) (j : ι) : tr b (x * b j) = ∑ i, b.repr x i * gram b i j := by
  conv_lhs => rw [← b.sum_repr x]
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, tr_smul, gram_apply]

/-- An element whose products with all elements have trace zero is zero, when the Gram
determinant is not a zero divisor. -/
theorem eq_zero_of_tr_mul_eq_zero [NoZeroDivisors R] (h : (gram b).det ≠ 0) {x : A}
    (hx : ∀ j, tr b (x * b j) = 0) : x = 0 := by
  have h1 : (b.repr x : ι → R) ᵥ* gram b = 0 := by
    funext j
    rw [Matrix.vecMul, dotProduct, Pi.zero_apply, ← hx j, tr_mul_basis]
  have h2 := Matrix.eq_zero_of_vecMul_eq_zero h h1
  apply b.repr.injective
  ext i
  simpa using congrFun h2 i

end Ring

section Field

variable {F : Type*} [Field F] {A : Type*} [Ring A] [Algebra F A]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Basis ι F A)

theorem tr_eq_zero_of_isNilpotent {x : A} (hx : IsNilpotent x) : tr e x = 0 := by
  have h : IsNilpotent (Algebra.leftMulMatrix e x) := hx.map (Algebra.leftMulMatrix e)
  rw [tr_apply]
  exact (Matrix.isNilpotent_trace_of_isNilpotent h).eq_zero

/-- A finite-dimensional algebra with nondegenerate trace form is semisimple. -/
theorem isSemisimpleRing_of_det_gram_ne_zero (h : (gram e).det ≠ 0) : IsSemisimpleRing A := by
  have : Module.Finite F A := Module.Finite.of_basis e
  have : IsArtinianRing A := IsArtinianRing.of_finite F A
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson]
  refine le_bot_iff.mp fun x hx => ?_
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
  have hnil : ∀ y ∈ Ring.jacobson A, IsNilpotent y := by
    intro y hy
    refine ⟨n, ?_⟩
    have h1 : y ^ n ∈ (Ring.jacobson A) ^ n := Ideal.pow_mem_pow hy n
    rw [← Ideal.jacobson_bot, hn] at h1
    simpa using h1
  rw [Submodule.mem_bot]
  refine eq_zero_of_tr_mul_eq_zero e h fun j => tr_eq_zero_of_isNilpotent e (hnil _ ?_)
  exact Ideal.mul_mem_right _ _ hx


theorem tr_eq_linearMap_trace (x : A) : tr e x = LinearMap.trace F A (Algebra.lmul F A x) := by
  rw [tr_apply, Algebra.leftMulMatrix_apply, LinearMap.trace_eq_matrix_trace F e]

/-- The trace form of a finite-dimensional semisimple algebra over a field of characteristic zero
is nondegenerate. -/
theorem det_gram_ne_zero [CharZero F] [IsSemisimpleRing A] : (gram e).det ≠ 0 := by
  have : Module.Finite F A := Module.Finite.of_basis e
  intro h0
  obtain ⟨c, hc, hc0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  set x : A := ∑ i, c i • e i with hx
  have hrepr : ∀ i, e.repr x i = c i := fun i => by
    rw [hx, e.repr_sum_self]
  have hx0 : x ≠ 0 := by
    intro h
    apply hc
    funext i
    rw [← hrepr i, h]
    simp
  have htr : ∀ y, tr e (x * y) = 0 := by
    intro y
    conv_lhs => rw [← e.sum_repr y]
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [mul_smul_comm, tr_smul, tr_mul_basis]
    have h1 := congrFun hc0 j
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at h1
    simp only [hrepr, h1, mul_zero]
  let I : Submodule A A :=
    { carrier := {w | ∀ y, tr e (w * y) = 0}
      add_mem' := fun {a b} ha hb y => by
        have ha' := ha y
        have hb' := hb y
        rw [add_mul, map_add, ha', hb', add_zero]
      zero_mem' := fun y => by rw [zero_mul, map_zero]
      smul_mem' := fun a w hw y => by
        rw [smul_eq_mul, mul_assoc, tr_mul_comm, mul_assoc]
        exact hw (y * a) }
  obtain ⟨L, hL⟩ := exists_isCompl I
  have h1 : (1 : A) ∈ I ⊔ L := by rw [hL.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h1
  have key : ∀ w ∈ I, w = w * u := by
    intro w hw
    have h2 : w * v ∈ I ⊓ L := by
      refine ⟨?_, L.smul_mem w hv⟩
      have h3 : w * v = w - w * u := by
        rw [eq_sub_iff_add_eq, ← mul_add, add_comm, huv, mul_one]
      rw [h3]
      exact I.sub_mem hw (I.smul_mem w hu)
    rw [hL.inf_eq_bot, Submodule.mem_bot] at h2
    calc w = w * (u + v) := by rw [huv, mul_one]
      _ = w * u := by rw [mul_add, h2, add_zero]
  have hidem : IsIdempotentElem (Algebra.lmul F A u) := by
    rw [IsIdempotentElem, ← map_mul, ← key u hu]
  have htru : LinearMap.trace F A (Algebra.lmul F A u) = 0 := by
    rw [← tr_eq_linearMap_trace e]
    simpa using hu 1
  have hu0 : u = 0 := by
    have h4 := (LinearMap.IsIdempotentElem.trace_eq_zero_iff hidem).mp htru
    have h5 := congrArg (fun f : A →ₗ[F] A => f 1) h4
    simpa using h5
  apply hx0
  rw [key x htr, hu0, mul_zero]

omit [DecidableEq ι] in
/-- An element is central as soon as it commutes with the members of a basis. -/
theorem mem_center_of_commute_basis {z : A} (hz : ∀ j, z * e j = e j * z) :
    z ∈ Subalgebra.center F A := by
  rw [Subalgebra.mem_center_iff]
  intro y
  rw [← e.sum_repr y, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, hz]

/-- The dual of the basis `e` for the trace form. -/
noncomputable def dual (j : ι) : A := ∑ i, (gram e)⁻¹ i j • e i

/-- The Casimir map `x ↦ ∑ i, e i * x * dual e i` of the trace form. -/
noncomputable def casimir (x : A) : A := ∑ i, e i * x * dual e i

variable {e}

theorem tr_mul_dual (h : (gram e).det ≠ 0) (x : A) (k : ι) : tr e (x * dual e k) = e.repr x k := by
  have hinv : gram e * (gram e)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (Ne.isUnit h)
  rw [dual, Finset.mul_sum, map_sum]
  have h1 : ∀ i, tr e (x * (gram e)⁻¹ i k • e i) =
      ∑ j, e.repr x j * (gram e j i * (gram e)⁻¹ i k) := by
    intro i
    rw [mul_smul_comm, tr_smul, tr_mul_basis, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ j, ∑ i, e.repr x j * (gram e j i * (gram e)⁻¹ i k) =
      e.repr x j * (1 : Matrix ι ι F) j k := by
    intro j
    rw [← Finset.mul_sum, ← hinv, Matrix.mul_apply]
  simp only [h2, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

/-- Expansion in the basis with the dual basis. -/
theorem sum_tr_mul_dual_smul (h : (gram e).det ≠ 0) (x : A) :
    ∑ k, tr e (x * dual e k) • e k = x := by
  simp only [tr_mul_dual h]
  exact e.sum_repr x

/-- Expansion in the dual basis. -/
theorem sum_tr_mul_smul_dual (h : (gram e).det ≠ 0) (x : A) :
    ∑ k, tr e (e k * x) • dual e k = x := by
  have hinv : (gram e)⁻¹ * gram e = 1 := Matrix.nonsing_inv_mul _ (Ne.isUnit h)
  have hb : ∀ m, ∑ k, tr e (e k * e m) • dual e k = e m := by
    intro m
    simp only [dual, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have h2 : ∀ i, ∑ k, (tr e (e k * e m) * (gram e)⁻¹ i k) • e i =
        ((1 : Matrix ι ι F) i m) • e i := by
      intro i
      rw [← Finset.sum_smul, ← hinv, Matrix.mul_apply]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [gram_apply, mul_comm]
    simp only [h2, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have h3 : ∀ k, tr e (e k * x) = ∑ m, e.repr x m * tr e (e k * e m) := by
    intro k
    conv_lhs => rw [← e.sum_repr x]
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_smul_comm, tr_smul]
  calc ∑ k, tr e (e k * x) • dual e k
      = ∑ k, ∑ m, (e.repr x m * tr e (e k * e m)) • dual e k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [h3 k, Finset.sum_smul]
    _ = ∑ m, e.repr x m • ∑ k, tr e (e k * e m) • dual e k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_smul]
    _ = x := by
        simp only [hb]
        exact e.sum_repr x

/-- The values of the Casimir map are central. -/
theorem casimir_mem_center (h : (gram e).det ≠ 0) (x : A) :
    casimir e x ∈ Subalgebra.center F A := by
  rw [Subalgebra.mem_center_iff]
  intro a
  have h1 : a * casimir e x = ∑ i, ∑ k, tr e (a * e i * dual e k) • (e k * x * dual e i) := by
    rw [casimir, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← mul_assoc, ← mul_assoc, ← sum_tr_mul_dual_smul h (a * e i)]
    simp only [Finset.sum_mul, smul_mul_assoc]
  have h2 : casimir e x * a = ∑ k, ∑ i, tr e (e i * (dual e k * a)) • (e k * x * dual e i) := by
    rw [casimir, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_lhs => rw [mul_assoc, ← sum_tr_mul_smul_dual h (dual e k * a)]
    simp only [Finset.mul_sum, mul_smul_comm]
  rw [h1, h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [mul_assoc a, tr_mul_comm, mul_assoc]

/-- The Casimir element `∑ i, e i * dual e i` is one. -/
theorem sum_mul_dual (h : (gram e).det ≠ 0) : ∑ i, e i * dual e i = 1 := by
  have h1 : ∀ j, tr e ((∑ i, e i * dual e i - 1) * e j) = 0 := by
    intro j
    rw [sub_mul, one_mul, Finset.sum_mul, map_sub, sub_eq_zero, map_sum, tr_eq_sum_repr e (e j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← tr_mul_dual h, tr_mul_comm, ← mul_assoc]
  exact sub_eq_zero.mp (eq_zero_of_tr_mul_eq_zero e h h1)

/-- The Casimir map fixes the centre. -/
theorem casimir_of_mem_center (h : (gram e).det ≠ 0) {z : A} (hz : z ∈ Subalgebra.center F A) :
    casimir e z = z := by
  rw [Subalgebra.mem_center_iff] at hz
  have h1 : ∀ i, e i * z * dual e i = z * (e i * dual e i) := fun i => by
    rw [hz (e i), mul_assoc]
  rw [casimir]
  simp only [h1]
  rw [← Finset.mul_sum, sum_mul_dual h, mul_one]

end Field

section Fibre

variable {R : Type*} [CommRing R] {𝒜 : Type*} [Ring 𝒜] [Algebra R 𝒜]
  {F : Type*} [Field F] {A : Type*} [Ring A] [Algebra F A]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Casimir map multiplied by the Gram determinant: it is defined over any ring. -/
noncomputable def adjCasimir (b : Basis ι R 𝒜) (x : 𝒜) : 𝒜 :=
  ∑ i, ∑ j, (gram b).adjugate j i • (b i * x * b j)

theorem adjCasimir_eq (e : Basis ι F A) (h : (gram e).det ≠ 0) (x : A) :
    adjCasimir e x = (gram e).det • casimir e x := by
  have hadj : (gram e).adjugate = (gram e).det • (gram e)⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ (Ne.isUnit h), one_smul]
  rw [adjCasimir, casimir, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dual, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, smul_smul, hadj, Matrix.smul_apply, smul_eq_mul]

/-- The ring homomorphism `ψ` exhibits the algebra `A` over the field `F`, with its basis `e`, as
the fibre at the point `φ` of the algebra `𝒜` over the ring `R` of parameters, with its basis
`b`. -/
structure IsFibre (b : Basis ι R 𝒜) (φ : R →+* F) (ψ : 𝒜 →+* A) (e : Basis ι F A) : Prop where
  map_smul : ∀ (r : R) (x : 𝒜), ψ (r • x) = φ r • ψ x
  map_basis : ∀ i, ψ (b i) = e i

namespace IsFibre

variable {b : Basis ι R 𝒜} {φ : R →+* F} {ψ : 𝒜 →+* A} {e : Basis ι F A}

omit [DecidableEq ι] in
theorem map_sum_smul (h : IsFibre b φ ψ e) (c : ι → R) :
    ψ (∑ i, c i • b i) = ∑ i, φ (c i) • e i := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.map_smul, h.map_basis]

omit [DecidableEq ι] in
theorem repr_map (h : IsFibre b φ ψ e) (x : 𝒜) (i : ι) : e.repr (ψ x) i = φ (b.repr x i) := by
  conv_lhs => rw [← b.sum_repr x, h.map_sum_smul, e.repr_sum_self]

theorem leftMulMatrix_map (h : IsFibre b φ ψ e) (x : 𝒜) :
    Algebra.leftMulMatrix e (ψ x) = (Algebra.leftMulMatrix b x).map φ := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul,
    ← h.map_basis, ← map_mul, h.repr_map]

theorem tr_map (h : IsFibre b φ ψ e) (x : 𝒜) : tr e (ψ x) = φ (tr b x) := by
  rw [tr_apply, tr_apply, h.leftMulMatrix_map, Matrix.trace, Matrix.trace, map_sum]
  rfl

theorem gram_map (h : IsFibre b φ ψ e) : gram e = (gram b).map φ := by
  ext i j
  rw [gram_apply, Matrix.map_apply, gram_apply, ← h.map_basis, ← h.map_basis, ← map_mul, h.tr_map]

theorem det_gram (h : IsFibre b φ ψ e) : (gram e).det = φ (gram b).det := by
  rw [h.gram_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]

theorem map_adjCasimir (h : IsFibre b φ ψ e) (x : 𝒜) :
    ψ (adjCasimir b x) = adjCasimir e (ψ x) := by
  have hadj : (gram e).adjugate = (gram b).adjugate.map φ := by
    rw [h.gram_map, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate, RingHom.mapMatrix_apply]
  rw [adjCasimir, adjCasimir, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h.map_smul, map_mul, map_mul, h.map_basis, h.map_basis, hadj, Matrix.map_apply]

omit [DecidableEq ι] in
/-- Coordinates of a combination of images, as a product of the matrix of coordinates with the
vector of coefficients. -/
theorem mulVec_map_repr (h : IsFibre b φ ψ e) {κ : Type*} [Fintype κ] (v : κ → 𝒜) (a : κ → F) :
    ((Matrix.of fun i k => b.repr (v k) i).map φ) *ᵥ a =
      fun i => e.repr (∑ k, a k • ψ (v k)) i := by
  funext i
  have h1 : e.repr (∑ k, a k • ψ (v k)) i = ∑ k, a k * φ (b.repr (v k) i) := by
    rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [_root_.map_smul, Finsupp.smul_apply, h.repr_map, smul_eq_mul]
  rw [h1, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.map_apply, Matrix.of_apply, mul_comm]

end IsFibre

end Fibre

/-- Linear independence of the columns of a matrix of functions on the parameters is an open
condition: if the columns are independent at the point `φ₀`, there is a function `p` that does
not vanish at `φ₀` such that they are independent wherever `p` does not vanish. -/
theorem exists_forall_mulVec_eq_zero_imp {F R : Type*} [Field F] [CommRing R] [Algebra F R]
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (M : Matrix m n R)
    (φ₀ : R →ₐ[F] F) (h₀ : ∀ v : n → F, (M.map φ₀) *ᵥ v = 0 → v = 0) :
    ∃ p : R, φ₀ p ≠ 0 ∧ ∀ φ : R →ₐ[F] F, φ p ≠ 0 → ∀ v : n → F, (M.map φ) *ᵥ v = 0 → v = 0 := by
  have hker : LinearMap.ker (M.map φ₀).mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    exact fun v hv => h₀ v hv
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  set L : Matrix n m F := LinearMap.toMatrix' g with hL
  have hLM : L * M.map φ₀ = 1 := by
    have h1 : LinearMap.toMatrix' (g ∘ₗ (M.map φ₀).mulVecLin) = 1 := by
      rw [hg, LinearMap.toMatrix'_id]
    rwa [LinearMap.toMatrix'_comp, ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin'] at h1
  have hmap : ∀ φ : R →ₐ[F] F, φ (L.map (algebraMap F R) * M).det = (L * M.map φ).det := by
    intro φ
    rw [AlgHom.map_det φ, AlgHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_map]
    congr 2
    ext i j
    simp
  refine ⟨(L.map (algebraMap F R) * M).det, ?_, fun φ hφ v hv => ?_⟩
  · rw [hmap, hLM, Matrix.det_one]
    exact one_ne_zero
  · rw [hmap] at hφ
    refine Matrix.eq_zero_of_mulVec_eq_zero hφ ?_
    rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

section Main

universe u

variable {F : Type*} [Field F] {R : Type*} [CommRing R] [Algebra F R]
  {𝒜 : Type*} [Ring 𝒜] [Algebra R 𝒜] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A₀ : Type*} [Ring A₀] [Algebra F A₀]

/-- The element of `𝒜` whose coordinates in the basis `b` are constant functions on the
parameters: the coordinates of `z` in the basis `e₀`. -/
noncomputable def const (b : Basis ι R 𝒜) (e₀ : Basis ι F A₀) (z : A₀) : 𝒜 :=
  ∑ i, algebraMap F R (e₀.repr z i) • b i

omit [DecidableEq ι] in
theorem IsFibre.map_const {A : Type*} [Ring A] [Algebra F A] {b : Basis ι R 𝒜} {φ : R →ₐ[F] F}
    {ψ : 𝒜 →+* A} {e : Basis ι F A} (h : IsFibre b (φ : R →+* F) ψ e) (e₀ : Basis ι F A₀)
    (z : A₀) : ψ (const b e₀ z) = ∑ i, e₀.repr z i • e i := by
  rw [const, h.map_sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RingHom.coe_coe, AlgHom.commutes, Algebra.algebraMap_self_apply]

omit [Algebra F R] [DecidableEq ι] in
theorem IsFibre.sum_map_repr_mul {A : Type*} [Ring A] [Algebra F A] {b : Basis ι R 𝒜}
    {φ : R →+* F} {ψ : 𝒜 →+* A} {e : Basis ι F A} (h : IsFibre b φ ψ e) {κ : Type*} [Fintype κ]
    (v : κ → 𝒜) (a : κ → F) (i : ι) :
    ∑ k, φ (b.repr (v k) i) * a k = e.repr (∑ k, a k • ψ (v k)) i := by
  rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [_root_.map_smul, Finsupp.smul_apply, h.repr_map, smul_eq_mul, mul_comm]

/-- The matrix of the coordinates of the commutators of the elements `w k` with the members of
the basis `b`. -/
noncomputable def commMatrix (b : Basis ι R 𝒜) {κ : Type*} (w : κ → 𝒜) : Matrix (ι × ι) κ R :=
  Matrix.of fun ji k => b.repr (w k * b ji.1 - b ji.1 * w k) ji.2

omit [Algebra F R] [DecidableEq ι] in
theorem IsFibre.commMatrix_mulVec {A : Type*} [Ring A] [Algebra F A] {b : Basis ι R 𝒜}
    {φ : R →+* F} {ψ : 𝒜 →+* A} {e : Basis ι F A} (h : IsFibre b φ ψ e) {κ : Type*} [Fintype κ]
    (w : κ → 𝒜) (a : κ → F) (ji : ι × ι) :
    (((commMatrix b w).map φ) *ᵥ a) ji =
      e.repr ((∑ k, a k • ψ (w k)) * e ji.1 - e ji.1 * ∑ k, a k • ψ (w k)) ji.2 := by
  rw [Matrix.mulVec, dotProduct]
  simp only [Matrix.map_apply, commMatrix, Matrix.of_apply]
  refine (h.sum_map_repr_mul (fun k => w k * b ji.1 - b ji.1 * w k) a ji.2).trans ?_
  congr 2
  have h2 : ∀ k, a k • ψ (w k * b ji.1 - b ji.1 * w k) =
      (a k • ψ (w k)) * e ji.1 - e ji.1 * (a k • ψ (w k)) := by
    intro k
    rw [map_sub, map_mul, map_mul, h.map_basis, smul_sub, smul_mul_assoc, mul_smul_comm]
  simp only [h2]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

omit [Algebra F R] [DecidableEq ι] in
/-- A combination of the images of the elements `w k` is central exactly when its coefficients
are killed by the matrix of commutators. -/
theorem IsFibre.commMatrix_mulVec_eq_zero_iff {A : Type*} [Ring A] [Algebra F A]
    {b : Basis ι R 𝒜} {φ : R →+* F} {ψ : 𝒜 →+* A} {e : Basis ι F A} (h : IsFibre b φ ψ e)
    {κ : Type*} [Fintype κ] (w : κ → 𝒜) (a : κ → F) :
    ((commMatrix b w).map φ) *ᵥ a = 0 ↔ ∑ k, a k • ψ (w k) ∈ Subalgebra.center F A := by
  constructor
  · intro h0
    refine mem_center_of_commute_basis e fun j => ?_
    rw [← sub_eq_zero]
    apply e.repr.injective
    ext i
    rw [← h.commMatrix_mulVec w a (j, i), h0]
    simp
  · intro hz
    rw [Subalgebra.mem_center_iff] at hz
    funext ji
    rw [h.commMatrix_mulVec, hz (e ji.1), sub_self]
    simp

/-- **Deformation of semisimplicity.** Let `𝒜` be an algebra over a ring `R` of parameters with a
finite basis `b`, and let the fibre `A₀` of `𝒜` at the point `φ₀` be a semisimple algebra over a
field `F` of characteristic zero. Then there is a function `f` of the parameters that does not
vanish at `φ₀` such that every fibre `A` at a point where `f` does not vanish is semisimple and
its centre has the dimension of the centre of `A₀`. -/
theorem exists_forall_isSemisimpleRing_and_finrank_center [CharZero F]
    (b : Basis ι R 𝒜) (φ₀ : R →ₐ[F] F) (ψ₀ : 𝒜 →+* A₀) (e₀ : Basis ι F A₀)
    (h₀ : IsFibre b (φ₀ : R →+* F) ψ₀ e₀) [IsSemisimpleRing A₀] :
    ∃ f : R, φ₀ f ≠ 0 ∧ ∀ φ : R →ₐ[F] F, φ f ≠ 0 →
      ∀ (A : Type u) [Ring A] [Algebra F A] (ψ : 𝒜 →+* A) (e : Basis ι F A),
        IsFibre b (φ : R →+* F) ψ e →
          IsSemisimpleRing A ∧
            finrank F (Subalgebra.center F A) = finrank F (Subalgebra.center F A₀) := by
  classical
  have hfin₀ : Module.Finite F A₀ := Module.Finite.of_basis e₀
  have hg₀ : (gram e₀).det ≠ 0 := det_gram_ne_zero e₀
  -- the lower bound: images of a basis of the centre under the Casimir map
  set N := finrank F (Subalgebra.center F A₀) with hN
  let zb : Basis (Fin N) F (Subalgebra.center F A₀) := Module.finBasis F _
  let v : Fin N → 𝒜 := fun k => adjCasimir b (const b e₀ (zb k : A₀))
  have hv₀ : ∀ k, ψ₀ (v k) = (gram e₀).det • (zb k : A₀) := by
    intro k
    rw [h₀.map_adjCasimir, h₀.map_const, e₀.sum_repr, adjCasimir_eq e₀ hg₀,
      casimir_of_mem_center hg₀ (zb k).2]
  obtain ⟨p₁, hp₁, hp₁'⟩ := exists_forall_mulVec_eq_zero_imp
    (Matrix.of fun i k => b.repr (v k) i) φ₀ (by
      intro a ha
      have ha' : ((Matrix.of fun i k => b.repr (v k) i).map (φ₀ : R →+* F)) *ᵥ a = 0 := ha
      rw [h₀.mulVec_map_repr] at ha'
      have h1 : ∑ k, a k • ψ₀ (v k) = 0 := by
        apply e₀.repr.injective
        ext i
        simpa using congrFun ha' i
      simp only [hv₀, smul_comm _ (gram e₀).det, ← Finset.smul_sum] at h1
      have h2 : ∑ k, a k • (zb k : A₀) = 0 := (smul_eq_zero.mp h1).resolve_left hg₀
      have h3 : ∑ k, a k • zb k = 0 := by
        apply Subtype.ext
        simpa using h2
      funext k
      exact Fintype.linearIndependent_iff.mp zb.linearIndependent a h3 k)
  -- the upper bound: a complement of the centre meets the centre trivially
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Subalgebra.toSubmodule (Subalgebra.center F A₀))
  set r := finrank F W with hr
  let wb : Basis (Fin r) F W := Module.finBasis F W
  let w : Fin r → 𝒜 := fun k => const b e₀ (wb k : A₀)
  have hw₀ : ∀ k, ψ₀ (w k) = (wb k : A₀) := fun k => by
    rw [h₀.map_const, e₀.sum_repr]
  have hrank : N + r = Fintype.card ι := by
    rw [hN, hr, ← Module.finrank_eq_card_basis e₀]
    exact Submodule.finrank_add_eq_of_isCompl hW
  obtain ⟨p₂, hp₂, hp₂'⟩ := exists_forall_mulVec_eq_zero_imp (commMatrix b w) φ₀ (by
    intro a ha
    have ha' : ((commMatrix b w).map (φ₀ : R →+* F)) *ᵥ a = 0 := ha
    rw [h₀.commMatrix_mulVec_eq_zero_iff] at ha'
    simp only [hw₀] at ha'
    have h1 : ∑ k, a k • (wb k : A₀) ∈ W :=
      Submodule.sum_mem _ fun k _ => W.smul_mem _ (wb k).2
    have h2 : ∑ k, a k • (wb k : A₀) = 0 := by
      have h3 : ∑ k, a k • (wb k : A₀) ∈ Subalgebra.toSubmodule (Subalgebra.center F A₀) ⊓ W :=
        ⟨ha', h1⟩
      rwa [hW.inf_eq_bot, Submodule.mem_bot] at h3
    have h4 : ∑ k, a k • wb k = 0 := by
      apply Subtype.ext
      simpa using h2
    funext k
    exact Fintype.linearIndependent_iff.mp wb.linearIndependent a h4 k)
  refine ⟨(gram b).det * p₁ * p₂, ?_, ?_⟩
  · rw [map_mul, map_mul]
    refine mul_ne_zero (mul_ne_zero ?_ hp₁) hp₂
    have := h₀.det_gram
    rw [RingHom.coe_coe] at this
    rwa [← this]
  intro φ hφ A _ _ ψ e h
  rw [map_mul, map_mul] at hφ
  have hφ₂ : φ p₂ ≠ 0 := right_ne_zero_of_mul hφ
  have hφ₁ : φ p₁ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hφ)
  have hg : (gram e).det ≠ 0 := by
    have := h.det_gram
    rw [RingHom.coe_coe] at this
    rw [this]
    exact left_ne_zero_of_mul (left_ne_zero_of_mul hφ)
  have hfin : Module.Finite F A := Module.Finite.of_basis e
  refine ⟨isSemisimpleRing_of_det_gram_ne_zero e hg, le_antisymm ?_ ?_⟩
  · -- upper bound: the images of the `w k` span a subspace that meets the centre trivially
    have hy : ∀ a : Fin r → F, ∑ k, a k • ψ (w k) ∈ Subalgebra.center F A → a = 0 :=
      fun a hz => hp₂' φ hφ₂ a ((h.commMatrix_mulVec_eq_zero_iff w a).mpr hz)
    have li : LinearIndependent F fun k => ψ (w k) :=
      Fintype.linearIndependent_iff.mpr fun a ha k =>
        congrFun (hy a (by rw [ha]; exact zero_mem _)) k
    have hS : finrank F (Submodule.span F (Set.range fun k => ψ (w k))) = r := by
      rw [finrank_span_eq_card li, Fintype.card_fin]
    have hdisj : Disjoint (Submodule.span F (Set.range fun k => ψ (w k)))
        (Subalgebra.toSubmodule (Subalgebra.center F A)) := by
      rw [Submodule.disjoint_def]
      intro x hx hz
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hx
      rw [hy a hz]
      simp
    have h1 := Submodule.finrank_add_finrank_le_of_disjoint hdisj
    rw [hS, Module.finrank_eq_card_basis e, ← hrank] at h1
    have h2 : finrank F (Subalgebra.toSubmodule (Subalgebra.center F A)) =
        finrank F (Subalgebra.center F A) := rfl
    omega
  · -- lower bound: the images of the `v k` are independent central elements
    have hmem : ∀ k, ψ (v k) ∈ Subalgebra.center F A := by
      intro k
      rw [h.map_adjCasimir, adjCasimir_eq e hg]
      exact Subalgebra.smul_mem _ (casimir_mem_center hg _) _
    have li : LinearIndependent F fun k => (⟨ψ (v k), hmem k⟩ : Subalgebra.center F A) := by
      refine Fintype.linearIndependent_iff.mpr fun a ha k => ?_
      have h1 : ∑ k, a k • ψ (v k) = 0 := by
        have := congrArg Subtype.val ha
        simpa using this
      have h2 : ((Matrix.of fun i k => b.repr (v k) i).map (φ : R →+* F)) *ᵥ a = 0 := by
        rw [h.mulVec_map_repr, h1]
        funext i
        simp
      exact congrFun (hp₁' φ hφ₁ a h2) k
    have h3 := li.fintype_card_le_finrank
    rwa [Fintype.card_fin] at h3

end Main

end RegularTrace

namespace SimpleCount

universe u v w

variable {F : Type u} [Field F] {A : Type w} [Ring A] [Algebra F A] {n : ℕ} {d : Fin n → ℕ}

/-- The `i`-th standard module of an algebra identified with a product of matrix algebras: the
column vectors, on which the algebra acts through its `i`-th factor. -/
def StdModule (_e : A ≃ₐ[F] Π i : Fin n, Matrix (Fin (d i)) (Fin (d i)) F) (i : Fin n) : Type u :=
  Fin (d i) → F

variable (e : A ≃ₐ[F] Π i : Fin n, Matrix (Fin (d i)) (Fin (d i)) F)

instance (i : Fin n) : AddCommGroup (StdModule e i) :=
  inferInstanceAs (AddCommGroup (Fin (d i) → F))

instance (i : Fin n) : Module A (StdModule e i) :=
  Module.compHom (Fin (d i) → F)
    ((Pi.evalRingHom (fun i : Fin n => Matrix (Fin (d i)) (Fin (d i)) F) i).comp
      (e : A →+* Π i : Fin n, Matrix (Fin (d i)) (Fin (d i)) F))

theorem smul_def (i : Fin n) (a : A) (v : StdModule e i) :
    a • v = (e a i) *ᵥ (show Fin (d i) → F from v) := rfl

/-- The standard modules are simple. -/
theorem isSimpleModule_stdModule (i : Fin n) [NeZero (d i)] : IsSimpleModule A (StdModule e i) := by
  have : Nontrivial (StdModule e i) := by
    have : Nonempty (Fin (d i)) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne (d i))⟩⟩
    exact inferInstanceAs (Nontrivial (Fin (d i) → F))
  refine isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨this, fun v hv w => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, (show Fin (d i) → F from v) j ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    exact hv (funext hcon)
  let m : Matrix (Fin (d i)) (Fin (d i)) F :=
    Matrix.of fun r c =>
      if c = j then (show Fin (d i) → F from w) r / (show Fin (d i) → F from v) j else 0
  refine ⟨e.symm (Pi.single i m), ?_⟩
  rw [LinearMap.toSpanSingleton_apply, smul_def, AlgEquiv.apply_symm_apply, Pi.single_eq_same]
  funext r
  simp only [Matrix.mulVec, dotProduct, m, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  exact div_mul_cancel₀ _ hj

/-- Standard modules with different indices are not isomorphic. -/
theorem eq_of_linearEquiv_stdModule {i j : Fin n} [NeZero (d i)]
    (f : StdModule e i ≃ₗ[A] StdModule e j) : i = j := by
  by_contra hij
  have : Nontrivial (StdModule e i) := by
    have : Nonempty (Fin (d i)) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne (d i))⟩⟩
    exact inferInstanceAs (Nontrivial (Fin (d i) → F))
  obtain ⟨v, hv⟩ := exists_ne (0 : StdModule e i)
  have h1 : e.symm (Pi.single i 1) • v = v := by
    rw [smul_def, AlgEquiv.apply_symm_apply, Pi.single_eq_same, Matrix.one_mulVec]
  have h2 : e.symm (Pi.single i 1) • f v = 0 := by
    rw [smul_def, AlgEquiv.apply_symm_apply, Pi.single_eq_of_ne (Ne.symm hij), Matrix.zero_mulVec]
    rfl
  rw [← map_smul, h1] at h2
  exact hv (f.map_eq_zero_iff.mp h2)

/-- Only zero acts by zero on all standard modules. -/
theorem eq_zero_of_smul_stdModule (a : A) (h : ∀ (i : Fin n) (v : StdModule e i), a • v = 0) :
    a = 0 := by
  apply e.injective
  rw [map_zero]
  funext i
  rw [Pi.zero_apply]
  refine Matrix.ext_iff_mulVec.mpr fun v => ?_
  rw [Matrix.zero_mulVec]
  exact h i v

include e in
/-- The dimension of the centre of a product of `n` matrix algebras over a field is `n`. -/
theorem finrank_center_eq [∀ i, NeZero (d i)] : finrank F (Subalgebra.center F A) = n := by
  have hpos : ∀ i, 0 < d i := fun i => Nat.pos_of_ne_zero (NeZero.ne (d i))
  have hscal : ∀ (z : A), z ∈ Subalgebra.center F A → ∀ i,
      e z i = (e z i ⟨0, hpos i⟩ ⟨0, hpos i⟩) • (1 : Matrix (Fin (d i)) (Fin (d i)) F) := by
    intro z hz i
    rw [Subalgebra.mem_center_iff] at hz
    have h1 : e z i ∈ Set.center (Matrix (Fin (d i)) (Fin (d i)) F) := by
      rw [Semigroup.mem_center_iff]
      intro m
      have h2 := congrArg (fun y => e y i) (hz (e.symm (Pi.single i m)))
      simp only [map_mul, AlgEquiv.apply_symm_apply, Pi.mul_apply, Pi.single_eq_same] at h2
      exact h2
    rw [Matrix.center_eq_range] at h1
    obtain ⟨r, hr⟩ := h1
    rw [← hr]
    ext a b
    simp [Matrix.one_apply, Matrix.diagonal_apply]
  let f : Subalgebra.center F A →ₗ[F] (Fin n → F) :=
    { toFun := fun z i => e z.1 i ⟨0, hpos i⟩ ⟨0, hpos i⟩
      map_add' := fun x y => by
        funext i
        simp
      map_smul' := fun c x => by
        funext i
        simp }
  have hmem : ∀ c : Fin n → F, e.symm (fun i => c i • (1 : Matrix (Fin (d i)) (Fin (d i)) F)) ∈
      Subalgebra.center F A := by
    intro c
    rw [Subalgebra.mem_center_iff]
    intro y
    apply e.injective
    rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
    funext i
    simp
  have hinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply e.injective
    funext i
    rw [hscal x.1 x.2 i, hscal y.1 y.2 i]
    have := congrFun hxy i
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [this]
  have hsurj : Function.Surjective f := by
    intro c
    refine ⟨⟨_, hmem c⟩, ?_⟩
    funext i
    simp [f]
  rw [(LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_fin_fun]

section AlgClosed

variable (F) (A)
variable [IsAlgClosed F] [FiniteDimensional F A] [IsSemisimpleRing A]

/-- **Counting simple modules.** A finite-dimensional semisimple algebra over an algebraically
closed field has a complete list without repetition of its simple modules, indexed by any finite
type whose cardinality is the dimension of the centre. -/
theorem exists_simple_family {I : Type*} [Fintype I]
    (hI : Fintype.card I = finrank F (Subalgebra.center F A)) :
    ∃ V : I → ModuleCat.{u} A, (∀ i, IsSimpleModule A (V i)) ∧
      (∀ i j, Nonempty (V i ≃ₗ[A] V j) → i = j) ∧
      ∀ (M : Type v) [AddCommGroup M] [Module A M], IsSimpleModule A M →
        ∃ i, Nonempty (M ≃ₗ[A] V i) := by
  obtain ⟨n, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed F A
  have hn : Fintype.card I = Fintype.card (Fin n) := by
    rw [hI, finrank_center_eq e, Fintype.card_fin]
  let σ : I ≃ Fin n := Fintype.equivOfCardEq hn
  have hs : ∀ j, IsSimpleModule A (StdModule e j) := fun j => isSimpleModule_stdModule e j
  refine ⟨fun i => ModuleCat.of A (StdModule e (σ i)), fun i => hs (σ i), ?_, ?_⟩
  · rintro i j ⟨f⟩
    exact σ.injective (eq_of_linearEquiv_stdModule e f)
  · intro M _ _ hM
    obtain ⟨j, ⟨f⟩⟩ := FaithfulSemisimple.exists_linearEquiv_of_isSemisimpleRing
      (fun j => StdModule e j) (eq_zero_of_smul_stdModule e) M
    have h : j = σ (σ.symm j) := (σ.apply_symm_apply j).symm
    exact ⟨σ.symm j, ⟨show M ≃ₗ[A] StdModule e (σ (σ.symm j)) from h ▸ f⟩⟩

/-- A complete list without repetition of the simple modules of a finite-dimensional semisimple
algebra over an algebraically closed field has as many members as the dimension of the centre. -/
theorem card_eq_finrank_center {I : Type*} [Fintype I] (V : I → Type v)
    [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)] (hs : ∀ i, IsSimpleModule A (V i))
    (hne : ∀ i j, Nonempty (V i ≃ₗ[A] V j) → i = j)
    (hall : ∀ (M : Type u) [AddCommGroup M] [Module A M], IsSimpleModule A M →
      ∃ i, Nonempty (M ≃ₗ[A] V i)) :
    Fintype.card I = finrank F (Subalgebra.center F A) := by
  obtain ⟨n, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed F A
  have hstd : ∀ j, IsSimpleModule A (StdModule e j) := fun j => isSimpleModule_stdModule e j
  have h1 : ∀ i, ∃ j, Nonempty (V i ≃ₗ[A] StdModule e j) := fun i =>
    haveI := hs i
    FaithfulSemisimple.exists_linearEquiv_of_isSemisimpleRing
      (fun j => StdModule e j) (eq_zero_of_smul_stdModule e) (V i)
  choose σ hσ using h1
  have hbij : Function.Bijective σ := by
    constructor
    · intro i i' h
      obtain ⟨f⟩ := hσ i
      obtain ⟨g⟩ := hσ i'
      have f' : V i ≃ₗ[A] StdModule e (σ i') := h ▸ f
      exact hne i i' ⟨f'.trans g.symm⟩
    · intro j
      obtain ⟨i, ⟨f⟩⟩ := hall (StdModule e j) (hstd j)
      obtain ⟨g⟩ := hσ i
      exact ⟨i, (eq_of_linearEquiv_stdModule e (f.trans g)).symm⟩
  rw [Fintype.card_of_bijective hbij, finrank_center_eq e, Fintype.card_fin]

end AlgClosed

end SimpleCount
