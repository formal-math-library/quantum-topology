import Canon.Manifold.HodgeStar
import Canon.Manifold.Orientation.Euclidean
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold.HalfTurn
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.Orientation
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Tests for the Hodge star

The sum defining the Hodge star does not depend on the orthonormal basis.  On an oriented
orthonormal basis `b` of a space of dimension `n`, the value of `⋆α` on the last `n - k` vectors
is the value of `α` on the first `k`; in dimension three this gives `⋆b⁰ = b¹ ∧ b²` and its
cyclic permutations, the cross product formula `(⋆a) (u, v) = a (u × v)`, and `⋆⋆ = 1` in every
degree.  The Hodge star changes sign with the orientation, vanishes unless the degrees add up to
the dimension, is linear over functions and complex linear on forms with complex values, and is
normalised by `α ∧ ⋆β = ⟨α, β⟩ vol`, and commutes with the linear isometries of positive
determinant.  On the complex plane `⋆1` is the area form, `⋆dx = dy` and `⋆vol = 1`.  On Euclidean
three-space and on the flat three-torus the Hodge star of a smooth form is smooth and is computed
in the standard coordinates; on the half-turn manifold, a compact flat three-manifold whose
tangent frames turn along a loop, it commutes with the pull-back to `ℝ³` as well.
-/

namespace OrthonormalBasis

open scoped RealInnerProductSpace

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {Z : Type*} [AddCommGroup Z] [Module ℝ Z]

/-! ### The trace of a bilinear map -/

/-- The sum of the diagonal values of a bilinear map over an orthonormal basis is the same for
any two orthonormal bases. -/
theorem sum_bilin_self_eqB {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : OrthonormalBasis ι ℝ W) (e' : OrthonormalBasis ι' ℝ W) (B : W →ₗ[ℝ] W →ₗ[ℝ] Z) :
    ∑ i, B (e i) (e i) = ∑ j, B (e' j) (e' j) := by
  classical
  have key : ∀ j, B (e' j) (e' j) =
      ∑ i, ∑ i', (⟪e i, e' j⟫ * ⟪e' j, e i'⟫) • B (e i) (e i') := by
    intro j
    conv_lhs => rw [← e.sum_repr' (e' j)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    rw [real_inner_comm (e i') (e' j), mul_comm]
  simp_rw [key]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, e'.sum_inner_mul_inner, e.inner_eq_ite, ite_smul, one_smul,
    zero_smul]
  simp

end OrthonormalBasis

namespace ContinuousAlternatingMap

open Module

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {l k : ℕ}

/-! ### Fixing the first arguments -/

/-- Fixing no argument changes nothing. -/
theorem iteratedCurryLeft_zero (φ : W [⋀^Fin (l + 0)]→L[ℝ] V) (u : Fin 0 → W) :
    φ.iteratedCurryLeft u = φ :=
  rfl

/-- Fixing `k + 1` arguments: fix the first one, then the other `k`. -/
theorem iteratedCurryLeft_succ (φ : W [⋀^Fin (l + (k + 1))]→L[ℝ] V) (u : Fin (k + 1) → W) :
    φ.iteratedCurryLeft u = (φ.curryLeft (u 0)).iteratedCurryLeft (Fin.tail u) :=
  rfl

/-- Fixing one argument. -/
theorem iteratedCurryLeft_one_apply (φ : W [⋀^Fin (l + 1)]→L[ℝ] V) (u : Fin 1 → W)
    (v : Fin l → W) : φ.iteratedCurryLeft u v = φ (Matrix.vecCons (u 0) v) :=
  rfl

/-- Fixing two arguments. -/
theorem iteratedCurryLeft_two_apply (φ : W [⋀^Fin (l + 2)]→L[ℝ] V) (u : Fin 2 → W)
    (v : Fin l → W) :
    φ.iteratedCurryLeft u v = φ (Matrix.vecCons (u 0) (Matrix.vecCons (u 1) v)) :=
  rfl

/-- Fixing three arguments. -/
theorem iteratedCurryLeft_three_apply (φ : W [⋀^Fin (l + 3)]→L[ℝ] V) (u : Fin 3 → W)
    (v : Fin l → W) :
    φ.iteratedCurryLeft u v =
      φ (Matrix.vecCons (u 0) (Matrix.vecCons (u 1) (Matrix.vecCons (u 2) v))) :=
  rfl

/-- Fixing the arguments `u` evaluates `φ` on the family `u` followed by the remaining
arguments `v`. -/
theorem iteratedCurryLeft_apply (φ : W [⋀^Fin (l + k)]→L[ℝ] V) (u : Fin k → W)
    (v : Fin l → W) :
    φ.iteratedCurryLeft u v =
      φ fun i => if h : (i : ℕ) < k then u ⟨i, h⟩ else v ⟨i - k, by omega⟩ := by
  induction k with
  | zero =>
    rw [iteratedCurryLeft_zero]
    rfl
  | succ k ih =>
    rw [iteratedCurryLeft_succ, ih, curryLeft_apply_apply]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · by_cases h : (j : ℕ) < k
      · simp [h, Fin.tail]
      · simp only [Matrix.cons_val_succ, h, ↓reduceDIte, Fin.val_succ, add_lt_add_iff_right]
        congr 1
        ext
        simp

/-- Fixing arguments is additive in the alternating map. -/
theorem iteratedCurryLeft_add (φ ψ : W [⋀^Fin (l + k)]→L[ℝ] V) (u : Fin k → W) :
    (φ + ψ).iteratedCurryLeft u = φ.iteratedCurryLeft u + ψ.iteratedCurryLeft u := by
  ext v
  simp [iteratedCurryLeft_apply]

/-- Fixing arguments commutes with scalar multiples of the alternating map. -/
theorem iteratedCurryLeft_smul (c : ℝ) (φ : W [⋀^Fin (l + k)]→L[ℝ] V) (u : Fin k → W) :
    (c • φ).iteratedCurryLeft u = c • φ.iteratedCurryLeft u := by
  ext v
  simp [iteratedCurryLeft_apply]

/-- Fixing arguments commutes with negation of the alternating map. -/
theorem iteratedCurryLeft_neg (φ : W [⋀^Fin (l + k)]→L[ℝ] V) (u : Fin k → W) :
    (-φ).iteratedCurryLeft u = -φ.iteratedCurryLeft u := by
  ext v
  simp [iteratedCurryLeft_apply]

/-! ### Alternating maps in low degrees -/

/-- Exchanging the two arguments of a two-form changes its sign. -/
theorem map_vec2_swap (a : W [⋀^Fin 2]→L[ℝ] V) (x y : W) : a ![y, x] = -a ![x, y] := by
  have h : a (![x, y] ∘ Equiv.swap 0 1) = -a ![x, y] :=
    a.toAlternatingMap.map_swap ![x, y] (show (0 : Fin 2) ≠ 1 by decide)
  rw [← h]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Exchanging the first two arguments of a three-form changes its sign. -/
theorem map_vec3_swap_left (a : W [⋀^Fin 3]→L[ℝ] V) (x y z : W) :
    a ![y, x, z] = -a ![x, y, z] := by
  have h : a (![x, y, z] ∘ Equiv.swap 0 1) = -a ![x, y, z] :=
    a.toAlternatingMap.map_swap ![x, y, z] (show (0 : Fin 3) ≠ 1 by decide)
  rw [← h]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Exchanging the last two arguments of a three-form changes its sign. -/
theorem map_vec3_swap_right (a : W [⋀^Fin 3]→L[ℝ] V) (x y z : W) :
    a ![x, z, y] = -a ![x, y, z] := by
  have h : a (![x, y, z] ∘ Equiv.swap 1 2) = -a ![x, y, z] :=
    a.toAlternatingMap.map_swap ![x, y, z] (show (1 : Fin 3) ≠ 2 by decide)
  rw [← h]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- A one-form is determined by its values on a basis. -/
theorem ext_one_form {ι : Type*} (b : Basis ι ℝ W) {a a' : W [⋀^Fin 1]→L[ℝ] V}
    (h : ∀ i, a ![b i] = a' ![b i]) : a = a' := by
  refine toAlternatingMap_injective (b.ext_alternating fun v _ => ?_)
  have : (fun i => b (v i)) = ![b (v 0)] := by
    funext i
    fin_cases i
    rfl
  rw [this]
  exact h (v 0)

/-- A two-form on a space with a basis of three vectors is determined by its values on the three
cyclically ordered pairs of basis vectors. -/
theorem ext_two_form (b : Basis (Fin 3) ℝ W) {a a' : W [⋀^Fin 2]→L[ℝ] V}
    (h : ∀ i, a ![b (i + 1), b (i + 2)] = a' ![b (i + 1), b (i + 2)]) : a = a' := by
  refine toAlternatingMap_injective (b.ext_alternating fun v hv => ?_)
  have hv' : v 0 ≠ v 1 := fun h01 => absurd (hv h01) (by decide)
  have : (fun i => b (v i)) = ![b (v 0), b (v 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [this]
  change a ![b (v 0), b (v 1)] = a' ![b (v 0), b (v 1)]
  generalize v 0 = p at hv' ⊢
  generalize v 1 = q at hv' ⊢
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  fin_cases p <;> fin_cases q <;> first
    | exact absurd rfl hv'
    | assumption
    | (rw [map_vec2_swap a, map_vec2_swap a']; exact congrArg Neg.neg (by assumption))

/-- A three-form on a space with a basis of three vectors is determined by its value on the
basis. -/
theorem ext_three_form (b : Basis (Fin 3) ℝ W) {a a' : W [⋀^Fin 3]→L[ℝ] V}
    (h : a ![b 0, b 1, b 2] = a' ![b 0, b 1, b 2]) : a = a' := by
  refine toAlternatingMap_injective (b.ext_alternating fun v hv => ?_)
  have hb : (fun i => b (v i)) = (![b 0, b 1, b 2] : Fin 3 → W) ∘ v := by
    funext i
    have : ∀ j : Fin 3, b j = (![b 0, b 1, b 2] : Fin 3 → W) j := by
      intro j
      fin_cases j <;> rfl
    exact this (v i)
  have hbij : Function.Bijective v := Finite.injective_iff_bijective.mp hv
  rw [hb]
  have := a.toAlternatingMap.map_perm ![b 0, b 1, b 2] (Equiv.ofBijective v hbij)
  have h' := a'.toAlternatingMap.map_perm ![b 0, b 1, b 2] (Equiv.ofBijective v hbij)
  simp only [coe_toAlternatingMap] at this h'
  change a (![b 0, b 1, b 2] ∘ v) = a' (![b 0, b 1, b 2] ∘ v)
  rw [show (![b 0, b 1, b 2] ∘ v) = (![b 0, b 1, b 2] ∘ ⇑(Equiv.ofBijective v hbij)) from rfl,
    this, h', h]

/-- A form of degree zero is determined by its value. -/
theorem ext_zero_form {a a' : W [⋀^Fin 0]→L[ℝ] V} (h : a ![] = a' ![]) : a = a' := by
  ext v
  rw [Subsingleton.elim v ![]]
  exact h

/-- A one-form is linear in its argument: its value on `w` is the sum of the coordinates of `w`
in a basis times the values on the basis vectors. -/
theorem apply_vec1_eq_sum {ι : Type*} [Fintype ι] (b : Basis ι ℝ W) (a : W [⋀^Fin 1]→L[ℝ] V)
    (w : W) : a ![w] = ∑ i, b.repr w i • a ![b i] := by
  let L : W →ₗ[ℝ] V :=
    { toFun := fun x => a ![x]
      map_add' := fun x y => a.toAlternatingMap.map_vecCons_add ![] x y
      map_smul' := fun c x => a.toAlternatingMap.map_vecCons_smul ![] c x }
  calc a ![w] = L w := rfl
    _ = L (∑ i, b.repr w i • b i) := by rw [b.sum_repr]
    _ = ∑ i, b.repr w i • a ![b i] := by
      rw [_root_.map_sum]
      exact Finset.sum_congr rfl fun i _ => L.map_smul _ _

/-! ### Smooth dependence -/

/-- A finite sum of real forms, each multiplied by the value on fixed vectors of a smoothly
varying form, varies smoothly. -/
theorem contDiff_sum_smulRight_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ι : Type*} {l k : ℕ} (s : Finset ι) (φ : ι → W [⋀^Fin l]→L[ℝ] ℝ) (v : ι → Fin k → W)
    {η : X → W [⋀^Fin k]→L[ℝ] V} (hη : ContDiff ℝ (⊤ : ℕ∞) η) :
    ContDiff ℝ (⊤ : ℕ∞) fun x => ∑ j ∈ s, (φ j).smulRight (η x (v j)) := by
  refine ContDiff.sum fun j _ => ?_
  let L : V →ₗ[ℝ] W [⋀^Fin l]→L[ℝ] V :=
    { toFun := fun z => (φ j).smulRight z
      map_add' := fun z z' => by ext m; simp
      map_smul' := fun c z => by ext m; simp [smul_comm c] }
  have hL : ∀ z, ‖L z‖ ≤ ‖φ j‖ * ‖z‖ := fun z => by
    refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun m => ?_
    change ‖φ j m • z‖ ≤ _
    rw [norm_smul]
    calc ‖φ j m‖ * ‖z‖ ≤ (‖φ j‖ * ∏ i, ‖m i‖) * ‖z‖ :=
          mul_le_mul_of_nonneg_right ((φ j).le_opNorm m) (norm_nonneg z)
      _ = ‖φ j‖ * ‖z‖ * ∏ i, ‖m i‖ := by ring
  exact ((L.mkContinuous _ hL).contDiff.comp
    ((ContinuousAlternatingMap.apply ℝ W V (v j)).contDiff.comp hη))

end ContinuousAlternatingMap

namespace Orientation

open Module

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {n : ℕ} [Fact (finrank ℝ W = n)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {l k : ℕ}

/-! ### The volume form -/

/-- The continuous volume form has the values of Mathlib's volume form. -/
theorem volumeFormL_apply (o : Orientation ℝ W (Fin n)) {m : ℕ} (h : m = n) (v : Fin m → W) :
    o.volumeFormL h v = o.volumeForm (v ∘ Fin.cast h.symm) :=
  rfl

/-- Reversing the orientation changes the sign of the volume form. -/
theorem volumeFormL_neg (o : Orientation ℝ W (Fin n)) {m : ℕ} (h : m = n) :
    (-o).volumeFormL h = -o.volumeFormL h := by
  ext v
  simp [volumeFormL_apply, volumeForm_neg_orientation]

/-! ### Independence of the orthonormal basis -/

/-- The sum in the definition of the Hodge star, for a family `e` of vectors in place of an
orthonormal basis and an alternating form `φ` in place of the volume form. -/
noncomputable def starSum {ι : Type*} [Fintype ι] (e : ι → W) (φ : W [⋀^Fin (l + k)]→L[ℝ] ℝ)
    (α : W [⋀^Fin k]→L[ℝ] V) : W [⋀^Fin l]→L[ℝ] V :=
  ∑ f : Fin k → ι, (φ.iteratedCurryLeft (e ∘ f)).smulRight (α (e ∘ f))

theorem starSum_apply {ι : Type*} [Fintype ι] (e : ι → W) (φ : W [⋀^Fin (l + k)]→L[ℝ] ℝ)
    (α : W [⋀^Fin k]→L[ℝ] V) (v : Fin l → W) :
    starSum e φ α v = ∑ f : Fin k → ι, φ.iteratedCurryLeft (e ∘ f) v • α (e ∘ f) := by
  simp [starSum]

theorem starSum_zero {ι : Type*} [Fintype ι] (e : ι → W) (φ : W [⋀^Fin (l + 0)]→L[ℝ] ℝ)
    (α : W [⋀^Fin 0]→L[ℝ] V) : starSum e φ α = φ.smulRight (α ![]) := by
  ext v
  rw [starSum_apply, Fintype.sum_unique]
  simp only [ContinuousAlternatingMap.iteratedCurryLeft_zero,
    ContinuousAlternatingMap.smulRight_apply]
  congr 2
  exact Subsingleton.elim _ _

theorem starSum_succ {ι : Type*} [Fintype ι] (e : ι → W)
    (φ : W [⋀^Fin (l + (k + 1))]→L[ℝ] ℝ) (α : W [⋀^Fin (k + 1)]→L[ℝ] V) :
    starSum e φ α = ∑ i, starSum e (φ.curryLeft (e i)) (α.curryLeft (e i)) := by
  ext v
  simp only [starSum_apply, ContinuousAlternatingMap.sum_apply]
  refine ((Fin.consEquiv fun _ : Fin (k + 1) => ι).sum_comp _).symm.trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun f _ => ?_
  have h : e ∘ (Fin.consEquiv fun _ : Fin (k + 1) => ι) (i, f) = Fin.cons (e i) (e ∘ f) :=
    Fin.comp_cons e i f
  rw [h, ContinuousAlternatingMap.iteratedCurryLeft_succ, Fin.cons_zero, Fin.tail_cons,
    ContinuousAlternatingMap.curryLeft_apply_apply]
  rfl

theorem starSum_add_left {ι : Type*} [Fintype ι] (e : ι → W) (φ ψ : W [⋀^Fin (l + k)]→L[ℝ] ℝ)
    (α : W [⋀^Fin k]→L[ℝ] V) : starSum e (φ + ψ) α = starSum e φ α + starSum e ψ α := by
  ext v
  simp [starSum_apply, ContinuousAlternatingMap.iteratedCurryLeft_add, add_smul,
    Finset.sum_add_distrib]

theorem starSum_smul_left {ι : Type*} [Fintype ι] (e : ι → W) (c : ℝ)
    (φ : W [⋀^Fin (l + k)]→L[ℝ] ℝ) (α : W [⋀^Fin k]→L[ℝ] V) :
    starSum e (c • φ) α = c • starSum e φ α := by
  ext v
  simp [starSum_apply, ContinuousAlternatingMap.iteratedCurryLeft_smul, mul_smul,
    Finset.smul_sum]

theorem starSum_add_right {ι : Type*} [Fintype ι] (e : ι → W) (φ : W [⋀^Fin (l + k)]→L[ℝ] ℝ)
    (α β : W [⋀^Fin k]→L[ℝ] V) : starSum e φ (α + β) = starSum e φ α + starSum e φ β := by
  ext v
  simp [starSum_apply, Finset.sum_add_distrib]

theorem starSum_smul_right {ι : Type*} [Fintype ι] (e : ι → W) (c : ℝ)
    (φ : W [⋀^Fin (l + k)]→L[ℝ] ℝ) (α : W [⋀^Fin k]→L[ℝ] V) :
    starSum e φ (c • α) = c • starSum e φ α := by
  ext v
  simp [starSum_apply, Finset.smul_sum, smul_comm c]

/-- The sum in the definition of the Hodge star is the same for any two orthonormal bases. -/
theorem starSum_eq_of_orthonormalBasis {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : OrthonormalBasis ι ℝ W) (e' : OrthonormalBasis ι' ℝ W)
    (φ : W [⋀^Fin (l + k)]→L[ℝ] ℝ) (α : W [⋀^Fin k]→L[ℝ] V) :
    starSum e φ α = starSum e' φ α := by
  induction k with
  | zero => rw [starSum_zero, starSum_zero]
  | succ k ih =>
    rw [starSum_succ, starSum_succ]
    simp_rw [ih]
    exact e.sum_bilin_self_eqB e' (LinearMap.mk₂ ℝ
      (fun x y => starSum e' (φ.curryLeft x) (α.curryLeft y))
      (fun x x' y => by rw [map_add]; exact starSum_add_left _ _ _ _)
      (fun c x y => by rw [map_smul]; exact starSum_smul_left _ _ _ _)
      (fun x y y' => by rw [map_add]; exact starSum_add_right _ _ _ _)
      (fun c x y => by rw [map_smul]; exact starSum_smul_right _ _ _ _))

variable [FiniteDimensional ℝ W]

/-- The Hodge star is given by the defining formula for every orthonormal basis. -/
theorem hodgeStar_eq_of_orthonormalBasis (o : Orientation ℝ W (Fin n)) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ W) (h : l + k = n) (α : W [⋀^Fin k]→L[ℝ] V) :
    o.hodgeStar l α = (k.factorial : ℝ)⁻¹ • ∑ f : Fin k → ι,
      ((o.volumeFormL h).iteratedCurryLeft (e ∘ f)).smulRight (α (e ∘ f)) := by
  have := starSum_eq_of_orthonormalBasis (stdOrthonormalBasis ℝ W) e (o.volumeFormL h) α
  simp only [starSum] at this
  simp only [hodgeStar, LinearMap.coe_mk, AddHom.coe_mk, dif_pos h, this]

/-- The Hodge star vanishes unless the degrees add up to the dimension. -/
theorem hodgeStar_of_ne (o : Orientation ℝ W (Fin n)) (h : l + k ≠ n) (α : W [⋀^Fin k]→L[ℝ] V) :
    o.hodgeStar l α = 0 := by
  simp [hodgeStar, h]

/-- The values of the Hodge star of a form lie in every subspace containing the values of the
form. -/
theorem hodgeStar_apply_mem (o : Orientation ℝ W (Fin n)) (S : Submodule ℝ V)
    {α : W [⋀^Fin k]→L[ℝ] V} (h : ∀ v, α v ∈ S) (w : Fin l → W) : o.hodgeStar l α w ∈ S := by
  by_cases hlk : l + k = n
  · rw [show o.hodgeStar l α = (k.factorial : ℝ)⁻¹ • ∑ f : Fin k → Fin (finrank ℝ W),
        ((o.volumeFormL hlk).iteratedCurryLeft (stdOrthonormalBasis ℝ W ∘ f)).smulRight
          (α (stdOrthonormalBasis ℝ W ∘ f)) from dif_pos hlk]
    rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply]
    exact S.smul_mem _ (S.sum_mem fun f _ => S.smul_mem _ (h _))
  · rw [hodgeStar_of_ne o hlk]
    exact S.zero_mem

/-- Reversing the orientation changes the sign of the Hodge star. -/
theorem hodgeStar_neg_orientation (o : Orientation ℝ W (Fin n)) (α : W [⋀^Fin k]→L[ℝ] V) :
    (-o).hodgeStar l α = -o.hodgeStar l α := by
  by_cases h : l + k = n
  · rw [hodgeStar_eq_of_orthonormalBasis _ (stdOrthonormalBasis ℝ W) h,
      hodgeStar_eq_of_orthonormalBasis _ (stdOrthonormalBasis ℝ W) h, volumeFormL_neg]
    ext v
    simp [ContinuousAlternatingMap.iteratedCurryLeft_neg, Finset.sum_neg_distrib]
  · rw [hodgeStar_of_ne _ h, hodgeStar_of_ne _ h, neg_zero]

/-- The Hodge star commutes with the pull-back of forms along a linear isometry of positive
determinant: `(⋆α) ∘ φ = ⋆(α ∘ φ)`. -/
theorem hodgeStar_compContinuousLinearMap (o : Orientation ℝ W (Fin n)) (φ : W ≃ₗᵢ[ℝ] W)
    (hφ : 0 < LinearMap.det (φ.toLinearEquiv : W →ₗ[ℝ] W)) (α : W [⋀^Fin k]→L[ℝ] V) :
    (o.hodgeStar l α).compContinuousLinearMap (φ.toContinuousLinearEquiv : W →L[ℝ] W) =
      o.hodgeStar l (α.compContinuousLinearMap (φ.toContinuousLinearEquiv : W →L[ℝ] W)) := by
  by_cases h : l + k = n
  · rw [hodgeStar_eq_of_orthonormalBasis o ((stdOrthonormalBasis ℝ W).map φ) h α,
      hodgeStar_eq_of_orthonormalBasis o (stdOrthonormalBasis ℝ W) h]
    ext v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.smulRight_apply,
      ContinuousAlternatingMap.iteratedCurryLeft_apply, volumeFormL_apply]
    congr 1
    refine Finset.sum_congr rfl fun f _ => ?_
    congr 1
    refine Eq.trans ?_ (o.volumeForm_comp_linearIsometryEquiv φ hφ _)
    congr 1
    funext i
    simp only [Function.comp_apply]
    split_ifs <;> simp
  · rw [hodgeStar_of_ne o h, hodgeStar_of_ne o h]
    ext v
    simp

/-- For forms with values in a complex vector space the Hodge star is complex linear:
`⋆(c α) = c ⋆α`, in particular `⋆(i α) = i ⋆α`. -/
theorem hodgeStar_complex_smul {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']
    (o : Orientation ℝ W (Fin n)) (c : ℂ) (α : W [⋀^Fin k]→L[ℝ] V') :
    o.hodgeStar l (c • α) = c • o.hodgeStar l α := by
  simp only [hodgeStar, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h
  · ext v
    simp [Finset.smul_sum, smul_comm c]
  · simp

/-- The Hodge star does not depend on the way the dimension is written. -/
theorem hodgeStar_reindex {m : ℕ} [Fact (finrank ℝ W = m)] (hn : n = m)
    (o : Orientation ℝ W (Fin n)) (α : W [⋀^Fin k]→L[ℝ] V) :
    (Orientation.reindex ℝ W (finCongr hn) o).hodgeStar l α = o.hodgeStar l α := by
  subst hn
  simp [Orientation.reindex_refl]

/-- The Hodge star of a form of degree zero with value `c` is `c` times the volume form. -/
theorem hodgeStar_zero_form_apply (o : Orientation ℝ W (Fin n)) (α : W [⋀^Fin 0]→L[ℝ] V)
    (v : Fin n → W) : o.hodgeStar n α v = o.volumeForm v • α ![] := by
  rw [o.hodgeStar_eq_of_orthonormalBasis (stdOrthonormalBasis ℝ W) (rfl : n + 0 = n)]
  change ((Nat.factorial 0 : ℕ) : ℝ)⁻¹ • starSum _ (o.volumeFormL rfl) α v = _
  rw [starSum_zero]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    ContinuousAlternatingMap.smulRight_apply]
  rfl

/-- The Hodge star of a one-form `a`, in any dimension: `(⋆a) (v₁, …, vₗ)` is the sum over an
orthonormal basis `e` of `vol (e i, v₁, …, vₗ) • a (e i)`. -/
theorem hodgeStar_one_form_apply_eq_sum_volumeFormL (o : Orientation ℝ W (Fin n)) {ι : Type*}
    [Fintype ι] (e : OrthonormalBasis ι ℝ W) (h : l + 1 = n) (a : W [⋀^Fin 1]→L[ℝ] V)
    (v : Fin l → W) :
    o.hodgeStar l a v = ∑ i, o.volumeFormL h (Matrix.vecCons (e i) v) • a ![e i] := by
  rw [o.hodgeStar_eq_of_orthonormalBasis e h]
  change ((Nat.factorial 1 : ℕ) : ℝ)⁻¹ • starSum e (o.volumeFormL h) a v = _
  rw [starSum_succ]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
    ContinuousAlternatingMap.sum_apply, starSum_zero, ContinuousAlternatingMap.smulRight_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply]

/-- The Hodge star of a two-form `a`, in any dimension: `(⋆a) (v₁, …, vₗ)` is half the sum over
an orthonormal basis `e` of `vol (e i, e j, v₁, …, vₗ) • a (e i, e j)`. -/
theorem hodgeStar_two_form_apply_eq_sum_volumeFormL (o : Orientation ℝ W (Fin n)) {ι : Type*}
    [Fintype ι] (e : OrthonormalBasis ι ℝ W) (h : l + 2 = n) (a : W [⋀^Fin 2]→L[ℝ] V)
    (v : Fin l → W) :
    o.hodgeStar l a v = (2 : ℝ)⁻¹ • ∑ i, ∑ j,
      o.volumeFormL h (Matrix.vecCons (e i) (Matrix.vecCons (e j) v)) • a ![e i, e j] := by
  rw [o.hodgeStar_eq_of_orthonormalBasis e h]
  change ((Nat.factorial 2 : ℕ) : ℝ)⁻¹ • starSum e (o.volumeFormL h) a v = _
  rw [starSum_succ (k := 1)]
  simp only [starSum_succ (k := 0), Nat.factorial_two, Nat.cast_ofNat,
    ContinuousAlternatingMap.sum_apply, starSum_zero,
    ContinuousAlternatingMap.smulRight_apply, ContinuousAlternatingMap.curryLeft_apply_apply]

/-! ### Values on an oriented orthonormal basis, in any dimension -/

omit [FiniteDimensional ℝ W] in
/-- The contraction of the volume form with a form `α` of degree `k`, evaluated on the last
vectors of an orthonormal basis of volume one: only the `k!` orderings of the first `k` vectors
of the basis contribute, each with the value of `α` on these vectors. -/
theorem sum_volumeForm_smul_eq (o : Orientation ℝ W (Fin n)) (b : OrthonormalBasis (Fin n) ℝ W)
    (hb : o.volumeForm b = 1) (h : k + l = n) (α : W [⋀^Fin k]→L[ℝ] V) :
    ∑ f : Fin k → Fin n,
        o.volumeForm (b ∘ Fin.cast h ∘ Fin.append (Fin.cast h.symm ∘ f) (Fin.natAdd k) ∘
          Fin.cast h.symm) • α (b ∘ f) =
      (k.factorial : ℝ) • α (fun i => b (Fin.cast h (Fin.castAdd l i))) := by
  subst h
  simp only [Fin.cast_eq_self]
  change ∑ f : Fin k → Fin (k + l),
    o.volumeForm (b ∘ Fin.append f (Fin.natAdd k)) • α (b ∘ f) = _
  have hext : ∀ τ : Equiv.Perm (Fin k), Fin.append (Fin.castAdd l ∘ τ) (Fin.natAdd k) =
      τ.extendDomain (Fin.castLEOrderIso (Nat.le_add_right k l)).toEquiv := by
    intro τ
    ext i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · rw [Fin.append_left]
      exact congrArg Fin.val (τ.extendDomain_apply_image
        (Fin.castLEOrderIso (Nat.le_add_right k l)).toEquiv a).symm
    · rw [Fin.append_right, Equiv.Perm.extendDomain_apply_not_subtype]
      simp
  rw [← Fintype.sum_of_injective (fun τ : Equiv.Perm (Fin k) => Fin.castAdd l ∘ τ)
    (fun τ τ' h => Equiv.ext fun i => Fin.castAdd_injective k l (congr_fun h i))
    (fun _ => α (fun i => b (Fin.castAdd l i)))]
  · simp [Fintype.card_perm, Nat.cast_smul_eq_nsmul]
  · intro f hf
    by_contra hne
    have hinj : Function.Injective (Fin.append f (Fin.natAdd k)) := by
      by_contra hni
      exact hne (by rw [AlternatingMap.map_eq_zero_of_not_injective _ _
        (fun hc => hni (Function.Injective.of_comp hc)), zero_smul])
    obtain ⟨hf1, -, hf2⟩ := Fin.append_injective_iff.1 hinj
    have hlt : ∀ i, (f i : ℕ) < k := by
      intro i
      by_contra hge
      exact hf2 i ⟨f i - k, by omega⟩ (by ext; simp; omega)
    refine hf ⟨Equiv.ofBijective (fun i => ⟨f i, hlt i⟩)
      (Finite.injective_iff_bijective.1 fun i j hij => hf1 (Fin.ext (by simpa using hij))), ?_⟩
    ext i
    simp
  · intro τ
    rw [hext, AlternatingMap.map_perm, hb, Equiv.Perm.sign_extendDomain]
    have h2 : α (b ∘ Fin.castAdd l ∘ τ) = Equiv.Perm.sign τ • α (b ∘ Fin.castAdd l) :=
      α.toAlternatingMap.map_perm (b ∘ Fin.castAdd l) τ
    rw [h2]
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> rw [h] <;>
      simp [Function.comp_def]

/-- **Values of the Hodge star, in any dimension and degree.** For an orthonormal basis
`b₀, …, bₙ₋₁` on which the volume form is one, the value of `⋆α` on the last `l` vectors of the
basis is the value of `α` on the first `k` vectors. -/
theorem hodgeStar_apply_basis (o : Orientation ℝ W (Fin n))
    (b : OrthonormalBasis (Fin n) ℝ W) (hb : o.volumeForm b = 1) (h : k + l = n)
    (α : W [⋀^Fin k]→L[ℝ] V) :
    o.hodgeStar l α (fun j => b (Fin.cast h (Fin.natAdd k j))) =
      α (fun i => b (Fin.cast h (Fin.castAdd l i))) := by
  have h' : l + k = n := by omega
  rw [hodgeStar_eq_of_orthonormalBasis o b h']
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smulRight_apply, ContinuousAlternatingMap.iteratedCurryLeft_apply,
    volumeFormL_apply]
  have hfam : ∀ f : Fin k → Fin n,
      ((fun i : Fin (l + k) => if hi : (i : ℕ) < k then (b ∘ f) ⟨i, hi⟩
          else (fun j => b (Fin.cast h (Fin.natAdd k j))) ⟨i - k, by omega⟩) ∘
        Fin.cast h'.symm) =
      b ∘ Fin.cast h ∘ Fin.append (Fin.cast h.symm ∘ f) (Fin.natAdd k) ∘ Fin.cast h.symm := by
    intro f
    subst h
    ext i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · simp
    · simp
      rfl
  simp only [hfam]
  rw [sum_volumeForm_smul_eq o b hb h α, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 k.factorial_ne_zero), one_smul]

/-! ### Dimension three -/

section Three

variable [Fact (finrank ℝ W = 3)] (o : Orientation ℝ W (Fin 3))

omit [FiniteDimensional ℝ W] in
/-- The volume form on the vectors of a positively oriented orthonormal basis: one on the three
cyclic orders, minus one on the other three orders, zero if a vector is repeated. -/
theorem volumeForm_apply_basis (b : OrthonormalBasis (Fin 3) ℝ W)
    (hb : b.toBasis.orientation = o) (i j m : Fin 3) :
    o.volumeForm ![b i, b j, b m] =
      if (i, j, m) ∈ ({(0, 1, 2), (1, 2, 0), (2, 0, 1)} : Finset (Fin 3 × Fin 3 × Fin 3)) then 1
      else if (i, j, m) ∈ ({(0, 2, 1), (2, 1, 0), (1, 0, 2)} : Finset (Fin 3 × Fin 3 × Fin 3))
      then -1 else 0 := by
  rw [o.volumeForm_robust b hb, Basis.det_apply, Matrix.det_fin_three]
  fin_cases i <;> fin_cases j <;> fin_cases m <;>
    simp [Basis.toMatrix_apply]

/-- The Hodge star of a one-form `a` in dimension three: `(⋆a) (u, v)` is the sum over an
orthonormal basis `e` of `vol (e i, u, v) • a (e i)`. -/
theorem hodgeStar_one_form_apply_eq_sum {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ W) (a : W [⋀^Fin 1]→L[ℝ] V) (u v : W) :
    o.hodgeStar 2 a ![u, v] = ∑ i, o.volumeForm ![e i, u, v] • a ![e i] := by
  rw [o.hodgeStar_eq_of_orthonormalBasis e (rfl : 2 + 1 = 3)]
  change ((Nat.factorial 1 : ℕ) : ℝ)⁻¹ • starSum e (o.volumeFormL rfl) a ![u, v] = _
  rw [starSum_succ]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
    ContinuousAlternatingMap.sum_apply, starSum_zero, ContinuousAlternatingMap.smulRight_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply]
  rfl

/-- The Hodge star of a two-form `a` in dimension three: `(⋆a) w` is half the sum over an
orthonormal basis `e` of `vol (e i, e j, w) • a (e i, e j)`. -/
theorem hodgeStar_two_form_apply_eq_sum {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ W) (a : W [⋀^Fin 2]→L[ℝ] V) (w : W) :
    o.hodgeStar 1 a ![w] =
      (2 : ℝ)⁻¹ • ∑ i, ∑ j, o.volumeForm ![e i, e j, w] • a ![e i, e j] := by
  rw [o.hodgeStar_eq_of_orthonormalBasis e (rfl : 1 + 2 = 3)]
  change ((Nat.factorial 2 : ℕ) : ℝ)⁻¹ • starSum e (o.volumeFormL rfl) a ![w] = _
  rw [starSum_succ (l := 1) (k := 1)]
  simp only [starSum_succ (l := 1) (k := 0), Nat.factorial_two, Nat.cast_ofNat,
    ContinuousAlternatingMap.sum_apply, starSum_zero (l := 1),
    ContinuousAlternatingMap.smulRight_apply, ContinuousAlternatingMap.curryLeft_apply_apply]
  rfl

/-- The Hodge star of a three-form `a` in dimension three: the number `⋆a` is one sixth of the
sum over an orthonormal basis `e` of `vol (e i, e j, e m) • a (e i, e j, e m)`. -/
theorem hodgeStar_three_form_apply_eq_sum {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ W) (a : W [⋀^Fin 3]→L[ℝ] V) :
    o.hodgeStar 0 a ![] =
      (6 : ℝ)⁻¹ • ∑ i, ∑ j, ∑ m, o.volumeForm ![e i, e j, e m] • a ![e i, e j, e m] := by
  rw [o.hodgeStar_eq_of_orthonormalBasis e (rfl : 0 + 3 = 3)]
  change ((Nat.factorial 3 : ℕ) : ℝ)⁻¹ • starSum e (o.volumeFormL rfl) a ![] = _
  rw [starSum_succ (l := 0) (k := 2)]
  simp only [starSum_succ (l := 0) (k := 1), starSum_succ (l := 0) (k := 0),
    ContinuousAlternatingMap.sum_apply, starSum_zero (l := 0),
    ContinuousAlternatingMap.smulRight_apply, ContinuousAlternatingMap.curryLeft_apply_apply]
  norm_num [Nat.factorial]
  rfl

section Basis

variable (b : OrthonormalBasis (Fin 3) ℝ W) (hb : b.toBasis.orientation = o)

include hb

/-- On a positively oriented orthonormal basis `b₀, b₁, b₂`, the Hodge star of a one-form `a`
takes the value `a bᵢ` on the pair `(bᵢ₊₁, bᵢ₊₂)`, indices modulo three. -/
theorem hodgeStar_one_form_apply_basis (a : W [⋀^Fin 1]→L[ℝ] V) (i : Fin 3) :
    o.hodgeStar 2 a ![b (i + 1), b (i + 2)] = a ![b i] := by
  rw [o.hodgeStar_one_form_apply_eq_sum b]
  fin_cases i <;> simp [o.volumeForm_apply_basis b hb]

/-- On a positively oriented orthonormal basis `b₀, b₁, b₂`, the Hodge star of a two-form `a`
takes the value `a (bᵢ₊₁, bᵢ₊₂)` on `bᵢ`, indices modulo three. -/
theorem hodgeStar_two_form_apply_basis (a : W [⋀^Fin 2]→L[ℝ] V) (i : Fin 3) :
    o.hodgeStar 1 a ![b i] = a ![b (i + 1), b (i + 2)] := by
  rw [o.hodgeStar_two_form_apply_eq_sum b]
  have h01 := a.map_vec2_swap (b 0) (b 1)
  have h12 := a.map_vec2_swap (b 1) (b 2)
  have h20 := a.map_vec2_swap (b 2) (b 0)
  fin_cases i <;> simp [Fin.sum_univ_three, o.volumeForm_apply_basis b hb, *] <;> module

/-- The Hodge star of a three-form `a` is its value on a positively oriented orthonormal
basis. -/
theorem hodgeStar_three_form_apply_basis (a : W [⋀^Fin 3]→L[ℝ] V) :
    o.hodgeStar 0 a ![] = a ![b 0, b 1, b 2] := by
  rw [o.hodgeStar_three_form_apply_eq_sum b]
  have h021 : a ![b 0, b 2, b 1] = -a ![b 0, b 1, b 2] := a.map_vec3_swap_right _ _ _
  have h102 : a ![b 1, b 0, b 2] = -a ![b 0, b 1, b 2] := a.map_vec3_swap_left _ _ _
  have h120 : a ![b 1, b 2, b 0] = a ![b 0, b 1, b 2] := by
    rw [a.map_vec3_swap_right (b 1) (b 0) (b 2), h102, neg_neg]
  have h201 : a ![b 2, b 0, b 1] = a ![b 0, b 1, b 2] := by
    rw [a.map_vec3_swap_left (b 0) (b 2) (b 1), h021, neg_neg]
  have h210 : a ![b 2, b 1, b 0] = -a ![b 0, b 1, b 2] := by
    rw [a.map_vec3_swap_left (b 1) (b 2) (b 0), h120]
  simp only [Fin.sum_univ_three, o.volumeForm_apply_basis b hb, h021, h102, h120, h201, h210]
  simp
  module

/-- In positively oriented orthonormal coordinates the Hodge star of a one-form is evaluation on
the cross product: `(⋆a) (u, v) = a (u × v)`. -/
theorem hodgeStar_one_form_apply_eq_crossProduct (a : W [⋀^Fin 1]→L[ℝ] V) (u v : W) :
    o.hodgeStar 2 a ![u, v] =
      a ![b.repr.symm (WithLp.toLp 2 (crossProduct (b.repr u).ofLp (b.repr v).ofLp))] := by
  rw [o.hodgeStar_one_form_apply_eq_sum b, a.apply_vec1_eq_sum b.toBasis]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [o.volumeForm_robust b hb, Basis.det_apply, Matrix.det_fin_three]
  fin_cases i <;>
    simp [Basis.toMatrix_apply, cross_apply] <;> ring

/-- In positively oriented orthonormal coordinates `w = w₀ b₀ + w₁ b₁ + w₂ b₂` the Hodge star
of a two-form `a` is `(⋆a) w = ∑ wᵢ • a (bᵢ₊₁, bᵢ₊₂)`. -/
theorem hodgeStar_two_form_apply_eq_sum_repr (a : W [⋀^Fin 2]→L[ℝ] V) (w : W) :
    o.hodgeStar 1 a ![w] = ∑ i, b.repr w i • a ![b (i + 1), b (i + 2)] := by
  rw [ContinuousAlternatingMap.apply_vec1_eq_sum b.toBasis]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [OrthonormalBasis.coe_toBasis, o.hodgeStar_two_form_apply_basis b hb]
  rfl

end Basis

/-- In dimension three the Hodge star of the Hodge star of a one-form is the form itself. -/
theorem hodgeStar_hodgeStar_one_form (a : W [⋀^Fin 1]→L[ℝ] V) :
    o.hodgeStar 1 (o.hodgeStar 2 a) = a := by
  have hb := o.finOrthonormalBasis_orientation (by norm_num) (Fact.out : finrank ℝ W = 3)
  refine ContinuousAlternatingMap.ext_one_form
    (o.finOrthonormalBasis (by norm_num) Fact.out).toBasis fun i => ?_
  rw [OrthonormalBasis.coe_toBasis, o.hodgeStar_two_form_apply_basis _ hb,
    o.hodgeStar_one_form_apply_basis _ hb]

/-- In dimension three the Hodge star of the Hodge star of a two-form is the form itself. -/
theorem hodgeStar_hodgeStar_two_form (a : W [⋀^Fin 2]→L[ℝ] V) :
    o.hodgeStar 2 (o.hodgeStar 1 a) = a := by
  have hb := o.finOrthonormalBasis_orientation (by norm_num) (Fact.out : finrank ℝ W = 3)
  refine ContinuousAlternatingMap.ext_two_form
    (o.finOrthonormalBasis (by norm_num) Fact.out).toBasis fun i => ?_
  rw [OrthonormalBasis.coe_toBasis, o.hodgeStar_one_form_apply_basis _ hb,
    o.hodgeStar_two_form_apply_basis _ hb]

/-- In dimension three the Hodge star of the Hodge star of a three-form is the form itself. -/
theorem hodgeStar_hodgeStar_three_form (a : W [⋀^Fin 3]→L[ℝ] V) :
    o.hodgeStar 3 (o.hodgeStar 0 a) = a := by
  have hb := o.finOrthonormalBasis_orientation (by norm_num) (Fact.out : finrank ℝ W = 3)
  refine ContinuousAlternatingMap.ext_three_form
    (o.finOrthonormalBasis (by norm_num) Fact.out).toBasis ?_
  rw [OrthonormalBasis.coe_toBasis, o.hodgeStar_zero_form_apply,
    o.hodgeStar_three_form_apply_basis _ hb, o.volumeForm_apply_basis _ hb]
  simp

/-- In dimension three the Hodge star of the Hodge star of a form of degree zero is the form
itself. -/
theorem hodgeStar_hodgeStar_zero_form (a : W [⋀^Fin 0]→L[ℝ] V) :
    o.hodgeStar 0 (o.hodgeStar 3 a) = a := by
  have hb := o.finOrthonormalBasis_orientation (by norm_num) (Fact.out : finrank ℝ W = 3)
  refine ContinuousAlternatingMap.ext_zero_form ?_
  rw [o.hodgeStar_three_form_apply_basis _ hb, o.hodgeStar_zero_form_apply,
    o.volumeForm_apply_basis _ hb]
  simp

end Three

/-! ### The complex plane -/

section Plane

attribute [local instance] Complex.finrank_real_complex_fact

/-- On the complex plane the volume form of the standard orientation is one on `(1, i)`. -/
theorem volumeForm_complex : Complex.orientation.volumeForm ![1, Complex.I] = 1 := by
  rw [Complex.orientation.volumeForm_robust Complex.orthonormalBasisOneI
    (by rw [Complex.toBasis_orthonormalBasisOneI]; rfl),
    Complex.toBasis_orthonormalBasisOneI, ← Complex.coe_basisOneI, Basis.det_self]

/-- On the complex plane `⋆1` is the area form: its value on `(1, i)` is one. -/
theorem hodgeStar_complex_one :
    Complex.orientation.hodgeStar 2 (ContinuousAlternatingMap.constOfIsEmpty ℝ ℂ (Fin 0) (1 : ℝ))
      ![1, Complex.I] = 1 := by
  rw [hodgeStar_zero_form_apply, volumeForm_complex]
  simp

/-- On the complex plane `⋆dx = dy`: the Hodge star of the real part takes the value one on
`i`. -/
theorem hodgeStar_complex_re_apply_I :
    Complex.orientation.hodgeStar 1
      (ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) Complex.reCLM) ![Complex.I] =
        1 := by
  rw [Complex.orientation.hodgeStar_one_form_apply_eq_sum_volumeFormL Complex.orthonormalBasisOneI
    (rfl : 1 + 1 = 2)]
  have hv : Complex.orientation.volumeFormL (rfl : 1 + 1 = 2) ![1, Complex.I] = 1 :=
    volumeForm_complex
  simp [Complex.coe_orthonormalBasisOneI, hv]

/-- On the complex plane `⋆dx = dy`: the Hodge star of the real part vanishes on `1`. -/
theorem hodgeStar_complex_re_apply_one :
    Complex.orientation.hodgeStar 1
      (ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) Complex.reCLM) ![1] = 0 := by
  rw [Complex.orientation.hodgeStar_one_form_apply_eq_sum_volumeFormL Complex.orthonormalBasisOneI
    (rfl : 1 + 1 = 2)]
  have hv : Complex.orientation.volumeFormL (rfl : 1 + 1 = 2) ![1, 1] = 0 :=
    (Complex.orientation.volumeFormL (rfl : 1 + 1 = 2)).map_eq_zero_of_eq ![1, 1]
      (i := 0) (j := 1) rfl (by decide)
  simp [Complex.coe_orthonormalBasisOneI, hv]

/-- On the complex plane `⋆vol = 1`: the Hodge star of the area form is the constant one. -/
theorem hodgeStar_complex_volumeForm :
    Complex.orientation.hodgeStar 0 (Complex.orientation.volumeFormL (rfl : 2 = 2)) ![] = 1 := by
  rw [Complex.orientation.hodgeStar_two_form_apply_eq_sum_volumeFormL Complex.orthonormalBasisOneI
    (rfl : 0 + 2 = 2)]
  have h01 : Complex.orientation.volumeFormL (rfl : 2 = 2) ![1, Complex.I] = 1 :=
    volumeForm_complex
  have h10 : Complex.orientation.volumeFormL (rfl : 2 = 2) ![Complex.I, 1] = -1 := by
    rw [ContinuousAlternatingMap.map_vec2_swap, h01]
  have h00 : Complex.orientation.volumeFormL (rfl : 2 = 2) ![1, 1] = 0 :=
    (Complex.orientation.volumeFormL (rfl : 2 = 2)).map_eq_zero_of_eq ![1, 1]
      (i := 0) (j := 1) rfl (by decide)
  have h11 : Complex.orientation.volumeFormL (rfl : 2 = 2) ![Complex.I, Complex.I] = 0 :=
    (Complex.orientation.volumeFormL (rfl : 2 = 2)).map_eq_zero_of_eq ![Complex.I, Complex.I]
      (i := 0) (j := 1) rfl (by decide)
  simp only [Fin.sum_univ_two, Complex.coe_orthonormalBasisOneI, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [h00, h01, h10, h11]
  norm_num

end Plane

end Orientation

namespace Manifold
open Module
open scoped Manifold ContDiff Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {l k : ℕ}
  (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
  (o : Orientation I M)

/-- The Hodge star is zero unless the degrees add up to the dimension of the manifold. -/
theorem hodgeStar_of_ne (h : l + k ≠ finrank ℝ E)
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) : hodgeStar g o l η = 0 := by
  funext x
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  exact (o.toFun x).hodgeStar_of_ne h (η x)

/-- Reversing the orientation of the manifold changes the sign of the Hodge star. -/
theorem hodgeStar_neg_orientation (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) :
    hodgeStar g (-o) l η = -hodgeStar g o l η := by
  funext x
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  exact (o.toFun x).hodgeStar_neg_orientation (η x)

/-- The Hodge star is linear over functions: it commutes with multiplication of a form by a
real function. -/
theorem hodgeStar_smul_fun (f : M → ℝ) (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) :
    hodgeStar g o l (fun x => f x • η x) = fun x => f x • hodgeStar g o l η x := by
  funext x
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  exact ((o.toFun x).hodgeStar l).map_smul (f x) (η x)

/-- For differential forms with values in a complex vector space the Hodge star is complex
linear: `⋆(c η) = c ⋆η`, in particular `⋆(i η) = i ⋆η`. -/
theorem hodgeStar_complex_smul {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V'] (c : ℂ)
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V') :
    hodgeStar g o l (fun x => c • η x) = fun x => c • hodgeStar g o l η x := by
  funext x
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  exact (o.toFun x).hodgeStar_complex_smul c (η x)

/-- The value of the Hodge star at a point depends only on the value of the form there. -/
theorem hodgeStar_congr_at {η η' : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V} {x : M}
    (h : η x = η' x) : hodgeStar g o l η x = hodgeStar g o l η' x := by
  simp only [hodgeStar, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, h]

/-- **Values on an oriented orthonormal frame, in any dimension and degree.** Let
`b₀, …, bₙ₋₁` be a basis of the tangent space at `x` which is orthonormal for the metric `g` and
defines the orientation `o` at `x`.  Then the value of `⋆η` at `x` on the last `l` vectors of
the basis is the value of `η` at `x` on the first `k` vectors. -/
theorem hodgeStar_apply_basis {n : ℕ} (hn : n = finrank ℝ E) (h : k + l = n)
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) (x : M)
    (b : Basis (Fin n) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (ho : (b.reindex (finCongr hn)).orientation = o.toFun x) :
    hodgeStar g o l η x (fun j => b (Fin.cast h (Fin.natAdd k j))) =
      η x (fun i => b (Fin.cast h (Fin.castAdd l i))) := by
  subst hn
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have hon : Orthonormal ℝ b := orthonormal_iff_ite.mpr hb
  have hvol : (o.toFun x).volumeForm (b.toOrthonormalBasis hon) = 1 := by
    rw [(o.toFun x).volumeForm_robust (b.toOrthonormalBasis hon) (by simpa using ho)]
    simpa using b.det_self
  have key := (o.toFun x).hodgeStar_apply_basis (b.toOrthonormalBasis hon) hvol h
    (η x)
  simp only [Basis.coe_toOrthonormalBasis] at key
  exact key

/-- The values of the Hodge star of a differential form at a point lie in every subspace
containing the values of the form at that point; so the Hodge star of a form with values in a
Lie algebra has values in the Lie algebra. -/
theorem hodgeStar_apply_mem (S : Submodule ℝ V)
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V} {x : M} (h : ∀ v, η x v ∈ S)
    (w : Fin l → TangentSpace I x) : hodgeStar g o l η x w ∈ S := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  rw [show hodgeStar g o l η x = (o.toFun x).hodgeStar l (η x) from rfl]
  exact (o.toFun x).hodgeStar_apply_mem S h w

section Three

variable (h3 : finrank ℝ E = 3) {x : M} (b : Basis (Fin 3) ℝ (TangentSpace I x))
  (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
  (ho : _root_.Orientation.reindex ℝ (TangentSpace I x) (finCongr h3) (o.toFun x) = b.orientation)

include hb ho

/-- On an oriented Riemannian three-manifold, for an orthonormal positively oriented basis
`b₀, b₁, b₂` of a tangent space, the Hodge star of a one-form `a` takes the value `a bᵢ` on the
pair `(bᵢ₊₁, bᵢ₊₂)`, indices modulo three. -/
theorem hodgeStar_one_form_apply_basis (a : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V)
    (i : Fin 3) : hodgeStar g o 2 a x ![b (i + 1), b (i + 2)] = a x ![b i] := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : Fact (finrank ℝ (TangentSpace I x) = 3) := ⟨h3⟩
  have hon : Orthonormal ℝ b := orthonormal_iff_ite.mpr hb
  have := (_root_.Orientation.reindex ℝ (TangentSpace I x) (finCongr h3)
    (o.toFun x)).hodgeStar_one_form_apply_basis (b.toOrthonormalBasis hon)
    (by rw [Basis.toBasis_toOrthonormalBasis]; exact ho.symm) (a x) i
  rw [_root_.Orientation.hodgeStar_reindex] at this
  simp only [Basis.coe_toOrthonormalBasis] at this
  exact this

/-- On an oriented Riemannian three-manifold, for an orthonormal positively oriented basis
`b₀, b₁, b₂` of a tangent space, the Hodge star of a two-form `a` takes the value
`a (bᵢ₊₁, bᵢ₊₂)` on `bᵢ`, indices modulo three. -/
theorem hodgeStar_two_form_apply_basis (a : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] V)
    (i : Fin 3) : hodgeStar g o 1 a x ![b i] = a x ![b (i + 1), b (i + 2)] := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : Fact (finrank ℝ (TangentSpace I x) = 3) := ⟨h3⟩
  have hon : Orthonormal ℝ b := orthonormal_iff_ite.mpr hb
  have := (_root_.Orientation.reindex ℝ (TangentSpace I x) (finCongr h3)
    (o.toFun x)).hodgeStar_two_form_apply_basis (b.toOrthonormalBasis hon)
    (by rw [Basis.toBasis_toOrthonormalBasis]; exact ho.symm) (a x) i
  rw [_root_.Orientation.hodgeStar_reindex] at this
  simp only [Basis.coe_toOrthonormalBasis] at this
  exact this

/-- On an oriented Riemannian three-manifold the Hodge star of a three-form `a` is the function
whose value at a point is the value of `a` on an orthonormal positively oriented basis of the
tangent space. -/
theorem hodgeStar_three_form_apply_basis (a : (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] V) :
    hodgeStar g o 0 a x ![] = a x ![b 0, b 1, b 2] := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : Fact (finrank ℝ (TangentSpace I x) = 3) := ⟨h3⟩
  have hon : Orthonormal ℝ b := orthonormal_iff_ite.mpr hb
  have := (_root_.Orientation.reindex ℝ (TangentSpace I x) (finCongr h3)
    (o.toFun x)).hodgeStar_three_form_apply_basis (b.toOrthonormalBasis hon)
    (by rw [Basis.toBasis_toOrthonormalBasis]; exact ho.symm) (a x)
  rw [_root_.Orientation.hodgeStar_reindex] at this
  simp only [Basis.coe_toOrthonormalBasis] at this
  exact this

/-- On an oriented Riemannian three-manifold the Hodge star of a function `a` is the three-form
whose value on an orthonormal positively oriented basis of a tangent space is the value of
`a`. -/
theorem hodgeStar_zero_form_apply_basis (a : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] V) :
    hodgeStar g o 3 a x ![b 0, b 1, b 2] = a x ![] := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : Fact (finrank ℝ (TangentSpace I x) = 3) := ⟨h3⟩
  have hon : Orthonormal ℝ b := orthonormal_iff_ite.mpr hb
  have h1 := (_root_.Orientation.reindex ℝ (TangentSpace I x) (finCongr h3)
    (o.toFun x)).hodgeStar_zero_form_apply (a x) ![b 0, b 1, b 2]
  have h2 := (_root_.Orientation.reindex ℝ (TangentSpace I x) (finCongr h3)
    (o.toFun x)).volumeForm_apply_basis (b.toOrthonormalBasis hon)
    (by rw [Basis.toBasis_toOrthonormalBasis]; exact ho.symm) 0 1 2
  rw [_root_.Orientation.hodgeStar_reindex] at h1
  simp only [Basis.coe_toOrthonormalBasis] at h2
  rw [h2] at h1
  simp only [Finset.mem_insert, Finset.mem_singleton, true_or, if_true, one_smul] at h1
  exact h1

/-- On an oriented Riemannian three-manifold, in the coordinates of an orthonormal positively
oriented basis of a tangent space, the Hodge star of a one-form is evaluation on the cross
product: `(⋆a) (u, v) = a (u × v)`. -/
theorem hodgeStar_one_form_apply_eq_crossProduct
    (a : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V) (u v : TangentSpace I x) :
    hodgeStar g o 2 a x ![u, v] =
      a x ![b.equivFun.symm (crossProduct (b.equivFun u) (b.equivFun v))] := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : Fact (finrank ℝ (TangentSpace I x) = 3) := ⟨h3⟩
  have hon : Orthonormal ℝ b := orthonormal_iff_ite.mpr hb
  have := (_root_.Orientation.reindex ℝ (TangentSpace I x) (finCongr h3)
    (o.toFun x)).hodgeStar_one_form_apply_eq_crossProduct (b.toOrthonormalBasis hon)
    (by rw [Basis.toBasis_toOrthonormalBasis]; exact ho.symm) (a x) u v
  rw [_root_.Orientation.hodgeStar_reindex] at this
  rw [show hodgeStar g o 2 a x = (o.toFun x).hodgeStar 2 (a x) from rfl, this]
  rfl

/-- **The normalisation `α ∧ ⋆β = ⟨α, β⟩ vol`.** On an oriented Riemannian three-manifold, for
one-forms `α` and `β` whose values are multiplied by a bilinear map `B`, the three-form `α ∧ ⋆β`
takes on an orthonormal positively oriented basis `b₀, b₁, b₂` of a tangent space, on which the
volume form is one, the value `∑ i, B (α bᵢ) (β bᵢ)`: the inner product of `α` and `β`. -/
theorem wedgeOne_hodgeStar_apply_basis {V₁ V₂ V₃ : Type*} [NormedAddCommGroup V₁]
    [NormedSpace ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [NormedAddCommGroup V₃]
    [NormedSpace ℝ V₃] (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃)
    (α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V₁)
    (β : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V₂) :
    wedgeOne I B α (hodgeStar g o 2 β) x ![b 0, b 1, b 2] =
      ∑ i, B (α x ![b i]) (β x ![b i]) := by
  have e1 : hodgeStar g o 2 β x ![b 1, b 2] = β x ![b 0] :=
    hodgeStar_one_form_apply_basis g o h3 b hb ho β 0
  have e2 : hodgeStar g o 2 β x ![b 2, b 0] = β x ![b 1] :=
    hodgeStar_one_form_apply_basis g o h3 b hb ho β 1
  have e3 : hodgeStar g o 2 β x ![b 0, b 1] = β x ![b 2] :=
    hodgeStar_one_form_apply_basis g o h3 b hb ho β 2
  have e2' : hodgeStar g o 2 β x ![b 0, b 2] = -β x ![b 1] :=
    (ContinuousAlternatingMap.map_vec2_swap (W := E)
      (show E [⋀^Fin 2]→L[ℝ] V₂ from hodgeStar g o 2 β x) (b 2) (b 0)).trans
      (congrArg Neg.neg e2)
  rw [wedgeOne_apply_two, e1, e2', e3, Fin.sum_univ_three, map_neg, sub_neg_eq_add]

/-- On an oriented Riemannian three-manifold, a one-form `a` with purely imaginary values
satisfies `a ∧ ⋆a = -⟨a, a⟩ vol`, the product being that of complex numbers: on an orthonormal
positively oriented basis `b₀, b₁, b₂` of a tangent space the value of `a ∧ ⋆a` is
`-∑ i, ‖a bᵢ‖ ^ 2`. -/
theorem wedgeOne_hodgeStar_self_of_re_eq_zero
    (a : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℂ) (ha : ∀ i, (a x ![b i]).re = 0) :
    wedgeOne I (ContinuousLinearMap.mul ℝ ℂ) a (hodgeStar g o 2 a) x ![b 0, b 1, b 2] =
      -((∑ i, ‖a x ![b i]‖ ^ 2 : ℝ) : ℂ) := by
  have key : ∀ z : ℂ, z.re = 0 → z * z = -((‖z‖ ^ 2 : ℝ) : ℂ) := fun z hz => by
    have h1 : z = (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hz]
    have h2 : ‖z‖ ^ 2 = z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hz]
      ring
    rw [h2]
    conv_lhs => rw [h1]
    push_cast
    linear_combination ((z.im : ℂ) ^ 2) * Complex.I_mul_I
  rw [wedgeOne_hodgeStar_apply_basis g o h3 b hb ho]
  simp only [ContinuousLinearMap.mul_apply']
  rw [Complex.ofReal_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => key _ (ha i)

end Three

section Involution

variable (h3 : finrank ℝ E = 3)

include h3

/-- On an oriented Riemannian three-manifold the Hodge star of the Hodge star of a one-form is
the form itself. -/
theorem hodgeStar_hodgeStar_one_form (a : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V) :
    hodgeStar g o 1 (hodgeStar g o 2 a) = a := by
  funext x
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : Fact (finrank ℝ (TangentSpace I x) = 3) := ⟨h3⟩
  have := (_root_.Orientation.reindex ℝ (TangentSpace I x) (finCongr h3)
    (o.toFun x)).hodgeStar_hodgeStar_one_form (a x)
  rw [_root_.Orientation.hodgeStar_reindex, _root_.Orientation.hodgeStar_reindex] at this
  exact this

/-- On an oriented Riemannian three-manifold the Hodge star of the Hodge star of a two-form is
the form itself. -/
theorem hodgeStar_hodgeStar_two_form (a : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] V) :
    hodgeStar g o 2 (hodgeStar g o 1 a) = a := by
  funext x
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : Fact (finrank ℝ (TangentSpace I x) = 3) := ⟨h3⟩
  have := (_root_.Orientation.reindex ℝ (TangentSpace I x) (finCongr h3)
    (o.toFun x)).hodgeStar_hodgeStar_two_form (a x)
  rw [_root_.Orientation.hodgeStar_reindex, _root_.Orientation.hodgeStar_reindex] at this
  exact this

/-- On an oriented Riemannian three-manifold the Hodge star of the Hodge star of a three-form
is the form itself. -/
theorem hodgeStar_hodgeStar_three_form (a : (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] V) :
    hodgeStar g o 3 (hodgeStar g o 0 a) = a := by
  funext x
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : Fact (finrank ℝ (TangentSpace I x) = 3) := ⟨h3⟩
  have := (_root_.Orientation.reindex ℝ (TangentSpace I x) (finCongr h3)
    (o.toFun x)).hodgeStar_hodgeStar_three_form (a x)
  rw [_root_.Orientation.hodgeStar_reindex, _root_.Orientation.hodgeStar_reindex] at this
  exact this

/-- On an oriented Riemannian three-manifold the Hodge star of the Hodge star of a function is
the function itself. -/
theorem hodgeStar_hodgeStar_zero_form (a : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] V) :
    hodgeStar g o 0 (hodgeStar g o 3 a) = a := by
  funext x
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : Fact (finrank ℝ (TangentSpace I x) = 3) := ⟨h3⟩
  have := (_root_.Orientation.reindex ℝ (TangentSpace I x) (finCongr h3)
    (o.toFun x)).hodgeStar_hodgeStar_zero_form (a x)
  rw [_root_.Orientation.hodgeStar_reindex, _root_.Orientation.hodgeStar_reindex] at this
  exact this

end Involution

/-! ### Euclidean three-space -/

section Euclidean

/-- The flat Riemannian metric of an inner product space `F`, as a smooth metric on the manifold
`F`: on each tangent space, which is `F` itself, it is the inner product of `F` (Mathlib's
`riemannianMetricVectorSpace`, read as a smooth metric). -/
noncomputable def flatMetric (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (fun x : F => TangentSpace 𝓘(ℝ, F) x) :=
  { riemannianMetricVectorSpace F with
    contMDiff := (riemannianMetricVectorSpace F).contMDiff.of_le le_top }

/-- The flat metric is the inner product on every tangent space. -/
theorem flatMetric_inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (x u v : F) : (flatMetric F).inner x u v = inner ℝ u v :=
  rfl

/-- On an inner product space with its flat metric and a constant orientation, the Hodge star of
a smooth form is smooth. -/
theorem IsSmoothForm.hodgeStar_flat {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (o₀ : _root_.Orientation ℝ F (Fin (finrank ℝ F)))
    {η : (x : F) → TangentSpace 𝓘(ℝ, F) x [⋀^Fin k]→L[ℝ] V} (h : IsSmoothForm 𝓘(ℝ, F) η) :
    IsSmoothForm 𝓘(ℝ, F) (hodgeStar (flatMetric F) (Orientation.ofModel 𝓘(ℝ, F) o₀) l η) := by
  by_cases hlk : l + k = finrank ℝ F
  · have h := (isSmoothForm_self_iff (E := F) (V := V) (k := k) η).mp h
    refine (isSmoothForm_self_iff (E := F) (V := V) (k := l) _).mpr ?_
    let _ : Bundle.RiemannianBundle (fun x : F => TangentSpace 𝓘(ℝ, F) x) :=
      ⟨(flatMetric F).toRiemannianMetric⟩
    have : Fact (finrank ℝ (TangentSpace 𝓘(ℝ, F) (0 : F)) = finrank ℝ F) := ⟨rfl⟩
    have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, F) (0 : F)) :=
      inferInstanceAs (FiniteDimensional ℝ F)
    have key : ∀ x : F, hodgeStar (flatMetric F) (Orientation.ofModel 𝓘(ℝ, F) o₀) l η x =
        (k.factorial : ℝ)⁻¹ • ∑ f : Fin k → Fin (finrank ℝ (TangentSpace 𝓘(ℝ, F) (0 : F))),
          ((_root_.Orientation.volumeFormL (W := TangentSpace 𝓘(ℝ, F) (0 : F)) o₀
            hlk).iteratedCurryLeft
              (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, F) (0 : F)) ∘ f)).smulRight
            (η x (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, F) (0 : F)) ∘ f)) :=
      fun x => dif_pos hlk
    have h2 := (ContinuousAlternatingMap.contDiff_sum_smulRight_apply (W := F) (V := V)
      (Finset.univ : Finset (Fin k → Fin (finrank ℝ (TangentSpace 𝓘(ℝ, F) (0 : F)))))
      (fun f => (_root_.Orientation.volumeFormL (W := TangentSpace 𝓘(ℝ, F) (0 : F)) o₀
            hlk).iteratedCurryLeft
              (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, F) (0 : F)) ∘ f))
      (fun f => stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, F) (0 : F)) ∘ f) h).const_smul
      ((k.factorial : ℝ)⁻¹)
    exact contDiffOn_univ.mp (h2.contDiffOn.congr fun x _ => key x)
  · rw [hodgeStar_of_ne _ _ hlk]
    exact isSmoothForm_zero

/-- The standard orientation of Euclidean three-space is the orientation of the standard
basis. -/
theorem euclidean_three_reindex (x : EuclideanSpace ℝ (Fin 3)) :
    _root_.Orientation.reindex ℝ (TangentSpace (𝓡 3) x)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)))
        ((Orientation.euclidean 3).toFun x) =
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation := by
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  change _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3)) (finCongr h3)
    (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3)) (finCongr h3).symm _) = _
  rw [← _root_.Orientation.reindex_symm, Equiv.apply_symm_apply]

/-- The standard basis of Euclidean three-space consists of the vectors with one coordinate equal
to one and the others zero. -/
theorem euclidean_three_basis (j : Fin 3) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis j = EuclideanSpace.single j (1 : ℝ) := by
  simp

/-- On Euclidean three-space, with its flat metric and its standard orientation, the Hodge star
of a one-form is evaluation on the cross product: `(⋆a) (u, v) = a (u × v)`; in particular
`⋆dx = dy ∧ dz`. -/
theorem hodgeStar_one_form_euclidean
    (a : (x : EuclideanSpace ℝ (Fin 3)) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] V)
    (x u v : EuclideanSpace ℝ (Fin 3)) :
    hodgeStar (flatMetric (EuclideanSpace ℝ (Fin 3))) (Orientation.euclidean 3) 2 a x ![u, v] =
      a x ![WithLp.toLp 2 (crossProduct u.ofLp v.ofLp)] := by
  have h := hodgeStar_one_form_apply_eq_crossProduct (flatMetric (EuclideanSpace ℝ (Fin 3)))
    (Orientation.euclidean 3) finrank_euclideanSpace_fin (x := x)
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (fun i j => (EuclideanSpace.basisFun (Fin 3) ℝ).inner_eq_ite i j)
    (euclidean_three_reindex x) a u v
  rw [h]
  rfl

/-- On Euclidean three-space the Hodge star of a one-form `a` is the two-form with
`(⋆a) (eᵢ₊₁, eᵢ₊₂) = a eᵢ` on the standard basis, indices modulo three; in particular
`⋆dx₀ = dx₁ ∧ dx₂`. -/
theorem hodgeStar_one_form_euclidean_basis
    (a : (x : EuclideanSpace ℝ (Fin 3)) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] V)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    hodgeStar (flatMetric (EuclideanSpace ℝ (Fin 3))) (Orientation.euclidean 3) 2 a x
        ![EuclideanSpace.single (i + 1) 1, EuclideanSpace.single (i + 2) 1] =
      a x ![EuclideanSpace.single i 1] := by
  have h := hodgeStar_one_form_apply_basis (flatMetric (EuclideanSpace ℝ (Fin 3)))
    (Orientation.euclidean 3) finrank_euclideanSpace_fin (x := x)
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (fun i j => (EuclideanSpace.basisFun (Fin 3) ℝ).inner_eq_ite i j)
    (euclidean_three_reindex x) a i
  rw [← euclidean_three_basis, ← euclidean_three_basis, ← euclidean_three_basis]
  exact h

/-- On Euclidean three-space the Hodge star of a two-form `β` is the one-form with
`(⋆β) eᵢ = β (eᵢ₊₁, eᵢ₊₂)` on the standard basis, indices modulo three; in particular
`⋆(dx₁ ∧ dx₂) = dx₀`. -/
theorem hodgeStar_two_form_euclidean
    (β : (x : EuclideanSpace ℝ (Fin 3)) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] V)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    hodgeStar (flatMetric (EuclideanSpace ℝ (Fin 3))) (Orientation.euclidean 3) 1 β x
        ![EuclideanSpace.single i 1] =
      β x ![EuclideanSpace.single (i + 1) 1, EuclideanSpace.single (i + 2) 1] := by
  have h := hodgeStar_two_form_apply_basis (flatMetric (EuclideanSpace ℝ (Fin 3)))
    (Orientation.euclidean 3) finrank_euclideanSpace_fin (x := x)
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (fun i j => (EuclideanSpace.basisFun (Fin 3) ℝ).inner_eq_ite i j)
    (euclidean_three_reindex x) β i
  rw [← euclidean_three_basis, ← euclidean_three_basis, ← euclidean_three_basis]
  exact h

/-- On Euclidean three-space the Hodge star of a three-form `b` is the function
`b (e₀, e₁, e₂)`: the Hodge star of the volume form is the constant one. -/
theorem hodgeStar_three_form_euclidean
    (b : (x : EuclideanSpace ℝ (Fin 3)) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] V)
    (x : EuclideanSpace ℝ (Fin 3)) :
    hodgeStar (flatMetric (EuclideanSpace ℝ (Fin 3))) (Orientation.euclidean 3) 0 b x ![] =
      b x ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] := by
  have h := hodgeStar_three_form_apply_basis (flatMetric (EuclideanSpace ℝ (Fin 3)))
    (Orientation.euclidean 3) finrank_euclideanSpace_fin (x := x)
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (fun i j => (EuclideanSpace.basisFun (Fin 3) ℝ).inner_eq_ite i j)
    (euclidean_three_reindex x) b
  rw [← euclidean_three_basis, ← euclidean_three_basis, ← euclidean_three_basis]
  exact h

/-- On Euclidean three-space the Hodge star of a function `f` is the three-form with value `f`
on the standard basis: `⋆1` is the volume form. -/
theorem hodgeStar_zero_form_euclidean
    (f : (x : EuclideanSpace ℝ (Fin 3)) → TangentSpace (𝓡 3) x [⋀^Fin 0]→L[ℝ] V)
    (x : EuclideanSpace ℝ (Fin 3)) :
    hodgeStar (flatMetric (EuclideanSpace ℝ (Fin 3))) (Orientation.euclidean 3) 3 f x
        ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] =
      f x ![] := by
  have h := hodgeStar_zero_form_apply_basis (flatMetric (EuclideanSpace ℝ (Fin 3)))
    (Orientation.euclidean 3) finrank_euclideanSpace_fin (x := x)
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (fun i j => (EuclideanSpace.basisFun (Fin 3) ℝ).inner_eq_ite i j)
    (euclidean_three_reindex x) f
  rw [← euclidean_three_basis, ← euclidean_three_basis, ← euclidean_three_basis]
  exact h

/-- On Euclidean three-space, with its flat metric and its standard orientation, the Hodge star
of a smooth form is smooth. -/
theorem IsSmoothForm.hodgeStar_euclidean
    {η : (x : EuclideanSpace ℝ (Fin 3)) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] V}
    (h : IsSmoothForm (𝓡 3) η) :
    IsSmoothForm (𝓡 3)
      (hodgeStar (flatMetric (EuclideanSpace ℝ (Fin 3))) (Orientation.euclidean 3) l η) :=
  h.hodgeStar_flat _

/-- The coordinate one-form `dxᵢ` on Euclidean three-space: at every point, the linear form
taking a tangent vector to its coordinate of index `i`. -/
noncomputable def coordinateForm (i : Fin 3) :
    (x : EuclideanSpace ℝ (Fin 3)) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ := fun _ =>
  ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ (0 : Fin 1)
    (EuclideanSpace.proj i)

/-- On Euclidean three-space `⋆dx₀ = dx₁ ∧ dx₂`: the Hodge star of the first coordinate form
takes the value one on the second and third vectors of the standard basis. -/
theorem hodgeStar_coordinateForm_zero :
    hodgeStar (flatMetric (EuclideanSpace ℝ (Fin 3))) (Orientation.euclidean 3) 2
      (coordinateForm 0) 0 ![EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] = 1 :=
  (hodgeStar_one_form_euclidean (coordinateForm 0) 0 _ _).trans (by
    change EuclideanSpace.proj (0 : Fin 3) _ = 1
    simp [cross_apply])

/-- On Euclidean three-space `⋆dx₁ = dx₂ ∧ dx₀`: the Hodge star of the second coordinate form
takes the value minus one on the first and third vectors of the standard basis. -/
theorem hodgeStar_coordinateForm_one :
    hodgeStar (flatMetric (EuclideanSpace ℝ (Fin 3))) (Orientation.euclidean 3) 2
      (coordinateForm 1) 0 ![EuclideanSpace.single 0 1, EuclideanSpace.single 2 1] = -1 :=
  (hodgeStar_one_form_euclidean (coordinateForm 1) 0 _ _).trans (by
    change EuclideanSpace.proj (1 : Fin 3) _ = -1
    simp [cross_apply])

end Euclidean

/-! ### The flat torus -/

section FlatTorus

variable {d : ℕ}

/-- On the flat torus `ℝᵈ / ℤᵈ`, a compact Riemannian manifold, the Hodge star commutes with the
pull-back to `ℝᵈ`: the Hodge star of a form on the torus, for the flat metric and the standard
orientation, pulls back to the Hodge star on Euclidean space of the pulled-back form. -/
theorem FlatTorus.pullback_hodgeStar
    (η : (q : FlatTorus d) → TangentSpace (𝓡 d) q [⋀^Fin k]→L[ℝ] V) :
    FlatTorus.pullback (hodgeStar (FlatTorus.metric d) (FlatTorus.orientation d) l η) =
      hodgeStar (flatMetric (EuclideanSpace ℝ (Fin d))) (Orientation.euclidean d) l
        (FlatTorus.pullback η) :=
  rfl

/-- On the flat torus the Hodge star of a smooth form is smooth. -/
theorem IsSmoothForm.hodgeStar_flatTorus
    {η : (q : FlatTorus d) → TangentSpace (𝓡 d) q [⋀^Fin k]→L[ℝ] V}
    (h : IsSmoothForm (𝓡 d) η) :
    IsSmoothForm (𝓡 d) (hodgeStar (FlatTorus.metric d) (FlatTorus.orientation d) l η) := by
  rw [FlatTorus.isSmoothForm_iff, FlatTorus.pullback_hodgeStar]
  have h1 : IsSmoothForm (𝓡 d) (FlatTorus.pullback η) :=
    (isSmoothForm_self_iff (E := EuclideanSpace ℝ (Fin d)) (V := V) (k := k) _).mpr
      ((FlatTorus.isSmoothForm_iff η).mp h)
  exact (isSmoothForm_self_iff (E := EuclideanSpace ℝ (Fin d)) (V := V) (k := l) _).mp
    (h1.hodgeStar_flat _)

/-- On the flat three-torus the Hodge star of a one-form `a` is the two-form with
`(⋆a) (eᵢ₊₁, eᵢ₊₂) = a eᵢ` on the standard basis of the tangent space at every point, indices
modulo three. -/
theorem hodgeStar_one_form_flatTorus_basis
    (a : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] V) (q : FlatTorus 3)
    (i : Fin 3) :
    hodgeStar (FlatTorus.metric 3) (FlatTorus.orientation 3) 2 a q
        ![EuclideanSpace.single (i + 1) 1, EuclideanSpace.single (i + 2) 1] =
      a q ![EuclideanSpace.single i 1] := by
  obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective q
  exact hodgeStar_one_form_euclidean_basis (FlatTorus.pullback a) z i

/-- On the flat three-torus the Hodge star of a three-form `b` is the function
`b (e₀, e₁, e₂)`. -/
theorem hodgeStar_three_form_flatTorus
    (b : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 3]→L[ℝ] V) (q : FlatTorus 3) :
    hodgeStar (FlatTorus.metric 3) (FlatTorus.orientation 3) 0 b q ![] =
      b q ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] := by
  obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective q
  exact hodgeStar_three_form_euclidean (FlatTorus.pullback b) z

end FlatTorus

/-! ### The half-turn manifold -/

section HalfTurn

/-- On the half-turn manifold `ℝ³ / ⟨ℤ³, (x, y, z) ↦ (x + 1/2, -y, -z)⟩`, a compact flat
three-manifold whose tangent frames turn by a half turn along a loop, the Hodge star commutes
with the pull-back to `ℝ³`: the Hodge star of a form on the manifold, for the flat metric and
the standard orientation, pulls back to the Hodge star on Euclidean space of the pulled-back
form. -/
theorem HalfTurn.pullback_hodgeStar
    (η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin k]→L[ℝ] V) :
    HalfTurn.pullback (hodgeStar HalfTurn.metric HalfTurn.orientation l η) =
      hodgeStar (flatMetric (EuclideanSpace ℝ (Fin 3))) (Orientation.euclidean 3) l
        (HalfTurn.pullback η) := by
  funext z
  let _ : Bundle.RiemannianBundle (fun x : EuclideanSpace ℝ (Fin 3) => TangentSpace (𝓡 3) x) :=
    ⟨(flatMetric (EuclideanSpace ℝ (Fin 3))).toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace (𝓡 3) z) = finrank ℝ (EuclideanSpace ℝ (Fin 3))) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 3) z) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
  have key : ∀ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      HalfTurn.IsDeckLinear L → ∀ α : TangentSpace (𝓡 3) z [⋀^Fin k]→L[ℝ] V,
      (((Orientation.euclidean 3).toFun z).hodgeStar l α).compContinuousLinearMap L =
        ((Orientation.euclidean 3).toFun z).hodgeStar l (α.compContinuousLinearMap L) := by
    rintro L (rfl | rfl) α
    · rfl
    · let φ : TangentSpace (𝓡 3) z ≃ₗᵢ[ℝ] TangentSpace (𝓡 3) z :=
        LinearEquiv.isometryOfInner HalfTurn.rot.toLinearEquiv
          (fun u v => HalfTurn.rot.inner_map_map u v)
      exact _root_.Orientation.hodgeStar_compContinuousLinearMap _ φ
        (by
          change 0 < LinearMap.det (HalfTurn.rot.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _)
          rw [HalfTurn.det_rot]
          exact one_pos) α
  exact key _ (HalfTurn.isDeckLinear_mfderiv_proj z) (η (HalfTurn.proj z))

/-- On the half-turn manifold the Hodge star commutes with the pull-back to the three-torus
along the double cover. -/
theorem HalfTurn.toTorus_hodgeStar
    (η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin k]→L[ℝ] V) :
    HalfTurn.toTorus (hodgeStar HalfTurn.metric HalfTurn.orientation l η) =
      hodgeStar (FlatTorus.metric 3) (FlatTorus.orientation 3) l (HalfTurn.toTorus η) := by
  apply FlatTorus.pullback_injective
  rw [HalfTurn.pullback_toTorus, HalfTurn.pullback_hodgeStar, FlatTorus.pullback_hodgeStar,
    HalfTurn.pullback_toTorus]

/-- On the half-turn manifold the Hodge star of a smooth form is smooth. -/
theorem IsSmoothForm.hodgeStar_halfTurn
    {η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin k]→L[ℝ] V}
    (h : IsSmoothForm (𝓡 3) η) :
    IsSmoothForm (𝓡 3) (hodgeStar HalfTurn.metric HalfTurn.orientation l η) := by
  rw [HalfTurn.isSmoothForm_iff, HalfTurn.pullback_hodgeStar]
  have h1 : IsSmoothForm (𝓡 3) (HalfTurn.pullback η) :=
    (isSmoothForm_self_iff (E := EuclideanSpace ℝ (Fin 3)) (V := V) (k := k) _).mpr
      ((HalfTurn.isSmoothForm_iff η).mp h)
  exact (isSmoothForm_self_iff (E := EuclideanSpace ℝ (Fin 3)) (V := V) (k := l) _).mp
    (h1.hodgeStar_flat _)

/-- On the half-turn manifold the Hodge star of a one-form `a` is the two-form with
`(⋆a) (eᵢ₊₁, eᵢ₊₂) = a eᵢ` on the standard basis of the tangent space at every point, indices
modulo three. -/
theorem hodgeStar_one_form_halfTurn_basis
    (a : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 1]→L[ℝ] V) (Q : HalfTurn) (i : Fin 3) :
    hodgeStar HalfTurn.metric HalfTurn.orientation 2 a Q
        ![EuclideanSpace.single (i + 1) 1, EuclideanSpace.single (i + 2) 1] =
      a Q ![EuclideanSpace.single i 1] :=
  hodgeStar_one_form_euclidean_basis (fun _ => a Q) 0 i

/-- On the half-turn manifold the Hodge star of a three-form `b` is the function
`b (e₀, e₁, e₂)`. -/
theorem hodgeStar_three_form_halfTurn
    (b : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 3]→L[ℝ] V) (Q : HalfTurn) :
    hodgeStar HalfTurn.metric HalfTurn.orientation 0 b Q ![] =
      b Q ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] :=
  hodgeStar_three_form_euclidean (fun _ => b Q) 0

end HalfTurn

end Manifold
