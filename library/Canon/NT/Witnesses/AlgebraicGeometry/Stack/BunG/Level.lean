import Canon.AlgebraicGeometry.Stack.BunG.Level
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.RingTheory.Flat.Localization

noncomputable section

open HopfAlgebra TensorProduct
open AlgebraicGeometry CategoryTheory

namespace NT.Witnesses.AlgebraicGeometry.Stack.BunG.Level

section GL2

variable (k : Type) [CommRing k]

/-- The determinant `x₀₀ x₁₁ - x₀₁ x₁₀` of the generic `2 × 2` matrix. -/
def det :
    MvPolynomial (Fin 2 × Fin 2) k :=
  MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
    MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0)

/-- The coordinate ring `k[GL₂]`: the polynomial ring in `x₀₀, x₀₁, x₁₀, x₁₁` with `det` inverted.
We make it a `def` to hide the module instance that localizations carry, which does not agree
reducibly with `Algebra.toModule`; the only `Module k` left is the one from the algebra. -/
def GL2 :=
  Localization.Away <| det k

instance : CommRing (GL2 k) :=
  inferInstanceAs (CommRing <| Localization.Away (det k))

instance :
    Algebra (MvPolynomial (Fin 2 × Fin 2) k) (GL2 k) :=
  inferInstanceAs (Algebra _ <| Localization.Away (det k))

instance :
    IsLocalization.Away (det k) (GL2 k) :=
  inferInstanceAs (IsLocalization.Away (det k) <| Localization.Away (det k))

instance : Algebra k (GL2 k) :=
  ((algebraMap (MvPolynomial (Fin 2 × Fin 2) k)
    (GL2 k)).comp (algebraMap k _)).toAlgebra

instance :
    IsScalarTower k (MvPolynomial (Fin 2 × Fin 2) k) (GL2 k) :=
  .of_algebraMap_eq fun _ ↦ rfl

variable {k}

/-- The coordinate function `x_{ij}` on `GL₂`. -/
def x (m n : Fin 2) : GL2 k :=
  algebraMap (MvPolynomial (Fin 2 × Fin 2) k) (GL2 k) <| MvPolynomial.X (m, n)

/-- The inverse of the determinant in `k[GL₂]`. -/
def dinv : GL2 k :=
  IsLocalization.Away.invSelf <| det k

lemma algebraMap_det :
    algebraMap _ (GL2 k) (det k) =
      x 0 0 * x 1 1 - x 0 1 * x 1 0 := by
  simp only [det, map_sub, map_mul]
  rfl

lemma det_mul_dinv : (x 0 0 * x 1 1 - x 0 1 * x 1 0) * (dinv : GL2 k) = 1 :=
  calc (x 0 0 * x 1 1 - x 0 1 * x 1 0) * (dinv : GL2 k)
      = algebraMap _ (GL2 k) (det k) * dinv := by rw [algebraMap_det]
    _ = 1 := IsLocalization.Away.mul_invSelf (det k)

lemma algHom_ext {A : Type*} [CommRing A] [Algebra k A] {φ ψ : GL2 k →ₐ[k] A}
    (agree : ∀ r s, φ (x r s) = ψ (x r s)) : φ = ψ := by
  -- the two maps agree on the polynomial ring, hence on its localization
  have onPoly : φ.comp (IsScalarTower.toAlgHom k (MvPolynomial (Fin 2 × Fin 2) k) (GL2 k)) =
      ψ.comp (IsScalarTower.toAlgHom k (MvPolynomial (Fin 2 × Fin 2) k) (GL2 k)) :=
    MvPolynomial.algHom_ext fun (s : Fin 2 × Fin 2) => agree s.1 s.2
  refine AlgHom.coe_ringHom_injective
    (IsLocalization.ringHom_ext (Submonoid.powers (det k)) ?_)
  exact congrArg AlgHom.toRingHom onPoly

/-- A `2 × 2` array `M` in a `k`-algebra `A` with invertible determinant gives the `k`-algebra
map `k[GL₂] → A` with `x_{ij} ↦ M i j`. -/
def liftGL2 {A : Type*} [CommRing A] [Algebra k A] (M : Fin 2 → Fin 2 → A)
    (hM : IsUnit (M 0 0 * M 1 1 - M 0 1 * M 1 0)) : GL2 k →ₐ[k] A :=
  IsLocalization.Away.liftAlgHom (det k) (f := MvPolynomial.aeval fun s => M s.1 s.2)
    (by
      simp only [det, map_sub, map_mul, MvPolynomial.aeval_X]
      exact hM)

@[simp]
lemma liftGL2_x {A : Type*} [CommRing A] [Algebra k A] (M : Fin 2 → Fin 2 → A)
    (hM : IsUnit (M 0 0 * M 1 1 - M 0 1 * M 1 0)) (r s : Fin 2) :
    liftGL2 M hM (x r s : GL2 k) = M r s := by
  simp [x, liftGL2]

variable (k) in
/-- The left inclusion `a ↦ a ⊗ 1` into the tensor square. -/
abbrev iL :
    GL2 k →ₐ[k] GL2 k ⊗[k] GL2 k :=
  Algebra.TensorProduct.includeLeft
variable (k) in
/-- The right inclusion `b ↦ 1 ⊗ b` into the tensor square. -/
abbrev iR :
    GL2 k →ₐ[k] GL2 k ⊗[k] GL2 k :=
  Algebra.TensorProduct.includeRight

lemma tmul_eq (g h : GL2 k) : g ⊗ₜ[k] h = iL k g * iR k h := by
  symm
  simp

lemma isUnit_comul :
    IsUnit ((∑ m, x 0 m ⊗ₜ[k] x m 0) * (∑ m, x 1 m ⊗ₜ[k] x m 1) -
      (∑ m, x 0 m ⊗ₜ[k] x m 1) * (∑ m, x 1 m ⊗ₜ[k] x m 0) : GL2 k ⊗[k] GL2 k) := by
  -- the determinant is multiplicative, so `det⁻¹ ⊗ det⁻¹` is the inverse
  have left := congrArg (iL k) (det_mul_dinv (k := k))
  have right := congrArg (iR k) (det_mul_dinv (k := k))
  simp only [map_mul, map_sub, map_one] at left right
  apply IsUnit.of_mul_eq_one (iL k dinv * iR k dinv)
  simp only [tmul_eq, Fin.sum_univ_two]
  linear_combination
    ((iL k (x 0 0) * iL k (x 1 1) - iL k (x 0 1) * iL k (x 1 0)) * iL k dinv) * right + left

/-- Comultiplication on `k[GL₂]`, dual to the matrix product: `x_{ij} ↦ ∑_l x_{il} ⊗ x_{lj}`. -/
def comulGL2 :
    GL2 k →ₐ[k] GL2 k ⊗[k] GL2 k :=
  liftGL2 (fun r s => ∑ m, x r m ⊗ₜ x m s) isUnit_comul

/-- Counit on `k[GL₂]`, evaluation at the identity matrix: `x_{ij} ↦ δ_{ij}`. -/
def counitGL2 : GL2 k →ₐ[k] k :=
  liftGL2 (fun r s => if r = s then 1 else 0) (by simp)

instance : Bialgebra k (GL2 k) :=
  Bialgebra.ofAlgHom comulGL2 counitGL2
    (algHom_ext fun r s => by
      simp [Fin.sum_univ_two, comulGL2, tmul_add, add_tmul]
      abel)
    (algHom_ext fun r s => by
      fin_cases r <;> fin_cases s <;> simp [counitGL2, comulGL2, Fin.sum_univ_two])
    (algHom_ext fun r s => by
      fin_cases r <;> fin_cases s <;> simp [counitGL2, comulGL2, Fin.sum_univ_two])

lemma comulAlgHom_eq : Bialgebra.comulAlgHom k (GL2 k) = comulGL2 := by
  refine AlgHom.ext fun a => ?_
  rfl

lemma counitAlgHom_eq : Bialgebra.counitAlgHom k (GL2 k) = counitGL2 := by
  refine AlgHom.ext fun a => ?_
  rfl

lemma comul_x (r s : Fin 2) :
    Bialgebra.comulAlgHom k (GL2 k) (x r s) = ∑ m, x r m ⊗ₜ x m s := by
  rw [comulAlgHom_eq]
  exact liftGL2_x _ _ r s

lemma counit_x (r s : Fin 2) :
    Bialgebra.counitAlgHom k (GL2 k) (x r s) = if r = s then 1 else 0 := by
  rw [counitAlgHom_eq]
  exact liftGL2_x _ _ r s

/-- The antipode, dual to matrix inversion: `det⁻¹` times the adjugate matrix. -/
def antipodeGL2 :
    GL2 k →ₐ[k] GL2 k :=
  liftGL2
    ![![x 1 1 * dinv, -x 0 1 * dinv],
      ![-x 1 0 * dinv, x 0 0 * dinv]]
    (IsUnit.of_mul_eq_one
      (x 0 0 * x 1 1 - x 0 1 * x 1 0) (by
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        linear_combination (1 + (x 0 0 * x 1 1 - x 0 1 * x 1 0) * dinv) * det_mul_dinv (k := k)))

instance : HopfAlgebra k (GL2 k) :=
  HopfAlgebra.ofAlgHom antipodeGL2
    (algHom_ext fun r s => by
      rw [AlgHom.comp_apply, comul_x]
      rw [AlgHom.comp_apply, counit_x]
      fin_cases r <;> fin_cases s <;>
        simp [antipodeGL2, Fin.sum_univ_two] <;>
        first | linear_combination det_mul_dinv (k := k) | ring1)
    (algHom_ext fun r s => by
      rw [AlgHom.comp_apply, comul_x]
      rw [AlgHom.comp_apply, counit_x]
      fin_cases r <;> fin_cases s <;>
        simp [antipodeGL2, Fin.sum_univ_two] <;>
        first | linear_combination det_mul_dinv (k := k) | ring1)

lemma point_ext {R : Type*} [CommRing R] [Algebra k R] {a b : Points k (GL2 k) R}
    (agree : ∀ r s, a.val.ofConv (x r s) = b.val.ofConv (x r s)) : a = b := by
  refine Units.ext ?_
  exact WithConv.ofConv_injective (algHom_ext agree)

lemma mul_val {R : Type*} [CommRing R] [Algebra k R] (a b : Points k (GL2 k) R) (r s : Fin 2) :
    (a * b).val.ofConv (x r s) = ∑ m, a.val.ofConv (x r m) * b.val.ofConv (x m s) := by
  rw [Units.val_mul]
  rw [AlgHom.convMul_def]
  simp only [comul_x, AlgHom.comp_apply, map_sum, Algebra.TensorProduct.lmul'_apply_tmul,
    Algebra.TensorProduct.map_tmul]

lemma ofAlgHom_val {R : Type*} [CommRing R] [Algebra k R] (φ : GL2 k →ₐ[k] R) (a : GL2 k) :
    (Points.ofAlgHom k (GL2 k) φ).val.ofConv a = φ a := rfl

/-- The root `e₁ - e₂` as a functional on `ℤ²`. -/
abbrev αGL :
    Module.Dual ℤ (ℤ × ℤ) :=
  LinearMap.fst ℤ ℤ ℤ - LinearMap.snd ℤ ℤ ℤ

/-- The root datum of `GL₂`. Cocharacters are `Y = ℤ²` and characters `X = Hom(ℤ², ℤ)`; the roots
are `±(e₁ - e₂)` and the coroots `±(1, -1)`, with `true` indexing the sign `+`. -/
def gl2Datum :
    RootPairing Bool ℤ (Module.Dual ℤ (ℤ × ℤ)) (ℤ × ℤ) where
  toLinearMap := LinearMap.id
  isPerfPair_toLinearMap :=
    LinearMap.IsPerfPair.id
  root := ⟨fun s => if s then αGL else -αGL, by
    intro s t hst
    cases s <;> cases t <;>
      first | rfl | (have := LinearMap.congr_fun hst (1, 0); simp at this)⟩
  coroot := ⟨fun s => if s then (1, -1) else (-1, 1), by
    intro s t hst
    cases s <;> cases t <;> simp_all⟩
  root_coroot_two s := by cases s <;> rfl
  reflectionPerm := fun _ => Equiv.swap true false
  reflectionPerm_root s t := by
    cases s <;> cases t <;> ext <;> simp <;> rfl
  reflectionPerm_coroot s t := by
    cases s <;> cases t <;> simp <;> rfl

/-- The base of the root datum whose only simple root is `e₁ - e₂`. -/
def gl2Base : gl2Datum.Base where
  support := {true}
  linearIndepOn_root := by
    simpa using LinearIndepOn.singleton (i := true) (v := gl2Datum.root) (R := ℤ)
      (gl2Datum.ne_zero true)
  linearIndepOn_coroot := by
    simpa using LinearIndepOn.singleton (i := true) (v := gl2Datum.coroot) (R := ℤ)
      (gl2Datum.ne_zero' true)
  root_mem_or_neg_mem s := by
    cases s
    · right
      simpa [gl2Datum] using AddSubmonoid.subset_closure
        (Set.mem_image_of_mem gl2Datum.root
          (by simp : true ∈ (({true} : Finset Bool) : Set Bool)))
    · left
      exact AddSubmonoid.subset_closure ⟨true, Finset.mem_singleton_self true, rfl⟩
  coroot_mem_or_neg_mem s := by
    cases s
    · right
      have flip : -gl2Datum.coroot false = gl2Datum.coroot true := by
        show -((-1 : ℤ), (1 : ℤ)) = ((1 : ℤ), (-1 : ℤ))
        simp
      rw [flip]
      exact AddSubmonoid.subset_closure ⟨true, Finset.mem_singleton_self true, rfl⟩
    · left
      exact AddSubmonoid.subset_closure ⟨true, Finset.mem_singleton_self true, rfl⟩

lemma gl2Base_isPos_iff (c : Bool) : gl2Base.IsPos c ↔ c = true := by
  have hpos : gl2Base.IsPos true :=
    RootPairing.Base.isPos_of_mem_support <| by
      simp only [gl2Base, Finset.mem_singleton]
  cases c
  · constructor
    · intro hneg
      refine absurd hpos ((RootPairing.Base.IsPos.neg_iff_not gl2Base true).mp ?_)
      exact hneg
    · intro h
      exact absurd h (by decide)
  · exact ⟨fun _ => rfl, fun _ => hpos⟩

/-- The first coordinate character `e₁`. -/
abbrev e₁ :
    Module.Dual ℤ (ℤ × ℤ) :=
  LinearMap.fst ℤ ℤ ℤ
/-- The second coordinate character `e₂`. -/
abbrev e₂ :
    Module.Dual ℤ (ℤ × ℤ) :=
  LinearMap.snd ℤ ℤ ℤ

/-- The lattice `X` of characters of the diagonal torus in `GL₂`. -/
abbrev XG := Module.Dual ℤ (ℤ × ℤ)

lemma single_mul_neg (η : XG) :
    (AddMonoidAlgebra.single η 1 : AddMonoidAlgebra k XG) * AddMonoidAlgebra.single (-η) 1 =
      1 := by
  rw [AddMonoidAlgebra.single_mul_single, mul_one, add_neg_cancel, AddMonoidAlgebra.one_def]

variable (k) in
/-- Restriction of functions to the diagonal torus, `k[GL₂] → k[X]`: it sends `x₀₀` to `e₁`, `x₁₁`
to `e₂`, and the off-diagonal coordinates to `0`. -/
def torusAlgHom :
    GL2 k →ₐ[k] AddMonoidAlgebra k XG :=
  liftGL2
    ![![AddMonoidAlgebra.single e₁ 1, 0],
      ![0, AddMonoidAlgebra.single e₂ 1]]
    (IsUnit.of_mul_eq_one
      (AddMonoidAlgebra.single (-e₂) 1 * AddMonoidAlgebra.single (-e₁) 1) (by
        simp only [mul_zero, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (AddMonoidAlgebra.single e₂ 1 * AddMonoidAlgebra.single (-e₂) 1 :
          AddMonoidAlgebra k XG) * single_mul_neg (k := k) e₁ + single_mul_neg (k := k) e₂))

lemma torusAlgHom_x (r s : Fin 2) :
    torusAlgHom k (x r s) =
      ![![AddMonoidAlgebra.single e₁ 1, 0], ![0, AddMonoidAlgebra.single e₂ 1]] r s := by
  exact liftGL2_x _ _ r s

variable (k) in
/-- `torusAlgHom` respects the coalgebra structures, so it is a map of bialgebras. -/
def torusGL2 :
    GL2 k →ₐc[k] AddMonoidAlgebra k XG :=
  BialgHom.ofAlgHom (torusAlgHom k)
    (algHom_ext fun r s => by
      rw [AlgHom.comp_apply, torusAlgHom_x]
      rw [counit_x]
      fin_cases r <;> fin_cases s <;> simp)
    (algHom_ext fun r s => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply]
      rw [torusAlgHom_x, comul_x]
      fin_cases r <;> fin_cases s <;>
        simp [torusAlgHom_x, Fin.sum_univ_two, Bialgebra.comulAlgHom_apply])

variable (k) in
/-- The two root homomorphisms: `true` gives the upper unitriangular matrices and `false` the lower
unitriangular ones, with the polynomial variable in the off-diagonal entry. -/
def rootHomGL2 :
    Bool → (GL2 k →ₐ[k] Polynomial k)
  | true =>
    liftGL2 ![![1, Polynomial.X], ![0, 1]] (by simp)
  | false =>
    liftGL2 ![![1, 0], ![Polynomial.X, 1]] (by simp)

lemma rootPoint_val {R : Type*} [CommRing R] [Algebra k R] (φ : GL2 k →ₐ[k] Polynomial k)
    (c : R) (a : GL2 k) : (rootPoint φ c).val.ofConv a = Polynomial.aeval c (φ a) := rfl

lemma torusPoint_val {R : Type*} [CommRing R] [Algebra k R] (τ : Multiplicative XG →* R)
    (a : GL2 k) : (torusPoint (torusGL2 k : GL2 k →ₐ[k] AddMonoidAlgebra k XG) τ).val.ofConv a =
      AddMonoidAlgebra.lift k R XG τ (torusAlgHom k a) := rfl

lemma rootHomGL2_true_x (r s : Fin 2) :
    rootHomGL2 k true (x r s) = ![![1, Polynomial.X], ![0, 1]] r s := by
  simp only [rootHomGL2, liftGL2_x]

lemma rootHomGL2_false_x (r s : Fin 2) :
    rootHomGL2 k false (x r s) = ![![1, 0], ![Polynomial.X, 1]] r s := by
  simp only [rootHomGL2, liftGL2_x]

lemma gl2Datum_root (c : Bool) : gl2Datum.root c = if c then αGL else -αGL := rfl

@[simp]
lemma gl2Datum_coroot (c : Bool) :
    gl2Datum.coroot c = if c then ((1 : ℤ), (-1 : ℤ)) else (-1, 1) := rfl

@[simp]
lemma gl2Datum_toLinearMap :
    gl2Datum.toLinearMap = LinearMap.id := rfl

lemma gl2Datum_coroot' (c : Bool) (η : XG) :
    gl2Datum.coroot' c η = η (if c then (1, -1) else (-1, 1)) := rfl

lemma isRootHom_gl2 (c : Bool) :
    IsRootHom (torusGL2 k : GL2 k →ₐ[k] AddMonoidAlgebra k XG) (gl2Datum.root c)
      (rootHomGL2 k c) := by
  refine ⟨fun f => ⟨Polynomial.aeval (if c then x 0 1 else x 1 0) f, ?_⟩, ?_, ?_⟩
  -- surjectivity: the off-diagonal coordinate maps to the polynomial variable
  · cases c <;> rw [← Polynomial.aeval_algHom_apply]
    · rw [if_neg (by decide), rootHomGL2_false_x]
      exact Polynomial.aeval_X_left_apply f
    · rw [if_pos rfl, rootHomGL2_true_x]
      exact Polynomial.aeval_X_left_apply f
  -- additivity, compared entry by entry
  · refine point_ext fun r s => ?_
    simp only [rootPoint_val, mul_val, Fin.sum_univ_two]
    cases c <;> fin_cases r <;> fin_cases s <;>
      simp [rootHomGL2_false_x, rootHomGL2_true_x] <;> ring1
  -- the torus acts through the root
  · rw [mul_inv_eq_iff_eq_mul]
    refine point_ext fun r s => ?_
    have hroot : universalTorusPoint k XG (Multiplicative.ofAdd (gl2Datum.root c)) *
        universalTorusPoint k XG (Multiplicative.ofAdd (if c then e₂ else e₁)) =
        universalTorusPoint k XG (Multiplicative.ofAdd (if c then e₁ else e₂)) := by
      rw [← map_mul, ← ofAdd_add]
      congr 2
      cases c <;> simp [gl2Datum_root]
    simp only [torusPoint_val, rootPoint_val, torusAlgHom_x, mul_val, Fin.sum_univ_two]
    cases c <;> fin_cases r <;> fin_cases s <;>
      simp [rootHomGL2_true_x, rootHomGL2_false_x, AddMonoidAlgebra.lift_single] at hroot ⊢ <;>
      first
        | ring1
        | linear_combination Polynomial.X * hroot
        | linear_combination -Polynomial.X * hroot

lemma coroot_gl2 (s : Bool) :
    rootPoint (rootHomGL2 k s) (universalUnit k : LaurentPolynomial k)
        * rootPoint (rootHomGL2 k (!s)) (-(↑(universalUnit k)⁻¹ : LaurentPolynomial k))
        * rootPoint (rootHomGL2 k s) (universalUnit k : LaurentPolynomial k)
        * (rootPoint (rootHomGL2 k s) (1 : LaurentPolynomial k)
          * rootPoint (rootHomGL2 k (!s)) (-1 : LaurentPolynomial k)
          * rootPoint (rootHomGL2 k s) (1 : LaurentPolynomial k))⁻¹ =
      torusPoint
        (torusGL2 k : GL2 k →ₐ[k] _) (cocharacterPoint (gl2Datum.coroot' s)
          (universalUnit k)) := by
  have huv : (universalUnit k : LaurentPolynomial k) * ↑(universalUnit k)⁻¹ = 1 :=
    Units.mul_inv _
  rw [mul_inv_eq_iff_eq_mul]
  refine point_ext fun m n => ?_
  simp only [rootPoint_val, torusPoint_val, torusAlgHom_x, mul_val, Fin.sum_univ_two]
  cases s <;> fin_cases m <;> fin_cases n <;>
    simp [cocharacterPoint, gl2Datum_coroot', rootHomGL2_false_x, rootHomGL2_true_x,
      AddMonoidAlgebra.lift_single] <;>
    first
      | ring1
      | linear_combination huv
      | linear_combination -huv
      | linear_combination (universalUnit k : LaurentPolynomial k) * huv
      | linear_combination -(universalUnit k : LaurentPolynomial k) * huv
      | linear_combination (↑(universalUnit k)⁻¹ : LaurentPolynomial k) * huv
      | linear_combination -(↑(universalUnit k)⁻¹ : LaurentPolynomial k) * huv

lemma torus_surjective :
    Function.Surjective (torusGL2 k) := by
  -- the image of `det * det⁻¹ = 1` in `k[X]`
  have hdet := congrArg (torusAlgHom k) (det_mul_dinv (k := k))
  simp only [torusAlgHom_x, map_one, map_sub, map_mul, mul_zero, sub_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
  -- the characters `η` for which both `e_η` and `e_{-η}` are hit
  let H : AddSubgroup XG :=
    { carrier := {η |
        AddMonoidAlgebra.single η (1 : k) ∈ (torusAlgHom k).range ∧
          AddMonoidAlgebra.single (-η) (1 : k) ∈ (torusAlgHom k).range}
      zero_mem' := by
        simp only [← AddMonoidAlgebra.one_def, Set.mem_ofPred_eq, and_self, neg_zero]
        exact Subalgebra.one_mem _
      add_mem' := fun {η θ} hη hθ => by
        refine ⟨?_, ?_⟩
        · have hprod := Subalgebra.mul_mem _ hη.1 hθ.1
          rwa [AddMonoidAlgebra.single_mul_single, mul_one] at hprod
        · have hprod := Subalgebra.mul_mem _ hη.2 hθ.2
          rwa [AddMonoidAlgebra.single_mul_single, mul_one, ← neg_add] at hprod
      neg_mem' := fun {η} hη => by
        simpa only [Set.mem_ofPred_eq, neg_neg, and_comm] using hη }
  have first_mem : e₁ ∈ H := by
    refine ⟨⟨x 0 0, by simp [torusAlgHom_x]⟩, ⟨x 1 1 * dinv, ?_⟩⟩
    change torusAlgHom k (x 1 1 * dinv) = _
    rw [map_mul, torusAlgHom_x]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    linear_combination AddMonoidAlgebra.single (-e₁) (1 : k) * hdet -
      AddMonoidAlgebra.single e₂ (1 : k) * torusAlgHom k dinv * single_mul_neg (k := k) e₁
  have second_mem : e₂ ∈ H := by
    refine ⟨⟨x 1 1, by simp [torusAlgHom_x]⟩, ⟨x 0 0 * dinv, ?_⟩⟩
    change torusAlgHom k (x 0 0 * dinv) = _
    rw [map_mul, torusAlgHom_x]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    linear_combination AddMonoidAlgebra.single (-e₂) (1 : k) * hdet -
      AddMonoidAlgebra.single e₁ (1 : k) * torusAlgHom k dinv * single_mul_neg (k := k) e₂
  have basis_mem : ∀ η : XG, AddMonoidAlgebra.single η (1 : k) ∈ (torusAlgHom k).range := by
    intro η
    have decomp : η = η (1, 0) • e₁ + η (0, 1) • e₂ := by
      ext <;> simp
    rw [decomp]
    exact (H.add_mem (H.zsmul_mem first_mem _) (H.zsmul_mem second_mem _)).1
  have all_mem : ∀ f : AddMonoidAlgebra k XG, f ∈ (torusAlgHom k).range := by
    intro f
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => exact (torusAlgHom k).range.zero_mem
    | add f g hf hg => exact Subalgebra.add_mem _ hf hg
    | single η c =>
      have scaled := Subalgebra.smul_mem _ (basis_mem η) c
      rwa [AddMonoidAlgebra.smul_single', mul_one] at scaled
  intro f
  exact all_mem f

variable (k) in
/-- Functions on the big cell `U⁻ × T × U⁺`, namely `k[X][x_α, x_{-α}]`. -/
abbrev LG :=
  MvPolynomial Bool <| AddMonoidAlgebra k XG

variable (k) in
/-- The map on coordinate rings given by the big cell of `GL₂`. -/
abbrev bigCell :
    GL2 k →ₐ[k] LG k :=
  bigCellMap
    (torusGL2 k : GL2 k →ₐ[k] AddMonoidAlgebra k XG)
    (rootHomGL2 k) [false] [true]

variable (k) in
/-- The basis element `e_η` of `k[X]`, viewed as a constant in `k[X][x_α, x_{-α}]`. -/
abbrev cs (η : XG) : LG k :=
  MvPolynomial.C <| AddMonoidAlgebra.single η 1

lemma cs_mul_neg (η : XG) :
    cs k η * cs k (-η) = 1 := by
  rw [← map_mul]
  rw [single_mul_neg, map_one]

lemma bigCell_x (r s : Fin 2) :
    bigCell k (x r s) =
      ![![cs k e₁,
          cs k e₁ * MvPolynomial.X true],
        ![MvPolynomial.X false * cs k e₁, MvPolynomial.X false * cs k e₁ * MvPolynomial.X true
          + cs k e₂]] r s := by
  simp only [bigCellMap, bigCell, mul_one, List.prod_nil, List.prod_cons, List.map_nil,
    List.map_cons]
  -- the entry of a product of three matrices
  change (_ * _ * _ : Points k (GL2 k) (LG k)).val.ofConv (x r s) = _
  simp only [rootPoint_val, torusPoint_val, torusAlgHom_x, mul_val, Fin.sum_univ_two]
  fin_cases r <;> fin_cases s <;>
    simp [AddMonoidAlgebra.of_apply, AddMonoidAlgebra.lift_single, rootHomGL2_false_x,
      rootHomGL2_true_x] <;>
    ring1

variable (k) in
/-- The polynomial ring in the four matrix entries `x_{ij}`. -/
abbrev P2 :=
  MvPolynomial (Fin 2 × Fin 2) k

variable (k) in
/-- The polynomial `x₀₀ · det`, whose nonvanishing cuts out the big cell. -/
abbrev fP :
    P2 k :=
  MvPolynomial.X (0, 0) * det k

variable (k) in
/-- The localization `k[x_{ij}][(x₀₀ det)⁻¹]`. It is isomorphic to `k[X][x_α, x_{-α}]`, which
inverts the big cell. -/
abbrev QG :=
  Localization.Away <| fP k

/-- The matrix entry `x_{ij}` in `QG`. -/
abbrev q (r s : Fin 2) : QG k :=
  algebraMap (P2 k) (QG k) <| MvPolynomial.X (r, s)

/-- The determinant in `QG`. -/
abbrev qD :
    QG k :=
  q 0 0 * q 1 1 -
    q 0 1 * q 1 0

/-- The inverse of `x₀₀ det` in `QG`. -/
abbrev qv :
    QG k :=
  IsLocalization.Away.invSelf <| fP k

lemma hqv :
    q 0 0 * qD * (qv : QG k) = 1 := by
  have hinv := IsLocalization.Away.mul_invSelf (S := QG k) (fP k)
  simp only [det, fP, map_sub, map_mul] at hinv
  exact hinv

/-- The unit `x₀₀` of `QG`. -/
def us : (QG k)ˣ where
  val := q 0 0
  inv := qD * qv
  val_inv := by linear_combination hqv (k := k)
  inv_val := by linear_combination hqv (k := k)

/-- The unit `det / x₀₀` of `QG`. -/
def ut : (QG k)ˣ where
  val := qD * qD * qv
  inv := q 0 0 * q 0 0 * qv
  val_inv := by linear_combination (q 0 0 * qD * qv + 1) * hqv (k := k)
  inv_val := by linear_combination (q 0 0 * qD * qv + 1) * hqv (k := k)

/-- The homomorphism `η ↦ s^{η(1,0)} t^{η(0,1)}`, with `s = x₀₀` and `t = det / x₀₀`. -/
def ψ :
    Multiplicative XG →* (QG k)ˣ where
  toFun η :=
    us ^ (Multiplicative.toAdd η (1, 0)) *
      ut ^ (Multiplicative.toAdd η (0, 1))
  map_one' := by simp
  map_mul' η θ := by
    simp only [zpow_add, LinearMap.add_apply, toAdd_mul]
    exact mul_mul_mul_comm _ _ _ _

variable (k) in
/-- The algebra map `k[X] → QG` induced by `ψ`. -/
def ρA :
    AddMonoidAlgebra k XG →ₐ[k] QG k :=
  AddMonoidAlgebra.lift k (QG k) XG <|
    (Units.coeHom (QG k)).comp ψ

variable (k) in
/-- The extension of `ρA` to `k[X][x_α, x_{-α}]` with `x_α ↦ x₀₁/x₀₀` and
`x_{-α} ↦ x₁₀/x₀₀`. -/
def ρ :
    LG k →ₐ[k] QG k :=
  { MvPolynomial.eval₂Hom
      (ρA k).toRingHom
      (fun s => if s then q 0 1 * qD * qv else q 1 0 * qD * qv) with
    commutes' := fun c => by
      change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C (algebraMap k _ c)) = _
      rw [MvPolynomial.eval₂Hom_C]
      exact (ρA k).commutes c }

lemma ρ_X (s : Bool) :
    ρ k (MvPolynomial.X s) =
      if s then q 0 1 * qD * qv else q 1 0 * qD * qv := by
  simp [ρ]

lemma ρ_cs (η : XG) :
    ρ k (cs k η) =
      ((ψ (Multiplicative.ofAdd η) : (QG k)ˣ) : QG k) := by
  simp [ρA, ρ, AddMonoidAlgebra.lift_single]

lemma ρ_cs_e₁ :
    ρ k (cs k e₁) = q 0 0 := by
  rw [ρ_cs]
  simp [ψ, us]

lemma ρ_cs_e₂ :
    ρ k (cs k e₂) = qD * qD * qv := by
  rw [ρ_cs]
  simp [ψ, ut]

lemma ρ_bigCell (f : P2 k) :
    ρ k (bigCell k (algebraMap (P2 k) (GL2 k) f)) =
      algebraMap (P2 k) (QG k) f := by
  suffices onPoly : (ρ k).comp ((bigCell k).comp (IsScalarTower.toAlgHom k (P2 k) (GL2 k))) =
      IsScalarTower.toAlgHom k (P2 k) (QG k) from DFunLike.congr_fun onPoly f
  refine MvPolynomial.algHom_ext ?_
  rintro ⟨r, s⟩
  have coord : algebraMap (P2 k) (GL2 k) (MvPolynomial.X (r, s)) = x r s := rfl
  simp only [IsScalarTower.toAlgHom_apply, AlgHom.comp_apply]
  rw [coord, bigCell_x]
  fin_cases r <;> fin_cases s <;>
    simp [ρ_X, ρ_cs_e₁, ρ_cs_e₂] <;>
    first
      | ring1
      | linear_combination (q 0 1 : QG k) * hqv (k := k)
      | linear_combination (q 1 0 : QG k) * hqv (k := k)
      | linear_combination (q 1 0 * q 0 1 * qD * qv + q 1 1 : QG k) * hqv (k := k)

lemma bigCell_fP :
    bigCell k (algebraMap (P2 k) (GL2 k) (fP k)) = cs k e₁ * (cs k e₁ * cs k e₂) := by
  have coord : ∀ r s : Fin 2,
      algebraMap (P2 k) (GL2 k) (MvPolynomial.X (r, s)) = x r s := fun _ _ => rfl
  simp only [det, fP, map_sub, map_mul]
  rw [coord 0 0, coord 0 1, coord 1 0, coord 1 1]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, bigCell_x]
  ring

lemma isUnit_bigCell_fP :
    IsUnit (bigCell k (algebraMap (P2 k) (GL2 k) (fP k))) := by
  rw [bigCell_fP]
  apply IsUnit.of_mul_eq_one (cs k (-e₁) * (cs k (-e₁) * cs k (-e₂)))
  linear_combination
    cs_mul_neg (k := k) e₂ +
      (cs k e₁ * cs k (-e₁) + 1) * (cs k e₂ * cs k (-e₂)) * cs_mul_neg (k := k) e₁

variable (k) in
/-- The map `QG → k[X][x_α, x_{-α}]` extending the big cell; it is inverse to `ρ`. -/
def ρinv :
    QG k →ₐ[k] LG k :=
  IsLocalization.Away.liftAlgHom
    (f := (bigCell k).comp <|
      IsScalarTower.toAlgHom k (P2 k) (GL2 k))
    (fP k) isUnit_bigCell_fP

lemma ρinv_algebraMap (f : P2 k) :
    ρinv k (algebraMap (P2 k) (QG k) f) =
      bigCell k (algebraMap (P2 k) (GL2 k) f) :=
  IsLocalization.Away.lift_eq (S := QG k) (fP k) isUnit_bigCell_fP f

lemma ρinv_q (r s : Fin 2) :
    ρinv k (q r s) = bigCell k (x r s) :=
  ρinv_algebraMap (MvPolynomial.X (r, s))

lemma ρinv_qv :
    bigCell k (algebraMap (P2 k) (GL2 k) (fP k)) * ρinv k qv = 1 := by
  have himg := congrArg (ρinv k) (IsLocalization.Away.mul_invSelf (S := QG k) (fP k))
  rwa [map_mul, map_one, ρinv_algebraMap] at himg

/-- The homomorphism sending `η` to the unit `e_η` of `k[X][x_α, x_{-α}]`. -/
def φ :
    Multiplicative XG →* (LG k)ˣ :=
  (Units.map
    (MvPolynomial.C : AddMonoidAlgebra k XG →+* LG k).toMonoidHom).comp <|
      MonoidHom.toHomUnits <| AddMonoidAlgebra.of k XG

lemma ρinv_ρ :
    (ρinv k).comp (ρ k) = AlgHom.id k (LG k) := by
  have hinv := ρinv_qv (k := k)
  rw [bigCell_fP] at hinv
  -- `ρinv` carries the two generating units to `e_{e₁}` and `e_{e₂}`
  have map_us : Units.map (ρinv k).toMonoidHom us = φ (Multiplicative.ofAdd e₁) := by
    refine Units.ext ?_
    simp only [Units.coe_map, us]
    change ρinv k (q 0 0) = _
    rw [ρinv_q, bigCell_x]
    rfl
  have map_ut : Units.map (ρinv k).toMonoidHom ut = φ (Multiplicative.ofAdd e₂) := by
    refine Units.ext ?_
    simp only [Units.coe_map, ut]
    change ρinv k (qD * qD * qv) = _
    simp only [ρinv_q, bigCell_x, map_sub, map_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
    change _ = cs k e₂
    linear_combination (cs k e₂) * hinv
  refine MvPolynomial.algHom_ext'
    (AddMonoidAlgebra.algHom_ext (fun η => ?_) (Subsingleton.elim _ _)) fun s => ?_
  · have decomp : η (1, 0) • e₁ + η (0, 1) • e₂ = η := by ext <;> simp
    have const : algebraMap (AddMonoidAlgebra k XG) (LG k) (AddMonoidAlgebra.single η 1) =
        cs k η := rfl
    simp only [AlgHom.id_apply, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply]
    rw [const, ρ_cs]
    change ((Units.map (ρinv k).toMonoidHom (ψ (Multiplicative.ofAdd η)) : (LG k)ˣ) : LG k) = _
    simp only [ψ, toAdd_ofAdd, OneHom.coe_mk, MonoidHom.coe_mk]
    rw [map_mul, map_zpow, map_zpow, map_us, map_ut]
    rw [← map_zpow φ, ← map_zpow φ, ← map_mul φ]
    rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add, decomp]
    rfl
  · simp only [ρ_X, AlgHom.id_apply, AlgHom.comp_apply]
    cases s <;>
      simp only [ρinv_q, bigCell_x, map_sub, map_mul, if_true, if_false, Bool.false_eq_true,
        Matrix.cons_val_one, Matrix.cons_val_zero]
    · linear_combination (MvPolynomial.X false : LG k) * hinv
    · linear_combination (MvPolynomial.X true : LG k) * hinv

variable [IsDomain k]

lemma det_ne_zero : det k ≠ 0 := fun vanish => by
  -- evaluate at the identity matrix
  have atOne := congrArg
    (MvPolynomial.eval fun rs : Fin 2 × Fin 2 => if rs.1 = rs.2 then (1 : k) else 0) vanish
  simp [det] at atOne

lemma algebraMap_QG_injective : Function.Injective (algebraMap (P2 k) (QG k)) := by
  have hf : fP k ≠ 0 :=
    mul_ne_zero (MvPolynomial.X_ne_zero ((0, 0) : Fin 2 × Fin 2)) det_ne_zero
  exact IsLocalization.injective (QG k) (M := Submonoid.powers (fP k))
    (powers_le_nonZeroDivisors_of_noZeroDivisors hf)

lemma bigCell_injective :
    Function.Injective (bigCell k) := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  obtain ⟨⟨num, den⟩, hfrac⟩ := IsLocalization.surj (Submonoid.powers (det k)) g
  have image_zero : algebraMap (P2 k) (QG k) num = 0 := by
    rw [← ρ_bigCell, ← hfrac, map_mul, hg, zero_mul, map_zero]
  have num_zero : num = 0 := algebraMap_QG_injective (image_zero.trans (map_zero _).symm)
  rw [num_zero, map_zero] at hfrac
  exact (IsLocalization.map_units (GL2 k) den).mul_left_eq_zero.mp hfrac

lemma bigCell_isDense :
    IsDenseBasicOpenImmersion (bigCell k) := by
  refine ⟨bigCell_injective, algebraMap (P2 k) (GL2 k) (fP k), isUnit_bigCell_fP, fun g => ?_⟩
  -- clear the denominator of `ρ g`, then return along `ρinv`
  obtain ⟨⟨num, den⟩, hfrac⟩ := IsLocalization.surj (Submonoid.powers (fP k)) (ρ k g)
  obtain ⟨n, hn⟩ := den.prop
  refine ⟨algebraMap (P2 k) (GL2 k) num, n, ?_⟩
  have hback := congrArg (ρinv k) hfrac
  rw [map_mul, ← AlgHom.comp_apply, ρinv_ρ, AlgHom.id_apply] at hback
  rw [ρinv_algebraMap, ρinv_algebraMap, ← hn, map_pow, map_pow] at hback
  simpa only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, map_pow] using hback

/-- The split reductive group `GL₂` over a domain, equipped with its diagonal torus and the root
datum `gl2Datum`. -/
def gl2Split :
    SplitReductiveGroup k (GL2 k) Bool XG (ℤ × ℤ) where
  rootDatum := gl2Datum
  torus := torusGL2 k
  torus_surjective := torus_surjective (k := k)
  exists_rootHom :=
    ⟨rootHomGL2 k, isRootHom_gl2,
      fun s => by cases s <;> exact coroot_gl2 _,
      gl2Base, [false], [true],
      by simp, by simp,
      fun s => by cases s <;> simp [gl2Base_isPos_iff],
      fun s => by cases s <;> simp [gl2Base_isPos_iff],
      bigCell_isDense⟩

end GL2

section Trivial

open Limits MonoidalCategory
open CartesianMonoidalCategory
open scoped MonObj

variable {𝒞 : Type*} [Category 𝒞]
  [CartesianMonoidalCategory 𝒞]
variable (G Y : 𝒞) [GrpObj G]

/-- Left translation on the first factor makes `G ⊗ Y` an object with `G`-action. -/
abbrev trivialModObj :
    ModObj G (G ⊗ Y) where
  smul :=
    (α_ G G Y).inv ≫ μ ▷ Y
  one_smul := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [MonObj.one_eq_one, MonObj.mul_eq_mul, MonObj.comp_one, MonObj.comp_mul,
        leftUnitor_hom]
  mul_smul := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [mul_assoc, MonObj.mul_eq_mul, MonObj.comp_mul]

lemma trivial_smul :
    (trivialModObj G Y).smul =
      (α_ G G Y).inv ≫ μ ▷ Y :=
  rfl

lemma trivial_smul_snd :
    (trivialModObj G Y).smul ≫ snd G Y =
      snd G (G ⊗ Y) ≫ snd G Y := by
  rw [trivial_smul]
  simp

/-- For the trivial torsor, the shear map `(g, h, y) ↦ ((g h, y), (h, y))` is invertible: one
recovers `g` as the quotient of the two `G`-coordinates. -/
lemma isIso_trivial_shear
    [HasPullbacks 𝒞] :
    IsIso
      (pullback.lift (trivialModObj G Y).smul (snd G (G ⊗ Y))
        (trivial_smul_snd G Y)) := by
  refine ⟨⟨lift ((pullback.fst (snd G Y) (snd G Y) ≫ fst G Y) *
      (pullback.snd (snd G Y) (snd G Y) ≫ fst G Y)⁻¹) (pullback.snd _ _), ?_, ?_⟩⟩
  · apply CartesianMonoidalCategory.hom_ext; swap
    · simp only [Category.assoc, lift_snd, pullback.lift_snd, Category.id_comp]
    · simp only [Category.assoc, lift_fst, MonObj.comp_mul, GrpObj.comp_inv,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.id_comp]
      simp [MonObj.comp_mul, MonObj.mul_eq_mul, trivial_smul]
  · apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [pullback.condition, MonObj.comp_mul, MonObj.mul_eq_mul, trivial_smul]
    · simp only [Category.assoc, pullback.lift_snd, lift_snd, Category.id_comp]

/-- `G` also acts on `G ⊗ Y` through `(φ, (h, y)) ↦ (h φ⁻¹, y)`; this action commutes with
left translation. -/
abbrev autAct :
    G ⊗ (G ⊗ Y) ⟶ G ⊗ Y :=
  lift
    ((snd _ _ ≫ fst _ _) * (fst _ _)⁻¹)
    (snd _ _ ≫ snd _ _)

lemma autAct_one :
    η[G] ▷ (G ⊗ Y) ≫ autAct G Y =
      (λ_ (G ⊗ Y)).hom := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [MonObj.one_eq_one, MonObj.comp_one, MonObj.comp_mul, GrpObj.comp_inv, leftUnitor_hom]

lemma autAct_mul :
    μ[G] ▷ (G ⊗ Y) ≫ autAct G Y =
      (α_ G G (G ⊗ Y)).hom ≫
        G ◁ autAct G Y ≫ autAct G Y := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [mul_assoc, MonObj.mul_eq_mul, MonObj.comp_mul, GrpObj.comp_inv]

lemma autAct_smul :
    G ◁ autAct G Y ≫ (trivialModObj G Y).smul =
      CartesianMonoidalCategory.lift
          (snd _ _ ≫ fst _ _)
          (CartesianMonoidalCategory.lift
            (fst _ _) (snd _ _ ≫ snd _ _)) ≫
        G ◁ (trivialModObj G Y).smul ≫ autAct G Y := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [trivial_smul, mul_assoc, MonObj.mul_eq_mul, MonObj.comp_mul, GrpObj.comp_inv]

/-- If any two maps into `Y` agree (for instance if `Y` is terminal), then
`(φ, p) ↦ (p φ⁻¹, p)` is an isomorphism, whose inverse is `(q, p) ↦ (q⁻¹ p, p)`. -/
lemma isIso_autAct (hsub : ∀ {S : 𝒞} (a b : S ⟶ Y), a = b) :
    IsIso <|
      lift (autAct G Y) (snd G (G ⊗ Y)) := by
  refine ⟨⟨lift ((fst _ _ ≫ fst _ _)⁻¹ * (snd _ _ ≫ fst _ _)) (snd _ _), ?_, ?_⟩⟩
  · apply CartesianMonoidalCategory.hom_ext <;>
      simp [mul_assoc, MonObj.comp_mul, GrpObj.comp_inv]
  · apply CartesianMonoidalCategory.hom_ext; swap
    · simp
    · apply CartesianMonoidalCategory.hom_ext; swap
      · exact hsub _ _
      · simp [GrpObj.comp_inv, MonObj.comp_mul]

variable {B : Scheme.{0}} (H P : Over B) [GrpObj H]

lemma surjective_snd :
    Surjective (snd H P).left := by
  rw [Over.snd_left]
  -- the unit of `H` provides a section of the projection
  let σ : P.left ⟶ pullback H.hom P.hom :=
    pullback.lift (P.hom ≫ (η[H]).left) (𝟙 P.left) (by simp)
  have hσ : σ ≫ pullback.snd H.hom P.hom = 𝟙 P.left := pullback.lift_snd _ _ _
  have : Surjective (σ ≫ pullback.snd H.hom P.hom) := by
    rw [hσ]
    infer_instance
  exact Surjective.of_comp σ _

/-- For `H` flat and locally of finite presentation, the projection `H ×_B P → P` is an
`H`-torsor, the trivial one. -/
def trivialTorsor
    [Flat H.hom] [LocallyOfFinitePresentation H.hom] :
    Scheme.Torsor H P :=
  letI := trivialModObj H P
  { tot := H ⊗ P
    proj := snd H P
    smul_proj := trivial_smul_snd H P
    isIso_act := isIso_trivial_shear H P
    flat := by
      rw [Over.snd_left]
      infer_instance
    surjective := surjective_snd H P
    locallyOfFinitePresentation := by
      rw [Over.snd_left]
      infer_instance }

/-- The automorphism group scheme `Aut_𝒦(P/D)` for the trivial torsor `P = 𝒦 ×_D D`. It is `𝒦`,
with `φ` acting by right multiplication by `φ⁻¹`: `(φ, (h, y)) ↦ (h φ⁻¹, y)`. -/
def trivialAut {D : Scheme.{0}} (𝒦 : Over D)
    [GrpObj 𝒦] [Flat 𝒦.hom] [LocallyOfFinitePresentation 𝒦.hom] :
    Scheme.Torsor.AutGroupScheme
      (trivialTorsor 𝒦 (Over.mk (𝟙 D))) where
  grp := 𝒦
  act := autAct 𝒦 (Over.mk (𝟙 D))
  one_act := autAct_one 𝒦 _
  mul_act := autAct_mul 𝒦 _
  act_smul := autAct_smul 𝒦 _
  isIso_act := isIso_autAct 𝒦 _ fun a b => Over.mkIdTerminal.hom_ext a b

end Trivial

section BaseChange
open Limits
open scoped CategoryTheory.Obj
variable (R : Type) [CommRing R]
variable (F : Type) [Field F] [Algebra R F]

lemma isUnit_det_tmul :
    IsUnit ((1 : F) ⊗ₜ[R] x 0 0 * (1 ⊗ₜ[R] x 1 1) -
      (1 ⊗ₜ[R] x 0 1) * (1 ⊗ₜ[R] x 1 0) : F ⊗[R] GL2 R) := by
  have himg := congrArg (Algebra.TensorProduct.includeRight (R := R) (A := F))
    (det_mul_dinv (k := R))
  simp only [map_mul, map_sub, map_one] at himg
  exact IsUnit.of_mul_eq_one (1 ⊗ₜ[R] dinv) himg

/-- The `F`-algebra map `F[GL₂] → F ⊗_R R[GL₂]` with `x_{ij} ↦ 1 ⊗ x_{ij}`. -/
def bcAlg :
    GL2 F →ₐ[F] F ⊗[R] GL2 R :=
  liftGL2 (fun m n => 1 ⊗ₜ x m n) (isUnit_det_tmul R F)

lemma bcAlg_x (r s : Fin 2) :
    bcAlg R F (x r s) = 1 ⊗ₜ x r s :=
  liftGL2_x _ _ r s

/-- The map `F ⊗_R R[GL₂] → F[GL₂]` in the other direction. -/
def bcInv :
    F ⊗[R] GL2 R →ₐ[F] GL2 F :=
  letI : Algebra R (GL2 F) :=
    ((algebraMap F (GL2 F)).comp (algebraMap R F)).toAlgebra
  haveI : IsScalarTower R F (GL2 F) :=
    .of_algebraMap_eq fun _ => rfl
  Algebra.TensorProduct.lift
    (Algebra.ofId F (GL2 F))
    (liftGL2 (k := R) (fun m n => x m n) (IsUnit.of_mul_eq_one _ det_mul_dinv))
    (fun _ _ => Commute.all _ _)

lemma bcInv_tmul (a : F) (r s : Fin 2) :
    bcInv R F (a ⊗ₜ x r s) =
      algebraMap F _ a * x r s := by
  simp [bcInv]

lemma bc_comul (r s : Fin 2) :
    Bialgebra.comulAlgHom F (F ⊗[R] GL2 R) (1 ⊗ₜ x r s) =
      ∑ m, ((1 : F) ⊗ₜ[R] x r m) ⊗ₜ[F] ((1 : F) ⊗ₜ[R] x m s) := by
  have key := RingHom.congr_fun
    (Bialgebra.comul_includeRight (R := R) (A := F) (B := GL2 R)) (x r s)
  refine key.trans ?_
  simp only [Algebra.TensorProduct.mapRingHom_tmul, RingHom.coe_comp, RingHom.coe_coe,
    Function.comp_apply, comul_x, map_sum]
  rfl

lemma bc_counit (r s : Fin 2) :
    Bialgebra.counitAlgHom F (F ⊗[R] GL2 R) (1 ⊗ₜ x r s) =
      if r = s then 1 else 0 := by
  have key := AlgHom.congr_fun
    (Bialgebra.counitAlgHom_comp_includeRight (R := R) (A := F) (B := GL2 R)) (x r s)
  simp only [counit_x, Algebra.TensorProduct.includeRight_apply,
    AlgHom.restrictScalars_apply, AlgHom.comp_apply] at key
  refine key.trans ?_
  split_ifs <;> simp

/-- Base change of `GL₂`: the comparison `F[GL₂] → F ⊗_R R[GL₂]` respects the bialgebra
structures. -/
def bcBialg :
    GL2 F →ₐc[F] F ⊗[R] GL2 R :=
  BialgHom.ofAlgHom (bcAlg R F)
    (algHom_ext fun m n => by
      rw [AlgHom.comp_apply, bcAlg_x]
      rw [bc_counit, counit_x])
    (algHom_ext fun m n => by
      rw [AlgHom.comp_apply, comul_x]
      rw [AlgHom.comp_apply, bcAlg_x, bc_comul]
      simp [bcAlg_x])

/-- The comparison as an isomorphism of `F`-algebras `F[GL₂] ≅ F ⊗_R R[GL₂]`. -/
def bcEquiv :
    GL2 F ≃ₐ[F] F ⊗[R] GL2 R :=
  AlgEquiv.ofAlgHom (bcAlg R F) (bcInv R F)
    (Algebra.TensorProduct.ext (Subsingleton.elim _ _) (algHom_ext fun m n => by
      simp [bcAlg_x, bcInv_tmul]))
    (algHom_ext fun m n => by simp [bcInv_tmul, bcAlg_x])

end BaseChange

section Schemes
open Limits
open scoped CategoryTheory.Obj
variable (R : Type) [CommRing R]

/-- The scheme `GL₂ = Spec R[GL₂]`, as an object over `Spec R`. -/
abbrev GS :
    Over (Spec (.of R)) :=
  (Spec (.of (GL2 R))).asOver (Spec (.of R))

variable (F : Type) [Field F]
variable [Algebra R F]

/-- For an `R`-algebra `B`, the isomorphism `Spec B ×_{Spec R} Spec F ≅ Spec (F ⊗_R B)` of
schemes over `Spec F`. -/
abbrev bcIso
    (B : Type) [CommRing B] [Algebra R B] :
    (Over.pullback (Spec (.of F) ↘ Spec (.of R))).obj
        ((Spec (.of B)).asOver (Spec (.of R))) ≅
      (Spec (.of (F ⊗[R] B))).asOver (Spec (.of F)) :=
  (pullbackSymmetry _ _ ≪≫ pullbackSpecIso' R F B).asOver
    (Spec (.of F))

/-- The map `Spec (F ⊗_R R[GL₂]) → Spec F[GL₂]` over `Spec F` induced by `bcAlg`. -/
abbrev bcHom :
    (Spec (.of (F ⊗[R] GL2 R))).asOver (Spec (.of F)) ⟶
      (Spec (.of (GL2 F))).asOver (Spec (.of F)) :=
  (Spec.map (CommRingCat.ofHom (bcAlg R F).toRingHom)).asOver
    (Spec (.of F))

instance : IsMonHom (bcHom R F) :=
  ((bialgSpec (.of F)).map
    (CommBialgCat.ofHom (bcBialg R F)).op).isMonHom_hom

instance : IsIso (bcHom R F) := by
  let e := (bcEquiv R F).toRingEquiv.toCommRingCatIso
  have onRings : IsIso (CommRingCat.ofHom (bcAlg R F).toRingHom) := e.isIso_hom
  have onSpec : IsIso (bcHom R F).left := inferInstanceAs (IsIso (Spec.map _))
  refine isIso_of_reflects_iso (bcHom R F) (Over.forget _)

/-- Pulling `GL₂` back to `Spec F` gives `GL₂` over `F`, which is split reductive. -/
def gl2Model :
    SplitReductiveModel
      ((Over.pullback (Spec (.of F) ↘ Spec (.of R))).obj (GS R)) where
  H := GL2 F
  ι := Bool
  X := XG
  Y := ℤ × ℤ
  split := gl2Split
  iso :=
    bcIso R F (GL2 R) ≪≫ asIso (bcHom R F)
  isMonHom := by
    rw [Iso.trans_hom, asIso_hom]
    have hbc : IsMonHom (bcIso R F (GL2 R)).hom :=
      inferInstanceAs (IsMonHom
        ((pullbackSymmetry .. ≪≫ pullbackSpecIso' R F (GL2 R)).hom.asOver (Spec (.of F))))
    infer_instance

/-- Smoothness of `R[GL₂]` over `R`: it is the localization of a polynomial ring at `det`. -/
instance :
    Algebra.Smooth R (GL2 R) where
  formallySmooth := by
    have : Algebra.FormallySmooth (MvPolynomial (Fin 2 × Fin 2) R) (GL2 R) :=
      .of_isLocalization (Submonoid.powers (det R))
    exact Algebra.FormallySmooth.comp R (MvPolynomial (Fin 2 × Fin 2) R) (GL2 R)
  finitePresentation := by
    have : Algebra.FinitePresentation (MvPolynomial (Fin 2 × Fin 2) R) (GL2 R) :=
      IsLocalization.Away.finitePresentation <| det R
    exact Algebra.FinitePresentation.trans R (MvPolynomial (Fin 2 × Fin 2) R) (GL2 R)

instance : Smooth (GS R).hom :=
  HasRingHomProperty.Spec_iff.mpr <|
    RingHom.smooth_algebraMap.mpr inferInstance

instance : Flat (GS R).hom := by
  infer_instance

instance : LocallyOfFinitePresentation (GS R).hom := by
  infer_instance

omit [Algebra R F] in
/-- The same model for an arbitrary point `Spec F → Spec R`: the geometric fibre of `GL₂` there
is `GL₂` over `F`. -/
def gl2ModelOf
    (g : Spec (.of F) ⟶ Spec (.of R)) :
    SplitReductiveModel
      ((Over.pullback g).obj (GS R)) :=
  letI : Algebra R F :=
    (Spec.preimage g).hom.toAlgebra
  Eq.rec (motive := fun h _ => SplitReductiveModel ((Over.pullback h).obj (GS R)))
    (gl2Model R F)
    (Spec.map_preimage g)

omit [Field F] [Algebra R F] in
/-- Over a field, the coordinate ring of `GL₂` has no zero divisors. -/
theorem isDomain_GL2 (k : Type) [Field k] : IsDomain (GL2 k) := by
  have hle : Submonoid.powers (det k) ≤ nonZeroDivisors (MvPolynomial (Fin 2 × Fin 2) k) :=
    powers_le_nonZeroDivisors_of_noZeroDivisors (det_ne_zero (k := k))
  exact IsLocalization.isDomain_of_le_nonZeroDivisors (R := MvPolynomial (Fin 2 × Fin 2) k)
    (S := GL2 k) (M := Submonoid.powers (det k)) hle

omit [Algebra R F] in
/-- Every geometric fibre of `GL₂` is connected, because `Spec F[GL₂]` is irreducible. -/
theorem connectedSpace_fibre
    (g : Spec (.of F) ⟶ Spec (.of R)) :
    ConnectedSpace
      ((Over.pullback g).obj (GS R)).left := by
  obtain ⟨u, rfl⟩ : ∃ u, Spec.map u = g := ⟨Spec.preimage g, Spec.map_preimage g⟩
  let _ : Algebra R F := u.hom.toAlgebra
  have hdom := isDomain_GL2 F
  have hconn : ConnectedSpace (Spec (.of (GL2 F))) :=
    inferInstanceAs (ConnectedSpace <| PrimeSpectrum (GL2 F))
  let θ := (Over.forget _).mapIso (gl2Model R F).iso
  exact Function.Surjective.connectedSpace (α := Spec (.of (GL2 F))) (f := θ.inv.base)
    θ.inv.surjective θ.inv.continuous

end Schemes

section Parahoric
open Limits
open scoped CategoryTheory.Obj

/-- The curve `X` of the example: the affine line `𝔸¹_ℚ = Spec ℚ[t]`. -/
abbrev A1 :
    Scheme.{0} :=
  Spec (.of (Polynomial ℚ))

instance : IrreducibleSpace A1 :=
  inferInstanceAs (IrreducibleSpace <| PrimeSpectrum (Polynomial ℚ))

/-- `GL₂` as a group object in schemes over `𝔸¹_ℚ`. -/
abbrev gl2A1 :
    Grp (Over A1) :=
  .mk (GS (Polynomial ℚ))

/-- The generic fibre of `gl2A1`, that is, `G = GL₂` over the function field `F = ℚ(t) = κ(η)` of
`𝔸¹_ℚ`. -/
abbrev gl2F :
    Over (Spec (A1.residueField (genericPoint A1))) :=
  (Over.pullback
    (A1.fromSpecResidueField (genericPoint A1))).obj gl2A1.X

/-- A group scheme `J` over `Spec 𝒪_{X,p}` is of hyperspecial type when the geometric fibre at the
closed point is split reductive. -/
def IsHyperspecial (p : A1)
    (J : Over (Spec (A1.presheaf.stalk p))) [GrpObj J] :
    Prop :=
  Nonempty <|
    SplitReductiveModel (geometricFibre J (IsLocalRing.closedPoint _))

/-- `GL₂` over `𝔸¹_ℚ` as a parahoric model of `G = GL₂` over `F = ℚ(t)`. It is smooth and affine,
its generic fibre is `G`, and its geometric fibres are copies of `GL₂`, hence connected and split
reductive. The reductive locus is therefore `U = X`, leaving no parahoric points. This is the basic
example of Lafforgue §12.1 (`G` split, `U = X`). -/
def gl2Parah :
    ParahoricModel A1 gl2F IsHyperspecial where
  grp := gl2A1
  smooth :=
    inferInstanceAs (Smooth (GS (Polynomial ℚ)).hom)
  isAffineHom :=
    haveI : IsAffine (GS (Polynomial ℚ)).left :=
      inferInstanceAs (IsAffine (Spec _))
    isAffineHom_of_isAffine <|
      (GS (Polynomial ℚ)).hom
  reductiveLocus := ⊤
  reductiveLocus_nonempty :=
    Set.univ_nonempty
  reductive p _ := ⟨gl2ModelOf (Polynomial ℚ) _ (geometricPointAt A1 p)⟩
  parahoric p hp := absurd trivial hp
  connected p := connectedSpace_fibre (Polynomial ℚ) _ (geometricPointAt A1 p)
  genericIso := Iso.refl _
  isMonHom_genericIso := by
    rw [Iso.refl_hom]
    infer_instance

end Parahoric

section WithLevel
open Limits MonoidalCategory
open CartesianMonoidalCategory
open scoped CategoryTheory.Obj
open scoped MonObj

/-- `p : 𝔸¹_ℚ → Spec ℚ`, the structure morphism. -/
abbrev pA1 :
    A1 ⟶ Spec (.of ℚ) :=
  A1 ↘ Spec (.of ℚ)

/-- The origin `N = V(t)` of `𝔸¹_ℚ`, used as the level. -/
abbrev levelOrigin :
    A1.IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop <|
    Ideal.span {(Scheme.ΓSpecIso _).inv Polynomial.X}

/-- The trivial `GL₂`-bundle on `𝔸¹_ℚ ×_ℚ T` in the case `T = Spec ℚ`. -/
def trivialBun :
    Bun pA1 (GS (Polynomial ℚ)) where
  base := Over.mk (𝟙 _)
  torsor :=
    trivialTorsor (GS (Polynomial ℚ)) _

/-- A point of `Bun_{GL₂,N}` over `T = Spec ℚ`, for the curve `X = 𝔸¹_ℚ` and the level `N = V(t)`.
The bundle is the trivial one, `P = GL₂ × (X ×_ℚ T)`, and its trivialization along `N ×_ℚ T` is the
restriction of the unit section `1`. -/
def gl2Level :
    Bun.WithLevel pA1
      (GS (Polynomial ℚ)) levelOrigin where
  toBun := trivialBun
  triv :=
    lift (toUnit _ ≫ η[GS (Polynomial ℚ)])
      (snd _ _)
  triv_proj := by exact lift_snd _ _

end WithLevel

end BunG.Level

end NT.Witnesses.AlgebraicGeometry.Stack
