import Canon.NumberTheory.Automorphic.Ramanujan.Exceptional
import Canon.AlgebraicGeometry.Group.Reductive.ParabolicSubgroup.Sanity
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.RootSystem.Finite.G2
import Mathlib.LinearAlgebra.RootSystem.Irreducible
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.Topology.Algebra.Group.Matrix

open CategoryTheory Matrix

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme

section Dimension

variable {K : Type} [Field K]

variable (K) in
/-- The trivial group scheme `R ↦ 1`. -/
def trivialGroup : CommAlgCat.{0} K ⥤ GrpCat.{0} where
  obj _ := GrpCat.of PUnit
  map _ := 𝟙 _

/-- The trivial group is `Spec K`. -/
def trivialGroupCorepresentableBy :
    (trivialGroup K ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of K K) where
  homEquiv {R} :=
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => CommAlgCat.ofHom (Algebra.ofId K R)
      left_inv := fun _ => CommAlgCat.hom_ext (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }
  homEquiv_comp _ _ := rfl

instance : (trivialGroup K ⋙ forget GrpCat).IsCorepresentable :=
  trivialGroupCorepresentableBy.isCorepresentable

variable (K) in
/-- The additive group `𝔾_a(R) = R` (written multiplicatively). -/
def additiveGroup : CommAlgCat.{0} K ⥤ GrpCat.{0} where
  obj R := GrpCat.of (Multiplicative R)
  map φ := GrpCat.ofHom (AddMonoidHom.toMultiplicative (φ.hom : _ →+ _))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `𝔾_a = Spec K[X]`. -/
def additiveGroupCorepresentableBy :
    (additiveGroup K ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of K (Polynomial K)) where
  homEquiv {R} :=
    { toFun := fun f => Multiplicative.ofAdd (f.hom Polynomial.X)
      invFun := fun r => CommAlgCat.ofHom (Polynomial.aeval (Multiplicative.toAdd r))
      left_inv := fun f => CommAlgCat.hom_ext (Polynomial.algHom_ext (by simp; rfl))
      right_inv := fun r => by simp; rfl }
  homEquiv_comp _ _ := rfl

instance : (additiveGroup K ⋙ forget GrpCat).IsCorepresentable :=
  additiveGroupCorepresentableBy.isCorepresentable

/-- The dimension is the Krull dimension of ANY corepresenting algebra (independence of the
chosen `coreprX`). -/
theorem dimension_eq_of_corepresentableBy (G : CommAlgCat.{0} K ⥤ GrpCat.{0})
    [(G ⋙ forget GrpCat).IsCorepresentable] {X : CommAlgCat.{0} K}
    (e : (G ⋙ forget GrpCat).CorepresentableBy X) : dimension G = ringKrullDim X :=
  (ringKrullDim_eq_of_ringEquiv (CommAlgCat.algEquivOfIso e.isoCoreprX).toRingEquiv).symm

/-- The trivial group has dimension `0`. -/
theorem dimension_trivialGroup : dimension (trivialGroup K) = 0 := by
  rw [dimension_eq_of_corepresentableBy _ trivialGroupCorepresentableBy]
  exact ringKrullDim_eq_zero_of_field K

/-- `dim 𝔾_a = 1`. -/
theorem dimension_additiveGroup : dimension (additiveGroup K) = 1 := by
  rw [dimension_eq_of_corepresentableBy _ additiveGroupCorepresentableBy]
  change ringKrullDim (Polynomial K) = 1
  rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  rfl

end Dimension

section Weyl

variable {K : Type*} [Field K] {G : CommAlgCat K ⥤ GrpCat} [(G ⋙ forget GrpCat).IsCorepresentable]

/-- `W_T = 1`: the Weyl group of `T` in `T` itself is trivial. -/
theorem weylSubgroup_self (T : ClosedSubgroup G) : T.weylSubgroup T = ⊥ := by
  rw [ClosedSubgroup.weylSubgroup, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']

/-- If `H(K̄) = G(K̄)` then `W_H = W_G`. -/
theorem weylSubgroup_eq_top (T H : ClosedSubgroup G)
    (hH : (H.ι.app (CommAlgCat.of K (AlgebraicClosure K))).hom.range = ⊤) :
    T.weylSubgroup H = ⊤ := by
  rw [ClosedSubgroup.weylSubgroup, hH, Subgroup.top_subgroupOf]
  exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)

end Weyl

/-- An invertible `2 × 2` matrix `g` with `g D g⁻¹` diagonal, `D = diag(t, 1)`, `t ≠ 1`,
is diagonal or antidiagonal. -/
theorem monomial_of_conj_diag {F : Type*} [Field F] (g : GL (Fin 2) F) (t : F) (ht : t ≠ 1)
    (h01 : ((g : Matrix (Fin 2) (Fin 2) F) * diagonal ![t, 1] * (g⁻¹ : GL (Fin 2) F)) 0 1 = 0)
    (h10 : ((g : Matrix (Fin 2) (Fin 2) F) * diagonal ![t, 1] * (g⁻¹ : GL (Fin 2) F)) 1 0 = 0) :
    ((g : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 ∧ (g : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) ∨
      ((g : Matrix (Fin 2) (Fin 2) F) 0 0 = 0 ∧ (g : Matrix (Fin 2) (Fin 2) F) 1 1 = 0) := by
  set C := (g : Matrix (Fin 2) (Fin 2) F) * diagonal ![t, 1] * (g⁻¹ : GL (Fin 2) F)
  have hC : C * g = (g : Matrix (Fin 2) (Fin 2) F) * diagonal ![t, 1] := by
    simp only [C, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.mul_one]
  have e00 := congrFun (congrFun hC 0) 0
  have e01 := congrFun (congrFun hC 0) 1
  have e10 := congrFun (congrFun hC 1) 0
  have e11 := congrFun (congrFun hC 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply, h01, h10, Fin.isValue,
    cons_val_zero, cons_val_one, zero_mul, add_zero, zero_add, mul_ite, mul_zero, mul_one,
    if_true, if_false, one_ne_zero, zero_ne_one] at e00 e01 e10 e11
  have hdet : (g : Matrix (Fin 2) (Fin 2) F).det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).1
    g.isUnit |>.ne_zero
  rw [det_fin_two] at hdet
  have r0 : (g : Matrix (Fin 2) (Fin 2) F) 0 0 = 0 ∨ (g : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 := by
    by_contra! h
    have a1 : (C 0 0 - t) * (g : Matrix (Fin 2) (Fin 2) F) 0 0 = 0 := by linear_combination e00
    have a2 : (C 0 0 - 1) * (g : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 := by linear_combination e01
    exact ht (by linear_combination (mul_eq_zero.1 a2).resolve_right h.2 -
      (mul_eq_zero.1 a1).resolve_right h.1)
  have r1 : (g : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∨ (g : Matrix (Fin 2) (Fin 2) F) 1 1 = 0 := by
    by_contra! h
    have a1 : (C 1 1 - t) * (g : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by linear_combination e10
    have a2 : (C 1 1 - 1) * (g : Matrix (Fin 2) (Fin 2) F) 1 1 = 0 := by linear_combination e11
    exact ht (by linear_combination (mul_eq_zero.1 a2).resolve_right h.2 -
      (mul_eq_zero.1 a1).resolve_right h.1)
  rcases r0 with h | h <;> rcases r1 with h' | h' <;> simp_all

open ParabolicSubgroupExample.GL2Model in
/-- The diagonal torus `T = 𝔾_m² ≤ GL₂` over `ℚ`. -/
def diagTorusGL2 : ClosedSubgroup (GL2 ℚ) where
  group := splitTorus ℚ 2
  ι := ιT ℚ
  isClosedEmbedding := isClosedEmbedding_ιT ℚ

local notation "Q̄" => CommAlgCat.of ℚ (AlgebraicClosure ℚ)

open ParabolicSubgroupExample.GL2Model in
/-- The points `GL₂(ℚ̄)` as invertible matrices. -/
def glTwoMat : (GL2 ℚ).obj Q̄ ≃* GL (Fin 2) (AlgebraicClosure ℚ) :=
  glMatEquiv ℚ 2 (AlgebraicClosure ℚ)

open ParabolicSubgroupExample.GL2Model in
/-- `T(ℚ̄)` is the set of the `g ∈ GL₂(ℚ̄)` with diagonal matrix. -/
theorem mem_diagTorusGL2_iff (x : (GL2 ℚ).obj Q̄) :
    x ∈ (diagTorusGL2.ι.app Q̄).hom.range ↔
      ((glTwoMat x : Matrix (Fin 2) (Fin 2) (AlgebraicClosure ℚ)) 0 1 = 0 ∧
        (glTwoMat x : Matrix (Fin 2) (Fin 2) (AlgebraicClosure ℚ)) 1 0 = 0) := by
  constructor
  · rintro ⟨y, rfl⟩
    have := glMatEquiv_ιT ℚ Q̄ y
    erw [this]
    simp [diagT, bmat]
  · rintro ⟨h01, h10⟩
    set M := glTwoMat x
    have hdet : IsUnit ((M : Matrix (Fin 2) (Fin 2) (AlgebraicClosure ℚ)) 0 0 *
        (M : Matrix (Fin 2) (Fin 2) (AlgebraicClosure ℚ)) 1 1) := by
      have := (Matrix.isUnit_iff_isUnit_det _).1 M.isUnit
      rwa [det_fin_two, h01, h10, mul_zero, sub_zero] at this
    refine ⟨![(isUnit_of_mul_isUnit_left hdet).unit, (isUnit_of_mul_isUnit_right hdet).unit],
      glTwoMat.injective ?_⟩
    have := glMatEquiv_ιT ℚ Q̄ ![(isUnit_of_mul_isUnit_left hdet).unit,
      (isUnit_of_mul_isUnit_right hdet).unit]
    erw [this]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagT, bmat] <;>
      first | rfl | exact h01.symm | exact h10.symm

open ParabolicSubgroupExample.GL2Model in
/-- The antidiagonal `w = [[0, 1], [1, 0]] ∈ GL₂(ℚ̄)`. -/
def antidiagGL2 : GL (Fin 2) (AlgebraicClosure ℚ) where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

open ParabolicSubgroupExample.GL2Model in
/-- `|W(GL₂, T)| = |N(T)/T| = 2` for the diagonal torus `T` (`N(T)` the monomial matrices). -/
theorem card_weylGroup_diagTorusGL2 : Nat.card diagTorusGL2.weylGroup = 2 := by
  set Tb := (diagTorusGL2.ι.app Q̄).hom.range
  have mem_N : ∀ x : (GL2 ℚ).obj Q̄, x ∈ Subgroup.normalizer (Tb : Set _) →
      ((glTwoMat x : Matrix (Fin 2) (Fin 2) (AlgebraicClosure ℚ)) 0 1 = 0 ∧
        (glTwoMat x : Matrix (Fin 2) (Fin 2) (AlgebraicClosure ℚ)) 1 0 = 0) ∨
      ((glTwoMat x : Matrix (Fin 2) (Fin 2) (AlgebraicClosure ℚ)) 0 0 = 0 ∧
        (glTwoMat x : Matrix (Fin 2) (Fin 2) (AlgebraicClosure ℚ)) 1 1 = 0) := by
    intro x hx
    have h2 : IsUnit (2 : AlgebraicClosure ℚ) := isUnit_iff_ne_zero.2 two_ne_zero
    have hT : ((diagTorusGL2.ι.app Q̄).hom ![h2.unit, 1]) ∈ Tb := ⟨_, rfl⟩
    have hc := (mem_diagTorusGL2_iff _).1 ((Subgroup.mem_set_normalizer_iff.1 hx _).1 hT)
    have hy : (glTwoMat ((diagTorusGL2.ι.app Q̄).hom ![h2.unit, 1]) :
        Matrix (Fin 2) (Fin 2) (AlgebraicClosure ℚ)) = diagonal ![2, 1] := by
      have := glMatEquiv_ιT ℚ Q̄ ![h2.unit, 1]
      erw [this]
      ext i j; fin_cases i <;> fin_cases j <;> simp [diagT, bmat]
    rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, hy] at hc
    exact monomial_of_conj_diag (glTwoMat x) 2 (by norm_num) hc.1 hc.2
  have hw : glTwoMat (glTwoMat.symm antidiagGL2) = antidiagGL2 := glTwoMat.apply_symm_apply _
  have w_N : glTwoMat.symm antidiagGL2 ∈ Subgroup.normalizer (Tb : Set _) := by
    refine Subgroup.mem_set_normalizer_iff.2 fun h => ?_
    change h ∈ Tb ↔ _ ∈ Tb
    rw [mem_diagTorusGL2_iff, mem_diagTorusGL2_iff, map_mul, map_mul, map_inv, hw]
    simp [antidiagGL2, Units.val_mul, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two,
      and_comm]
  change (Tb.subgroupOf (Subgroup.normalizer (Tb : Set _))).index = 2
  refine Subgroup.index_eq_two_iff.2 ⟨⟨_, w_N⟩, fun b => ?_⟩
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, Subgroup.coe_mul,
    mem_diagTorusGL2_iff, mem_diagTorusGL2_iff, map_mul, hw]
  have hdet := ((Matrix.isUnit_iff_isUnit_det _).1 (glTwoMat (b : (GL2 ℚ).obj Q̄)).isUnit).ne_zero
  rw [det_fin_two] at hdet
  rcases mem_N b b.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp [antidiagGL2, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, h1, h2] at hdet ⊢
  all_goals simp [hdet]

end AlgebraicGeometry.AffineGroupScheme

namespace Matrix

/-- `X = [[1/3, -2/3], [4/3, 1/3]] ∈ SL₂(ℚ)`. -/
def soTestElt : SpecialLinearGroup (Fin 2) ℚ :=
  ⟨!![1/3, -2/3; 4/3, 1/3], by rw [det_fin_two_of]; norm_num⟩

/-- `X ∈ SO(2, diag(2, 1), ℚ)` (it is not orthogonal for the standard form). -/
theorem soTestElt_mem :
    soTestElt ∈ specialOrthogonalGroupOf (diagonal ![2, 1] : Matrix (Fin 2) (Fin 2) ℚ) := by
  change (soTestElt : Matrix (Fin 2) (Fin 2) ℚ)ᵀ * diagonal ![2, 1] *
    (soTestElt : Matrix (Fin 2) (Fin 2) ℚ) = diagonal ![2, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [soTestElt, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

attribute [local instance] starRingOfComm in
/-- `SO(n, 1, R)` is Mathlib's `specialOrthogonalGroup n R`. -/
theorem specialOrthogonalGroupOf_one_iff {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (g : SpecialLinearGroup n R) :
    g ∈ specialOrthogonalGroupOf (1 : Matrix n n R) ↔
      (g : Matrix n n R) ∈ specialOrthogonalGroup n R := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
  change (g : Matrix n n R)ᵀ * 1 * g = 1 ↔ _
  rw [Matrix.mul_one]
  exact ⟨fun h => ⟨h, g.2⟩, fun h => h.1⟩

/-- `U(n, 1, ℂ/ℝ)` is Mathlib's `unitaryGroup n ℂ`. -/
theorem unitaryGroupOf_conjAe_one_iff {n : Type*} [Fintype n] [DecidableEq n] (g : GL n ℂ) :
    g ∈ unitaryGroupOf Complex.conjAe (1 : Matrix n n ℂ) ↔
      (g : Matrix n n ℂ) ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff']
  change ((g : Matrix n n ℂ).map Complex.conjAe)ᵀ * 1 * g = 1 ↔ _
  rw [Matrix.mul_one]
  rfl

/-- The hyperbolic rotation `[[5/3, 4/3], [4/3, 5/3]] ∈ GL₂(ℂ)`. -/
def hypTestElt : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero !![5/3, 4/3; 4/3, 5/3] (by rw [det_fin_two_of]; norm_num)

/-- The hyperbolic rotation lies in `U(1,1) = U(2, diag(1, -1), ℂ/ℝ)`. -/
theorem hypTestElt_mem :
    hypTestElt ∈ unitaryGroupOf Complex.conjAe (diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) ℂ) := by
  change ((hypTestElt : Matrix (Fin 2) (Fin 2) ℂ).map Complex.conjAe)ᵀ * diagonal ![1, -1] *
    (hypTestElt : Matrix (Fin 2) (Fin 2) ℂ) = diagonal ![1, -1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hypTestElt, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;> norm_num

/-- The hyperbolic rotation is not in `U(2) = U(2, 1, ℂ/ℝ)`. -/
theorem hypTestElt_not_mem_one :
    hypTestElt ∉ unitaryGroupOf Complex.conjAe (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro h
  have h' : ((hypTestElt : Matrix (Fin 2) (Fin 2) ℂ).map Complex.conjAe)ᵀ * 1 * hypTestElt = 1 := h
  have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h'
  norm_num [hypTestElt, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] at this

/-- `SO(0, J, R) = SL₀(R)`: in dimension zero every `g` satisfies `gᵀJg = J`. -/
theorem specialOrthogonalGroupOf_fin_zero {R : Type*} [CommRing R]
    (J : Matrix (Fin 0) (Fin 0) R) : specialOrthogonalGroupOf J = ⊤ :=
  eq_top_iff.2 fun _ _ => Matrix.ext fun i => i.elim0

/-- `U(0, J, E/F) = GL₀(E)`: in dimension zero every `g` satisfies `σ(g)ᵀJg = J`. -/
theorem unitaryGroupOf_fin_zero {F E : Type*} [CommRing F] [CommRing E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (J : Matrix (Fin 0) (Fin 0) E) : unitaryGroupOf σ J = ⊤ :=
  eq_top_iff.2 fun _ _ => Matrix.ext fun i => i.elim0

end Matrix

namespace SplitOctonion

/-- `n(xy) = n(x) n(y)`: Zorn's algebra is a composition algebra. -/
theorem norm_mul {R : Type*} [CommRing R] (x y : Fin 8 → R) :
    norm (mul x y) = norm x * norm y := by
  simp [norm, mul, cross_apply, dotProduct, Fin.sum_univ_three]
  ring

/-- `(0, 0, e₁, 0)(0, 0, e₂, 0) = (0, −e₃, 0, 0)`. -/
theorem mul_single_four_five :
    mul (Pi.single 4 1 : Fin 8 → ℚ) (Pi.single 5 1) = -Pi.single 3 1 := by
  ext i
  fin_cases i <;> simp [mul, cross_apply, dotProduct, Fin.sum_univ_three]

/-- `n(1, 1, 1, 1, 1, 1, 1, 1) = 1 − 3 = −2`. -/
theorem norm_ones : norm (fun _ => (1 : ℚ)) = -2 := by
  simp [norm, dotProduct, Fin.sum_univ_three]
  norm_num

/-- The torus element `t = (1, diag(2, 1/2, 1), diag(1/2, 2, 1), 1)`. -/
def torusElt : GL (Fin 8) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero (diagonal ![1, 2, 1/2, 1, 1/2, 2, 1, 1])
    (by rw [det_diagonal]; norm_num [Fin.prod_univ_succ])

/-- `t ∈ G₂(ℚ)`. -/
theorem torusElt_mem : torusElt ∈ autGroup ℚ := by
  intro x y
  ext i
  fin_cases i <;>
    simp [torusElt, mulVec_diagonal, mul, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- `s = (1, 2·I₃, ½·I₃, 1)` is not in `G₂(ℚ)` (`λ³ ≠ 1`). -/
theorem scaleElt_not_mem :
    GeneralLinearGroup.mkOfDetNeZero (diagonal ![1, 2, 2, 2, 1/2, 1/2, 1/2, 1])
      (by rw [det_diagonal]; norm_num [Fin.prod_univ_succ]) ∉ autGroup ℚ := by
  intro h
  have := congrFun (h (Pi.single 4 1) (Pi.single 5 1)) (⟨3, by norm_num⟩ : Fin 8)
  simp [mulVec_diagonal, mul, cross_apply, dotProduct, Fin.sum_univ_three] at this
  norm_num at this

/-- `|Δ| = 12`. -/
theorem g2Roots_card : g2Roots.card = 12 := by decide

/-- Every root lies in the plane `a + b + c = 0`. -/
theorem g2Roots_sum : ∀ r ∈ g2Roots, r 0 + r 1 + r 2 = 0 := by decide

/-- Six long roots, of squared length `6` (the short ones have `2`). -/
theorem g2Roots_long : (g2Roots.filter fun r => r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 = 6).card = 6 := by
  decide

/-- The long simple root `β₁ = 2e₁ − e₂ − e₃`. -/
def beta1 : g2Roots := ⟨![2, -1, -1], by decide⟩

/-- The short simple root `β₆ = −e₁ + e₂`. -/
def beta6 : g2Roots := ⟨![-1, 1, 0], by decide⟩

/-- `s_{β₁}(β₆) = β₆ + β₁ = e₁ − e₃` (Cartan integer `⟨β₆, β₁^∨⟩ = −1`). -/
theorem rootReflection_beta1_beta6 : (rootReflection beta1 beta6 : Fin 3 → ℤ) = ![1, 0, -1] := by
  decide

/-- The twelve products `(s_{β₁} s_{β₆})ᵏ` and `(s_{β₁} s_{β₆})ᵏ s_{β₁}`, `0 ≤ k < 6`. -/
def weylElements : Finset (Equiv.Perm g2Roots) :=
  Finset.univ.image fun p : Fin 6 × Bool =>
    (rootReflection beta1 * rootReflection beta6) ^ (p.1 : ℕ) *
      if p.2 then rootReflection beta1 else 1

/-- `W` is exactly the twelve products. -/
theorem mem_weylGroup_iff (w : Equiv.Perm g2Roots) : w ∈ weylGroup ↔ w ∈ weylElements := by
  have hmul : ∀ α : g2Roots, ∀ w ∈ weylElements, rootReflection α * w ∈ weylElements := by
    decide
  constructor
  · intro hw
    induction hw using Subgroup.closure_induction_left with
    | one => decide
    | mul_left x hx y _ ih => obtain ⟨α, rfl⟩ := hx; exact hmul α y ih
    | inv_mul_cancel x hx y _ ih => obtain ⟨α, rfl⟩ := hx; exact hmul α y ih
  · intro hw
    obtain ⟨⟨k, b⟩, -, rfl⟩ := Finset.mem_image.1 hw
    refine mul_mem (pow_mem (mul_mem (Subgroup.subset_closure (Set.mem_range_self _))
      (Subgroup.subset_closure (Set.mem_range_self _))) _) ?_
    split_ifs
    exacts [Subgroup.subset_closure (Set.mem_range_self _), one_mem _]

/-- `|W| = 12`. -/
theorem card_weylGroup : Nat.card weylGroup = 12 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight mem_weylGroup_iff), Nat.card_eq_fintype_card,
    Fintype.card_coe]
  decide

/-- `W` is generated by the two simple reflections `s_{β₁}, s_{β₆}`. -/
theorem weylGroup_eq_closure_simple :
    weylGroup = Subgroup.closure {rootReflection beta1, rootReflection beta6} := by
  refine le_antisymm (fun w hw => ?_) (Subgroup.closure_mono ?_)
  · obtain ⟨⟨k, b⟩, -, rfl⟩ := Finset.mem_image.1 ((mem_weylGroup_iff w).1 hw)
    refine mul_mem (pow_mem (mul_mem (Subgroup.subset_closure (by simp))
      (Subgroup.subset_closure (by simp))) _) ?_
    split_ifs
    exacts [Subgroup.subset_closure (by simp), one_mem _]
  · rintro _ (rfl | rfl) <;> exact Set.mem_range_self _

/-- The roots of `g2RootPairing` are the first two coordinates `(α₁, α₂)` of `α ∈ Δ`. -/
theorem g2RootPairing_root (a : g2Roots) :
    g2RootPairing.root a = ![(a.1 0 : ℚ), (a.1 1 : ℚ)] := by
  ext k; fin_cases k <;> rfl

/-- The coroot of `α` in dual coordinates: `(2(2α₁ + α₂), 2(α₁ + 2α₂))/(α·α)`. -/
theorem g2RootPairing_coroot (a : g2Roots) :
    g2RootPairing.coroot a = ![((2 * (2 * a.1 0 + a.1 1) / (a.1 ⬝ᵥ a.1) : ℤ) : ℚ),
      ((2 * (a.1 0 + 2 * a.1 1) / (a.1 ⬝ᵥ a.1) : ℤ) : ℚ)] := by
  ext k; fin_cases k <;> rfl

/-- The pairing `⟨α, β^∨⟩` of `g2RootPairing` as an integer. -/
theorem g2RootPairing_pairing (a b : g2Roots) :
    g2RootPairing.pairing a b = ((a.1 0 * (2 * (2 * b.1 0 + b.1 1) / (b.1 ⬝ᵥ b.1)) +
      a.1 1 * (2 * (b.1 0 + 2 * b.1 1) / (b.1 ⬝ᵥ b.1)) : ℤ) : ℚ) := by
  rw [← RootPairing.root_coroot_eq_pairing, g2RootPairing_root, g2RootPairing_coroot]
  change dotProductEquiv ℚ (Fin 2) _ _ = _
  simp [dotProduct, Fin.sum_univ_two]

/-- `⟨β₁, β₆^∨⟩ = −3`: the long simple root against the short one (`G₂`'s Cartan integer). -/
theorem g2RootPairing_pairing_beta1_beta6 : g2RootPairing.pairing beta1 beta6 = -3 := by
  rw [g2RootPairing_pairing]; decide

/-- The reflection permutations of `g2RootPairing` are the reflections `s_α` of `Δ`. -/
theorem g2RootPairing_reflectionPerm : g2RootPairing.reflectionPerm = rootReflection := rfl

/-- `W` is the range of Mathlib's `weylGroupToPerm` of `g2RootPairing` (the Weyl group of the
root pairing acting on `Δ`). -/
theorem weylGroup_eq_range_weylGroupToPerm :
    weylGroup = g2RootPairing.weylGroupToPerm.range := by
  rw [RootPairing.range_weylGroupToPerm, g2RootPairing_reflectionPerm]
  rfl

/-- `g2RootPairing` is crystallographic. -/
theorem isCrystallographic_g2RootPairing : g2RootPairing.IsCrystallographic :=
  ⟨fun a b => ⟨_, by rw [g2RootPairing_pairing, eq_intCast]⟩⟩

/-- `g2RootPairing` is reduced: two roots that are not `±` each other are independent. -/
theorem isReduced_g2RootPairing : g2RootPairing.IsReduced := by
  have hdet : ∀ a ∈ g2Roots, ∀ b ∈ g2Roots, a ≠ b → a ≠ -b → a 0 * b 1 - a 1 * b 0 ≠ 0 := by
    decide
  refine ⟨fun i j h => ?_⟩
  by_contra hne
  push Not at hne
  apply h
  have hij : i.1 ≠ j.1 := fun e => hne.1 (by rw [Subtype.ext e])
  have hij' : i.1 ≠ -j.1 := fun e => hne.2 (by
    rw [g2RootPairing_root, g2RootPairing_root, e]; ext k; fin_cases k <;> simp)
  have hd : ((i.1 0 : ℚ) * j.1 1 - i.1 1 * j.1 0) ≠ 0 := by
    exact_mod_cast hdet _ i.2 _ j.2 hij hij'
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h0 := congrFun hst 0
  have h1 := congrFun hst 1
  simp only [g2RootPairing_root, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  constructor
  · refine (mul_eq_zero.1 (?_ : s * ((i.1 0 : ℚ) * j.1 1 - i.1 1 * j.1 0) = 0)).resolve_right hd
    linear_combination (j.1 1 : ℚ) * h0 - (j.1 0 : ℚ) * h1
  · refine (mul_eq_zero.1 (?_ : t * ((i.1 0 : ℚ) * j.1 1 - i.1 1 * j.1 0) = 0)).resolve_right hd
    linear_combination (i.1 0 : ℚ) * h1 - (i.1 1 : ℚ) * h0

/-- The short root `e₁ − e₃`, with coordinates `(1, 0)`. -/
def shortRootA : g2Roots := ⟨![1, 0, -1], by decide⟩

/-- The short root `e₂ − e₃`, with coordinates `(0, 1)`. -/
def shortRootB : g2Roots := ⟨![0, 1, -1], by decide⟩

/-- The long root `−e₁ + 2e₂ − e₃`, whose coroot has dual coordinates `(0, 1)`. -/
def longRootC : g2Roots := ⟨![-1, 2, -1], by decide⟩

/-- `g2RootPairing` is irreducible: a nonzero subspace stable under every `s_α` contains a root,
hence (the roots pair nontrivially with `e₁ − e₃` or `e₂ − e₃`) both of these, which span. -/
theorem isIrreducible_g2RootPairing : g2RootPairing.IsIrreducible := by
  refine RootPairing.IsIrreducible.mk' _ fun q hq hne => ?_
  set P := g2RootPairing
  have refl_mem : ∀ j, ∀ v ∈ q, P.coroot' j v • P.root j ∈ q := fun j v hv => by
    have h := (Module.End.mem_invtSubmodule _).1 (hq j) hv
    rw [Submodule.mem_comap, LinearEquiv.coe_coe, RootPairing.reflection_apply] at h
    simpa using q.sub_mem hv h
  have step : ∀ i j, P.root i ∈ q → P.pairing i j ≠ 0 → P.root j ∈ q := fun i j hi hij => by
    have h := refl_mem j _ hi
    change P.pairing i j • P.root j ∈ q at h
    simpa [hij] using q.smul_mem (P.pairing i j)⁻¹ h
  have hcor : ∀ j v, P.coroot' j v = v 0 * ((2 * (2 * j.1 0 + j.1 1) / (j.1 ⬝ᵥ j.1) : ℤ) : ℚ) +
      v 1 * ((2 * (j.1 0 + 2 * j.1 1) / (j.1 ⬝ᵥ j.1) : ℤ) : ℚ) := fun j v => by
    change dotProductEquiv ℚ (Fin 2) v (P.coroot j) = _
    rw [g2RootPairing_coroot]
    simp [dotProduct, Fin.sum_univ_two]
  have hAB : ∀ i : g2Roots, P.pairing i shortRootA ≠ 0 ∨ P.pairing i shortRootB ≠ 0 := by
    have : ∀ a ∈ g2Roots,
        a 0 * (2 * (2 * 1 + 0) / 2) + a 1 * (2 * (1 + 2 * 0) / 2) ≠ 0 ∨
          a 0 * (2 * (2 * 0 + 1) / 2) + a 1 * (2 * (0 + 2 * 1) / 2) ≠ 0 := by decide
    intro i
    rw [g2RootPairing_pairing, g2RootPairing_pairing]
    exact_mod_cast this _ i.2
  have hAB' : P.pairing shortRootA shortRootB ≠ 0 := by rw [g2RootPairing_pairing]; decide
  have hBA' : P.pairing shortRootB shortRootA ≠ 0 := by rw [g2RootPairing_pairing]; decide
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff q).1 hne
  obtain ⟨i, hi⟩ : ∃ i, P.root i ∈ q := by
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun h1 => hv0 (by ext k; fin_cases k <;> simp [h0, h1])
      refine ⟨longRootC, ?_⟩
      have h := q.smul_mem (P.coroot' longRootC v)⁻¹ (refl_mem longRootC v hv)
      rwa [smul_smul, inv_mul_cancel₀ (by rw [hcor]; simpa [h0, longRootC] using h1),
        one_smul] at h
    · refine ⟨beta1, ?_⟩
      have h := q.smul_mem (P.coroot' beta1 v)⁻¹ (refl_mem beta1 v hv)
      rwa [smul_smul, inv_mul_cancel₀ (by rw [hcor]; simpa [beta1] using h0), one_smul] at h
  have hA : P.root shortRootA ∈ q ∧ P.root shortRootB ∈ q := by
    rcases hAB i with h | h
    · have hA := step _ _ hi h; exact ⟨hA, step _ _ hA hAB'⟩
    · have hB := step _ _ hi h; exact ⟨step _ _ hB hBA', hB⟩
  refine eq_top_iff.2 fun w _ => ?_
  have hw : w = w 0 • P.root shortRootA + w 1 • P.root shortRootB := by
    rw [g2RootPairing_root, g2RootPairing_root]
    ext k; fin_cases k <;> simp [shortRootA, shortRootB]
  rw [hw]
  exact q.add_mem (q.smul_mem _ hA.1) (q.smul_mem _ hA.2)

/-- `Δ` is the root system `𝔤₂`: `g2RootPairing` is crystallographic, reduced and irreducible,
with a pairing `−3` (Mathlib's `RootPairing.IsG2`). -/
theorem isG2_g2RootPairing : g2RootPairing.IsG2 := by
  have := isCrystallographic_g2RootPairing
  have := isReduced_g2RootPairing
  have := isIrreducible_g2RootPairing
  refine ⟨⟨beta1, beta6, ?_⟩⟩
  have h := g2RootPairing.algebraMap_pairingIn ℤ beta1 beta6
  rw [g2RootPairing_pairing_beta1_beta6, eq_intCast] at h
  exact_mod_cast h

/-- The weights of `λ₀ = (3, −2, −1)` on `𝕆`: `(0, 3, −2, −1, −3, 2, 1, 0)`. -/
theorem cocharWeight_standardCocharacter_zero :
    cocharWeight (standardCocharacter 0) = ![0, 3, -2, -1, -3, 2, 1, 0] := by
  decide

/-- `t ∈ P₀`: the torus lies in the minimal parabolic. -/
theorem torusElt_mem_standardParabolic_zero : torusElt ∈ standardParabolic ℚ 0 :=
  ⟨torusElt_mem, fun _ _ h => diagonal_apply_ne _ fun hij => lt_irrefl _ (hij ▸ h)⟩

/-- `P₀ ≤ P₁ ⊓ P₂`: `λ₁, λ₂` lie on walls of the closed chamber of `λ₀`, so `wt_i(λ_j) < wt_k(λ_j)`
forces `wt_i(λ₀) < wt_k(λ₀)`. -/
theorem standardParabolic_zero_le (R : Type*) [CommRing R] :
    standardParabolic R 0 ≤ standardParabolic R 1 ⊓ standardParabolic R 2 := by
  have h1 : ∀ i k, cocharWeight (standardCocharacter 1) i <
      cocharWeight (standardCocharacter 1) k →
      cocharWeight (standardCocharacter 0) i < cocharWeight (standardCocharacter 0) k := by decide
  have h2 : ∀ i k, cocharWeight (standardCocharacter 2) i <
      cocharWeight (standardCocharacter 2) k →
      cocharWeight (standardCocharacter 0) i < cocharWeight (standardCocharacter 0) k := by decide
  intro g hg
  exact ⟨⟨hg.1, fun i k h => hg.2 i k (h1 i k h)⟩, ⟨hg.1, fun i k h => hg.2 i k (h2 i k h)⟩⟩

/-- The rotation `r = (1, R, R, 1)`, `R(v₁, v₂, v₃) = (v₁, −v₃, v₂)` (in `SO₃ ⊂ SL₃ ⊂ G₂`): a
point of the root `SL₂` of the long root `β₁ ↦ ε₃ − ε₂`. -/
def rotElt : GL (Fin 8) ℚ where
  val := !![1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, -1, 0, 0, 0, 0;
      0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, -1, 0;
      0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1]
  inv := !![1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0;
      0, 0, -1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0;
      0, 0, 0, 0, 0, -1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]

/-- `r ∈ G₂(ℚ)`. -/
theorem rotElt_mem : rotElt ∈ autGroup ℚ := by
  intro x y
  ext i
  fin_cases i <;>
    simp [rotElt, mulVec, dotProduct, Fin.sum_univ_succ, mul, cross_apply] <;>
    ring

/-- `r ∈ G₂(ℚ)` but `r ∉ P₀`: its entry `r₂₃ = −1` has `wt₂(λ₀) = −2 < −1 = wt₃(λ₀)`. -/
theorem rotElt_not_mem_standardParabolic_zero :
    rotElt ∈ autGroup ℚ ∧ rotElt ∉ standardParabolic ℚ 0 :=
  ⟨rotElt_mem, fun h => by
    have := h.2 2 3 (by decide)
    simp [rotElt] at this⟩

/-- `r ∈ L₁`: the Levi factor of `P₁` contains the root group of `±β₁` (and `r ∉ P₀`). -/
theorem rotElt_mem_standardLevi_one : rotElt ∈ standardLevi ℚ 1 := by
  refine ⟨⟨rotElt_mem, ?_⟩, ⟨rotElt_mem, ?_⟩⟩ <;>
  · intro i k h
    fin_cases i <;> fin_cases k <;> simp_all [rotElt, cocharWeight, standardCocharacter]

/-- The unipotent `u = (1, 1 + E₁₂, 1 − E₂₁, 1)` (in `SL₃ ⊂ G₂`): `v ↦ (v₁ + v₂, v₂, v₃)`,
`w ↦ (w₁, w₂ − w₁, w₃)`. -/
def unipElt : GL (Fin 8) ℚ where
  val := !![1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 1, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0;
      0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, -1, 1, 0, 0;
      0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1]
  inv := !![1, 0, 0, 0, 0, 0, 0, 0; 0, 1, -1, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0;
      0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 1, 1, 0, 0;
      0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]

/-- `u ∈ G₂(ℚ)`. -/
theorem unipElt_mem : unipElt ∈ autGroup ℚ := by
  intro x y
  ext i
  fin_cases i <;>
    simp [unipElt, mulVec, dotProduct, Fin.sum_univ_succ, mul, cross_apply] <;>
    ring

/-- `u ∈ P₂ \ L₂`: the Levi factor is a proper subgroup of the parabolic. -/
theorem unipElt_mem_standardParabolic_two_not_mem_standardLevi :
    unipElt ∈ standardParabolic ℚ 2 ∧ unipElt ∉ standardLevi ℚ 2 := by
  refine ⟨⟨unipElt_mem, fun i k h => ?_⟩, fun h => ?_⟩
  · fin_cases i <;> fin_cases k <;> simp_all [unipElt, cocharWeight, standardCocharacter]
  · have := h.2.2 1 2 (by decide)
    simp [unipElt] at this

end SplitOctonion

namespace SplitAlbert

/-- `N(E) = 1`. -/
theorem norm_unit : norm (unit : Fin 27 → ℚ) = 1 := by
  simp [norm, unit, SplitOctonion.norm, SplitOctonion.mul, dotProduct,
    Fin.sum_univ_three]

/-- `X = (0, 0, 0; 1, 1, 1)`, the octonion units off the diagonal. -/
def onesElt : Fin 27 → ℚ := fun i =>
  if (i : ℕ) < 3 then 0 else if ((i : ℕ) - 3) % 8 = 0 ∨ ((i : ℕ) - 3) % 8 = 7 then 1 else 0

/-- `N(0, 0, 0; 1, 1, 1) = t(1) = 2`. -/
theorem norm_ones : norm onesElt = 2 := by
  simp [norm, onesElt, SplitOctonion.norm, SplitOctonion.mul, dotProduct,
    Fin.sum_univ_three]
  norm_num

/-- The scaling `(4, 1/4, 1; ½a, 2b, c)`: it preserves `N` but moves `E`. -/
def scaleElt : GL (Fin 27) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero (diagonal fun i => if (i : ℕ) = 0 then 4 else
      if (i : ℕ) = 1 then 1/4 else if (i : ℕ) < 3 then 1 else if (i : ℕ) < 11 then 1/2 else
      if (i : ℕ) < 19 then 2 else 1)
    (by rw [det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => by split_ifs <;> norm_num)

/-- The scaling is not in `F₄(ℚ)`. -/
theorem scaleElt_not_mem : scaleElt ∉ autGroup ℚ := by
  intro h
  have := congrFun h.2 0
  norm_num [scaleElt, mulVec_diagonal, unit] at this

/-- The sign change `(α; a, b, c) ↦ (α; −a, −b, c)` over `ℝ`. -/
def signElt : GL (Fin 27) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero
    (diagonal fun i => if (i : ℕ) < 19 ∧ 3 ≤ (i : ℕ) then -1 else 1)
    (by rw [det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => by split_ifs <;> norm_num)

/-- The sign change lies in `F₄(ℝ)`. -/
theorem signElt_mem : signElt ∈ autGroup ℝ := by
  refine ⟨fun S _ _ x => ?_, ?_⟩
  · simp [signElt, diagonal_map, apply_ite, mulVec_diagonal, norm, SplitOctonion.norm,
      SplitOctonion.mul, cross_apply, dotProduct, Fin.sum_univ_three]
  · ext i
    have key : ∀ j : Fin 27, (if (j : ℕ) < 19 ∧ 3 ≤ (j : ℕ) then (-1 : ℝ) else 1) *
        (if (j : ℕ) < 3 then 1 else 0) = if (j : ℕ) < 3 then 1 else 0 := fun j => by
      split_ifs <;> first | omega | norm_num
    simpa [signElt, mulVec_diagonal, unit] using key i

/-- The sign change `(α; a, b, c) ↦ (α; a, −b, −c)` over `ℝ`. -/
def signEltBC : GL (Fin 27) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero (diagonal fun i => if 11 ≤ (i : ℕ) then -1 else 1)
    (by rw [det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => by split_ifs <;> norm_num)

/-- The second sign change lies in `F₄(ℝ)`. -/
theorem signEltBC_mem : signEltBC ∈ autGroup ℝ := by
  refine ⟨fun S _ _ x => ?_, ?_⟩
  · simp [signEltBC, diagonal_map, apply_ite, mulVec_diagonal, norm, SplitOctonion.norm,
      SplitOctonion.mul, cross_apply, dotProduct, Fin.sum_univ_three]
    ring
  · ext i
    have key : ∀ j : Fin 27, (if 11 ≤ (j : ℕ) then (-1 : ℝ) else 1) *
        (if (j : ℕ) < 3 then 1 else 0) = if (j : ℕ) < 3 then 1 else 0 := fun j => by
      split_ifs <;> first | omega | norm_num
    simpa [signEltBC, mulVec_diagonal, unit] using key i

theorem signElt_mul_self : signElt * signElt = 1 := by
  refine Units.ext ?_
  simp only [signElt, Units.val_mul, GeneralLinearGroup.val_mkOfDetNeZero, diagonal_mul_diagonal,
    Units.val_one, ← diagonal_one]
  congr 1
  funext i
  split_ifs <;> norm_num

theorem signEltBC_mul_self : signEltBC * signEltBC = 1 := by
  refine Units.ext ?_
  simp only [signEltBC, Units.val_mul, GeneralLinearGroup.val_mkOfDetNeZero,
    diagonal_mul_diagonal, Units.val_one, ← diagonal_one]
  congr 1
  funext i
  split_ifs <;> norm_num

end SplitAlbert

namespace LinearAlgebraicGroup

/-- The trivial `ℚ`-group `GL₀`. -/
def trivialGL : LinearAlgebraicGroup 0 where
  eqns := ∅
  isSubgroup _ _ _ := ⟨⊤, fun g => by simp⟩

/-- The trivial group is not a `ℚ`-form of `F_{4,4}(ℝ) × compact`. -/
theorem isEmpty_splitF4Form_trivialGL : IsEmpty trivialGL.SplitF4Form := by
  refine ⟨fun D => ?_⟩
  have hsub : ∀ a b : trivialGL.points ℝ, a = b :=
    fun a b => Subtype.ext (Units.ext (Matrix.ext fun i => Fin.elim0 i))
  obtain ⟨p, hp⟩ := D.realIso.surjective (⟨SplitAlbert.signElt, SplitAlbert.signElt_mem⟩, 1)
  have h1 : D.realIso p = D.realIso 1 := by rw [hsub p 1]
  rw [hp, map_one] at h1
  have h2 := congrArg (fun q => ((q.1 : GL (Fin 27) ℝ) : Matrix (Fin 27) (Fin 27) ℝ) 3 3) h1
  norm_num [SplitAlbert.signElt, Matrix.diagonal_apply_eq] at h2

/-- `GL₁` over `ℚ` (no equations). -/
def glOne : LinearAlgebraicGroup 1 where
  eqns := ∅
  isSubgroup _ _ _ := ⟨⊤, fun g => by simp⟩

/-- `GL₁` is not a `ℚ`-form of `F_{4,4}(ℝ) × compact`: `GL₁(ℝ)` has two elements of square `1`,
`F₄(ℝ)` has at least three (`1` and the sign changes of `(a, b)` and of `(b, c)`). -/
theorem isEmpty_splitF4Form_glOne : IsEmpty glOne.SplitF4Form := by
  refine ⟨fun D => ?_⟩
  let e : glOne.points ℝ → ℝ := fun p => ((p : GL (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) 0 0
  have hent : ∀ p q : glOne.points ℝ, e p = e q → p = q := fun p q h =>
    Subtype.ext (Units.ext (Matrix.ext fun i j => by fin_cases i; fin_cases j; exact h))
  have hsq : ∀ p : glOne.points ℝ, p * p = 1 → e p = 1 ∨ e p = -1 := fun p hp => by
    have := congrArg e hp
    simp only [e, Subgroup.coe_mul, Units.val_mul, mul_apply, Fin.sum_univ_one,
      OneMemClass.coe_one, Units.val_one, one_apply_eq] at this
    exact mul_self_eq_one_iff.1 this
  have he1 : e 1 = 1 := by simp [e]
  let p : SplitAlbert.autGroup ℝ → glOne.points ℝ := fun s => D.realIso.symm (s, 1)
  have hp : ∀ s, s * s = 1 → p s * p s = 1 := fun s hs => by
    simp only [p, ← map_mul, Prod.mk_mul_mk, hs, mul_one, Prod.mk_one_one, map_one]
  have hpne : ∀ s, s ≠ 1 → s * s = 1 → e (p s) = -1 := fun s hs hss =>
    (hsq _ (hp s hss)).resolve_left fun h1 => hs (by
      have h := congrArg D.realIso (hent _ _ (h1.trans he1.symm))
      simp only [p, ContinuousMulEquiv.apply_symm_apply, map_one, Prod.mk_eq_one] at h
      exact h.1)
  let s1 : SplitAlbert.autGroup ℝ := ⟨SplitAlbert.signElt, SplitAlbert.signElt_mem⟩
  let s2 : SplitAlbert.autGroup ℝ := ⟨SplitAlbert.signEltBC, SplitAlbert.signEltBC_mem⟩
  have h33 : ∀ s t : SplitAlbert.autGroup ℝ, s = t →
      ((s : GL (Fin 27) ℝ) : Matrix (Fin 27) (Fin 27) ℝ) 3 3 =
        ((t : GL (Fin 27) ℝ) : Matrix (Fin 27) (Fin 27) ℝ) 3 3 := fun s t h => by rw [h]
  have h1919 : ∀ s t : SplitAlbert.autGroup ℝ, s = t →
      ((s : GL (Fin 27) ℝ) : Matrix (Fin 27) (Fin 27) ℝ) 19 19 =
        ((t : GL (Fin 27) ℝ) : Matrix (Fin 27) (Fin 27) ℝ) 19 19 := fun s t h => by rw [h]
  have hs1 : s1 ≠ 1 := fun h => by
    have := h33 _ _ h
    norm_num [s1, SplitAlbert.signElt, Matrix.diagonal_apply_eq] at this
  have hs2 : s2 ≠ 1 := fun h => by
    have := h1919 _ _ h
    norm_num [s2, SplitAlbert.signEltBC, Matrix.diagonal_apply_eq] at this
  have hs12 : s1 ≠ s2 := fun h => by
    have := h33 _ _ h
    norm_num [s1, s2, SplitAlbert.signElt, SplitAlbert.signEltBC, Matrix.diagonal_apply_eq] at this
  have hq1 := hpne s1 hs1 (Subtype.ext SplitAlbert.signElt_mul_self)
  have hq2 := hpne s2 hs2 (Subtype.ext SplitAlbert.signEltBC_mul_self)
  exact hs12 (by simpa [p] using congrArg D.realIso (hent _ _ (hq1.trans hq2.symm)))

end LinearAlgebraicGroup

namespace Subgroup.LanglandsDecomposition

variable {G : Type*} [Group G] [TopologicalSpace G] {P K : Subgroup G}

/-- `M ∩ A = 1` (from the uniqueness of `P = MAN`). -/
theorem anisotropic_inf_vectorPart (D : P.LanglandsDecomposition K) :
    D.anisotropic ⊓ D.vectorPart = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  have hP : x ∈ P := D.le (mem_sup_left (mem_sup_left hx.1))
  obtain ⟨_, _, huniq⟩ := D.factor x hP
  have h1 := huniq (⟨x, hx.1⟩, 1, 1) (by simp)
  have h2 := huniq (1, ⟨x, hx.2⟩, 1) (by simp)
  simpa using congrArg (fun y => (y.1 : G)) (h1.trans h2.symm)

/-- `M ∩ N = 1` (from the uniqueness of `P = MAN`). -/
theorem anisotropic_inf_unipotent (D : P.LanglandsDecomposition K) :
    D.anisotropic ⊓ D.unipotent = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  have hP : x ∈ P := D.le (mem_sup_left (mem_sup_left hx.1))
  obtain ⟨_, _, huniq⟩ := D.factor x hP
  have h1 := huniq (⟨x, hx.1⟩, 1, 1) (by simp)
  have h2 := huniq (1, 1, ⟨x, hx.2⟩) (by simp)
  simpa using congrArg (fun y => (y.1 : G)) (h1.trans h2.symm)

variable [IsTopologicalGroup G] (D : P.LanglandsDecomposition K)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- `Ind_P^G(σ ⊗ χ)` is stable under right translation. -/
theorem inducedSpace_le_comap (σ : Representation ℂ D.anisotropic V)
    (χ : D.vectorPart →ₜ* Circle) (x : G) :
    D.inducedSpace σ χ ≤ (D.inducedSpace σ χ).comap (rightRegular G V x) := by
  intro f hf m a n g
  simpa [rightRegular, mul_assoc] using hf m a n (g * x)

/-- The radical lies in the spherical span. -/
theorem sphericalRadical_le_sphericalSpan [CompactSpace K] (σ : Representation ℂ D.anisotropic V)
    (χ : D.vectorPart →ₜ* Circle) : D.sphericalRadical σ χ ≤ D.sphericalSpan σ χ :=
  sSup_le fun _ hU => hU.1

/-- `IP(σ, χ)` is the restriction of the quotient representation. -/
theorem sphericalInduced_apply [CompactSpace K] (σ : Representation ℂ D.anisotropic V)
    (χ : D.vectorPart →ₜ* Circle) (g : G)
    (x : (D.sphericalSpan σ χ).map (D.sphericalRadical σ χ).mkQ) :
    ((D.sphericalInduced σ χ g x : _) : C(G, V) ⧸ D.sphericalRadical σ χ) =
      Representation.quotient (rightRegular G V) (D.sphericalRadical σ χ) (fun g => by
        unfold sphericalRadical
        exact sSup_le fun U hU => (hU.2.1 g).trans (Submodule.comap_mono (le_sSup hU))) g x :=
  rfl

end Subgroup.LanglandsDecomposition

section SL2

open Filter Topology MeasureTheory
open scoped MatrixGroups

namespace Subgroup.LanglandsDecomposition

/-- `P = G = M`, `A = N = 1`, `ρ = 0`: the Langlands decomposition of a compact `G` as a
parabolic of itself (`M = G` has no split part; `IP₀(1)` is the trivial representation). -/
def topDecomposition (G : Type*) [Group G] [TopologicalSpace G] [T1Space G] [CompactSpace G]
    (K : Subgroup G) : (⊤ : Subgroup G).LanglandsDecomposition K where
  anisotropic := ⊤
  vectorPart := ⊥
  unipotent := ⊥
  le := le_top
  factor p _ := ⟨(⟨p, mem_top p⟩, 1, 1), by simp, fun x hx => by
    obtain ⟨m, a, n⟩ := x
    have ha : a = 1 := Subsingleton.elim _ _
    have hn : n = 1 := Subsingleton.elim _ _
    subst ha hn
    simp only [OneMemClass.coe_one, mul_one] at hx
    ext1
    · exact Subtype.ext hx
    · rfl⟩
  normal p _ n hn := by rw [mem_bot] at hn ⊢; simp [hn]
  comm m _ a ha := by rw [mem_bot] at ha; simp [ha]
  rank := 0
  vector :=
    { toFun := fun _ => 1, invFun := fun _ => 1, left_inv := fun _ => Subsingleton.elim _ _,
      right_inv := fun _ => Subsingleton.elim _ _, map_mul' := fun _ _ => by simp }
  continuous_vector := continuous_const
  inf_le := inf_le_right
  anisotropic_hom φ hφ := by
    have : CompactSpace (⊤ : Subgroup G) :=
      isCompact_iff_compactSpace.1 (by simpa using (isCompact_univ : IsCompact (Set.univ : Set G)))
    have hC := (isCompact_range (continuous_toAdd.comp hφ)).bddAbove
    obtain ⟨C, hC⟩ := hC
    refine MonoidHom.ext fun m => ?_
    rw [MonoidHom.one_apply]
    by_contra hm
    set t := Multiplicative.toAdd (φ m)
    have ht : t ≠ 0 := fun h => hm (toAdd_eq_zero.1 h)
    have hb : ∀ n : ℕ, n * |t| ≤ C := fun n => by
      rcases le_total 0 t with h | h
      · have := hC ⟨m ^ n, rfl⟩
        simp only [Function.comp_apply, map_pow, toAdd_pow, nsmul_eq_mul] at this
        rwa [abs_of_nonneg h]
      · have := hC ⟨m⁻¹ ^ n, rfl⟩
        simp only [Function.comp_apply, map_pow, map_inv, toAdd_pow, toAdd_inv,
          nsmul_eq_mul] at this
        rwa [abs_of_nonpos h]
    obtain ⟨n, hn⟩ := exists_nat_gt (C / |t|)
    exact absurd (hb n) (not_le.2 ((div_lt_iff₀ (abs_pos.2 ht)).1 hn))
  dynamic := ⟨1, one_mem _, fun g => by simp [mem_bot, tendsto_const_nhds_iff],
    fun g => by simp only [mem_top, true_iff]; exact ⟨g, by simpa using tendsto_const_nhds⟩⟩
  rho := 0
  rho_haar v μ _ S := by simp

/-- `G = P = ℝ_{>0}` (`Multiplicative ℝ`) has no Langlands decomposition with `M = G` (and so
`A = 1`): `M = ℝ_{>0}` would carry the nontrivial continuous character `id`. The decomposition
of `G` as a parabolic of itself is `M = 1`, `A = G`. -/
theorem anisotropic_ne_top_multiplicativeReal (K : Subgroup (Multiplicative ℝ))
    (D : (⊤ : Subgroup (Multiplicative ℝ)).LanglandsDecomposition K) : D.anisotropic ≠ ⊤ := by
  intro h
  have h1 := D.anisotropic_hom D.anisotropic.subtype continuous_subtype_val
  have h2 := congrArg (fun φ : D.anisotropic →* Multiplicative ℝ =>
    Multiplicative.toAdd (φ ⟨Multiplicative.ofAdd 1, by rw [h]; exact mem_top _⟩)) h1
  simp at h2

instance : CompactSpace (⊤ : Subgroup Circle) :=
  isCompact_iff_compactSpace.1 (by simpa using (isCompact_univ : IsCompact (Set.univ : Set Circle)))

/-- `σ = 1` on `ℂ` for `topDecomposition Circle ⊤`. -/
abbrev trivialCircle : Representation ℂ (topDecomposition Circle ⊤).anisotropic ℂ :=
  Representation.trivial ℂ _ ℂ

/-- The constant function `1`. -/
def constOne : C(Circle, ℂ) := ContinuousMap.const _ 1

theorem topDecomposition_coeff (m : (topDecomposition Circle ⊤).anisotropic)
    (a : (topDecomposition Circle ⊤).vectorPart) (y : ℂ) :
    ((Real.exp ((topDecomposition Circle ⊤).rho
      (Multiplicative.toAdd ((topDecomposition Circle ⊤).vector.symm a))) : ℂ) *
        ((1 : (topDecomposition Circle ⊤).vectorPart →ₜ* Circle) a : ℂ)) • trivialCircle m y =
      y := by
  rw [show ((1 : (topDecomposition Circle ⊤).vectorPart →ₜ* Circle) a) = (1 : Circle) from rfl,
    Circle.coe_one, show (topDecomposition Circle ⊤).rho = 0 from rfl]
  simp [trivialCircle, Representation.trivial]

theorem inducedSpace_top_eq_const (f : C(Circle, ℂ))
    (hf : f ∈ (topDecomposition Circle ⊤).inducedSpace trivialCircle 1) (g : Circle) :
    f g = f 1 := by
  have := hf ⟨g, mem_top g⟩ 1 1 1
  rw [topDecomposition_coeff] at this
  simpa using this

theorem constOne_mem_sphericalSpan_top :
    constOne ∈ (topDecomposition Circle ⊤).sphericalSpan trivialCircle 1 :=
  Submodule.mem_sInf.2 fun _ hU => hU.2.2 _ (fun m a n g => by
    rw [topDecomposition_coeff]; rfl) fun _ _ => rfl

theorem sphericalSpan_top_le_inducedSpace :
    (topDecomposition Circle ⊤).sphericalSpan trivialCircle 1 ≤
      (topDecomposition Circle ⊤).inducedSpace trivialCircle 1 := by
  refine sInf_le ⟨inducedSpace_le_comap _ _ _, ?_, fun f hf _ => hf⟩
  simp only [inducedSpace, Submodule.coe_set_mk]
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun m => isClosed_iInter fun a => isClosed_iInter fun n =>
    isClosed_iInter fun g => isClosed_eq (continuous_eval_const _)
      ((continuous_const_smul _).comp ((map_continuous _).comp
        (continuous_eval_const _)))

/-- At `P = G` (all of `Ind` is `K`-fixed) the radical is `0`. -/
theorem sphericalRadical_top_eq_bot :
    (topDecomposition Circle ⊤).sphericalRadical trivialCircle 1 = ⊥ := by
  refine eq_bot_iff.2 (sSup_le fun U hU => fun f hfU => ?_)
  refine hU.2.2.2 f hfU fun k _ => ContinuousMap.ext fun g => ?_
  have hf := sphericalSpan_top_le_inducedSpace (hU.1 hfU)
  change f (g * k) = f g
  rw [inducedSpace_top_eq_const f hf, inducedSpace_top_eq_const f hf g]

/-- `IP₀(1) ≠ 0` at `P = G = S¹`: the spherical span is not inside the radical (kills M17). -/
theorem sphericalSpan_map_mkQ_top_ne_bot :
    ((topDecomposition Circle ⊤).sphericalSpan trivialCircle 1).map
      ((topDecomposition Circle ⊤).sphericalRadical trivialCircle 1).mkQ ≠ ⊥ := by
  intro h
  have := Submodule.mem_map_of_mem (f := ((topDecomposition Circle ⊤).sphericalRadical
    trivialCircle 1).mkQ) constOne_mem_sphericalSpan_top
  rw [h, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    sphericalRadical_top_eq_bot, Submodule.mem_bot] at this
  simpa [constOne] using congrArg (· 1) this

/-- `IP₀(1)` at `P = G = S¹` (the family `C₀` at `χ = 1`) has a nonzero `G`-fixed vector, the
class of the constant `1`. -/
theorem sphericalPrincipalFamily_top_fixed :
    ∃ x, x ≠ 0 ∧ ∀ g, (topDecomposition Circle ⊤).sphericalPrincipalFamily 1 g x = x := by
  refine ⟨⟨_, Submodule.mem_map_of_mem constOne_mem_sphericalSpan_top⟩, fun h => ?_, fun g => ?_⟩
  · have := congrArg Subtype.val h
    simp only [ZeroMemClass.coe_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      sphericalRadical_top_eq_bot, Submodule.mem_bot] at this
    simpa [constOne] using congrArg (· 1) this
  · exact Subtype.ext (congrArg (Submodule.Quotient.mk) (ContinuousMap.ext fun _ => rfl))

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {P K : Subgroup G}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The spherical span is closed in `C(G, V)` (kills M18). -/
theorem isClosed_sphericalSpan (D : P.LanglandsDecomposition K)
    (σ : Representation ℂ D.anisotropic V) (χ : D.vectorPart →ₜ* Circle) :
    IsClosed (D.sphericalSpan σ χ : Set C(G, V)) := by
  rw [sphericalSpan, Submodule.coe_sInf]
  exact isClosed_biInter fun U hU => hU.2.1

end Subgroup.LanglandsDecomposition

namespace Subgroup.LanglandsDecomposition.BorelSL2

/-- The upper-triangular Borel subgroup `B = {[[a, b], [0, a⁻¹]]} ≤ SL₂(ℝ)`. -/
def borel : Subgroup SL(2, ℝ) where
  carrier := {g : SL(2, ℝ) | g 1 0 = 0}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    change g 1 0 = 0 at hg
    change h 1 0 = 0 at hh
    change (g * h) 1 0 = 0
    simp [Matrix.SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two, hg, hh]
  inv_mem' {g} hg := by
    change g 1 0 = 0 at hg
    change g⁻¹ 1 0 = 0
    simp [Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two, hg]

theorem mem_borel (g : SL(2, ℝ)) : g ∈ borel ↔ g 1 0 = 0 := Iff.rfl

theorem sl2_mul_apply (g h : SL(2, ℝ)) (i j : Fin 2) :
    (g * h) i j = g i 0 * h 0 j + g i 1 * h 1 j := by
  simp [Matrix.SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two]

/-- The element of `SL₂(ℝ)` with matrix `M`. -/
def sl2Of (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det = 1) : SL(2, ℝ) := ⟨M, hM⟩

theorem sl2_mk_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det = 1) (i j : Fin 2) :
    sl2Of M hM i j = M i j := rfl

/-- The maximal compact subgroup `K = SO(2) = SO(2, 1, ℝ)`. -/
abbrev soTwo : Subgroup SL(2, ℝ) := specialOrthogonalGroupOf (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- `ε ↦ ε · 1`, `{±1} → SL₂(ℝ)`. -/
def signHom : ℤˣ →* SL(2, ℝ) where
  toFun ε := sl2Of !![(ε : ℝ), 0; 0, (ε : ℝ)] (by
    rw [det_fin_two_of]; norm_cast; simp [Int.units_mul_self])
  map_one' := by
    refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [sl2_mk_apply]
  map_mul' ε δ := by
    refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
    rw [sl2_mul_apply]
    fin_cases i <;> fin_cases j <;> simp [sl2_mk_apply]

theorem signHom_apply (ε : ℤˣ) (i j : Fin 2) :
    signHom ε i j = !![(ε : ℝ), 0; 0, (ε : ℝ)] i j := rfl

/-- `t ↦ diag(eᵗ, e⁻ᵗ)`, `𝔞 = ℝ¹ → A ≤ SL₂(ℝ)`. -/
def expHom : Multiplicative (Fin 1 → ℝ) →* SL(2, ℝ) where
  toFun v := sl2Of !![Real.exp (v.toAdd 0), 0; 0, Real.exp (-v.toAdd 0)] (by
    rw [det_fin_two_of, ← Real.exp_add]; simp)
  map_one' := by
    refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [sl2_mk_apply]
  map_mul' v w := by
    refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
    rw [sl2_mul_apply]
    fin_cases i <;> fin_cases j <;> simp [sl2_mk_apply, Real.exp_add, mul_comm]

theorem expHom_apply (v : Multiplicative (Fin 1 → ℝ)) (i j : Fin 2) :
    expHom v i j = !![Real.exp (v.toAdd 0), 0; 0, Real.exp (-v.toAdd 0)] i j := rfl

/-- `x ↦ [[1, x], [0, 1]]`, `ℝ → N ≤ SL₂(ℝ)`. -/
def unipHom : Multiplicative ℝ →* SL(2, ℝ) where
  toFun x := sl2Of !![1, x.toAdd; 0, 1] (by rw [det_fin_two_of]; simp)
  map_one' := by
    refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [sl2_mk_apply]
  map_mul' x y := by
    refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
    rw [sl2_mul_apply]
    fin_cases i <;> fin_cases j <;> simp [sl2_mk_apply, add_comm]

theorem unipHom_apply (x : Multiplicative ℝ) (i j : Fin 2) :
    unipHom x i j = !![1, x.toAdd; 0, 1] i j := rfl

theorem expHom_injective : Function.Injective expHom := by
  intro v w h
  have := congrArg (fun g : SL(2, ℝ) => g 0 0) h
  simp only [expHom_apply, of_apply, cons_val', cons_val_zero, empty_val', cons_val_fin_one,
    Real.exp_eq_exp] at this
  refine Multiplicative.toAdd.injective (funext fun i => ?_)
  rwa [Subsingleton.elim i 0]

/-- The product `ε · diag(eᵗ, e⁻ᵗ) · [[1, x], [0, 1]]`, entrywise. -/
theorem signHom_mul_expHom_mul_unipHom (ε : ℤˣ) (v : Multiplicative (Fin 1 → ℝ))
    (x : Multiplicative ℝ) (i j : Fin 2) :
    (signHom ε * expHom v * unipHom x) i j =
      !![ε * Real.exp (v.toAdd 0), ε * Real.exp (v.toAdd 0) * x.toAdd;
        0, ε * Real.exp (-v.toAdd 0)] i j := by
  rw [sl2_mul_apply, sl2_mul_apply, sl2_mul_apply]
  fin_cases i <;> fin_cases j <;> simp [signHom_apply, expHom_apply, unipHom_apply, mul_assoc]

theorem sl2_det (g : SL(2, ℝ)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have := g.2
  rwa [det_fin_two] at this

theorem sl2_inv_apply (g : SL(2, ℝ)) (i j : Fin 2) :
    g⁻¹ i j = !![g 1 1, -g 0 1; -g 1 0, g 0 0] i j := by
  simp [Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two]

theorem units_int_eq (ε : ℤˣ) : ε = 1 ∨ ε = -1 := Int.units_eq_one_or ε

theorem units_int_mul_self (ε : ℤˣ) : (ε : ℝ) * ε = 1 := by
  rcases units_int_eq ε with rfl | rfl <;> simp

/-- `p = ε · diag(eᵗ, e⁻ᵗ) · [[1, x], [0, 1]]` for `p ∈ B` iff the first row matches. -/
theorem signHom_mul_expHom_mul_unipHom_eq_iff (ε : ℤˣ) (v : Multiplicative (Fin 1 → ℝ))
    (x : Multiplicative ℝ) (p : SL(2, ℝ)) (hp : p ∈ borel) :
    signHom ε * expHom v * unipHom x = p ↔
      (ε : ℝ) * Real.exp (v.toAdd 0) = p 0 0 ∧
        (ε : ℝ) * Real.exp (v.toAdd 0) * x.toAdd = p 0 1 := by
  rw [mem_borel] at hp
  have hdet := sl2_det p
  rw [hp, mul_zero, sub_zero] at hdet
  constructor
  · rintro rfl
    exact ⟨by simpa using (signHom_mul_expHom_mul_unipHom ε v x 0 0).symm,
      by simpa using (signHom_mul_expHom_mul_unipHom ε v x 0 1).symm⟩
  · rintro ⟨h1, h2⟩
    refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
    rw [signHom_mul_expHom_mul_unipHom]
    fin_cases i <;> fin_cases j
    · simpa using h1
    · simpa using h2
    · simpa using hp.symm
    · simp only [Fin.reduceFinMk, Fin.isValue, of_apply, cons_val', cons_val_one,
        empty_val', cons_val_fin_one]
      have hε := units_int_mul_self ε
      have he : Real.exp (v.toAdd 0) * Real.exp (-v.toAdd 0) = 1 := by
        rw [← Real.exp_add]; simp
      linear_combination -((ε : ℝ) * Real.exp (-v.toAdd 0)) * hdet -
        p 1 1 * (ε : ℝ) * Real.exp (-v.toAdd 0) * h1 +
        p 1 1 * Real.exp (v.toAdd 0) * Real.exp (-v.toAdd 0) * hε + p 1 1 * he

/-- `ε e^{s} = δ e^{t}` with `ε, δ = ±1` forces `ε = δ` and `s = t`. -/
theorem units_int_mul_exp_inj (ε δ : ℤˣ) (s t : ℝ)
    (h : (ε : ℝ) * Real.exp s = δ * Real.exp t) : ε = δ ∧ s = t := by
  rcases units_int_eq ε with rfl | rfl <;> rcases units_int_eq δ with rfl | rfl <;>
    simp at h
  · exact ⟨rfl, h⟩
  · linarith [Real.exp_pos s, Real.exp_pos t]
  · linarith [Real.exp_pos s, Real.exp_pos t]
  · exact ⟨rfl, h⟩

theorem borel_factor (p : SL(2, ℝ)) (hp : p ∈ borel) :
    ∃! x : signHom.range × expHom.range × unipHom.range, (x.1 : SL(2, ℝ)) * x.2.1 * x.2.2 = p := by
  have hdet := sl2_det p
  rw [(mem_borel p).1 hp, mul_zero, sub_zero] at hdet
  set a := p 0 0
  have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  set ε : ℤˣ := if 0 < a then 1 else -1 with hεdef
  have hεa : (ε : ℝ) * |a| = a := by
    by_cases h : 0 < a
    · simp [hεdef, h, abs_of_pos h]
    · simp [hεdef, h, abs_of_neg (lt_of_le_of_ne (not_lt.1 h) ha)]
  set v : Multiplicative (Fin 1 → ℝ) := Multiplicative.ofAdd fun _ => Real.log |a| with hvdef
  have hv : Real.exp (v.toAdd 0) = |a| := by
    rw [hvdef, toAdd_ofAdd, Real.exp_log (abs_pos.2 ha)]
  refine ⟨(⟨_, ε, rfl⟩, ⟨_, v, rfl⟩, ⟨_, Multiplicative.ofAdd (p 0 1 / a), rfl⟩), ?_, ?_⟩
  · refine (signHom_mul_expHom_mul_unipHom_eq_iff _ _ _ p hp).2 ⟨by rw [hv, hεa], ?_⟩
    rw [hv, hεa, toAdd_ofAdd, mul_div_cancel₀ _ ha]
  · rintro ⟨⟨_, δ, rfl⟩, ⟨_, w, rfl⟩, ⟨_, y, rfl⟩⟩ h
    obtain ⟨h1, h2⟩ := (signHom_mul_expHom_mul_unipHom_eq_iff _ _ _ p hp).1 h
    obtain ⟨rfl, hw⟩ := units_int_mul_exp_inj δ ε (w.toAdd 0) (v.toAdd 0) (by rw [h1, hv, hεa])
    have hw' : w = v := Multiplicative.toAdd.injective (funext fun i => by
      rw [Subsingleton.elim i 0]; exact hw)
    subst hw'
    have hy : y = Multiplicative.ofAdd (p 0 1 / a) := by
      refine Multiplicative.toAdd.injective ?_
      rw [toAdd_ofAdd, eq_div_iff ha, ← h2, h1]
      exact mul_comm _ _
    subst hy
    rfl

theorem borel_normal (p : SL(2, ℝ)) (hp : p ∈ borel) (x : Multiplicative ℝ) :
    p * unipHom x * p⁻¹ = unipHom (Multiplicative.ofAdd (p 0 0 * x.toAdd * p 0 0)) := by
  have hdet := sl2_det p
  rw [(mem_borel p).1 hp, mul_zero, sub_zero] at hdet
  have h10 := (mem_borel p).1 hp
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
  rw [sl2_mul_apply, sl2_mul_apply, sl2_mul_apply, sl2_inv_apply, sl2_inv_apply, unipHom_apply,
    unipHom_apply, unipHom_apply, unipHom_apply, unipHom_apply]
  fin_cases i <;> fin_cases j <;> simp [h10] <;> first | ring1 | linear_combination hdet

theorem soTwo_inf_borel_le (g : SL(2, ℝ)) (hK : g ∈ soTwo) (hB : g ∈ borel) :
    g ∈ signHom.range := by
  have hdet := sl2_det g
  have h10 := (mem_borel g).1 hB
  rw [h10, mul_zero, sub_zero] at hdet
  have hK' : (g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 * g = 1 := hK
  have e00 := congrFun (congrFun hK' 0) 0
  have e01 := congrFun (congrFun hK' 0) 1
  simp only [Matrix.mul_one, mul_apply, Fin.sum_univ_two, transpose_apply, one_apply_eq,
    Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true, one_apply_ne] at e00 e01
  change g 0 0 * g 0 0 + g 1 0 * g 1 0 = 1 at e00
  change g 0 0 * g 0 1 + g 1 0 * g 1 1 = 0 at e01
  rw [h10] at e00 e01
  have ha : g 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  have hb : g 0 1 = 0 := by
    rcases mul_eq_zero.1 (by simpa using e01 : g 0 0 * g 0 1 = 0) with h | h
    · exact absurd h ha
    · exact h
  have hsq : g 0 0 = 1 ∨ g 0 0 = -1 := by
    have : (g 0 0 - 1) * (g 0 0 + 1) = 0 := by linear_combination e00
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  have hd : g 1 1 = g 0 0 := by
    rcases hsq with h | h <;> rw [h] at hdet ⊢ <;> linarith
  refine ⟨if g 0 0 = 1 then 1 else -1, Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_⟩
  rw [signHom_apply]
  rcases hsq with h | h <;> fin_cases i <;> fin_cases j <;> norm_num [h, hb, h10, hd]

theorem unipHom_injective : Function.Injective unipHom := by
  intro x y h
  have := congrArg (fun g : SL(2, ℝ) => g 0 1) h
  simpa [unipHom_apply] using this

/-- The regular element `a₀ = diag(e⁻¹, e) ∈ A`. -/
def aReg : SL(2, ℝ) := expHom (.ofAdd fun _ => -1)

theorem aReg_pow_conj_apply (n : ℕ) (g : SL(2, ℝ)) :
    ((aReg ^ n * g * (aReg ^ n)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      let M : Matrix (Fin 2) (Fin 2) ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ)
      !![M 0 0, Real.exp (-(2 * n)) * M 0 1; Real.exp (2 * n) * M 1 0, M 1 1] := by
  have hpow : aReg ^ n = expHom (.ofAdd fun _ => -(n : ℝ)) := by
    rw [aReg, ← map_pow, ← ofAdd_nsmul]
    congr 2
    funext i
    simp
  have hinv : (aReg ^ n)⁻¹ = expHom (.ofAdd fun _ => (n : ℝ)) := by
    rw [hpow, ← map_inv, ← ofAdd_neg]
    congr 2
    funext i
    simp only [Pi.neg_apply, neg_neg]
  have e1 : Real.exp (-(2 * (n : ℝ))) = Real.exp (-n) * Real.exp (-n) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (2 * (n : ℝ)) = Real.exp n * Real.exp n := by
    rw [← Real.exp_add]; ring_nf
  have e3 : Real.exp (-(n : ℝ)) * Real.exp n = 1 := by rw [← Real.exp_add]; simp
  have e4 : Real.exp (n : ℝ) * Real.exp (-n) = 1 := by rw [← Real.exp_add]; simp
  ext i j
  rw [hinv, hpow]
  simp only [Matrix.SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two]
  set M : Matrix (Fin 2) (Fin 2) ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ)
  fin_cases i <;> fin_cases j <;> simp [expHom_apply, e1, e2] <;>
    (first | ring1 | linear_combination M 0 0 * e3 | linear_combination M 1 1 * e4)

theorem tendsto_exp_neg_two_mul : Tendsto (fun n : ℕ => Real.exp (-(2 * n))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)

theorem eq_zero_of_tendsto_exp_mul {c L : ℝ}
    (h : Tendsto (fun n : ℕ => Real.exp (2 * n) * c) atTop (𝓝 L)) : c = 0 := by
  have h2 := tendsto_exp_neg_two_mul.mul h
  rw [zero_mul] at h2
  have : (fun n : ℕ => Real.exp (-(2 * n)) * (Real.exp (2 * n) * c)) = fun _ => c := by
    funext n; rw [← mul_assoc, ← Real.exp_add]; simp
  rw [this] at h2
  exact tendsto_nhds_unique tendsto_const_nhds h2

/-- `a₀ⁿ g a₀⁻ⁿ → h` iff `g₁₀ = 0` and `h = diag(g₀₀, g₁₁)`. -/
theorem tendsto_aReg_conj_iff (g h : SL(2, ℝ)) :
    Tendsto (fun n : ℕ => aReg ^ n * g * (aReg ^ n)⁻¹) atTop (𝓝 h) ↔
      g 1 0 = 0 ∧ h 0 0 = g 0 0 ∧ h 0 1 = 0 ∧ h 1 0 = 0 ∧ h 1 1 = g 1 1 := by
  have hind : Topology.IsInducing fun g : SL(2, ℝ) => (g : Matrix (Fin 2) (Fin 2) ℝ) := ⟨rfl⟩
  rw [hind.tendsto_nhds_iff]
  simp only [Function.comp_def, aReg_pow_conj_apply]
  refine (tendsto_pi_nhds (A := fun _ : Fin 2 => Fin 2 → ℝ)).trans ?_
  simp only [Fin.forall_fin_two, tendsto_pi_nhds, of_apply, cons_val', cons_val_zero, cons_val_one,
    empty_val', cons_val_fin_one, tendsto_const_nhds_iff]
  have h01 : ∀ L, Tendsto (fun n : ℕ => Real.exp (-(2 * n)) * g 0 1) atTop (𝓝 L) ↔ L = 0 := by
    intro L
    have h0 : Tendsto (fun n : ℕ => Real.exp (-(2 * n)) * g 0 1) atTop (𝓝 0) := by
      simpa using tendsto_exp_neg_two_mul.mul_const (g 0 1)
    exact ⟨fun hL => tendsto_nhds_unique hL h0, fun hL => hL ▸ h0⟩
  have h10 : ∀ L, Tendsto (fun n : ℕ => Real.exp (2 * n) * g 1 0) atTop (𝓝 L) ↔
      g 1 0 = 0 ∧ L = 0 := by
    intro L
    refine ⟨fun hL => ?_, fun ⟨hg, hL⟩ => by simp [hg, hL]⟩
    have hg := eq_zero_of_tendsto_exp_mul hL
    refine ⟨hg, ?_⟩
    simp only [hg, mul_zero] at hL
    exact (tendsto_nhds_unique tendsto_const_nhds hL).symm
  rw [h01, h10]
  constructor <;> intro H <;> aesop

theorem mem_unipHom_range_iff (g : SL(2, ℝ)) :
    g ∈ unipHom.range ↔ Tendsto (fun n : ℕ => aReg ^ n * g * (aReg ^ n)⁻¹) atTop (𝓝 1) := by
  rw [tendsto_aReg_conj_iff]
  simp only [Matrix.SpecialLinearGroup.coe_one, one_apply_eq, one_apply_ne zero_ne_one,
    one_apply_ne one_ne_zero, true_and]
  constructor
  · rintro ⟨x, rfl⟩
    simp [unipHom_apply]
  · rintro ⟨h10, h00, h11⟩
    refine ⟨.ofAdd (g 0 1), Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_⟩
    rw [unipHom_apply]
    fin_cases i <;> fin_cases j <;> simp [h10, ← h00, ← h11]

theorem mem_borel_iff_exists_tendsto (g : SL(2, ℝ)) :
    g ∈ borel ↔ ∃ h, Tendsto (fun n : ℕ => aReg ^ n * g * (aReg ^ n)⁻¹) atTop (𝓝 h) := by
  simp only [tendsto_aReg_conj_iff, mem_borel]
  refine ⟨fun h10 => ?_, fun ⟨_, h⟩ => h.1⟩
  have hdet := sl2_det g
  rw [h10, mul_zero, sub_zero] at hdet
  refine ⟨sl2Of !![g 0 0, 0; 0, g 1 1] (by rw [det_fin_two_of]; simpa using hdet), h10, ?_⟩
  simp [sl2_mk_apply]

/-- `x ↦ [[1, x], [0, 1]]`, a homeomorphism `ℝ ≃ₜ N`. -/
def unipHomeo : ℝ ≃ₜ unipHom.range where
  toFun x := ⟨unipHom (.ofAdd x), .ofAdd x, rfl⟩
  invFun n := (n : SL(2, ℝ)) 0 1
  left_inv x := by simp [unipHom_apply]
  right_inv := by
    rintro ⟨_, x, rfl⟩
    ext1
    simp [unipHom_apply]
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_induced_rng.2 (continuous_matrix fun i j => ?_)) _
    change Continuous fun x : ℝ => unipHom (.ofAdd x) i j
    simp only [unipHom_apply]
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  continuous_invFun :=
    (continuous_apply 1).comp
      (Matrix.SpecialLinearGroup.continuous_apply _ continuous_subtype_val 0)

theorem unipHomeo_add (x y : ℝ) : unipHomeo (x + y) = unipHomeo x * unipHomeo y := by
  apply Subtype.ext
  change unipHom (.ofAdd (x + y)) = unipHom (.ofAdd x) * unipHom (.ofAdd y)
  rw [← map_mul]
  rfl

theorem expHom_mem_borel (v : Multiplicative (Fin 1 → ℝ)) : expHom v ∈ borel := by
  rw [mem_borel, expHom_apply]; simp

/-- `d(ana⁻¹) = e^{2t} dn` on `N`, for `a = diag(eᵗ, e⁻ᵗ)` and every Haar measure of `N`. -/
theorem borel_rho_haar (v : Fin 1 → ℝ)
    (μ : @Measure unipHom.range (_root_.borel unipHom.range))
    (hμ : @Measure.IsHaarMeasure unipHom.range _ _ (_root_.borel unipHom.range) μ)
    (S : Set SL(2, ℝ)) :
    μ {n | expHom (.ofAdd v) * n * (expHom (.ofAdd v))⁻¹ ∈ S} =
      ENNReal.ofReal (Real.exp (-(2 * v 0))) * μ {n | (n : SL(2, ℝ)) ∈ S} := by
  let _ : MeasurableSpace unipHom.range := _root_.borel _
  have : BorelSpace unipHom.range := ⟨rfl⟩
  haveI : LocallyCompactSpace unipHom.range :=
    unipHomeo.symm.isOpenEmbedding.locallyCompactSpace
  haveI : SecondCountableTopology unipHom.range := unipHomeo.symm.secondCountableTopology
  set ν : Measure unipHom.range := (volume : Measure ℝ).map unipHomeo with hν
  haveI : ν.IsHaarMeasure :=
    { toIsFiniteMeasureOnCompacts := Measure.IsFiniteMeasureOnCompacts.map volume unipHomeo
      toIsMulLeftInvariant := ⟨fun g => by
        obtain ⟨y, rfl⟩ := unipHomeo.surjective g
        rw [hν, Measure.map_map (measurable_const_mul _) unipHomeo.continuous.measurable]
        have : (fun n => unipHomeo y * n) ∘ unipHomeo = unipHomeo ∘ fun x => y + x := by
          funext x; simp [unipHomeo_add]
        rw [this, ← Measure.map_map unipHomeo.continuous.measurable (measurable_const_add y),
          map_add_left_eq_self]⟩
      toIsOpenPosMeasure := unipHomeo.continuous.isOpenPosMeasure_map unipHomeo.surjective }
  have hμν : μ = Measure.haarScalarFactor μ ν • ν := Measure.isMulLeftInvariant_eq_smul μ ν
  have hmap : ∀ T, ν T = volume (unipHomeo ⁻¹' T) := fun T =>
    unipHomeo.toMeasurableEquiv.map_apply T
  have hpre : unipHomeo ⁻¹' {n | expHom (.ofAdd v) * n * (expHom (.ofAdd v))⁻¹ ∈ S} =
      (fun x => (Real.exp (v 0) * Real.exp (v 0)) * x) ⁻¹'
        (unipHomeo ⁻¹' {n | (n : SL(2, ℝ)) ∈ S}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    change expHom (.ofAdd v) * unipHom (.ofAdd x) * (expHom (.ofAdd v))⁻¹ ∈ S ↔
      unipHom (.ofAdd _) ∈ S
    rw [borel_normal _ (expHom_mem_borel _), expHom_apply]
    simp only [of_apply, cons_val', cons_val_zero, empty_val', cons_val_fin_one, toAdd_ofAdd]
    rw [show Real.exp (v 0) * x * Real.exp (v 0) = Real.exp (v 0) * Real.exp (v 0) * x by ring]
  have hpos : Real.exp (v 0) * Real.exp (v 0) ≠ 0 := by positivity
  have hfac : ENNReal.ofReal |(Real.exp (v 0) * Real.exp (v 0))⁻¹| =
      ENNReal.ofReal (Real.exp (-(2 * v 0))) := by
    congr 1
    rw [abs_of_pos (by positivity), ← Real.exp_add, ← Real.exp_neg]
    ring_nf
  rw [hμν, Measure.smul_apply, Measure.smul_apply, hmap, hmap, hpre,
    Real.volume_preimage_mul_left hpos, hfac]
  simp only [ENNReal.smul_def, smul_eq_mul]
  ring

theorem rowSq_pos (g : SL(2, ℝ)) : 0 < g 1 0 ^ 2 + g 1 1 ^ 2 := by
  by_contra h
  have h1 : g 1 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm (by nlinarith [sq_nonneg (g 1 0), sq_nonneg (g 1 1)]) (sq_nonneg _))
  have h2 : g 1 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm (by nlinarith [sq_nonneg (g 1 0), sq_nonneg (g 1 1)]) (sq_nonneg _))
  have := sl2_det g
  rw [h1, h2] at this
  simp at this

/-- `f(g) = (g₁₀² + g₁₁²)^{-1/2}`, the normalised spherical vector of `Ind_B^{SL₂(ℝ)}(1 ⊗ 1)`. -/
def sphericalVector : C(SL(2, ℝ), ℂ) where
  toFun g := (((g 1 0 ^ 2 + g 1 1 ^ 2) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)
  continuous_toFun := by
    refine Complex.continuous_ofReal.comp (Continuous.rpow_const ?_ fun g => Or.inl ?_)
    · fun_prop
    · exact (rowSq_pos g).ne'

theorem sphericalVector_apply (g : SL(2, ℝ)) :
    sphericalVector g = (((g 1 0 ^ 2 + g 1 1 ^ 2) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) := rfl

theorem sphericalVector_one : sphericalVector 1 = 1 := by
  simp [sphericalVector_apply]

theorem sphericalVector_mul_mem_soTwo (g k : SL(2, ℝ)) (hk : k ∈ soTwo) :
    sphericalVector (g * k) = sphericalVector g := by
  have hk' : (k : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * k = 1 := by
    have : (k : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 * k = 1 := hk
    rwa [Matrix.mul_one] at this
  have hkT : (k : Matrix (Fin 2) (Fin 2) ℝ) * (k : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = 1 :=
    mul_eq_one_comm.1 hk'
  have hkk := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hkT
  have hkl := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hkT
  have hll := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) hkT
  simp only [mul_apply, Fin.sum_univ_two, transpose_apply, one_apply_eq,
    one_apply_ne zero_ne_one] at hkk hkl hll
  rw [sphericalVector_apply, sphericalVector_apply]
  simp only [Matrix.SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two]
  set G' : Matrix (Fin 2) (Fin 2) ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ)
  set K' : Matrix (Fin 2) (Fin 2) ℝ := (k : Matrix (Fin 2) (Fin 2) ℝ)
  congr 2
  linear_combination G' 1 0 ^ 2 * hkk + 2 * G' 1 0 * G' 1 1 * hkl + G' 1 1 ^ 2 * hll

end Subgroup.LanglandsDecomposition.BorelSL2

namespace Subgroup.LanglandsDecomposition

open BorelSL2

/-- `B = MAN` with `K = SO(2)`, `M = {±1}`, `A = diag(eᵗ, e⁻ᵗ)`, `N` upper unipotent, `a₀ =
diag(e⁻¹, e)` and `ρ_B(t) = t` (half the root `α(t) = 2t` of `A` on `Lie N`): the Langlands
decomposition of the minimal parabolic of `SL₂(ℝ)` (Knapp, *Representation theory of semisimple
groups*, §V.5). -/
def langlandsBorelSL2 : Subgroup.LanglandsDecomposition borel soTwo where
  anisotropic := signHom.range
  vectorPart := expHom.range
  unipotent := unipHom.range
  le := by
    refine sup_le (sup_le ?_ ?_) ?_ <;> rintro _ ⟨x, rfl⟩ <;> rw [mem_borel]
    · rw [signHom_apply]; simp
    · rw [expHom_apply]; simp
    · rw [unipHom_apply]; simp
  factor := borel_factor
  normal p hp n := by
    rintro ⟨x, rfl⟩
    exact ⟨_, (borel_normal p hp x).symm⟩
  comm := by
    rintro _ ⟨ε, rfl⟩ _ ⟨v, rfl⟩
    refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
    rw [sl2_mul_apply, sl2_mul_apply, signHom_apply, signHom_apply, signHom_apply, signHom_apply,
      expHom_apply, expHom_apply, expHom_apply, expHom_apply]
    fin_cases i <;> fin_cases j <;> simp [mul_comm]
  rank := 1
  vector := MonoidHom.ofInjective expHom_injective
  continuous_vector := by
    change Continuous fun v => expHom v
    refine continuous_induced_rng.2 (continuous_matrix fun i j => ?_)
    have h0 : Continuous fun v : Multiplicative (Fin 1 → ℝ) => v.toAdd 0 :=
      (continuous_apply 0).comp continuous_toAdd
    change Continuous fun v => expHom v i j
    simp only [expHom_apply]
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  inf_le g hg := soTwo_inf_borel_le g hg.1 hg.2
  anisotropic_hom φ _ := by
    refine MonoidHom.ext ?_
    rintro ⟨_, ε, rfl⟩
    have h2 : (⟨signHom ε, ε, rfl⟩ : signHom.range) * ⟨signHom ε, ε, rfl⟩ = 1 :=
      Subtype.ext (by rw [Subgroup.coe_mul, ← map_mul, Int.units_mul_self, map_one]; rfl)
    have h := congrArg (fun x => Multiplicative.toAdd (φ x)) h2
    simp only [map_mul, map_one, toAdd_mul, toAdd_one] at h
    rw [MonoidHom.one_apply, ← toAdd_eq_zero]
    linarith
  dynamic := ⟨aReg, ⟨_, rfl⟩, mem_unipHom_range_iff, mem_borel_iff_exists_tendsto⟩
  rho := LinearMap.proj 0
  rho_haar v μ hμ S := borel_rho_haar v μ hμ S

/-- The spherical vector `f(g) = (g₁₀² + g₁₁²)^{-1/2}` lies in `Ind_B^{SL₂(ℝ)}(1 ⊗ 1)`: the
normalisation `e^{ρ(log a)}` is what makes `f(ang) = eᵗ f(g)` an element (kills M14). -/
theorem sphericalVector_mem_inducedSpace :
    sphericalVector ∈ langlandsBorelSL2.inducedSpace (Representation.trivial ℂ _ ℂ) 1 := by
  rintro ⟨_, ε, rfl⟩ ⟨_, v, rfl⟩ ⟨_, x, rfl⟩ g
  have hv : langlandsBorelSL2.vector.symm ⟨expHom v, v, rfl⟩ = v :=
    (MulEquiv.symm_apply_eq _).2 rfl
  have key : ∀ j, (signHom ε * expHom v * unipHom x * g) 1 j =
      (ε : ℝ) * Real.exp (-v.toAdd 0) * g 1 j := by
    intro j
    rw [sl2_mul_apply, signHom_mul_expHom_mul_unipHom, signHom_mul_expHom_mul_unipHom]
    simp
  have hε := units_int_mul_self ε
  have hQ := rowSq_pos g
  have hsq : ((ε : ℝ) * Real.exp (-v.toAdd 0) * g 1 0) ^ 2 +
      ((ε : ℝ) * Real.exp (-v.toAdd 0) * g 1 1) ^ 2 =
        Real.exp (-(2 * v.toAdd 0)) * (g 1 0 ^ 2 + g 1 1 ^ 2) := by
    rw [show -(2 * v.toAdd 0) = -v.toAdd 0 + -v.toAdd 0 by ring, Real.exp_add]
    linear_combination (Real.exp (-v.toAdd 0) ^ 2 * (g 1 0 ^ 2 + g 1 1 ^ 2)) * hε
  have hpow : Real.exp (-(2 * v.toAdd 0)) ^ (-(1 / 2) : ℝ) = Real.exp (v.toAdd 0) := by
    rw [← Real.exp_mul]; ring_nf
  change sphericalVector (signHom ε * expHom v * unipHom x * g) = _
  rw [hv, sphericalVector_apply, sphericalVector_apply, key, key, hsq,
    Real.mul_rpow (Real.exp_pos _).le hQ.le, hpow]
  rw [show ((1 : langlandsBorelSL2.vectorPart →ₜ* Circle) ⟨expHom v, v, rfl⟩) = (1 : Circle)
    from rfl]
  simp only [Circle.coe_one, mul_one, Representation.trivial, MonoidHom.one_apply,
    Module.End.one_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_exp]
  rfl

/-- The spherical vector is nonzero and right `SO(2)`-invariant. -/
theorem sphericalVector_ne_zero_and_fixed :
    sphericalVector ≠ 0 ∧
      ∀ k ∈ soTwo, rightRegular SL(2, ℝ) ℂ k sphericalVector = sphericalVector := by
  refine ⟨fun h => by simpa [sphericalVector_one] using congrArg (· 1) h, fun k hk => ?_⟩
  ext g
  exact sphericalVector_mul_mem_soTwo g k hk

end Subgroup.LanglandsDecomposition

end SL2

namespace LieSubalgebra

attribute [local instance] LieRing.ofAssociativeRing

/-- `2 q = dim 𝔤/(𝔨 + 𝔞)`. -/
theorem two_mul_halfSymmetricDim {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (𝔨 𝔞 : LieSubalgebra ℝ 𝔤) :
    2 * halfSymmetricDim 𝔨 𝔞 = Module.finrank ℝ (𝔤 ⧸ (𝔨.toSubmodule ⊔ 𝔞.toSubmodule)) := by
  rw [halfSymmetricDim]
  ring

/-- `q = 0` for `𝔤 = 𝔞 = ℝ` (`G = ℝ_{>0} = A_G°`). -/
theorem halfSymmetricDim_bot_top : halfSymmetricDim (⊥ : LieSubalgebra ℝ ℝ) ⊤ = 0 := by
  rw [halfSymmetricDim]
  have h := Submodule.finrank_quotient_add_finrank
    ((⊥ : LieSubalgebra ℝ ℝ).toSubmodule ⊔ (⊤ : LieSubalgebra ℝ ℝ).toSubmodule)
  have e : (⊥ : LieSubalgebra ℝ ℝ).toSubmodule ⊔ (⊤ : LieSubalgebra ℝ ℝ).toSubmodule = ⊤ :=
    eq_top_iff.2 fun x _ => Submodule.mem_sup_right (by simp)
  rw [e, finrank_top] at h
  have h3 : Module.finrank ℝ (ℝ ⧸ ((⊥ : LieSubalgebra ℝ ℝ).toSubmodule ⊔
      (⊤ : LieSubalgebra ℝ ℝ).toSubmodule)) = 0 := by rw [e]; omega
  rw [h3]
  simp

/-- `q = 1/2` for `𝔤 = ℝ`, `𝔨 = 𝔞 = 0`. -/
theorem halfSymmetricDim_bot_bot : halfSymmetricDim (⊥ : LieSubalgebra ℝ ℝ) ⊥ = 1 / 2 := by
  rw [halfSymmetricDim]
  have h := Submodule.finrank_quotient_add_finrank
    ((⊥ : LieSubalgebra ℝ ℝ).toSubmodule ⊔ (⊥ : LieSubalgebra ℝ ℝ).toSubmodule)
  have e : (⊥ : LieSubalgebra ℝ ℝ).toSubmodule ⊔ (⊥ : LieSubalgebra ℝ ℝ).toSubmodule = ⊥ :=
    by rw [sup_idem]; exact bot_toSubmodule
  rw [e, finrank_bot, Module.finrank_self] at h
  have h3 : Module.finrank ℝ (ℝ ⧸ ((⊥ : LieSubalgebra ℝ ℝ).toSubmodule ⊔
      (⊥ : LieSubalgebra ℝ ℝ).toSubmodule)) = 1 := by rw [e]; omega
  rw [h3]
  norm_num

end LieSubalgebra
