import Canon.Lemmas.Subfactor.Haagerup.Factor
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The model of the Haagerup subfactor: the automorphisms of the small algebra

For an Izumi system `S` the action `α` of `ZMod 3` on the part of degree `0` extends to the von
Neumann algebra `N₀ = D.subAlg (S.algN π)` of the small algebra. The extension is implemented by
unitaries of the Hilbert space of the tracial datum: the map `rowTwist g` that applies `α g` to
the first row of a 2×2 matrix and `α (-g)` to the second row preserves the twisted core and the
form `Tr (T⋆ T')`, and `rowTwist g (Γ(a, 0) T) = Γ(α g a, 0) rowTwist g T` because
`α (-g) ∘ ρ = ρ ∘ α g`.

## Main definitions and results

* `Haagerup.IzumiSystem.rowTwist`, `Haagerup.IzumiSystem.twistUnitary`: the twist of the
  matrices and the unitary `U g` of the Hilbert space with `U g (vec (π T)) = vec (π (twist T))`.
* `Haagerup.IzumiSystem.coreAut`: the map `x ↦ U g x U (-g)` on bounded operators; it is
  multiplicative, linear, an action of `ZMod 3`, preserves the norm `‖x Ω‖`, maps `N₀` into
  itself and sends the operator of `Γ(a, 0)` to that of `Γ(α g a, 0)`.
* `ContinuousLinearMap.exists_unitary_of_denseRange`: a norm-preserving bijection of a dense
  family of vectors is implemented by a unitary operator.
-/

open Cuntz

open scoped InnerProductSpace ComplexConjugate ComplexOrder

namespace ContinuousLinearMap

variable {V H : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A bijection of a dense family of vectors that preserves norms is implemented by a unitary
operator: if `j : V → H` is linear with dense range and `β`, `β'` are mutually inverse linear
maps of `V` with `‖j (β x)‖ = ‖j x‖` and `‖j (β' x)‖ = ‖j x‖`, then the operators `U`, `U'`
with `U (j x) = j (β x)`, `U' (j x) = j (β' x)` are inverse and adjoint to each other. -/
theorem exists_unitary_of_denseRange (j : V →ₗ[ℂ] H) (hj : DenseRange j) (β β' : V →ₗ[ℂ] V)
    (hβ : ∀ x, ‖j (β x)‖ = ‖j x‖) (hβ' : ∀ x, ‖j (β' x)‖ = ‖j x‖)
    (h : ∀ x, β (β' x) = x) (h' : ∀ x, β' (β x) = x) :
    (∀ x, (j ∘ₗ β).extendOfNorm j (j x) = j (β x)) ∧
      (j ∘ₗ β).extendOfNorm j * (j ∘ₗ β').extendOfNorm j = 1 ∧
      star ((j ∘ₗ β).extendOfNorm j) = (j ∘ₗ β').extendOfNorm j ∧
      ∀ ξ, ‖(j ∘ₗ β).extendOfNorm j ξ‖ = ‖ξ‖ := by
  have hn : ∃ C : ℝ, ∀ x, ‖(j ∘ₗ β) x‖ ≤ C * ‖j x‖ :=
    ⟨1, fun x => by rw [one_mul]; exact (hβ x).le⟩
  have hn' : ∃ C : ℝ, ∀ x, ‖(j ∘ₗ β') x‖ ≤ C * ‖j x‖ :=
    ⟨1, fun x => by rw [one_mul]; exact (hβ' x).le⟩
  set U : H →L[ℂ] H := (j ∘ₗ β).extendOfNorm j with hU
  set U' : H →L[ℂ] H := (j ∘ₗ β').extendOfNorm j with hU'
  have e1 : ∀ x, U (j x) = j (β x) := fun x => LinearMap.extendOfNorm_eq hj hn x
  have e2 : ∀ x, U' (j x) = j (β' x) := fun x => LinearMap.extendOfNorm_eq hj hn' x
  have m1 : U * U' = 1 := by
    ext ξ
    refine hj.induction_on ξ (isClosed_eq (U * U').continuous
      (1 : H →L[ℂ] H).continuous) (fun x => ?_)
    rw [mul_apply_eq_comp, e2, e1, h, one_apply_eq_self]
  have m2 : U' * U = 1 := by
    ext ξ
    refine hj.induction_on ξ (isClosed_eq (U' * U).continuous
      (1 : H →L[ℂ] H).continuous) (fun x => ?_)
    rw [mul_apply_eq_comp, e1, e2, h', one_apply_eq_self]
  have n1 : ∀ ξ, ‖U ξ‖ ≤ ‖ξ‖ := fun ξ => by
    have := LinearMap.norm_extendOfNorm_apply_le (f := j ∘ₗ β) hj 1
      (fun x => by rw [one_mul]; exact (hβ x).le) ξ
    rwa [one_mul] at this
  have n2 : ∀ ξ, ‖U' ξ‖ ≤ ‖ξ‖ := fun ξ => by
    have := LinearMap.norm_extendOfNorm_apply_le (f := j ∘ₗ β') hj 1
      (fun x => by rw [one_mul]; exact (hβ' x).le) ξ
    rwa [one_mul] at this
  have n3 : ∀ ξ, ‖U ξ‖ = ‖ξ‖ := fun ξ => by
    refine le_antisymm (n1 ξ) ?_
    have h3 : U' (U ξ) = ξ := by
      have := congrArg (fun T : H →L[ℂ] H => T ξ) m2
      simpa using this
    calc ‖ξ‖ = ‖U' (U ξ)‖ := by rw [h3]
      _ ≤ ‖U ξ‖ := n2 _
  have s1 : star U * U = 1 := by
    rw [star_eq_adjoint]
    exact (U.norm_map_iff_adjoint_comp_self).mp n3
  have s2 : star U = U' := by
    calc star U = star U * (U * U') := by rw [m1, mul_one]
      _ = U' := by rw [← mul_assoc, s1, one_mul]
  exact ⟨e1, m1, s2, n3⟩

end ContinuousLinearMap

namespace Haagerup

namespace IzumiSystem

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (S : IzumiSystem A)

/-! ### The twist of the matrices -/

/-- The twist of a 2×2 matrix by `g`: `α g` on the first row and `α (-g)` on the second. -/
def rowTwist (g : ZMod 3) : Matrix (Fin 2) (Fin 2) A →ₗ[ℂ] Matrix (Fin 2) (Fin 2) A where
  toFun T := Matrix.of fun i j => if i = 0 then S.α g (T i j) else S.α (-g) (T i j)
  map_add' T T' := by
    ext i j
    by_cases hi : i = 0 <;> simp [hi]
  map_smul' c T := by
    ext i j
    by_cases hi : i = 0 <;> simp [hi]

/-- The first row of `S.rowTwist g T` is the first row of `T` under `S.α g`. -/
theorem rowTwist_apply_zero (g : ZMod 3) (T : Matrix (Fin 2) (Fin 2) A) (j : Fin 2) :
    S.rowTwist g T 0 j = S.α g (T 0 j) := rfl

/-- The second row of `S.rowTwist g T` is the second row of `T` under `S.α (-g)`. -/
theorem rowTwist_apply_one (g : ZMod 3) (T : Matrix (Fin 2) (Fin 2) A) (j : Fin 2) :
    S.rowTwist g T 1 j = S.α (-g) (T 1 j) := rfl

/-- `S.rowTwist 0` is the identity. -/
theorem rowTwist_zero (T : Matrix (Fin 2) (Fin 2) A) : S.rowTwist 0 T = T := by
  ext i j
  fin_cases i
  · show S.α 0 (T 0 j) = T 0 j
    exact S.α_zero _
  · show S.α (-0) (T 1 j) = T 1 j
    rw [neg_zero, S.α_zero]

/-- `S.rowTwist (g + h)` is `S.rowTwist g` after `S.rowTwist h`. -/
theorem rowTwist_add (g h : ZMod 3) (T : Matrix (Fin 2) (Fin 2) A) :
    S.rowTwist (g + h) T = S.rowTwist g (S.rowTwist h T) := by
  ext i j
  fin_cases i
  · show S.α (g + h) (T 0 j) = S.α g (S.α h (T 0 j))
    exact S.α_add g h _
  · show S.α (-(g + h)) (T 1 j) = S.α (-g) (S.α (-h) (T 1 j))
    rw [neg_add, S.α_add]

/-- `S.rowTwist g` fixes the identity matrix. -/
theorem rowTwist_one (g : ZMod 3) : S.rowTwist g 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rowTwist]

/-- The upper left entry of `S.Γ a 0` is `a`. -/
theorem Γ_zero_apply_zero_zero (a : A) : S.Γ a 0 0 0 = a := rfl

/-- The upper right entry of `S.Γ a 0` is zero. -/
theorem Γ_zero_apply_zero_one (a : A) : S.Γ a 0 0 1 = 0 := by
  show (Real.sqrt d : ℂ) • (star S.s * S.ρ 0) = 0
  rw [map_zero, mul_zero, smul_zero]

/-- The lower left entry of `S.Γ a 0` is zero. -/
theorem Γ_zero_apply_one_zero (a : A) : S.Γ a 0 1 0 = 0 := rfl

/-- The lower right entry of `S.Γ a 0` is `S.ρ a`. -/
theorem Γ_zero_apply_one_one (a : A) : S.Γ a 0 1 1 = S.ρ a := by
  show S.ρ a + (Real.sqrt (d - 1) : ℂ) • (star (S.t 0) * S.ρ 0) = S.ρ a
  rw [map_zero, mul_zero, smul_zero, add_zero]

/-- The twist carries left multiplication by `Γ(a, 0)` to left multiplication by
`Γ(α g a, 0)`. -/
theorem rowTwist_Γ_zero_mul (g : ZMod 3) (a : A) (T : Matrix (Fin 2) (Fin 2) A) :
    S.rowTwist g (S.Γ a 0 * T) = S.Γ (S.α g a) 0 * S.rowTwist g T := by
  have h : S.α (-g) (S.ρ a) = S.ρ (S.α g a) := by rw [S.α_ρ, neg_neg]
  ext i j
  fin_cases i
  · show S.α g ((S.Γ a 0 * T) 0 j) = (S.Γ (S.α g a) 0 * S.rowTwist g T) 0 j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      Γ_zero_apply_zero_zero, Γ_zero_apply_zero_one, Γ_zero_apply_zero_zero,
      Γ_zero_apply_zero_one, zero_mul, zero_mul, add_zero, add_zero, map_mul,
      rowTwist_apply_zero]
  · show S.α (-g) ((S.Γ a 0 * T) 1 j) = (S.Γ (S.α g a) 0 * S.rowTwist g T) 1 j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      Γ_zero_apply_one_zero, Γ_zero_apply_one_one, Γ_zero_apply_one_zero,
      Γ_zero_apply_one_one, zero_mul, zero_mul, zero_add, zero_add, map_mul, h,
      rowTwist_apply_one]

/-- `S.rowTwist g` preserves the twisted core. -/
theorem rowTwist_mem_twistedCore (g : ZMod 3) {T : Matrix (Fin 2) (Fin 2) A}
    (hT : T ∈ S.twistedCore) : S.rowTwist g T ∈ S.twistedCore := by
  obtain ⟨h1, h2, h3, h4⟩ := S.mem_twistedCore_iff.mp hT
  exact S.mem_twistedCore_iff.mpr ⟨S.α_mem_graded g 0 _ h1, S.α_mem_graded g (-1) _ h2,
    S.α_mem_graded (-g) 1 _ h3, S.α_mem_graded (-g) 0 _ h4⟩

/-- The twist preserves the form `Tr (T⋆ T')`. -/
theorem Tr_star_rowTwist_mul (g : ZMod 3) (T T' : Matrix (Fin 2) (Fin 2) A) :
    S.Tr (star (S.rowTwist g T) * S.rowTwist g T') = S.Tr (star T * T') := by
  have key : ∀ j : Fin 2, S.ω ((star (S.rowTwist g T) * S.rowTwist g T') j j) =
      S.ω ((star T * T') j j) := by
    intro j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, rowTwist_apply_zero,
      rowTwist_apply_one, map_add]
    rw [← map_star, ← map_mul, S.ω_α, ← map_star, ← map_mul, S.ω_α]
  rw [Tr_apply, Tr_apply, key 0, key 1]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {D : TracialData K} (π : S.twistedCore →⋆ₐ[ℂ] D.alg)

/-! ### The unitaries -/

/-- The twist, as a linear map of the twisted core. -/
def coreTwist (g : ZMod 3) : S.twistedCore →ₗ[ℂ] S.twistedCore where
  toFun T := ⟨S.rowTwist g T, S.rowTwist_mem_twistedCore g T.2⟩
  map_add' _ _ := Subtype.ext (map_add (S.rowTwist g) _ _)
  map_smul' c _ := Subtype.ext (map_smul (S.rowTwist g) c _)

/-- The matrix underlying `S.coreTwist g T` is `S.rowTwist g T`. -/
theorem coe_coreTwist (g : ZMod 3) (T : S.twistedCore) :
    (S.coreTwist g T : Matrix (Fin 2) (Fin 2) A) = S.rowTwist g T := rfl

/-- The vector of the Hilbert space given by a matrix of the twisted core. -/
noncomputable def vecHom : S.twistedCore →ₗ[ℂ] D.Space where
  toFun T := D.vec (π T)
  map_add' T T' := by rw [map_add, D.vec_add]
  map_smul' c T := by rw [map_smul, D.vec_smul, RingHom.id_apply]

/-- `S.vecHom π T` is the vector of `π T`. -/
theorem vecHom_apply (T : S.twistedCore) : S.vecHom π T = D.vec (π T) := rfl

/-- If `π` is surjective, the vectors `S.vecHom π T` are dense. -/
theorem denseRange_vecHom (hsurj : Function.Surjective π) : DenseRange (S.vecHom π) := by
  have h : Set.range (S.vecHom π) = Set.range D.vec := by
    ext ξ
    constructor
    · rintro ⟨T, rfl⟩
      exact ⟨π T, rfl⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨T, rfl⟩ := hsurj a
      exact ⟨T, rfl⟩
  unfold DenseRange
  rw [h]
  exact D.denseRange_vec

/-- If `π` carries `S.Tr` to the trace of `D`, the twist `S.coreTwist g` preserves the norm of the
vectors `S.vecHom π T`. -/
theorem norm_vecHom_coreTwist (hπ : ∀ T, D.tr (π T) = S.Tr T) (g : ZMod 3) (T : S.twistedCore) :
    ‖S.vecHom π (S.coreTwist g T)‖ = ‖S.vecHom π T‖ := by
  have h : ∀ T : S.twistedCore, ‖S.vecHom π T‖ ^ 2 =
      (S.Tr (star (T : Matrix (Fin 2) (Fin 2) A) * T)).re := by
    intro T
    rw [vecHom_apply, D.norm_vec_sq, ← map_star, ← map_mul, hπ]
    rfl
  have h2 : ‖S.vecHom π (S.coreTwist g T)‖ ^ 2 = ‖S.vecHom π T‖ ^ 2 := by
    rw [h, h, coe_coreTwist, Tr_star_rowTwist_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

/-- The unitary of the Hilbert space that implements the twist by `g`. -/
noncomputable def twistUnitary (g : ZMod 3) : D.Space →L[ℂ] D.Space :=
  (S.vecHom π ∘ₗ S.coreTwist g).extendOfNorm (S.vecHom π)

/-- `S.coreTwist g` undoes `S.coreTwist (-g)`. -/
theorem coreTwist_neg_coreTwist (g : ZMod 3) (T : S.twistedCore) :
    S.coreTwist g (S.coreTwist (-g) T) = T := by
  apply Subtype.ext
  rw [coe_coreTwist, coe_coreTwist, ← rowTwist_add, add_neg_cancel, rowTwist_zero]

variable (hπ : ∀ T, D.tr (π T) = S.Tr T) (hsurj : Function.Surjective π)

include hπ hsurj

/-- The operator `S.twistUnitary π g` implements the twist on the vectors `S.vecHom π T`, has the
operator for `-g` as inverse and as adjoint, and preserves norms. -/
theorem twistUnitary_spec (g : ZMod 3) :
    (∀ T, S.twistUnitary π g (S.vecHom π T) = S.vecHom π (S.coreTwist g T)) ∧
      S.twistUnitary π g * S.twistUnitary π (-g) = 1 ∧
      star (S.twistUnitary π g) = S.twistUnitary π (-g) ∧
      ∀ ξ, ‖S.twistUnitary π g ξ‖ = ‖ξ‖ :=
  ContinuousLinearMap.exists_unitary_of_denseRange (S.vecHom π) (S.denseRange_vecHom π hsurj)
    (S.coreTwist g) (S.coreTwist (-g)) (S.norm_vecHom_coreTwist π hπ g)
    (S.norm_vecHom_coreTwist π hπ (-g)) (S.coreTwist_neg_coreTwist g)
    (fun T => by simpa using S.coreTwist_neg_coreTwist (-g) T)

/-- `S.twistUnitary π g` sends the vector of `π T` to the vector of `π (S.coreTwist g T)`. -/
theorem twistUnitary_vec (g : ZMod 3) (T : S.twistedCore) :
    S.twistUnitary π g (D.vec (π T)) = D.vec (π (S.coreTwist g T)) :=
  (S.twistUnitary_spec π hπ hsurj g).1 T

/-- `S.twistUnitary π g` times `S.twistUnitary π (-g)` is the identity. -/
theorem twistUnitary_mul_neg (g : ZMod 3) :
    S.twistUnitary π g * S.twistUnitary π (-g) = 1 :=
  (S.twistUnitary_spec π hπ hsurj g).2.1

/-- `S.twistUnitary π (-g)` times `S.twistUnitary π g` is the identity. -/
theorem twistUnitary_neg_mul (g : ZMod 3) :
    S.twistUnitary π (-g) * S.twistUnitary π g = 1 := by
  simpa using S.twistUnitary_mul_neg π hπ hsurj (-g)

/-- `S.twistUnitary π g` preserves norms. -/
theorem norm_twistUnitary_apply (g : ZMod 3) (ξ : D.Space) : ‖S.twistUnitary π g ξ‖ = ‖ξ‖ :=
  (S.twistUnitary_spec π hπ hsurj g).2.2.2 ξ

omit hπ in
/-- Two bounded operators that agree on the vectors of the twisted core are equal. -/
theorem ext_vecHom {X Y : D.Space →L[ℂ] D.Space}
    (h : ∀ T : S.twistedCore, X (D.vec (π T)) = Y (D.vec (π T))) : X = Y :=
  D.ext_vec (fun a => by
    obtain ⟨T, rfl⟩ := hsurj a
    exact h T)

/-- `S.twistUnitary π 0` is the identity. -/
theorem twistUnitary_zero : S.twistUnitary π 0 = 1 := by
  refine S.ext_vecHom π hsurj (fun T => ?_)
  rw [S.twistUnitary_vec π hπ hsurj, one_apply_eq_self]
  congr 2
  exact Subtype.ext (S.rowTwist_zero T)

/-- `S.twistUnitary π` turns sums of group elements into products of operators. -/
theorem twistUnitary_add (g h : ZMod 3) :
    S.twistUnitary π (g + h) = S.twistUnitary π g * S.twistUnitary π h := by
  refine S.ext_vecHom π hsurj (fun T => ?_)
  rw [S.twistUnitary_vec π hπ hsurj, mul_apply_eq_comp, S.twistUnitary_vec π hπ hsurj,
    S.twistUnitary_vec π hπ hsurj]
  congr 2
  exact Subtype.ext (S.rowTwist_add g h T)

/-- `S.twistUnitary π g` fixes the vector `D.Ω`. -/
theorem twistUnitary_Ω (g : ZMod 3) : S.twistUnitary π g D.Ω = D.Ω := by
  have h1 : D.Ω = D.vec (π 1) := by rw [map_one]; rfl
  rw [h1, S.twistUnitary_vec π hπ hsurj]
  congr 2
  exact Subtype.ext (S.rowTwist_one g)

omit hπ hsurj in
/-- The operator of `Γ(a, 0)` in the tracial datum. -/
theorem op_Γ_zero_eq_rep {a : A} (ha : a ∈ S.gr 0) :
    S.op π (S.Γ a 0) = D.rep (π (S.coreΓ ⟨a, ha⟩)) :=
  S.op_of_mem π (S.Γ_zero_mem_twistedCore ha)

/-- The unitary of `g` conjugates the operator of `Γ(a, 0)` to that of `Γ(α g a, 0)`. -/
theorem twistUnitary_mul_op_mul (g : ZMod 3) {a : A} (ha : a ∈ S.gr 0) :
    S.twistUnitary π g * S.op π (S.Γ a 0) * S.twistUnitary π (-g) =
      S.op π (S.Γ (S.α g a) 0) := by
  have ha' : S.α g a ∈ S.gr 0 := S.α_mem_graded g 0 a ha
  rw [S.op_Γ_zero_eq_rep π ha, S.op_Γ_zero_eq_rep π ha']
  refine S.ext_vecHom π hsurj (fun T => ?_)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, S.twistUnitary_vec π hπ hsurj, D.rep_vec,
    ← map_mul, S.twistUnitary_vec π hπ hsurj, D.rep_vec, ← map_mul]
  congr 2
  apply Subtype.ext
  rw [coe_coreTwist]
  have h1 : ((S.coreΓ ⟨a, ha⟩ * S.coreTwist (-g) T : S.twistedCore) :
      Matrix (Fin 2) (Fin 2) A) = S.Γ a 0 * S.rowTwist (-g) T := rfl
  have h2 : ((S.coreΓ ⟨S.α g a, ha'⟩ * T : S.twistedCore) : Matrix (Fin 2) (Fin 2) A) =
      S.Γ (S.α g a) 0 * T := rfl
  rw [h1, h2, rowTwist_Γ_zero_mul, ← rowTwist_add, add_neg_cancel, rowTwist_zero]

omit hπ hsurj in
/-! ### The automorphisms -/

/-- The automorphism of the bounded operators implemented by the unitary of `g`. -/
noncomputable def coreAut (g : ZMod 3) (x : D.Space →L[ℂ] D.Space) : D.Space →L[ℂ] D.Space :=
  S.twistUnitary π g * x * S.twistUnitary π (-g)

/-- `S.coreAut π g` is multiplicative. -/
theorem coreAut_mul (g : ZMod 3) (x y : D.Space →L[ℂ] D.Space) :
    S.coreAut π g (x * y) = S.coreAut π g x * S.coreAut π g y := by
  unfold coreAut
  calc S.twistUnitary π g * (x * y) * S.twistUnitary π (-g)
      = S.twistUnitary π g * x * 1 * y * S.twistUnitary π (-g) := by
        simp only [mul_one, mul_assoc]
    _ = S.twistUnitary π g * x * S.twistUnitary π (-g) *
          (S.twistUnitary π g * y * S.twistUnitary π (-g)) := by
        rw [← S.twistUnitary_neg_mul π hπ hsurj g]
        simp only [mul_assoc]

omit hπ hsurj in
/-- `S.coreAut π g` is additive. -/
theorem coreAut_add (g : ZMod 3) (x y : D.Space →L[ℂ] D.Space) :
    S.coreAut π g (x + y) = S.coreAut π g x + S.coreAut π g y := by
  unfold coreAut
  rw [mul_add, add_mul]

omit hπ hsurj in
/-- `S.coreAut π g` commutes with subtraction. -/
theorem coreAut_sub (g : ZMod 3) (x y : D.Space →L[ℂ] D.Space) :
    S.coreAut π g (x - y) = S.coreAut π g x - S.coreAut π g y := by
  unfold coreAut
  rw [mul_sub, sub_mul]

omit hπ hsurj in
/-- `S.coreAut π g` commutes with scalar multiplication. -/
theorem coreAut_smul (g : ZMod 3) (c : ℂ) (x : D.Space →L[ℂ] D.Space) :
    S.coreAut π g (c • x) = c • S.coreAut π g x := by
  unfold coreAut
  rw [mul_smul_comm, smul_mul_assoc]

/-- `S.coreAut π g` fixes the identity operator. -/
theorem coreAut_one (g : ZMod 3) : S.coreAut π g 1 = 1 := by
  unfold coreAut
  rw [mul_one, S.twistUnitary_mul_neg π hπ hsurj]

/-- `S.coreAut π 0` is the identity. -/
theorem coreAut_zero (x : D.Space →L[ℂ] D.Space) : S.coreAut π 0 x = x := by
  unfold coreAut
  rw [neg_zero, S.twistUnitary_zero π hπ hsurj, one_mul, mul_one]

/-- `S.coreAut π (g + h)` is `S.coreAut π g` after `S.coreAut π h`. -/
theorem coreAut_add_apply (g h : ZMod 3) (x : D.Space →L[ℂ] D.Space) :
    S.coreAut π (g + h) x = S.coreAut π g (S.coreAut π h x) := by
  unfold coreAut
  rw [S.twistUnitary_add π hπ hsurj, neg_add, add_comm (-g) (-h),
    S.twistUnitary_add π hπ hsurj]
  simp only [mul_assoc]

/-- `S.coreAut π (-g)` undoes `S.coreAut π g`. -/
theorem coreAut_neg_coreAut (g : ZMod 3) (x : D.Space →L[ℂ] D.Space) :
    S.coreAut π (-g) (S.coreAut π g x) = x := by
  rw [← S.coreAut_add_apply π hπ hsurj, neg_add_cancel, S.coreAut_zero π hπ hsurj]

/-- `S.coreAut π g` undoes `S.coreAut π (-g)`. -/
theorem coreAut_coreAut_neg (g : ZMod 3) (x : D.Space →L[ℂ] D.Space) :
    S.coreAut π g (S.coreAut π (-g) x) = x := by
  rw [← S.coreAut_add_apply π hπ hsurj, add_neg_cancel, S.coreAut_zero π hπ hsurj]

/-- The automorphism of `g` sends the operator of `Γ(a, 0)` to that of `Γ(α g a, 0)`. -/
theorem coreAut_op_Γ_zero (g : ZMod 3) {a : A} (ha : a ∈ S.gr 0) :
    S.coreAut π g (S.op π (S.Γ a 0)) = S.op π (S.Γ (S.α g a) 0) :=
  S.twistUnitary_mul_op_mul π hπ hsurj g ha

/-- The automorphisms act on the vector `Ω` through the unitaries. -/
theorem coreAut_apply_Ω (g : ZMod 3) (x : D.Space →L[ℂ] D.Space) :
    S.coreAut π g x D.Ω = S.twistUnitary π g (x D.Ω) := by
  unfold coreAut
  rw [mul_apply_eq_comp, mul_apply_eq_comp, S.twistUnitary_Ω π hπ hsurj]

/-- The automorphisms preserve the two-norm. -/
theorem norm_coreAut_apply_Ω (g : ZMod 3) (x : D.Space →L[ℂ] D.Space) :
    ‖S.coreAut π g x D.Ω‖ = ‖x D.Ω‖ := by
  rw [S.coreAut_apply_Ω π hπ hsurj, S.norm_twistUnitary_apply π hπ hsurj]

/-- The automorphisms map the von Neumann algebra of the small algebra into itself. -/
theorem coreAut_mem_subAlg_algN (g : ZMod 3) {x : D.Space →L[ℂ] D.Space}
    (hx : x ∈ D.subAlg (S.algN π)) : S.coreAut π g x ∈ D.subAlg (S.algN π) := by
  have hx' := VonNeumannAlgebra.mem_bicommutant_iff.mp hx
  refine VonNeumannAlgebra.mem_bicommutant_iff.mpr (fun y hy => ?_)
  -- `U (-g) y U g` commutes with the small algebra
  have hy' : ∀ a ∈ (S.algN π).map D.repHom,
      a * (S.twistUnitary π (-g) * y * S.twistUnitary π g) =
        S.twistUnitary π (-g) * y * S.twistUnitary π g * a := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := StarSubalgebra.mem_map.mp ha
    obtain ⟨c, rfl⟩ := S.exists_eq_π_coreΓ_of_mem_algN π hb
    have hc' : S.α g (c : A) ∈ S.gr 0 := S.α_mem_graded g 0 _ c.2
    have h1 : D.repHom (π (S.coreΓ c)) = S.op π (S.Γ (c : A) 0) :=
      (S.op_Γ_zero_eq_rep π c.2).symm
    have h2 := S.twistUnitary_mul_op_mul π hπ hsurj g c.2
    have h3 : S.op π (S.Γ (S.α g (c : A)) 0) ∈ (S.algN π).map D.repHom := by
      rw [S.op_Γ_zero_eq_rep π hc']
      exact StarSubalgebra.mem_map.mpr ⟨_, S.π_coreΓ_mem_algN π _, rfl⟩
    have h4 := hy _ h3
    rw [h1]
    have e1 : S.op π (S.Γ (c : A) 0) = S.twistUnitary π (-g) *
        S.op π (S.Γ (S.α g (c : A)) 0) * S.twistUnitary π g := by
      rw [← h2]
      calc S.op π (S.Γ (c : A) 0) = 1 * S.op π (S.Γ (c : A) 0) * 1 := by rw [one_mul, mul_one]
        _ = _ := by
          rw [← S.twistUnitary_neg_mul π hπ hsurj g]
          simp only [mul_assoc]
    rw [e1]
    calc S.twistUnitary π (-g) * S.op π (S.Γ (S.α g (c : A)) 0) * S.twistUnitary π g *
          (S.twistUnitary π (-g) * y * S.twistUnitary π g)
        = S.twistUnitary π (-g) * S.op π (S.Γ (S.α g (c : A)) 0) *
            (S.twistUnitary π g * S.twistUnitary π (-g)) * y * S.twistUnitary π g := by
          simp only [mul_assoc]
      _ = S.twistUnitary π (-g) * (S.op π (S.Γ (S.α g (c : A)) 0) * y) *
            S.twistUnitary π g := by
          rw [S.twistUnitary_mul_neg π hπ hsurj, mul_one]
          simp only [mul_assoc]
      _ = S.twistUnitary π (-g) * (y * S.op π (S.Γ (S.α g (c : A)) 0)) *
            S.twistUnitary π g := by rw [h4]
      _ = S.twistUnitary π (-g) * y * (S.twistUnitary π g * S.twistUnitary π (-g)) *
            S.op π (S.Γ (S.α g (c : A)) 0) * S.twistUnitary π g := by
          rw [S.twistUnitary_mul_neg π hπ hsurj, mul_one]
          simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  have h5 := hx' _ hy'
  unfold coreAut
  calc y * (S.twistUnitary π g * x * S.twistUnitary π (-g))
      = S.twistUnitary π g * S.twistUnitary π (-g) * y * S.twistUnitary π g * x *
          S.twistUnitary π (-g) := by
        rw [S.twistUnitary_mul_neg π hπ hsurj, one_mul]
        simp only [mul_assoc]
    _ = S.twistUnitary π g * (S.twistUnitary π (-g) * y * S.twistUnitary π g * x) *
          S.twistUnitary π (-g) := by simp only [mul_assoc]
    _ = S.twistUnitary π g * (x * (S.twistUnitary π (-g) * y * S.twistUnitary π g)) *
          S.twistUnitary π (-g) := by rw [h5]
    _ = S.twistUnitary π g * x * S.twistUnitary π (-g) * y *
          (S.twistUnitary π g * S.twistUnitary π (-g)) := by simp only [mul_assoc]
    _ = _ := by rw [S.twistUnitary_mul_neg π hπ hsurj, mul_one]

/-! ### The automorphisms of the small von Neumann algebra inside the big one -/

/-- The automorphism of `g`, as an automorphism of the algebra of the small von Neumann algebra,
seen inside the algebra of the big one. -/
noncomputable def coreAlgEquiv (g : ZMod 3) :
    ↥(Subalgebra.comap (D.subAlg (S.algM π)).toSubalgebra.val
        (D.subAlg (S.algN π)).toSubalgebra) ≃ₐ[ℂ]
      ↥(Subalgebra.comap (D.subAlg (S.algM π)).toSubalgebra.val
        (D.subAlg (S.algN π)).toSubalgebra) where
  toFun n := ⟨⟨S.coreAut π g (n.1 : D.Space →L[ℂ] D.Space),
      TracialData.subAlg_mono (S.algN_le_algM π) (S.coreAut_mem_subAlg_algN π hπ hsurj g n.2)⟩,
    S.coreAut_mem_subAlg_algN π hπ hsurj g n.2⟩
  invFun n := ⟨⟨S.coreAut π (-g) (n.1 : D.Space →L[ℂ] D.Space),
      TracialData.subAlg_mono (S.algN_le_algM π)
        (S.coreAut_mem_subAlg_algN π hπ hsurj (-g) n.2)⟩,
    S.coreAut_mem_subAlg_algN π hπ hsurj (-g) n.2⟩
  left_inv n := Subtype.ext (Subtype.ext (S.coreAut_neg_coreAut π hπ hsurj g _))
  right_inv n := Subtype.ext (Subtype.ext (S.coreAut_coreAut_neg π hπ hsurj g _))
  map_mul' n n' := Subtype.ext (Subtype.ext (S.coreAut_mul π hπ hsurj g _ _))
  map_add' n n' := Subtype.ext (Subtype.ext (S.coreAut_add π g _ _))
  commutes' c := Subtype.ext (Subtype.ext (by
    show S.coreAut π g (algebraMap ℂ (D.Space →L[ℂ] D.Space) c) =
      algebraMap ℂ (D.Space →L[ℂ] D.Space) c
    rw [Algebra.algebraMap_eq_smul_one, coreAut_smul, S.coreAut_one π hπ hsurj]))

/-- As an operator, `S.coreAlgEquiv π hπ hsurj g n` is `S.coreAut π g` applied to `n`. -/
theorem coe_coreAlgEquiv (g : ZMod 3)
    (n : ↥(Subalgebra.comap (D.subAlg (S.algM π)).toSubalgebra.val
      (D.subAlg (S.algN π)).toSubalgebra)) :
    (((S.coreAlgEquiv π hπ hsurj g n :
        ↥(Subalgebra.comap (D.subAlg (S.algM π)).toSubalgebra.val
          (D.subAlg (S.algN π)).toSubalgebra)) : ↥(D.subAlg (S.algM π)).toSubalgebra) :
        D.Space →L[ℂ] D.Space) =
      S.coreAut π g ((n : ↥(D.subAlg (S.algM π)).toSubalgebra) : D.Space →L[ℂ] D.Space) :=
  rfl

/-- As an operator, the inverse of `S.coreAlgEquiv π hπ hsurj g` at `n` is `S.coreAut π (-g)`
applied to `n`. -/
theorem coe_coreAlgEquiv_symm (g : ZMod 3)
    (n : ↥(Subalgebra.comap (D.subAlg (S.algM π)).toSubalgebra.val
      (D.subAlg (S.algN π)).toSubalgebra)) :
    ((((S.coreAlgEquiv π hπ hsurj g).symm n :
        ↥(Subalgebra.comap (D.subAlg (S.algM π)).toSubalgebra.val
          (D.subAlg (S.algN π)).toSubalgebra)) : ↥(D.subAlg (S.algM π)).toSubalgebra) :
        D.Space →L[ℂ] D.Space) =
      S.coreAut π (-g) ((n : ↥(D.subAlg (S.algM π)).toSubalgebra) : D.Space →L[ℂ] D.Space) :=
  rfl

/-- The automorphisms have order three. -/
theorem coreAlgEquiv_coreAlgEquiv_coreAlgEquiv (g : ZMod 3)
    (n : ↥(Subalgebra.comap (D.subAlg (S.algM π)).toSubalgebra.val
      (D.subAlg (S.algN π)).toSubalgebra)) :
    S.coreAlgEquiv π hπ hsurj g (S.coreAlgEquiv π hπ hsurj g (S.coreAlgEquiv π hπ hsurj g n)) =
      n := by
  apply Subtype.ext
  apply Subtype.ext
  rw [coe_coreAlgEquiv, coe_coreAlgEquiv, coe_coreAlgEquiv, ← S.coreAut_add_apply π hπ hsurj,
    ← S.coreAut_add_apply π hπ hsurj]
  have h3 : g + g + g = 0 := by
    revert g
    decide
  rw [h3, S.coreAut_zero π hπ hsurj]

end IzumiSystem

end Haagerup
