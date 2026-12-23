import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Conditional expectations onto families of matrix spaces

A family of spaces `C a b` of rectangular matrices which is closed under composition and adjoints
and contains the identities is a finite-dimensional C*-category. If positive definite weights `Q a`
intertwine all members of the family, the trace pairing weighted by `Q` defines a projection onto
every `C a b`, and these projections are jointly completely positive.

This is the positivity input for the construction of the Haar functional of a free orthogonal
quantum group from its category of Temperley-Lieb intertwiners.
-/

noncomputable section

namespace FreeOrth

open Matrix
open scoped ComplexOrder

variable {ι : Type*} {i : ι → Type*} [∀ a, Fintype (i a)] [∀ a, DecidableEq (i a)]

/-- Spaces of matrices closed under composition and adjoints and containing the identities,
together with positive definite weights which commute with all their members. -/
structure WeightedStarFamily (i : ι → Type*) [∀ a, Fintype (i a)] [∀ a, DecidableEq (i a)] where
  /-- The space of morphisms from `b` to `a`. -/
  space : ∀ a b, Submodule ℂ (Matrix (i a) (i b) ℂ)
  /-- The weight of the object `a`. -/
  weight : ∀ a, Matrix (i a) (i a) ℂ
  /-- The spaces are closed under composition. -/
  mul_mem : ∀ {a b c x y}, x ∈ space a b → y ∈ space b c → x * y ∈ space a c
  /-- The spaces are closed under adjoints. -/
  conjTranspose_mem : ∀ {a b x}, x ∈ space a b → xᴴ ∈ space b a
  /-- The spaces contain the identities. -/
  one_mem : ∀ a, (1 : Matrix (i a) (i a) ℂ) ∈ space a a
  /-- The weights are positive definite. -/
  weight_posDef : ∀ a, (weight a).PosDef
  /-- The weights commute with all members of the spaces. -/
  weight_comm : ∀ {a b y}, y ∈ space a b → y * weight b = weight a * y

namespace WeightedStarFamily

variable (S : WeightedStarFamily i)

/-- The pairing of a matrix with the members of the opposite space, by the weighted trace. -/
def pairing (a b : ι) :
    Matrix (i a) (i b) ℂ →ₗ[ℂ] Module.Dual ℂ (S.space b a) where
  toFun x :=
    { toFun := fun z => Matrix.trace ((z : Matrix (i b) (i a) ℂ) * x * S.weight b)
      map_add' := fun z z' => by simp [Matrix.add_mul, trace_add]
      map_smul' := fun r z => by simp [trace_smul] }
  map_add' x y := by
    ext z
    simp [Matrix.mul_add, Matrix.add_mul, trace_add]
  map_smul' r x := by
    ext z
    simp [trace_smul]

/-- The pairing is evaluated by the weighted trace. -/
@[simp]
theorem pairing_apply (a b : ι) (x : Matrix (i a) (i b) ℂ) (z : S.space b a) :
    S.pairing a b x z = Matrix.trace ((z : Matrix (i b) (i a) ℂ) * x * S.weight b) := rfl

/-- A member of a space which pairs to zero with the whole opposite space vanishes. -/
theorem eq_zero_of_forall_trace {a b : ι} {y : Matrix (i a) (i b) ℂ} (hy : y ∈ S.space a b)
    (h : ∀ z ∈ S.space b a, Matrix.trace (z * y * S.weight b) = 0) : y = 0 := by
  have h' := h _ (S.conjTranspose_mem hy)
  rw [Matrix.mul_assoc, S.weight_comm hy, ← Matrix.mul_assoc] at h'
  have hz := (((S.weight_posDef a).posSemidef.conjTranspose_mul_mul_same y).trace_eq_zero_iff).1 h'
  ext j k
  by_contra hne
  have hv : (fun j => y j k) ≠ 0 := fun h0 => hne (congrFun h0 j)
  have hpos := (S.weight_posDef a).dotProduct_mulVec_pos hv
  have hzero : star (fun j => y j k) ⬝ᵥ S.weight a *ᵥ (fun j => y j k) = 0 := by
    refine Eq.trans ?_ (congrFun (congrFun hz k) k)
    simp only [dotProduct, mulVec, Matrix.mul_apply, conjTranspose_apply, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [mul_assoc]
  exact hpos.ne' hzero

/-- The pairing between a space and the opposite space. -/
def spacePairing (a b : ι) : S.space a b →ₗ[ℂ] Module.Dual ℂ (S.space b a) :=
  (S.pairing a b).comp (S.space a b).subtype

/-- The pairing between a space and the opposite space separates the points. -/
theorem spacePairing_injective (a b : ι) : Function.Injective (S.spacePairing a b) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy => Subtype.ext ?_
  exact S.eq_zero_of_forall_trace y.2 fun z hz => LinearMap.congr_fun hy ⟨z, hz⟩

/-- The pairing between a space and the opposite space is perfect. -/
theorem spacePairing_bijective (a b : ι) : Function.Bijective (S.spacePairing a b) := by
  refine ⟨S.spacePairing_injective a b, ?_⟩
  have hab := LinearMap.finrank_le_finrank_of_injective (S.spacePairing_injective a b)
  have hba := LinearMap.finrank_le_finrank_of_injective (S.spacePairing_injective b a)
  rw [Subspace.dual_finrank_eq] at hab hba
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Subspace.dual_finrank_eq]; omega)).1 (S.spacePairing_injective a b)

/-- The conditional expectation onto `space a b` for the weighted trace. -/
def expectation (a b : ι) : Matrix (i a) (i b) ℂ →ₗ[ℂ] Matrix (i a) (i b) ℂ :=
  (S.space a b).subtype.comp
    ((LinearEquiv.ofBijective _ (S.spacePairing_bijective a b)).symm.toLinearMap.comp
      (S.pairing a b))

/-- The conditional expectation takes values in the space. -/
theorem expectation_mem (a b : ι) (x : Matrix (i a) (i b) ℂ) :
    S.expectation a b x ∈ S.space a b :=
  ((LinearEquiv.ofBijective _ (S.spacePairing_bijective a b)).symm (S.pairing a b x)).2

/-- The conditional expectation preserves the weighted pairing with the opposite space. -/
theorem trace_expectation {a b : ι} (x : Matrix (i a) (i b) ℂ) {z : Matrix (i b) (i a) ℂ}
    (hz : z ∈ S.space b a) :
    Matrix.trace (z * S.expectation a b x * S.weight b) = Matrix.trace (z * x * S.weight b) :=
  LinearMap.congr_fun
    ((LinearEquiv.ofBijective _ (S.spacePairing_bijective a b)).apply_symm_apply
      (S.pairing a b x)) ⟨z, hz⟩

/-- The conditional expectation is characterised by the weighted pairing. -/
theorem expectation_eq {a b : ι} {x y : Matrix (i a) (i b) ℂ} (hy : y ∈ S.space a b)
    (h : ∀ z ∈ S.space b a,
      Matrix.trace (z * y * S.weight b) = Matrix.trace (z * x * S.weight b)) :
    S.expectation a b x = y := by
  refine sub_eq_zero.1 (S.eq_zero_of_forall_trace (sub_mem (S.expectation_mem a b x) hy) ?_)
  intro z hz
  rw [Matrix.mul_sub, Matrix.sub_mul, trace_sub, S.trace_expectation x hz, h z hz, sub_self]

/-- The conditional expectation fixes the space. -/
theorem expectation_of_mem {a b : ι} {x : Matrix (i a) (i b) ℂ} (hx : x ∈ S.space a b) :
    S.expectation a b x = x :=
  S.expectation_eq hx fun _ _ => rfl

/-- The conditional expectation commutes with adjoints. -/
theorem expectation_conjTranspose (a b : ι) (x : Matrix (i a) (i b) ℂ) :
    S.expectation b a xᴴ = (S.expectation a b x)ᴴ := by
  refine S.expectation_eq (S.conjTranspose_mem (S.expectation_mem a b x)) fun z hz => ?_
  have key : ∀ y : Matrix (i a) (i b) ℂ,
      Matrix.trace (z * yᴴ * S.weight a) = star (Matrix.trace (zᴴ * y * S.weight b)) := by
    intro y
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      (S.weight_posDef b).1.eq, trace_mul_comm (z * yᴴ) (S.weight a), ← Matrix.mul_assoc,
      ← S.weight_comm hz, trace_mul_comm (S.weight b) (yᴴ * z), trace_mul_comm (z * S.weight b) yᴴ,
      Matrix.mul_assoc]
  rw [key, key, S.trace_expectation x (S.conjTranspose_mem hz)]

/-- The conditional expectation is linear over the spaces on both sides. -/
theorem expectation_mul_mul {a b c d : ι} {y : Matrix (i a) (i b) ℂ} (hy : y ∈ S.space a b)
    (x : Matrix (i b) (i c) ℂ) {z : Matrix (i c) (i d) ℂ} (hz : z ∈ S.space c d) :
    S.expectation a d (y * x * z) = y * S.expectation b c x * z := by
  refine S.expectation_eq (S.mul_mem (S.mul_mem hy (S.expectation_mem b c x)) hz) fun w hw => ?_
  have key : ∀ x : Matrix (i b) (i c) ℂ,
      Matrix.trace (w * (y * x * z) * S.weight d) =
        Matrix.trace (z * (w * y) * x * S.weight c) := by
    intro x
    calc Matrix.trace (w * (y * x * z) * S.weight d)
        = Matrix.trace (w * y * x * (z * S.weight d)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (w * y * x * S.weight c * z) := by
        rw [S.weight_comm hz]; simp only [Matrix.mul_assoc]
      _ = Matrix.trace (z * (w * y) * x * S.weight c) := by
        rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [key, key, S.trace_expectation x (S.mul_mem hz (S.mul_mem hw hy))]

/-- The family reindexed along a map of index types. -/
def comap {κ : Type*} (f : κ → ι) : WeightedStarFamily fun k => i (f k) where
  space k l := S.space (f k) (f l)
  weight k := S.weight (f k)
  mul_mem hx hy := S.mul_mem hx hy
  conjTranspose_mem hx := S.conjTranspose_mem hx
  one_mem k := S.one_mem (f k)
  weight_posDef k := S.weight_posDef (f k)
  weight_comm hy := S.weight_comm hy

/-- Reindexing does not change the conditional expectations. -/
theorem comap_expectation {κ : Type*} (f : κ → ι) (k l : κ)
    (x : Matrix (i (f k)) (i (f l)) ℂ) :
    (S.comap f).expectation k l x = S.expectation (f k) (f l) x :=
  (S.comap f).expectation_eq (S.expectation_mem _ _ x) fun _ hz => S.trace_expectation x hz

section Block

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] [∀ a, DecidableEq (i a)] in
/-- A block of a product is the sum of the products of the blocks. -/
private theorem submatrix_mul_blocks (M N : Matrix (Σ a, i a) (Σ a, i a) ℂ)
    (a b : ι) : (M * N).submatrix (Sigma.mk a) (Sigma.mk b) =
      ∑ c, M.submatrix (Sigma.mk a) (Sigma.mk c) * N.submatrix (Sigma.mk c) (Sigma.mk b) := by
  ext j k
  simp [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_sigma]

/-- The block matrices with all blocks in the spaces of the family. -/
def blockAlgebra : Subalgebra ℂ (Matrix (Σ a, i a) (Σ a, i a) ℂ) where
  carrier := {M | ∀ a b, M.submatrix (Sigma.mk a) (Sigma.mk b) ∈ S.space a b}
  mul_mem' {M N} hM hN a b := by
    rw [submatrix_mul_blocks]
    exact sum_mem fun c _ => S.mul_mem (hM a c) (hN c b)
  add_mem' {M N} hM hN a b := add_mem (hM a b) (hN a b)
  algebraMap_mem' r a b := by
    by_cases hab : a = b
    · subst hab
      convert (S.space a a).smul_mem r (S.one_mem a) using 1
      ext j k
      simp [Matrix.algebraMap_matrix_apply, Matrix.one_apply, Sigma.mk.injEq]
    · convert (S.space a b).zero_mem using 1
      ext j k
      simp [Matrix.algebraMap_matrix_apply, hab]

/-- The block diagonal matrix of all weights. -/
def blockWeight : Matrix (Σ a, i a) (Σ a, i a) ℂ := blockDiagonal' S.weight

omit [Fintype ι] [∀ a, Fintype (i a)] [∀ a, DecidableEq (i a)] in
/-- A block diagonal matrix of Hermitian blocks is Hermitian. -/
private theorem blockDiagonal'_isHermitian {W : ∀ a, Matrix (i a) (i a) ℂ}
    (h : ∀ a, (W a).IsHermitian) : (blockDiagonal' W).IsHermitian := by
  rw [IsHermitian, blockDiagonal'_conjTranspose]
  congr
  ext1 a
  exact (h a).eq

/-- The block diagonal weight is positive definite. -/
theorem blockWeight_posDef : S.blockWeight.PosDef := by
  refine .of_dotProduct_mulVec_pos
    (blockDiagonal'_isHermitian fun a => (S.weight_posDef a).1) fun x hx => ?_
  have h : star x ⬝ᵥ S.blockWeight *ᵥ x =
      ∑ a, star (fun j => x ⟨a, j⟩) ⬝ᵥ S.weight a *ᵥ (fun j => x ⟨a, j⟩) := by
    simp only [blockWeight, dotProduct, mulVec, Fintype.sum_sigma, Pi.star_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [Finset.sum_eq_single a]
    · simp [blockDiagonal'_apply_eq]
    · intro b _ hb
      simp [blockDiagonal'_apply_ne _ _ _ (Ne.symm hb)]
    · simp
  rw [h]
  obtain ⟨⟨a, j⟩, haj⟩ := Function.ne_iff.1 hx
  refine Finset.sum_pos' (fun b _ => (S.weight_posDef b).posSemidef.dotProduct_mulVec_nonneg _)
    ⟨a, Finset.mem_univ a, (S.weight_posDef a).dotProduct_mulVec_pos ?_⟩
  exact fun h0 => haj (congrFun h0 j)

omit [Fintype ι] in
/-- The blocks of the block weight are the weights on the diagonal and zero off it. -/
private theorem submatrix_blockWeight (a b : ι) :
    S.blockWeight.submatrix (Sigma.mk a) (Sigma.mk b) =
      if h : a = b then h ▸ S.weight a else 0 := by
  split_ifs with h
  · subst h
    ext j k
    simp [blockWeight, blockDiagonal'_apply_eq]
  · ext j k
    simp [blockWeight, blockDiagonal'_apply_ne _ _ _ h]

/-- The block weight commutes with the block algebra. -/
theorem blockWeight_comm {M : Matrix (Σ a, i a) (Σ a, i a) ℂ} (hM : M ∈ S.blockAlgebra) :
    M * S.blockWeight = S.blockWeight * M := by
  ext ⟨a, j⟩ ⟨b, k⟩
  have h1 : (M * S.blockWeight).submatrix (Sigma.mk a) (Sigma.mk b) =
      (S.blockWeight * M).submatrix (Sigma.mk a) (Sigma.mk b) := by
    rw [submatrix_mul_blocks, submatrix_mul_blocks,
      Finset.sum_eq_single b (fun c _ hc => by rw [S.submatrix_blockWeight, dif_neg hc]; simp)
        (by simp),
      Finset.sum_eq_single a (fun c _ hc => by rw [S.submatrix_blockWeight, dif_neg hc.symm]; simp)
        (by simp),
      S.submatrix_blockWeight, S.submatrix_blockWeight, dif_pos rfl, dif_pos rfl]
    exact S.weight_comm (hM a b)
  exact congrFun (congrFun h1 j) k

/-- The weighted trace of a product of block matrices, as a sum over the blocks. -/
theorem trace_mul_mul_blockWeight (Z P : Matrix (Σ a, i a) (Σ a, i a) ℂ) :
    Matrix.trace (Z * P * S.blockWeight) = ∑ a, ∑ b,
      Matrix.trace (Z.submatrix (Sigma.mk a) (Sigma.mk b) *
      P.submatrix (Sigma.mk b) (Sigma.mk a) * S.weight a) := by
  have h : ∀ M : Matrix (Σ a, i a) (Σ a, i a) ℂ,
      Matrix.trace M = ∑ a, Matrix.trace (M.submatrix (Sigma.mk a) (Sigma.mk a)) := fun M => by
    simp [Matrix.trace, Fintype.sum_sigma]
  rw [h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [submatrix_mul_blocks, Finset.sum_eq_single a
    (fun c _ hc => by rw [S.submatrix_blockWeight, dif_neg hc]; simp) (by simp),
    S.submatrix_blockWeight, dif_pos rfl, submatrix_mul_blocks, Finset.sum_mul, trace_sum]

omit [Fintype ι] [DecidableEq ι] in
/-- The blockwise conditional expectation of the rank one matrix `w wᴴ`. -/
def rankOneExpectation (w : ∀ a, i a → ℂ) : Matrix (Σ a, i a) (Σ a, i a) ℂ :=
  Matrix.of fun p q => S.expectation p.1 q.1 (vecMulVec (w p.1) (star (w q.1))) p.2 q.2

/-- The blockwise conditional expectation of a rank one positive matrix is positive. -/
theorem rankOneExpectation_posSemidef (w : ∀ a, i a → ℂ) :
    (S.rankOneExpectation w).PosSemidef := by
  set P := S.rankOneExpectation w with hP
  have hblock : ∀ a b, P.submatrix (Sigma.mk a) (Sigma.mk b) =
      S.expectation a b (vecMulVec (w a) (star (w b))) := fun a b => rfl
  have hPmem : P ∈ S.blockAlgebra := fun a b => by
    rw [hblock]; exact S.expectation_mem a b _
  have hherm : P.IsHermitian := by
    ext ⟨a, j⟩ ⟨b, k⟩
    have h := S.expectation_conjTranspose b a (vecMulVec (w b) (star (w a)))
    rw [conjTranspose_vecMulVec, star_star] at h
    exact (congrFun (congrFun h j) k).symm
  let U : Matrix (Σ a, i a) (Σ a, i a) ℂ := hherm.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℂ _ hherm.eigenvectorUnitary
  have hspec : P = φ (diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hherm.eigenvalues)) :=
    hherm.spectral_theorem
  let ev : (Σ a, i a) → ℂ := (RCLike.ofReal : ℝ → ℂ) ∘ hherm.eigenvalues
  have hfun : ∀ f : ℂ → ℂ, φ (diagonal (f ∘ ev)) ∈ S.blockAlgebra := by
    intro f
    let p := Lagrange.interpolate (Finset.univ.image ev) id f
    have hp : Polynomial.aeval P p = φ (diagonal (f ∘ ev)) := by
      rw [hspec]
      have h1 := Polynomial.aeval_algHom_apply
        (φ.toAlgEquiv.toAlgHom.comp (diagonalAlgHom ℂ)) ev p
      refine h1.trans ?_
      show φ (diagonal _) = _
      congr 2
      funext x
      rw [Polynomial.aeval_pi_apply₂, Polynomial.coe_aeval_eq_eval]
      exact Lagrange.eval_interpolate_at_node f (Function.injective_id.injOn)
        (Finset.mem_image_of_mem ev (Finset.mem_univ x))
    rw [← hp]
    exact Algebra.adjoin_le (Set.singleton_subset_iff.2 hPmem)
      (Polynomial.aeval_mem_adjoin_singleton ℂ P (p := p))
  -- `N` is the negative part of `P` and `R` its square root
  let neg : ℂ → ℂ := fun z => ((max (-z.re) 0 : ℝ) : ℂ)
  let root : ℂ → ℂ := fun z => ((Real.sqrt (max (-z.re) 0) : ℝ) : ℂ)
  set N := φ (diagonal (neg ∘ ev)) with hN
  set R := φ (diagonal (root ∘ ev)) with hR
  have hstar : ∀ f : ℂ → ℝ, (φ (diagonal (fun x => ((f (ev x) : ℝ) : ℂ))))ᴴ =
      φ (diagonal (fun x => ((f (ev x) : ℝ) : ℂ))) := by
    intro f
    rw [← star_eq_conjTranspose, ← map_star]
    congr 1
    rw [star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1
    funext x
    simp
  have hNh : Nᴴ = N := hstar fun z => max (-z.re) 0
  have hRh : Rᴴ = R := hstar fun z => Real.sqrt (max (-z.re) 0)
  have hRR : R * R = N := by
    rw [hR, hN, ← map_mul, diagonal_mul_diagonal]
    congr 2
    funext x
    simp only [Function.comp_apply, root, neg, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (le_max_right _ _)]
  have hNP : N * P = -(N * N) := by
    conv_lhs => rw [hspec]
    rw [hN, ← map_mul, ← map_mul, ← map_neg, diagonal_mul_diagonal, diagonal_mul_diagonal,
      diagonal_neg]
    congr 2
    funext x
    simp only [Function.comp_apply, neg, ev]
    rcases le_total (hherm.eigenvalues x) 0 with hx | hx
    · simp [max_eq_left (neg_nonneg.2 hx)]
    · simp [max_eq_right (neg_nonpos.2 hx)]
  have hQ := S.blockWeight_posDef
  -- the pairing of `P` with the block algebra is the pairing of `w wᴴ`
  let wv : (Σ a, i a) → ℂ := fun p => w p.1 p.2
  have hpair : Matrix.trace (N * P * S.blockWeight) =
      Matrix.trace (N * vecMulVec wv (star wv) * S.blockWeight) := by
    rw [S.trace_mul_mul_blockWeight, S.trace_mul_mul_blockWeight]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hblock, S.trace_expectation _ ((hfun neg) a b)]
    rfl
  have hRmem : R ∈ S.blockAlgebra := hfun root
  have hNmem : N ∈ S.blockAlgebra := hfun neg
  have hright : 0 ≤ Matrix.trace (N * vecMulVec wv (star wv) * S.blockWeight) := by
    have e : Matrix.trace (N * vecMulVec wv (star wv) * S.blockWeight) =
        star wv ⬝ᵥ (Rᴴ * S.blockWeight * R) *ᵥ wv := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, hRh, S.blockWeight_comm hRmem,
        Matrix.mul_assoc S.blockWeight R R, hRR, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
    rw [e]
    exact (hQ.posSemidef.conjTranspose_mul_mul_same R).dotProduct_mulVec_nonneg wv
  have hsq : (Nᴴ * S.blockWeight * N).PosSemidef := hQ.posSemidef.conjTranspose_mul_mul_same N
  have hleft : Matrix.trace (N * P * S.blockWeight) = -Matrix.trace (Nᴴ * S.blockWeight * N) := by
    rw [hNP, Matrix.neg_mul, trace_neg, hNh, Matrix.mul_assoc, Matrix.mul_assoc,
      ← S.blockWeight_comm hNmem]
  have hzero : Matrix.trace (Nᴴ * S.blockWeight * N) = 0 :=
    le_antisymm (neg_nonneg.1 ((hleft ▸ hpair ▸ hright))) hsq.trace_nonneg
  have hN0 : N = 0 := by
    have h0 := hsq.trace_eq_zero_iff.1 hzero
    refine ext_of_mulVec_single fun q => ?_
    rw [zero_mulVec]
    by_contra hne
    refine (hQ.dotProduct_mulVec_pos hne).ne' ?_
    rw [mulVec_mulVec, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, h0,
      zero_mulVec, dotProduct_zero]
  rw [hherm.posSemidef_iff_eigenvalues_nonneg]
  intro x
  have h : diagonal (neg ∘ ev) = 0 := φ.injective (by rw [map_zero]; exact hN0)
  have hx := congrFun (congrFun h x) x
  simp [neg, ev] at hx
  simpa using hx

end Block

/-- **Complete positivity**: the conditional expectations of the rank one matrices formed by any
finite family of vectors form a positive form. -/
theorem expectation_vecMulVec_nonneg [Fintype ι] {p : ι → Type*} [∀ a, Fintype (p a)]
    (w v : ∀ a, p a → i a → ℂ) :
    0 ≤ ∑ a, ∑ x, ∑ j, ∑ b, ∑ y, ∑ m, star (v a x j) * v b y m *
      S.expectation a b (vecMulVec (w a x) (star (w b y))) j m := by
  classical
  have h := ((S.comap (Sigma.fst : (Σ a, p a) → ι)).rankOneExpectation_posSemidef
    (fun k => w k.1 k.2)).dotProduct_mulVec_nonneg (fun q => v q.1.1 q.1.2 q.2)
  simp only [rankOneExpectation, dotProduct, mulVec, Fintype.sum_sigma, Matrix.of_apply,
    Pi.star_apply, comap_expectation, Finset.mul_sum] at h
  refine h.trans_eq ?_
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun m _ => ?_
  ring

end WeightedStarFamily

end FreeOrth
