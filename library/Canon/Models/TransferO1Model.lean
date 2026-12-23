import Canon.AlgebraicTopology.Spectrum.Orthogonal.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2

open CategoryTheory OnePoint Filter Topology Matrix
open scoped Matrix InnerProductSpace

local notation "O(" n ")" => Matrix.orthogonalGroup (Fin n) ℝ
local notation "𝕊" n:max => OnePoint (Fin n → ℝ)

noncomputable section

namespace TransferO1Model

/-- A map `P × X⁺ → Z⁺`, `∞` on `P × {∞}`, is continuous if it is continuous on `P × X` and
proper in `X` locally uniformly in `P`. -/
theorem continuous_elim_infty {P X Z : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [TopologicalSpace Z] [T2Space X] (g : P → X → OnePoint Z)
    (hg : Continuous fun q : P × X => g q.1 q.2)
    (hp : ∀ p₀ (t : Set Z), IsClosed t → IsCompact t → ∃ U ∈ 𝓝 p₀, ∃ L : Set X, IsCompact L ∧
      ∀ p ∈ U, ∀ x, g p x ∈ ((↑) '' t : Set (OnePoint Z)) → x ∈ L) :
    Continuous fun q : P × OnePoint X => q.2.elim ∞ (g q.1) := by
  refine continuous_iff_continuousAt.2 fun ⟨p₀, x₀⟩ => ?_
  induction x₀ using OnePoint.rec with
  | infty =>
    refine (hasBasis_nhds_infty.tendsto_right_iff).2 fun t ⟨htc, htk⟩ => ?_
    obtain ⟨U, hU, L, hL, hUL⟩ := hp p₀ t htc htk
    have hN : ((↑) '' Lᶜ ∪ {∞} : Set (OnePoint X)) ∈ 𝓝 ∞ :=
      hasBasis_nhds_infty.mem_of_mem ⟨hL.isClosed, hL⟩
    filter_upwards [prod_mem_nhds hU hN] with ⟨p, x⟩ ⟨hp', hx⟩
    induction x using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe x =>
      rw [← compl_image_coe]
      intro hxt
      obtain ⟨y, hy, hyx⟩ := hx.resolve_right (by simp)
      rw [coe_injective hyx] at hy
      exact hy (hUL p hp' x hxt)
  | coe x₀ =>
    have he : IsOpenEmbedding (Prod.map id (↑) : P × X → P × OnePoint X) :=
      IsOpenEmbedding.id.prodMap isOpenEmbedding_coe
    exact (he.continuousAt_iff (x := (p₀, x₀))).1 hg.continuousAt

/-- `‖a‖ ≤ n ‖A a‖` for `A ∈ O(n)`. -/
theorem norm_le_of_orthogonal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (a : Fin n → ℝ) :
    ‖a‖ ≤ n * ‖A *ᵥ a‖ := by
  have h1 : Aᵀ * A = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').1 hA
    simpa [Matrix.star_eq_conjTranspose] using this
  have ha : a = Aᵀ *ᵥ (A *ᵥ a) := by rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have hi : a i = ∑ j, Aᵀ i j * (A *ᵥ a) j := congrFun ha i
  rw [hi]
  calc ‖∑ j, Aᵀ i j * (A *ᵥ a) j‖ ≤ ∑ j, ‖Aᵀ i j * (A *ᵥ a) j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, ‖A *ᵥ a‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        have := entry_norm_bound_of_unitary hA j i
        exact (mul_le_of_le_one_left (norm_nonneg _) this).trans (norm_le_pi_norm _ j)
    _ = n * ‖A *ᵥ a‖ := by simp

/-- Concatenation `Sⁿ × Sᵐ → Sᵏ`, `∞` if either argument is `∞`. -/
def sphereσ (n m k : ℕ) (h : n + m = k) (x : OnePoint (Fin n → ℝ))
    (v : OnePoint (Fin m → ℝ)) : OnePoint (Fin k → ℝ) :=
  v.elim ∞ fun b => x.elim ∞ fun a => ((Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ) : _)

/-- Both halves of a concatenation are no longer than it. -/
theorem norm_append_le {n m k : ℕ} (h : n + m = k) (a : Fin n → ℝ) (b : Fin m → ℝ) :
    ‖a‖ ≤ ‖(Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ)‖ ∧
      ‖b‖ ≤ ‖(Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ)‖ := by
  subst h
  constructor <;> refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  · simpa using norm_le_pi_norm (Fin.append a b) (Fin.castAdd m i)
  · simpa using norm_le_pi_norm (Fin.append a b) (Fin.natAdd n i)

/-- Compact sets of `ℝᵏ` are bounded. -/
theorem exists_ball_of_compact {k : ℕ} {t : Set (Fin k → ℝ)} (ht : IsCompact t) :
    ∃ r, ∀ w ∈ t, ‖w‖ ≤ r := by
  obtain ⟨r, hr⟩ := ht.isBounded.subset_closedBall 0
  exact ⟨r, fun w hw => by simpa using hr hw⟩

/-- Concatenation `Sⁿ × Sᵐ → Sᵏ` is continuous. -/
theorem continuous_sphereσ (n m k : ℕ) (h : n + m = k) :
    Continuous fun p : OnePoint (Fin n → ℝ) × OnePoint (Fin m → ℝ) => sphereσ n m k h p.1 p.2 := by
  have hcat : Continuous fun q : (Fin m → ℝ) × (Fin n → ℝ) =>
      (Fin.append q.2 q.1 ∘ Fin.cast h.symm : Fin k → ℝ) := by
    subst h
    refine continuous_pi fun i => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Function.comp_apply, Fin.cast_eq_self, Fin.append_left]; fun_prop
    · simp only [Function.comp_apply, Fin.cast_eq_self, Fin.append_right]; fun_prop
  have hin : Continuous fun q : (Fin m → ℝ) × OnePoint (Fin n → ℝ) =>
      q.2.elim ∞ fun a =>
        ((Fin.append a q.1 ∘ Fin.cast h.symm : Fin k → ℝ) : OnePoint (Fin k → ℝ)) := by
    refine continuous_elim_infty (fun b a => ((Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ) :
      OnePoint (Fin k → ℝ))) (continuous_coe.comp hcat) fun b₀ t _ ht => ?_
    obtain ⟨r, hr⟩ := exists_ball_of_compact ht
    refine ⟨_, univ_mem, Metric.closedBall 0 r, isCompact_closedBall _ _, fun b _ a hat => ?_⟩
    obtain ⟨w, hw, hwe⟩ := hat
    rw [coe_injective.eq_iff] at hwe
    simpa [hwe] using (norm_append_le h a b).1.trans (hr _ (hwe ▸ hw))
  refine (continuous_elim_infty (fun (x : OnePoint (Fin n → ℝ)) (b : Fin m → ℝ) => x.elim ∞ fun a =>
    ((Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ) : OnePoint (Fin k → ℝ)))
    (hin.comp continuous_swap) fun x₀ t _ ht => ?_)
  obtain ⟨r, hr⟩ := exists_ball_of_compact ht
  refine ⟨_, univ_mem, Metric.closedBall 0 r, isCompact_closedBall _ _, fun x _ b hbt => ?_⟩
  induction x using OnePoint.rec with
  | infty => simp at hbt
  | coe a =>
    obtain ⟨w, hw, hwe⟩ := hbt
    rw [elim_some, coe_injective.eq_iff] at hwe
    simpa [hwe] using (norm_append_le h a b).2.trans (hr _ (hwe ▸ hw))

/-- The block sum `A ⊕ B` acts on `Fin.append a b` coordinatewise. -/
theorem blockSum_mulVec {𝕜 : Type} [CommRing 𝕜] {n m k : ℕ} (h : n + m = k)
    (A : Matrix (Fin n) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin m) 𝕜) (a : Fin n → 𝕜)
    (b : Fin m → 𝕜) :
    Matrix.reindex (finSumFinEquiv.trans (finCongr h)) (finSumFinEquiv.trans (finCongr h))
      (Matrix.fromBlocks A 0 0 B) *ᵥ (Fin.append a b ∘ Fin.cast h.symm) =
      Fin.append (A *ᵥ a) (B *ᵥ b) ∘ Fin.cast h.symm := by
  have hs : ∀ {p q : ℕ} (x : Fin p → 𝕜) (y : Fin q → 𝕜),
      Sum.elim x y ∘ finSumFinEquiv.symm = Fin.append x y := fun x y => by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      simp only [Function.comp_apply, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr, Fin.append_left,
        Fin.append_right]
  subst h
  rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, ← hs, ← hs]
  funext i
  simp only [Matrix.fromBlocks_mulVec, Function.comp_def, Equiv.trans_apply,
    Equiv.symm_trans_apply, finCongr_symm, finCongr_apply, Fin.cast_eq_self,
    Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, add_zero, zero_add]

/-- The sphere spectrum `Sₙ = (ℝⁿ)⁺`, `O(n)` acting by matrices. -/
def sphere : OrthogonalSpectrum.{0} where
  X n := OnePoint (Fin n → ℝ)
  base _ := ∞
  act n A := OnePoint.map (A : Matrix (Fin n) (Fin n) ℝ).mulVec
  σ := sphereσ
  act_one n x := by induction x using OnePoint.rec <;> simp
  act_mul n A B x := by induction x using OnePoint.rec <;> simp [Matrix.mulVec_mulVec]
  act_base _ _ := rfl
  continuous_act n := by
    have : (fun p : Matrix.orthogonalGroup (Fin n) ℝ × OnePoint (Fin n → ℝ) =>
        OnePoint.map (p.1 : Matrix (Fin n) (Fin n) ℝ).mulVec p.2) =
        fun p => p.2.elim ∞ fun a => (((p.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ a : Fin n → ℝ) :
          OnePoint (Fin n → ℝ)) := by
      funext ⟨A, x⟩; induction x using OnePoint.rec <;> rfl
    rw [this]
    refine continuous_elim_infty (fun (A : Matrix.orthogonalGroup (Fin n) ℝ) (a : Fin n → ℝ) =>
      (((A : Matrix (Fin n) (Fin n) ℝ) *ᵥ a : Fin n → ℝ) : OnePoint (Fin n → ℝ)))
      (continuous_coe.comp ((continuous_subtype_val.comp continuous_fst).matrix_mulVec
        continuous_snd)) fun A₀ t _ ht => ?_
    obtain ⟨r, hr⟩ := exists_ball_of_compact ht
    refine ⟨_, univ_mem, Metric.closedBall 0 (n * r), isCompact_closedBall _ _,
      fun A _ a hat => ?_⟩
    obtain ⟨w, hw, hwe⟩ := hat
    rw [coe_injective.eq_iff] at hwe
    have := norm_le_of_orthogonal A.2 a
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact this.trans (mul_le_mul_of_nonneg_left (hwe ▸ hr _ hw) (by positivity))
  continuous_σ n m k h := continuous_sphereσ n m k h
  σ_base n m k h v := by induction v using OnePoint.rec <;> rfl
  σ_infty _ _ _ _ _ := rfl
  σ_zero n x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe a =>
      simp only [sphereσ, elim_some]
      congr 1
      rw [Fin.append_right_nil _ _ rfl]
      rfl
  σ_assoc n m p k l h₁ h₂ x a b := by
    subst h₁ h₂
    induction x using OnePoint.rec with
    | infty => rfl
    | coe c =>
      simp only [sphereσ, elim_some]
      congr 1
      show Fin.append (Fin.append c a) b ∘ Fin.cast _ = _
      rw [Fin.append_assoc, Function.comp_assoc]
      rfl
  σ_equivariant n m k h A B C hC x v := by
    induction v using OnePoint.rec with
    | infty => rfl
    | coe b =>
      induction x using OnePoint.rec with
      | infty => rfl
      | coe a =>
        simp only [sphereσ, map_some, elim_some]
        rw [hC, blockSum_mulVec]

/-- A pair `(P, w)` of a matrix and a vector. -/
abbrev Pair (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)

/-- `x ⬝ᵥ x ≤ n ‖x‖²`. -/
theorem dot_self_le {n : ℕ} (x : Fin n → ℝ) : x ⬝ᵥ x ≤ n * ‖x‖ ^ 2 := by
  unfold dotProduct
  calc ∑ i, x i * x i ≤ ∑ _i : Fin n, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        have h := norm_le_pi_norm x i
        rw [Real.norm_eq_abs] at h
        nlinarith [abs_nonneg (x i), abs_mul_abs_self (x i)]
    _ = n * ‖x‖ ^ 2 := by simp

/-- `0 ≤ x ⬝ᵥ x`. -/
theorem dot_self_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

/-- `x ⬝ᵥ x ≤ C` bounds `‖x‖` by `max 1 C`. -/
theorem norm_le_of_dot {n : ℕ} (x : Fin n → ℝ) {C : ℝ} (h : x ⬝ᵥ x ≤ C) : ‖x‖ ≤ max 1 C := by
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left zero_le_one)).2 fun i => ?_
  have hi : x i * x i ≤ C := (Finset.single_le_sum (f := fun j => x j * x j)
    (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)).trans h
  rw [Real.norm_eq_abs]
  by_cases h1 : |x i| ≤ 1
  · exact h1.trans (le_max_left _ _)
  · rw [not_le] at h1
    exact le_max_of_le_right (by nlinarith [abs_mul_abs_self (x i)])

/-- `{x | x ⬝ᵥ x ≤ C}` is compact. -/
theorem isCompact_dot_le (n : ℕ) (C : ℝ) : IsCompact {x : Fin n → ℝ | x ⬝ᵥ x ≤ C} :=
  (isCompact_closedBall (0 : Fin n → ℝ) (max 1 C)).of_isClosed_subset
    (isClosed_le (continuous_id.dotProduct continuous_id) continuous_const)
    fun x hx => by simpa using norm_le_of_dot x hx

/-- `Aᵀ A = 1` on `O(n)`. -/
theorem orth_tA {n : ℕ} (A : O(n)) : A.1ᵀ * A.1 = 1 := by
  have := (Matrix.mem_unitaryGroup_iff').1 A.2
  simpa [Matrix.star_eq_conjTranspose] using this

/-- `O(n)` preserves `⬝ᵥ`. -/
theorem orth_dot {n : ℕ} (A : O(n)) (x y : Fin n → ℝ) : (A.1 *ᵥ x) ⬝ᵥ (A.1 *ᵥ y) = x ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, orth_tA,
    Matrix.one_mulVec]

/-- `(A P Aᵀ)(A w) = A (P w)` on `O(n)`. -/
theorem conj_mulVec {n : ℕ} (A : O(n)) (P : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    (A.1 * P * A.1ᵀ) *ᵥ (A.1 *ᵥ w) = A.1 *ᵥ (P *ᵥ w) := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (A.1 * P), orth_tA, Matrix.mul_one,
    ← Matrix.mulVec_mulVec]

/-- Concatenation `ℝⁿ × ℝᵐ → ℝᵏ`. -/
def app {n m k : ℕ} (h : n + m = k) (a : Fin n → ℝ) (b : Fin m → ℝ) : Fin k → ℝ :=
  Fin.append a b ∘ Fin.cast h.symm

/-- The block sum `A ⊕ B` on `ℝᵏ = ℝⁿ ⊕ ℝᵐ`. -/
def bsum {n m k : ℕ} (h : n + m = k) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.reindex (finSumFinEquiv.trans (finCongr h)) (finSumFinEquiv.trans (finCongr h))
    (Matrix.fromBlocks A 0 0 B)

/-- Coordinates of a concatenation. -/
theorem app_apply {n m k : ℕ} (h : n + m = k) (a : Fin n → ℝ) (b : Fin m → ℝ) (i : Fin k) :
    app h a b i = if hi : (i : ℕ) < n then a ⟨i, hi⟩ else b ⟨i - n, by omega⟩ := by
  subst h
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [app]

/-- Entries of a block sum. -/
theorem bsum_apply {n m k : ℕ} (h : n + m = k) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) (i j : Fin k) :
    bsum h A B i j = if hi : (i : ℕ) < n then (if hj : (j : ℕ) < n then A ⟨i, hi⟩ ⟨j, hj⟩ else 0)
      else (if hj : (j : ℕ) < n then 0 else B ⟨i - n, by omega⟩ ⟨j - n, by omega⟩) := by
  subst h
  simp only [bsum, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_trans_apply,
    finCongr_symm, finCongr_apply, Fin.cast_eq_self]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp

/-- `(A ⊕ B)(a, b) = (A a, B b)`. -/
theorem bsum_mulVec {n m k : ℕ} (h : n + m = k) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) (a : Fin n → ℝ) (b : Fin m → ℝ) :
    bsum h A B *ᵥ app h a b = app h (A *ᵥ a) (B *ᵥ b) :=
  blockSum_mulVec h A B a b

/-- `(a, b) ⬝ᵥ (a', b') = a ⬝ᵥ a' + b ⬝ᵥ b'`. -/
theorem app_dot {n m k : ℕ} (h : n + m = k) (a a' : Fin n → ℝ) (b b' : Fin m → ℝ) :
    app h a b ⬝ᵥ app h a' b' = a ⬝ᵥ a' + b ⬝ᵥ b' := by
  subst h
  simp [app, dotProduct, Fin.sum_univ_add]

/-- `(A ⊕ B) (P ⊕ 0) (A ⊕ B)ᵀ = A P Aᵀ ⊕ 0`. -/
theorem bsum_conj {n m k : ℕ} (h : n + m = k) (A P : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) :
    bsum h A B * bsum h P 0 * (bsum h A B)ᵀ = bsum h (A * P * Aᵀ) 0 := by
  simp only [bsum, Matrix.transpose_reindex, Matrix.fromBlocks_transpose, Matrix.transpose_zero]
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  congr 1
  simp [Matrix.fromBlocks_multiply]

/-- Pairs `(u uᵀ, w)` with `u ⬝ᵥ u = 1` (and `u uᵀ w = 0` if `c`). -/
def lineSet (c : Bool) (n : ℕ) : Set (Pair n) :=
  {p | ∃ u : Fin n → ℝ, u ⬝ᵥ u = 1 ∧ p.1 = vecMulVec u u} ∩ {p | c = true → p.1 *ᵥ p.2 = 0}

/-- Level `n` before compactification. -/
abbrev Lvl (c : Bool) (n : ℕ) : Type := lineSet c n

/-- The rank-one projections `u uᵀ`, `u ⬝ᵥ u = 1`. -/
def projSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  (fun u : Fin n → ℝ => vecMulVec u u) '' {u | u ⬝ᵥ u = 1}

/-- The rank-one projections form a compact set. -/
theorem isCompact_projSet (n : ℕ) : IsCompact (projSet n) :=
  ((isCompact_dot_le n 1).of_isClosed_subset
    (isClosed_eq (continuous_id.dotProduct continuous_id) continuous_const)
    fun u hu => le_of_eq hu).image
    (continuous_matrix fun i j => (continuous_apply i).mul (continuous_apply j))

/-- Each family of pairs is closed. -/
theorem isClosed_lineSet (c : Bool) (n : ℕ) : IsClosed (lineSet c n) := by
  have h1 : {p : Pair n | ∃ u : Fin n → ℝ, u ⬝ᵥ u = 1 ∧ p.1 = vecMulVec u u} =
      Prod.fst ⁻¹' projSet n := by
    ext p
    simp only [projSet, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_image]
    exact ⟨fun ⟨u, hu, h⟩ => ⟨u, hu, h.symm⟩, fun ⟨u, hu, h⟩ => ⟨u, hu, h.symm⟩⟩
  refine IsClosed.inter (h1 ▸ (isCompact_projSet n).isClosed.preimage continuous_fst) ?_
  cases c
  · simp
  · simpa using isClosed_eq (continuous_fst.matrix_mulVec continuous_snd) continuous_const

/-- Bounded parts of a level are compact. -/
theorem isCompact_lvl (c : Bool) (n : ℕ) (C : ℝ) :
    IsCompact {p : Lvl c n | p.1.2 ⬝ᵥ p.1.2 ≤ C} := by
  rw [Subtype.isCompact_iff]
  refine ((isCompact_projSet n).prod (isCompact_dot_le n C)).of_isClosed_subset ?_ ?_
  · have : ((↑) '' {p : Lvl c n | p.1.2 ⬝ᵥ p.1.2 ≤ C} : Set (Pair n)) =
        lineSet c n ∩ {p | p.2 ⬝ᵥ p.2 ≤ C} := by
      ext p
      exact ⟨fun ⟨q, hq, hqp⟩ => hqp ▸ ⟨q.2, hq⟩, fun ⟨h1, h2⟩ => ⟨⟨p, h1⟩, h2, rfl⟩⟩
    rw [this]
    exact (isClosed_lineSet c n).inter
      (isClosed_le ((continuous_snd).dotProduct continuous_snd) continuous_const)
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨⟨u, hu, hP⟩, -⟩ := q.2
    exact ⟨⟨u, hu, hP.symm⟩, hq⟩

/-- A compact set of a level is bounded. -/
theorem exists_dot_bound {c : Bool} {n : ℕ} {t : Set (Lvl c n)} (ht : IsCompact t) :
    ∃ C, ∀ p ∈ t, p.1.2 ⬝ᵥ p.1.2 ≤ C := by
  obtain ⟨r, hr⟩ := exists_ball_of_compact (ht.image (continuous_snd.comp continuous_subtype_val))
  exact ⟨n * r ^ 2, fun p hp => (dot_self_le _).trans
    (by gcongr; exact hr _ ⟨p, hp, rfl⟩)⟩

/-- A compact set of `ℝⁿ` is bounded. -/
theorem exists_dot_bound_vec {n : ℕ} {t : Set (Fin n → ℝ)} (ht : IsCompact t) :
    ∃ C, ∀ x ∈ t, x ⬝ᵥ x ≤ C := by
  obtain ⟨r, hr⟩ := exists_ball_of_compact ht
  exact ⟨n * r ^ 2, fun x hx => (dot_self_le _).trans (by gcongr; exact hr _ hx)⟩

/-- `O(n)` keeps each family of pairs. -/
theorem act_mem {c : Bool} {n : ℕ} (A : O(n)) {p : Pair n} (hp : p ∈ lineSet c n) :
    (A.1 * p.1 * A.1ᵀ, A.1 *ᵥ p.2) ∈ lineSet c n := by
  obtain ⟨⟨u, hu, hP⟩, h0⟩ := hp
  refine ⟨⟨A.1 *ᵥ u, by rw [orth_dot, hu], ?_⟩, fun hc => ?_⟩
  · simp only
    rw [hP, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]
  · simp only
    rw [conj_mulVec, h0 hc, Matrix.mulVec_zero]

/-- The structure map keeps each family of pairs. -/
theorem σ_mem {c : Bool} {n m k : ℕ} (h : n + m = k) {p : Pair n} (hp : p ∈ lineSet c n)
    (b : Fin m → ℝ) : (bsum h p.1 0, app h p.2 b) ∈ lineSet c k := by
  obtain ⟨⟨u, hu, hP⟩, h0⟩ := hp
  refine ⟨⟨app h u 0, by rw [app_dot, hu, dotProduct_zero, add_zero], ?_⟩, fun hc => ?_⟩
  · ext i j
    simp only [hP, bsum_apply, app_apply, vecMulVec_apply]
    split_ifs <;> simp
  · simp only
    rw [bsum_mulVec, h0 hc, Matrix.zero_mulVec]
    funext i
    rw [app_apply]
    split_ifs <;> rfl

/-- `O(n)` on a level: `(P, w) ↦ (A P Aᵀ, A w)`. -/
def actL {c : Bool} {n : ℕ} (A : O(n)) (p : Lvl c n) : Lvl c n := ⟨_, act_mem A p.2⟩

/-- The structure map on levels: `((P, w), b) ↦ (P ⊕ 0, (w, b))`. -/
def σL {c : Bool} {n m k : ℕ} (h : n + m = k) (p : Lvl c n) (b : Fin m → ℝ) : Lvl c k :=
  ⟨_, σ_mem h p.2 b⟩

/-- `continuous_elim_infty` without parameter. -/
theorem continuous_elim_infty' {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    [T2Space X] (g : X → OnePoint Z) (hg : Continuous g)
    (hp : ∀ t : Set Z, IsClosed t → IsCompact t → ∃ L : Set X, IsCompact L ∧
      ∀ x, g x ∈ ((↑) '' t : Set (OnePoint Z)) → x ∈ L) :
    Continuous fun x : OnePoint X => x.elim ∞ g :=
  (continuous_elim_infty (fun (_ : Unit) x => g x) (hg.comp continuous_snd)
    fun _ t htc htk => let ⟨L, hL, hL'⟩ := hp t htc htk
      ⟨_, univ_mem, L, hL, fun _ _ => hL'⟩).comp
    (continuous_const.prodMk continuous_id : Continuous fun x : OnePoint X => ((), x))

/-- The `O(n)`-action on a level is continuous. -/
theorem continuous_actL {c : Bool} {n : ℕ} :
    Continuous fun q : O(n) × Lvl c n => actL q.1 q.2 := by
  have hA : Continuous fun q : O(n) × Lvl c n => q.1.1 :=
    continuous_subtype_val.comp continuous_fst
  have hp : Continuous fun q : O(n) × Lvl c n => q.2.1 :=
    continuous_subtype_val.comp continuous_snd
  exact Continuous.subtype_mk ((hA.matrix_mul hp.fst).matrix_mul hA.matrix_transpose
    |>.prodMk (hA.matrix_mulVec hp.snd)) _

/-- The structure map on levels is continuous. -/
theorem continuous_σL {c : Bool} {n m k : ℕ} (h : n + m = k) :
    Continuous fun q : Lvl c n × (Fin m → ℝ) => σL h q.1 q.2 := by
  have hq : Continuous fun q : Lvl c n × (Fin m → ℝ) => q.1.1 :=
    continuous_subtype_val.comp continuous_fst
  have hP : Continuous fun q : Lvl c n × (Fin m → ℝ) => bsum h q.1.1.1 0 := by
    refine continuous_matrix fun i j => ?_
    simp only [bsum_apply]
    split_ifs
    · exact (continuous_apply_apply _ _).comp hq.fst
    all_goals exact continuous_const
  have hv : Continuous fun q : Lvl c n × (Fin m → ℝ) => app h q.1.1.2 q.2 := by
    refine continuous_pi fun i => ?_
    simp only [app_apply]
    split_ifs
    · exact (continuous_apply _).comp hq.snd
    · exact (continuous_apply _).comp continuous_snd
  exact Continuous.subtype_mk (hP.prodMk hv) _

/-- The `O(n)`-action on a compactified level is continuous. -/
theorem continuous_mapActL {c : Bool} {n : ℕ} :
    Continuous fun p : O(n) × OnePoint (Lvl c n) => OnePoint.map (actL p.1) p.2 := by
  have : (fun p : O(n) × OnePoint (Lvl c n) => OnePoint.map (actL p.1) p.2) =
      fun p => p.2.elim ∞ fun q => ((actL p.1 q : Lvl c n) : OnePoint (Lvl c n)) := by
    funext ⟨A, x⟩; induction x using OnePoint.rec <;> rfl
  rw [this]
  refine continuous_elim_infty (fun (A : O(n)) (q : Lvl c n) =>
    ((actL A q : Lvl c n) : OnePoint (Lvl c n))) (continuous_coe.comp continuous_actL)
    fun _ t _ ht => ?_
  obtain ⟨C, hC⟩ := exists_dot_bound ht
  refine ⟨_, univ_mem, _, isCompact_lvl c n C, fun A _ q hq => ?_⟩
  obtain ⟨y, hy, hye⟩ := hq
  rw [coe_injective.eq_iff] at hye
  have := hC _ hy
  rw [hye] at this
  simpa [actL, orth_dot] using this

/-- The spectrum of the family `lineSet c`: `Σ^∞_+ L_{O(1),ℝ}` for `c = false`, the semifree
`F_{O(1),ℝ}` for `c = true`. -/
def thomSp (c : Bool) : OrthogonalSpectrum.{0} where
  X n := OnePoint (Lvl c n)
  base _ := ∞
  act n A := OnePoint.map (actL A)
  σ n m k h x v := v.elim ∞ fun b => x.elim ∞ fun p => ((σL h p b : Lvl c k) : OnePoint _)
  act_one n x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe p => exact congrArg OnePoint.some (Subtype.ext (by simp [actL]))
  act_mul n A B x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe p =>
      refine congrArg OnePoint.some (Subtype.ext ?_)
      simp only [actL, Submonoid.coe_mul, Matrix.transpose_mul, Matrix.mulVec_mulVec,
        Matrix.mul_assoc]
  act_base _ _ := rfl
  continuous_act n := continuous_mapActL
  continuous_σ n m k h := by
    have hin : Continuous fun q : (Fin m → ℝ) × OnePoint (Lvl c n) =>
        q.2.elim ∞ fun p => ((σL h p q.1 : Lvl c k) : OnePoint (Lvl c k)) := by
      refine continuous_elim_infty (fun b p => ((σL h p b : Lvl c k) : OnePoint (Lvl c k)))
        (continuous_coe.comp ((continuous_σL h).comp continuous_swap)) fun _ t _ ht => ?_
      obtain ⟨C, hC⟩ := exists_dot_bound ht
      refine ⟨_, univ_mem, _, isCompact_lvl c n C, fun b _ p hp => ?_⟩
      obtain ⟨y, hy, hye⟩ := hp
      rw [coe_injective.eq_iff] at hye
      have := hC _ hy
      rw [hye] at this
      simp only [σL, app_dot] at this
      show p.1.2 ⬝ᵥ p.1.2 ≤ C
      linarith [dot_self_nonneg b]
    refine continuous_elim_infty (fun (x : OnePoint (Lvl c n)) (b : Fin m → ℝ) =>
      x.elim ∞ fun p => ((σL h p b : Lvl c k) : OnePoint (Lvl c k)))
      (hin.comp continuous_swap) fun _ t _ ht => ?_
    obtain ⟨C, hC⟩ := exists_dot_bound ht
    refine ⟨_, univ_mem, _, isCompact_dot_le m C, fun x _ b hb => ?_⟩
    induction x using OnePoint.rec with
    | infty => simp at hb
    | coe p =>
      obtain ⟨y, hy, hye⟩ := hb
      rw [elim_some, coe_injective.eq_iff] at hye
      have := hC _ hy
      rw [hye] at this
      simp only [σL, app_dot] at this
      show b ⬝ᵥ b ≤ C
      linarith [dot_self_nonneg p.1.2]
  σ_base n m k h v := by induction v using OnePoint.rec <;> rfl
  σ_infty _ _ _ _ _ := rfl
  σ_zero n x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe p =>
      refine congrArg OnePoint.some (Subtype.ext (Prod.ext ?_ ?_))
      · ext i j
        simp [σL, bsum_apply]
      · show Fin.append p.1.2 _ ∘ Fin.cast _ = p.1.2
        rw [Fin.append_right_nil _ _ rfl]
        rfl
  σ_assoc n m p k l h₁ h₂ x a b := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe q =>
      refine congrArg OnePoint.some (Subtype.ext (Prod.ext ?_ ?_))
      · ext i j
        simp only [σL, bsum_apply]
        split_ifs <;> first | rfl | omega
      · subst h₁ h₂
        show Fin.append (Fin.append q.1.2 a) b ∘ Fin.cast _ = _
        rw [Fin.append_assoc, Function.comp_assoc]
        rfl
  σ_equivariant n m k h A B C hC x v := by
    induction v using OnePoint.rec with
    | infty => rfl
    | coe b =>
      induction x using OnePoint.rec with
      | infty => rfl
      | coe p =>
        refine congrArg OnePoint.some (Subtype.ext (Prod.ext ?_ ?_))
        · show bsum h (A.1 * p.1.1 * A.1ᵀ) 0 = C.1 * bsum h p.1.1 0 * C.1ᵀ
          rw [hC]
          exact (bsum_conj h A.1 p.1.1 B.1).symm
        · show app h (A.1 *ᵥ p.1.2) (B.1 *ᵥ b) = C.1 *ᵥ app h p.1.2 b
          rw [hC]
          exact (bsum_mulVec h A.1 B.1 p.1.2 b).symm

/-- `⟨w, P w⟩`. -/
def qf {n : ℕ} (p : Pair n) : ℝ := p.2 ⬝ᵥ (p.1 *ᵥ p.2)

/-- `w − P w / ⟨w, P w⟩`: `t ↦ t − 1/t` along the line of `P`, the identity across it. -/
def Tvec {n : ℕ} (p : Pair n) : Fin n → ℝ := p.2 - (qf p)⁻¹ • (p.1 *ᵥ p.2)

/-- On a pair `(u uᵀ, w)`, `P w = ⟨u, w⟩ u` and `⟨w, P w⟩ = ⟨u, w⟩²`. -/
theorem qf_eq {c : Bool} {n : ℕ} {p : Pair n} (hp : p ∈ lineSet c n) :
    ∃ u : Fin n → ℝ, u ⬝ᵥ u = 1 ∧ p.1 *ᵥ p.2 = (u ⬝ᵥ p.2) • u ∧
      qf p = (u ⬝ᵥ p.2) * (u ⬝ᵥ p.2) := by
  obtain ⟨⟨u, hu, hP⟩, -⟩ := hp
  have h1 : p.1 *ᵥ p.2 = (u ⬝ᵥ p.2) • u := by
    rw [hP, Matrix.vecMulVec_mulVec, op_smul_eq_smul]
  refine ⟨u, hu, h1, ?_⟩
  rw [qf, h1, dotProduct_smul, smul_eq_mul, dotProduct_comm p.2 u]

/-- `⟨w, P w⟩ ≥ 0`. -/
theorem qf_nonneg {c : Bool} {n : ℕ} {p : Pair n} (hp : p ∈ lineSet c n) : 0 ≤ qf p := by
  obtain ⟨u, -, -, h⟩ := qf_eq hp
  rw [h]
  exact mul_self_nonneg _

/-- The squared length of `T`'s value. -/
theorem Tvec_dot {c : Bool} {n : ℕ} {p : Pair n} (hp : p ∈ lineSet c n) (h0 : qf p ≠ 0) :
    Tvec p ⬝ᵥ Tvec p = p.2 ⬝ᵥ p.2 - 2 + (qf p)⁻¹ := by
  obtain ⟨u, hu, h1, h2⟩ := qf_eq hp
  have ha : u ⬝ᵥ p.2 ≠ 0 := fun h => h0 (by rw [h2, h, zero_mul])
  rw [Tvec, h1, h2, smul_smul]
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct, hu, smul_eq_mul,
    dotProduct_comm p.2 u]
  field_simp
  ring

/-- `⟨w, P w⟩` is continuous on a level. -/
theorem continuous_qf {c : Bool} {n : ℕ} : Continuous fun p : Lvl c n => qf p.1 :=
  (continuous_subtype_val.snd).dotProduct
    (continuous_subtype_val.fst.matrix_mulVec continuous_subtype_val.snd)

/-- `T` on a level, `∞` where `P w = 0`. -/
def Tfun {n : ℕ} (p : Lvl false n) : 𝕊 n :=
  if qf p.1 = 0 then ∞ else ((Tvec p.1 : Fin n → ℝ) : 𝕊 n)

/-- `T` on a level is continuous. -/
theorem continuous_Tfun {n : ℕ} : Continuous (Tfun (n := n)) := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  by_cases h0 : qf p₀.1 = 0
  · show Tendsto Tfun (𝓝 p₀) (𝓝 (Tfun p₀))
    rw [show Tfun p₀ = ∞ from if_pos h0]
    refine (hasBasis_nhds_infty.tendsto_right_iff).2 fun t ⟨_, htk⟩ => ?_
    obtain ⟨D, hD⟩ := exists_dot_bound_vec htk
    have hev : ∀ᶠ p in 𝓝 p₀, qf p.1 < (|D| + 3)⁻¹ :=
      continuous_qf.continuousAt.eventually
        (gt_mem_nhds (show qf p₀.1 < (|D| + 3)⁻¹ by rw [h0]; positivity))
    filter_upwards [hev] with p hp
    by_cases hq : qf p.1 = 0
    · exact Or.inr (if_pos hq)
    · refine Or.inl ⟨Tvec p.1, fun ht => ?_, (if_neg hq).symm⟩
      have h1 := hD _ ht
      rw [Tvec_dot p.2 hq] at h1
      have hpos : 0 < qf p.1 := lt_of_le_of_ne (qf_nonneg p.2) (Ne.symm hq)
      have h2 : |D| + 3 < (qf p.1)⁻¹ := (lt_inv_comm₀ (by positivity) hpos).2 hp
      linarith [dot_self_nonneg p.1.2, le_abs_self D]
  · have hev : (fun p : Lvl false n => ((Tvec p.1 : Fin n → ℝ) : 𝕊 n)) =ᶠ[𝓝 p₀] Tfun := by
      filter_upwards [continuous_qf.continuousAt.eventually_ne h0] with p hp
      exact (if_neg hp).symm
    refine ContinuousAt.congr (continuous_coe.continuousAt.comp ?_) hev
    exact (continuous_subtype_val.snd.continuousAt).sub
      ((continuous_qf.continuousAt.inv₀ h0).smul
        (continuous_subtype_val.fst.matrix_mulVec continuous_subtype_val.snd).continuousAt)

/-- `T : Σ^∞_+ L_{O(1),ℝ} → F^{e,0} = 𝕊`, adjoint to the radial map `r`. -/
def Tmap : MatrixGroupSpectrum.Hom (thomSp false) sphere where
  f n x := x.elim ∞ Tfun
  continuous_f n := continuous_elim_infty' Tfun continuous_Tfun fun t _ ht => by
    obtain ⟨D, hD⟩ := exists_dot_bound_vec ht
    refine ⟨_, isCompact_lvl false n (D + 2), fun p hp => ?_⟩
    obtain ⟨y, hy, hye⟩ := hp
    by_cases hq : qf p.1 = 0
    · rw [show Tfun p = ∞ from if_pos hq] at hye
      exact absurd hye (coe_ne_infty y)
    · rw [show Tfun p = _ from if_neg hq, coe_injective.eq_iff] at hye
      have h1 := hD _ hy
      rw [hye, Tvec_dot p.2 hq] at h1
      have := inv_nonneg.2 (qf_nonneg p.2)
      show p.1.2 ⬝ᵥ p.1.2 ≤ D + 2
      linarith
  f_base _ := rfl
  f_act n A x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe p =>
      change Tfun (actL A p) = OnePoint.map (A.1 *ᵥ ·) (Tfun p)
      have hq : qf (actL A p).1 = qf p.1 := by
        simp only [actL, qf]
        rw [conj_mulVec, orth_dot]
      unfold Tfun
      rw [hq]
      split_ifs
      · rfl
      · refine congrArg OnePoint.some ?_
        simp only [Tvec, hq]
        simp only [actL]
        rw [conj_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul]
  f_σ n m k h x v := by
    induction v using OnePoint.rec with
    | infty => rfl
    | coe b =>
      induction x using OnePoint.rec with
      | infty => rfl
      | coe p =>
        change Tfun (σL h p b) = sphereσ n m k h (Tfun p) b
        have hq : qf (σL h p b).1 = qf p.1 := by
          simp only [σL, qf]
          rw [bsum_mulVec, Matrix.zero_mulVec, app_dot, dotProduct_zero, add_zero]
        unfold Tfun
        rw [hq]
        split_ifs
        · rfl
        · change ((_ : Fin k → ℝ) : 𝕊 k) = ((app h (Tvec p.1) b : Fin k → ℝ) : 𝕊 k)
          refine congrArg OnePoint.some ?_
          simp only [Tvec, hq]
          simp only [σL]
          rw [bsum_mulVec, Matrix.zero_mulVec]
          funext i
          simp only [Pi.sub_apply, Pi.smul_apply, app_apply]
          split_ifs <;> simp

/-- The inclusion of the complement bundle into the trivial bundle. -/
def incl {n : ℕ} (p : Lvl true n) : Lvl false n :=
  ⟨p.1, p.2.1, fun h => absurd h Bool.false_ne_true⟩

/-- `a : F_{O(1),ℝ} → Σ^∞_+ L_{O(1),ℝ}`, adjoint to `0 ∧ Id·O(1)`. -/
def amap : MatrixGroupSpectrum.Hom (thomSp true) (thomSp false) where
  f n := OnePoint.map incl
  continuous_f n := by
    have : OnePoint.map (incl (n := n)) =
        fun x => x.elim ∞ fun p => ((incl p : Lvl false n) : OnePoint (Lvl false n)) := by
      funext x; induction x using OnePoint.rec <;> rfl
    rw [this]
    refine continuous_elim_infty' _
      (continuous_coe.comp (continuous_subtype_val.subtype_mk _)) fun t _ ht => ?_
    obtain ⟨C, hC⟩ := exists_dot_bound ht
    refine ⟨_, isCompact_lvl true n C, fun p hp => ?_⟩
    obtain ⟨y, hy, hye⟩ := hp
    rw [coe_injective.eq_iff] at hye
    have := hC _ hy
    rw [hye] at this
    exact this
  f_base _ := rfl
  f_act n A x := by induction x using OnePoint.rec <;> rfl
  f_σ n m k h x v := by
    induction v using OnePoint.rec with
    | infty => rfl
    | coe b => induction x using OnePoint.rec <;> rfl

/-- Block sums multiply blockwise. -/
theorem bsum_mul {n m k : ℕ} (h : n + m = k) (A A' : Matrix (Fin n) (Fin n) ℝ)
    (B B' : Matrix (Fin m) (Fin m) ℝ) : bsum h A B * bsum h A' B' = bsum h (A * A') (B * B') := by
  simp only [bsum]
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv]
  congr 1
  simp [Matrix.fromBlocks_multiply]

/-- Block sums transpose blockwise. -/
theorem bsum_transpose {n m k : ℕ} (h : n + m = k) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) : (bsum h A B)ᵀ = bsum h Aᵀ Bᵀ := by
  simp [bsum, Matrix.transpose_reindex, Matrix.fromBlocks_transpose]

/-- `1 ⊕ 1 = 1`. -/
theorem bsum_one {n m k : ℕ} (h : n + m = k) :
    bsum h (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  rw [bsum, Matrix.fromBlocks_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

/-- `1 ⊕ A ∈ O(1 + n)`. -/
def oneSum {n : ℕ} (A : O(n)) : O(1 + n) :=
  ⟨bsum rfl 1 A.1, (Matrix.mem_orthogonalGroup_iff' _ _).2 (by
    rw [bsum_transpose, bsum_mul, orth_tA, Matrix.transpose_one, Matrix.mul_one, bsum_one])⟩

/-- `1 ⊕ 1 = 1` in `O(1 + n)`. -/
theorem oneSum_one {n : ℕ} : oneSum (1 : O(n)) = 1 := Subtype.ext (bsum_one rfl)

/-- `A ↦ 1 ⊕ A` is multiplicative. -/
theorem oneSum_mul {n : ℕ} (A B : O(n)) : oneSum (A * B) = oneSum A * oneSum B :=
  Subtype.ext (by
    show bsum rfl 1 (A.1 * B.1) = bsum rfl 1 A.1 * bsum rfl 1 B.1
    rw [bsum_mul, Matrix.mul_one])

/-- `A ↦ 1 ⊕ A` is continuous. -/
theorem continuous_oneSum {n : ℕ} : Continuous (oneSum (n := n)) := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  simp only [bsum_apply]
  split_ifs
  all_goals first
    | exact continuous_const
    | exact (continuous_apply_apply _ _).comp continuous_subtype_val

/-- `1 ⊕ (A ⊕ B) = (1 ⊕ A) ⊕ B`. -/
theorem oneSum_block {n m k : ℕ} (h : n + m = k) (A : O(n)) (B : O(m)) (C : O(k))
    (hC : C.1 = bsum h A.1 B.1) :
    (oneSum C).1 = bsum (by omega : 1 + n + m = 1 + k) (oneSum A).1 B.1 := by
  show bsum rfl 1 C.1 = _
  rw [hC]
  ext i j
  simp only [oneSum, bsum_apply, Fin.val_mk]
  split_ifs <;> first | rfl | omega |
    exact congrArg₂ (fun a b => B.1 a b) (Fin.ext (by simp only [Fin.val_mk]; omega))
      (Fin.ext (by simp only [Fin.val_mk]; omega))

/-- The action of `sh F_{O(1),ℝ}`: `A` acts as `1 ⊕ A`. -/
def shAct (n : ℕ) (A : O(n)) :
    OnePoint (Lvl true (1 + n)) → OnePoint (Lvl true (1 + n)) :=
  OnePoint.map (actL (oneSum A))

/-- The structure maps of `sh F_{O(1),ℝ}`. -/
def shσ (n m k : ℕ) (h : n + m = k) :
    OnePoint (Lvl true (1 + n)) → 𝕊 m → OnePoint (Lvl true (1 + k)) :=
  (thomSp true).σ (1 + n) m (1 + k) (by omega)

/-- The action of `sh F_{O(1),ℝ}` is continuous. -/
theorem continuous_shAct (n : ℕ) :
    Continuous fun p : O(n) × OnePoint (Lvl true (1 + n)) => shAct n p.1 p.2 :=
  Continuous.comp (f := fun p : O(n) × OnePoint (Lvl true (1 + n)) => (oneSum p.1, p.2))
    (g := fun q : O(1 + n) × OnePoint (Lvl true (1 + n)) => OnePoint.map (actL q.1) q.2)
    continuous_mapActL ((continuous_oneSum.comp continuous_fst).prodMk continuous_snd)

/-- The structure maps of `sh F_{O(1),ℝ}` are equivariant. -/
theorem shσ_equivariant (n m k : ℕ) (h : n + m = k) (A : O(n)) (B : O(m)) (C : O(k))
    (hC : (C : Matrix (Fin k) (Fin k) ℝ) = bsum h A.1 B.1) (x : OnePoint (Lvl true (1 + n)))
    (v : 𝕊 m) :
    shσ n m k h (shAct n A x) (OnePoint.map (B : Matrix (Fin m) (Fin m) ℝ).mulVec v) =
      shAct k C (shσ n m k h x v) :=
  (thomSp true).σ_equivariant (1 + n) m (1 + k) (by omega) (oneSum A) B (oneSum C)
    (oneSum_block h A B C hC) x v

/-- `sh F_{O(1),ℝ}`: level `n` is `F_{O(1),ℝ}(ℝ ⊕ ℝⁿ)`, `A` acting as `1 ⊕ A`. -/
def shiftF : OrthogonalSpectrum.{0} where
  X n := OnePoint (Lvl true (1 + n))
  base n := ∞
  act := shAct
  σ := shσ
  act_one n x := by unfold shAct; rw [oneSum_one]; exact (thomSp true).act_one _ x
  act_mul n A B x := by unfold shAct; rw [oneSum_mul]; exact (thomSp true).act_mul _ _ _ x
  act_base n A := rfl
  continuous_act := continuous_shAct
  continuous_σ n m k h := (thomSp true).continuous_σ _ _ _ _
  σ_base n m k h v := (thomSp true).σ_base _ _ _ _ v
  σ_infty n m k h x := (thomSp true).σ_infty _ _ _ _ x
  σ_zero n x := (thomSp true).σ_zero (1 + n) x
  σ_assoc n m p k l h₁ h₂ x a b :=
    (thomSp true).σ_assoc (1 + n) m p (1 + k) (1 + l) (by omega) (by omega) x a b
  σ_equivariant := shσ_equivariant

/-- The point `(e₀ e₀ᵀ, 0)` of `F_{O(1),ℝ}(ℝ)`. -/
def pt1 : Lvl true 1 :=
  ⟨(vecMulVec (fun _ => 1) (fun _ => 1), 0), ⟨⟨fun _ => 1, by simp [dotProduct], rfl⟩,
    fun _ => Matrix.mulVec_zero _⟩⟩

/-- `i : F^{e,0} = 𝕊 → sh F_{O(1),ℝ}`, `w ↦ (e₀ e₀ᵀ, (0, w))`, adjoint to `ψ⁻¹·O(1)`. -/
def imap : MatrixGroupSpectrum.Hom sphere shiftF where
  f n w := (thomSp true).σ 1 n (1 + n) rfl (pt1 : OnePoint (Lvl true 1)) w
  continuous_f n := ((thomSp true).continuous_σ 1 n (1 + n) rfl).comp
    (continuous_const.prodMk continuous_id)
  f_base n := (thomSp true).σ_infty _ _ _ _ _
  f_act n A w := by
    have := (thomSp true).σ_equivariant 1 n (1 + n) rfl 1 A (oneSum A) rfl
      (pt1 : OnePoint (Lvl true 1)) w
    refine Eq.trans ?_ this
    congr 1
    exact ((thomSp true).act_one 1 _).symm
  f_σ n m k h w v := by
    induction v using OnePoint.rec with
    | infty => rfl
    | coe b =>
      induction w using OnePoint.rec with
      | infty => rfl
      | coe a =>
        refine Eq.trans ?_ ((thomSp true).σ_assoc 1 n m (1 + n) (1 + k) rfl (by omega)
          (pt1 : OnePoint (Lvl true 1)) a b).symm
        subst h
        rfl

/-- `d = dim ℝ = 1`: `(1) ⬝ᵥ (1) = 1` in `ℝ^d`. -/
theorem one_dot_one :
    (fun _ => (1 : ℝ) : Fin (Module.finrank ℝ ℝ) → ℝ) ⬝ᵥ (fun _ => 1) = 1 := by
  simp [dotProduct]

/-- The projection `1 1ᵀ` on `ℝ^d`, `d = dim ℝ`. -/
def P1 : Matrix (Fin (Module.finrank ℝ ℝ)) (Fin (Module.finrank ℝ ℝ)) ℝ :=
  vecMulVec (fun _ => 1) (fun _ => 1)

/-- The point `(1 1ᵀ, t)` of `(Σ^∞_+ L_{O(1),ℝ})(ℝ)`. -/
def unitLvl (t : ℝ) : Lvl false (Module.finrank ℝ ℝ) :=
  ⟨(P1, fun _ => t), ⟨_, one_dot_one, rfl⟩, fun h => absurd h Bool.false_ne_true⟩

/-- `S^ℝ → (Σ^∞_+ L_{O(1),ℝ})(ℝ)`, `t ↦ t ∧ Id·O(1)`. -/
def unitPt (w : OnePoint ℝ) : (thomSp false).X (Module.finrank ℝ ℝ) :=
  w.elim ∞ fun t => ((unitLvl t : Lvl false _) : OnePoint _)

/-- The tautological point `Id·O(1) = (1 1ᵀ, 0)` of `F_{O(1),ℝ}(ℝ)`. -/
def tautLvl : Lvl true (Module.finrank ℝ ℝ) :=
  ⟨(P1, 0), ⟨_, one_dot_one, rfl⟩, fun _ => Matrix.mulVec_zero _⟩

/-- `1 1ᵀ` fixes constant vectors. -/
theorem P1_mulVec (t : ℝ) : P1 *ᵥ (fun _ => t) = fun _ => t := by
  funext i
  simp [P1, Matrix.mulVec, dotProduct, vecMulVec_apply]

/-- `t ↦ t − 1/t ∈ S¹` on `ℝ`, `0 ↦ ∞`. -/
def radialFin (t : ℝ) : 𝕊 (Module.finrank ℝ ℝ) :=
  if t = 0 then ∞ else ((fun _ => t - t⁻¹ : Fin (Module.finrank ℝ ℝ) → ℝ) : 𝕊 _)

/-- `T` composed with `t ↦ t ∧ Id·O(1)` is `t ↦ t − 1/t`, `0, ∞ ↦ ∞`. -/
theorem Tmap_unitPt (w : OnePoint ℝ) : Tmap.f _ (unitPt w) = w.elim ∞ radialFin := by
  induction w using OnePoint.rec with
  | infty => rfl
  | coe t =>
    change Tfun (unitLvl t) = radialFin t
    have hq : qf (unitLvl t).1 = t * t := by
      simp only [unitLvl, qf]
      rw [P1_mulVec]
      simp [dotProduct]
    unfold Tfun radialFin
    rw [hq]
    by_cases ht : t = 0
    · simp [ht]
    · rw [if_neg (mul_ne_zero ht ht), if_neg ht]
      refine congrArg OnePoint.some ?_
      simp only [Tvec, hq]
      simp only [unitLvl]
      rw [P1_mulVec]
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp

/-- `t ↦ (1 1ᵀ, t)` is continuous. -/
theorem continuous_unitLvl : Continuous unitLvl :=
  Continuous.subtype_mk (continuous_const.prodMk (continuous_pi fun _ => continuous_id)) _

/-- `t ↦ t ∧ Id·O(1)` is continuous on `S^ℝ`. -/
theorem continuous_unitPt : Continuous unitPt := by
  refine continuous_elim_infty' (fun t : ℝ => ((unitLvl t : Lvl false (Module.finrank ℝ ℝ)) :
    OnePoint (Lvl false (Module.finrank ℝ ℝ)))) (continuous_coe.comp continuous_unitLvl)
    fun t _ ht => ?_
  obtain ⟨C, hC⟩ := exists_dot_bound ht
  refine ⟨Metric.closedBall 0 (max 1 C), isCompact_closedBall _ _, fun x hx => ?_⟩
  obtain ⟨y, hy, hye⟩ := hx
  rw [coe_injective.eq_iff] at hye
  have h := hC _ hy
  rw [hye] at h
  have hx2 : x * x ≤ C := by simpa [unitLvl, dotProduct] using h
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  by_cases h1 : |x| ≤ 1
  · exact h1.trans (le_max_left _ _)
  · rw [not_le] at h1
    exact le_max_of_le_right (by nlinarith [abs_mul_abs_self x])

/-- `(−1) P1 (−1)ᵀ = P1`. -/
theorem neg_one_conj_P1 :
    ((-1 : O(Module.finrank ℝ ℝ)) : Matrix _ _ ℝ) * P1 *
      ((-1 : O(Module.finrank ℝ ℝ)) : Matrix _ _ ℝ)ᵀ = P1 := by
  change (-1 : Matrix _ _ ℝ) * P1 * (-1 : Matrix _ _ ℝ)ᵀ = P1
  simp

end TransferO1Model
