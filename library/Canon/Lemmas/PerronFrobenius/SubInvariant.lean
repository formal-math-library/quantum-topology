/-
Sub-invariant vectors of non-negative matrices.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Sequences

/-!
# Sub-invariant vectors of non-negative matrices

The least `r` for which a non-negative matrix `M` has a positive vector `w` with `M w ≤ r w` plays
the part of the Perron–Frobenius eigenvalue.  Irreducibility is taken relative to a permutation
`τ` of the indices which preserves the matrix, as for the matrix of a map of graphs, which is
indexed by oriented edges; `τ = id` gives the usual notion.

* `Matrix.SubInvariant`, `Matrix.subInvariantRadius`: the inequality and its least factor.
* `Matrix.IsIrreducibleUnder`: no proper invariant set of indices is stable under `τ`.
* `Matrix.subInvariantRadius_transpose`: transposing does not change the radius.
* `Matrix.IsIrreducibleUnder.exists_eigenvector`: the radius has a positive eigenvector.
* `Matrix.IsIrreducibleUnder.subInvariantRadius_lt`: it is strictly monotone.
* `Matrix.subInvariantRadius_eq_max`: block triangular matrices.
* `Matrix.finite_natRadius`: natural matrices of bounded size have finitely many radii below a
  given bound.
-/

noncomputable section

open scoped Topology Matrix
open Filter

namespace Matrix

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Some positive vector is stretched by `M` at most by the factor `r`. -/
def SubInvariant (M : Matrix n n ℝ) (r : ℝ) : Prop :=
  ∃ w, (∀ i, 0 < w i) ∧ ∀ i, (M *ᵥ w) i ≤ r * w i

/-- The least factor by which some positive vector is stretched at most. -/
def subInvariantRadius (M : Matrix n n ℝ) : ℝ :=
  sInf {r | M.SubInvariant r}

/-- No proper non-empty set of indices which is stable under `τ` is carried into itself. -/
def IsIrreducibleUnder (M : Matrix n n ℝ) (τ : n → n) : Prop :=
  ∀ A : Set n, A.Nonempty → (∀ i ∈ A, τ i ∈ A) → (∀ i ∈ A, ∀ j, M i j ≠ 0 → j ∈ A) →
    A = Set.univ

variable {M : Matrix n n ℝ}

theorem SubInvariant.mono {r r' : ℝ} (h : M.SubInvariant r) (hr : r ≤ r') :
    M.SubInvariant r' := by
  obtain ⟨w, hw, h⟩ := h
  exact ⟨w, hw, fun i => (h i).trans (mul_le_mul_of_nonneg_right hr (hw i).le)⟩

theorem mulVec_le_mulVec {l : Type*} {A B : Matrix l n ℝ} (hAB : ∀ i j, A i j ≤ B i j)
    {w : n → ℝ} (hw : ∀ j, 0 ≤ w j) (i : l) : (A *ᵥ w) i ≤ (B *ᵥ w) i :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hAB i j) (hw j)

theorem mulVec_mono {l : Type*} {A : Matrix l n ℝ} (hA : ∀ i j, 0 ≤ A i j) {v w : n → ℝ}
    (hvw : ∀ j, v j ≤ w j) (i : l) : (A *ᵥ v) i ≤ (A *ᵥ w) i :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hvw j) (hA i j)

theorem mulVec_nonneg {l : Type*} {A : Matrix l n ℝ} (hA : ∀ i j, 0 ≤ A i j) {w : n → ℝ}
    (hw : ∀ j, 0 ≤ w j) (i : l) : 0 ≤ (A *ᵥ w) i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (hw j)

theorem mul_le_mulVec {l : Type*} {A : Matrix l n ℝ} (hA : ∀ i j, 0 ≤ A i j) {w : n → ℝ}
    (hw : ∀ j, 0 ≤ w j) (i : l) (j : n) : A i j * w j ≤ (A *ᵥ w) i :=
  Finset.single_le_sum (f := fun j => A i j * w j) (fun j _ => mul_nonneg (hA i j) (hw j))
    (Finset.mem_univ j)

theorem exists_subInvariant (M : Matrix n n ℝ) : ∃ r, M.SubInvariant r := by
  refine ⟨∑ i, |∑ j, M i j|, fun _ => 1, fun _ => one_pos, fun i => ?_⟩
  simp only [mulVec, dotProduct, mul_one]
  exact (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |∑ j, M i j|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i))

theorem setOf_subInvariant_nonempty (M : Matrix n n ℝ) : {r | M.SubInvariant r}.Nonempty :=
  exists_subInvariant M

theorem SubInvariant.nonneg [Nonempty n] (hM : ∀ i j, 0 ≤ M i j) {r : ℝ}
    (h : M.SubInvariant r) : 0 ≤ r := by
  obtain ⟨w, hw, h⟩ := h
  obtain ⟨i⟩ := ‹Nonempty n›
  have h1 : 0 ≤ r * w i := (mulVec_nonneg hM (fun j => (hw j).le) i).trans (h i)
  nlinarith [hw i]

theorem bddBelow_subInvariant [Nonempty n] (hM : ∀ i j, 0 ≤ M i j) :
    BddBelow {r | M.SubInvariant r} :=
  ⟨0, fun _ h => SubInvariant.nonneg hM h⟩

theorem subInvariantRadius_eq_zero [IsEmpty n] (M : Matrix n n ℝ) : M.subInvariantRadius = 0 := by
  have h : {r : ℝ | M.SubInvariant r} = Set.univ :=
    Set.eq_univ_of_forall fun r => ⟨fun i => isEmptyElim i, fun i => isEmptyElim i,
      fun i => isEmptyElim i⟩
  rw [subInvariantRadius, h, Real.sInf_univ]

theorem subInvariantRadius_nonneg (hM : ∀ i j, 0 ≤ M i j) : 0 ≤ M.subInvariantRadius := by
  cases isEmpty_or_nonempty n
  · rw [subInvariantRadius_eq_zero]
  · exact le_csInf (setOf_subInvariant_nonempty M) fun r h => SubInvariant.nonneg hM h

theorem subInvariantRadius_le [Nonempty n] (hM : ∀ i j, 0 ≤ M i j) {r : ℝ}
    (h : M.SubInvariant r) : M.subInvariantRadius ≤ r :=
  csInf_le (bddBelow_subInvariant hM) h

theorem subInvariant_of_lt {r : ℝ} (hr : M.subInvariantRadius < r) : M.SubInvariant r := by
  obtain ⟨s, hs, hsr⟩ := exists_lt_of_csInf_lt (setOf_subInvariant_nonempty M) hr
  exact SubInvariant.mono hs hsr.le

theorem le_subInvariantRadius {c : ℝ} (h : ∀ r, M.SubInvariant r → c ≤ r) :
    c ≤ M.subInvariantRadius :=
  le_csInf (setOf_subInvariant_nonempty M) h

/-- If the row sums of a non-negative matrix are at least `1`, so is its radius. -/
theorem one_le_subInvariantRadius [Nonempty n] (hM : ∀ i j, 0 ≤ M i j)
    (hrow : ∀ i, 1 ≤ ∑ j, M i j) : 1 ≤ M.subInvariantRadius := by
  refine le_subInvariantRadius fun r ⟨w, hw, h⟩ => ?_
  obtain ⟨i, hi⟩ := Finite.exists_min w
  have h1 : w i * 1 ≤ r * w i :=
    calc w i * 1 ≤ w i * ∑ j, M i j := mul_le_mul_of_nonneg_left (hrow i) (hw i).le
      _ = ∑ j, M i j * w i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      _ ≤ (M *ᵥ w) i := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hi j) (hM i j)
      _ ≤ r * w i := h i
  nlinarith [hw i]

/-- A smaller matrix on part of the indices has a smaller radius. -/
theorem SubInvariant.of_le {N : Matrix m m ℝ} (hM : ∀ i j, 0 ≤ M i j) {f : m → n}
    (hf : Function.Injective f) (hle : ∀ a b, N a b ≤ M (f a) (f b)) {r : ℝ}
    (h : M.SubInvariant r) : N.SubInvariant r := by
  obtain ⟨w, hw, h⟩ := h
  refine ⟨w ∘ f, fun a => hw _, fun a => le_trans ?_ (h (f a))⟩
  calc (N *ᵥ (w ∘ f)) a ≤ ∑ b, M (f a) (f b) * w (f b) :=
        Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hle a b) (hw _).le
    _ = ∑ j ∈ Finset.univ.map ⟨f, hf⟩, M (f a) j * w j := by simp
    _ ≤ (M *ᵥ w) (f a) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun j _ _ => mul_nonneg (hM _ _) (hw j).le

theorem subInvariantRadius_mono {N : Matrix m m ℝ} (hN : ∀ a b, 0 ≤ N a b)
    (hM : ∀ i j, 0 ≤ M i j) {f : m → n} (hf : Function.Injective f)
    (hle : ∀ a b, N a b ≤ M (f a) (f b)) : N.subInvariantRadius ≤ M.subInvariantRadius := by
  cases isEmpty_or_nonempty m
  · rw [subInvariantRadius_eq_zero N]; exact subInvariantRadius_nonneg hM
  · exact le_subInvariantRadius fun r h => subInvariantRadius_le hN (h.of_le hM hf hle)

theorem subInvariantRadius_submatrix_equiv (e : m ≃ n) (M : Matrix n n ℝ) :
    (M.submatrix e e).subInvariantRadius = M.subInvariantRadius := by
  have h : ∀ r, (M.submatrix e e).SubInvariant r ↔ M.SubInvariant r := by
    intro r
    constructor
    · rintro ⟨w, hw, h⟩
      refine ⟨w ∘ e.symm, fun i => hw _, fun i => ?_⟩
      have h' := h (e.symm i)
      simp only [mulVec, dotProduct, submatrix_apply, Equiv.apply_symm_apply] at h' ⊢
      rw [← e.sum_comp]
      simpa using h'
    · rintro ⟨w, hw, h⟩
      refine ⟨w ∘ e, fun i => hw _, fun i => ?_⟩
      have h' := h (e i)
      simp only [mulVec, dotProduct, submatrix_apply, Function.comp_apply] at h' ⊢
      rwa [e.sum_comp fun j => M (e i) j * w j]
  simp only [subInvariantRadius, h]

/-- A vector stretched at most by `r` is stretched at most by `r ^ k` by the `k`-th power. -/
theorem pow_mulVec_le [DecidableEq n] (hM : ∀ i j, 0 ≤ M i j) {w : n → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, (M *ᵥ w) i ≤ r * w i) (k : ℕ) (i : n) : ((M ^ k) *ᵥ w) i ≤ r ^ k * w i := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec]
    refine (mulVec_mono hM ih i).trans ?_
    rw [show (fun j => r ^ k * w j) = r ^ k • w from rfl, mulVec_smul, Pi.smul_apply,
      smul_eq_mul, pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h i) (pow_nonneg hr k)

/-- Above every factor of sub-invariance the transpose has a sub-invariant vector. -/
theorem SubInvariant.transpose (hM : ∀ i j, 0 ≤ M i j) {r r' : ℝ} (h : M.SubInvariant r)
    (hr : r < r') : Mᵀ.SubInvariant r' := by
  classical
  cases isEmpty_or_nonempty n
  · exact ⟨fun _ => 1, fun _ => one_pos, fun i => isEmptyElim i⟩
  have hr0 : 0 ≤ r := h.nonneg hM
  have hr' : 0 < r' := hr0.trans_lt hr
  obtain ⟨w, hw, h⟩ := h
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min w
  have hT : ∀ i j, 0 ≤ Mᵀ i j := fun i j => hM j i
  obtain ⟨c, hc⟩ : ∃ c : ℕ → n → ℝ,
      ∀ k, c k = (r'⁻¹) ^ k • ((Mᵀ ^ k) *ᵥ fun _ => (1 : ℝ)) := ⟨_, fun k => rfl⟩
  have hc0 : ∀ j, c 0 j = 1 := fun j => by simp [hc]
  have hcnn : ∀ k j, 0 ≤ c k j := fun k j => by
    rw [hc, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (by positivity)
      (mulVec_nonneg (fun a b => pow_apply_nonneg hT k a b) (fun _ => zero_le_one) j)
  have hstep : ∀ k, Mᵀ *ᵥ c k = r' • c (k + 1) := fun k => by
    rw [hc, hc, mulVec_smul, mulVec_mulVec, ← pow_succ', smul_smul, pow_succ' r'⁻¹,
      ← mul_assoc, mul_inv_cancel₀ hr'.ne', one_mul]
  have hle : ∀ k j, c k j * w j ≤ (r / r') ^ k * ∑ i, w i := by
    intro k j
    rw [hc, Pi.smul_apply, smul_eq_mul, mul_assoc, div_pow, div_eq_inv_mul, mul_assoc, ← inv_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ((Mᵀ ^ k) *ᵥ fun _ => (1 : ℝ)) j * w j
        = ∑ i, (M ^ k) i j * w j := by
          rw [← transpose_pow]
          simp [mulVec, dotProduct, Finset.sum_mul]
      _ ≤ ∑ i, ((M ^ k) *ᵥ w) i := Finset.sum_le_sum fun i _ =>
          mul_le_mulVec (fun a b => pow_apply_nonneg hM k a b) (fun a => (hw a).le) i j
      _ ≤ ∑ i, r ^ k * w i := Finset.sum_le_sum fun i _ => pow_mulVec_le hM hr0 h k i
      _ = r ^ k * ∑ i, w i := by rw [Finset.mul_sum]
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr0 hr'.le)
      ((div_lt_one hr').2 hr)).mul_const (∑ i, w i)
  rw [zero_mul] at hlim
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually_lt_const (hw i₀))
  refine ⟨∑ k ∈ Finset.range (N + 1), c k, fun j => ?_, fun j => ?_⟩
  · rw [Finset.sum_apply]
    exact Finset.sum_pos' (fun k _ => hcnn k j) ⟨0, by simp, by simp [hc0]⟩
  · simp only [mulVec_sum, hstep, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hr'.le
    rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun k => c k j), hc0 j]
    refine add_le_add le_rfl (le_of_mul_le_mul_right ?_ (hw j))
    rw [one_mul]
    exact (hle (N + 1) j).trans ((hN (N + 1) (by omega)).le.trans (hi₀ j))

theorem subInvariantRadius_transpose (hM : ∀ i j, 0 ≤ M i j) :
    Mᵀ.subInvariantRadius = M.subInvariantRadius := by
  cases isEmpty_or_nonempty n
  · rw [subInvariantRadius_eq_zero, subInvariantRadius_eq_zero]
  have key : ∀ {A : Matrix n n ℝ}, (∀ i j, 0 ≤ A i j) →
      Aᵀ.subInvariantRadius ≤ A.subInvariantRadius := fun {A} hA =>
    le_of_forall_gt_imp_ge_of_dense fun r hr => by
      obtain ⟨s, hs, hsr⟩ := exists_between hr
      exact subInvariantRadius_le (fun i j => hA j i) ((subInvariant_of_lt hs).transpose hA hsr)
  exact le_antisymm (key hM) (by simpa using key (A := Mᵀ) fun i j => hM j i)

/-- A matrix which commutes with `τ` has sub-invariant vectors which are `τ`-invariant. -/
theorem SubInvariant.exists_symmetric {τ : n → n} (hττ : Function.Involutive τ)
    (hτ : ∀ i j, M (τ i) (τ j) = M i j) {r : ℝ} (h : M.SubInvariant r) :
    ∃ w, (∀ i, 0 < w i) ∧ (∀ i, w (τ i) = w i) ∧ ∀ i, (M *ᵥ w) i ≤ r * w i := by
  obtain ⟨w, hw, h⟩ := h
  refine ⟨fun i => w i + w (τ i), fun i => add_pos (hw _) (hw _),
    fun i => by simp [hττ i, add_comm], fun i => ?_⟩
  have hflip : (M *ᵥ fun j => w (τ j)) i = (M *ᵥ w) (τ i) := by
    simp only [mulVec, dotProduct]
    rw [← Equiv.sum_comp (Function.Involutive.toPerm τ hττ) fun j => M (τ i) j * w j]
    exact Finset.sum_congr rfl fun j _ => by simp [hτ]
  rw [show (fun i => w i + w (τ i)) = w + fun j => w (τ j) from rfl, mulVec_add, Pi.add_apply,
    Pi.add_apply, hflip, mul_add]
  exact add_le_add (h i) (h (τ i))

omit [Fintype n] in
theorem IsIrreducibleUnder.transpose {τ : n → n} (hττ : Function.Involutive τ)
    (h : M.IsIrreducibleUnder τ) : Mᵀ.IsIrreducibleUnder τ := by
  intro A hne hτA hA
  by_contra hcon
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem A).1 hcon
  have hu := h Aᶜ ⟨x, hx⟩ (fun i hi h' => hi (hττ i ▸ hτA _ h')) fun i hi j hj hjA =>
    hi (hA j hjA i hj)
  obtain ⟨a, ha⟩ := hne
  exact (hu ▸ Set.mem_univ a : a ∈ Aᶜ) ha

omit [Fintype n] in
/-- An invariant `τ`-stable set with one element has all of them. -/
theorem IsIrreducibleUnder.forall_mem {τ : n → n} (h : M.IsIrreducibleUnder τ) {A : Set n}
    {a : n} (ha : a ∈ A) (hτA : ∀ i ∈ A, τ i ∈ A)
    (hA : ∀ i ∈ A, ∀ j, M i j ≠ 0 → j ∈ A) (i : n) : i ∈ A :=
  h A ⟨a, ha⟩ hτA hA ▸ Set.mem_univ i

/-- A vector attaining the radius of an irreducible matrix is an eigenvector. -/
theorem IsIrreducibleUnder.mulVec_eq [Nonempty n] (hM : ∀ i j, 0 ≤ M i j) {τ : n → n}
    (hττ : Function.Involutive τ) (hτ : ∀ i j, M (τ i) (τ j) = M i j)
    (h : M.IsIrreducibleUnder τ) {w : n → ℝ} (hw : ∀ i, 0 < w i) (hwτ : ∀ i, w (τ i) = w i)
    (hle : ∀ i, (M *ᵥ w) i ≤ M.subInvariantRadius * w i) (i : n) :
    (M *ᵥ w) i = M.subInvariantRadius * w i := by
  classical
  set r := M.subInvariantRadius with hr
  have hflip : ∀ v : n → ℝ, (∀ i, v (τ i) = v i) → ∀ i, (M *ᵥ v) (τ i) = (M *ᵥ v) i := by
    intro v hv i
    simp only [mulVec, dotProduct]
    rw [← Equiv.sum_comp (Function.Involutive.toPerm τ hττ) fun j => M (τ i) j * v j]
    exact Finset.sum_congr rfl fun j _ => by simp [hτ, hv]
  -- the number of equalities can be decreased as long as some inequality is strict
  suffices key : ∀ N, ∀ v : n → ℝ, (∀ i, 0 < v i) → (∀ i, v (τ i) = v i) →
      (∀ i, (M *ᵥ v) i ≤ r * v i) →
      (Finset.univ.filter fun i => (M *ᵥ v) i = r * v i).card ≤ N →
      ∀ i, (M *ᵥ v) i = r * v i from key _ w hw hwτ hle le_rfl i
  intro N
  induction N with
  | zero =>
    intro v hv hvτ hvle hcard
    exfalso
    have hlt : ∀ i, (M *ᵥ v) i < r * v i := fun i => lt_of_le_of_ne (hvle i) fun he => by
      have : i ∈ Finset.univ.filter fun i => (M *ᵥ v) i = r * v i := by simp [he]
      simp [Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)] at this
    obtain ⟨i₁, hi₁⟩ := Finite.exists_max fun i => (M *ᵥ v) i / v i
    have hs : M.SubInvariant ((M *ᵥ v) i₁ / v i₁) :=
      ⟨v, hv, fun i => (div_le_iff₀ (hv i)).1 (hi₁ i)⟩
    exact absurd (subInvariantRadius_le hM hs) (not_le.2 ((div_lt_iff₀ (hv i₁)).2 (hlt i₁)))
  | succ N ih =>
    intro v hv hvτ hvle hcard i
    by_contra hne
    -- an equality next to a strict inequality
    obtain ⟨a, ha, b, hab, hb⟩ : ∃ a, (M *ᵥ v) a = r * v a ∧ ∃ b, M a b ≠ 0 ∧
        (M *ᵥ v) b < r * v b := by
      by_contra hcon
      push Not at hcon
      rcases Set.eq_empty_or_nonempty {a | (M *ᵥ v) a = r * v a} with he | ⟨a, ha⟩
      · have hcard0 : (Finset.univ.filter fun i => (M *ᵥ v) i = r * v i).card ≤ N := by
          rw [Finset.filter_false_of_mem fun a _ (ha : (M *ᵥ v) a = r * v a) =>
            Set.eq_empty_iff_forall_notMem.1 he a ha]
          simp
        exact hne (ih v hv hvτ hvle hcard0 i)
      · exact hne (h.forall_mem (A := {a | (M *ᵥ v) a = r * v a}) ha
          (fun j hj => by
            simp only [Set.mem_ofPred_eq] at hj ⊢
            rw [hflip v hvτ, hvτ, hj])
          (fun j hj k hk => le_antisymm (hvle k) (hcon j hj k hk)) i)
    -- decrease the entries at `b` and `τ b` a little
    obtain ⟨t, ht0, ht1, htb⟩ : ∃ t, 0 < t ∧ t < v b ∧ t ≤ v b ∧ (M *ᵥ v) b < r * (v b - t) := by
      have h1 : Tendsto (fun t => r * (v b - t)) (𝓝[>] 0) (𝓝 (r * v b)) := by
        have h0 : Continuous fun t => r * (v b - t) := by fun_prop
        simpa using h0.continuousWithinAt.tendsto (s := Set.Ioi 0) (x := 0)
      obtain ⟨t, ht, ht', ht''⟩ := ((h1.eventually_const_lt hb).and
        ((eventually_nhdsWithin_of_forall fun x (hx : 0 < x) => hx).and
          (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (hv b))))).exists
      exact ⟨t, ht', ht'', ht''.le, ht⟩
    let δ : n → ℝ := fun j => if j = b ∨ j = τ b then t else 0
    have hδ : ∀ j, 0 ≤ δ j := fun j => by simp only [δ]; split_ifs <;> linarith
    let v' : n → ℝ := v - δ
    have hv' : ∀ j, 0 < v' j := fun j => by
      simp only [v', δ, Pi.sub_apply]
      split_ifs with hj
      · rcases hj with rfl | rfl
        · linarith
        · rw [hvτ]; linarith
      · linarith [hv j]
    have hv'τ : ∀ j, v' (τ j) = v' j := fun j => by
      have hj : (τ j = b ∨ τ j = τ b) ↔ (j = b ∨ j = τ b) := by
        rw [hττ.injective.eq_iff, hττ.eq_iff, or_comm]
      simp only [v', δ, Pi.sub_apply, hvτ, hj]
    have hMv' : ∀ j, (M *ᵥ v') j ≤ (M *ᵥ v) j := fun j =>
      mulVec_mono hM (fun k => by simp [v', hδ k]) j
    have hv'b : ∀ j, δ j ≠ 0 → (M *ᵥ v') j < r * v' j := fun j hj => by
      simp only [δ] at hj
      split_ifs at hj with hj'
      · refine (hMv' j).trans_lt ?_
        rcases hj' with rfl | rfl
        · simpa [v', δ] using htb.2
        · rw [hflip v hvτ]
          simpa [v', δ, hvτ] using htb.2
      · exact absurd rfl hj
    have hv'le : ∀ j, (M *ᵥ v') j ≤ r * v' j := fun j => by
      by_cases hj : δ j = 0
      · exact (hMv' j).trans ((hvle j).trans_eq (by simp [v', hj]))
      · exact (hv'b j hj).le
    have hstrict : (M *ᵥ v') a < r * v' a := by
      by_cases hj : δ a = 0
      · have h1 : M a b * δ b ≤ (M *ᵥ δ) a := mul_le_mulVec hM hδ a b
        have h2 : 0 < M a b * δ b :=
          mul_pos (lt_of_le_of_ne (hM a b) (Ne.symm hab)) (by simp [δ, ht0])
        simp only [v', mulVec_sub, Pi.sub_apply, hj, sub_zero, ha]
        linarith
      · exact hv'b a hj
    have hsub : (Finset.univ.filter fun j => (M *ᵥ v') j = r * v' j) ⊂
        Finset.univ.filter fun j => (M *ᵥ v) j = r * v j := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun j hj => ?_, fun he => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have hj0 : δ j = 0 := by
          by_contra hj0
          exact (hv'b j hj0).ne hj
        refine le_antisymm (hvle j) ?_
        calc r * v j = r * v' j := by simp [v', hj0]
          _ = (M *ᵥ v') j := hj.symm
          _ ≤ (M *ᵥ v) j := hMv' j
      · have : a ∈ Finset.univ.filter fun j => (M *ᵥ v') j = r * v' j := by rw [he]; simp [ha]
        simp [hstrict.ne] at this
    exact hstrict.ne (ih v' hv' hv'τ hv'le
      (Nat.le_of_lt_succ ((Finset.card_lt_card hsub).trans_le hcard)) a)

/-- The radius of an irreducible matrix has a positive `τ`-invariant eigenvector. -/
theorem IsIrreducibleUnder.exists_eigenvector (hM : ∀ i j, 0 ≤ M i j) {τ : n → n}
    (hττ : Function.Involutive τ) (hτ : ∀ i j, M (τ i) (τ j) = M i j)
    (h : M.IsIrreducibleUnder τ) :
    ∃ w, (∀ i, 0 < w i) ∧ (∀ i, w (τ i) = w i) ∧ M *ᵥ w = M.subInvariantRadius • w := by
  cases isEmpty_or_nonempty n
  · exact ⟨fun _ => 1, fun _ => one_pos, fun _ => rfl, funext fun i => isEmptyElim i⟩
  set r := M.subInvariantRadius with hr
  have hex : ∀ k : ℕ, ∃ w : n → ℝ, (∀ i, 0 < w i) ∧ (∀ i, w (τ i) = w i) ∧
      (∀ i, (M *ᵥ w) i ≤ (r + 1 / (k + 1)) * w i) ∧ ∑ i, w i = 1 := fun k => by
    obtain ⟨w, hw, hwτ, hwle⟩ := (subInvariant_of_lt (M := M) (r := r + 1 / (k + 1))
      (lt_add_of_pos_right r (by positivity))).exists_symmetric hττ hτ
    have hs : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
    refine ⟨(∑ i, w i)⁻¹ • w, fun i => by simpa using mul_pos (inv_pos.2 hs) (hw i),
      fun i => by simp [hwτ], fun i => ?_, ?_⟩
    · simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]
      refine (mul_le_mul_of_nonneg_left (hwle i) (inv_nonneg.2 hs.le)).trans_eq ?_
      ring
    · simp [← Finset.mul_sum, hs.ne']
  choose w hw hwτ hwle hwsum using hex
  have hmem : ∀ k, w k ∈ Set.univ.pi fun _ : n => Set.Icc (0 : ℝ) 1 := fun k i _ =>
    ⟨(hw k i).le, hwsum k ▸ Finset.single_le_sum (fun j _ => (hw k j).le) (Finset.mem_univ i)⟩
  obtain ⟨x, -, φ, hφ, hlim⟩ :=
    (isCompact_univ_pi fun _ : n => isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq hmem
  have hlim' : ∀ i, Tendsto (fun k => w (φ k) i) atTop (𝓝 (x i)) :=
    tendsto_pi_nhds.1 hlim
  have hx0 : ∀ i, 0 ≤ x i := fun i => ge_of_tendsto' (hlim' i) fun k => (hw _ i).le
  have hxτ : ∀ i, x (τ i) = x i := fun i =>
    tendsto_nhds_unique (hlim' (τ i)) ((hlim' i).congr fun k => (hwτ _ i).symm)
  have hxle : ∀ i, (M *ᵥ x) i ≤ r * x i := fun i => by
    have h1 : Tendsto (fun k => (M *ᵥ w (φ k)) i) atTop (𝓝 ((M *ᵥ x) i)) := by
      simp only [mulVec, dotProduct]
      exact tendsto_finsetSum _ fun j _ => (hlim' j).const_mul _
    have h2 : Tendsto (fun k => (r + 1 / ((φ k : ℝ) + 1)) * w (φ k) i) atTop
        (𝓝 (r * x i)) := by
      have h3 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
      simpa using (h3.const_add r).mul (hlim' i)
    exact le_of_tendsto_of_tendsto' h1 h2 fun k => hwle _ i
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 : Tendsto (fun k => ∑ i, w (φ k) i) atTop (𝓝 (∑ i, x i)) :=
      tendsto_finsetSum _ fun i _ => hlim' i
    simp [hwsum, hcon] at h1
  have hxpos : ∀ i, 0 < x i := fun i => lt_of_le_of_ne (hx0 i) fun hi => by
    refine hi₀ (h.forall_mem (A := {i | x i = 0}) hi.symm (fun j hj => ?_) (fun j hj k hk => ?_) i₀)
    · simpa [hxτ] using hj
    · have h1 : M j k * x k ≤ 0 := by
        calc M j k * x k ≤ (M *ᵥ x) j := mul_le_mulVec hM hx0 j k
          _ ≤ r * x j := hxle j
          _ = 0 := by rw [(show x j = 0 from hj), mul_zero]
      exact le_antisymm (nonpos_of_mul_nonpos_right h1 (lt_of_le_of_ne (hM j k) (Ne.symm hk)))
        (hx0 k)
  exact ⟨x, hxpos, hxτ, funext fun i => h.mulVec_eq hM hττ hτ hxpos hxτ hxle i⟩

/-- Strict monotonicity: a smaller matrix on some of the indices, which does not have all the
indices or all the entries, has a strictly smaller radius. -/
theorem IsIrreducibleUnder.subInvariantRadius_lt [Nonempty n] (hM : ∀ i j, 0 ≤ M i j)
    {τ : n → n} (hττ : Function.Involutive τ) (hτ : ∀ i j, M (τ i) (τ j) = M i j)
    (h : M.IsIrreducibleUnder τ) (hr : 0 < M.subInvariantRadius) {N : Matrix m m ℝ}
    (hN : ∀ a b, 0 ≤ N a b) {σ : m → m} (hσ : ∀ a b, N (σ a) (σ b) = N a b) {f : m → n}
    (hf : Function.Injective f) (hfσ : ∀ a, f (σ a) = τ (f a))
    (hle : ∀ a b, N a b ≤ M (f a) (f b))
    (hne : ¬ Function.Surjective f ∨ ∃ a b, N a b < M (f a) (f b)) :
    N.subInvariantRadius < M.subInvariantRadius := by
  classical
  set r := M.subInvariantRadius
  -- `P` is `N` on the range of `f` and zero elsewhere, and `Q` is the mean of `P` and `M`
  let P : Matrix n n ℝ := fun i j => if hij : (∃ a, f a = i) ∧ (∃ b, f b = j) then
    N hij.1.choose hij.2.choose else 0
  have hPf : ∀ a b, P (f a) (f b) = N a b := fun a b => by
    have hij : (∃ a', f a' = f a) ∧ (∃ b', f b' = f b) := ⟨⟨a, rfl⟩, b, rfl⟩
    simp only [P, dif_pos hij]
    rw [hf hij.1.choose_spec, hf hij.2.choose_spec]
  have hP0 : ∀ i j, ¬ ((∃ a, f a = i) ∧ ∃ b, f b = j) → P i j = 0 := fun i j hij => dif_neg hij
  have hPnn : ∀ i j, 0 ≤ P i j := fun i j => by
    simp only [P]; split_ifs with hij
    exacts [hN _ _, le_rfl]
  have hPle : ∀ i j, P i j ≤ M i j := fun i j => by
    by_cases hij : (∃ a, f a = i) ∧ ∃ b, f b = j
    · obtain ⟨⟨a, rfl⟩, b, rfl⟩ := hij
      rw [hPf]; exact hle a b
    · rw [hP0 i j hij]; exact hM i j
  have hrange : ∀ i, (∃ a, f a = τ i) ↔ ∃ a, f a = i := fun i =>
    ⟨fun ⟨a, ha⟩ => ⟨σ a, by rw [hfσ, ha, hττ i]⟩, fun ⟨a, ha⟩ => ⟨σ a, by rw [hfσ, ha]⟩⟩
  have hPτ : ∀ i j, P (τ i) (τ j) = P i j := fun i j => by
    by_cases hij : (∃ a, f a = i) ∧ ∃ b, f b = j
    · obtain ⟨⟨a, rfl⟩, b, rfl⟩ := hij
      rw [← hfσ, ← hfσ, hPf, hPf, hσ]
    · rw [hP0 i j hij, hP0]
      rwa [hrange, hrange]
  obtain ⟨i₀, j₀, hij₀⟩ : ∃ i j, P i j < M i j := by
    rcases hne with hsurj | ⟨a, b, hab⟩
    · obtain ⟨x, hx⟩ := not_forall.1 hsurj
      by_contra hcon
      push Not at hcon
      -- the range would be carried into itself by the transpose, or `M` vanishes
      have hcol : ∀ i, M i x = 0 := fun i => le_antisymm
        ((hcon i x).trans_eq (hP0 i x fun hh => hx hh.2)) (hM i x)
      have hcol' : ∀ i, M i (τ x) = 0 := fun i => by rw [← hττ i, hτ, hcol]
      have hA := (h.transpose hττ).forall_mem (A := {x, τ x}) (Set.mem_insert x _)
        (by rintro i (rfl | rfl) <;> simp [hττ _])
        (by
          rintro i (rfl | rfl) j hj
          · exact absurd (hcol j) hj
          · exact absurd (hcol' j) hj)
      have hzero : ∀ i j, M i j = 0 := fun i j => by
        rcases hA j with rfl | rfl
        exacts [hcol i, hcol' i]
      have hs : M.SubInvariant 0 :=
        ⟨fun _ => 1, fun _ => one_pos, fun i => by simp [mulVec, dotProduct, hzero]⟩
      exact absurd (subInvariantRadius_le hM hs) (not_le.2 hr)
    · exact ⟨f a, f b, by rwa [hPf]⟩
  let Q : Matrix n n ℝ := fun i j => (P i j + M i j) / 2
  have hQnn : ∀ i j, 0 ≤ Q i j := fun i j => by
    have := hPnn i j; have := hM i j; simp only [Q]; linarith
  have hQle : ∀ i j, Q i j ≤ M i j := fun i j => by
    have := hPle i j; simp only [Q]; linarith
  have hQτ : ∀ i j, Q (τ i) (τ j) = Q i j := fun i j => by simp [Q, hPτ, hτ]
  have hQirr : Q.IsIrreducibleUnder τ := fun A hne' hτA hA =>
    h A hne' hτA fun i hi j hj => hA i hi j fun hQ => hj (by
      have := hPnn i j; have := hM i j; simp only [Q] at hQ; linarith)
  have hNQ : N.subInvariantRadius ≤ Q.subInvariantRadius :=
    subInvariantRadius_mono hN hQnn hf fun a b => by
      have := hle a b; have := hPf a b; simp only [Q]; linarith
  refine hNQ.trans_lt (lt_of_le_of_ne
    (subInvariantRadius_mono hQnn hM Function.injective_id hQle) fun heq => ?_)
  obtain ⟨w, hw, hwτ, hMw⟩ := h.exists_eigenvector hM hττ hτ
  have hle' : ∀ i, (Q *ᵥ w) i ≤ Q.subInvariantRadius * w i := fun i => by
    rw [heq]
    exact (mulVec_le_mulVec hQle (fun j => (hw j).le) i).trans_eq (congrFun hMw i)
  refine absurd (hQirr.mulVec_eq hQnn hττ hQτ hw hwτ hle' i₀) (ne_of_lt ?_)
  rw [heq, ← smul_eq_mul, ← Pi.smul_apply r w, ← hMw]
  refine Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_right (hQle i₀ j) (hw j).le)
    ⟨j₀, Finset.mem_univ _, mul_lt_mul_of_pos_right ?_ (hw j₀)⟩
  simp only [Q]; linarith

/-- A block triangular matrix: from vectors for the two diagonal blocks one for any larger
factor. -/
theorem SubInvariant.of_blocks {A : Set n} [DecidablePred (· ∈ A)]
    (hA : ∀ i ∈ A, ∀ j, M i j ≠ 0 → j ∈ A) {r r' : ℝ} (hr : r < r')
    (h₁ : ∃ w : n → ℝ, (∀ i ∈ A, 0 < w i) ∧
      ∀ i ∈ A, (∑ j, if j ∈ A then M i j * w j else 0) ≤ r * w i)
    (h₂ : ∃ w : n → ℝ, (∀ i ∉ A, 0 < w i) ∧
      ∀ i ∉ A, (∑ j, if j ∈ A then 0 else M i j * w j) ≤ r * w i) :
    M.SubInvariant r' := by
  obtain ⟨u, hu, h₁⟩ := h₁
  obtain ⟨v, hv, h₂⟩ := h₂
  -- stretch the second vector until the entries leading into `A` are negligible
  have hev : ∀ᶠ t : ℝ in atTop, ∀ i, i ∉ A →
      (∑ j, if j ∈ A then M i j * u j else 0) ≤ t * ((r' - r) * v i) := by
    rw [eventually_all]
    intro i
    by_cases hi : i ∈ A
    · exact Eventually.of_forall fun t h => absurd hi h
    · exact ((tendsto_id.atTop_mul_const (mul_pos (sub_pos.2 hr) (hv i hi))).eventually
        (eventually_ge_atTop _)).mono fun t ht _ => ht
  obtain ⟨t, ht, ht0⟩ := (hev.and (eventually_gt_atTop 0)).exists
  refine ⟨fun i => if i ∈ A then u i else t * v i, fun i => ?_, fun i => ?_⟩
  · dsimp only
    split_ifs with hi
    exacts [hu i hi, mul_pos ht0 (hv i hi)]
  · by_cases hi : i ∈ A
    · simp only [if_pos hi]
      refine le_trans ?_ ((h₁ i hi).trans (mul_le_mul_of_nonneg_right hr.le (hu i hi).le))
      refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
      by_cases hj : j ∈ A
      · simp [hj]
      · simp [hj, not_not.1 (mt (hA i hi j) hj)]
    · simp only [if_neg hi]
      calc (M *ᵥ fun i => if i ∈ A then u i else t * v i) i
          = (∑ j, if j ∈ A then M i j * u j else 0) +
              t * ∑ j, if j ∈ A then 0 else M i j * v j := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : j ∈ A <;> simp [hj, mul_left_comm]
        _ ≤ t * ((r' - r) * v i) + t * (r * v i) :=
            add_le_add (ht i hi) (mul_le_mul_of_nonneg_left (h₂ i hi) ht0.le)
        _ = r' * (t * v i) := by ring

/-- The radius of a block triangular matrix is that of one of its diagonal blocks. -/
theorem subInvariantRadius_eq_max (hM : ∀ i j, 0 ≤ M i j) {A : Set n} [DecidablePred (· ∈ A)]
    (hA : ∀ i ∈ A, ∀ j, M i j ≠ 0 → j ∈ A) :
    M.subInvariantRadius = max (M.submatrix (Subtype.val : A → n) Subtype.val).subInvariantRadius
      (M.submatrix (Subtype.val : ↥Aᶜ → n) Subtype.val).subInvariantRadius := by
  refine le_antisymm ?_ (max_le
    (subInvariantRadius_mono (fun _ _ => hM _ _) hM Subtype.val_injective fun _ _ => le_rfl)
    (subInvariantRadius_mono (fun _ _ => hM _ _) hM Subtype.val_injective fun _ _ => le_rfl))
  cases isEmpty_or_nonempty n
  · rw [subInvariantRadius_eq_zero M]
    exact le_max_of_le_left (subInvariantRadius_nonneg fun _ _ => hM _ _)
  refine le_of_forall_gt_imp_ge_of_dense fun r' hr' => ?_
  obtain ⟨r, hr, hrr'⟩ := exists_between hr'
  obtain ⟨u, hu, h₁⟩ := subInvariant_of_lt ((le_max_left _ _).trans_lt hr)
  obtain ⟨v, hv, h₂⟩ := subInvariant_of_lt ((le_max_right _ _).trans_lt hr)
  refine subInvariantRadius_le hM (SubInvariant.of_blocks hA hrr'
    ⟨fun i => if hi : i ∈ A then u ⟨i, hi⟩ else 0, fun i hi => by simp [hi, hu],
      fun i hi => ?_⟩
    ⟨fun i => if hi : i ∈ A then 0 else v ⟨i, hi⟩, fun i hi => by simp [hi, hv],
      fun i hi => ?_⟩)
  · simp only [dif_pos hi]
    refine le_of_eq_of_le ?_ (h₁ ⟨i, hi⟩)
    rw [← Finset.sum_filter, Finset.sum_subtype (p := (· ∈ A)) _ (by simp)]
    exact Finset.sum_congr rfl fun j _ => by simp [j.2]
  · simp only [dif_neg hi]
    refine le_of_eq_of_le ?_ (h₂ ⟨i, hi⟩)
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add,
      Finset.sum_subtype (p := (· ∈ Aᶜ)) _ (by simp)]
    exact Finset.sum_congr rfl fun j _ => by simp [show j.1 ∉ A from j.2]

/-- In an irreducible natural matrix the entries are bounded by a power of any factor of
sub-invariance. -/
theorem natCast_le_of_isIrreducibleUnder {M : Matrix n n ℕ}
    (h : (M.map ((↑) : ℕ → ℝ)).IsIrreducibleUnder id) {r R : ℝ}
    (hsub : (M.map ((↑) : ℕ → ℝ)).SubInvariant r) (hrR : r ≤ R) (hR : 1 ≤ R) (i j : n) :
    (M i j : ℝ) ≤ R ^ (Fintype.card n + 1) := by
  classical
  obtain ⟨w, hw, hwle⟩ := SubInvariant.mono hsub hrR
  have hnn : ∀ a b, 0 ≤ (M.map ((↑) : ℕ → ℝ)) a b := fun a b => Nat.cast_nonneg _
  have hstep : ∀ a b, M a b ≠ 0 → w b ≤ R * w a := fun a b hab =>
    calc w b = 1 * w b := (one_mul _).symm
      _ ≤ (M a b : ℝ) * w b := mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hab) (hw b).le
      _ ≤ R * w a := (mul_le_mulVec hnn (fun c => (hw c).le) a b).trans (hwle a)
  let B : ℕ → Finset n := fun k => Finset.univ.filter fun a => w i ≤ R ^ k * w a
  have hi : ∀ k, i ∈ B k := fun k => by
    simpa [B] using le_mul_of_one_le_left (hw i).le (one_le_pow₀ hR)
  have hB : ∀ k, k < (B k).card ∨ B k = Finset.univ := by
    intro k
    induction k with
    | zero => exact .inl (Finset.card_pos.2 ⟨i, hi 0⟩)
    | succ k ih =>
      have hmono : B k ⊆ B (k + 1) := fun a ha => by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact ha.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hR (Nat.le_succ k)) (hw a).le)
      rcases ih with hlt | huniv
      · by_contra hcon
        push Not at hcon
        have heq : B k = B (k + 1) := Finset.eq_of_subset_of_card_le hmono (by omega)
        obtain ⟨b, hb⟩ : ∃ b, b ∉ B (k + 1) := by
          by_contra hh
          push Not at hh
          exact hcon.2 (Finset.eq_univ_of_forall hh)
        refine h.forall_mem (A := {a | a ∉ B (k + 1)}) hb (fun a ha => ha)
          (fun a ha c hac hc => ha ?_) i (hi _)
        have hac' : M a c ≠ 0 := fun h0 => hac (by simp [h0])
        rw [← heq] at hc
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        rw [pow_succ, mul_assoc]
        exact hc.trans (mul_le_mul_of_nonneg_left (hstep a c hac') (by positivity))
      · exact .inr (Finset.eq_univ_of_forall fun a => hmono (by simp [huniv]))
  have hall : B (Fintype.card n) = Finset.univ :=
    (hB _).resolve_left (not_lt.2 (Finset.card_le_univ _))
  have hji : w i ≤ R ^ Fintype.card n * w j := by
    have : j ∈ B (Fintype.card n) := by simp [hall]
    simpa [B] using this
  refine le_of_mul_le_mul_right ?_ (hw j)
  calc (M i j : ℝ) * w j ≤ R * w i :=
        (mul_le_mulVec hnn (fun c => (hw c).le) i j).trans (hwle i)
    _ ≤ R * (R ^ Fintype.card n * w j) := mul_le_mul_of_nonneg_left hji (by linarith)
    _ = R ^ (Fintype.card n + 1) * w j := by ring

theorem mem_natRadius_of_ne_univ {K : ℕ} {Λ : ℝ} (M : Matrix (Fin (K + 1)) (Fin (K + 1)) ℕ)
    {B : Set (Fin (K + 1))} [Fintype B] (hB : B ≠ Set.univ)
    (hle : ((M.map ((↑) : ℕ → ℝ)).submatrix (Subtype.val : B → _)
      Subtype.val).subInvariantRadius ≤ Λ) :
    ((M.map ((↑) : ℕ → ℝ)).submatrix (Subtype.val : B → _) Subtype.val).subInvariantRadius ∈
      {r : ℝ | r ≤ Λ ∧ ∃ k ≤ K, ∃ M : Matrix (Fin k) (Fin k) ℕ,
        (M.map ((↑) : ℕ → ℝ)).subInvariantRadius = r} := by
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem B).1 hB
  let e : Fin (Fintype.card B) ≃ B := (Fintype.equivFin B).symm
  refine ⟨hle, Fintype.card B, Nat.lt_succ_iff.1 ?_,
    M.submatrix (fun a => (e a).1) (fun a => (e a).1), ?_⟩
  · calc Fintype.card B < Fintype.card (Fin (K + 1)) := Fintype.card_subtype_lt hx
      _ = K + 1 := Fintype.card_fin _
  · rw [← subInvariantRadius_submatrix_equiv e ((M.map ((↑) : ℕ → ℝ)).submatrix Subtype.val
      Subtype.val)]
    exact congrArg subInvariantRadius (Matrix.ext fun _ _ => rfl)

/-- Natural matrices of bounded size have only finitely many radii below a given bound. -/
theorem finite_natRadius (K : ℕ) (Λ : ℝ) :
    {r : ℝ | r ≤ Λ ∧ ∃ k ≤ K, ∃ M : Matrix (Fin k) (Fin k) ℕ,
      (M.map ((↑) : ℕ → ℝ)).subInvariantRadius = r}.Finite := by
  classical
  induction K with
  | zero =>
    refine (Set.finite_singleton (0 : ℝ)).subset ?_
    rintro r ⟨-, k, hk, M, rfl⟩
    obtain rfl : k = 0 := Nat.le_zero.1 hk
    exact subInvariantRadius_eq_zero _
  | succ K ih =>
    let E : Set (Matrix (Fin (K + 1)) (Fin (K + 1)) ℕ) :=
      {M | ∀ i j, M i j ≤ ⌊(max Λ 0 + 1) ^ (K + 2)⌋₊}
    have hE : E.Finite := (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ =>
      Set.finite_Iic ⌊(max Λ 0 + 1) ^ (K + 2)⌋₊).subset fun M hM i j => hM i j
    refine (ih.union (hE.image fun M => (M.map ((↑) : ℕ → ℝ)).subInvariantRadius)).subset ?_
    rintro r ⟨hr, k, hk, M, rfl⟩
    rcases Nat.lt_or_eq_of_le hk with hk | rfl
    · exact .inl ⟨hr, k, Nat.lt_succ_iff.1 hk, M, rfl⟩
    have hnn : ∀ a b, 0 ≤ (M.map ((↑) : ℕ → ℝ)) a b := fun a b => Nat.cast_nonneg _
    by_cases hirr : (M.map ((↑) : ℕ → ℝ)).IsIrreducibleUnder id
    · refine .inr ⟨M, fun i j => Nat.le_floor ?_, rfl⟩
      have hsub : (M.map ((↑) : ℕ → ℝ)).SubInvariant (max Λ 0 + 1) :=
        subInvariant_of_lt (by linarith [le_max_left Λ 0])
      simpa using natCast_le_of_isIrreducibleUnder hirr hsub le_rfl
        (by linarith [le_max_right Λ 0]) i j
    · simp only [IsIrreducibleUnder, id_eq, not_forall] at hirr
      obtain ⟨A, hne, -, hA, huniv⟩ := hirr
      have hmax := subInvariantRadius_eq_max hnn hA
      refine .inl ?_
      rw [hmax] at hr ⊢
      rcases le_total ((M.map ((↑) : ℕ → ℝ)).submatrix (Subtype.val : A → _)
          Subtype.val).subInvariantRadius
        ((M.map ((↑) : ℕ → ℝ)).submatrix (Subtype.val : ↥Aᶜ → _)
          Subtype.val).subInvariantRadius with hle | hle
      · rw [max_eq_right hle] at hr ⊢
        exact mem_natRadius_of_ne_univ M (fun h => hne.ne_empty (Set.compl_univ_iff.1 h)) hr
      · rw [max_eq_left hle] at hr ⊢
        exact mem_natRadius_of_ne_univ M huniv hr

end Matrix
