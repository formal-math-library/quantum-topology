import Canon.Lemmas.LambdaLattice.CommutingSquaresModulus
import Canon.Lemmas.Links2.LambdaLattice.IterateTwoShift
import Canon.LambdaLattice.PrincipalGraph
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The dimensions of the representations in a standard λ-lattice of commuting squares

Let `L` be a λ-lattice of commuting squares of modulus `d`, without a trace. The horizontal
expectation of `A 0 (n + k)` onto `A 0 n` satisfies the Pimsner–Popa inequality with constant
`d ^ (- 2 k)`. When `L` is standard, `A 0 n` commutes with its own copy in `A (2 n) (3 n)` under
the iterated 2-shift, and the inequality, applied to a maximally entangled vector of the two
copies, bounds the dimension of the irreducible representations of `A 0 n` by `d ^ n`.

## Main results

* `Published5.LatticeGraph.multiEr_sub_smul_mem_cone`: the Pimsner–Popa inequality.
* `Published5.LatticeGraph.finrank_map_mulRight_le`: for a minimal projection `q` of `A 0 n` the
  left ideal `A 0 n * q` has dimension at most `d ^ n`.
-/

open Module LambdaLattice

namespace Published5.LatticeGraph

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  (L : CommutingSquareLattice 𝔄)

/-! ### The Pimsner–Popa inequality -/

/-- The **Pimsner–Popa inequality** for one step: the horizontal expectation of `star y * y`
exceeds `d⁻²` times `star y * y` by an element of the form `star w * w`. -/
theorem exists_er_eq_smul_add {i j : ℕ} (hij : i ≤ j) {y : 𝔄} (hy : y ∈ L.alg i (j + 1)) :
    ∃ w ∈ L.alg i (j + 1),
      L.er i j (star y * y) = ((L.modulus : ℂ)⁻¹ ^ 2) • (star y * y) + star w * w := by
  set c : ℂ := (L.modulus : ℂ)⁻¹ ^ 2 with hc
  have hc0 : c ≠ 0 := L.inv_modulus_sq_ne_zero
  have hcs : star c = c := by
    rw [hc, star_pow, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hd : (L.modulus : ℂ) ^ 2 * c = 1 := by
    rw [hc, ← mul_pow, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 L.modulus_pos.ne'), one_pow]
  have he : L.e (j + 1) ∈ L.alg i (j + 1 + 1) := L.e_mem_alg (by omega) le_rfl
  have hes := (L.e_isStarProjection (j + 1) (by omega)).isSelfAdjoint.star_eq
  have hy' : y ∈ L.alg i (j + 1 + 1) := L.alg_le_succ _ _ hy
  have hyy : star y * y ∈ L.alg i (j + 1) := mul_mem (star_mem hy) hy
  have hE : L.er i j (star y * y) ∈ L.alg i (j + 1) := L.alg_le_succ _ _ (L.er_mem _ _ _)
  have hv : y * L.e (j + 1) - c • y ∈ L.alg i (j + 1 + 1) :=
    sub_mem (mul_mem hy' he) ((L.alg _ _).smul_mem hy' c)
  obtain ⟨w, hw, h⟩ := L.exists_er_star_mul_self hv
  have h1 : star (y * L.e (j + 1) - c • y) * (y * L.e (j + 1) - c • y) =
      L.er i j (star y * y) * L.e (j + 1) - c • (L.e (j + 1) * (star y * y))
        - (c • ((star y * y) * L.e (j + 1)) - (c * c) • (star y * y)) := by
    rw [← L.e_mul_mul_e_eq hij hyy, star_sub, star_mul, star_smul, hes, hcs, sub_mul, mul_sub,
      mul_sub, mul_smul_comm, smul_mul_assoc, smul_mul_smul_comm]
    simp only [mul_assoc]
  have h2 : L.er i (j + 1) (star (y * L.e (j + 1) - c • y) * (y * L.e (j + 1) - c • y)) =
      c • L.er i j (star y * y) - (c * c) • (star y * y) := by
    rw [h1, L.er_sub, L.er_sub, L.er_sub, L.er_smul, L.er_smul, L.er_smul, L.er_mul_left hE he,
      L.er_mul_right he hyy, L.er_mul_left hyy he, L.er_e (by omega), L.er_of_mem hyy, ← hc]
    · simp only [mul_smul_comm, smul_mul_assoc, one_mul, mul_one, smul_smul]
      abel
    all_goals
      first
        | exact L.alg_le_succ _ _ hyy
        | exact mul_mem (L.alg_le_succ _ _ hE) he
        | exact mul_mem (L.alg_le_succ _ _ hyy) he
        | exact mul_mem he (L.alg_le_succ _ _ hyy)
        | exact (L.alg _ _).smul_mem (L.alg_le_succ _ _ hyy) _
        | exact (L.alg _ _).smul_mem (mul_mem he (L.alg_le_succ _ _ hyy)) _
        | exact (L.alg _ _).smul_mem (mul_mem (L.alg_le_succ _ _ hyy) he) _
        | exact sub_mem (mul_mem (L.alg_le_succ _ _ hE) he)
            ((L.alg _ _).smul_mem (mul_mem he (L.alg_le_succ _ _ hyy)) _)
        | exact sub_mem ((L.alg _ _).smul_mem (mul_mem (L.alg_le_succ _ _ hyy) he) _)
            ((L.alg _ _).smul_mem (L.alg_le_succ _ _ hyy) _)
  refine ⟨(L.modulus : ℂ) • w, (L.alg _ _).smul_mem hw _, ?_⟩
  have h3 : c • L.er i j (star y * y) = (c * c) • (star y * y) + star w * w := by
    rw [← h, h2]
    abel
  have h4 := congrArg (fun x => ((L.modulus : ℂ) ^ 2) • x) h3
  simp only [smul_add, smul_smul] at h4
  rw [hd, one_smul, ← mul_assoc, hd, one_mul] at h4
  rw [h4, star_smul, smul_mul_smul_comm, Complex.star_def, Complex.conj_ofReal, ← pow_two]

/-- The horizontal expectation of `A 0 (n + k)` onto `A 0 n`, in `k` steps. -/
noncomputable def multiEr (n : ℕ) : ℕ → 𝔄 → 𝔄
  | 0, x => x
  | k + 1, x => multiEr n k (L.er 0 (n + k) x)

/-- The expectation onto `A 0 n` is additive. -/
theorem multiEr_add (n k : ℕ) {x y : 𝔄} (hx : x ∈ L.alg 0 (n + k)) (hy : y ∈ L.alg 0 (n + k)) :
    multiEr L n k (x + y) = multiEr L n k x + multiEr L n k y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    have h := L.er_add (i := 0) (j := n + k) hx hy
    show multiEr L n k (L.er 0 (n + k) (x + y)) = _
    rw [h, ih (L.er_mem _ _ _) (L.er_mem _ _ _)]
    rfl

/-- The expectation onto `A 0 n` is additive, for finite sums. -/
theorem multiEr_sum (n k : ℕ) {ι : Type*} (s : Finset ι) {f : ι → 𝔄}
    (hf : ∀ i ∈ s, f i ∈ L.alg 0 (n + k)) :
    multiEr L n k (∑ i ∈ s, f i) = ∑ i ∈ s, multiEr L n k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have h := multiEr_add L n k (zero_mem (L.alg 0 (n + k))) (zero_mem _)
    rw [add_zero] at h
    simpa using h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      multiEr_add L n k (hf a (Finset.mem_insert_self a s))
        (sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- The expectation onto `A 0 n` is a map of left modules over `A 0 n`. -/
theorem multiEr_mul_left (n k : ℕ) {a x : 𝔄} (ha : a ∈ L.alg 0 n) (hx : x ∈ L.alg 0 (n + k)) :
    multiEr L n k (a * x) = a * multiEr L n k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have h := L.er_mul_left (i := 0) (j := n + k)
      (L.alg_mono _ _ _ _ le_rfl (Nat.le_add_right n k) ha) hx
    show multiEr L n k (L.er 0 (n + k) (a * x)) = _
    rw [h, ih (L.er_mem _ _ _)]
    rfl

/-- The expectation onto `A 0 n` carries `A n (n + k)` to the scalars. -/
theorem exists_multiEr_eq_smul_one (n k : ℕ) {x : 𝔄} (hx : x ∈ L.alg n (n + k)) :
    ∃ c : ℂ, multiEr L n k x = c • 1 := by
  induction k generalizing x with
  | zero =>
    rw [L.alg_eq_bot n (n + 0) le_rfl, StarSubalgebra.mem_bot] at hx
    obtain ⟨c, rfl⟩ := hx
    exact ⟨c, Algebra.algebraMap_eq_smul_one c⟩
  | succ k ih =>
    refine ih ?_
    rw [L.er_eq_er (Nat.zero_le n) (Nat.le_add_right n k) hx]
    exact L.er_mem _ _ _

/-- The expectation onto `A 0 n` is unital. -/
theorem multiEr_one (n k : ℕ) : multiEr L n k 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show multiEr L n k (L.er 0 (n + k) 1) = 1
    rw [L.er_of_mem (one_mem _), ih]

/-- The sums of elements `star y * y` with `y` in `A 0 n`. -/
def cone (n : ℕ) : AddSubmonoid 𝔄 :=
  AddSubmonoid.closure {x | ∃ y ∈ L.alg 0 n, x = star y * y}

/-- `star y * y` lies in the cone. -/
theorem star_mul_self_mem_cone {n : ℕ} {y : 𝔄} (hy : y ∈ L.alg 0 n) : star y * y ∈ cone L n :=
  AddSubmonoid.subset_closure ⟨y, hy, rfl⟩

/-- The cones increase. -/
theorem cone_mono {m n : ℕ} (h : m ≤ n) : cone L m ≤ cone L n :=
  AddSubmonoid.closure_mono fun _ ⟨y, hy, hxy⟩ => ⟨y, L.alg_mono _ _ _ _ le_rfl h hy, hxy⟩

/-- The cone is closed under conjugation. -/
theorem star_mul_mul_mem_cone {n : ℕ} {x v : 𝔄} (hx : x ∈ cone L n) (hv : v ∈ L.alg 0 n) :
    star v * x * v ∈ cone L n := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    have h : star v * (star y * y) * v = star (y * v) * (y * v) := by
      rw [star_mul]
      simp only [mul_assoc]
    rw [h]
    exact star_mul_self_mem_cone L (mul_mem hy hv)
  | zero =>
    rw [mul_zero, zero_mul]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul]
    exact add_mem hx hy

/-- `λ ^ k = d ^ (- 2 k)` is the square of a real number. -/
theorem inv_modulus_sq_pow_eq (k : ℕ) :
    ((L.modulus : ℂ)⁻¹ ^ 2) ^ k = ((L.modulus⁻¹ ^ k : ℝ) : ℂ) * ((L.modulus⁻¹ ^ k : ℝ) : ℂ) := by
  push_cast
  ring

/-- The cone is closed under multiplication by `λ ^ k`. -/
theorem smul_star_mul_self_mem_cone (k : ℕ) {n : ℕ} {y : 𝔄} (hy : y ∈ L.alg 0 n) :
    (((L.modulus : ℂ)⁻¹ ^ 2) ^ k) • (star y * y) ∈ cone L n := by
  have h : (((L.modulus : ℂ)⁻¹ ^ 2) ^ k) • (star y * y) =
      star (((L.modulus⁻¹ ^ k : ℝ) : ℂ) • y) * (((L.modulus⁻¹ ^ k : ℝ) : ℂ) • y) := by
    rw [star_smul, smul_mul_smul_comm, Complex.star_def, Complex.conj_ofReal,
      inv_modulus_sq_pow_eq]
  rw [h]
  exact star_mul_self_mem_cone L ((L.alg 0 n).smul_mem hy _)

/-- The **Pimsner–Popa inequality** for the expectation of `A 0 (n + k)` onto `A 0 n`: it is at
least `d ^ (- 2 k)` times the identity on the elements `star y * y`. -/
theorem multiEr_sub_smul_mem_cone (n k : ℕ) {y : 𝔄} (hy : y ∈ L.alg 0 (n + k)) :
    multiEr L n k (star y * y) - (((L.modulus : ℂ)⁻¹ ^ 2) ^ k) • (star y * y) ∈
      cone L (n + k) := by
  induction k generalizing y with
  | zero =>
    rw [pow_zero, one_smul]
    show star y * y - star y * y ∈ _
    rw [sub_self]
    exact zero_mem _
  | succ k ih =>
    obtain ⟨y', hy', h'⟩ := L.exists_er_star_mul_self (i := 0) (j := n + k) hy
    obtain ⟨w, hw, hw'⟩ := exists_er_eq_smul_add L (Nat.zero_le (n + k)) hy
    have h1 : multiEr L n (k + 1) (star y * y) - (((L.modulus : ℂ)⁻¹ ^ 2) ^ (k + 1)) •
        (star y * y) = (multiEr L n k (star y' * y') - (((L.modulus : ℂ)⁻¹ ^ 2) ^ k) •
          (star y' * y')) + (((L.modulus : ℂ)⁻¹ ^ 2) ^ k) • (star w * w) := by
      have h2 : star y' * y' = ((L.modulus : ℂ)⁻¹ ^ 2) • (star y * y) + star w * w := by
        rw [← h', hw']
      show multiEr L n k (L.er 0 (n + k) (star y * y)) - _ = _
      rw [h', sub_add_eq_add_sub, add_sub_assoc, sub_eq_add_neg, sub_eq_add_neg]
      congr 1
      rw [h2, smul_add, smul_smul, ← pow_succ]
      abel
    rw [h1]
    exact add_mem (cone_mono L (Nat.le_succ _) (ih hy')) (smul_star_mul_self_mem_cone L k hw)

/-! ### Positive functionals -/

/-- The horizontal expectations of `A 0 n` onto the scalars `A 0 0` give a positive faithful
functional on `A 0 n`. -/
theorem exists_functional (n : ℕ) :
    ∃ φ : 𝔄 →ₗ[ℂ] ℂ, ∀ x ∈ L.alg 0 n, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ φ (star x * x) = r := by
  induction n with
  | zero =>
    have := L.nontrivial
    obtain ⟨f, hf⟩ : ∃ f : Module.Dual ℂ 𝔄, f 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff ℂ (1 : 𝔄)).1 h)
    refine ⟨(f 1)⁻¹ • f, fun x hx hx0 => ?_⟩
    rw [L.alg_eq_bot 0 0 le_rfl, StarSubalgebra.mem_bot] at hx
    obtain ⟨c, rfl⟩ := hx
    have hc : c ≠ 0 := fun h => hx0 (by rw [h, map_zero])
    refine ⟨Complex.normSq c, Complex.normSq_pos.2 hc, ?_⟩
    rw [← algebraMap_star_comm, ← map_mul, Algebra.algebraMap_eq_smul_one, map_smul,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hf, mul_one,
      Complex.star_def, Complex.normSq_eq_conj_mul_self]
  | succ n ih =>
    obtain ⟨φ, hφ⟩ := ih
    obtain ⟨ψ, hψ⟩ := ((φ.comp (L.alg 0 n).toSubalgebra.toSubmodule.subtype).comp
      (L.condR 0 n)).exists_extend (p := (L.alg 0 (n + 1)).toSubalgebra.toSubmodule)
    refine ⟨ψ, fun x hx hx0 => ?_⟩
    obtain ⟨y, hy⟩ := L.condR_nonneg 0 n ⟨x, hx⟩
    have hy0 : (y : 𝔄) ≠ 0 := fun h => hx0 (congrArg Subtype.val (L.condR_faithful 0 n ⟨x, hx⟩
      (by rw [hy, Subtype.ext (a1 := y) (a2 := 0) h, mul_zero])))
    obtain ⟨r, hr, hr'⟩ := hφ y y.2 hy0
    refine ⟨r, hr, ?_⟩
    have hxx : star x * x ∈ L.alg 0 (n + 1) := mul_mem (star_mem hx) hx
    have h1 := LinearMap.congr_fun hψ ⟨star x * x, hxx⟩
    refine h1.trans ?_
    rw [← hr']
    show φ (L.condR 0 n (star (⟨x, hx⟩ : L.alg 0 (n + 1)) * ⟨x, hx⟩) : 𝔄) = _
    rw [hy]
    rfl

/-- For a minimal projection `q` of a finite-dimensional star-subalgebra `B` with a positive
faithful functional, the space `B * q` has a basis `a` with `star (a i) * a j = δ i j • q`. -/
theorem exists_orthonormal (B : StarSubalgebra ℂ 𝔄) [FiniteDimensional ℂ B] (φ : 𝔄 →ₗ[ℂ] ℂ)
    (hφ : ∀ x ∈ B, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ φ (star x * x) = r) {q : 𝔄}
    (hq : IsMinimalProjection B q) :
    ∃ a : Fin (finrank ℂ (B.toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ q))) → 𝔄,
      (∀ i, a i ∈ B) ∧ (∀ i, a i * q = a i) ∧ LinearIndependent ℂ a ∧
        ∀ i j, star (a i) * a j = if i = j then q else 0 := by
  obtain ⟨hqB, hqq, hq0, hmin⟩ := hq
  set W := B.toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ q) with hW
  have hfin : FiniteDimensional ℂ W := Module.Finite.map _ _
  have hWB : ∀ x ∈ W, x ∈ B ∧ x * q = x := by
    rintro _ ⟨y, hy, rfl⟩
    have hy' : y ∈ B := hy
    refine ⟨mul_mem hy' hqB, ?_⟩
    show y * q * q = y * q
    rw [mul_assoc, hqq.isIdempotentElem.eq]
  obtain ⟨s, hs, hs'⟩ := hφ q hqB hq0
  rw [hqq.isSelfAdjoint.star_eq, hqq.isIdempotentElem.eq] at hs'
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have hscal : ∀ x ∈ W, ∀ y ∈ W, star x * y = ((s : ℂ)⁻¹ * φ (star x * y)) • q := by
    intro x hx y hy
    obtain ⟨hxB, hxq⟩ := hWB x hx
    obtain ⟨hyB, hyq⟩ := hWB y hy
    obtain ⟨c, hc⟩ := hmin (star x * y) (mul_mem (star_mem hxB) hyB)
    have h1 : star x * y = c • q := by
      rw [← hc]
      conv_lhs => rw [← hxq, ← hyq, star_mul, hqq.isSelfAdjoint.star_eq]
      simp only [mul_assoc]
    rw [h1, map_smul, hs', smul_eq_mul, mul_comm c, ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
  have hconj : ∀ x ∈ W, ∀ y ∈ W, (starRingEnd ℂ) ((s : ℂ)⁻¹ * φ (star y * x)) =
      (s : ℂ)⁻¹ * φ (star x * y) := by
    intro x hx y hy
    have h1 := congrArg star (hscal y hy x hx)
    rw [star_mul, star_star, star_smul, hqq.isSelfAdjoint.star_eq, hscal x hx y hy] at h1
    have h2 := sub_eq_zero.2 h1
    rw [← sub_smul] at h2
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact (sub_eq_zero.1 h3).symm
    · exact absurd h3 hq0
  let core : InnerProductSpace.Core ℂ W :=
    { inner := fun x y => (s : ℂ)⁻¹ * φ (star (x : 𝔄) * y)
      conj_inner_symm := fun x y => hconj x x.2 y y.2
      re_inner_nonneg := fun x => by
        by_cases hx : (x : 𝔄) = 0
        · rw [hx, mul_zero, map_zero, mul_zero, map_zero]
        · obtain ⟨r, hr, hr'⟩ := hφ x (hWB x x.2).1 hx
          rw [hr', ← Complex.ofReal_inv, ← Complex.ofReal_mul]
          exact mul_nonneg (inv_nonneg.2 hs.le) hr.le
      add_left := fun x y z => by
        show (s : ℂ)⁻¹ * φ (star ((x : 𝔄) + y) * z) = _
        rw [star_add, add_mul, map_add, mul_add]
      smul_left := fun x y c => by
        show (s : ℂ)⁻¹ * φ (star (c • (x : 𝔄)) * y) = _
        rw [star_smul, smul_mul_assoc, map_smul, smul_eq_mul, mul_left_comm]
        rfl
      definite := fun x hx => by
        by_contra h
        have hx0 : (x : 𝔄) ≠ 0 := fun h' => h (Subtype.ext h')
        obtain ⟨r, hr, hr'⟩ := hφ x (hWB x x.2).1 hx0
        rw [hr', ← Complex.ofReal_inv, ← Complex.ofReal_mul] at hx
        exact (mul_pos (inv_pos.2 hs) hr).ne' (Complex.ofReal_eq_zero.1 hx) }
  let : NormedAddCommGroup W := core.toNormedAddCommGroup
  let : InnerProductSpace ℂ W := InnerProductSpace.ofCore core.toCore
  let b := stdOrthonormalBasis ℂ W
  refine ⟨fun i => (b i : 𝔄), fun i => (hWB _ (b i).2).1, fun i => (hWB _ (b i).2).2, ?_,
    fun i j => ?_⟩
  · exact (b.orthonormal.linearIndependent).map' W.subtype (Submodule.ker_subtype W)
  · have h1 : (s : ℂ)⁻¹ * φ (star (b i : 𝔄) * (b j : 𝔄)) = if i = j then 1 else 0 :=
      orthonormal_iff_ite.1 b.orthonormal i j
    rw [hscal _ (b i).2 _ (b j).2, h1]
    split_ifs
    · rw [one_smul]
    · rw [zero_smul]

/-- A multiple `c • p` of a nonzero projection `p` lies in the cone only for real `c ≥ 0`. -/
theorem exists_nonneg_of_smul_mem_cone {n : ℕ} {p : 𝔄} {c : ℂ} (hp : p ∈ L.alg 0 n)
    (hpp : IsStarProjection p) (hp0 : p ≠ 0) (h : c • p ∈ cone L n) : ∃ r : ℝ, 0 ≤ r ∧ c = r := by
  obtain ⟨φ, hφ⟩ := exists_functional L n
  have hnonneg : ∀ x ∈ cone L n, ∃ r : ℝ, 0 ≤ r ∧ φ x = r := by
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      by_cases hy0 : y = 0
      · exact ⟨0, le_rfl, by rw [hy0, mul_zero, map_zero, Complex.ofReal_zero]⟩
      · obtain ⟨r, hr, hr'⟩ := hφ y hy hy0
        exact ⟨r, hr.le, hr'⟩
    | zero => exact ⟨0, le_rfl, by rw [map_zero, Complex.ofReal_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨r, hr, hr'⟩ := hx
      obtain ⟨s, hs, hs'⟩ := hy
      exact ⟨r + s, add_nonneg hr hs, by rw [map_add, hr', hs', Complex.ofReal_add]⟩
  obtain ⟨r, hr, hr'⟩ := hnonneg _ h
  obtain ⟨s, hs, hs'⟩ := hφ p hp hp0
  rw [hpp.isSelfAdjoint.star_eq, hpp.isIdempotentElem.eq] at hs'
  rw [map_smul, hs', smul_eq_mul] at hr'
  refine ⟨r / s, div_nonneg hr hs.le, ?_⟩
  rw [Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.2 hs.ne'), hr']

/-! ### The dimension bound -/

/-- **The irreducible representations of `A 0 n` have dimension at most `d ^ n`.**
For a minimal projection `q` of `A 0 n` this dimension is that of `A 0 n * q`. -/
theorem finrank_map_mulRight_le (hL : L.IsStandard) (n : ℕ) {q : 𝔄}
    (hq : IsMinimalProjection (L.alg 0 n) q) :
    (finrank ℂ ((L.alg 0 n).toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ q)) : ℝ) ≤
      L.modulus ^ n := by
  have := L.nontrivial
  have hfin := L.alg_finite 0 n
  obtain ⟨φ, hφ⟩ := exists_functional L n
  obtain ⟨a, haB, haq, -, haa⟩ := exists_orthonormal (L.alg 0 n) φ hφ hq
  generalize finrank ℂ ((L.alg 0 n).toSubalgebra.toSubmodule.map
    (LinearMap.mulRight ℂ q)) = s at a haB haq haa ⊢
  obtain ⟨hqB, hqq, hq0, -⟩ := hq
  let θ := Published2.LambdaLattice.iterateTwoShift L (Nat.zero_le n) n
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * n := ⟨_, rfl⟩
  have hmem : ∀ x : L.alg 0 n, (θ x : 𝔄) ∈ L.alg m (m + n) := fun x =>
    L.alg_mono _ _ _ _ (by omega) (by omega) (θ x).2
  have hcomm : ∀ x ∈ L.alg 0 n, ∀ y ∈ L.alg m (m + n), x * y = y * x := fun x hx y hy =>
    hL 0 n m (m + n) (by omega) (Nat.zero_le n) (Nat.le_add_right m n) x hx y hy
  have hnm : L.alg 0 n ≤ L.alg 0 m := L.alg_mono _ _ _ _ le_rfl (by omega)
  let b : Fin s → 𝔄 := fun i => θ ⟨a i, haB i⟩
  let r : 𝔄 := θ ⟨q, hqB⟩
  have hbB : ∀ i, b i ∈ L.alg m (m + n) := fun i => hmem _
  have hrB : r ∈ L.alg m (m + n) := hmem _
  have hbb : ∀ i j, star (b i) * b j = if i = j then r else 0 := by
    intro i j
    have h : (star (⟨a i, haB i⟩ : L.alg 0 n) * ⟨a j, haB j⟩ : L.alg 0 n) =
        if i = j then ⟨q, hqB⟩ else 0 := by
      apply Subtype.ext
      show star (a i) * a j = _
      rw [haa i j]
      split_ifs <;> rfl
    have h2 := congrArg (fun x => (θ x : 𝔄)) h
    simp only [map_mul, map_star] at h2
    refine Eq.trans ?_ (h2.trans ?_)
    · rfl
    · split_ifs
      · rfl
      · rw [map_zero]; rfl
  have hbr : ∀ i, b i * r = b i := by
    intro i
    have h : (⟨a i, haB i⟩ : L.alg 0 n) * ⟨q, hqB⟩ = ⟨a i, haB i⟩ := Subtype.ext (haq i)
    have h2 := congrArg (fun x => (θ x : 𝔄)) h
    simp only [map_mul] at h2
    exact h2
  have hrr : IsStarProjection r := by
    refine ⟨?_, ?_⟩
    · have h : (⟨q, hqB⟩ : L.alg 0 n) * ⟨q, hqB⟩ = ⟨q, hqB⟩ := Subtype.ext hqq.isIdempotentElem.eq
      have h2 := congrArg (fun x => (θ x : 𝔄)) h
      simp only [map_mul] at h2
      exact h2
    · have h : star (⟨q, hqB⟩ : L.alg 0 n) = ⟨q, hqB⟩ := Subtype.ext hqq.isSelfAdjoint.star_eq
      have h2 := congrArg (fun x => (θ x : 𝔄)) h
      simp only [map_star] at h2
      exact h2
  have hr0 : r ≠ 0 := fun h => by
    have h2 : θ ⟨q, hqB⟩ = 0 := Subtype.ext h
    rw [map_eq_zero_iff θ θ.injective] at h2
    exact hq0 (congrArg Subtype.val h2)
  have hup : L.alg 0 n ≤ L.alg 0 (m + n) := L.alg_mono _ _ _ _ le_rfl (Nat.le_add_left n m)
  have hdown : L.alg m (m + n) ≤ L.alg 0 (m + n) := L.alg_mono _ _ _ _ (Nat.zero_le m) le_rfl
  set c : ℂ := ((L.modulus : ℂ)⁻¹ ^ 2) ^ n with hc
  have hcr : c = ((L.modulus⁻¹ ^ n * L.modulus⁻¹ ^ n : ℝ) : ℂ) := by
    rw [hc, inv_modulus_sq_pow_eq, Complex.ofReal_mul]
  have hcpos : 0 < L.modulus⁻¹ ^ n * L.modulus⁻¹ ^ n :=
    mul_pos (pow_pos (inv_pos.2 L.modulus_pos) n) (pow_pos (inv_pos.2 L.modulus_pos) n)
  -- the projection `q * r` does not vanish
  have hqr0 : q * r ≠ 0 := by
    intro h0
    obtain ⟨c₀, hc₀⟩ := exists_multiEr_eq_smul_one L m n hrB
    have h1 := multiEr_mul_left L m n (hnm hqB) (hdown hrB)
    rw [h0, hc₀, mul_smul_comm, mul_one] at h1
    have h2 : multiEr L m n 0 = 0 := by
      have h := multiEr_add L m n (zero_mem (L.alg 0 (m + n))) (zero_mem _)
      rw [add_zero] at h
      simpa using h
    rw [h2] at h1
    have h3 : c₀ = 0 := (smul_eq_zero.1 h1.symm).resolve_right hq0
    have h4 := multiEr_sub_smul_mem_cone L m n (hdown hrB)
    rw [hrr.isSelfAdjoint.star_eq, hrr.isIdempotentElem.eq, hc₀, h3, zero_smul, zero_sub,
      ← neg_smul] at h4
    obtain ⟨t, ht, ht'⟩ := exists_nonneg_of_smul_mem_cone L (hdown hrB) hrr hr0 h4
    rw [← hc, hcr, ← Complex.ofReal_neg] at ht'
    have := Complex.ofReal_injective ht'
    linarith
  have hqr : IsStarProjection (q * r) := by
    refine ⟨?_, ?_⟩
    · show q * r * (q * r) = q * r
      calc q * r * (q * r) = q * (r * q) * r := by simp only [mul_assoc]
        _ = q * q * (r * r) := by rw [← hcomm q hqB r hrB]; simp only [mul_assoc]
        _ = q * r := by rw [hqq.isIdempotentElem.eq, hrr.isIdempotentElem.eq]
    · show star (q * r) = q * r
      rw [star_mul, hqq.isSelfAdjoint.star_eq, hrr.isSelfAdjoint.star_eq, hcomm q hqB r hrB]
  -- the entangled vector
  obtain ⟨u, hu⟩ : ∃ u, u = ∑ i, a i * b i := ⟨_, rfl⟩
  have huB : u ∈ L.alg 0 (m + n) :=
    hu ▸ sum_mem fun i _ => mul_mem (hup (haB i)) (hdown (hbB i))
  have hau : ∀ j, star (a j) * u = q * b j := by
    intro j
    rw [hu, Finset.mul_sum, Finset.sum_eq_single j]
    · rw [← mul_assoc, haa, if_pos rfl]
    · intro i _ hij
      rw [← mul_assoc, haa, if_neg hij.symm, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have hbqb : ∀ i j, star (q * b i) * (q * b j) = if i = j then q * r else 0 := by
    intro i j
    have h1 : star (q * b i) * (q * b j) = q * (star (b i) * b j) := by
      calc star (q * b i) * (q * b j) = star (b i) * (q * q) * b j := by
            rw [star_mul, hqq.isSelfAdjoint.star_eq]; simp only [mul_assoc]
        _ = star (b i) * q * b j := by rw [hqq.isIdempotentElem.eq]
        _ = q * (star (b i) * b j) := by
            rw [← hcomm q hqB _ (star_mem (hbB i)), mul_assoc]
    rw [h1, hbb]
    split_ifs
    · rfl
    · rw [mul_zero]
  have huu : star u * u = (s : ℂ) • (q * r) := by
    have h1 : star u = ∑ i, star (b i) * star (a i) := by
      rw [hu, star_sum]
      exact Finset.sum_congr rfl fun i _ => star_mul _ _
    have h2 : ∀ i, star (b i) * star (a i) * u = q * r := by
      intro i
      have h3 := hbqb i i
      rw [if_pos rfl] at h3
      rw [mul_assoc, hau, ← h3, star_mul, hqq.isSelfAdjoint.star_eq]
      simp only [mul_assoc]
      rw [← mul_assoc q q, hqq.isIdempotentElem.eq]
    rw [h1, Finset.sum_mul, Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  -- the expectation of `u * star u`
  choose g hg using fun i j => exists_multiEr_eq_smul_one L m n
    (mul_mem (hbB i) (star_mem (hbB j)))
  have hE : multiEr L m n (u * star u) = ∑ i, ∑ j, g i j • (a i * star (a j)) := by
    have h1 : u * star u = ∑ i, ∑ j, (a i * star (a j)) * (b i * star (b j)) := by
      rw [hu, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_mul]
      calc a i * b i * (star (b j) * star (a j)) = a i * ((b i * star (b j)) * star (a j)) := by
            simp only [mul_assoc]
        _ = a i * star (a j) * (b i * star (b j)) := by
            rw [← hcomm _ (star_mem (haB j)) _ (mul_mem (hbB i) (star_mem (hbB j)))]
            simp only [mul_assoc]
    have h2 : ∀ i j, (a i * star (a j)) * (b i * star (b j)) ∈ L.alg 0 (m + n) := fun i j =>
      mul_mem (hup (mul_mem (haB i) (star_mem (haB j))))
        (hdown (mul_mem (hbB i) (star_mem (hbB j))))
    rw [h1, multiEr_sum L m n _ fun i _ => sum_mem fun j _ => h2 i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [multiEr_sum L m n _ fun j _ => h2 i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [multiEr_mul_left L m n (hnm (mul_mem (haB i) (star_mem (haB j))))
      (hdown (mul_mem (hbB i) (star_mem (hbB j)))), hg, mul_smul_comm, mul_one]
  have hconj : star u * multiEr L m n (u * star u) * u = (∑ i, g i i) • (q * r) := by
    rw [hE, Finset.mul_sum, Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single i]
    · have h := hbqb i i
      rw [if_pos rfl, ← hau, star_mul, star_star] at h
      rw [mul_smul_comm, smul_mul_assoc, ← h]
      simp only [mul_assoc]
    · intro j _ hij
      have h := hbqb i j
      rw [if_neg hij.symm, ← hau, ← hau, star_mul, star_star] at h
      rw [mul_smul_comm, smul_mul_assoc]
      have h' : star u * (a i * star (a j)) * u = 0 := by
        rw [← h]
        simp only [mul_assoc]
      rw [h', smul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hconj' : star u * (u * star u) * u = ((s : ℂ) * s) • (q * r) := by
    have h : star u * (u * star u) * u = (star u * u) * (star u * u) := by
      simp only [mul_assoc]
    rw [h, huu, smul_mul_smul_comm, hqr.isIdempotentElem.eq]
  have hpp := multiEr_sub_smul_mem_cone L m n (star_mem huB)
  rw [star_star, ← hc] at hpp
  have hpp' := star_mul_mul_mem_cone L hpp huB
  rw [mul_sub, sub_mul, hconj, mul_smul_comm, smul_mul_assoc, hconj', smul_smul,
    ← sub_smul] at hpp'
  obtain ⟨t, ht, ht'⟩ := exists_nonneg_of_smul_mem_cone L (mul_mem (hup hqB) (hdown hrB)) hqr
    hqr0 hpp'
  -- the range projection of the `b i`
  obtain ⟨p, hp⟩ : ∃ p, p = ∑ i, b i * star (b i) := ⟨_, rfl⟩
  have hpB : p ∈ L.alg m (m + n) := hp ▸ sum_mem fun i _ => mul_mem (hbB i) (star_mem (hbB i))
  have hps : star p = p := by
    rw [hp, star_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [star_mul, star_star]
  have hpp2 : p * p = p := by
    rw [hp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · have h : b i * star (b i) * (b i * star (b i)) = b i * (star (b i) * b i) * star (b i) := by
        simp only [mul_assoc]
      rw [h, hbb, if_pos rfl, hbr]
    · intro j _ hij
      have h : b i * star (b i) * (b j * star (b j)) = b i * (star (b i) * b j) * star (b j) := by
        simp only [mul_assoc]
      rw [h, hbb, if_neg hij.symm, mul_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hEp : multiEr L m n p = (∑ i, g i i) • 1 := by
    rw [hp, multiEr_sum L m n _ fun i _ => hdown (mul_mem (hbB i) (star_mem (hbB i))),
      Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => hg i i
  have hq1 : (1 - p) ∈ L.alg 0 (m + n) := sub_mem (one_mem _) (hdown hpB)
  have hq2 : star (1 - p) * (1 - p) = 1 - p := by
    rw [star_sub, star_one, hps, sub_mul, one_mul, mul_sub, mul_one, hpp2, sub_self, sub_zero]
  have hE1 : multiEr L m n (1 - p) = (1 - ∑ i, g i i) • 1 := by
    have h := multiEr_add L m n hq1 (hdown hpB)
    rw [sub_add_cancel, multiEr_one, hEp] at h
    rw [sub_smul, one_smul, eq_sub_iff_add_eq, ← h]
  have hpp3 := add_mem (multiEr_sub_smul_mem_cone L m n hq1) (smul_star_mul_self_mem_cone L n hq1)
  rw [sub_add_cancel, hq2, hE1] at hpp3
  obtain ⟨t', ht1, ht1'⟩ := exists_nonneg_of_smul_mem_cone L (one_mem _)
    (IsStarProjection.one _) one_ne_zero hpp3
  have hfinal : L.modulus⁻¹ ^ n * L.modulus⁻¹ ^ n * ((s : ℝ) * s) = 1 - t' - t := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, ← hcr, Complex.ofReal_sub, Complex.ofReal_sub, ← ht1', ← ht']
    push_cast
    ring
  have hle : (L.modulus⁻¹ ^ n * s) ^ 2 ≤ 1 := by
    have : (L.modulus⁻¹ ^ n * (s : ℝ)) ^ 2 = 1 - t' - t := by rw [← hfinal]; ring
    rw [this]
    linarith
  have hle' := (sq_le_one_iff₀ (mul_nonneg (pow_nonneg (inv_nonneg.2 L.modulus_pos.le) n)
    (Nat.cast_nonneg s))).1 hle
  rwa [inv_pow, inv_mul_le_iff₀ (pow_pos L.modulus_pos n), mul_one] at hle'

end Published5.LatticeGraph
