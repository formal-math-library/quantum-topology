import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Compactification.OnePoint.Basic

open Filter Topology OnePoint
open scoped Matrix

universe u

local notation "O(" n ")" => Matrix.orthogonalGroup (Fin n) ℝ
local notation "𝕊" n:max => OnePoint (Fin n → ℝ)

namespace OrthogonalSpectrum.MonoidRingModel

/-- A map `P × X⁺ → Z⁺`, sending `P × {∞}` to `∞`, is continuous if it is continuous on `P × X`
and proper in `X` locally uniformly in `P`. -/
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

/-- `‖a‖ ≤ n ‖A a‖` for an orthogonal `n × n` matrix `A`. -/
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

/-- Both halves of a concatenation of coordinate vectors are no longer than it. -/
theorem norm_append_le {n m k : ℕ} (h : n + m = k) (a : Fin n → ℝ) (b : Fin m → ℝ) :
    ‖a‖ ≤ ‖(Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ)‖ ∧
      ‖b‖ ≤ ‖(Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ)‖ := by
  subst h
  constructor <;> refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  · simpa using norm_le_pi_norm (Fin.append a b) (Fin.castAdd m i)
  · simpa using norm_le_pi_norm (Fin.append a b) (Fin.natAdd n i)

/-- A map `P⁺ × Q⁺ → Z⁺`, `∞` off `P × Q`, is continuous if it is continuous on `P × Q`
and proper: preimages of compact sets lie in products of compact sets. -/
theorem continuous_elim₂ {P Q Z : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [TopologicalSpace Z] [T2Space P] [T2Space Q] (g : P → Q → Z)
    (hg : Continuous fun r : P × Q => g r.1 r.2)
    (hp : ∀ t : Set Z, IsCompact t → ∃ L : Set P, IsCompact L ∧ ∃ L' : Set Q, IsCompact L' ∧
      ∀ p q, g p q ∈ t → p ∈ L ∧ q ∈ L') :
    Continuous fun r : OnePoint P × OnePoint Q =>
      r.2.elim ∞ fun q => r.1.elim ∞ fun p => (g p q : OnePoint Z) := by
  have hin : Continuous fun r : Q × OnePoint P => r.2.elim ∞ fun p => (g p r.1 : OnePoint Z) := by
    refine continuous_elim_infty (fun q p => (g p q : OnePoint Z))
      (continuous_coe.comp (hg.comp continuous_swap)) fun q₀ t _ ht => ?_
    obtain ⟨L, hL, L', -, hLL⟩ := hp t ht
    refine ⟨_, univ_mem, L, hL, fun q _ p hpt => ?_⟩
    obtain ⟨w, hw, hwe⟩ := hpt
    rw [coe_injective.eq_iff] at hwe
    exact (hLL p q (hwe ▸ hw)).1
  refine continuous_elim_infty
    (fun (x : OnePoint P) (q : Q) => x.elim ∞ fun p => (g p q : OnePoint Z))
    (hin.comp continuous_swap) fun x₀ t _ ht => ?_
  obtain ⟨L, -, L', hL', hLL⟩ := hp t ht
  refine ⟨_, univ_mem, L', hL', fun x _ q hqt => ?_⟩
  induction x using OnePoint.rec with
  | infty => simp at hqt
  | coe p =>
    obtain ⟨w, hw, hwe⟩ := hqt
    rw [elim_some, coe_injective.eq_iff] at hwe
    exact (hLL p q (hwe ▸ hw)).2

/-- The `ℝᵏ`-coordinates of a compact subset of `ℝᵏ × N` are bounded. -/
theorem exists_bound_fst {k : ℕ} {N : Type*} [TopologicalSpace N]
    {t : Set ((Fin k → ℝ) × N)} (ht : IsCompact t) : ∃ r, ∀ w ∈ t, ‖w.1‖ ≤ r := by
  obtain ⟨r, hr⟩ := (ht.image continuous_fst).isBounded.subset_closedBall 0
  exact ⟨r, fun w hw => by simpa using hr ⟨w, hw, rfl⟩⟩

section Levels

variable (M : Type u) [TopologicalSpace M]

/-- The level `(ℝⁿ × M)⁺ = Sⁿ ∧ M₊` (for compact `M`). -/
abbrev Lvl (n : ℕ) : Type u := OnePoint ((Fin n → ℝ) × M)

variable {M}

/-- `A · (v ∧ a) = Av ∧ a`. -/
noncomputable def actM {n : ℕ} (A : O(n)) (x : Lvl M n) : Lvl M n :=
  OnePoint.map (fun p : (Fin n → ℝ) × M => ((A : Matrix (Fin n) (Fin n) ℝ) *ᵥ p.1, p.2)) x

/-- `σ(v ∧ a, w) = (v, w) ∧ a`. -/
noncomputable def σM (n m k : ℕ) (h : n + m = k) (x : Lvl M n) (v : 𝕊 m) : Lvl M k :=
  v.elim ∞ fun b => x.elim ∞ fun p =>
    (((Fin.append p.1 b ∘ Fin.cast h.symm : Fin k → ℝ), p.2) : (Fin k → ℝ) × M)

/-- `μ(v ∧ a, w ∧ b) = (v, w) ∧ ab`. -/
noncomputable def μM [Mul M] (n m k : ℕ) (h : n + m = k) (x : Lvl M n) (y : Lvl M m) :
    Lvl M k :=
  y.elim ∞ fun q => x.elim ∞ fun p =>
    (((Fin.append p.1 q.1 ∘ Fin.cast h.symm : Fin k → ℝ), p.2 * q.2) : (Fin k → ℝ) × M)

/-- `v ∧ a ∈ Sⁿ ∧ M₊`, i.e. `(v, a) ∈ (ℝⁿ × M)⁺`, with `∞ ∧ a = ∞`. -/
noncomputable def ptM (n : ℕ) (v : 𝕊 n) (a : M) : Lvl M n :=
  v.elim ∞ fun b => (((b, a) : (Fin n → ℝ) × M) : Lvl M n)

/-- The compact set `{w : ‖w‖ ≤ r} × M`. -/
theorem isCompact_ball_prod [CompactSpace M] {k : ℕ} (r : ℝ) :
    IsCompact (Metric.closedBall (0 : Fin k → ℝ) r ×ˢ (Set.univ : Set M)) :=
  (isCompact_closedBall _ _).prod isCompact_univ

variable [CompactSpace M] [T2Space M]

/-- The `O(n)`-action on `(ℝⁿ × M)⁺` is continuous. -/
theorem continuous_actM (n : ℕ) :
    Continuous fun p : O(n) × Lvl M n => actM p.1 p.2 := by
  have : (fun p : O(n) × Lvl M n => actM p.1 p.2) = fun p => p.2.elim ∞ fun q =>
      ((((p.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ q.1, q.2) : (Fin n → ℝ) × M) : Lvl M n) := by
    funext ⟨A, x⟩; induction x using OnePoint.rec <;> rfl
  rw [this]
  refine continuous_elim_infty (fun (A : O(n)) (q : (Fin n → ℝ) × M) =>
    ((((A : Matrix (Fin n) (Fin n) ℝ) *ᵥ q.1, q.2) : (Fin n → ℝ) × M) : Lvl M n))
    (continuous_coe.comp (((continuous_subtype_val.comp continuous_fst).matrix_mulVec
      (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)))
    fun A₀ t _ ht => ?_
  obtain ⟨r, hr⟩ := exists_bound_fst ht
  refine ⟨_, univ_mem, _, isCompact_ball_prod (M := M) (n * r), fun A _ q hqt => ?_⟩
  obtain ⟨w, hw, hwe⟩ := hqt
  rw [coe_injective.eq_iff] at hwe
  have := norm_le_of_orthogonal A.2 q.1
  refine ⟨?_, Set.mem_univ _⟩
  simp only [Metric.mem_closedBall, dist_zero_right]
  have hw' := hr _ hw
  rw [hwe] at hw'
  exact this.trans (mul_le_mul_of_nonneg_left hw' (by positivity))

/-- `σ : (ℝⁿ × M)⁺ × Sᵐ → (ℝᵏ × M)⁺` is continuous. -/
theorem continuous_σM (n m k : ℕ) (h : n + m = k) :
    Continuous fun p : Lvl M n × 𝕊 m => σM n m k h p.1 p.2 := by
  refine continuous_elim₂ (fun (p : (Fin n → ℝ) × M) (b : Fin m → ℝ) =>
    (((Fin.append p.1 b ∘ Fin.cast h.symm : Fin k → ℝ), p.2) : (Fin k → ℝ) × M)) ?_ fun t ht => ?_
  · refine Continuous.prodMk ?_ (continuous_snd.comp continuous_fst)
    subst h
    refine continuous_pi fun i => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Function.comp_apply, Fin.cast_eq_self, Fin.append_left]; fun_prop
    · simp only [Function.comp_apply, Fin.cast_eq_self, Fin.append_right]; fun_prop
  · obtain ⟨r, hr⟩ := exists_bound_fst ht
    refine ⟨_, isCompact_ball_prod (M := M) r, _, isCompact_closedBall (0 : Fin m → ℝ) r,
      fun p b hpb => ?_⟩
    have := hr _ hpb
    exact ⟨⟨by simpa using (norm_append_le h p.1 b).1.trans this, Set.mem_univ _⟩,
      by simpa using (norm_append_le h p.1 b).2.trans this⟩

/-- `μ : (ℝⁿ × M)⁺ × (ℝᵐ × M)⁺ → (ℝᵏ × M)⁺` is continuous. -/
theorem continuous_μM [Mul M] [ContinuousMul M] (n m k : ℕ) (h : n + m = k) :
    Continuous fun p : Lvl M n × Lvl M m => μM n m k h p.1 p.2 := by
  refine continuous_elim₂ (fun (p : (Fin n → ℝ) × M) (q : (Fin m → ℝ) × M) =>
    (((Fin.append p.1 q.1 ∘ Fin.cast h.symm : Fin k → ℝ), p.2 * q.2) : (Fin k → ℝ) × M)) ?_
    fun t ht => ?_
  · refine Continuous.prodMk ?_ ((continuous_snd.comp continuous_fst).mul
      (continuous_snd.comp continuous_snd))
    subst h
    refine continuous_pi fun i => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Function.comp_apply, Fin.cast_eq_self, Fin.append_left]; fun_prop
    · simp only [Function.comp_apply, Fin.cast_eq_self, Fin.append_right]; fun_prop
  · obtain ⟨r, hr⟩ := exists_bound_fst ht
    refine ⟨_, isCompact_ball_prod (M := M) r, _, isCompact_ball_prod (M := M) r,
      fun p q hpq => ?_⟩
    have := hr _ hpq
    exact ⟨⟨by simpa using (norm_append_le h p.1 q.1).1.trans this, Set.mem_univ _⟩,
      ⟨by simpa using (norm_append_le h p.1 q.1).2.trans this, Set.mem_univ _⟩⟩

omit [CompactSpace M] [T2Space M] in
/-- `(v, a) ↦ v ∧ a` is continuous on `Sⁿ × M`. -/
theorem continuous_ptM (n : ℕ) : Continuous fun q : 𝕊 n × M => ptM n q.1 q.2 := by
  refine (continuous_elim_infty (fun (a : M) (b : Fin n → ℝ) =>
    (((b, a) : (Fin n → ℝ) × M) : Lvl M n)) (continuous_coe.comp continuous_swap)
    fun a₀ t _ ht => ?_).comp continuous_swap
  obtain ⟨r, hr⟩ := exists_bound_fst ht
  refine ⟨_, univ_mem, _, isCompact_closedBall (0 : Fin n → ℝ) r, fun a _ b hbt => ?_⟩
  obtain ⟨w, hw, hwe⟩ := hbt
  rw [coe_injective.eq_iff] at hwe
  simpa [hwe] using hr _ hw

end Levels

/-- The circle group is not the trivial monoid: `-1 ≠ 1` in `S¹ ⊂ ℂ`. -/
theorem circle_neg_one_ne_one : (-1 : Circle) ≠ 1 := fun h => by
  have := congrArg (fun z : Circle => (z : ℂ)) h
  norm_num at this

end OrthogonalSpectrum.MonoidRingModel
