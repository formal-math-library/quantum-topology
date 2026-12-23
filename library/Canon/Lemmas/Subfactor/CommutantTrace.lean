import Canon.Lemmas.Subfactor.BridgeFactor
import Canon.Lemmas.Subfactor.PimsnerPopaSum
import Canon.Lemmas.VonNeumann.Comparison

/-!
# The Jones projection and the commutant of a subfactor in standard form

Let `N ⊆ M` be von Neumann algebras on a Hilbert space `K`, with `Ω` a cyclic tracial unit vector
for `M` (so that `K` is the standard form `L²(M)`), let `E` be the expectation of `M` onto `N`
that preserves the vector functional of `Ω`, and `e = expProj N Ω` the Jones projection, the
orthogonal projection onto the closure of `N Ω`.

* `TracialVector.expProj_mul_mul_expProj`: `e * x * e = E x * e` for `x` in `M`.
* `TracialVector.mem_iff_mul_expProj_comm`: `N` is the set of the elements of `M` that commute
  with `e`.
* `TracialVector.mem_commutant_iff_forall_commute`: the commutant of `N` is the double commutant
  of the commutant of `M` together with `e`.

* `TracialVector.tendsto_norm_map_sub_apply`: for an increasing sequence of subalgebras that
  generates `M`, the expectations onto them converge to the identity in the norm `y ↦ ‖y Ω‖`.

Let moreover `b` be a finite Pimsner–Popa basis of `M` over `N` for `E`, with
`∑ i, b i * star (b i) = r • 1`.

* `TracialVector.isTrace_commutant_of_isQuasiBasis`: the functional
  `y ↦ r⁻¹ * ∑ i, ⟪star (b i) Ω, y (star (b i) Ω)⟫` is a trace of the commutant of `N`.
* `TracialVector.isConditionalExpectation_commutant`: formula (4.1.5) of Jones, *Planar
  algebras, I*: when `N` is a factor, `x ↦ r⁻¹ • ∑ i, b i * x * star (b i)` is the conditional
  expectation of the commutant of `N` onto the commutant of `M` that preserves the trace of the
  commutant of `N`.

The tracial law comes from `TracialVector.frameSum_mul_comm`, for the frame
`V i = rmul M Ω (star (b i)) * expProj N Ω` of the commutant of `N`
(`TracialVector.sum_rmul_mul_expProj_mul_star`).
-/

open scoped InnerProductSpace

open Subfactor

namespace TracialVector

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N M : VonNeumannAlgebra K} {Ω : K} {E : (K →L[ℂ] K) → (K →L[ℂ] K)}

omit [CompleteSpace K] in
/-- A finite sum of vector functionals is a countable sum of vector functionals of a
square-summable sequence. -/
theorem exists_seq_tsum_inner_eq_sum {ι : Type*} [Fintype ι] (ζ : ι → K) :
    ∃ ξ : ℕ → K, Summable (fun m => ‖ξ m‖ ^ 2) ∧
      ∀ y : K →L[ℂ] K, ∑' m, ⟪ξ m, y (ξ m)⟫_ℂ = ∑ i, ⟪ζ i, y (ζ i)⟫_ℂ := by
  obtain ⟨n, ⟨e⟩⟩ : ∃ n : ℕ, Nonempty (Fin n ≃ ι) := ⟨_, ⟨(Fintype.equivFin ι).symm⟩⟩
  refine ⟨fun m => if h : m < n then ζ (e ⟨m, h⟩) else 0, ?_, fun y => ?_⟩
  · refine summable_of_ne_finset_zero (s := Finset.range n) fun m hm => ?_
    have : ¬ m < n := by simpa using hm
    simp [this]
  · rw [tsum_eq_sum (s := Finset.range n) fun m hm => by
      have : ¬ m < n := by simpa using hm
      simp [this], Finset.sum_range, ← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun i _ => by simp

/-- Moving an operator from the left slot of the inner product to the right slot. -/
theorem inner_star_apply (A : K →L[ℂ] K) (u v : K) : ⟪star A u, v⟫_ℂ = ⟪u, A v⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- The adjoint of the right multiplication by `m` is the right multiplication by `star m`. -/
theorem star_rmul (hcyc : IsCyclic M Ω) (htr : IsTracial M Ω) {m : K →L[ℂ] K} (hm : m ∈ M) :
    star (rmul M Ω m) = rmul M Ω (star m) := by
  have hbal := htr.isBalanced
  have h1 : rmul M Ω m ∈ M.commutant := rmul_mem_commutant hcyc hbal hm
  have h2 : rmul M Ω (star m) ∈ M.commutant := rmul_mem_commutant hcyc hbal (star_mem hm)
  refine hcyc.eq_of_apply_eq (star_mem h1) h2 ?_
  rw [star_apply_eq_of_apply_eq hcyc htr h1 hm (rmul_self hcyc hbal hm),
    rmul_self hcyc hbal (star_mem hm)]

/-- A cyclic tracial vector for `M` is separating for `M`. -/
theorem IsCyclic.eq_zero_of_mem_of_apply_eq_zero (hcyc : IsCyclic M Ω) (htr : IsTracial M Ω)
    {a : K →L[ℂ] K} (ha : a ∈ M) (h : a Ω = 0) : a = 0 := by
  have hcyc' := hcyc.commutant htr.isBalanced
  refine hcyc'.eq_zero_of_apply_eq_zero ?_ h
  rw [M.commutant_commutant]
  exact ha

/-- The projection onto the closure of `N Ω` sends `y Ω` to `E y Ω`, for `y` in `M` and an
expectation `E` of `M` onto `N` that preserves the vector functional of `Ω`. -/
theorem expProj_apply_of_isExpectation (hE : IsExpectation N M E)
    (hEΩ : ∀ x ∈ M, ⟪Ω, E x Ω⟫_ℂ = ⟪Ω, x Ω⟫_ℂ) {y : K →L[ℂ] K} (hy : y ∈ M) :
    expProj N Ω (y Ω) = E y Ω := by
  refine expProj_apply_eq (hE.map_mem hy) fun a ha => ?_
  have haM : a ∈ M := hE.le ha
  have h1 : ∀ z : K →L[ℂ] K, ⟪z Ω, a Ω⟫_ℂ = ⟪Ω, (star z * a) Ω⟫_ℂ := fun z => by
    rw [mul_apply_eq_comp, ← inner_star_apply (star z), star_star]
  rw [h1, h1, ← hE.map_star hy, ← hE.map_mul_right (star_mem hy) ha,
    hEΩ _ (mul_mem (star_mem hy) haM)]

/-! ### The Jones projection in standard form -/

/-- The projection onto the closure of `N Ω` is a star projection. -/
theorem isStarProjection_expProj (N : VonNeumannAlgebra K) (Ω : K) :
    IsStarProjection (expProj N Ω) :=
  ⟨expProj_mul_self N Ω, star_expProj N Ω⟩

/-- The range of the projection `expProj N Ω` is the closure of `N Ω`. -/
theorem range_expProj (N : VonNeumannAlgebra K) (Ω : K) :
    Set.range (expProj N Ω) = closure {v : K | ∃ a ∈ N, a Ω = v} := by
  have h := Submodule.range_starProjection (Bicommutant.orbitClosure N.toStarSubalgebra Ω)
  exact congrArg (fun U : Submodule ℂ K => (U : Set K)) h

/-- **The Jones projection implements the expectation.** In standard form, the projection `e`
onto the closure of `N Ω` satisfies `e * x * e = E x * e` for `x` in `M`, for the expectation `E`
of `M` onto `N` that preserves the vector functional of `Ω`. -/
theorem expProj_mul_mul_expProj (hE : IsExpectation N M E)
    (hEΩ : ∀ x ∈ M, ⟪Ω, E x Ω⟫_ℂ = ⟪Ω, x Ω⟫_ℂ) {x : K →L[ℂ] K} (hx : x ∈ M) :
    expProj N Ω * x * expProj N Ω = E x * expProj N Ω := by
  have key : ∀ w ∈ Bicommutant.orbitClosure N.toStarSubalgebra Ω,
      expProj N Ω (x w) = E x w := by
    intro w hw
    have hw' : w ∈ closure (Bicommutant.orbit N.toStarSubalgebra Ω : Set K) := hw
    refine closure_minimal (s := (Bicommutant.orbit N.toStarSubalgebra Ω : Set K))
      (t := {w | expProj N Ω (x w) = E x w}) ?_
      (isClosed_eq ((expProj N Ω).continuous.comp x.continuous) (E x).continuous) hw'
    rintro _ ⟨a, ha, rfl⟩
    have ha' : a ∈ N := ha
    show expProj N Ω (x (a Ω)) = E x (a Ω)
    rw [← mul_apply_eq_comp x a, expProj_apply_of_isExpectation hE hEΩ (mul_mem hx (hE.le ha')),
      hE.map_mul_right hx ha', mul_apply_eq_comp]
  ext v
  exact key _ (Submodule.starProjection_apply_mem _ v)

/-- In standard form, `N` is the set of the elements of `M` that commute with the projection
onto the closure of `N Ω`. -/
theorem mem_iff_mul_expProj_comm (hcyc : IsCyclic M Ω) (htr : IsTracial M Ω)
    (hE : IsExpectation N M E) (hEΩ : ∀ x ∈ M, ⟪Ω, E x Ω⟫_ℂ = ⟪Ω, x Ω⟫_ℂ) {x : K →L[ℂ] K}
    (hx : x ∈ M) : x ∈ N ↔ x * expProj N Ω = expProj N Ω * x := by
  constructor
  · intro hxN
    exact VonNeumannAlgebra.mem_commutant_iff.mp (expProj_mem_commutant N Ω) x hxN
  · intro h
    have h1 : E x * expProj N Ω = x * expProj N Ω := by
      rw [← expProj_mul_mul_expProj hE hEΩ hx, ← h, mul_assoc, expProj_mul_self]
    have h2 : (E x - x) Ω = 0 := by
      have := congrArg (fun T : K →L[ℂ] K => T Ω) h1
      simp only [mul_apply_eq_comp, expProj_self] at this
      rw [sub_apply, this, sub_self]
    have h3 := hcyc.eq_zero_of_mem_of_apply_eq_zero htr (sub_mem (hE.map_mem' hx) hx) h2
    rw [← sub_eq_zero.mp h3]
    exact hE.map_mem hx

/-- In standard form, the commutant of `N` is the double commutant of the commutant of `M`
together with the projection `e` onto the closure of `N Ω`: an operator commutes with `N` exactly
when it commutes with every operator that commutes with the commutant of `M` and with `e`. -/
theorem mem_commutant_iff_forall_commute (hcyc : IsCyclic M Ω) (htr : IsTracial M Ω)
    (hE : IsExpectation N M E) (hEΩ : ∀ x ∈ M, ⟪Ω, E x Ω⟫_ℂ = ⟪Ω, x Ω⟫_ℂ) {y : K →L[ℂ] K} :
    y ∈ N.commutant ↔ ∀ z : K →L[ℂ] K, (∀ w ∈ M.commutant, w * z = z * w) →
      z * expProj N Ω = expProj N Ω * z → z * y = y * z := by
  have hM : ∀ z : K →L[ℂ] K, (∀ w ∈ M.commutant, w * z = z * w) → z ∈ M := fun z hz => by
    rw [← M.commutant_commutant]
    exact VonNeumannAlgebra.mem_commutant_iff.mpr hz
  constructor
  · intro hy z hz hze
    exact VonNeumannAlgebra.mem_commutant_iff.mp hy z
      ((mem_iff_mul_expProj_comm hcyc htr hE hEΩ (hM z hz)).mpr hze)
  · intro h
    refine VonNeumannAlgebra.mem_commutant_iff.mpr fun a ha => h a (fun w hw => ?_) ?_
    · exact (VonNeumannAlgebra.mem_commutant_iff.mp hw a (hE.le ha)).symm
    · exact VonNeumannAlgebra.mem_commutant_iff.mp (expProj_mem_commutant N Ω) a ha

/-! ### Increasing sequences of subalgebras -/

/-- **Convergence of the expectations onto an increasing sequence of subalgebras.** Let
`A 0 ⊆ A 1 ⊆ …` be von Neumann subalgebras of `M` that generate `M`: every operator that commutes
with all of them commutes with `M`. Let `F i` be the expectation of `M` onto `A i` that preserves
the vector functional of `Ω`. Then `F i x` converges to `x` in the norm `y ↦ ‖y Ω‖`, for every
`x` in `M`. -/
theorem tendsto_norm_map_sub_apply {A : ℕ → VonNeumannAlgebra K}
    {F : ℕ → (K →L[ℂ] K) → (K →L[ℂ] K)} (hA : Monotone A)
    (hgen : ∀ y : K →L[ℂ] K, (∀ i, y ∈ (A i).commutant) → y ∈ M.commutant)
    (hF : ∀ i, IsExpectation (A i) M (F i))
    (hFΩ : ∀ i, ∀ x ∈ M, ⟪Ω, F i x Ω⟫_ℂ = ⟪Ω, x Ω⟫_ℂ) {x : K →L[ℂ] K} (hx : x ∈ M) :
    Filter.Tendsto (fun i => ‖(F i x - x) Ω‖) Filter.atTop (nhds 0) := by
  set G : Set K := {v | ∃ i, ∃ a ∈ A i, a Ω = v} with hG
  set S : Submodule ℂ K := Submodule.span ℂ G with hS
  have hSG : ∀ v ∈ S, v ∈ G := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv => exact hv
    | zero => exact ⟨0, 0, zero_mem _, by simp⟩
    | add v w _ _ hv hw =>
      obtain ⟨i, a, ha, rfl⟩ := hv
      obtain ⟨j, b, hb, rfl⟩ := hw
      exact ⟨max i j, a + b,
        add_mem (hA (le_max_left i j) ha) (hA (le_max_right i j) hb), rfl⟩
    | smul c v _ hv =>
      obtain ⟨i, a, ha, rfl⟩ := hv
      exact ⟨i, c • a, (A i).toStarSubalgebra.smul_mem ha c, rfl⟩
  set p : K →L[ℂ] K := S.topologicalClosure.starProjection with hp
  have hpA : ∀ i, p ∈ (A i).commutant := fun i => by
    refine VonNeumannAlgebra.closureProj_mem S (A i).commutant fun y hy ξ hξ => ?_
    rw [(A i).commutant_commutant] at hy
    obtain ⟨j, b, hb, rfl⟩ := hSG ξ hξ
    exact Submodule.subset_span ⟨max i j, y * b,
      mul_mem (hA (le_max_left i j) hy) (hA (le_max_right i j) hb), rfl⟩
  have hpM : p ∈ M.commutant := hgen p hpA
  have hpΩ : p Ω = Ω :=
    VonNeumannAlgebra.closureProj_apply_of_mem S
      (Submodule.subset_span ⟨0, 1, one_mem _, one_apply_eq_self Ω⟩)
  have hxS : x Ω ∈ S.topologicalClosure := by
    have : p (x Ω) = x Ω := by
      rw [← mul_apply_eq_comp, ← VonNeumannAlgebra.mem_commutant_iff.mp hpM x hx,
        mul_apply_eq_comp, hpΩ]
    exact Submodule.starProjection_eq_self_iff.mp this
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcl : x Ω ∈ closure (S : Set K) := by
    rw [← Submodule.topologicalClosure_coe]
    exact hxS
  obtain ⟨v, hv, hdist⟩ := Metric.mem_closure_iff.mp hcl ε hε
  obtain ⟨i, a, ha, rfl⟩ := hSG v hv
  refine ⟨i, fun j hij => ?_⟩
  have haj : a ∈ A j := hA hij ha
  have h1 : F j x Ω = expProj (A j) Ω (x Ω) :=
    (expProj_apply_of_isExpectation (hF j) (hFΩ j) hx).symm
  have h2 : ‖x Ω - expProj (A j) Ω (x Ω)‖ ≤ ‖x Ω - a Ω‖ := by
    rw [expProj, Submodule.starProjection_minimal]
    exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
      (⟨a Ω, Bicommutant.apply_mem_orbitClosure _ Ω haj⟩ :
        Bicommutant.orbitClosure (A j).toStarSubalgebra Ω)
  rw [Real.dist_eq, sub_zero, abs_norm, sub_apply, h1, norm_sub_rev]
  exact lt_of_le_of_lt h2 (by rwa [dist_eq_norm] at hdist)

/-! ### The trace of the commutant -/

section commutantTrace

variable {ι : Type*} [Fintype ι] {b : ι → K →L[ℂ] K}

/-- The operators `rmul (star (b i)) * e`, with `e` the projection onto the closure of `N Ω`, of
a Pimsner–Popa basis `b` of `M` over `N` form a frame: `∑ i, V i * star (V i) = 1`. -/
theorem sum_rmul_mul_expProj_mul_star (hcyc : IsCyclic M Ω) (htr : IsTracial M Ω)
    (hE : IsExpectation N M E) (hEΩ : ∀ x ∈ M, ⟪Ω, E x Ω⟫_ℂ = ⟪Ω, x Ω⟫_ℂ)
    (hb : IsQuasiBasis M E b) :
    ∑ i, rmul M Ω (star (b i)) * expProj N Ω * star (rmul M Ω (star (b i)) * expProj N Ω) =
      1 := by
  have hbal := htr.isBalanced
  refine hcyc.ext fun m hm => ?_
  rw [sum_apply, one_apply_eq_self]
  have hterm : ∀ i, (rmul M Ω (star (b i)) * expProj N Ω *
      star (rmul M Ω (star (b i)) * expProj N Ω)) (m Ω) = (E (m * b i) * star (b i)) Ω := by
    intro i
    have hmb : m * b i ∈ M := mul_mem hm (hb.mem i)
    rw [star_mul, star_expProj, star_rmul hcyc htr (star_mem (hb.mem i)), star_star]
    calc (rmul M Ω (star (b i)) * expProj N Ω * (expProj N Ω * rmul M Ω (b i))) (m Ω)
        = rmul M Ω (star (b i)) (expProj N Ω (expProj N Ω (rmul M Ω (b i) (m Ω)))) := rfl
      _ = rmul M Ω (star (b i)) (expProj N Ω (expProj N Ω ((m * b i) Ω))) := by
          rw [rmul_apply hcyc hbal (hb.mem i) hm]
          rfl
      _ = rmul M Ω (star (b i)) (E (m * b i) Ω) := by
          rw [expProj_apply_of_isExpectation hE hEΩ hmb, expProj_apply_of_mem (hE.map_mem hmb)]
      _ = (E (m * b i) * star (b i)) Ω :=
          rmul_apply hcyc hbal (star_mem (hb.mem i)) (hE.map_mem' hmb)
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← sum_apply, hb.expansion_right hE hm]

/-- **The trace of the commutant of a subfactor, tracial law.** Let `Ω` be a cyclic tracial vector
for `M`, and `b` a Pimsner–Popa basis of `M` over `N` for the expectation that preserves the
functional of `Ω`. Then `y ↦ ∑ i, ⟪star (b i) Ω, y (star (b i) Ω)⟫` is tracial on the commutant
of `N`. -/
theorem sum_inner_star_apply_mul_comm (hcyc : IsCyclic M Ω) (htr : IsTracial M Ω)
    (hE : IsExpectation N M E) (hEΩ : ∀ x ∈ M, ⟪Ω, E x Ω⟫_ℂ = ⟪Ω, x Ω⟫_ℂ)
    (hb : IsQuasiBasis M E b) {y z : K →L[ℂ] K} (hy : y ∈ N.commutant)
    (hz : z ∈ N.commutant) :
    ∑ i, ⟪star (b i) Ω, (y * z) (star (b i) Ω)⟫_ℂ =
      ∑ i, ⟪star (b i) Ω, (z * y) (star (b i) Ω)⟫_ℂ := by
  have hbal := htr.isBalanced
  have hNM : N ≤ M := hE.le
  have htrN : IsTracial N Ω := fun x hx w hw => htr x (hNM hx) w (hNM hw)
  have hB : ∀ T ∈ N.commutant, ∃ c ∈ N, ∀ a ∈ N, ⟪T Ω, a Ω⟫_ℂ = ⟪c Ω, a Ω⟫_ℂ := fun T hT =>
    VonNeumannAlgebra.exists_mem_inner_apply_eq_of_mem_commutant N Ω htrN
      (fun a ha h => hcyc.eq_zero_of_mem_of_apply_eq_zero htr (hNM ha) h) hT
  obtain ⟨n, ⟨e⟩⟩ : ∃ n : ℕ, Nonempty (Fin n ≃ ι) := ⟨_, ⟨(Fintype.equivFin ι).symm⟩⟩
  set V : Fin n → K →L[ℂ] K := fun j => rmul M Ω (star (b (e j))) * expProj N Ω with hV
  have hVmem : ∀ j, V j ∈ N.commutant := fun j =>
    mul_mem (commutant_le_commutant hNM
      (rmul_mem_commutant hcyc hbal (star_mem (hb.mem (e j))))) (expProj_mem_commutant N Ω)
  have hVe : ∀ j, V j * expProj N Ω = V j := fun j => by
    rw [hV, mul_assoc, expProj_mul_self]
  have hsum : ∑ j, V j * star (V j) = 1 :=
    (Equiv.sum_comp e fun i => rmul M Ω (star (b i)) * expProj N Ω *
      star (rmul M Ω (star (b i)) * expProj N Ω)).trans
      (sum_rmul_mul_expProj_mul_star hcyc htr hE hEΩ hb)
  have hVΩ : ∀ j, V j Ω = star (b (e j)) Ω := fun j => by
    rw [hV, mul_apply_eq_comp, expProj_self, rmul_self hcyc hbal (star_mem (hb.mem (e j)))]
  have key := frameSum_mul_comm htrN hB hVmem hVe hsum hy hz
  simp only [frameSum, hVΩ] at key
  rw [← Equiv.sum_comp e, ← Equiv.sum_comp e fun i => ⟪star (b i) Ω, (z * y) (star (b i) Ω)⟫_ℂ]
  exact key

/-- **The trace of the commutant of a subfactor in standard form.** Let `Ω` be a cyclic tracial
unit vector for `M`, and `b` a Pimsner–Popa basis of `M` over `N`, with
`∑ i, b i * star (b i) = r • 1`, for the expectation that preserves the functional of `Ω`. Then
`y ↦ r⁻¹ * ∑ i, ⟪star (b i) Ω, y (star (b i) Ω)⟫` is a trace of the commutant of `N`. -/
theorem isTrace_commutant_of_isQuasiBasis (hΩ : ‖Ω‖ = 1) (hcyc : IsCyclic M Ω)
    (htr : IsTracial M Ω) (hE : IsExpectation N M E)
    (hEΩ : ∀ x ∈ M, ⟪Ω, E x Ω⟫_ℂ = ⟪Ω, x Ω⟫_ℂ) (hb : IsQuasiBasis M E b) {r : ℝ}
    (hr : ∑ i, b i * star (b i) = (r : ℂ) • (1 : K →L[ℂ] K)) (hr0 : 0 < r) :
    N.commutant.IsTrace
      (fun y => ((r⁻¹ : ℝ) : ℂ) * ∑ i, ⟪star (b i) Ω, y (star (b i) Ω)⟫_ℂ) := by
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  refine ⟨?_, ?_, fun y hy z hz => ?_, fun y hy h => ?_⟩
  · -- normality
    set c : ℝ := Real.sqrt r⁻¹ with hc
    have hcc : c * c = r⁻¹ := Real.mul_self_sqrt (inv_nonneg.mpr hr0.le)
    obtain ⟨ξ, hξ, hsum⟩ := exists_seq_tsum_inner_eq_sum (fun i => (c : ℂ) • star (b i) Ω)
    refine ⟨ξ, hξ, fun y _ => ?_⟩
    beta_reduce
    rw [hsum y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, hcc]
  · -- the unit
    have h1 : ∀ i, ⟪star (b i) Ω, (1 : K →L[ℂ] K) (star (b i) Ω)⟫_ℂ =
        ⟪Ω, (b i * star (b i)) Ω⟫_ℂ := fun i => by
      rw [one_apply_eq_self, mul_apply_eq_comp, inner_star_apply]
    show ((r⁻¹ : ℝ) : ℂ) * ∑ i, ⟪star (b i) Ω, (1 : K →L[ℂ] K) (star (b i) Ω)⟫_ℂ = 1
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← inner_sum_apply, hr, smul_apply,
      one_apply_eq_self, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ, Complex.ofReal_inv]
    simp [hrc]
  · -- the tracial law
    show ((r⁻¹ : ℝ) : ℂ) * _ = ((r⁻¹ : ℝ) : ℂ) * _
    rw [sum_inner_star_apply_mul_comm hcyc htr hE hEΩ hb hy hz]
  · -- faithfulness
    have hcomm : ∀ g ∈ N, g * y = y * g := VonNeumannAlgebra.mem_commutant_iff.mp hy
    have h1 : ∀ i, ⟪star (b i) Ω, (star y * y) (star (b i) Ω)⟫_ℂ =
        ((‖y (star (b i) Ω)‖ ^ 2 : ℝ) : ℂ) := fun i => by
      rw [mul_apply_eq_comp, ← inner_star_apply (star y), star_star,
        inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    have h2 : ∑ i, ‖y (star (b i) Ω)‖ ^ 2 = 0 := by
      have h3 : ((r⁻¹ : ℝ) : ℂ) * ∑ i, ((‖y (star (b i) Ω)‖ ^ 2 : ℝ) : ℂ) = 0 := by
        rw [← Finset.sum_congr rfl fun i _ => h1 i]
        exact h
      rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_eq_zero] at h3
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact absurd (inv_eq_zero.mp h4) hr0.ne'
      · exact h4
    have h5 : ∀ i, y (star (b i) Ω) = 0 := fun i => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp h2 i
        (Finset.mem_univ i)
      exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
    refine hcyc.ext fun m hm => ?_
    rw [zero_apply]
    have h6 : y (m Ω) = ∑ i, E (m * b i) (y (star (b i) Ω)) := by
      conv_lhs => rw [← hb.expansion_right hE hm]
      rw [sum_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hEN : E (m * b i) ∈ N := hE.map_mem (mul_mem hm (hb.mem i))
      rw [mul_apply_eq_comp, ← mul_apply_eq_comp, ← hcomm _ hEN, mul_apply_eq_comp]
    rw [h6]
    exact Finset.sum_eq_zero fun i _ => by rw [h5 i, map_zero]

/-- The sums `∑ i, b i * x * star (b i)` are compatible with the trace of the commutant of `N`:
for `x` in the commutant of `N`, the functional `∑ j, ⟪star (b j) Ω, · (star (b j) Ω)⟫` at this
sum is `r` times its value at `x`. -/
theorem sum_inner_star_apply_sum_mul_mul_star (hE : IsExpectation N M E)
    (hb : IsQuasiBasis M E b) {r : ℝ}
    (hr : ∑ i, b i * star (b i) = (r : ℂ) • (1 : K →L[ℂ] K)) {x : K →L[ℂ] K}
    (hx : x ∈ N.commutant) :
    ∑ j, ⟪star (b j) Ω, (∑ i, b i * x * star (b i)) (star (b j) Ω)⟫_ℂ =
      (r : ℂ) * ∑ i, ⟪star (b i) Ω, x (star (b i) Ω)⟫_ℂ := by
  set S : K →L[ℂ] K := ∑ i, b i * x * star (b i) with hS
  have hSM : S ∈ M.commutant := hb.sum_mul_mul_star_mem_commutant hE hx
  have hcomm : ∀ g ∈ M, g * S = S * g := VonNeumannAlgebra.mem_commutant_iff.mp hSM
  have h1 : ∀ j, ⟪star (b j) Ω, S (star (b j) Ω)⟫_ℂ = ⟪(b j * star (b j)) Ω, S Ω⟫_ℂ := by
    intro j
    rw [← mul_apply_eq_comp, ← hcomm _ (star_mem (hb.mem j)), mul_apply_eq_comp,
      mul_apply_eq_comp, ← inner_star_apply (star (b j)), star_star]
  have h2 : ∀ i, ⟪Ω, (b i * x * star (b i)) Ω⟫_ℂ = ⟪star (b i) Ω, x (star (b i) Ω)⟫_ℂ := by
    intro i
    rw [mul_apply_eq_comp, mul_apply_eq_comp, inner_star_apply]
  rw [Finset.sum_congr rfl fun j _ => h1 j, ← sum_inner, ← sum_apply, hr, smul_apply,
    one_apply_eq_self, inner_smul_left, Complex.conj_ofReal, hS, inner_sum_apply,
    Finset.sum_congr rfl fun i _ => h2 i]

/-- **Formula (4.1.5) of Jones.** Let `N ⊆ M` be von Neumann algebras with `N` a factor, `Ω` a
cyclic tracial unit vector for `M`, and `b` a Pimsner–Popa basis of `M` over `N`, with
`∑ i, b i * star (b i) = r • 1`, for the expectation that preserves the functional of `Ω`. Then
`x ↦ r⁻¹ • ∑ i, b i * x * star (b i)` is the conditional expectation of the commutant of `N`
onto the commutant of `M` that preserves the trace of the commutant of `N`. -/
theorem isConditionalExpectation_commutant (hN : N.IsFactorB) (hΩ : ‖Ω‖ = 1)
    (hcyc : IsCyclic M Ω) (htr : IsTracial M Ω) (hE : IsExpectation N M E)
    (hEΩ : ∀ x ∈ M, ⟪Ω, E x Ω⟫_ℂ = ⟪Ω, x Ω⟫_ℂ) (hb : IsQuasiBasis M E b) {r : ℝ}
    (hr : ∑ i, b i * star (b i) = (r : ℂ) • (1 : K →L[ℂ] K)) (hr0 : 0 < r)
    {σ : (K →L[ℂ] K) → ℂ} (hσ : N.commutant.IsTrace σ) :
    IsConditionalExpectation M.commutant N.commutant σ
      (fun x => ((r⁻¹ : ℝ) : ℂ) • ∑ i, b i * x * star (b i)) := by
  have hσ₀ := isTrace_commutant_of_isQuasiBasis hΩ hcyc htr hE hEΩ hb hr hr0
  have hexp := hb.isExpectation_commutant hE hr hr0
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  refine ⟨hσ.isFaithfulTracialState, hexp, fun x hx => ?_⟩
  have hmem : ((r⁻¹ : ℝ) : ℂ) • ∑ i, b i * x * star (b i) ∈ N.commutant :=
    hexp.le (hexp.map_mem hx)
  rw [hσ₀.eq_of_isFactor (isFactor_commutant hN) hσ hmem,
    hσ₀.eq_of_isFactor (isFactor_commutant hN) hσ hx]
  show ((r⁻¹ : ℝ) : ℂ) * ∑ j, ⟪star (b j) Ω,
      (((r⁻¹ : ℝ) : ℂ) • ∑ i, b i * x * star (b i)) (star (b j) Ω)⟫_ℂ =
    ((r⁻¹ : ℝ) : ℂ) * ∑ i, ⟪star (b i) Ω, x (star (b i) Ω)⟫_ℂ
  simp only [smul_apply, inner_smul_right]
  rw [← Finset.mul_sum, sum_inner_star_apply_sum_mul_mul_star hE hb hr hx, Complex.ofReal_inv,
    inv_mul_cancel_left₀ hrc]

end commutantTrace

end TracialVector
