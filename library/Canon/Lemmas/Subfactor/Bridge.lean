import Canon.Lemmas.VonNeumann.TracialVector
import Canon.Lemmas.VonNeumann.Bicommutant
import Canon.Lemmas.VonNeumann.Frame

/-!
# The bridge from finite generation to a Pimsner–Popa family

Let `N ≤ M` be von Neumann algebras on a Hilbert space `K` with a cyclic tracial vector `Ω` for
`M` (the standard form of `M`). If `M` is finitely generated as a left `N`-module, then `M` has a
finite Pimsner–Popa family for the conditional expectation onto `N` that preserves the vector
functional of `Ω` (`TracialVector.exists_pimsnerPopa_family`).

The proof works in the commutant of `N`, which contains the right multiplications by `M` and the
projection `e` onto the closure of `N Ω` (`TracialVector.expProj`):

* the operators `ρ (b i) * e` are normalised to a frame `V i` with `∑ i, V i * star (V i) = 1`
  and `V i * e = V i` (`VonNeumannAlgebra.exists_frame`);
* the functional `y ↦ ∑ i, ⟪V i Ω, y (V i Ω)⟫` (`TracialVector.frameSum`) is tracial on the
  commutant of `N` and equals `⟪Ω, p Ω⟫` on operators `p = p * e`;
* hence the vectors `V i Ω` are bounded for the commutant of `M`
  (`TracialVector.norm_apply_frame_sq_le`), so `V i Ω = m i Ω` with `m i` in `M` by the commutation
  theorem, and `∑ i, V i * star (V i) = 1` read at `star x Ω` is the expansion of `x`.

Two facts about the standard form enter as hypotheses: the projections onto the closure of `N Ω`
of the vectors `T Ω`, `T` in the commutant of `N`, come from `N`; and tracial finite sums of
vector functionals on the commutant of `M` are proportional to the functional of `Ω`.
-/

open scoped InnerProductSpace

namespace TracialVector

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Vectors with the same inner products against the vectors `x Ω` of a cyclic vector agree. -/
theorem IsCyclic.eq_of_forall_inner {P : VonNeumannAlgebra K} {Ω : K} (hcyc : IsCyclic P Ω)
    {w w' : K} (h : ∀ x ∈ P, ⟪w, x Ω⟫_ℂ = ⟪w', x Ω⟫_ℂ) : w = w' := by
  have h1 : (fun v : K => ⟪w - w', v⟫_ℂ) = fun _ => 0 := by
    refine Continuous.ext_on hcyc (by fun_prop) (by fun_prop) ?_
    rintro _ ⟨x, hx, rfl⟩
    show ⟪w - w', x Ω⟫_ℂ = 0
    rw [inner_sub_left, h x hx, sub_self]
  have h2 : ⟪w - w', w - w'⟫_ℂ = 0 := congrFun h1 (w - w')
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h2)

/-- For a cyclic tracial vector, an operator of the commutant and an operator of the algebra
with the same value at `Ω` have adjoints with the same value at `Ω`. -/
theorem star_apply_eq_of_apply_eq {P : VonNeumannAlgebra K} {Ω : K} (hcyc : IsCyclic P Ω)
    (htr : IsTracial P Ω) {r m : K →L[ℂ] K} (hr : r ∈ P.commutant) (hm : m ∈ P)
    (h : r Ω = m Ω) : star r Ω = star m Ω := by
  refine hcyc.eq_of_forall_inner fun x hx => ?_
  have hrx : r (x Ω) = x (r Ω) := by
    rw [← mul_apply_eq_comp, ← VonNeumannAlgebra.mem_commutant_iff.mp hr x hx,
      mul_apply_eq_comp]
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, hrx, h,
    ← mul_apply_eq_comp, ← mul_apply_eq_comp]
  exact htr x hx m hm

/-! ### The projection onto the closure of `N Ω` -/

/-- The orthogonal projection onto the closure of the vectors `a Ω`, `a ∈ N`. -/
noncomputable def expProj (N : VonNeumannAlgebra K) (Ω : K) : K →L[ℂ] K :=
  (Bicommutant.orbitClosure N.toStarSubalgebra Ω).starProjection

section expProj

variable {N : VonNeumannAlgebra K} {Ω : K}

/-- The projection onto the closure of `N Ω` commutes with `N`. -/
theorem expProj_mem_commutant (N : VonNeumannAlgebra K) (Ω : K) :
    expProj N Ω ∈ N.commutant := by
  rw [VonNeumannAlgebra.mem_commutant_iff]
  intro g hg
  exact Bicommutant.starProjection_orbitClosure_mem_centralizer N.toStarSubalgebra Ω g hg

/-- The projection onto the closure of `N Ω` fixes the vectors `a Ω`, `a ∈ N`. -/
theorem expProj_apply_of_mem {a : K →L[ℂ] K} (ha : a ∈ N) : expProj N Ω (a Ω) = a Ω :=
  Submodule.starProjection_eq_self_iff.mpr
    (Bicommutant.apply_mem_orbitClosure N.toStarSubalgebra Ω ha)

/-- The projection onto the closure of `N Ω` fixes `Ω`. -/
theorem expProj_self (N : VonNeumannAlgebra K) (Ω : K) : expProj N Ω Ω = Ω := by
  simpa using expProj_apply_of_mem (Ω := Ω) (one_mem N)

/-- The projection onto the closure of `N Ω` is self-adjoint. -/
theorem star_expProj (N : VonNeumannAlgebra K) (Ω : K) : star (expProj N Ω) = expProj N Ω :=
  isSelfAdjoint_starProjection _

/-- The projection onto the closure of `N Ω` is idempotent. -/
theorem expProj_mul_self (N : VonNeumannAlgebra K) (Ω : K) :
    expProj N Ω * expProj N Ω = expProj N Ω :=
  (Bicommutant.orbitClosure N.toStarSubalgebra Ω).isIdempotentElem_starProjection

/-- The projection of `v` is `c Ω` as soon as `c Ω` has the inner products of `v` against the
vectors `a Ω`, `a ∈ N`. -/
theorem expProj_apply_eq {v : K} {c : K →L[ℂ] K} (hc : c ∈ N)
    (h : ∀ a ∈ N, ⟪c Ω, a Ω⟫_ℂ = ⟪v, a Ω⟫_ℂ) : expProj N Ω v = c Ω := by
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (Bicommutant.apply_mem_orbitClosure N.toStarSubalgebra Ω hc) ?_
  show v - c Ω ∈ (Bicommutant.orbit N.toStarSubalgebra Ω).topologicalClosureᗮ
  rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal']
  rintro _ ⟨a, ha, rfl⟩
  show ⟪v - c Ω, a Ω⟫_ℂ = 0
  rw [inner_sub_left, h a ha, sub_self]

/-- Two operators of the commutant of `N` that are supported on the closure of `N Ω` and have
the same value at `Ω` are equal. -/
theorem eq_of_mul_expProj_of_apply_eq {T T' : K →L[ℂ] K} (hT : T ∈ N.commutant)
    (hT' : T' ∈ N.commutant) (hTe : T * expProj N Ω = T) (hTe' : T' * expProj N Ω = T')
    (h : T Ω = T' Ω) : T = T' := by
  have key : ∀ w ∈ Bicommutant.orbitClosure N.toStarSubalgebra Ω, T w = T' w := by
    intro w hw
    have hw' : w ∈ closure (Bicommutant.orbit N.toStarSubalgebra Ω : Set K) := hw
    refine closure_minimal (s := (Bicommutant.orbit N.toStarSubalgebra Ω : Set K))
      (t := {w | T w = T' w}) ?_ (isClosed_eq T.continuous T'.continuous) hw'
    rintro _ ⟨a, ha, rfl⟩
    have ha' : a ∈ N := ha
    show T (a Ω) = T' (a Ω)
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp,
      ← VonNeumannAlgebra.mem_commutant_iff.mp hT a ha',
      ← VonNeumannAlgebra.mem_commutant_iff.mp hT' a ha', mul_apply_eq_comp, mul_apply_eq_comp, h]
  rw [← hTe, ← hTe']
  ext v
  exact key _ (Submodule.starProjection_apply_mem _ v)

/-- If the projections of the vectors `T Ω`, `T` in the commutant of `N`, come from `N`, then an
operator `p` of the commutant of `N` with range in the closure of `N Ω` has `p Ω` in `N Ω`. -/
theorem exists_mem_apply_eq_of_expProj_mul
    (hB : ∀ T ∈ N.commutant, ∃ c ∈ N, ∀ a ∈ N, ⟪T Ω, a Ω⟫_ℂ = ⟪c Ω, a Ω⟫_ℂ)
    {p : K →L[ℂ] K} (hp : p ∈ N.commutant) (hep : expProj N Ω * p = p) :
    ∃ c ∈ N, p Ω = c Ω := by
  obtain ⟨c, hc, h⟩ := hB p hp
  refine ⟨c, hc, ?_⟩
  have := expProj_apply_eq (v := p Ω) hc fun a ha => (h a ha).symm
  rw [← this, ← mul_apply_eq_comp, hep]

/-- The vector functional of a tracial vector of `N` is tracial on the operators of the commutant
of `N` with range in the closure of `N Ω`. -/
theorem inner_mul_comm_of_expProj_mul (htr : IsTracial N Ω)
    (hB : ∀ T ∈ N.commutant, ∃ c ∈ N, ∀ a ∈ N, ⟪T Ω, a Ω⟫_ℂ = ⟪c Ω, a Ω⟫_ℂ)
    {p q : K →L[ℂ] K} (hp : p ∈ N.commutant) (hq : q ∈ N.commutant)
    (hep : expProj N Ω * p = p) (heq : expProj N Ω * q = q) :
    ⟪Ω, (p * q) Ω⟫_ℂ = ⟪Ω, (q * p) Ω⟫_ℂ := by
  obtain ⟨c, hc, hpc⟩ := exists_mem_apply_eq_of_expProj_mul hB hp hep
  obtain ⟨d, hd, hqd⟩ := exists_mem_apply_eq_of_expProj_mul hB hq heq
  have h1 : (p * q) Ω = (d * c) Ω := by
    rw [mul_apply_eq_comp, hqd, ← mul_apply_eq_comp,
      ← VonNeumannAlgebra.mem_commutant_iff.mp hp d hd, mul_apply_eq_comp, hpc,
      mul_apply_eq_comp]
  have h2 : (q * p) Ω = (c * d) Ω := by
    rw [mul_apply_eq_comp, hpc, ← mul_apply_eq_comp,
      ← VonNeumannAlgebra.mem_commutant_iff.mp hq c hc, mul_apply_eq_comp, hqd,
      mul_apply_eq_comp]
  rw [h1, h2]
  exact htr d hd c hc

end expProj

/-! ### The functional of a frame -/

/-- The functional `y ↦ ∑ i, ⟪V i Ω, y (V i Ω)⟫` of a finite family of operators. -/
noncomputable def frameSum {n : ℕ} (V : Fin n → K →L[ℂ] K) (Ω : K) (y : K →L[ℂ] K) : ℂ :=
  ∑ i, ⟪V i Ω, y (V i Ω)⟫_ℂ

section frameSum

variable {N : VonNeumannAlgebra K} {Ω : K} {n : ℕ} {V : Fin n → K →L[ℂ] K}

omit [CompleteSpace K] in
/-- The vector functional of `Ω` is additive over finite sums of operators. -/
theorem inner_sum_apply {ι : Type*} (s : Finset ι) (X : ι → K →L[ℂ] K) (Ω : K) :
    ⟪Ω, (∑ j ∈ s, X j) Ω⟫_ℂ = ∑ j ∈ s, ⟪Ω, X j Ω⟫_ℂ := by
  rw [sum_apply, inner_sum]

/-- The functional of a family `V` as a sum of values of the vector functional of `Ω`:
`∑ i, ⟪Ω, (star (V i) * y * V i) Ω⟫`. -/
theorem frameSum_eq (V : Fin n → K →L[ℂ] K) (Ω : K) (y : K →L[ℂ] K) :
    frameSum V Ω y = ∑ i, ⟪Ω, (star (V i) * y * V i) Ω⟫_ℂ := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

/-- The functional of a frame `V` in the commutant of `N`, supported on the closure of `N Ω`,
is tracial on the commutant of `N`. -/
theorem frameSum_mul_comm (htr : IsTracial N Ω)
    (hB : ∀ T ∈ N.commutant, ∃ c ∈ N, ∀ a ∈ N, ⟪T Ω, a Ω⟫_ℂ = ⟪c Ω, a Ω⟫_ℂ)
    (hV : ∀ i, V i ∈ N.commutant) (hVe : ∀ i, V i * expProj N Ω = V i)
    (hsum : ∑ i, V i * star (V i) = 1) {y z : K →L[ℂ] K} (hy : y ∈ N.commutant)
    (hz : z ∈ N.commutant) : frameSum V Ω (y * z) = frameSum V Ω (z * y) := by
  have heV : ∀ i, expProj N Ω * star (V i) = star (V i) := fun i => by
    have := congrArg star (hVe i)
    rwa [star_mul, star_expProj] at this
  have key : ∀ y z : K →L[ℂ] K, frameSum V Ω (y * z) =
      ∑ i, ∑ j, ⟪Ω, ((star (V i) * y * V j) * (star (V j) * z * V i)) Ω⟫_ℂ := by
    intro y z
    rw [frameSum_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← inner_sum_apply]
    have : star (V i) * (y * z) * V i =
        ∑ j, star (V i) * y * V j * (star (V j) * z * V i) := by
      calc star (V i) * (y * z) * V i
          = star (V i) * y * (∑ j, V j * star (V j)) * (z * V i) := by
            rw [hsum]; simp only [mul_assoc, one_mul]
        _ = ∑ j, star (V i) * y * V j * (star (V j) * z * V i) := by
            simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [this]
  rw [key y z, key z y, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  refine inner_mul_comm_of_expProj_mul htr hB
    (mul_mem (mul_mem (star_mem (hV i)) hy) (hV j))
    (mul_mem (mul_mem (star_mem (hV j)) hz) (hV i)) ?_ ?_
  · rw [← mul_assoc, ← mul_assoc, heV i]
  · rw [← mul_assoc, ← mul_assoc, heV j]

/-- The functional of a frame `V` in the commutant of `N`, supported on the closure of `N Ω`,
agrees with the vector functional of `Ω` on the operators `p` of the commutant of `N` with
`p * e = p`, where `e` is the projection onto the closure of `N Ω`. -/
theorem frameSum_eq_inner (htr : IsTracial N Ω)
    (hB : ∀ T ∈ N.commutant, ∃ c ∈ N, ∀ a ∈ N, ⟪T Ω, a Ω⟫_ℂ = ⟪c Ω, a Ω⟫_ℂ)
    (hV : ∀ i, V i ∈ N.commutant) (hVe : ∀ i, V i * expProj N Ω = V i)
    (hsum : ∑ i, V i * star (V i) = 1) {p : K →L[ℂ] K} (hp : p ∈ N.commutant)
    (hpe : p * expProj N Ω = p) : frameSum V Ω p = ⟪Ω, p Ω⟫_ℂ := by
  have heV : ∀ i, expProj N Ω * star (V i) = star (V i) := fun i => by
    have := congrArg star (hVe i)
    rwa [star_mul, star_expProj] at this
  have he := expProj_mem_commutant N Ω
  rw [frameSum_eq]
  have h1 : ∀ i, ⟪Ω, (star (V i) * p * V i) Ω⟫_ℂ =
      ⟪Ω, (expProj N Ω * V i * (star (V i) * p)) Ω⟫_ℂ := by
    intro i
    have e1 : star (V i) * p * V i = (star (V i) * p) * (expProj N Ω * V i) := by
      rw [← mul_assoc, mul_assoc (star (V i)) p (expProj N Ω), hpe]
    rw [e1]
    refine inner_mul_comm_of_expProj_mul htr hB (mul_mem (star_mem (hV i)) hp)
      (mul_mem he (hV i)) ?_ ?_
    · rw [← mul_assoc, heV i]
    · rw [← mul_assoc, expProj_mul_self]
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← inner_sum_apply]
  have h2 : ∑ i, expProj N Ω * V i * (star (V i) * p) = expProj N Ω * p := by
    calc ∑ i, expProj N Ω * V i * (star (V i) * p)
        = expProj N Ω * (∑ i, V i * star (V i)) * p := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ = expProj N Ω * p := by rw [hsum, mul_one]
  rw [h2, mul_apply_eq_comp]
  nth_rewrite 1 [← star_expProj]
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, expProj_self]

end frameSum

/-! ### The frame vectors are bounded for the commutant of `M` -/

section bound

variable {N M : VonNeumannAlgebra K} {Ω : K} {n : ℕ} {V : Fin n → K →L[ℂ] K}

/-- Passing to commutants reverses inclusions of von Neumann algebras. -/
theorem commutant_le_commutant (hNM : N ≤ M) : M.commutant ≤ N.commutant := by
  intro r hr
  rw [VonNeumannAlgebra.mem_commutant_iff] at hr ⊢
  exact fun g hg => hr g (hNM hg)

/-- The functional of a family `V` at `T * star T` is `∑ i, ‖star T (V i Ω)‖ ^ 2`. -/
theorem frameSum_mul_star (V : Fin n → K →L[ℂ] K) (Ω : K) (T : K →L[ℂ] K) :
    frameSum V Ω (T * star T) = ∑ i, ((‖star T (V i Ω)‖ ^ 2 : ℝ) : ℂ) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- The vectors `V j Ω` of a frame `V` in the commutant of `N`, supported on the closure of
`N Ω`, are bounded for the commutant of `M`, provided the tracial vector functionals on the
commutant of `M` are proportional to that of `Ω`. -/
theorem norm_apply_frame_sq_le (hNM : N ≤ M) (hcyc : IsCyclic M Ω) (htr : IsTracial M Ω)
    (hB : ∀ T ∈ N.commutant, ∃ c ∈ N, ∀ a ∈ N, ⟪T Ω, a Ω⟫_ℂ = ⟪c Ω, a Ω⟫_ℂ)
    (hU : ∀ ζ : Fin n → K,
      (∀ r ∈ M.commutant, ∀ s ∈ M.commutant,
        ∑ i, ⟪ζ i, (r * s) (ζ i)⟫_ℂ = ∑ i, ⟪ζ i, (s * r) (ζ i)⟫_ℂ) →
      ∀ r ∈ M.commutant, ∑ i, ⟪ζ i, r (ζ i)⟫_ℂ = (∑ i, ⟪ζ i, ζ i⟫_ℂ) * ⟪Ω, r Ω⟫_ℂ)
    (hV : ∀ i, V i ∈ N.commutant) (hVe : ∀ i, V i * expProj N Ω = V i)
    (hsum : ∑ i, V i * star (V i) = 1) (j : Fin n) {r : K →L[ℂ] K} (hr : r ∈ M.commutant) :
    ‖r (V j Ω)‖ ^ 2 ≤ ‖V j‖ ^ 2 * (∑ i, ‖V i Ω‖ ^ 2) * ‖r Ω‖ ^ 2 := by
  have htrN : IsTracial N Ω := fun x hx y hy => htr x (hNM hx) y (hNM hy)
  have hrN : r ∈ N.commutant := commutant_le_commutant hNM hr
  have hbal' := IsBalanced.commutant hcyc htr.isBalanced
  set T := r * V j with hT
  have hTN : T ∈ N.commutant := mul_mem hrN (hV j)
  have s1 : ((‖r (V j Ω)‖ ^ 2 : ℝ) : ℂ) = frameSum V Ω (star T * T) := by
    rw [frameSum_eq_inner htrN hB hV hVe hsum (mul_mem (star_mem hTN) hTN)
      (by rw [hT, mul_assoc, mul_assoc, hVe j])]
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, hT, mul_apply_eq_comp,
      inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have s2 : frameSum V Ω (star T * T) = frameSum V Ω (T * star T) :=
    frameSum_mul_comm htrN hB hV hVe hsum (star_mem hTN) hTN
  have s3 : frameSum V Ω (T * star T) = ∑ i, ((‖star T (V i Ω)‖ ^ 2 : ℝ) : ℂ) :=
    frameSum_mul_star V Ω T
  have s4 : ∀ i, ‖star T (V i Ω)‖ ^ 2 ≤ ‖V j‖ ^ 2 * ‖star r (V i Ω)‖ ^ 2 := by
    intro i
    have : star T (V i Ω) = star (V j) (star r (V i Ω)) := by
      rw [hT, star_mul, mul_apply_eq_comp]
    rw [this, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc ‖star (V j) (star r (V i Ω))‖ ≤ ‖star (V j)‖ * ‖star r (V i Ω)‖ :=
          (star (V j)).le_opNorm _
      _ = ‖V j‖ * ‖star r (V i Ω)‖ := by rw [norm_star]
  have s5 : ∑ i, ((‖star r (V i Ω)‖ ^ 2 : ℝ) : ℂ) =
      ((∑ i, ‖V i Ω‖ ^ 2 : ℝ) : ℂ) * ((‖r Ω‖ ^ 2 : ℝ) : ℂ) := by
    rw [← frameSum_mul_star V Ω r]
    have h := hU (fun i => V i Ω)
      (fun r hr s hs => frameSum_mul_comm htrN hB hV hVe hsum
        (commutant_le_commutant hNM hr) (commutant_le_commutant hNM hs))
      (r * star r) (mul_mem hr (star_mem hr))
    rw [show frameSum V Ω (r * star r) = _ from h]
    congr 1
    · push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_self_eq_norm_sq_to_K]
      rfl
    · rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, inner_self_eq_norm_sq_to_K, hbal' r hr]
      push_cast
      rfl
  have h6 : ‖r (V j Ω)‖ ^ 2 = ∑ i, ‖star T (V i Ω)‖ ^ 2 := by
    have : ((‖r (V j Ω)‖ ^ 2 : ℝ) : ℂ) = ((∑ i, ‖star T (V i Ω)‖ ^ 2 : ℝ) : ℂ) := by
      rw [s1, s2, s3]
      push_cast
      rfl
    exact_mod_cast this
  have h7 : ∑ i, ‖star r (V i Ω)‖ ^ 2 = (∑ i, ‖V i Ω‖ ^ 2) * ‖r Ω‖ ^ 2 := by
    exact_mod_cast s5
  calc ‖r (V j Ω)‖ ^ 2 = ∑ i, ‖star T (V i Ω)‖ ^ 2 := h6
    _ ≤ ∑ i, ‖V j‖ ^ 2 * ‖star r (V i Ω)‖ ^ 2 := Finset.sum_le_sum fun i _ => s4 i
    _ = ‖V j‖ ^ 2 * ((∑ i, ‖V i Ω‖ ^ 2) * ‖r Ω‖ ^ 2) := by rw [← Finset.mul_sum, h7]
    _ = ‖V j‖ ^ 2 * (∑ i, ‖V i Ω‖ ^ 2) * ‖r Ω‖ ^ 2 := by ring

end bound

/-! ### The bridge theorem -/

section main

variable {N M : VonNeumannAlgebra K} {Ω : K} {n : ℕ}

/-- **Bridge theorem, abstract form.** Let `N ≤ M` be von Neumann algebras with a cyclic tracial
vector `Ω` for `M`, and suppose that `M` is generated as a left `N`-module by finitely many
elements `b i`. Assume that the projections onto the closure of `N Ω` of the vectors `T Ω`, for
`T` in the commutant of `N`, come from `N`, and that every tracial finite sum of vector
functionals on the commutant of `M` is proportional to the functional of `Ω`. Then there are
`u i` in `M` such that `x = ∑ i, u i * c i` whenever `x` is in `M` and `c i` in `N` is the
conditional expectation of `star (u i) * x`, in the sense that
`⟪Ω, c i a Ω⟫ = ⟪Ω, star (u i) x a Ω⟫` for all `a` in `N`. -/
theorem exists_pimsnerPopa_family (hNM : N ≤ M) (hcyc : IsCyclic M Ω) (htr : IsTracial M Ω)
    (b : Fin n → K →L[ℂ] K) (hb : ∀ i, b i ∈ M)
    (hgen : ∀ x ∈ M, ∃ a : Fin n → K →L[ℂ] K, (∀ i, a i ∈ N) ∧ ∑ i, a i * b i = x)
    (hB : ∀ T ∈ N.commutant, ∃ c ∈ N, ∀ a ∈ N, ⟪T Ω, a Ω⟫_ℂ = ⟪c Ω, a Ω⟫_ℂ)
    (hU : ∀ ζ : Fin n → K,
      (∀ r ∈ M.commutant, ∀ s ∈ M.commutant,
        ∑ i, ⟪ζ i, (r * s) (ζ i)⟫_ℂ = ∑ i, ⟪ζ i, (s * r) (ζ i)⟫_ℂ) →
      ∀ r ∈ M.commutant, ∑ i, ⟪ζ i, r (ζ i)⟫_ℂ = (∑ i, ⟪ζ i, ζ i⟫_ℂ) * ⟪Ω, r Ω⟫_ℂ) :
    ∃ u : Fin n → K →L[ℂ] K, (∀ i, u i ∈ M) ∧ ∀ x ∈ M, ∀ c : Fin n → K →L[ℂ] K,
      (∀ i, c i ∈ N) →
      (∀ i, ∀ a ∈ N, ⟪Ω, (c i * a) Ω⟫_ℂ = ⟪Ω, (star (u i) * x * a) Ω⟫_ℂ) →
      ∑ i, u i * c i = x := by
  have hbal := htr.isBalanced
  have hcyc' := hcyc.commutant hbal
  have hbal' := IsBalanced.commutant hcyc hbal
  have he := expProj_mem_commutant N Ω
  let t : Fin n → K →L[ℂ] K := fun i => rmul M Ω (b i) * expProj N Ω
  have ht : ∀ i, t i ∈ N.commutant := fun i =>
    mul_mem (commutant_le_commutant hNM (rmul_mem_commutant hcyc hbal (hb i))) he
  have hinj : ∀ v, (∀ i, star (t i) v = 0) → v = 0 := by
    intro v hv
    have h0 : ∀ x ∈ M, ⟪v, x Ω⟫_ℂ = ⟪(0 : K), x Ω⟫_ℂ := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := hgen x hx
      rw [inner_zero_left, sum_apply, inner_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : (a i * b i) Ω = t i (a i Ω) := by
        show _ = (rmul M Ω (b i) * expProj N Ω) (a i Ω)
        rw [mul_apply_eq_comp, mul_apply_eq_comp, expProj_apply_of_mem (ha i),
          rmul_apply hcyc hbal (hb i) (hNM (ha i))]
      rw [this, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, hv i, inner_zero_left]
    exact hcyc.eq_of_forall_inner h0
  obtain ⟨R, V, hRinj, hV, hRV, hsum⟩ := VonNeumannAlgebra.exists_frame N.commutant t ht hinj
  have hVe : ∀ i, V i * expProj N Ω = V i := fun i => by
    refine VonNeumannAlgebra.eq_of_mul_eq_mul_of_injective hRinj ?_
    rw [← mul_assoc, hRV i]
    show rmul M Ω (b i) * expProj N Ω * expProj N Ω = rmul M Ω (b i) * expProj N Ω
    rw [mul_assoc, expProj_mul_self]
  have hbd : ∀ j, IsBoundedVector M.commutant Ω (V j Ω) := by
    intro j
    refine ⟨‖V j‖ * Real.sqrt (∑ i, ‖V i Ω‖ ^ 2), fun r hr => ?_⟩
    have h := norm_apply_frame_sq_le hNM hcyc htr hB hU hV hVe hsum j hr
    have hC : 0 ≤ ∑ i, ‖V i Ω‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    calc ‖r (V j Ω)‖ ^ 2 ≤ ‖V j‖ ^ 2 * (∑ i, ‖V i Ω‖ ^ 2) * ‖r Ω‖ ^ 2 := h
      _ = (‖V j‖ * Real.sqrt (∑ i, ‖V i Ω‖ ^ 2) * ‖r Ω‖) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hC]
  have hex : ∀ j, ∃ m ∈ M, ∃ r ∈ M.commutant, r Ω = V j Ω ∧ m Ω = r Ω := by
    intro j
    obtain ⟨r, hr, hrV⟩ := (hbd j).exists_mem_apply_eq hcyc' hbal'
    obtain ⟨m, hm, hmr⟩ := exists_mem_apply_eq hcyc hbal hr
    exact ⟨m, hm, r, hr, hrV, hmr⟩
  choose m hm r hr hrV hmr using hex
  have hVr : ∀ j, V j = r j * expProj N Ω := fun j =>
    eq_of_mul_expProj_of_apply_eq (hV j) (mul_mem (commutant_le_commutant hNM (hr j)) he)
      (hVe j) (by rw [mul_assoc, expProj_mul_self])
      (by rw [mul_apply_eq_comp, expProj_self, hrV j])
  refine ⟨fun i => star (m i), fun i => star_mem (hm i), ?_⟩
  intro x hx c hc hcx
  have hstar : star x = ∑ i, star (c i) * m i := by
    have hmem : star x ∈ M.commutant.commutant := by
      rw [M.commutant_commutant]
      exact star_mem hx
    have hmem' : ∑ i, star (c i) * m i ∈ M.commutant.commutant := by
      rw [M.commutant_commutant]
      exact sum_mem fun i _ => mul_mem (star_mem (hNM (hc i))) (hm i)
    refine hcyc'.eq_of_apply_eq hmem hmem' ?_
    have h1 : star x Ω = (∑ i, V i * star (V i)) (star x Ω) := by
      rw [hsum, one_apply_eq_self]
    rw [h1, sum_apply, sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : star (V i) (star x Ω) = star (c i) Ω := by
      rw [hVr i, star_mul, star_expProj, mul_apply_eq_comp]
      have h3 : star (r i) (star x Ω) = star x (star (m i) Ω) := by
        rw [← mul_apply_eq_comp,
          ← VonNeumannAlgebra.mem_commutant_iff.mp (star_mem (hr i)) (star x) (star_mem hx),
          mul_apply_eq_comp, star_apply_eq_of_apply_eq hcyc htr (hr i) (hm i) (hmr i).symm]
      rw [h3]
      refine expProj_apply_eq (star_mem (hc i)) fun a ha => ?_
      have e1 : ⟪star (c i) Ω, a Ω⟫_ℂ = ⟪Ω, (c i * a) Ω⟫_ℂ := by
        rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left]
      have e2 : ⟪star x (star (m i) Ω), a Ω⟫_ℂ = ⟪Ω, (m i * x * a) Ω⟫_ℂ := by
        rw [mul_apply_eq_comp, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left]
      have e3 := hcx i a ha
      simp only [star_star] at e3
      rw [e1, e2, e3]
    rw [mul_apply_eq_comp, h2, hVr i, mul_apply_eq_comp,
      expProj_apply_of_mem (star_mem (hc i)), ← mul_apply_eq_comp,
      ← VonNeumannAlgebra.mem_commutant_iff.mp (hr i) (star (c i)) (star_mem (hNM (hc i))),
      mul_apply_eq_comp, ← hmr i, mul_apply_eq_comp]
  have h := congrArg star hstar
  rw [star_star, star_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_mul, star_star]

end main

end TracialVector
