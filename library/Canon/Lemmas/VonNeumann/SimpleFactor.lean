import Canon.Subfactor.Factor
import Canon.Lemmas.VonNeumann.Comparison
import Canon.Lemmas.VonNeumann.Trace
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.Algebra.Central.Defs

/-!
# A factor with a trace is a central simple algebra

For a von Neumann algebra `M` on `H` that is a factor and has a trace (`VonNeumannAlgebra.IsTrace`),
in particular for a factor of type II₁, the complex algebra of the operators in `M` has no
two-sided ideals besides zero and itself, and its centre is the scalars.

* `VonNeumannAlgebra.IsFactorB.one_mem_of_isTrace`: the statement on sets of operators.
* `VonNeumannAlgebra.IsFactorB.isSimpleRing`, `VonNeumannAlgebra.IsFactorB.isCentral`: the ring
  `↥M.toSubalgebra` is simple, and central over `ℂ`.
* `VonNeumannAlgebra.IsIIOneFactor.isSimpleRing`, `VonNeumannAlgebra.IsIIOneFactor.isCentral`:
  the case of a factor of type II₁.
* `VonNeumannAlgebra.IsIIOneFactor.isSimpleRing_comap`: a factor of type II₁ inside a larger
  von Neumann algebra `M`, as a subalgebra of the operators of `M`.
-/

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ}

/-- A trace is positive on the nonzero projections of `M`. -/
theorem IsTrace.re_pos_of_isStarProjection (hτ : M.IsTrace τ) {e : H →L[ℂ] H} (he : e ∈ M)
    (hproj : IsStarProjection e) (hne : e ≠ 0) : 0 < (τ e).re := by
  obtain ⟨⟨ξ, hξ, hsum⟩, -, -, hfaith⟩ := hτ
  have hee : star e * e = e := by
    rw [hproj.isSelfAdjoint.star_eq, hproj.isIdempotentElem.eq]
  have hterm : ∀ n, inner ℂ (ξ n) (e (ξ n)) = ((‖e (ξ n)‖ ^ 2 : ℝ) : ℂ) := by
    intro n
    have h1 : inner ℂ (ξ n) (e (ξ n)) = inner ℂ (e (ξ n)) (e (ξ n)) := by
      conv_lhs => rw [← hee]
      rw [ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
        ContinuousLinearMap.adjoint_inner_right]
    rw [h1, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hτe : τ e = ((∑' n, ‖e (ξ n)‖ ^ 2 : ℝ) : ℂ) := by
    rw [hsum e he, Complex.ofReal_tsum]
    exact tsum_congr hterm
  have hnonneg : 0 ≤ ∑' n, ‖e (ξ n)‖ ^ 2 := tsum_nonneg (fun n => by positivity)
  have hne0 : τ e ≠ 0 := by
    intro h0
    apply hne
    apply hfaith e he
    rw [hee, h0]
  rw [hτe, Complex.ofReal_re]
  refine lt_of_le_of_ne hnonneg (fun h => hne0 ?_)
  rw [hτe, ← h, Complex.ofReal_zero]

/-- A factor with a trace is algebraically simple: a set of operators that is closed under
addition and under multiplication by `M` on both sides, and that holds a nonzero element of `M`,
contains the identity. -/
theorem IsFactorB.one_mem_of_isTrace (hM : M.IsFactorB) (hτ : M.IsTrace τ)
    (I : Set (H →L[ℂ] H)) (hIadd : ∀ x ∈ I, ∀ y ∈ I, x + y ∈ I)
    (hIl : ∀ m ∈ M, ∀ x ∈ I, m * x ∈ I) (hIr : ∀ m ∈ M, ∀ x ∈ I, x * m ∈ I)
    (hIne : ∃ x ∈ I, x ∈ M ∧ x ≠ 0) : (1 : H →L[ℂ] H) ∈ I := by
  refine one_mem_of_isFactor_of_trace M hM (fun x => (τ x).re) ?_ ?_ ?_ I hIadd hIl hIr hIne
  · intro x hx y hy
    rw [hτ.map_add hx hy, Complex.add_re]
  · intro x hx
    rw [hτ.2.2.1 (star x) (star_mem hx) x hx]
  · intro e he hproj hne
    exact hτ.re_pos_of_isStarProjection he hproj hne

/-- The operators of a factor with a trace form a simple ring. -/
theorem IsFactorB.isSimpleRing (hM : M.IsFactorB) (hτ : M.IsTrace τ) :
    IsSimpleRing ↥M.toSubalgebra := by
  have hnt : Nontrivial ↥M.toSubalgebra := by
    refine ⟨⟨1, 0, fun h => ?_⟩⟩
    have h1 : (1 : H →L[ℂ] H) = 0 := congrArg Subtype.val h
    have h2 := hτ.2.1
    rw [h1, hτ.1.choose_spec.2 0 (zero_mem M)] at h2
    simp at h2
  refine IsSimpleRing.of_eq_bot_or_eq_top (fun I => ?_)
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · right
    obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
      by_contra hcon
      apply hI
      rw [eq_bot_iff]
      intro x hx
      by_contra hx0
      exact hcon ⟨x, hx, hx0⟩
    have h1 : (1 : H →L[ℂ] H) ∈
        {y : H →L[ℂ] H | ∃ hy : y ∈ M.toSubalgebra, (⟨y, hy⟩ : ↥M.toSubalgebra) ∈ I} := by
      refine hM.one_mem_of_isTrace hτ _ ?_ ?_ ?_ ?_
      · rintro a ⟨ha, haI⟩ b ⟨hb, hbI⟩
        exact ⟨add_mem ha hb, I.add_mem haI hbI⟩
      · rintro m hm a ⟨ha, haI⟩
        exact ⟨mul_mem (show m ∈ M.toSubalgebra from hm) ha, I.mul_mem_left ⟨m, hm⟩ _ haI⟩
      · rintro m hm a ⟨ha, haI⟩
        exact ⟨mul_mem ha (show m ∈ M.toSubalgebra from hm), I.mul_mem_right _ ⟨m, hm⟩ haI⟩
      · exact ⟨x, ⟨x.2, hxI⟩, x.2, fun h => hx0 (Subtype.ext h)⟩
    obtain ⟨h1M, h1I⟩ := h1
    exact (TwoSidedIdeal.one_mem_iff I).1 h1I

/-- The centre of the ring of operators of a factor is the scalars. -/
theorem IsFactorB.isCentral (hM : M.IsFactorB) : Algebra.IsCentral ℂ ↥M.toSubalgebra := by
  constructor
  intro z hz
  rw [Subalgebra.mem_center_iff] at hz
  have hcomm : (z : H →L[ℂ] H) ∈ M.commutant := by
    rw [mem_commutant_iff]
    intro g hg
    exact congrArg Subtype.val (hz ⟨g, hg⟩)
  obtain ⟨c, hc⟩ := hM z z.2 hcomm
  rw [Algebra.mem_bot]
  refine ⟨c, Subtype.ext ?_⟩
  rw [hc]
  simp [Algebra.algebraMap_eq_smul_one]

/-- The operators of a factor of type II₁ form a simple ring. -/
theorem IsIIOneFactor.isSimpleRing (hM : M.IsIIOneFactor) : IsSimpleRing ↥M.toSubalgebra := by
  obtain ⟨hfac, -, τ, hτ⟩ := hM
  exact hfac.isSimpleRing hτ

/-- The centre of the ring of operators of a factor of type II₁ is the scalars. -/
theorem IsIIOneFactor.isCentral (hM : M.IsIIOneFactor) : Algebra.IsCentral ℂ ↥M.toSubalgebra :=
  hM.1.isCentral

/-- A factor `N` of type II₁ inside a von Neumann algebra `M`, as a subalgebra of the operators of
`M`, is a simple ring. -/
theorem IsIIOneFactor.isSimpleRing_comap {N : VonNeumannAlgebra H} (hN : N.IsIIOneFactor)
    (hNM : N ≤ M) : IsSimpleRing ↥(Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) := by
  have h1 : IsSimpleRing ↥N.toSubalgebra := hN.isSimpleRing
  exact IsSimpleRing.of_ringEquiv
    ({ toFun := fun x => ⟨⟨x.1, hNM x.2⟩, x.2⟩
       invFun := fun y => ⟨y.1.1, y.2⟩
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl
       map_mul' := fun _ _ => rfl
       map_add' := fun _ _ => rfl } :
      ↥N.toSubalgebra ≃+* ↥(Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)) h1

end VonNeumannAlgebra
