import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Separability of sequence spaces and of operator algebras in norm

* `OperatorSeparability.separableSpace_lp`, `OperatorSeparability.not_separableSpace_lp`: the
  Hilbert space `ℓ²(ι)` is separable for countable `ι` and not separable for uncountable `ι`.
* `OperatorSeparability.not_separableSpace_clm_of_orthonormal`: on a Hilbert space with an
  orthonormal sequence, the bounded operators are not separable for the operator norm.
-/

open scoped InnerProductSpace

namespace OperatorSeparability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Spaces with an orthonormal sequence -/

/-- The bounded operators on a Hilbert space with an orthonormal sequence are not separable for
the operator norm: the projections onto the closed spans of subfamilies are at mutual distance
at least `1`. -/
theorem not_separableSpace_clm_of_orthonormal {e : ℕ → H} (he : Orthonormal ℂ e) :
    ¬ TopologicalSpace.SeparableSpace (H →L[ℂ] H) := by
  intro hsep
  let K : Set ℕ → Submodule ℂ H := fun S => (Submodule.span ℂ (e '' S)).topologicalClosure
  have hcomplete : ∀ S, CompleteSpace (K S) := fun S =>
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let P : Set ℕ → (H →L[ℂ] H) := fun S => (K S).starProjection
  have hmem : ∀ (S : Set ℕ) (i : ℕ), i ∈ S → P S (e i) = e i := by
    intro S i hi
    exact Submodule.starProjection_eq_self_iff.mpr
      (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, hi, rfl⟩))
  have hnotMem : ∀ (S : Set ℕ) (i : ℕ), i ∉ S → P S (e i) = 0 := by
    intro S i hi
    refine (Submodule.starProjection_apply_eq_zero_iff (K S)).mpr ?_
    rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      exact he.2 (fun hji => hi (hji ▸ hj))
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
  have hdist : ∀ S T : Set ℕ, S ≠ T → 1 ≤ dist (P S) (P T) := by
    intro S T hST
    have hex : ∃ i, (i ∈ S ∧ i ∉ T) ∨ (i ∈ T ∧ i ∉ S) := by
      by_contra hcon
      refine hST (Set.ext fun i => ?_)
      constructor
      · intro hi
        by_contra hiT
        exact hcon ⟨i, Or.inl ⟨hi, hiT⟩⟩
      · intro hi
        by_contra hiS
        exact hcon ⟨i, Or.inr ⟨hi, hiS⟩⟩
    obtain ⟨i, hi⟩ := hex
    have hnorm : ‖(P S - P T) (e i)‖ = 1 := by
      rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [sub_apply, hmem S i h1, hnotMem T i h2, sub_zero, he.1 i]
      · rw [sub_apply, hmem T i h1, hnotMem S i h2, zero_sub, norm_neg, he.1 i]
    have hle := (P S - P T).le_opNorm (e i)
    rw [hnorm, he.1 i, mul_one] at hle
    rwa [dist_eq_norm]
  have hdisj : Pairwise (Function.onFun Disjoint
      (fun S : Set ℕ => Metric.ball (P S) (1 / 2))) := by
    intro S T hST
    refine Metric.ball_disjoint_ball ?_
    have := hdist S T hST
    linarith
  have hcount : Countable (Set ℕ) := hdisj.countable_of_isOpen_disjoint
    (fun S => Metric.isOpen_ball) (fun S => ⟨_, Metric.mem_ball_self (by norm_num)⟩)
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f hf

/-! ### The sequence space `ℓ²(ι)` -/

/-- The coordinate vectors of `ℓ²(ι)` are orthonormal. -/
theorem orthonormal_single (ι : Type*) [DecidableEq ι] :
    Orthonormal ℂ (fun i : ι => (lp.single 2 i (1 : ℂ) : lp (fun _ : ι => ℂ) 2)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [lp.inner_single_left]
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, lp.single_apply_self, inner_self_eq_norm_sq_to_K, norm_one]
    norm_num
  · rw [if_neg h, lp.single_apply_ne _ _ _ h, inner_zero_right]

/-- The Hilbert space `ℓ²(ι)` over a countable index set is separable. -/
instance separableSpace_lp (ι : Type*) [Countable ι] :
    TopologicalSpace.SeparableSpace (lp (fun _ : ι => ℂ) 2) := by
  classical
  have hfact : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩
  let e : ι → lp (fun _ : ι => ℂ) 2 := fun i => lp.single 2 i (1 : ℂ)
  have hsep : TopologicalSpace.IsSeparable
      (closure (Submodule.span ℂ (Set.range e) : Set (lp (fun _ : ι => ℂ) 2))) :=
    ((Set.countable_range e).isSeparable.span (R := ℂ)).closure
  refine TopologicalSpace.isSeparable_univ_iff.mp (hsep.mono fun f _ => ?_)
  have hsum := lp.hasSum_single (p := 2) (by norm_num) f
  refine mem_closure_of_tendsto hsum (Filter.Eventually.of_forall fun s => ?_)
  refine Submodule.sum_mem _ fun i _ => ?_
  have hsmul : (lp.single 2 i (f i) : lp (fun _ : ι => ℂ) 2) = f i • e i := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [hsmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The Hilbert space `ℓ²(ι)` over an uncountable index set is not separable. -/
theorem not_separableSpace_lp (ι : Type*) [Uncountable ι] :
    ¬ TopologicalSpace.SeparableSpace (lp (fun _ : ι => ℂ) 2) := by
  classical
  intro hsep
  let e : ι → lp (fun _ : ι => ℂ) 2 := fun i => lp.single 2 i (1 : ℂ)
  have hdist : ∀ i j : ι, i ≠ j → 1 ≤ dist (e i) (e j) := by
    intro i j hij
    rw [dist_eq_norm]
    have h := lp.norm_apply_le_norm (p := 2) (by norm_num) (e i - e j) i
    have hval : (e i - e j) i = 1 := by
      rw [lp.coeFn_sub, Pi.sub_apply, lp.single_apply_self, lp.single_apply_ne _ _ _ hij,
        sub_zero]
    rwa [hval, norm_one] at h
  have hdisj : Pairwise (Function.onFun Disjoint (fun i : ι => Metric.ball (e i) (1 / 2))) := by
    intro i j hij
    refine Metric.ball_disjoint_ball ?_
    have := hdist i j hij
    linarith
  have hcount := hdisj.countable_of_isOpen_disjoint (fun i => Metric.isOpen_ball)
    (fun i => ⟨_, Metric.mem_ball_self (by norm_num)⟩)
  exact not_countable hcount

end OperatorSeparability
