/-
A flux through a box of commuting projections with a hole.
-/
import Canon.Lemmas.Quantum.CommutingProjector.Charge
import Canon.Lemmas.Quantum.CommutingProjector.FluxPump
import Canon.Lemmas.Quantum.Lattice.IncludeOp
import Canon.Analysis.CStarAlgebra.State
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# A flux through a box with a hole

In a finite box of commuting projections of range `r`, each keeping the charge of its sites, the
terms reaching above the height `-L` are rotated by the charge of the half plane `0 ≤ c₁`, and no
term meets a hole where the half line ends. The rotated and the untouched terms then commute, so
their sum is a periodic path of Hamiltonians of integer spectrum: threading the flux pumps no
charge across `c₂ = 0`.

* `CommutingProjector.norm_le_of_fluxBox`: the estimate.
* `CommutingProjector.traceCLM`: the trace of operators of a finite volume, with its properties.
-/

open Finset LatticeDynamics ComplexOrder

namespace CommutingProjector

variable {V κ : Type*} [DecidableEq V] [DecidableEq κ] {B : Type*} [CStarAlgebra B] [Nontrivial B]

/-- **No charge is pumped through a box.** In a local net let `Λ` be a box of charges with integer
spectrum, and `sUp`, `sDown` two families of commuting projections of range `r` inside it, all
keeping the charge of their sites and off the hole at height `-L`, those of `sUp` reaching above
`-L` and those of `sDown` not. If the flux response of `sUp` is within `ε` of `σ` in every state
with the ground state inequality for the observables above `-L`, then `‖σ‖ ≤ ε`. -/
theorem norm_le_of_fluxBox {P : Finset V → StarSubalgebra ℂ B} (hP : IsLocalNet P)
    (τ : B →L[ℂ] ℂ) (hτ : ∀ x y, τ (x * y) = τ (y * x)) (hpos : ∀ x, 0 ≤ τ (star x * x))
    (hfaith : ∀ x, τ (star x * x) = 0 → x = 0) {q : V → B} (hmem : ∀ j, q j ∈ P {j})
    (hq : ∀ j, IsSelfAdjoint (q j)) (hz : ∀ j, ∀ z ∈ spectrum ℂ (q j), ∃ n : ℤ, z = n)
    {c₁ c₂ : V → ℤ} {r L : ℤ} (hr : 0 ≤ r) (hL : r < L) {Λ : Finset V} {S : κ → Finset V}
    {p : κ → B} (hp : ∀ i, IsStarProjection (p i)) (hpS : ∀ i, p i ∈ P (S i))
    (hc : ∀ i j, Commute (p i) (p j)) (hQ : ∀ i, Commute (chargeSum q (S i)) (p i))
    {sUp sDown : Finset κ} (hsub : ∀ i ∈ sUp ∪ sDown, S i ⊆ Λ)
    (hd₁ : ∀ i ∈ sUp ∪ sDown, ∀ x ∈ S i, ∀ y ∈ S i, |c₁ x - c₁ y| ≤ r)
    (hd₂ : ∀ i ∈ sUp ∪ sDown, ∀ x ∈ S i, ∀ y ∈ S i, |c₂ x - c₂ y| ≤ r)
    (hhole : ∀ i ∈ sUp ∪ sDown, ∀ x ∈ S i, 3 * r < |c₁ x| ∨ 3 * r < |c₂ x + L|)
    (hup : ∀ i ∈ sUp, ∃ x ∈ S i, -L < c₂ x) (hdown : ∀ i ∈ sDown, ∀ x ∈ S i, c₂ x ≤ -L)
    {σ : ℂ} {ε : ℝ}
    (h : ∀ ω : B →ₗ[ℂ] ℂ, CStarAlgebra.IsState ω →
      (∀ Y : Finset V, (∀ x ∈ Y, -L < c₂ x) → ∀ y ∈ P Y,
        0 ≤ ω (star y * ((∑ i ∈ sUp, p i) * y - y * ∑ i ∈ sUp, p i))) →
      ‖ω (fluxResponse sUp.card (∑ i ∈ sUp, p i) (chargeSum q (Λ.filter fun x => 0 ≤ c₁ x))
        (chargeSum q (Λ.filter fun x => c₂ x < 0))) - σ‖ ≤ ε) :
    ‖σ‖ ≤ ε := by
  classical
  set X₁ := Λ.filter fun x => 0 ≤ c₁ x
  set D := Λ.filter fun x => c₂ x < 0
  set Q₁ := chargeSum q X₁
  set Q := chargeSum q D
  have hsa : IsSelfAdjoint Q₁ := isSelfAdjoint_chargeSum hq X₁
  set U : ℝ → B := fun t => NormedSpace.exp ((Complex.I * (t : ℂ)) • Q₁)
  have hUexp : ∀ t, U t = star (expPropagator Q₁ t) := fun t => (star_expPropagator hsa t).symm
  have hrot : ∀ t x, U t * x * star (U t) = heisenberg Q₁ t x := fun t x => by
    rw [hUexp, star_star, heisenberg_eq_conj hsa]
  have hUQ : ∀ (t : ℝ) (Z : Finset V), Commute (U t) (chargeSum q Z) := fun t Z => by
    let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ B
    exact ((commute_chargeSum hP hmem X₁ Z).smul_left _).exp_left
  set up : κ → Prop := fun i => ∃ x ∈ S i, -L < c₂ x
  set pt : ℝ → κ → B := fun t i => if up i then heisenberg Q₁ t (p i) else p i
  have hdisj : Disjoint sUp sDown := disjoint_left.2 fun i hi hi' => by
    obtain ⟨x, hx, hx'⟩ := hup i hi
    exact absurd (hdown i hi' x hx) (not_le.2 hx')
  have hptUp : ∀ t, ∀ i ∈ sUp, pt t i = heisenberg Q₁ t (p i) := fun t i hi => if_pos (hup i hi)
  have hptDown : ∀ t, ∀ i ∈ sDown, pt t i = p i := fun t i hi =>
    if_neg fun ⟨x, hx, hx'⟩ => absurd (hdown i hi x hx) (not_le.2 hx')
  have hone : ∀ i ∈ sUp ∪ sDown, ((∀ x ∈ S i, 0 ≤ c₁ x) ∨ ∀ x ∈ S i, c₁ x < 0) →
      S i ⊆ X₁ ∨ Disjoint (S i) X₁ := fun i hi => subset_or_disjoint_filter c₁ (hsub i hi)
  have htwist : ∀ t, ∀ i ∈ sUp ∪ sDown, ∀ j ∈ sUp ∪ sDown, Commute (pt t i) (pt t j) := by
    intro t i hi j hj
    change Commute (if up i then heisenberg Q₁ t (p i) else p i)
      (if up j then heisenberg Q₁ t (p j) else p j)
    convert! commute_twist hP hmem S p up hpS hc hQ X₁ t (i := i) (j := j) ?_
    by_cases hd : Disjoint (S i) (S j)
    · exact .inl hd
    by_cases hij : up i ↔ up j
    · exact .inr (.inl hij)
    refine .inr (.inr ?_)
    have hdown' : ∀ k, ¬ up k → ∀ x ∈ S k, c₂ x ≤ -L := fun k hk x hx =>
      not_lt.1 fun hx' => hk ⟨x, hx, hx'⟩
    by_cases hu : up i
    · obtain ⟨h1, h2⟩ := not_crossing_of_up_ne c₁ c₂ hr (hd₁ i hi) (hd₂ i hi) (hd₁ j hj)
        (hd₂ j hj) (hhole i hi) (hhole j hj) hd hu (hdown' j fun hu' => hij (iff_of_true hu hu'))
      exact ⟨hone i hi h1, hone j hj h2⟩
    · have hu' : up j := by_contra fun hu' => hij (iff_of_false hu hu')
      obtain ⟨h1, h2⟩ := not_crossing_of_up_ne c₁ c₂ hr (hd₁ j hj) (hd₂ j hj) (hd₁ i hi)
        (hd₂ i hi) (hhole j hj) (hhole i hi) (fun hd' => hd hd'.symm) hu' (hdown' i hu)
      exact ⟨hone i hi h2, hone j hj h1⟩
  set Sup := ∑ i ∈ sUp, p i
  set Sdown := ∑ i ∈ sDown, p i
  have hUpt : ∀ t, U t * Sup * star (U t) = ∑ i ∈ sUp, pt t i := fun t => by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact sum_congr rfl fun i hi => (hrot t (p i)).trans (hptUp t i hi).symm
  -- an observable above the height `-L` commutes with the lower terms
  have habove : ∀ (Y : Finset V), (∀ x ∈ Y, -L < c₂ x) → ∀ y ∈ P Y, ∀ t,
      Commute (U t * y * star (U t)) Sdown := fun Y hY y hy t => by
    rw [hrot]
    exact Commute.sum_right _ _ _ fun i hi => hP.commute (disjoint_left.2 fun x hx hx' =>
      absurd (hdown i hi x hx') (not_le.2 (hY x hx))) _ (heisenberg_chargeSum_mem hP hmem hy t) _
      (hpS i)
  have hsaSum : ∀ s : Finset κ, IsSelfAdjoint (∑ i ∈ s, p i) := fun s =>
    Finset.sum_induction p IsSelfAdjoint (fun _ _ => IsSelfAdjoint.add) (IsSelfAdjoint.zero B)
      fun i _ => (hp i).isSelfAdjoint
  refine norm_le_of_flux τ hτ hpos hfaith (U := U) (Sdown := Sdown) (T := 2 * Real.pi)
    (N := (sUp ∪ sDown).card) Real.two_pi_pos hsa (fun t => ?_) (fun t => ?_)
    (fun t => hUQ t X₁) (fun t => hUQ t D) ?_ (hsaSum sUp) (hsaSum sDown)
    (aeval_fallPoly_sum sUp p (fun i _ => (hp i).isIdempotentElem) fun i _ j _ => hc i j)
    (fun t => ?_) (fun t => ?_) ?_ (fun t => ?_) ?_
  · have hfun : U = fun s : ℝ => NormedSpace.exp (s • (Complex.I • Q₁)) := funext fun s => by
      rw [← Complex.coe_smul, smul_smul, mul_comm]
    simp only [hfun]
    refine (hasDerivAt_exp_smul_const' (Complex.I • Q₁) t).congr_deriv ?_
    rw [smul_mul_assoc]
  · rw [hUexp]
    exact Unitary.star_mem (expPropagator_mem_unitary hsa t)
  · simp only [U]
    rw [exp_two_pi_chargeSum hP hmem hq hz X₁, Complex.ofReal_zero, mul_zero, zero_smul,
      NormedSpace.exp_zero]
  · have hsum : U t * Sup * star (U t) + Sdown = ∑ i ∈ sUp ∪ sDown, pt t i := by
      rw [sum_union hdisj, hUpt, sum_congr rfl (hptDown t)]
    rw [hsum]
    refine aeval_fallPoly_sum _ (pt t) (fun i _ => ?_) (htwist t)
    by_cases hu : up i
    · simp only [pt, if_pos hu]
      exact (isStarProjection_heisenberg hsa (hp i) t).isIdempotentElem
    · simp only [pt, if_neg hu]
      exact (hp i).isIdempotentElem
  · rw [hUpt]
    refine Commute.sum_left _ _ _ fun i hi => Commute.sum_right _ _ _ fun j hj => ?_
    rw [← hptDown t j hj]
    exact htwist t i (mem_union_left _ hi) j (mem_union_right _ hj)
  · refine Commute.sum_left _ _ _ fun i hi =>
      (commute_chargeSum_of_not_crossing hP hmem (hpS i) (hQ i) (.inl fun x hx => ?_)).symm
    exact mem_filter.2 ⟨hsub i (mem_union_right _ hi) hx, by linarith [hdown i hi x hx]⟩
  · have hx : Sup * Q - Q * Sup = ∑ i ∈ sUp, (p i * Q - Q * p i) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← sum_sub_distrib]
    rw [hx, Finset.mul_sum, Finset.sum_mul]
    refine Commute.sum_left _ _ _ fun i hi => ?_
    by_cases hcross : S i ⊆ D ∨ Disjoint (S i) D
    · rw [(commute_chargeSum_of_not_crossing hP hmem (hpS i) (hQ i) hcross).eq, sub_self, mul_zero,
        zero_mul]
      exact Commute.zero_left _
    · obtain ⟨hnsub, -⟩ := not_or.1 hcross
      obtain ⟨u, hu, hu'⟩ := Finset.not_subset.1 hnsub
      have hu0 : 0 ≤ c₂ u := not_lt.1 fun hlt =>
        hu' (mem_filter.2 ⟨hsub i (mem_union_left _ hi) hu, hlt⟩)
      refine habove (S i) (fun x hx' => ?_) _ ?_ t
      · linarith [(abs_le.1 (hd₂ i (mem_union_left _ hi) u hu x hx')).2]
      · have hloc : p i * Q - Q * p i
            = p i * chargeSum q (D ∩ S i) - chargeSum q (D ∩ S i) * p i := by
          rw [← neg_sub (Q * p i), commutator_chargeSum_inter hP hmem (hpS i), neg_sub]
        rw [hloc]
        exact sub_mem (mul_mem (hpS i) (hP.mono inter_subset_right (chargeSum_mem hP hmem _)))
          (mul_mem (hP.mono inter_subset_right (chargeSum_mem hP hmem _)) (hpS i))
  · exact fun ω h1 hpos' hω => h ω ⟨hpos', h1⟩ fun Y hY y hy => hω y (habove Y hY y hy)

section Trace

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The trace of the operators of a finite-dimensional space, as a continuous functional. -/
noncomputable def traceCLM :
    (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    (Matrix.traceLinearMap n ℂ ℂ ∘ₗ
      ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm.toAlgEquiv.toLinearEquiv :
        (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) →ₗ[ℂ] Matrix n n ℂ))

/-- The trace is that of the matrix in the standard basis. -/
theorem traceCLM_apply (x : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :
    traceCLM x = ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm x).trace := rfl

/-- The trace is cyclic. -/
theorem traceCLM_mul_comm (x y : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :
    traceCLM (x * y) = traceCLM (y * x) := by
  rw [traceCLM_apply, traceCLM_apply, map_mul, map_mul, Matrix.trace_mul_comm]

/-- The trace is positive. -/
theorem traceCLM_nonneg (x : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :
    0 ≤ traceCLM (star x * x) := by
  rw [traceCLM_apply, map_mul, map_star, Matrix.star_eq_conjTranspose]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg

/-- The trace is faithful. -/
theorem eq_zero_of_traceCLM_eq_zero {x : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n}
    (h : traceCLM (star x * x) = 0) : x = 0 := by
  rw [traceCLM_apply, map_mul, map_star, Matrix.star_eq_conjTranspose,
    Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at h
  exact (map_eq_zero_iff _ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm.injective).1 h

end Trace

end CommutingProjector
