/-
A function on classes of representations that measures the distance from the reducible ones.
-/
import Canon.Lemmas.SU2Rep.LocusTangent
import Canon.Lemmas.Walker.Stability.Isolated

/-!
# Distance from the reducible representations

The irreducible representations of a finitely generated group `G` in `SU(2)` form a space that is
not compact; its end consists of the neighbourhoods of the reducible ones.  The function
`commutatorDefect x`, for a finite family `x` of generators, is smooth on the space of irreducible
classes, positive there, and zero on the reducible classes.

## Main definition

* `ComparisonTheorems.Walker.commutatorDefect x`

## Main results

* `ComparisonTheorems.Walker.commutatorDefect_mk`: it is the sum of the squares of the coordinates of the
  matrices `ρ (x i) * ρ (x j) - ρ (x j) * ρ (x i)`.
* `ComparisonTheorems.Walker.commutatorDefect_pos`, `ComparisonTheorems.Walker.contMDiff_commutatorDefect`
* `ComparisonTheorems.Walker.isCompact_setOf_le_commutatorDefect`: it tends to `0` only at the end.
-/

open Matrix SU2Rep Set
open scoped Manifold ContDiff commutatorElement

noncomputable section

namespace ComparisonTheorems.Walker

variable {G ι : Type*} [Group G] [Fintype ι]

/-- The sum of the numbers `2 - tr (ρ ⁅x i, x j⁆)` for the representations `ρ` of a class: it
vanishes when the matrices `ρ (x i)` commute. -/
def commutatorDefect (x : ι → G) (z : RepSpace G) : ℝ :=
  ∑ p : ι × ι, (2 - RepSpace.trace ⁅x p.1, x p.2⁆ z)

/-- The trace of a commutator in `SU(2)` is `2` minus the square of the length of `A B - B A`. -/
theorem two_sub_re_trace_commutator (A B : specialUnitaryGroup (Fin 2) ℂ) :
    2 - (⁅A, B⁆.1.trace).re = ∑ e, su2CoordLin e (A.1 * B.1 - B.1 * A.1) ^ 2 := by
  have hC : ⁅A, B⁆ = (A * B) * (B * A)⁻¹ := by group
  have hr : ((A * B).1 0 0).re = ((B * A).1 0 0).re := by
    have h := congrArg Complex.re (Matrix.trace_mul_comm A.1 B.1)
    change ((A * B).1.trace).re = ((B * A).1.trace).re at h
    rw [re_trace_su2, re_trace_su2] at h
    linarith
  have hn : ∀ P : specialUnitaryGroup (Fin 2) ℂ,
      (P.1 0 0).re ^ 2 + (P.1 0 0).im ^ 2 + (P.1 0 1).re ^ 2 + (P.1 0 1).im ^ 2 = 1 := fun P => by
    obtain ⟨-, -, h⟩ := (mem_specialUnitaryGroup_fin_two_iff P.1).1 P.2
    have h' : Complex.normSq (P.1 0 0) + Complex.normSq (P.1 0 1) = 1 := by exact_mod_cast h
    rw [Complex.normSq_apply, Complex.normSq_apply] at h'
    linarith
  have h1 := hn (A * B)
  have h2 := hn (B * A)
  have ht : (⁅A, B⁆.1 0 0).re = ((A * B).1 0 0).re * ((B * A).1 0 0).re +
      ((A * B).1 0 0).im * ((B * A).1 0 0).im + ((A * B).1 0 1).re * ((B * A).1 0 1).re +
        ((A * B).1 0 1).im * ((B * A).1 0 1).im := by
    have hinv : (B * A)⁻¹.1 = star (B * A).1 := rfl
    rw [hC, Submonoid.coe_mul, hinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
      Matrix.star_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hs : A.1 * B.1 - B.1 * A.1 = (A * B).1 - (B * A).1 := rfl
  have hc : ∑ e, su2CoordLin e ((A * B).1 - (B * A).1) ^ 2 =
      (((A * B).1 0 0).im - ((B * A).1 0 0).im) ^ 2 +
        (((A * B).1 0 1).re - ((B * A).1 0 1).re) ^ 2 +
          (((A * B).1 0 1).im - ((B * A).1 0 1).im) ^ 2 := by
    rw [Fin.sum_univ_three]
    rfl
  rw [re_trace_su2, ht, hs, hc]
  rw [← hr] at h2 ⊢
  linear_combination -h1 - h2

/-- The defect is the sum of the squares of the coordinates of the matrices
`ρ (x i) * ρ (x j) - ρ (x j) * ρ (x i)`. -/
theorem commutatorDefect_mk (x : ι → G) (ρ : G →* specialUnitaryGroup (Fin 2) ℂ) :
    commutatorDefect x (RepSpace.mk ρ) = ∑ p : ι × ι, ∑ e, su2CoordLin e
      ((ρ (x p.1)).1 * (ρ (x p.2)).1 - (ρ (x p.2)).1 * (ρ (x p.1)).1) ^ 2 :=
  Finset.sum_congr rfl fun p _ => by
    rw [← two_sub_re_trace_commutator, ← map_commutatorElement]
    rfl

/-- The defect is continuous. -/
theorem continuous_commutatorDefect (x : ι → G) : Continuous (commutatorDefect x) :=
  continuous_finsetSum _ fun _ _ => continuous_const.sub (continuous_repSpaceTrace _)

/-- The defect is smooth on the irreducible locus. -/
theorem contMDiff_commutatorDefect {n : ℕ} [HasTraceCharts G n] (x : ι → G) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun z : irreducibleLocus G => commutatorDefect x z.1 :=
  contMDiff_finsetSum fun p _ => contMDiff_const.sub
    (((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.contMDiff).comp
      (contMDiff_traceCoord_locus (n := n) fun _ : Fin 1 => ⁅x p.1, x p.2⁆))

/-- For generators `x` the defect is positive on irreducible classes. -/
theorem commutatorDefect_pos {x : ι → G} (hx : Subgroup.closure (range x) = ⊤) {z : RepSpace G}
    (hz : z ∈ irreducibleLocus G) : 0 < commutatorDefect x z := by
  obtain ⟨ρ, rfl, hρ⟩ := hz
  have hnn : ∀ p ∈ (Finset.univ : Finset (ι × ι)),
      0 ≤ 2 - RepSpace.trace ⁅x p.1, x p.2⁆ (RepSpace.mk ρ) := fun p _ =>
    sub_nonneg.2 (re_trace_le_two _)
  refine (Finset.sum_nonneg hnn).lt_of_ne fun h => ?_
  have hc : ∀ i j, Commute (ρ (x i)) (ρ (x j)) := fun i j => by
    have h1 := sub_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg hnn).1 h.symm (i, j)
      (Finset.mem_univ _))
    have h2 : ρ ⁅x i, x j⁆ = 1 := eq_one_of_re_trace_eq_two h1.symm
    rwa [map_commutatorElement, commutatorElement_eq_one_iff_commute] at h2
  -- a matrix that commutes with the images of the generators commutes with all images
  have hall : ∀ A, (∀ i, Commute A (ρ (x i))) → ∀ γ, Commute A (ρ γ) := fun A hA γ => by
    have h1 : Subgroup.closure (range x) ≤ (Subgroup.centralizer {A}).comap ρ :=
      (Subgroup.closure_le _).2 (range_subset_iff.2 fun i =>
        Subgroup.mem_centralizer_singleton_iff.2 (hA i).symm)
    have h2 : γ ∈ (Subgroup.centralizer {A}).comap ρ := h1 (hx ▸ Subgroup.mem_top γ)
    exact (Subgroup.mem_centralizer_singleton_iff.1 h2).symm
  obtain ⟨γ, δ, hne⟩ := (forall_invariant_iff_exists_not_commute ρ).1 hρ
  exact hne (hall _ (fun i => (hall _ (fun j => hc i j) γ).symm) δ)

/-- The defect vanishes on reducible classes. -/
theorem commutatorDefect_eq_zero (x : ι → G) {z : RepSpace G} (hz : z ∉ irreducibleLocus G) :
    commutatorDefect x z = 0 := by
  obtain ⟨ρ, rfl⟩ := Quotient.exists_rep z
  have hρ : ∀ γ δ, Commute (ρ γ) (ρ δ) := by
    by_contra h
    simp only [not_forall] at h
    exact hz ⟨ρ, rfl, (forall_invariant_iff_exists_not_commute ρ).2 h⟩
  refine Finset.sum_eq_zero fun p _ => sub_eq_zero.2 ?_
  have h1 : ρ ⁅x p.1, x p.2⁆ = 1 := by
    rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact hρ _ _
  change 2 = ((ρ ⁅x p.1, x p.2⁆).1.trace).re
  simp [h1]

/-- The defect tends to `0` only at the end of the irreducible locus. -/
theorem isCompact_setOf_le_commutatorDefect (x : ι → G) {ε : ℝ} (hε : 0 < ε) :
    IsCompact {z : irreducibleLocus G | ε ≤ commutatorDefect x z.1} := by
  let _ := homTopology G
  have : CompactSpace (RepSpace G) := compactSpace_quotient isInducing_homTopology (conjSetoid G)
  rw [Subtype.isCompact_iff]
  convert (isClosed_le continuous_const (continuous_commutatorDefect x)).isCompact using 1
  ext z
  refine ⟨?_, fun h => ⟨⟨z, by_contra fun hz => ?_⟩, h, rfl⟩⟩
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · rw [mem_ofPred_eq, commutatorDefect_eq_zero x hz] at h
    exact hε.not_ge h

end ComparisonTheorems.Walker

end
