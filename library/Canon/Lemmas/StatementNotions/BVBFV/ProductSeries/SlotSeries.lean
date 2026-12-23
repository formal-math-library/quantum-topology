/-
One field of a state as a series.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Interpolation
import Canon.Lemmas.StatementNotions.BVBFV.ProductSeries.FieldBound
import Canon.Lemmas.StatementNotions.BVBFV.ProductSeries.FormSeries

/-!
# Series in one field

In each of its fields a state is continuous enough to be applied to the series of a form term by
term.

## Main results

* `StatementNotions.BVBFV.exists_norm_slot_le`: a bound in one field.
* `StatementNotions.BVBFV.hasSum_slot`: **the series of the values.**
-/

open Module Function Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV QuantisationTheory.BVBFV
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

/-- **The coefficients of a formal functional** are formal functionals with complex values. -/
theorem coeff_mem_formalFunctionals {W : GradedSpace} {F : List W.Point → LaurentSeries ℂ}
    (hF : F ∈ formalFunctionals W (LaurentSeries ℂ)) (e : ℤ) :
    (fun l => (F l).coeff e) ∈ formalFunctionals W ℂ := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i r v => ?_, fun pre post x y => ?_⟩
  · simp only [hF.1 pre post i v v', HahnSeries.coeff_add]
  · simp only [hF.2.1 pre post i r v]
    rw [Algebra.smul_def, PointFunctional.algebraMap_eq_single, HahnSeries.coeff_single_zero_mul]
    exact (Algebra.smul_def r _).symm
  · simp only [hF.2.2 pre post x y]
    have h : (koszulSign (LaurentSeries ℂ) (W.degree x.1) (W.degree y.1)) =
        HahnSeries.C (koszulSign ℂ (W.degree x.1) (W.degree y.1)) := (map_intCast _ _).symm
    rw [h, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {aPart : Set N}

/-- A field is a multiple of itself. -/
theorem isFieldMultiple_refl (x : (boundarySpace n N ι aPart).Point) : IsFieldMultiple x x := by
  obtain ⟨⟨_, _, r⟩ | c, α⟩ := x
  · exact r.elim
  · exact ⟨c, α, α, fun _ => 1, rfl, rfl, fun y => ⟨by simp, (one_smul ℝ _).symm⟩⟩

variable [T2Space N] [CompactSpace N] {oN : Manifold.Orientation (𝓡 n) N}

/-- **A bound for a state in one field.** -/
theorem exists_norm_slot_le {F : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ}
    (hF : F ∈ formalFunctionals (boundarySpace n N ι aPart) (LaurentSeries ℂ))
    (hreg : IsRegularOnFields oN F) (e : ℤ) (pre post : List (boundarySpace n N ι aPart).Point)
    {c : FieldKind ι} (θ : KindForms n N aPart c) :
    ∃ C : ℝ, ∀ (β : KindForms n N aPart c) (r : ℝ), 0 ≤ r →
      (∃ h : N → ℝ, ∀ y, |h y| ≤ r ∧ β.1 y = h y • θ.1 y) →
        ‖(F (pre ++ ⟨Sum.inr c, β⟩ :: post)).coeff e‖ ≤ r * C := by
  obtain ⟨C, hC⟩ := exists_norm_coeff_le hreg e (pre ++ ⟨Sum.inr c, θ⟩ :: post)
  have hφ := coeff_mem_formalFunctionals hF e
  refine ⟨C, fun β r hr ⟨h, hh⟩ => ?_⟩
  have hβ : β = r • (r⁻¹ • β) := by
    rcases hr.eq_or_lt with rfl | hr
    · rw [zero_smul]
      refine Subtype.ext (funext fun y => ?_)
      rw [(hh y).2, abs_nonpos_iff.1 (hh y).1, zero_smul]
      rfl
    · rw [smul_inv_smul₀ hr.ne']
  rw [hβ]
  refine (congrArg norm (hφ.2.1 pre post (Sum.inr c) r (r⁻¹ • β))).trans_le ?_
  rw [norm_smul, Real.norm_of_nonneg hr]
  refine mul_le_mul_of_nonneg_left (hC _ ?_) hr
  refine List.rel_append (List.forall₂_same.2 fun x _ => isFieldMultiple_refl x)
    (List.Forall₂.cons ⟨c, r⁻¹ • β, θ, fun y => r⁻¹ * h y, rfl, rfl, fun y => ⟨?_, ?_⟩⟩
      (List.forall₂_same.2 fun x _ => isFieldMultiple_refl x))
  · rw [abs_mul, abs_inv, abs_of_nonneg hr]
    exact inv_mul_le_one_of_le₀ (hh y).1 hr
  · show r⁻¹ • β.1 y = _
    rw [(hh y).2, smul_smul]

omit [T2Space N] [CompactSpace N] in
/-- **The series of the values.** -/
theorem hasSum_slot {φ : List (boundarySpace n N ι aPart).Point → ℂ}
    (hφ : φ ∈ formalFunctionals (boundarySpace n N ι aPart) ℂ)
    {pre post : List (boundarySpace n N ι aPart).Point} {c : FieldKind ι}
    {θ : KindForms n N aPart c} {C : ℝ}
    (hC : ∀ (β : KindForms n N aPart c) (r : ℝ), 0 ≤ r →
      (∃ h : N → ℝ, ∀ y, |h y| ≤ r ∧ β.1 y = h y • θ.1 y) →
        ‖φ (pre ++ ⟨Sum.inr c, β⟩ :: post)‖ ≤ r * C)
    {E : Type} {a : E → ℝ} (ha : Summable fun e => |a e|) {h : E → N → ℝ}
    {w : E → KindForms n N aPart c} (hw : ∀ e y, |h e y| ≤ 1 ∧ (w e).1 y = h e y • θ.1 y)
    {α : KindForms n N aPart c} (hα : ∀ y, α.1 y = (∑' e, a e * h e y) • θ.1 y) :
    HasSum (fun e => (a e : ℂ) * φ (pre ++ ⟨Sum.inr c, w e⟩ :: post))
      (φ (pre ++ ⟨Sum.inr c, α⟩ :: post)) := by
  let T : KindForms n N aPart c →ₗ[ℝ] ℂ :=
    { toFun := fun β => φ (pre ++ ⟨Sum.inr c, β⟩ :: post)
      map_add' := hφ.1 pre post (Sum.inr c)
      map_smul' := hφ.2.1 pre post (Sum.inr c) }
  have hle : ∀ e y, |a e * h e y| ≤ |a e| := fun e y => by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hw e y).1
  have hs : ∀ y, HasSum (fun e => a e * h e y) (∑' e, a e * h e y) := fun y =>
    (Summable.of_norm_bounded ha fun e => hle e y).hasSum
  have hb : ∀ (S : Finset E) y, |∑' e, a e * h e y - ∑ e ∈ S, a e * h e y| ≤
      ∑' e, |a e| - ∑ e ∈ S, |a e| := fun S y => by
    have h2 : HasSum (fun e : {e // e ∉ S} => a e * h e y)
        (∑' e, a e * h e y - ∑ e ∈ S, a e * h e y) :=
      (Finset.hasSum_compl_iff (f := fun e => a e * h e y) S).2
        (by rw [sub_add_cancel]; exact hs y)
    have h3 : HasSum (fun e : {e // e ∉ S} => |a e|) (∑' e, |a e| - ∑ e ∈ S, |a e|) :=
      (Finset.hasSum_compl_iff (f := fun e => |a e|) S).2
        (by rw [sub_add_cancel]; exact ha.hasSum)
    rw [← Real.norm_eq_abs]
    exact h2.norm_le_of_bounded h3 fun e => hle e y
  have hy : ∀ (S : Finset E) y, (α - ∑ e ∈ S, a e • w e).1 y =
      (∑' e, a e * h e y - ∑ e ∈ S, a e * h e y) • θ.1 y := fun S y => by
    rw [sub_smul, ← hα y, Finset.sum_smul, Submodule.coe_sub, Pi.sub_apply, Submodule.coe_sum,
      Finset.sum_apply]
    refine congrArg (α.1 y - ·) (Finset.sum_congr rfl fun e _ => ?_)
    rw [mul_smul, ← (hw e y).2]
    rfl
  have hS : ∀ S : Finset E, ‖∑ e ∈ S, (a e : ℂ) * T (w e) - T α‖ ≤
      (∑' e, |a e| - ∑ e ∈ S, |a e|) * C := fun S => by
    have h1 : ∑ e ∈ S, (a e : ℂ) * T (w e) - T α = -T (α - ∑ e ∈ S, a e • w e) := by
      rw [map_sub, map_sum, neg_sub]
      simp only [map_smul, Complex.real_smul]
    rw [h1, norm_neg]
    exact hC _ _ (sub_nonneg.2 (ha.sum_le_tsum S fun e _ => abs_nonneg _))
      ⟨_, fun y => ⟨hb S y, hy S y⟩⟩
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) hS ?_)
  have h2 := (ha.hasSum.const_sub (∑' e, |a e|)).mul_const C
  rwa [sub_self, zero_mul] at h2

end StatementNotions.BVBFV
