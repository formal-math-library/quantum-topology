/-
A bounded inverse on the closure of a range, and compact images under compact-valued bilinear maps.
-/
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.RCLike.Basic

/-!
# Operators for the Seiberg–Witten map

## Main results

* `SeibergWitten.exists_inverse_on_closure`: if `‖i a‖ ≤ C ‖d a‖`, a bounded map on the closure
  of the range of `d` selects points of the closure of the graph `{(i a, d a)}`.
* `SeibergWitten.isCompact_closure_image2`: a bilinear map whose value at each point is a compact
  operator sends a compact set times a bounded set to a relatively compact set.
-/

open Filter Metric Set Topology

noncomputable section

namespace SeibergWitten

/-- A bound of `i` by `d` gives a bounded linear map from the closure of the range of `d` into the
closure of the graph of `(i, d)`. -/
theorem exists_inverse_on_closure {Ω A U : Type*} [AddCommGroup Ω] [Module ℝ Ω]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    (i : Ω →ₗ[ℝ] A) (d : Ω →ₗ[ℝ] U) {C : ℝ} (h : ∀ a, ‖i a‖ ≤ C * ‖d a‖) :
    ∃ G : (LinearMap.range d).topologicalClosure →L[ℝ] A,
      ∀ w : (LinearMap.range d).topologicalClosure,
        ((G w, (w : U)) : A × U) ∈ (LinearMap.range (i.prod d)).topologicalClosure := by
  set Γ := (LinearMap.range (i.prod d)).topologicalClosure with hΓdef
  have hΓ : IsClosed (Γ : Set (A × U)) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace Γ := hΓ.completeSpace_coe
  have hbound : ∀ p ∈ Γ, ‖(p : A × U).1‖ ≤ |C| * ‖(p : A × U).2‖ := by
    intro p hp
    have hcl : IsClosed {q : A × U | ‖q.1‖ ≤ |C| * ‖q.2‖} :=
      isClosed_le continuous_fst.norm (continuous_const.mul continuous_snd.norm)
    refine closure_minimal ?_ hcl (show p ∈ closure _ from hp)
    rintro _ ⟨a, rfl⟩
    exact (h a).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
  have hmap : ∀ p ∈ Γ, (p : A × U).2 ∈ (LinearMap.range d).topologicalClosure := by
    intro p hp
    refine map_mem_closure continuous_snd (show p ∈ closure _ from hp) ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨a, rfl⟩
  set T : Γ →L[ℝ] (LinearMap.range d).topologicalClosure :=
    ((ContinuousLinearMap.snd ℝ A U).comp Γ.subtypeL).codRestrict _ fun p => hmap p p.2
  have hanti : AntilipschitzWith (max 1 |C|.toNNReal) T :=
    AddMonoidHomClass.antilipschitz_of_bound _ fun p => by
      have h1 := hbound p p.2
      have hT : ‖T p‖ = ‖(p : A × U).2‖ := rfl
      rw [hT, show ‖p‖ = max ‖(p : A × U).1‖ ‖(p : A × U).2‖ from rfl, NNReal.coe_max,
        NNReal.coe_one, Real.coe_toNNReal _ (abs_nonneg C)]
      refine max_le (h1.trans ?_) (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  have hsurj : T.range = ⊤ := by
    refine eq_top_iff.2 fun w _ => ?_
    have hcl : IsClosed (Set.range T) := hanti.isClosed_range T.uniformContinuous
    have hw : (w : U) ∈ closure (LinearMap.range d : Set U) := w.2
    have hwcl : w ∈ closure (Set.range T) := by
      rw [closure_subtype]
      refine closure_mono ?_ hw
      rintro _ ⟨a, rfl⟩
      exact ⟨T ⟨(i a, d a), Submodule.le_topologicalClosure _ ⟨a, rfl⟩⟩, ⟨_, rfl⟩, rfl⟩
    rw [hcl.closure_eq] at hwcl
    exact hwcl
  set e := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.2 hanti.injective) hsurj
  refine ⟨((ContinuousLinearMap.fst ℝ A U).comp Γ.subtypeL).comp
    (e.symm : (LinearMap.range d).topologicalClosure →L[ℝ] Γ), fun w => ?_⟩
  have hw : ((e.symm w : Γ) : A × U).2 = (w : U) := congrArg Subtype.val (e.apply_symm_apply w)
  exact hw ▸ (e.symm w).2

/-- A continuous bilinear map with compact values maps a compact set times a bounded set into a
set with compact closure. -/
theorem isCompact_closure_image2 {A E F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (Φ : A →L[ℝ] E →L[ℝ] F) {s : Set A} (hs : IsCompact s)
    (hΦ : ∀ a ∈ s, IsCompactOperator (Φ a)) {B : Set E} (hB : Bornology.IsBounded B) :
    IsCompact (closure (image2 (fun a e => Φ a e) s B)) := by
  refine TotallyBounded.isCompact_of_isClosed ?_ isClosed_closure
  refine TotallyBounded.closure ?_
  obtain ⟨R, hR⟩ := hB.subset_closedBall 0
  set K : ℝ := max R 0 with hK
  have hBK : ∀ e ∈ B, ‖e‖ ≤ K := fun e he =>
    (mem_closedBall_zero_iff.1 (hR he)).trans (le_max_left _ _)
  rw [Metric.totallyBounded_iff]
  intro ε hε
  set δ : ℝ := ε / (2 * (‖Φ‖ * K + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨t, hts, htfin, hcover⟩ := hs.finite_cover_balls hδ
  have htb : TotallyBounded (⋃ a ∈ t, Φ a '' B) :=
    (totallyBounded_biUnion htfin).2 fun a ha =>
      ((hΦ a (hts ha)).isCompact_closure_image_of_bounded hB).totallyBounded.subset subset_closure
  obtain ⟨u, hufin, hu⟩ := Metric.totallyBounded_iff.1 htb (ε / 2) (half_pos hε)
  refine ⟨u, hufin, ?_⟩
  rintro _ ⟨a, ha, e, he, rfl⟩
  obtain ⟨b, hb, hab⟩ : ∃ b ∈ t, dist a b < δ := by
    have := hcover ha
    simpa [mem_iUnion] using this
  obtain ⟨y, hy, hby⟩ : ∃ y ∈ u, dist (Φ b e) y < ε / 2 := by
    have := hu (mem_biUnion hb ⟨e, he, rfl⟩)
    simpa [mem_iUnion] using this
  simp only [mem_iUnion, mem_ball, exists_prop]
  refine ⟨y, hy, lt_of_le_of_lt (dist_triangle _ (Φ b e) _) ?_⟩
  have hd : dist (Φ a e) (Φ b e) ≤ ε / 2 := by
    rw [dist_eq_norm, show Φ a e - Φ b e = Φ (a - b) e by simp]
    refine (Φ.le_opNorm₂ _ _).trans ?_
    rw [dist_eq_norm] at hab
    calc ‖Φ‖ * ‖a - b‖ * ‖e‖ ≤ ‖Φ‖ * δ * K :=
          mul_le_mul (mul_le_mul_of_nonneg_left hab.le (norm_nonneg Φ)) (hBK e he) (norm_nonneg e)
            (by positivity)
      _ ≤ ε / 2 := by
        rw [hδdef, mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
        nlinarith [norm_nonneg Φ, le_max_right R 0, mul_nonneg hε.le (norm_nonneg Φ)]
  linarith

end SeibergWitten
