/-
Closed curves made of four sides of the square.
-/
import Canon.Lemmas.Topology.BallGluing
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.UnitInterval

/-!
# The rim of the square

The square is the closed disc with its four sides on the circle, so four paths with common ends
that meet only there make a closed curve.

## Main results

* `SkeinStructure.Guts.exists_squareChart`: the square as the disc.
* `SkeinStructure.Guts.exists_rimCurve`: the curve of four paths.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

/-- The square is the disc, its sides going to the circle. -/
theorem exists_squareChart :
    ∃ h : I × I ≃ₜ closedBall (0 : ℂ) 1,
      ∀ p, ‖(h p : ℂ)‖ = 1 ↔ p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1 := by
  have hint : interior (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = Ioo 0 1 ×ˢ Ioo 0 1 := by
    rw [interior_prod_eq, interior_Icc]
  obtain ⟨e, he⟩ := Convex.exists_homeomorph_of_finrank_eq (E := ℝ × ℝ) (F := ℂ)
    (by simp [Complex.finrank_real_complex]) ((convex_Icc (0 : ℝ) 1).prod (convex_Icc 0 1))
    (isCompact_Icc.prod isCompact_Icc)
    (by rw [hint]; exact ⟨(1 / 2, 1 / 2), by norm_num⟩)
    (convex_closedBall 0 1) (isCompact_closedBall 0 1)
    (by simp [interior_closedBall (0 : ℂ) one_ne_zero])
  simp only [frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm] at he
  refine ⟨(Homeomorph.Set.prod _ _).symm.trans e, fun p => ?_⟩
  rw [Homeomorph.trans_apply, ← he]
  change ((p.1 : ℝ), (p.2 : ℝ)) ∈ frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ↔ _
  rw [frontier_prod_eq, isClosed_Icc.closure_eq, frontier_Icc zero_le_one]
  simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff, Subtype.ext_iff,
    Icc.coe_zero, Icc.coe_one]
  have h1 := p.1.2
  have h2 := p.2.2
  tauto

variable {X : Type*} [TopologicalSpace X]

/-- Four paths with common ends that meet there only make a closed curve. -/
theorem exists_rimCurve (h : I × I ≃ₜ closedBall (0 : ℂ) 1)
    (hh : ∀ p, ‖(h p : ℂ)‖ = 1 ↔ p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1)
    {f : Bool → I → X} {g : Bool → I → X} (hf : ∀ a, Continuous (f a)) (hg : ∀ b, Continuous (g b))
    (hfi : ∀ a, Function.Injective (f a)) (hgi : ∀ b, Function.Injective (g b))
    (hcorner : ∀ a b, f a (bif b then 1 else 0) = g b (bif a then 1 else 0))
    (hff : ∀ x y, f false x ≠ f true y) (hgg : ∀ x y, g false x ≠ g true y)
    (hfg : ∀ a b x y, f a x = g b y → x = (bif b then 1 else 0) ∧ y = bif a then 1 else 0) :
    ∃ γ : Circle → X, Continuous γ ∧ Function.Injective γ ∧
      (∀ u, (∃ a x, f a x = γ u) ∨ ∃ b x, g b x = γ u) ∧
      ∀ (a : Bool) (x : I) (p : Circle),
        ((p : ℂ) = h (bif a then 1 else 0, x) → γ p = f a x) ∧
        ((p : ℂ) = h (x, bif a then 1 else 0) → γ p = g a x) := by
  classical
  let G : I × I → X := fun p =>
    if p.1 = 0 then f false p.2 else if p.1 = 1 then f true p.2
    else if p.2 = 0 then g false p.1 else g true p.1
  have hGf : ∀ a x, G (bif a then 1 else 0, x) = f a x := fun a x => by cases a <;> simp [G]
  have hGg : ∀ b x, G (x, bif b then 1 else 0) = g b x := by
    intro b x
    by_cases h0 : x = 0
    · subst h0
      exact (hGf false _).trans (hcorner false b)
    by_cases h1 : x = 1
    · subst h1
      exact (hGf true _).trans (hcorner true b)
    cases b <;> simp [G, h0, h1]
  set Rf : Bool → Set (I × I) := fun a => {p | p.1 = bif a then 1 else 0}
  set Rg : Bool → Set (I × I) := fun b => {p | p.2 = bif b then 1 else 0}
  have hcf : ∀ a, ContinuousOn G (Rf a) := fun a =>
    ((hf a).comp continuous_snd).continuousOn.congr fun p hp => by
      obtain ⟨x, y⟩ := p
      obtain rfl : x = bif a then 1 else 0 := hp
      exact hGf a y
  have hcg : ∀ b, ContinuousOn G (Rg b) := fun b =>
    ((hg b).comp continuous_fst).continuousOn.congr fun p hp => by
      obtain ⟨x, y⟩ := p
      obtain rfl : y = bif b then 1 else 0 := hp
      exact hGg b x
  have hclf : ∀ a, IsClosed (Rf a) := fun a => isClosed_eq continuous_fst continuous_const
  have hclg : ∀ b, IsClosed (Rg b) := fun b => isClosed_eq continuous_snd continuous_const
  have hR : ∀ p : I × I, ‖(h p : ℂ)‖ = 1 → p ∈ Rf false ∪ Rf true ∪ (Rg false ∪ Rg true) :=
    fun p hp => by simpa [Rf, Rg, or_assoc] using (hh p).1 hp
  have hc : ContinuousOn G (Rf false ∪ Rf true ∪ (Rg false ∪ Rg true)) :=
    ((hcf _).union_of_isClosed (hcf _) (hclf _) (hclf _)).union_of_isClosed
      ((hcg _).union_of_isClosed (hcg _) (hclg _) (hclg _)) ((hclf _).union (hclf _))
      ((hclg _).union (hclg _))
  let P : Circle → I × I := fun u => h.symm ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩
  have hP : ∀ u : Circle, P u ∈ Rf false ∪ Rf true ∪ (Rg false ∪ Rg true) := fun u =>
    hR _ (by simp [P, Circle.norm_coe])
  have hPi : Function.Injective P := fun u v e =>
    Circle.coe_injective (congrArg Subtype.val (h.symm.injective e) :)
  have hcases : ∀ u, (∃ a x, P u = (bif a then 1 else 0, x)) ∨
      ∃ b x, P u = (x, bif b then 1 else 0) := by
    intro u
    rcases hP u with (e | e) | (e | e)
    exacts [Or.inl ⟨false, _, Prod.ext e rfl⟩, Or.inl ⟨true, _, Prod.ext e rfl⟩,
      Or.inr ⟨false, _, Prod.ext rfl e⟩, Or.inr ⟨true, _, Prod.ext rfl e⟩]
  refine ⟨fun u => G (P u), hc.comp_continuous (by fun_prop) hP, fun u v e => hPi ?_, fun u => ?_,
    fun a x p => ⟨fun e => ?_, fun e => ?_⟩⟩
  · simp only at e
    rcases hcases u with ⟨a, x, hu⟩ | ⟨b, x, hu⟩ <;> rcases hcases v with ⟨a', y, hv⟩ | ⟨b', y, hv⟩ <;>
      rw [hu, hv] at e ⊢ <;> simp only [hGf, hGg] at e
    · rcases Bool.eq_false_or_eq_true a with rfl | rfl <;>
        rcases Bool.eq_false_or_eq_true a' with rfl | rfl
      exacts [by rw [hfi _ e], absurd e.symm (hff _ _), absurd e (hff _ _), by rw [hfi _ e]]
    · obtain ⟨rfl, rfl⟩ := hfg _ _ _ _ e
      rfl
    · obtain ⟨rfl, rfl⟩ := hfg _ _ _ _ e.symm
      rfl
    · rcases Bool.eq_false_or_eq_true b with rfl | rfl <;>
        rcases Bool.eq_false_or_eq_true b' with rfl | rfl
      exacts [by rw [hgi _ e], absurd e.symm (hgg _ _), absurd e (hgg _ _), by rw [hgi _ e]]
  · rcases hcases u with ⟨a, x, hu⟩ | ⟨b, x, hu⟩
    · exact Or.inl ⟨a, x, by simp only [hu, hGf]⟩
    · exact Or.inr ⟨b, x, by simp only [hu, hGg]⟩
  · have : P p = (bif a then 1 else 0, x) := h.injective (by
      simp only [P, h.apply_symm_apply]; exact Subtype.ext e)
    simp only [this, hGf]
  · have : P p = (x, bif a then 1 else 0) := h.injective (by
      simp only [P, h.apply_symm_apply]; exact Subtype.ext e)
    simp only [this, hGg]

end SkeinStructure.Guts

end
