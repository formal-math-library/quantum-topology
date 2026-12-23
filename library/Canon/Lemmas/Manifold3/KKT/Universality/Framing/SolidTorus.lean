/-
Extending frames given off the core of a solid torus over the solid torus.
-/
import Canon.Lemmas.EilenbergMacLane.Filling
import Canon.Lemmas.Manifold.OpenValuedSmoothing
import Canon.Lemmas.Manifold.PositiveFramesSecondHomotopy
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Complex.Circle

/-!
# Frames on a solid torus

A map given off the core of the solid torus `S¹ × ℂ` into a space with trivial second homotopy
groups extends, without change outside a tube, as soon as one meridian loop bounds a disc in the
space: cutting along that meridian disc leaves a three-ball.  The positive frames of three-space
have trivial second homotopy group, and a continuous extension into this open set may be smoothed,
so a smooth field of positive frames given off the core agrees outside any tube with a smooth one
on the whole solid torus.

## Main results

* `Manifold3.SolidTorus.exists_continuous_extend`: the continuous extension.
* `Manifold3.SolidTorus.exists_contMDiff_positiveFrames_extend`: the smooth extension of frames.
-/

open Set Metric Module
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3

namespace SolidTorus

variable {X : Type*} [TopologicalSpace X]

/-- A map into a space with trivial second homotopy groups, given off the core of the solid torus,
extends over it without change outside the unit tube, if its meridian over `1` bounds a disc. -/
theorem exists_continuous_extend (hπ : ∀ x : X, Subsingleton (HomotopyGroup (Fin 2) X x))
    {f : Circle × ℂ → X} (hf : ContinuousOn f {p | p.2 ≠ 0}) {g : closedBall (0 : ℂ) 1 → X}
    (hg : Continuous g) (hgf : ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ = 1 → g w = f (1, w)) :
    ∃ F : C(Circle × ℂ, X), ∀ p : Circle × ℂ, 1 ≤ ‖p.2‖ → F p = f p := by
  classical
  set K : Set (ℝ × ℂ) := Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1 with hK
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have hfr : ∀ q : K, (q : ℝ × ℂ) ∈ frontier K ↔
      ‖q.1.2‖ = 1 ∨ q.1.1 = 0 ∨ q.1.1 = 1 := by
    rintro ⟨⟨t, w⟩, ht, hw⟩
    change (t, w) ∈ frontier (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1) ↔ _
    rw [frontier_prod_eq, isClosed_Icc.closure_eq, isClosed_closedBall.closure_eq,
      frontier_Icc zero_le_one, frontier_closedBall (0 : ℂ) one_ne_zero]
    simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff, mem_sphere_zero_iff_norm,
      ht, hw, true_and, and_true]
  -- on the frontier: the given map on the side, the meridian disc on the two ends
  let B : Set K := {q | (q : ℝ × ℂ) ∈ frontier K}
  let φ : B → X := fun q => if ‖q.1.1.2‖ = 1 then f (Circle.exp (2 * π * q.1.1.1), q.1.1.2)
    else g ⟨q.1.1.2, q.1.2.2⟩
  have hnorm : Continuous fun q : B => ‖q.1.1.2‖ :=
    (continuous_subtype_val.comp continuous_subtype_val).snd.norm
  have hexp : ∀ t : ℝ, t = 0 ∨ t = 1 → Circle.exp (2 * π * t) = 1 := by
    rintro t (rfl | rfl) <;> simp
  have hφ : Continuous φ := by
    let side : Set B := {q | ‖q.1.1.2‖ = 1}
    let ends : Set B := {q | q.1.1.1 = 0 ∨ q.1.1.1 = 1}
    have ht : Continuous fun q : B => q.1.1.1 :=
      (continuous_subtype_val.comp continuous_subtype_val).fst
    have hs : ContinuousOn φ side := by
      refine ContinuousOn.congr (f := fun q : B => f (Circle.exp (2 * π * q.1.1.1), q.1.1.2))
        (hf.comp ?_ fun q hq => ?_) fun q hq => if_pos hq
      · exact ((Circle.exp.continuous.comp (continuous_const.mul ht)).prodMk
          (continuous_subtype_val.comp continuous_subtype_val).snd).continuousOn
      · change q.1.1.2 ≠ 0
        intro h0
        simp [side, h0] at hq
    have he : ContinuousOn φ ends := by
      refine ContinuousOn.congr (f := fun q : B => g ⟨q.1.1.2, q.1.2.2⟩)
        (hg.comp ((continuous_subtype_val.comp continuous_subtype_val).snd.subtype_mk
          _)).continuousOn fun q hq => ?_
      simp only [φ]
      split_ifs with h
      · rw [hexp _ hq, ← hgf ⟨q.1.1.2, q.1.2.2⟩ h]
      · rfl
    have hcl : IsClosed side := isClosed_eq hnorm continuous_const
    have hcl' : IsClosed ends :=
      (isClosed_eq ht continuous_const).union (isClosed_eq ht continuous_const)
    have hcover : side ∪ ends = univ :=
      eq_univ_of_forall fun (q : B) => show q ∈ side ∪ ends from (hfr q.1).1 q.2
    rw [← continuousOn_univ, ← hcover]
    exact hs.union_of_isClosed he hcl hcl'
  have hint : (interior K).Nonempty := by
    rw [hK, interior_prod_eq, interior_Icc, interior_closedBall (0 : ℂ) one_ne_zero]
    exact (nonempty_Ioo.2 zero_lt_one).prod (nonempty_ball.2 zero_lt_one)
  obtain ⟨G, hG⟩ := ContinuousMap.exists_extend_of_convex_body (k := 2) two_pos
    (by simp [Module.finrank_prod, Complex.finrank_real_complex]) hπ
    ((convex_Icc (0 : ℝ) 1).prod (convex_closedBall (0 : ℂ) 1)) hKc hint (Homeomorph.refl K) B
    (fun q => Iff.rfl) ⟨φ, hφ⟩
  -- the two ends are glued
  let Q : C(K, Circle × closedBall (0 : ℂ) 1) :=
    ⟨fun q => (Circle.exp (2 * π * q.1.1), ⟨q.1.2, q.2.2⟩), by fun_prop⟩
  have hQs : Function.Surjective Q := by
    rintro ⟨z, w⟩
    have hper : Function.Periodic (fun t : ℝ => Circle.exp (2 * π * t)) 1 := fun t => by
      simp [mul_add, Circle.exp_add]
    obtain ⟨s, hs⟩ := Circle.exp_surjective z
    obtain ⟨t, ht, hts⟩ := hper.exists_mem_Ico₀ one_pos (s / (2 * π))
    refine ⟨⟨(t, w), ⟨ht.1, ht.2.le⟩, w.2⟩, Prod.ext ?_ rfl⟩
    change Circle.exp (2 * π * t) = z
    rw [← hts, mul_div_cancel₀ _ Real.two_pi_pos.ne', hs]
  have hQq : Topology.IsQuotientMap Q :=
    Q.continuous.isClosedMap.isQuotientMap Q.continuous hQs
  have hGf : Function.FactorsThrough G Q := by
    intro q q' h
    have hw : q.1.2 = q'.1.2 := congrArg (fun p => ((p.2 : closedBall (0 : ℂ) 1) : ℂ)) h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
    have hm' : q.1.1 = q'.1.1 + m := by
      have h2 : 2 * π * q.1.1 = 2 * π * (q'.1.1 + m) := by linarith
      exact mul_left_cancel₀ Real.two_pi_pos.ne' h2
    by_cases hm0 : m = 0
    · exact congrArg G (Subtype.ext (Prod.ext (by simpa [hm0] using hm') hw))
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    have hend : (q.1.1 = 0 ∨ q.1.1 = 1) ∧ (q'.1.1 = 0 ∨ q'.1.1 = 1) := by
      have h1 := q.2.1
      have h2 := q'.2.1
      rw [mem_Icc] at h1 h2
      rcases le_abs.1 hm1 with h | h
      · exact ⟨Or.inr (by linarith [h1.2]), Or.inl (by linarith [h1.2])⟩
      · exact ⟨Or.inl (by linarith [h1.1]), Or.inr (by linarith [h1.1])⟩
    have key : ∀ u : K, (u.1.1 = 0 ∨ u.1.1 = 1) → G u = g ⟨u.1.2, u.2.2⟩ := by
      intro u hu
      refine (hG ⟨u, (hfr u).2 (Or.inr hu)⟩).trans ?_
      change φ _ = _
      simp only [φ]
      split_ifs with h'
      · rw [hexp _ hu, ← hgf ⟨u.1.2, u.2.2⟩ h']
      · rfl
    rw [key q hend.1, key q' hend.2]
    exact congrArg g (Subtype.ext hw)
  let T : C(Circle × closedBall (0 : ℂ) 1, X) := hQq.lift G hGf
  have hT : ∀ q, T (Q q) = G q := fun q => DFunLike.congr_fun (hQq.lift_comp G hGf) q
  have hside : ∀ (z : Circle) (w : closedBall (0 : ℂ) 1), ‖(w : ℂ)‖ = 1 → T (z, w) = f (z, w) := by
    intro z w hw
    obtain ⟨q, hq⟩ := hQs (z, w)
    have hq2 : q.1.2 = (w : ℂ) := congrArg (fun p => ((p.2 : closedBall (0 : ℂ) 1) : ℂ)) hq
    have hq1 : Circle.exp (2 * π * q.1.1) = z := congrArg Prod.fst hq
    have hq' : ‖q.1.2‖ = 1 := by rw [hq2, hw]
    rw [← hq, hT]
    refine (hG ⟨q, (hfr q).2 (Or.inl hq')⟩).trans ?_
    change φ _ = _
    simp only [φ]
    rw [if_pos hq', hq1, hq2]
  -- retract onto the unit tube inside, keep the given map outside
  let ρ : ℂ → closedBall (0 : ℂ) 1 := fun w => ⟨(max 1 ‖w‖)⁻¹ • w, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv,
      Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _)),
      inv_mul_le_iff₀ (zero_lt_one.trans_le (le_max_left _ _)), mul_one]
    exact le_max_right _ _⟩
  have hρ : Continuous ρ :=
    (((continuous_const.max continuous_norm).inv₀ fun w =>
      (zero_lt_one.trans_le (le_max_left _ _)).ne').smul continuous_id).subtype_mk _
  refine ⟨⟨fun p => if ‖p.2‖ ≤ 1 then T (p.1, ρ p.2) else f p, ?_⟩, fun p hp => ?_⟩
  · refine continuous_if_le continuous_snd.norm continuous_const
      (T.continuous.comp (continuous_fst.prodMk (hρ.comp continuous_snd))).continuousOn
      (hf.mono fun p (hp : 1 ≤ ‖p.2‖) h0 => by simp [h0] at hp; linarith) fun p hp => ?_
    have hρp : (ρ p.2 : ℂ) = p.2 := by simp [ρ, hp]
    refine (hside p.1 (ρ p.2) (by rw [hρp, hp])).trans ?_
    rw [hρp]
  · change (if ‖p.2‖ ≤ 1 then _ else _) = _
    split_ifs with h
    · have h1 : ‖p.2‖ = 1 := le_antisymm h hp
      have hρp : (ρ p.2 : ℂ) = p.2 := by simp [ρ, h1]
      refine (hside p.1 (ρ p.2) (by rw [hρp, h1])).trans ?_
      rw [hρp]
    · rfl

open Manifold.ClosedBall in
/-- **Frames extend over a solid torus.** A smooth field of positive frames off the core of the
solid torus, one of whose meridian loops bounds a disc of positive frames, agrees outside any
given tube with a smooth field of positive frames on the whole solid torus. -/
theorem exists_contMDiff_positiveFrames_extend
    {f : Circle × ℂ → (Fin 3 → EuclideanSpace ℝ (Fin 3))}
    (hf : ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin 3 → EuclideanSpace ℝ (Fin 3)) ∞ f
      {p | p.2 ≠ 0})
    (hmem : ∀ p : Circle × ℂ, p.2 ≠ 0 → f p ∈ PositiveFrames 3) {r : ℝ} (hr : 0 < r)
    {g : closedBall (0 : ℂ) (r / 2) → (Fin 3 → EuclideanSpace ℝ (Fin 3))} (hg : Continuous g)
    (hgmem : ∀ w, g w ∈ PositiveFrames 3)
    (hgf : ∀ w : closedBall (0 : ℂ) (r / 2), ‖(w : ℂ)‖ = r / 2 → g w = f (1, w)) :
    ∃ F : Circle × ℂ → (Fin 3 → EuclideanSpace ℝ (Fin 3)),
      ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin 3 → EuclideanSpace ℝ (Fin 3)) ∞ F ∧
      (∀ p, F p ∈ PositiveFrames 3) ∧ ∀ p : Circle × ℂ, r ≤ ‖p.2‖ → F p = f p := by
  classical
  have hr2 : (0 : ℝ) < r / 2 := half_pos hr
  let s : Circle × ℂ → Circle × ℂ := fun p => (p.1, (r / 2) • p.2)
  have hs : Continuous s := by fun_prop
  have hs0 : ∀ p : Circle × ℂ, p.2 ≠ 0 → (s p).2 ≠ 0 := fun p hp => smul_ne_zero hr2.ne' hp
  let d : PositiveFrames 3 := ⟨f (1, 1), hmem _ one_ne_zero⟩
  let f₁ : Circle × ℂ → PositiveFrames 3 := fun p =>
    if h : p.2 ≠ 0 then ⟨f (s p), hmem _ (hs0 p h)⟩ else d
  have hf₁ : ContinuousOn f₁ {p | p.2 ≠ 0} := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact (hf.continuousOn.comp hs.continuousOn hs0).congr fun p hp => by
      simp [f₁, show p.2 ≠ 0 from hp]
  let g₁ : closedBall (0 : ℂ) 1 → PositiveFrames 3 := fun w =>
    ⟨g ⟨(r / 2) • (w : ℂ), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr2.le]
      exact mul_le_of_le_one_right hr2.le (mem_closedBall_zero_iff.1 w.2)⟩, hgmem _⟩
  have hg₁ : Continuous g₁ :=
    (hg.comp ((continuous_subtype_val.const_smul (r / 2)).subtype_mk fun w => by
      rw [Pi.smul_apply, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr2.le]
      exact mul_le_of_le_one_right hr2.le (mem_closedBall_zero_iff.1 w.2))).subtype_mk _
  obtain ⟨F, hF⟩ := exists_continuous_extend PositiveFrames.subsingleton_homotopyGroup_two
    hf₁ hg₁ fun w hw => Subtype.ext (by
      have h0 : (w : ℂ) ≠ 0 := fun h => by simp [h] at hw
      simp only [g₁, f₁, s, dif_pos h0]
      refine hgf _ ?_
      rw [norm_smul, Real.norm_of_nonneg hr2.le, hw, mul_one])
  let F₀ : Circle × ℂ → (Fin 3 → EuclideanSpace ℝ (Fin 3)) := fun p =>
    F (p.1, (r / 2)⁻¹ • p.2)
  have hF₀ : Continuous F₀ := continuous_subtype_val.comp
    (F.continuous.comp (by fun_prop))
  have hF₀f : ∀ p : Circle × ℂ, r / 2 ≤ ‖p.2‖ → F₀ p = f p := by
    intro p hp
    have h0 : p.2 ≠ 0 := fun h => by simp [h] at hp; linarith
    have h1 : 1 ≤ ‖(r / 2)⁻¹ • p.2‖ := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hr2.le, le_inv_mul_iff₀ hr2, mul_one]
      exact hp
    change ((F (p.1, (r / 2)⁻¹ • p.2) : PositiveFrames 3) : Fin 3 → EuclideanSpace ℝ (Fin 3)) = _
    rw [hF _ h1]
    simp only [f₁, s, dif_pos (smul_ne_zero (inv_ne_zero hr2.ne') h0), smul_smul,
      mul_inv_cancel₀ hr2.ne', one_smul]
  obtain ⟨G, hG, hGmem, hGF⟩ := Manifold.exists_contMDiff_mem_isOpen_eqOn
    (I := (𝓡 1).prod 𝓘(ℝ, ℂ))
    (isOpen_lt continuous_const (PositiveFrames.continuous_det_basisFun 3)) hF₀ (fun p => (F _).2)
    (isClosed_le continuous_const continuous_snd.norm : IsClosed {p : Circle × ℂ | r ≤ ‖p.2‖})
    (isOpen_lt continuous_const continuous_snd.norm : IsOpen {p : Circle × ℂ | r / 2 < ‖p.2‖})
    (fun p (hp : r ≤ ‖p.2‖) => show r / 2 < ‖p.2‖ by linarith)
    ((hf.mono fun p (hp : r / 2 < ‖p.2‖) h0 => by simp [h0] at hp; linarith).congr
      fun p hp => hF₀f p (le_of_lt hp))
  exact ⟨G, hG, hGmem, fun p hp => (hGF hp).trans (hF₀f p (by linarith))⟩

end SolidTorus

end Manifold3
