/-
Paths of extended variations which decay at both ends, and framings on them.
-/
import Canon.Lemmas.MonopoleFloer.Opposite.Extended
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SlowPaths

/-!
# Decaying paths of extended variations

The paths which decay exponentially at both ends can be run backwards.  So a border which frames an
operator on them frames the operator run backwards, too.

## Main definition

* `MonopoleFloer.decayingPaths Y`: these paths.

## Main results

* `MonopoleFloer.reverseExtended_mem_decayingPaths`: they can be run backwards.
* `MonopoleFloer.isFraming_reverseBorder`: framings.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold
open SingularInstanton (Border)
open FurtherProofs.MonopoleKnot (slowPaths)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

variable (Y) in
/-- The smooth paths of extended variations which decay exponentially at both ends. -/
def decayingPaths : Submodule ℝ (ExtendedPath Y) :=
  slowPaths Y 0 ⊓ (slowPaths Y 0).comap (LinearMap.funLeft ℝ (Extended Y) Neg.neg)

private theorem oppositeExtended_mem_slowPaths {δ : ℝ} {v : ExtendedPath Y}
    (hv : v ∈ slowPaths Y δ) : (fun t => oppositeExtended (v t)) ∈ slowPaths Y δ := by
  have h (w : Extended Y) (y : Y) : |(oppositeExtended w).1 y| + ‖(oppositeExtended w).2.1 y‖ +
      ‖(oppositeExtended w).2.2 y‖ = |w.1 y| + ‖w.2.1 y‖ + ‖w.2.2 y‖ :=
    congrArg₂ (fun a b => a + b + ‖w.2.2 y‖) (abs_neg _) (norm_neg _)
  exact ⟨hv.1.neg, ⟨hv.2.1.1.neg, hv.2.1.2⟩, by simpa only [h] using hv.2.2.1,
    by simpa only [h] using hv.2.2.2⟩

/-- **Decaying paths** can be run backwards. -/
theorem reverseExtended_mem_decayingPaths {v : ExtendedPath Y} (hv : v ∈ decayingPaths Y) :
    reverseExtended v ∈ decayingPaths Y := by
  refine ⟨oppositeExtended_mem_slowPaths hv.2, ?_⟩
  have h := oppositeExtended_mem_slowPaths hv.1
  have h1 : (fun t => oppositeExtended (v t)) =
      LinearMap.funLeft ℝ (Extended Y) Neg.neg (reverseExtended v) :=
    funext fun t => congrArg (fun t => oppositeExtended (v t)) (neg_neg t).symm
  exact (congrArg (· ∈ slowPaths Y 0) h1).mp h

/-- Paths which decay at late times and vanish at early times decay at both ends. -/
theorem mem_decayingPaths_of_eq_zero {v : ExtendedPath Y} (hv : v ∈ weightedPaths Y) {R : ℝ}
    (hR : ∀ t ≤ R, v t = 0) : v ∈ decayingPaths Y := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun p : ℝ × Y => (-p.1, p.2) :=
    (contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  refine ⟨hv, hv.1.comp h1, ⟨hv.2.1.1.comp h1, hv.2.1.2.comp h1⟩, ⟨1, one_pos, ?_⟩, fun η hη => ?_⟩
  · obtain ⟨C, hC⟩ := hv.2.2.2 1 one_pos
    refine ⟨|C| * Real.exp (-2 * R), fun t ht y => ?_⟩
    show |(v (-t)).1 y| + ‖(v (-t)).2.1 y‖ + ‖(v (-t)).2.2 y‖ ≤ _
    rcases le_total (-t) R with h | h
    · rw [hR _ h]
      simpa using by positivity
    · refine (hC (-t) (neg_nonpos.2 ht) y).trans ((mul_le_mul_of_nonneg_right (le_abs_self C)
        (Real.exp_pos _).le).trans ?_)
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (abs_nonneg C)
  · obtain ⟨r, hr, C, hC⟩ := hv.2.2.1
    refine ⟨|C|, fun t ht y => (hC (-t) (neg_nonneg.2 ht) y).trans ?_⟩
    refine (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg C))
    nlinarith

/-- Multiples of the outward normal decay at both ends. -/
theorem IsObstructingVector.mem_decayingPaths {γ : ℝ → BlownUp Y} {ψ : ExtendedPath Y}
    (h : IsObstructingVector γ ψ) (hψ : ψ ∈ weightedPaths Y) : ψ ∈ decayingPaths Y := by
  obtain ⟨χ, -, hs, -, -, rfl⟩ := h
  obtain ⟨R, hR⟩ := hs.isCompact.bddBelow
  refine mem_decayingPaths_of_eq_zero hψ (R := R - 1) fun t ht => ?_
  have h1 : χ t = 0 := image_eq_zero_of_notMem_tsupport fun h => by linarith [hR h]
  exact Prod.ext rfl (Prod.ext rfl (funext fun y => by simp [h1]))

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
/-- The opposite forms, read on paths run backwards, are evaluations. -/
theorem neg_comp_reverseExtended_mem_evalForms {l : ExtendedPath Y → ℝ} (hl : l ∈ evalForms Y) :
    (fun v => -l (reverseExtended v)) ∈ evalForms Y := by
  obtain ⟨p, a, w, z, rfl⟩ := hl
  refine ⟨(-p.1, p.2), a, w, -z, funext fun v => ?_⟩
  show -(a * -(v (-p.1)).1 p.2 + ∑ i, w i * -(v (-p.1)).2.1 p.2 i + ⟪z, (v (-p.1)).2.2 p.2⟫) = _
  simp only [mul_neg, Finset.sum_neg_distrib, inner_neg_left]
  ring

/-- **Framings** on decaying paths can be run backwards. -/
theorem isFraming_reverseBorder {D D' : ExtendedPath Y → ExtendedPath Y}
    (hD : ∀ v, D' (reverseExtended v) = -reverseExtended (D v))
    {β : Border (ExtendedPath Y) (ExtendedPath Y)}
    (hβ : β.IsFraming D (decayingPaths Y) (decayingPaths Y) (evalForms Y)) :
    (reverseBorder β).IsFraming D' (decayingPaths Y) (decayingPaths Y) (evalForms Y) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hβ
  have h6 := isLinearMap_reverseExtended (Y := Y)
  refine ⟨fun j => reverseExtended_mem_decayingPaths (h1 j),
    fun i => neg_comp_reverseExtended_mem_evalForms (h2 i), fun v hv w hw => ?_,
    fun c v hv => ?_, fun f hf y => ?_⟩
  · show -β.Q (reverseExtended (v + w)) = -β.Q (reverseExtended v) + -β.Q (reverseExtended w)
    rw [h6.map_add, h3 _ (reverseExtended_mem_decayingPaths hv) _
      (reverseExtended_mem_decayingPaths hw), neg_add]
  · show -β.Q (reverseExtended (c • v)) = c • -β.Q (reverseExtended v)
    rw [h6.map_smul, h4 c _ (reverseExtended_mem_decayingPaths hv), smul_neg]
  · let φ : ExtendedPath Y × (Fin β.m → ℝ) ≃ ExtendedPath Y × (Fin β.m → ℝ) :=
      { toFun := fun x => (reverseExtended x.1, -x.2)
        invFun := fun x => (reverseExtended x.1, -x.2)
        left_inv := fun x => by simp
        right_inv := fun x => by simp }
    have h7 := h5 _ (neg_mem (reverseExtended_mem_decayingPaths hf)) (-y)
    have h8 (x : ExtendedPath Y × (Fin β.m → ℝ)) : Border.extend D' (reverseBorder β).ψ
        (reverseBorder β).Q (reverseBorder β).M (φ x) = (-reverseExtended
          (Border.extend D β.ψ β.Q β.M x).1, -(Border.extend D β.ψ β.Q β.M x).2) := by
      refine Prod.ext ?_ ?_
      · show D' (reverseExtended x.1) + ∑ j, -x.2 j • reverseExtended (β.ψ j) =
          -h6.mk' _ (D x.1 + ∑ j, x.2 j • β.ψ j)
        rw [hD, map_add, map_sum, neg_add, ← Finset.sum_neg_distrib]
        refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
        rw [map_smul, neg_smul]
        rfl
      · show -β.Q (reverseExtended (reverseExtended x.1)) + β.M.mulVec (-x.2) =
          -(β.Q x.1 + β.M.mulVec x.2)
        rw [reverseExtended_reverseExtended, Matrix.mulVec_neg, neg_add]
    refine (φ.existsUnique_congr fun {x} => and_congr
      ⟨reverseExtended_mem_decayingPaths, fun hx => ?_⟩ ?_).1 h7
    · exact reverseExtended_reverseExtended x.1 ▸ reverseExtended_mem_decayingPaths hx
    · rw [h8]
      refine Iff.trans ?_ Prod.ext_iff.symm
      refine Prod.ext_iff.trans (and_congr ?_ neg_eq_iff_eq_neg.symm)
      show (Border.extend D β.ψ β.Q β.M x).1 = -reverseExtended f ↔
        -reverseExtended (Border.extend D β.ψ β.Q β.M x).1 = f
      rw [← h6.map_neg, ← h6.map_neg]
      exact ⟨fun h => by rw [h, ← h6.map_neg, neg_neg, reverseExtended_reverseExtended],
        fun h => by rw [← h, ← h6.map_neg, neg_neg, reverseExtended_reverseExtended]⟩

end MonopoleFloer
