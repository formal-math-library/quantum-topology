/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Homfly.TorusSkein
import Canon.Lemmas.Goldman.Diagram.Angle
import Canon.Lemmas.Goldman.Loops.GenericFamily
import Canon.Lemmas.SkeinStructure.Spanning.Framing
import Canon.Lemmas.SkeinStructure.Spanning.TorusCoordinates

/-!
# Knots over curves of the torus

In coordinates in which the second angle `w` of a closed curve of the torus is periodic, the knot
at the height `w + f / 4`, for `f` with values in `[-1, 1]` which separates the double points, is
carried into a narrow annulus along the first axis by shrinking `w`: where two points of the curve
have one place and the heights agree, the angles `w` differ by less than one, hence not at all.
So, up to framing, some knot over every curve of a diagram of the torus is a decorated slope.

## Main results

* `SkeinStructure.Spanning.isCoreSystem_torusCurve`: curves of the thickened torus by coordinates.
* `SkeinStructure.Spanning.exists_mk_mem_of_range_decorate`: one knot over a one-curve diagram of
  the torus lies in every submodule which contains the decorations of all slopes.
-/

open Set Function Real Matrix Module
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.Spanning

open Goldman Skein Skein.Fibred Homfly Homfly.TorusPlacement

/-- The curve of the thickened torus with the angles `u` and `w` in the coordinates of the matrix
`A` and with the height `g`. -/
def torusCurve (A : SpecialLinearGroup (Fin 2) ℤ) (u w g : ℝ → ℝ) (_ : Fin 1) (s : ℝ) :
    (Circle × Circle) × ℝ :=
  thickMatrix A ((Circle.exp (2 * π * u s), Circle.exp (2 * π * w s)), g s)

/-- The curve with smooth coordinates is smooth, jointly in a parameter. -/
theorem contMDiff_torusCurve (A : SpecialLinearGroup (Fin 2) ℤ) {u w g : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) (hg : ContDiff ℝ ∞ g) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ fun q : ℝ × ℝ =>
      thickMatrix A ((Circle.exp (2 * π * u q), Circle.exp (2 * π * w q)), g q) :=
  (contMDiff_thickMatrix A).comp (((contMDiff_circleExp.comp
      (contDiff_const.mul hu).contMDiff).prodMk
    (contMDiff_circleExp.comp (contDiff_const.mul hw).contMDiff)).prodMk hg.contMDiff)

/-- A curve of the thickened torus given by coordinates whose angles have nonzero velocity,
closed, and with no two points in one place, is a core system. -/
theorem isCoreSystem_torusCurve (A : SpecialLinearGroup (Fin 2) ℤ) {u w g : ℝ → ℝ} {k : ℤ}
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) (hg : ContDiff ℝ ∞ g)
    (huk : ∀ s, u (s + 1) = u s + k) (hwp : Periodic w 1) (hgp : Periodic g 1)
    (hv : ∀ s, deriv u s ≠ 0 ∨ deriv w s ≠ 0)
    (hinj : ∀ s s', g s = g s' → (∃ m : ℤ, u s' = u s + m) → (∃ m : ℤ, w s' = w s + m) →
      ∃ m : ℤ, s' = s + m) :
    IsCoreSystem (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (torusCurve A u w g) := by
  set c : ℝ → Circle × Circle := fun s => (Circle.exp (2 * π * u s), Circle.exp (2 * π * w s))
    with hc
  have hcs : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ c :=
    (contMDiff_circleExp.comp (contDiff_const.mul hu).contMDiff).prodMk
      (contMDiff_circleExp.comp (contDiff_const.mul hw).contMDiff)
  have hcg : ContMDiff 𝓘(ℝ, ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ fun s => (c s, g s) :=
    hcs.prodMk hg.contMDiff
  refine ⟨fun i => (contMDiff_thickMatrix A).comp hcg, fun i s => ?_, fun i s => ?_,
    fun i j s s' he => ⟨Subsingleton.elim i j, ?_⟩,
    fun _ _ => BoundarylessManifold.isInteriorPoint⟩
  · refine congrArg (thickMatrix A) (Prod.ext (Prod.ext ?_ ?_) (hgp s))
    · exact exp_two_pi_mul_eq_iff.2 ⟨-k, by rw [huk]; push_cast; ring⟩
    · show Circle.exp (2 * π * w (s + 1)) = _
      rw [hwp s]
  · have hcomp := mfderiv_comp s ((contMDiff_thickMatrix A).mdifferentiableAt (x := (c s, g s))
      (by simp)) (hcg.mdifferentiableAt (x := s) (by simp))
    show Injective (mfderiv 𝓘(ℝ, ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (thickMatrix A ∘ fun s => (c s, g s)) s)
    rw [hcomp]
    refine (injective_mfderiv_thickMatrix A _).comp ?_
    have hfst := mfderiv_comp s
      ((contMDiff_fst (I := ((𝓡 1).prod (𝓡 1))) (J := 𝓘(ℝ, ℝ)) (n := ∞)).mdifferentiableAt
          (x := (c s, g s))
        (by simp)) (hcg.mdifferentiableAt (x := s) (by simp))
    have h1 := (injective_mfderiv_expPair hu hw s).2 (hv s)
    change Injective (mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) c s) at h1
    rw [show c = Prod.fst ∘ fun s => (c s, g s) from rfl, hfst, ContinuousLinearMap.coe_comp] at h1
    exact h1.of_comp
  · have h := injective_thickMatrix A he
    simp only [Prod.mk.injEq] at h
    exact hinj s s' h.2 (exp_two_pi_mul_eq_iff.1 h.1.1) (exp_two_pi_mul_eq_iff.1 h.1.2)

variable {R : Type*} [CommRing R] {a z δ : R}

/-- **Knots over curves of the torus.**  Let the framing parameter be a unit.  A submodule which
contains the decorations of all slopes contains a knot over every one-curve diagram. -/
theorem exists_mk_mem_of_range_decorate (ha : IsUnit a)
    (S : Submodule R (FramedSkein (thickenedOrientation Surface.torusOrientation) a z δ))
    (hS : ∀ A, LinearMap.range (TorusAlgebra.decorate a z δ A) ≤ S)
    {γ : Fin 1 → ℝ → Circle × Circle} (h : IsDiagram ((𝓡 1).prod (𝓡 1)) γ) :
    ∃ (g : Fin 1 → ℝ → ℝ) (r : ℝ) (hg : IsHeights γ g) (hr : IsGap γ g r),
      FramedSkein.mk (thickenedOrientation Surface.torusOrientation) a z δ _
        (isBandFamily_liftBands h hg.contDiff hg.periodic hr) ∈ S := by
  obtain ⟨A, u, w, k, hu, hw, huk, hwp, hγ⟩ :=
    exists_adapted_coordinates (h.contMDiff 0) (h.periodic 0)
  have hγ' : ∀ s, γ 0 s =
      (thickMatrix A ((Circle.exp (2 * π * u s), Circle.exp (2 * π * w s)), 0)).1 := fun s =>
    congrArg Prod.fst (hγ s)
  have hmeet : ∀ {s s'}, γ 0 s = γ 0 s' ↔
      (∃ m : ℤ, u s' = u s + m) ∧ ∃ m : ℤ, w s' = w s + m := by
    intro s s'
    rw [← exp_two_pi_mul_eq_iff, ← exp_two_pi_mul_eq_iff]
    constructor
    · intro he
      have := injective_thickMatrix A
        ((hγ s).symm.trans ((congrArg (fun p => (p, (0 : ℝ))) he).trans (hγ s')))
      simpa using this
    · intro he
      rw [hγ', hγ', he.1, he.2]
  have hv : ∀ s, deriv u s ≠ 0 ∨ deriv w s ≠ 0 := by
    intro s
    set c : ℝ → Circle × Circle := fun s => (Circle.exp (2 * π * u s), Circle.exp (2 * π * w s))
    have hcs : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ c :=
      (contMDiff_circleExp.comp (contDiff_const.mul hu).contMDiff).prodMk
        (contMDiff_circleExp.comp (contDiff_const.mul hw).contMDiff)
    have hm : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ fun p => (thickMatrix A (p, 0)).1 :=
      contMDiff_fst.comp ((contMDiff_thickMatrix A).comp (contMDiff_id.prodMk contMDiff_const))
    refine (injective_mfderiv_expPair hu hw s).1 ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
    by_contra hne
    refine h.mfderiv_ne_zero 0 s (ContinuousLinearMap.ext_ring ?_)
    rw [show γ 0 = (fun p => (thickMatrix A (p, 0)).1) ∘ c from funext hγ',
      mfderiv_comp s (hm.mdifferentiableAt (by simp)) (hcs.mdifferentiableAt (by simp))]
    have hv' : mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) c s (1 : ℝ) = 0 := by
      let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
        mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) c s
      let x : ℝ := v
      have h1 : x • L 1 = L x := by rw [← map_smul, smul_eq_mul, mul_one]
      have h2 : L x = 0 := hv
      exact (smul_eq_zero.1 (h1.trans h2)).resolve_left hne
    exact (congrArg (fun p => mfderiv ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1))
      (fun q => (thickMatrix A (q, 0)).1) (c s) p) hv').trans (map_zero _)
  obtain ⟨θ, hθ⟩ := h.exists_angle
  set g : ℝ → ℝ := fun t => w t + cos (2 * π * (t - θ)) / 4 with hg_def
  have hgs : ContDiff ℝ ∞ g := hw.add ((Real.contDiff_cos.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))).div_const 4)
  have hgp : Periodic g 1 := fun t => by
    show w (t + 1) + cos (2 * π * (t + 1 - θ)) / 4 = w t + cos (2 * π * (t - θ)) / 4
    rw [hwp t, show 2 * π * (t + 1 - θ) = 2 * π * (t - θ) + 2 * π by ring, cos_add_two_pi]
  have hsame : ∀ {i j : Fin 1} {t t' : ℝ}, ¬ SameParam i t j t' → ¬ ∃ m : ℤ, t' = t + m :=
    fun {i j t t'} hne hm => hne ⟨Subsingleton.elim i j, hm⟩
  have hg : IsHeights γ fun _ => g := by
    refine ⟨fun _ => hgs, fun _ => hgp, fun i t j t' heq hne he => ?_⟩
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    obtain ⟨m, hm⟩ := (hmeet.1 heq).2
    have h1 := abs_le.1 (abs_cos_le_one (2 * π * (t - θ)))
    have h2 := abs_le.1 (abs_cos_le_one (2 * π * (t' - θ)))
    simp only [hg_def] at he
    have hm0 : m = 0 := by
      have hlo : (-1 : ℝ) < m := by linarith
      have hhi : (m : ℝ) < 1 := by linarith
      norm_cast at hlo hhi
      omega
    subst hm0
    exact hθ 0 t t' heq hne (by push_cast at hm; linarith)
  obtain ⟨r, hr⟩ := hg.exists_isGap h
  refine ⟨_, r, hg, hr, ?_⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hw.continuous.continuousOn
  have hbd : ∀ t, |w t| ≤ max M 0 := fun t => by
    have hf : w t = w (Int.fract t) := by
      rw [← Int.self_sub_floor]
      simpa using (hwp.sub_int_mul_eq (x := t) ⌊t⌋).symm
    rw [hf]
    exact (hM _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩).trans (le_max_left _ _)
  set δ₀ : ℝ := 1 / (4 * (max M 0 + 1)) with hδ₀
  have hM0 : (0 : ℝ) ≤ max M 0 := le_max_right _ _
  have hδpos : 0 < δ₀ := by positivity
  have hδ1 : δ₀ ≤ 1 := by
    rw [hδ₀, div_le_one (by positivity)]
    linarith
  have hθ₀ : ∀ t, |2 * π * (δ₀ * w t)| < π / 2 := fun t => by
    rw [abs_mul, abs_of_pos two_pi_pos, abs_mul, abs_of_pos hδpos]
    have h1 : δ₀ * |w t| < 1 / 4 := by
      rw [hδ₀, div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]
      linarith [hbd t]
    nlinarith [pi_pos]
  -- the curve of the annulus and its band
  set y : ℝ → ℝ := fun t => tan (2 * π * (δ₀ * w t)) with hy_def
  have hcos : ∀ t, 0 < cos (2 * π * (δ₀ * w t)) := fun t =>
    cos_pos_of_mem_Ioo (abs_lt.1 (hθ₀ t))
  have harctan : ∀ t, arctan (y t) = 2 * π * (δ₀ * w t) := fun t =>
    arctan_tan (abs_lt.1 (hθ₀ t)).1 (abs_lt.1 (hθ₀ t)).2
  set η : ℝ → Circle × ℝ := fun t => (Circle.exp (2 * π * u t), y t) with hη_def
  have hηs : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ η :=
    (contMDiff_circleExp.comp (contDiff_const.mul hu).contMDiff).prodMk
      (contDiff_iff_contDiffAt.2 fun t => (contDiffAt_tan.2 (hcos t).ne').comp t
        (contDiff_const.mul (contDiff_const.mul hw)).contDiffAt).contMDiff
  have haxis : axisAnnulus ∘ η =
      fun t => (Circle.exp (2 * π * u t), Circle.exp (2 * π * (δ₀ * w t))) := funext fun t => by
    simp [η, axisAnnulus, harctan]
  have hvδ : ∀ c : ℝ, c ≠ 0 → ∀ s, deriv u s ≠ 0 ∨ deriv (fun t => c * w t) s ≠ 0 := by
    intro c hc s
    refine (hv s).imp id fun h1 => ?_
    rw [deriv_const_mul]
    · exact mul_ne_zero hc h1
    · exact hw.differentiable (by simp) s
  have himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) η t ≠ 0 := fun t h0 => by
    have hinj := (injective_mfderiv_expPair hu (contDiff_const.mul hw) t).2 (hvδ δ₀ hδpos.ne' t)
    rw [← haxis, mfderiv_comp t (contMDiff_axisAnnulus.mdifferentiableAt (by simp))
      (hηs.mdifferentiableAt (by simp)), h0] at hinj
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (hinj (a₁ := (1 : ℝ)) (a₂ := (0 : ℝ)) rfl)
  have hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      fun _ : Fin 1 => verticalBand η g r := by
    refine isBandFamily_verticalBand (fun _ => hr.1) (fun _ => hηs) (fun _ => hgs) (fun _ s => ?_)
      (fun _ => hgp) (fun _ => himm) (fun i j s s' heq => ?_)
      fun _ _ => BoundarylessManifold.isInteriorPoint
    · refine Prod.ext (exp_two_pi_mul_eq_iff.2 ⟨-k, by rw [huk]; push_cast; ring⟩) ?_
      show tan (2 * π * (δ₀ * w (s + 1))) = _
      rw [hwp s]
    · obtain rfl := Subsingleton.elim i j
      by_cases hs : ∃ m : ℤ, s' = s + m
      · exact Or.inl ⟨rfl, hs⟩
      · refine Or.inr ?_
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 heq
        have h3 := congrArg arctan h2
        simp only [hη_def] at h3
        rw [harctan, harctan] at h3
        have h4 : w s = w s' := by
          simpa [pi_ne_zero, hδpos.ne'] using h3
        exact hr.2 0 s 0 s' (hmeet.2 ⟨exp_two_pi_mul_eq_iff.1 h1, 0, by simp [h4]⟩)
          fun hh => hs hh.2
  -- the family of cores
  set C : ℝ → Fin 1 → ℝ → (Circle × Circle) × ℝ := fun τ =>
    torusCurve A u (fun t => ((1 - τ) + τ * δ₀) * w t) g with hC_def
  have hC : IsCoreFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) C := by
    refine ⟨fun _ => contMDiff_torusCurve A (u := fun q : ℝ × ℝ => u q.2)
      (w := fun q : ℝ × ℝ => ((1 - q.1) + q.1 * δ₀) * w q.2) (g := fun q : ℝ × ℝ => g q.2)
      (hu.comp contDiff_snd) ((((contDiff_const.sub contDiff_fst)).add
        (contDiff_fst.mul contDiff_const)).mul (hw.comp contDiff_snd))
      (hgs.comp contDiff_snd), fun τ hτ => ?_⟩
    set c := (1 - τ) + τ * δ₀ with hc_def
    have hc0 : 0 < c := by
      rcases hτ.2.eq_or_lt with h1 | h1
      · rw [hc_def, h1]; linarith
      · have := mul_nonneg hτ.1 hδpos.le
        linarith
    have hc1 : c ≤ 1 := by nlinarith [hτ.1]
    refine isCoreSystem_torusCurve A hu (contDiff_const.mul hw) hgs huk
      (fun s => congrArg (c * ·) (hwp s)) hgp (hvδ c hc0.ne') fun s s' hgg hum hwm => ?_
    obtain ⟨m, hm⟩ := hwm
    have h1 := abs_le.1 (abs_cos_le_one (2 * π * (s - θ)))
    have h2 := abs_le.1 (abs_cos_le_one (2 * π * (s' - θ)))
    simp only [hg_def] at hgg
    have hm0 : m = 0 := by
      have hlo : (-1 : ℝ) < m := by nlinarith
      have hhi : (m : ℝ) < 1 := by nlinarith
      norm_cast at hlo hhi
      omega
    subst hm0
    have h4 : w s' = w s := mul_left_cancel₀ hc0.ne' (by simpa using hm)
    by_contra hs
    exact hg.ne 0 s 0 s' (hmeet.2 ⟨hum, 0, by simp [h4]⟩) (fun hh => hs hh.2)
      (by show g s = g s'; simp only [hg_def]; linarith)
  have hmap := FramedSkein.map_mk (o := thickenedOrientation annulusOrientation)
    (o' := thickenedOrientation Surface.torusOrientation) (a := a) (z := z) (δ := δ)
    (contMDiff_slopeEmbedding A) (injective_slopeEmbedding A) (preserves_slopeEmbedding A) _ hb
  have hE : finrank ℝ
      ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ) = 3 := by
    simp
  refine (mk_mem_iff_of_isCoreFamily S hE ha hC _
    (hb.comp_of_preserves (contMDiff_slopeEmbedding A) (injective_slopeEmbedding A)
      (preserves_slopeEmbedding A)) (fun i s => ?_) fun i s => ?_).2 (hS A ⟨_, hmap⟩)
  · obtain rfl := Subsingleton.elim i 0
    simp only [liftBands_apply, mul_zero, add_zero, C, torusCurve, sub_zero, zero_mul, one_mul]
    refine Prod.ext (hγ' s) ?_
    rw [thickMatrix_expPair]
  · simp only [C, torusCurve, sub_self, zero_add, one_mul]
    show thickMatrix A ((axisAnnulus ∘ η) s, g s + r * 0) = _
    rw [congrFun haxis s, mul_zero, add_zero]

end SkeinStructure.Spanning
