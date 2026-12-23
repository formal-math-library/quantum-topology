import Canon.Other.Proofs.Lemmas.Knot.Virtual.ShadowExtension
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Height

/-!
# The sign of a crossing with a parallel of a band

A curve crosses a parallel of an annular band positively exactly when it climbs, or, for a band
which reverses orientations, exactly when it descends.

## Main results

* `IsAnnularBand.exists_sign`
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff

namespace Canon.IsAnnularBand

open SmoothDisc (cross)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
include he

omit [IsManifold (𝓡 2) ∞ F] in
/-- The velocity of a parallel is the image of the first unit vector. -/
theorem velocity_parallel (s t : ℝ) :
    (he.parallel s).velocity t = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (t, s) ((1 : ℝ), (0 : ℝ)) := by
  have hd : HasFDerivAt (fun x : ℝ => (x, s)) (ContinuousLinearMap.inl ℝ ℝ ℝ) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const s t)
  have hc := mfderiv_comp (I' := 𝓘(ℝ, ℝ × ℝ)) t (g := e) (f := fun x : ℝ => (x, s))
    (he.contMDiff.mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hd.fderiv] at hc
  exact congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1) hc

/-- Whether a climbing curve crosses a parallel positively is the same all over the band. -/
theorem exists_sign (o : ManifoldOrientation (𝓡 2) F) :
    ∃ E : Bool, ∀ (g : SimpleClosedCurve (𝓡 2) F) (s t u : ℝ), e (t, s) = g u →
      deriv (fun u => bandHeight e (g u)) u ≠ 0 →
        (IsPositiveFrame (o.orient ((he.parallel s) t))
            (![(he.parallel s).velocity t, g.velocity u] ∘ Fin.cast finrank_euclideanSpace_fin) ↔
          (0 < deriv (fun u => bandHeight e (g u)) u ↔ E = true)) := by
  classical
  have : IsManifold (𝓡 2) 1 F := IsManifold.of_le (n := ∞) (by simp)
  let oP := ManifoldOrientation.ofVectorSpace (prodOrientation realOrientation realOrientation)
  let D : ℝ × ℝ → (ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) := fun q =>
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e q
  let Pos : ℝ × ℝ → Prop := fun q =>
    IsPositiveFrame (o.orient (e q)) (planeFrame (D q (1, 0)) (D q (0, 1)))
  -- the standard frame goes the same way everywhere
  have hconst : ∀ q, Pos q ↔ Pos 0 := fun q => by
    obtain ⟨o', h⟩ : ∃ o' : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ),
        (∀ p, o'.orient p = o'.orient 0) ∧ PreservesOrientationAt o' o e 0 := by
      rcases preservesOrientationAt_or_neg (o := oP) (o' := o) (he.bijective_mfderiv 0) with h | h
      exacts [⟨oP, fun p => rfl, h⟩,
        ⟨-oP, fun p => rfl, preservesOrientationAt_neg_left_iff.2 h⟩]
    have hframe : ∀ p, Pos p ↔ IsPositiveFrame (o'.orient 0)
        (![((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))] ∘ Fin.cast (by simp)) := fun p => by
      obtain ⟨hd, hiff⟩ := h.2.of_isPreconnected isPreconnected_univ
        (fun y _ => he.contMDiff.contMDiffAt.of_le (by simp))
        (fun y _ => he.bijective_mfderiv y) (mem_univ _) (mem_univ p)
      rw [h.1 p] at hiff
      refine Iff.trans (iff_of_eq ?_) (hiff _).symm
      refine congrArg (IsPositiveFrame (o.orient (e p))) (funext fun i => ?_)
      simp only [planeFrame, frameMap, comp_apply, D, differential]
      rw [show Fin.cast _ (Fin.cast hd i) = Fin.cast finrank_euclideanSpace_fin i from Fin.ext rfl]
      generalize Fin.cast finrank_euclideanSpace_fin i = j
      fin_cases j <;> rfl
    exact (hframe q).trans (hframe 0).symm
  refine ⟨decide (Pos 0), fun g s t u htu hne => ?_⟩
  obtain ⟨c, hc, hiff⟩ := exists_isPositiveFrame_planeFrame_iff (o.orient (e (t, s)))
  obtain ⟨z, hz⟩ : ∃ z : ℝ × ℝ, D (t, s) z = g.velocity u :=
    (he.bijective_mfderiv (t, s)).2 (g.velocity u)
  have hderiv : deriv (fun u => bandHeight e (g u)) u = z.2 := by
    have hcomp := mfderiv_comp (I' := 𝓡 2) u (g := bandHeight e) (f := g.toFun)
      (htu ▸ (he.contMDiffAt_bandHeight (t, s)).mdifferentiableAt (by simp))
      (g.contMDiff_toFun.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hcomp
    refine (congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hcomp).trans ?_
    change mfderiv (𝓡 2) 𝓘(ℝ) (bandHeight e) (g u) (g.velocity u) = z.2
    rw [← hz, ← htu]
    exact he.mfderiv_bandHeight (t, s) z
  have hcross : cross (D (t, s) (1, 0)) (D (t, s) z) =
      z.2 * cross (D (t, s) (1, 0)) (D (t, s) (0, 1)) := by
    have hlin : ∀ (L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (z : ℝ × ℝ),
        L z = z.1 • L (1, 0) + z.2 • L (0, 1) := fun L z => by
      rw [← map_smul, ← map_smul, ← map_add]; simp
    rw [hlin (D (t, s)) z]
    simp [cross]
    ring
  change IsPositiveFrame (o.orient (e (t, s)))
    (planeFrame ((he.parallel s).velocity t) (g.velocity u)) ↔ _
  rw [he.velocity_parallel, ← hz, show mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (t, s) = D (t, s) from rfl,
    decide_eq_true_iff, ← hconst (t, s), hderiv]
  refine ((hiff _ _).trans ?_).trans (iff_congr Iff.rfl (hiff _ _)).symm
  refine (iff_of_eq (congrArg (fun x => 0 < c * x) hcross)).trans ?_
  rw [hderiv] at hne
  have hK : c * cross (D (t, s) (1, 0)) (D (t, s) (0, 1)) ≠ 0 := by
    refine mul_ne_zero hc fun h0 => ?_
    obtain ⟨v, hv⟩ : ∃ v, D (t, s) v = EuclideanSpace.single 0 1 :=
      (he.bijective_mfderiv (t, s)).2 _
    obtain ⟨v', hv'⟩ : ∃ v, D (t, s) v = EuclideanSpace.single 1 1 :=
      (he.bijective_mfderiv (t, s)).2 _
    have h1 : cross (D (t, s) v) (D (t, s) v') =
        (v.1 * v'.2 - v.2 * v'.1) * cross (D (t, s) (1, 0)) (D (t, s) (0, 1)) := by
      have hlin : ∀ (L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (z : ℝ × ℝ),
          L z = z.1 • L (1, 0) + z.2 • L (0, 1) := fun L z => by
        rw [← map_smul, ← map_smul, ← map_add]; simp
      rw [hlin (D (t, s)) v, hlin (D (t, s)) v']
      simp [cross]
      ring
    rw [hv, hv', h0, mul_zero] at h1
    simp [cross] at h1
  rw [mul_left_comm]
  set K := c * cross (D (t, s) (1, 0)) (D (t, s) (0, 1))
  rcases hne.lt_or_gt with h | h
  · simp only [h.not_gt, false_iff, not_lt, mul_pos_iff, h, false_and, true_and, false_or]
    exact ⟨le_of_lt, fun h' => lt_of_le_of_ne h' hK⟩
  · simp only [h, true_iff, mul_pos_iff_of_pos_left h]

end Canon.IsAnnularBand

end
