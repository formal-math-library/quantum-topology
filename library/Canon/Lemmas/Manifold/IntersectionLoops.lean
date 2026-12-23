/-
Intersection numbers of closed curves.
-/
import Canon.Lemmas.Manifold.IntersectionInterior
import Canon.Lemmas.Manifold.Orientation.Circle
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Surface.Torus

/-!
# Intersection numbers of closed curves

Closed curves are maps of the line of period one here.  The number of points of such a curve on a
proper map `g`, over one period, does not change when the curve moves without meeting the boundary
of `g`.

## Main results

* `Manifold.finsum_loop_eq_of_homotopy`: the homotopy invariance.
-/

open Module Set Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold

variable {n : ℕ} [NeZero n] {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace n) S]
  [IsManifold (𝓡∂ n) ∞ S]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  {c : ℝ → N} {H : ℝ × ℝ → N} {g : S → N} {G : Type*} [AddCommGroup G] {κ : S → G}

/-- The circle, run through once in unit time. -/
def unitExp (θ : ℝ) : Circle :=
  Circle.exp (2 * π * θ)

/-- A closed curve of period one as a map of the circle. -/
def unitDescent (c : ℝ → N) : Circle → N :=
  circleDescent fun θ => c (θ / (2 * π))

omit [TopologicalSpace N] in
theorem unitDescent_comp_unitExp (hc : ∀ θ, c (θ + 1) = c θ) : unitDescent c ∘ unitExp = c := by
  funext θ
  have hper : Periodic (fun θ => c (θ / (2 * π))) (2 * π) := fun θ => by
    simp only [add_div, div_self (by positivity : (2 * π) ≠ 0), hc]
  refine (circleDescent_exp hper _).trans ?_
  rw [mul_div_cancel_left₀ _ (by positivity)]

theorem contMDiff_unitExp : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ unitExp :=
  contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff

theorem preservesAt_unitExp (θ : ℝ) :
    lineOrientation.PreservesAt Surface.circleOrientation unitExp θ := by
  have h1 : lineOrientation.PreservesAt lineOrientation (fun θ => 2 * π * θ) θ :=
    Orientation.preservesAt_real_of_deriv_pos rfl rfl (by
      rw [deriv_const_mul_field, deriv_id'']
      positivity)
  have h2 : lineOrientation.PreservesAt Surface.circleOrientation Circle.exp (2 * π * θ) :=
    Orientation.preservesAt_circleExp_of_pos rfl (Surface.circleFrame _) rfl
      ((Surface.circleFrame_apply _ 0).trans (Surface.circleTangent_exp _)) one_pos
  exact h2.comp h1 (contMDiff_circleExp.mdifferentiableAt one_ne_zero)
    (mdifferentiableAt_iff_differentiableAt.2 (by fun_prop))

theorem bijOn_unitExp : BijOn unitExp (Ico 0 1) univ := by
  refine ⟨mapsTo_univ _ _, fun s hs t ht h => ?_, fun z _ => ?_⟩
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have h1 : s = t + m := mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) (by rw [hm]; ring)
    have h2 : (m : ℝ) < 1 ∧ -1 < (m : ℝ) := ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
    have h3 : m = 0 := by
      have h4 : m < 1 ∧ -1 < m := ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩
      omega
    rw [h1, h3, Int.cast_zero, add_zero]
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    refine ⟨Int.fract (t / (2 * π)), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
      Circle.exp_eq_exp.2 ⟨-⌊t / (2 * π)⌋, ?_⟩⟩
    rw [Int.fract, mul_sub, mul_div_cancel₀ _ (by positivity)]
    push_cast
    ring

omit [FiniteDimensional ℝ EN] [IsManifold IN ∞ N] in
/-- A smooth family of closed curves gives a smooth family of maps of the circle. -/
theorem contMDiff_unitDescent (hH : ContMDiff 𝓘(ℝ, ℝ × ℝ) IN ∞ H)
    (hper : ∀ t θ, H (t, θ + 1) = H (t, θ)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) IN ∞
      fun p : ℝ × Circle => unitDescent (fun θ => H (p.1, θ)) p.2 := by
  intro p
  have hper' (t : ℝ) : Periodic (fun θ => H (t, θ / (2 * π))) (2 * π) := fun θ => by
    simp only [add_div, div_self (by positivity : (2 * π) ≠ 0), hper]
  have h : (fun q : ℝ × Circle => unitDescent (fun θ => H (q.1, θ)) q.2) =
      fun q => H (q.1, circleSection p.2 q.2 / (2 * π)) := funext fun q =>
    congrFun (circleDescent_eq_comp_circleSection (hper' q.1) p.2) q.2
  rw [h]
  refine (hH _).comp p (contMDiffAt_fst.prodMk_space ?_)
  exact ((contDiff_id.div_const _).contMDiff _).comp p
    ((contMDiffAt_circleSection p.2).comp p contMDiffAt_snd)

/-- The crossings of a closed curve over one period are those of its map of the circle. -/
theorem finsum_mem_intersectionSign_smul_eq (oS : Orientation (𝓡∂ n) S) (oN : Orientation IN N)
    (hc : MDifferentiable (𝓡 1) IN (unitDescent c)) (hper : ∀ θ, c (θ + 1) = c θ)
    (hg : MDifferentiable (𝓡∂ n) IN g) :
    ∑ᶠ q ∈ Ico (0 : ℝ) 1 ×ˢ (univ : Set S),
        intersectionSign lineOrientation oS oN c g q.1 q.2 • κ q.2 =
      ∑ᶠ p : Circle × S,
        intersectionSign Surface.circleOrientation oS oN (unitDescent c) g p.1 p.2 • κ p.2 := by
  refine (finsum_mem_eq_of_bijOn (Prod.map unitExp id) ?_ fun q _ => ?_).trans (finsum_mem_univ _)
  · have := bijOn_unitExp.prodMap (bijOn_id (univ : Set S))
    rwa [univ_prod_univ] at this
  · have h := DiscEmbedding.intersectionSign_comp (σ := unitExp) (τ := id) (a := q.1) (b := q.2) oN
      (preservesAt_unitExp q.1) (oS.preservesAt_id q.2)
      (contMDiff_unitExp.mdifferentiableAt (by simp)) mdifferentiableAt_id (hc _) (hg _)
    rw [unitDescent_comp_unitExp hper, comp_id] at h
    exact congrArg (· • κ q.2) h

omit [IsManifold (𝓡∂ n) ∞ S] [FiniteDimensional ℝ EN] [IsManifold IN ∞ N] in
/-- A closed curve and its map of the circle are transverse to the same maps. -/
theorem transverse_unitDescent (hc : MDifferentiable (𝓡 1) IN (unitDescent c))
    (hper : ∀ θ, c (θ + 1) = c θ) (h : Transverse 𝓘(ℝ, ℝ) (𝓡∂ n) IN c g) :
    Transverse (𝓡 1) (𝓡∂ n) IN (unitDescent c) g := by
  intro z b he y
  obtain ⟨θ, -, rfl⟩ := bijOn_unitExp.surjOn (mem_univ z)
  have hcθ : unitDescent c (unitExp θ) = c θ := congrFun (unitDescent_comp_unitExp hper) θ
  obtain ⟨⟨v, w⟩, hvw⟩ := h θ b (hcθ.symm.trans he) y
  have hd := mfderiv_comp θ (hc (unitExp θ)) (contMDiff_unitExp.mdifferentiableAt (by simp))
  rw [unitDescent_comp_unitExp hper] at hd
  refine ⟨(mfderiv 𝓘(ℝ, ℝ) (𝓡 1) unitExp θ v, w), Eq.trans ?_ hvw⟩
  exact congrArg (· + (show EN from mfderiv (𝓡∂ n) IN g b w)) (DFunLike.congr_fun hd v).symm

/-- **Homotopy invariance for closed curves**: closed curves which move without meeting the boundary
of a proper map `g` keep the number of their points on `g`, counted with signs and locally constant
weights. -/
theorem finsum_loop_eq_of_homotopy [T2Space S] [T2Space N] [IN.Boundaryless]
    (oS : Orientation (𝓡∂ n) S) (oN : Orientation IN N)
    (hdim : 1 + n = finrank ℝ EN) (hH : ContMDiff 𝓘(ℝ, ℝ × ℝ) IN ∞ H)
    (hper : ∀ t θ, H (t, θ + 1) = H (t, θ)) (hg : ContMDiff (𝓡∂ n) IN ∞ g)
    (hgp : IsProperMap g) (hκ : IsLocallyConstant κ)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ, ∀ b ∈ (𝓡∂ n).boundary S, H (t, θ) ≠ g b)
    (h₀ : Transverse 𝓘(ℝ, ℝ) (𝓡∂ n) IN (fun θ => H (0, θ)) g)
    (h₁ : Transverse 𝓘(ℝ, ℝ) (𝓡∂ n) IN (fun θ => H (1, θ)) g) :
    ∑ᶠ q ∈ Ico (0 : ℝ) 1 ×ˢ (univ : Set S),
        intersectionSign lineOrientation oS oN (fun θ => H (0, θ)) g q.1 q.2 • κ q.2 =
      ∑ᶠ q ∈ Ico (0 : ℝ) 1 ×ˢ (univ : Set S),
        intersectionSign lineOrientation oS oN (fun θ => H (1, θ)) g q.1 q.2 • κ q.2 := by
  have hs := contMDiff_unitDescent hH hper
  have hst (t : ℝ) : MDifferentiable (𝓡 1) IN (unitDescent fun θ => H (t, θ)) :=
    (hs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
  have hgd := hg.mdifferentiable (by simp)
  rw [finsum_mem_intersectionSign_smul_eq oS oN (hst 0) (hper 0) hgd,
    finsum_mem_intersectionSign_smul_eq oS oN (hst 1) (hper 1) hgd]
  refine finsum_intersectionSign_smul_eq_of_homotopy _ oS oN
    (by rw [finrank_euclideanSpace_fin, hdim]) hs hg hgp hκ (fun t ht z b hb' => ?_)
    (transverse_unitDescent (hst 0) (hper 0) h₀) (transverse_unitDescent (hst 1) (hper 1) h₁)
  obtain ⟨θ, -, rfl⟩ := bijOn_unitExp.surjOn (mem_univ z)
  rw [show unitDescent (fun θ => H (t, θ)) (unitExp θ) = H (t, θ) from
    congrFun (unitDescent_comp_unitExp (hper t)) θ]
  exact hb t ht θ b hb'

end Manifold
