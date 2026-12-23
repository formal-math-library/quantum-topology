/-
Two changes of heights of one tangle with positively ordered images are isotopic.
-/
import Canon.Skein.MullerBasis
import Canon.Lemmas.Skein.DiagramClass.HeightChange

/-!
# Positively ordered images of one tangle under changes of heights

Let `T₁` and `T₂` be the images of a stated tangle `D` of an oriented surface under two changes
of heights `f₁` and `f₂`: smooth maps of the thickened surface which move every point along its
vertical line and are increasing on every vertical line.  The convex combinations
`(1 - u) f₁ + u f₂` are changes of heights, too, and they carry `D` to a smooth family of
boundary tangles from `T₁` to `T₂` as soon as the ends of `T₁` and of `T₂` over every boundary
edge come in the same order of heights.  This is the case when both tangles are positively
ordered and any two points of one boundary edge are comparable in the direction of the boundary.
The tangle `D` need not be in any special position.

## Main results

* `Skein.StatedTangle.isotopicB_of_heightChanges`: two positively ordered images of one stated
  tangle under changes of heights are isotopic.
* `Skein.StatedSkein.mk_eq_mk_of_heightChanges`: they have the same class in the stated skein
  module.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- A convex combination of two strict inequalities is a strict inequality. -/
private theorem convex_lt {u a₁ a₂ b₁ b₂ : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (ha : a₁ < b₁)
    (hb : a₂ < b₂) : (1 - u) * a₁ + u * a₂ < (1 - u) * b₁ + u * b₂ := by
  rcases h0.eq_or_lt with rfl | h0'
  · simpa using ha
  · nlinarith [mul_pos h0' (sub_pos.2 hb), mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 ha).le]

omit [FiniteDimensional ℝ E] in
/-- **Two changes of heights of one tangle with positively ordered images.**  Let the stated
tangles `T₁` and `T₂` of the oriented surface `S` be the images of the stated tangle `D` under
the changes of heights `(z, h) ↦ (z, f₁ (z, h))` and `(z, h) ↦ (z, f₂ (z, h))`, where `f₁` and
`f₂` are smooth with positive derivative in the height, with the states of the ends carried
along, and let both be positively ordered.  If any two different boundary points of one boundary
edge are comparable in the direction of the boundary, then `T₁` and `T₂` are isotopic: the
convex combinations of the two changes of heights carry `D` to a smooth family of boundary
tangles from `T₁` to `T₂`. -/
theorem StatedTangle.isotopicB_of_heightChanges {o : Manifold.Orientation I S}
    {T₁ T₂ D : StatedSurfaceTangle I S} {f₁ f₂ : S × ℝ → ℝ}
    (hf₁ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f₁)
    (hp₁ : ∀ z h, 0 < deriv (fun t => f₁ (z, t)) h)
    (e₁ : T₁.1.1 = (fun p : S × ℝ => (p.1, f₁ p)) '' D.1.1)
    (s₁ : ∀ l, T₁.1.2 l = (fun p : S × ℝ => (p.1, f₁ p)) '' D.1.2 l)
    (hf₂ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f₂)
    (hp₂ : ∀ z h, 0 < deriv (fun t => f₂ (z, t)) h)
    (e₂ : T₂.1.1 = (fun p : S × ℝ => (p.1, f₂ p)) '' D.1.1)
    (s₂ : ∀ l, T₂.1.2 l = (fun p : S × ℝ => (p.1, f₂ p)) '' D.1.2 l)
    (hT₁ : T₁.IsPositivelyOrdered o) (hT₂ : T₂.IsPositivelyOrdered o)
    (hcomp : ∀ v ∈ I.boundary S, ∀ w ∈ I.boundary S, v ≠ w →
      connectedComponentIn (I.boundary S) v = connectedComponentIn (I.boundary S) w →
      BoundaryPrecedes o v w ∨ BoundaryPrecedes o w v) :
    T₁.IsotopicB T₂ := by
  obtain ⟨n, m, c, a, σ, hpar, hB, he⟩ := D.2
  have hF : ∀ u : ℝ, ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun p : S × ℝ => (1 - u) * f₁ p + u * f₂ p := fun u =>
    (contMDiff_const.mul hf₁).add (contMDiff_const.mul hf₂)
  have hFpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z t,
      0 < deriv (fun s => (1 - u) * f₁ (z, s) + u * f₂ (z, s)) t := by
    intro u hu z t
    have d₁ : DifferentiableAt ℝ (fun s => f₁ (z, s)) t :=
      differentiableAt_of_deriv_ne_zero (hp₁ z t).ne'
    have d₂ : DifferentiableAt ℝ (fun s => f₂ (z, s)) t :=
      differentiableAt_of_deriv_ne_zero (hp₂ z t).ne'
    have e : deriv (fun s => (1 - u) * f₁ (z, s) + u * f₂ (z, s)) t =
        (1 - u) * deriv (fun s => f₁ (z, s)) t + u * deriv (fun s => f₂ (z, s)) t := by
      rw [deriv_fun_add (d₁.const_mul _) (d₂.const_mul _), deriv_const_mul _ d₁,
        deriv_const_mul _ d₂]
    rw [e]
    simpa using convex_lt hu.1 hu.2 (hp₁ z t) (hp₂ z t)
  have hmem₁ : ∀ p ∈ bandSystemSet c a, ((p.1, f₁ p) : S × ℝ) ∈ T₁.1.1 := fun p hp => by
    rw [e₁, hB]
    exact ⟨p, hp, rfl⟩
  have hmem₂ : ∀ p ∈ bandSystemSet c a, ((p.1, f₂ p) : S × ℝ) ∈ T₂.1.1 := fun p hp => by
    rw [e₂, hB]
    exact ⟨p, hp, rfl⟩
  have hFend : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandSystemSet c a, ∀ q ∈ bandSystemSet c a,
      p.1 ∈ I.boundary S → q.1 ∈ I.boundary S →
      connectedComponentIn (I.boundary S) p.1 = connectedComponentIn (I.boundary S) q.1 →
      (1 - u) * f₁ p + u * f₂ p = (1 - u) * f₁ q + u * f₂ q → p = q := by
    intro u hu p hp q hq hpb hqb hcc hpq
    by_contra hne
    have key : (f₁ p < f₁ q ∧ f₂ p < f₂ q) ∨ (f₁ q < f₁ p ∧ f₂ q < f₂ p) := by
      by_cases hfst : p.1 = q.1
      · have m₁ := strictMono_of_deriv_pos (hp₁ p.1)
        have m₂ := strictMono_of_deriv_pos (hp₂ p.1)
        have ep : p = (p.1, p.2) := rfl
        have eq : q = (p.1, q.2) := Prod.ext hfst.symm rfl
        rcases lt_or_gt_of_ne (fun h : p.2 = q.2 => hne (Prod.ext hfst h)) with h | h
        · left
          rw [ep, eq]
          exact ⟨m₁ h, m₂ h⟩
        · right
          rw [ep, eq]
          exact ⟨m₁ h, m₂ h⟩
      · rcases hcomp p.1 hpb q.1 hqb hfst hcc with h | h
        · exact Or.inl ⟨hT₁ _ (hmem₁ p hp) _ (hmem₁ q hq) h, hT₂ _ (hmem₂ p hp) _ (hmem₂ q hq) h⟩
        · exact Or.inr ⟨hT₁ _ (hmem₁ q hq) _ (hmem₁ p hp) h, hT₂ _ (hmem₂ q hq) _ (hmem₂ p hp) h⟩
    rcases key with ⟨k₁, k₂⟩ | ⟨k₁, k₂⟩
    · exact (convex_lt hu.1 hu.2 k₁ k₂).ne hpq
    · exact (convex_lt hu.1 hu.2 k₁ k₂).ne hpq.symm
  refine ⟨n, m, fun u i x => ((c i x).1, (1 - u) * f₁ (c i x) + u * f₂ (c i x)),
    fun u j x => ((a j x).1, (1 - u) * f₁ (a j x) + u * f₂ (a j x)), σ, ⟨fun i => ?_, fun j => ?_⟩,
    fun u hu => hpar.comp_heightChange (hF u) (hFpos u hu) (hFend u hu), ?_, ?_⟩
  · have hc : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ fun p : ℝ × ℝ × ℝ => c i p.2 :=
      (hpar.1.1.1 i).comp contDiff_snd.contMDiff
    have hu : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × ℝ × ℝ => p.1 :=
      contDiff_fst.contMDiff
    exact (contMDiff_fst.comp hc).prodMk
      (((contMDiff_const.sub hu).mul (hf₁.comp hc)).add (hu.mul (hf₂.comp hc)))
  · have ha : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ × ℝ => a j p.2)
        (univ ×ˢ bandRect) :=
      (hpar.1.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2
    have hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × ℝ × ℝ => p.1)
        (univ ×ˢ bandRect) := contDiff_fst.contMDiff.contMDiffOn
    exact (contMDiff_fst.comp_contMDiffOn ha).prodMk
      (((contMDiffOn_const.sub hu).mul (hf₁.comp_contMDiffOn ha)).add
        (hu.mul (hf₂.comp_contMDiffOn ha)))
  · refine Prod.ext ?_ (funext fun l => ?_)
    · rw [e₁, hB]
      simp only [sub_zero, one_mul, zero_mul, add_zero]
      exact (TangleStack.bandSystemSet_comp (fun p : S × ℝ => (p.1, f₁ p)) c a).symm
    · rw [s₁ l, he]
      simp only [sub_zero, one_mul, zero_mul, add_zero]
      exact (TangleStack.bandEnds_comp (fun p : S × ℝ => (p.1, f₁ p)) a σ l).symm
  · refine Prod.ext ?_ (funext fun l => ?_)
    · rw [e₂, hB]
      simp only [sub_self, zero_mul, one_mul, zero_add]
      exact (TangleStack.bandSystemSet_comp (fun p : S × ℝ => (p.1, f₂ p)) c a).symm
    · rw [s₂ l, he]
      simp only [sub_self, zero_mul, one_mul, zero_add]
      exact (TangleStack.bandEnds_comp (fun p : S × ℝ => (p.1, f₂ p)) a σ l).symm

/-- Two positively ordered images of one stated tangle of the oriented surface `S` under changes
of heights have the same class in the stated skein module, if any two different boundary points
of one boundary edge are comparable in the direction of the boundary. -/
theorem StatedSkein.mk_eq_mk_of_heightChanges {o : Manifold.Orientation I S}
    {T₁ T₂ D : StatedSurfaceTangle I S} {f₁ f₂ : S × ℝ → ℝ}
    (hf₁ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f₁)
    (hp₁ : ∀ z h, 0 < deriv (fun t => f₁ (z, t)) h)
    (e₁ : T₁.1.1 = (fun p : S × ℝ => (p.1, f₁ p)) '' D.1.1)
    (s₁ : ∀ l, T₁.1.2 l = (fun p : S × ℝ => (p.1, f₁ p)) '' D.1.2 l)
    (hf₂ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f₂)
    (hp₂ : ∀ z h, 0 < deriv (fun t => f₂ (z, t)) h)
    (e₂ : T₂.1.1 = (fun p : S × ℝ => (p.1, f₂ p)) '' D.1.1)
    (s₂ : ∀ l, T₂.1.2 l = (fun p : S × ℝ => (p.1, f₂ p)) '' D.1.2 l)
    (hT₁ : T₁.IsPositivelyOrdered o) (hT₂ : T₂.IsPositivelyOrdered o)
    (hcomp : ∀ v ∈ I.boundary S, ∀ w ∈ I.boundary S, v ≠ w →
      connectedComponentIn (I.boundary S) v = connectedComponentIn (I.boundary S) w →
      BoundaryPrecedes o v w ∨ BoundaryPrecedes o w v)
    (R : Type*) [CommRing R] (r : Rˣ) :
    StatedSkein.mk o R r T₁ = StatedSkein.mk o R r T₂ := by
  unfold StatedSkein.mk
  rw [Quot.sound
    (StatedTangle.isotopicB_of_heightChanges hf₁ hp₁ e₁ s₁ hf₂ hp₂ e₂ s₂ hT₁ hT₂ hcomp)]

end Skein
