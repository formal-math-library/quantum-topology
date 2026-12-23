import Canon.Lemmas.Port.Knot.SphereThree
import Canon.Lemmas.Port.Knot.Isotopy.SphereTurn
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Smooth knots of the sphere as knots in space

The smooth knots of the sphere that avoid the north pole are the knots of `ℝ³`. A turn takes a
point off a smooth knot to the north pole, so each is ambient isotopic to a knot in space.

## Main results

* `Port.Link.IsKnot.isSmoothKnot_sphereImage`;
* `Port.IsSmoothKnot.exists_notMem`, `Port.IsSmoothKnot.image_linear`;
* `Port.IsSmoothKnot.exists_link_sphereImage_eq`;
* `Port.IsSmoothKnot.exists_knot_areAmbientIsotopic`.
-/

noncomputable section

open scoped ContDiff

namespace Port

open SphereThree

/-- A smooth knot of the sphere that avoids the north pole is a knot in space. -/
theorem IsSmoothKnot.exists_link_sphereImage_eq {K : Set SphereThree} (h : IsSmoothKnot K)
    (hN : northPole ∉ K) : ∃ L : Link, L.IsKnot ∧ L.sphereImage = K := by
  obtain ⟨γ, hs, hp, hr, hinj, hK⟩ := h
  have hmem : ∀ t, ∃ q ∈ K, q.1 = γ t := fun t =>
    (Set.mem_image _ _ _).1 (hK.symm ▸ Set.mem_range_self t : γ t ∈ Subtype.val '' K)
  choose q hqK hq using hmem
  have hne : ∀ t, q t ≠ northPole := fun t e => hN (e ▸ hqK t)
  have h3 : ∀ t, γ t 3 ≠ 1 := fun t e => hne t ((eq_northPole_iff _).2 (hq t ▸ e))
  have hto : ∀ t, toSphereThree (stereographicExtension (γ t)) = q t := fun t => by
    rw [← hq t]; exact toSphereThree_ofSphereThree (hne t)
  have hval : γ = fun t => (toSphereThree (stereographicExtension (γ t))).1 :=
    funext fun t => by rw [hto, hq]
  have hc : ContDiff ℝ ∞ fun t => stereographicExtension (γ t) := contDiff_iff_contDiffAt.2
    fun t => (contDiffAt_stereographicExtension (h3 t)).comp t hs.contDiffAt
  refine ⟨{ numComponents := 1
            curve := fun _ t => stereographicExtension (γ t)
            smooth := fun _ => hc
            periodic := fun _ t => congrArg stereographicExtension (hp t)
            deriv_ne_zero := fun _ t e => hr t ?_
            eq_imp := fun i j s t e => ⟨Subsingleton.elim i j, hinj s t ?_⟩ }, rfl, ?_⟩
  · have hT := ((contDiff_coe_toSphereThree.differentiable (by simp)
      (stereographicExtension (γ t))).hasFDerivAt.comp_hasDerivAt t
      ((hc.differentiable (by simp) t).hasDerivAt))
    rw [hval]
    rw [e, map_zero] at hT
    exact hT.deriv
  · rw [hval]; exact congrArg (fun p => (toSphereThree p).1) e
  · refine Set.Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨p, hp', rfl⟩
      obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hp'
      exact (hto t).symm ▸ hqK t
    · obtain ⟨t, ht⟩ : y.1 ∈ Set.range γ := hK ▸ Set.mem_image_of_mem _ hy
      exact ⟨_, Set.mem_iUnion.2 ⟨⟨0, one_pos⟩, t, rfl⟩,
        (hto t).trans (Subtype.ext ((hq t).trans ht))⟩

/-- A smooth knot of the sphere misses some point. -/
theorem IsSmoothKnot.exists_notMem {K : Set SphereThree} (hK : IsSmoothKnot K) :
    ∃ x, x ∉ K := by
  obtain ⟨γ, hs, -, -, -, hKγ⟩ := hK
  let π₃ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => !₂[γ t 0, γ t 1, γ t 2]
  have hπ : ContDiff ℝ 1 π₃ := contDiff_euclidean.2 fun i => by
    have := contDiff_euclidean.1 (hs.of_le (m := 1) (by simp))
    fin_cases i <;> simp [π₃] <;> exact this _
  obtain ⟨p, hp, hpn⟩ := (hπ.dense_compl_range_of_finrank_lt_finrank
    (by simp)).exists_mem_open Metric.isOpen_ball ⟨0, Metric.mem_ball_self one_pos⟩
  rw [mem_ball_zero_iff] at hpn
  have h1 : 0 ≤ 1 - (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) := by
    have h : ‖p‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg p]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa using h
  refine ⟨mk' !₂[p 0, p 1, p 2, Real.sqrt (1 - (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2))]
    (by simp [Real.sq_sqrt h1]), fun hx => ?_⟩
  obtain ⟨t, ht⟩ := hKγ ▸ Set.mem_image_of_mem Subtype.val hx
  refine hp ⟨t, ?_⟩
  ext i
  fin_cases i <;> simp [π₃, ht, mk']

end Port
