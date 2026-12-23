import Canon.Other.Proofs.Lemmas.Knot.SphereThree
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.SphereTurn
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Smooth knots of the sphere as knots in space

The smooth knots of the sphere that avoid the north pole are the knots of `ℝ³`. A turn takes a
point off a smooth knot to the north pole, so each is ambient isotopic to a knot in space.

## Main results

* `Canon.Link.IsKnot.isSmoothKnot_sphereImage`;
* `Canon.IsSmoothKnot.exists_notMem`, `Canon.IsSmoothKnot.image_linear`;
* `Canon.IsSmoothKnot.exists_link_sphereImage_eq`;
* `Canon.IsSmoothKnot.exists_knot_areAmbientIsotopic`.
-/

noncomputable section

open scoped ContDiff

namespace Canon

open SphereThree

/-- A knot in space gives a smooth knot of the sphere. -/
theorem Link.IsKnot.isSmoothKnot_sphereImage {L : Link} (h : L.IsKnot) :
    IsSmoothKnot L.sphereImage := by
  have hone : ∀ i : Fin L.numComponents, i = ⟨0, by rw [h]; exact zero_lt_one⟩ :=
    fun i => Fin.ext (Nat.lt_one_iff.1 (i.2.trans_eq h))
  refine ⟨fun t => (toSphereThree (L.curve ⟨0, by rw [h]; exact zero_lt_one⟩ t)).1,
    contDiff_coe_toSphereThree.comp (L.smooth _), fun t => by simp [L.periodic _ t], fun t => ?_,
    fun s t hst => (L.eq_imp _ _ s t (toSphereThree_injective (Subtype.ext hst))).2, ?_⟩
  · exact deriv_coe_toSphereThree_comp_ne_zero ((L.smooth _).differentiable (by simp) t)
      (L.deriv_ne_zero _ t)
  · rw [Link.sphereImage, Link.image, Set.image_image, Set.image_iUnion]
    ext x
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨i, p, ⟨t, rfl⟩, rfl⟩
      rw [hone i]; exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, _, ⟨t, rfl⟩, rfl⟩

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

/-- A map of the sphere that is linear in the coordinates carries smooth knots to smooth knots. -/
theorem IsSmoothKnot.image_linear {K : Set SphereThree} (hK : IsSmoothKnot K)
    (R : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4)) {h : SphereThree → SphereThree}
    (hR : ∀ q, (h q).1 = R q.1) : IsSmoothKnot (h '' K) := by
  obtain ⟨γ, hs, hp, hr, hinj, hKγ⟩ := hK
  refine ⟨fun t => R (γ t), R.contDiff.comp hs, fun t => congrArg R (hp t), fun t => ?_,
    fun s t e => hinj s t (R.injective e), ?_⟩
  · have h1 := R.hasFDerivAt.comp_hasDerivAt t ((hs.differentiable (by simp) t).hasDerivAt)
    exact fun e => hr t (R.map_eq_zero_iff.1 (h1.deriv.symm.trans e))
  · rw [← Set.image_comp, show Set.range (fun t => R (γ t)) = R '' Set.range γ from
      Set.range_comp R γ, ← hKγ, ← Set.image_comp]
    exact Set.image_congr fun q _ => hR q

/-- Every smooth knot of the sphere is ambient isotopic to a knot in space. -/
theorem IsSmoothKnot.exists_knot_areAmbientIsotopic {K : Set SphereThree} (hK : IsSmoothKnot K) :
    ∃ L : Knot, AreAmbientIsotopic K L.1.sphereImage := by
  obtain ⟨x, hx⟩ := hK.exists_notMem
  obtain ⟨R, h, hh, hR, hxN⟩ := exists_linear_areIsotopic_apply_eq x northPole
  obtain ⟨L, hL, hLK⟩ := (hK.image_linear R hR).exists_link_sphereImage_eq
    fun ⟨y, hy, e⟩ => hx (h.injective (e.trans hxN.symm) ▸ hy)
  exact ⟨⟨L, hL⟩, h, hh, hLK.symm⟩

end Canon
