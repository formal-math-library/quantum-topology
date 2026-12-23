import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.AdaptedMarking.Crossing
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.AdaptedMarking.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Group
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.SplittingSurface

/-!
# Adapted markings of a splitting along a thickened surface

A splitting of positive genus that runs along a thickened surface of genus one has a marking whose
first two generators are the circles of its torus and whose others keep away from the far torus.

Route: the torus at height `0` is carried by a homeomorphism of the splitting surface with the
standard surface onto the first handle, up to a reflection, and the standard generators are
carried back.

## Main results

* `Canon.CassonHeegaard.IsThickSurface.exists_isAdapted_isOuterMarking`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval
open Path.Homotopic.Quotient (mk)

namespace Canon.CassonHeegaard

open HandlebodyProfile

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {K : Set M}
  {e : (Circle × Circle) × ℝ → M} {g : ℕ} {U V : Set M}

/-- The torus at height `0` in the splitting surface carries fitting standard generators. -/
theorem IsThickSurface.exists_hasTorusGenerators (he : IsThickSurface o K e)
    (hs : SplitsAlong U V e) (hUV : IsHeegaardSplitting g U V) (hg : 0 < g) :
    ∃ j : Circle × Circle → ↥(U ∩ V),
      (∀ z ∉ puncture, (j z : M) = e (z, 0)) ∧ HasTorusGenerators g j := by
  classical
  have hdom : ∀ {z : Circle × Circle} (_ : z ∉ puncture) (t : ℝ), (z, t) ∈ thickDomain :=
    fun hz _ => hz
  have hmem : ∀ z ∉ puncture, e (z, 0) ∈ U ∩ V := fun z hz =>
    ⟨(hs.mem_left _ (hdom hz 0)).2 le_rfl, (hs.mem_right _ (hdom hz 0)).2 le_rfl⟩
  have htb : torusBase ∉ puncture :=
    compl_image_ball_subset (by norm_num) (outerTorus_eq.le (circle_mem_outerTorus _).1)
  let x₀ : ↥(U ∩ V) := ⟨_, hmem _ htb⟩
  let j : Circle × Circle → ↥(U ∩ V) := fun z =>
    if hz : z ∈ puncture then x₀ else ⟨e (z, 0), hmem z hz⟩
  have hj : ∀ z ∉ puncture, (j z : M) = e (z, 0) := fun z hz => by simp [j, hz]
  have hje : IsOpenEmbedding fun z : (punctureᶜ : Set (Circle × Circle)) => j z := by
    refine .of_continuous_injective_isOpenMap (continuous_induced_rng.2 ?_) (fun z w h => ?_)
      fun W hW => ?_
    · exact (he.contMDiffOn.continuousOn.comp_continuous
        (f := fun z : (punctureᶜ : Set (Circle × Circle)) => ((z : Circle × Circle), (0 : ℝ)))
        (by fun_prop) fun z => hdom z.2 0).congr fun z => (hj z z.2).symm
    · have := congrArg Subtype.val h
      simp only [hj _ z.2, hj _ w.2] at this
      exact Subtype.ext (congrArg Prod.fst (he.injOn (hdom z.2 0) (hdom w.2 0) this))
    · obtain ⟨W', hW', rfl⟩ := hW
      have hp : IsClosed puncture := puncture_eq ▸ isClosed_image_closedBall 1
      refine ⟨e '' ((W' ∩ punctureᶜ) ×ˢ univ), he.isOpen_image
        ((hW'.inter hp.isOpen_compl).prod isOpen_univ) (fun p hp => hp.1.2), ?_⟩
      ext x
      constructor
      · rintro ⟨⟨z, t⟩, ⟨⟨hzW, hz⟩, -⟩, hx⟩
        have ht : t = 0 := le_antisymm ((hs.mem_left _ (hdom hz t)).1 (hx ▸ x.2.1))
          ((hs.mem_right _ (hdom hz t)).1 (hx ▸ x.2.2))
        subst ht
        exact ⟨⟨z, hz⟩, hzW, Subtype.ext ((hj z hz).trans hx)⟩
      · rintro ⟨⟨z, hz⟩, hzW, rfl⟩
        exact ⟨(z, 0), ⟨⟨hzW, hz⟩, trivial⟩, (hj z hz).symm⟩
  obtain ⟨f⟩ := hUV.nonempty_homeomorph_surface
  exact ⟨j, hj, hasTorusGenerators_of_isOpenEmbedding f hg hje⟩

/-- A splitting of positive genus along a thickened surface of genus one has a marking that is
adapted to it and outer. -/
theorem IsThickSurface.exists_isAdapted_isOuterMarking (he : IsThickSurface o K e)
    (hs : SplitsAlong U V e) (hUV : IsHeegaardSplitting g U V) (hg : 0 < g) :
    ∃ m : HeegaardMarking o g U V, IsAdapted m e ∧ IsOuterMarking m e := by
  obtain ⟨j, hj, a, b, hab, hpq, hout, -⟩ := he.exists_hasTorusGenerators hs hUV hg
  have hsub : ∀ {z}, z ∈ outerTorus → z ∉ puncture := fun hz =>
    compl_image_ball_subset (by norm_num) (outerTorus_eq.le hz)
  obtain ⟨φ, hφ, hφo, hφU, hφV, hφ0, hφs⟩ := he.exists_crossingChart hs
  obtain ⟨eU⟩ := hUV.isHandlebody_left.nonempty_mulEquiv_freeGroup
    (inclusion inter_subset_left (j torusBase))
  obtain ⟨eV⟩ := hUV.isHandlebody_right.nonempty_mulEquiv_freeGroup
    (inclusion inter_subset_right (j torusBase))
  have hp' : ∀ r : ℝ, (j (Circle.exp r, Circle.exp Real.pi) : M) =
      e ((Circle.exp r, Circle.exp Real.pi), 0) := fun r =>
    hj _ (hsub (circle_mem_outerTorus r).1)
  have hq' : ∀ r : ℝ, (j (Circle.exp Real.pi, Circle.exp r) : M) =
      e ((Circle.exp Real.pi, Circle.exp r), 0) := fun r =>
    hj _ (hsub (circle_mem_outerTorus r).2)
  refine ⟨{
    splitting := hUV
    base := j torusBase
    a := a
    b := b
    generators := hab
    crossing := fun i hi => ?_
    freeLeft := eU
    freeRight := eV }, fun i hi => ?_, fun i hi k => ?_⟩
  · obtain ⟨p, q, hp, hq, hpt, hqt⟩ := hpq i hi
    have hcancel : ∀ s t : I, Circle.exp (Real.pi + 2 * Real.pi * s) =
        Circle.exp (Real.pi + 2 * Real.pi * t) →
        Circle.exp (2 * Real.pi * (s : ℝ)) = Circle.exp (2 * Real.pi * (t : ℝ)) := fun s t h => by
      simpa [Circle.exp_add] using h
    have hinj : ∀ {z w}, z ∈ outerTorus → w ∈ outerTorus → j z = j w → z = w :=
      fun {z w} hz hw h => by
      have := congrArg Subtype.val h
      rw [hj _ (hsub hz), hj _ (hsub hw)] at this
      exact congrArg Prod.fst (he.injOn (fun h => hsub hz h) (fun h => hsub hw h) this)
    refine ⟨φ, p, q, hφ, hφo, hφU, hφV, hφ0.trans (hj _ (hsub (circle_mem_outerTorus _).1)).symm,
      hp, hq, fun s hs t ht h => ?_, fun s hs t ht h => ?_, ?_, ?_⟩
    · rw [hpt, hpt] at h
      exact GenusOne.injOn_exp_unit hs ht (hcancel s t (Prod.ext_iff.1
        (hinj (circle_mem_outerTorus _).1 (circle_mem_outerTorus _).1 h)).1)
    · rw [hqt, hqt] at h
      exact GenusOne.injOn_exp_unit hs ht (hcancel s t (Prod.ext_iff.1
        (hinj (circle_mem_outerTorus _).2 (circle_mem_outerTorus _).2 h)).2)
    · refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨0, p.source⟩, ⟨0, q.source⟩⟩)
      rintro x ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
      rw [hqt, hpt] at ht
      have h := Prod.ext_iff.1
        (hinj (circle_mem_outerTorus _).2 (circle_mem_outerTorus _).1 ht)
      show p s = j torusBase
      rw [hpt]
      exact congrArg j (Prod.ext h.1.symm rfl)
    · have hnear : ∀ᶠ t : I in 𝓝[≠] 0, 0 < (t : ℝ) ∧ 2 * Real.pi * (t : ℝ) < 1 / 8 := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          ((continuous_const.mul continuous_subtype_val).tendsto' (0 : I) 0 (mul_zero _)
            (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)))] with t (ht : t ≠ 0) ht'
        exact ⟨lt_of_le_of_ne t.2.1 fun e => ht (Subtype.ext e.symm), ht'⟩
      filter_upwards [hnear] with t ⟨ht0, ht1⟩
      have hpos : 0 < 2 * Real.pi * (t : ℝ) := mul_pos Real.two_pi_pos ht0
      obtain ⟨s, hs, hs0, -⟩ := GenusOne.exists_arctan_eq (t := 2 * Real.pi * (t : ℝ))
        (by rw [abs_of_pos hpos]; exact ht1)
      obtain ⟨r, hr, -, hr0⟩ := GenusOne.exists_arctan_eq (t := -(2 * Real.pi * (t : ℝ)))
        (by rw [abs_neg, abs_of_pos hpos]; exact ht1)
      have hσ : Circle.exp (Real.pi + 2 * Real.pi * (σ t : ℝ)) =
          Circle.exp (Real.pi + -(2 * Real.pi * (t : ℝ))) :=
        exp_eq_of_sub_eq 1 (by rw [unitInterval.coe_symm_eq]; push_cast; ring)
      refine ⟨⟨s, hs0 hpos, ?_⟩, ⟨r, hr0 (neg_lt_zero.2 hpos), ?_⟩, ⟨s, hs0 hpos, ?_⟩,
        ⟨r, hr0 (neg_lt_zero.2 hpos), ?_⟩⟩
      · rw [(hφs s).1, hs, hpt, hp']
      · rw [(hφs r).1, hr, hpt, hp', hσ]
      · rw [(hφs s).2, hs, hqt, hq']
      · rw [(hφs r).2, hr, hqt, hq', hσ]
  · obtain ⟨p, q, hp, hq, hpt, hqt⟩ := hpq i hi
    exact ⟨p, q, hp, hq, fun t => by rw [hpt, hp'], fun t => by rw [hqt, hq']⟩
  · obtain ⟨x, w, c, hw, hc, heq⟩ := hout i hi k
    refine ⟨x, w, c, fun t => ?_, fun t => ?_, heq⟩
    · rw [hw, hj _ (hsub (diagonalArc_mem_outerTorus t))]
      rfl
    · rintro ⟨⟨z, s⟩, hz, h⟩
      obtain rfl : s = 0 := hz.1
      exact hc t ⟨z, hz, Subtype.ext ((hj z (hsub (mem_outerTorus_of_mem_farTorus hz))).trans h)⟩

end Canon.CassonHeegaard

end
