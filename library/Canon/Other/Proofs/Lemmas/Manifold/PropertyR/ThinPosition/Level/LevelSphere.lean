import Canon.Other.Proofs.Lemmas.Knot.SphereChart
import Canon.Other.Proofs.Lemmas.Manifold.Circle.Classification
import Canon.Other.Proofs.Lemmas.Manifold.Radial.Collar
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation

/-!
# The levels of the height as collared spheres

A level of the height on the three-sphere other than a pole is a round sphere about the origin in
space, with a collar along the radii on which the height grows.

## Main results

* `Canon.ThinPosition.exists_levelCollar`
-/

noncomputable section

open Set Function Metric Module Topology
open scoped Manifold ContDiff

namespace Canon.ThinPosition

open Manifold.RadialCollar

local instance levelSphere_fact_three :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

local instance levelSphere_fact_four :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- A level strictly between the poles has a collar on which the height crosses it upwards. -/
theorem exists_levelCollar {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    ∃ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → SphereThree, IsOpenEmbedding c ∧
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c ∧
      (∀ x : SphereThree, x.1 3 = r ↔ x ∈ range fun y => c (y, 0)) ∧
      ∀ y t, r < (c (y, t)).1 3 ↔ 0 < t := by
  obtain ⟨hr₁, hr₂⟩ := hr
  set a : ℝ := √((1 + r) / (1 - r)) with ha
  have hq : 0 < (1 + r) / (1 - r) := div_pos (by linarith) (by linarith)
  have ha0 : 0 < a := Real.sqrt_pos.2 hq
  have ha2 : a ^ 2 = (1 + r) / (1 - r) := Real.sq_sqrt hq.le
  have hr' : r = 1 - 2 / (a ^ 2 + 1) := by
    rw [ha2]
    field_simp [show (1 : ℝ) - r ≠ 0 by linarith]
    ring
  have hh : ∀ p : EuclideanSpace ℝ (Fin 3), (toSphereThree p).1 3 = 1 - 2 / (‖p‖ ^ 2 + 1) :=
    fun p => by
      have h : sqLength p = ‖p‖ ^ 2 := by
        simp [sqLength, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have := (sqLength_add_one_pos p).ne'
      rw [← h]
      simp [toSphereThree, SphereThree.mk']
      field_simp
      ring
  have hlt : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → (1 - 2 / (s ^ 2 + 1) < 1 - 2 / (t ^ 2 + 1) ↔ s < t) :=
    fun {s t} hs ht => by
      rw [sub_lt_sub_iff_left, div_lt_div_iff_of_pos_left two_pos (by positivity) (by positivity),
        add_lt_add_iff_right, sq_lt_sq₀ hs ht]
  have hlocT : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ toSphereThree :=
    isLocalDiffeomorph_of_bijective_mfderiv contMDiff_toSphereThree fun p =>
      (preservesOrientationAt_toSphereThree p).bijective
  set c := toSphereThree ∘ collarMap (0 : EuclideanSpace ℝ (Fin 3)) 1 a
  have hloc : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c := fun p =>
    (isLocalDiffeomorph_collarMap ha0 one_ne_zero p).comp _ _ (hlocT _)
  refine ⟨c, .of_continuous_injective_isOpenMap hloc.contMDiff.continuous
      (toSphereThree_injective.comp (injective_collarMap ha0 one_ne_zero))
      hloc.isLocalHomeomorph.isOpenMap, hloc, fun x => ?_, fun y t => ?_⟩
  · constructor
    · intro hx
      have hne : x ≠ SphereThree.northPole := fun h => by
        rw [(SphereThree.eq_northPole_iff _).1 h] at hx
        linarith
      set p := ofSphereThree x
      have hp : toSphereThree p = x := toSphereThree_ofSphereThree hne
      have hpa : ‖p - 0‖ = a := by
        rw [sub_zero]
        rw [← hp, hh, hr'] at hx
        rcases lt_trichotomy ‖p‖ a with h | h | h
        · linarith [(hlt (norm_nonneg p) ha0.le).2 h]
        · exact h
        · linarith [(hlt ha0.le (norm_nonneg p)).2 h]
      obtain ⟨⟨y, t⟩, ht, hy⟩ :=
        (image_zero (c := (0 : EuclideanSpace ℝ (Fin 3))) (σ := 1) ha0 one_ne_zero).symm.subset hpa
      obtain rfl : t = 0 := ht
      exact ⟨y, by show toSphereThree _ = x; rw [hy, hp]⟩
    · rintro ⟨y, rfl⟩
      show (toSphereThree _).1 3 = r
      have h := norm_collarMap_sub (c := (0 : EuclideanSpace ℝ (Fin 3))) (σ := 1) ha0 (y, (0 : ℝ))
      rw [sub_zero, radius_zero] at h
      rw [hh, h, ← hr']
  · have h := norm_collarMap_sub (c := (0 : EuclideanSpace ℝ (Fin 3))) (σ := 1) ha0 (y, t)
    rw [sub_zero] at h
    show r < (toSphereThree _).1 3 ↔ _
    rw [hh, h, hr', hlt ha0.le (radius_pos ha0 _).le]
    have h' := (strictMono_radius ha0 one_pos).lt_iff_lt (a := 0) (b := t)
    rwa [radius_zero] at h'

end Canon.ThinPosition

end
