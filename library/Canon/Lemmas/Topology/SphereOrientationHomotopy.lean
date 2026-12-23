/-
An orientation-preserving injective map of a sphere is homotopic to the identity.
-/
import Canon.Lemmas.Topology.ConeExtension

/-!
# Orientation-preserving maps of a sphere and homotopy

An injective map `h` of the unit sphere of a finite-dimensional real inner product space extends
radially to an injective map `G` of the space.  For a centre `c` and a radius `r > 0` the
direction of `G (c + r u) - G c` is a map of the sphere; it is `h` for `c = 0`, `r = 1`, and near a
point where the local degree is one it is homotopic to the identity.

## Main results

* `Sphere.homotopic_id_of_isOrientationPreserving`
-/

open Metric Set Filter Topology

noncomputable section

namespace Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Classical in
/-- The radial extension of a map of the whole sphere, with value `0` at the origin. -/
def radialExtension (h : sphere (0 : E) 1 → sphere (0 : E) 1) (y : E) : E :=
  if hy : y = 0 then 0 else ‖y‖ • (h ⟨‖y‖⁻¹ • y, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]⟩ : E)

/-- The radial extension vanishes at the origin. -/
theorem radialExtension_zero (h : sphere (0 : E) 1 → sphere (0 : E) 1) :
    radialExtension h 0 = 0 := dif_pos rfl

/-- The radial extension keeps the norm. -/
theorem norm_radialExtension (h : sphere (0 : E) 1 → sphere (0 : E) 1) (y : E) :
    ‖radialExtension h y‖ = ‖y‖ := by
  unfold radialExtension
  split_ifs with hy
  · rw [hy]
  · rw [norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one]

/-- The radial extension on the ray through a point of the sphere. -/
theorem radialExtension_smul (h : sphere (0 : E) 1 → sphere (0 : E) 1) (p : sphere (0 : E) 1)
    {s : ℝ} (hs : 0 < s) : radialExtension h (s • (p : E)) = s • (h p : E) := by
  have hn : ‖s • (p : E)‖ = s := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hs.le]
  unfold radialExtension
  rw [dif_neg (smul_ne_zero hs.ne' (ne_zero_of_mem_unit_sphere p))]
  congr 1
  congr 2
  exact Subtype.ext (by simp only [hn, smul_smul, inv_mul_cancel₀ hs.ne', one_smul])

/-- The radial extension of a continuous map is continuous. -/
theorem continuous_radialExtension {h : sphere (0 : E) 1 → sphere (0 : E) 1} (hc : Continuous h) :
    Continuous (radialExtension h) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  rcases eq_or_ne y 0 with rfl | hy
  · rw [ContinuousAt, radialExtension_zero]
    refine squeeze_zero_norm (fun z => (norm_radialExtension h z).le) ?_
    exact tendsto_norm_zero
  · have hon : ContinuousOn (radialExtension h) {z | z ≠ 0} := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hν : Continuous fun z : {z : E // z ≠ 0} => ‖z.1‖⁻¹ • z.1 :=
        (continuous_subtype_val.norm.inv₀ fun z => norm_ne_zero_iff.2 z.2).smul
          continuous_subtype_val
      refine (continuous_subtype_val.norm.smul (continuous_subtype_val.comp
        (hc.comp (hν.subtype_mk fun z => by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.2 z.2)])))).congr fun z => ?_
      rw [Set.domRestrict_apply, radialExtension, dif_neg (show (z : E) ≠ 0 from z.2)]
      rfl
    exact hon.continuousAt (isOpen_ne.mem_nhds hy)

/-- The radial extension of an injective map is injective. -/
theorem radialExtension_injective {h : sphere (0 : E) 1 → sphere (0 : E) 1}
    (hi : Function.Injective h) : Function.Injective (radialExtension h) := by
  intro y y' he
  have hn : ‖y‖ = ‖y'‖ := by rw [← norm_radialExtension h y, he, norm_radialExtension]
  rcases eq_or_ne y 0 with rfl | hy
  · rw [norm_zero, eq_comm, norm_eq_zero] at hn
    exact hn.symm
  have hy' : y' ≠ 0 := norm_ne_zero_iff.1 (hn ▸ norm_ne_zero_iff.2 hy)
  unfold radialExtension at he
  rw [dif_neg hy, dif_neg hy'] at he
  simp only [← hn] at he
  have := congrArg Subtype.val
    (hi (Subtype.ext (smul_right_injective E (norm_ne_zero_iff.2 hy) he)))
  simp only at this
  exact smul_right_injective E (inv_ne_zero (norm_ne_zero_iff.2 hy)) this

/-- **An orientation-preserving injective map of the sphere is homotopic to the identity.** -/
theorem homotopic_id_of_isOrientationPreserving [FiniteDimensional ℝ E] [Nontrivial E]
    (h : C(sphere (0 : E) 1, sphere (0 : E) 1)) (hi : Function.Injective h)
    {f : ↥(Set.univ : Set (sphere (0 : E) 1)) → ↥(Set.univ : Set (sphere (0 : E) 1))}
    (hf : ∀ x, (f ⟨x, mem_univ x⟩).1 = h x) (hop : IsOrientationPreserving f) :
    h.Homotopic (ContinuousMap.id _) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let p₀ : sphere (0 : E) 1 := ⟨‖v‖⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]⟩
  set G := radialExtension h with hG
  have hGc : Continuous G := continuous_radialExtension h.continuous
  have hGi : Function.Injective G := radialExtension_injective hi
  have hloc : IsOrientationPreservingAt G (p₀ : E) :=
    (isOrientationPreserving_iff_of_radial (F := G) fun p s hs => by
      rw [hG, radialExtension_smul _ _ hs]
      exact congrArg (fun z : sphere (0 : E) 1 => s • (z : E)) (hf p.1).symm).1 hop p₀
        (by rw [interior_univ]; exact mem_univ _)
  obtain ⟨-, ε, hε, φ, ψ, hφ, hψ, ⟨H⟩⟩ := hloc
  -- the centre and the radius move
  have hvec : ∀ q : unitInterval × sphere (0 : E) 1,
      ((q.1 : ℝ) • (p₀ : E) + ((1 - (q.1 : ℝ)) + (q.1 : ℝ) * (ε / 2)) • (q.2 : E)) ≠
        (q.1 : ℝ) • (p₀ : E) := fun q he => by
    have hr : 0 < (1 - (q.1 : ℝ)) + (q.1 : ℝ) * (ε / 2) := by
      rcases eq_or_lt_of_le q.1.2.2 with h1 | h1
      · rw [h1]; linarith
      · have := q.1.2.1; positivity
    rw [add_eq_left, smul_eq_zero] at he
    exact he.elim hr.ne' (ne_zero_of_mem_unit_sphere q.2)
  let A : C(unitInterval × sphere (0 : E) 1, {z : E // z ≠ 0}) :=
    ⟨fun q => ⟨G ((q.1 : ℝ) • (p₀ : E) + ((1 - (q.1 : ℝ)) + (q.1 : ℝ) * (ε / 2)) • (q.2 : E)) -
        G ((q.1 : ℝ) • (p₀ : E)), sub_ne_zero.2 fun he => hvec q (hGi he)⟩,
      continuous_induced_rng.2 (by simp only [Function.comp_def]; fun_prop)⟩
  have hν : Continuous fun z : {z : E // z ≠ 0} => ‖z.1‖⁻¹ • z.1 :=
    (continuous_subtype_val.norm.inv₀ fun z => norm_ne_zero_iff.2 z.2).smul continuous_subtype_val
  let ν : C({z : E // z ≠ 0}, sphere (0 : E) 1) := ⟨fun z => ⟨‖z.1‖⁻¹ • z.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 z.2)]⟩, continuous_induced_rng.2 hν⟩
  let ι : C(sphere (0 : E) 1, {y : E // y ∈ ball (p₀ : E) ε \ {(p₀ : E)}}) :=
    ⟨fun u => ⟨(p₀ : E) + (ε / 2) • (u : E), by
      refine ⟨?_, fun he => ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere,
          mul_one, Real.norm_of_nonneg (by linarith)]
        linarith
      · rw [mem_singleton_iff, add_eq_left, smul_eq_zero] at he
        exact he.elim (fun h0 => by linarith) (ne_zero_of_mem_unit_sphere u)⟩,
      continuous_induced_rng.2 (by simp only [Function.comp_def]; fun_prop)⟩
  have h₁ : h.Homotopic (ν.comp (φ.comp ι)) := ⟨{
    toFun := fun q => ν (A q)
    continuous_toFun := ν.continuous.comp A.continuous
    map_zero_left := fun u => Subtype.ext (by
      have hu : G (u : E) = (h u : E) := by
        have := radialExtension_smul h u one_pos
        rwa [one_smul, one_smul] at this
      simp [ν, A, hG ▸ radialExtension_zero (h : sphere (0 : E) 1 → sphere (0 : E) 1), hu])
    map_one_left := fun u => Subtype.ext (by simp [ν, A, ι, hφ]) }⟩
  have h₂ : (ν.comp (φ.comp ι)).Homotopic (ν.comp (ψ.comp ι)) :=
    (ContinuousMap.Homotopic.refl ν).comp (ContinuousMap.Homotopic.comp ⟨H⟩ (.refl ι))
  have h₃ : ν.comp (ψ.comp ι) = ContinuousMap.id _ := ContinuousMap.ext fun u => Subtype.ext (by
    simp [ν, hψ, ι, norm_smul, smul_smul, abs_of_pos hε, hε.ne'])
  exact h₁.trans (h₃ ▸ h₂)

end Sphere

end
