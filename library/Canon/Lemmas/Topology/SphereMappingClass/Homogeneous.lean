/-
The unit sphere is homogeneous under homeomorphisms isotopic to the identity.
-/
import Canon.Lemmas.Topology.Isotopy
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Moving a point of the sphere by an isotopy

Any point `p` of the unit sphere of a real inner product space of dimension at least two is
moved to any other point `q` by a homeomorphism of the sphere that is isotopic to the identity.
The homeomorphism is the composite of two reflections, in the hyperplanes orthogonal to a
vector `w₀ ≠ 0` orthogonal to `p` and to `p - q`; the isotopy composes the first reflection with
the reflection in the hyperplane orthogonal to `(1 - t) w₀ + t (p - q)`, which never vanishes.

* `SphereMappingClass.exists_isotopicB_refl_apply_eq_of_finrank`: the statement for a real inner
  product space of finite dimension at least two.
* `SphereMappingClass.exists_isotopicB_refl_apply_eq`: the statement for the unit sphere of `ℝ³`.
-/

open Metric

open scoped RealInnerProductSpace unitInterval

namespace SphereMappingClass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The reflection in the hyperplane orthogonal to `w`, by its formula. -/
theorem reflection_orthogonal_singleton_apply (w x : E) :
    (ℝ ∙ w)ᗮ.reflection x = x - (2 * (⟪w, x⟫ / ‖w‖ ^ 2)) • w := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq, two_smul, neg_sub, two_mul, add_smul]

/-- The reflection in the hyperplane orthogonal to `w u` is continuous in the parameter `u` and
the point, when `w` is continuous and does not vanish. -/
theorem continuous_reflection_orthogonal_singleton {X : Type*} [TopologicalSpace X] {w y : X → E}
    (hw : Continuous w) (hy : Continuous y) (h0 : ∀ u, w u ≠ 0) :
    Continuous fun u => (ℝ ∙ w u)ᗮ.reflection (y u) := by
  simp only [reflection_orthogonal_singleton_apply]
  refine hy.sub ((continuous_const.mul ((hw.inner hy).div (hw.norm.pow 2) fun u => ?_)).smul hw)
  exact pow_ne_zero 2 (norm_ne_zero_iff.2 (h0 u))

/-- The homeomorphism of the unit sphere induced by a linear isometric equivalence is a
homeomorphism. -/
theorem isHomeomorph_sphere_map (U : E ≃ₗᵢ[ℝ] E) (f : sphere (0 : E) 1 → sphere (0 : E) 1)
    (hf : ∀ x, (f x : E) = U x) : IsHomeomorph f := by
  have h : f = U.toHomeomorph.subtype (p := fun x => x ∈ sphere (0 : E) 1)
      (q := fun x => x ∈ sphere (0 : E) 1) (fun x => by simp [U.norm_map]) :=
    funext fun x => Subtype.ext (hf x)
  rw [h]
  exact Homeomorph.isHomeomorph _

/-- A point `p` of the unit sphere is moved to any other point `q` by a homeomorphism isotopic to
the identity, if some nonzero vector is orthogonal to `p`. -/
theorem exists_isotopicB_refl_apply_eq_of_inner_eq_zero (p q : sphere (0 : E) 1) {w₀ : E}
    (hw₀ : w₀ ≠ 0) (hp : ⟪w₀, (p : E)⟫ = 0) :
    ∃ h : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1, h.IsotopicB (Homeomorph.refl _) ∧ h p = q := by
  have hnp : ‖(p : E)‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
  have hnq : ‖(q : E)‖ = 1 := mem_sphere_zero_iff_norm.1 q.2
  by_cases hpq : p = q
  · exact ⟨Homeomorph.refl _, Homeomorph.IsotopicB.refl _, hpq⟩
  -- the moving vector and the two reflections
  set w : I → E := fun t => (1 - (t : ℝ)) • w₀ + (t : ℝ) • ((p : E) - q) with hw
  have hwc : Continuous w := by fun_prop
  have hw0 : ∀ t, w t ≠ 0 := by
    intro t ht
    have h1 : ⟪w t, (p : E)⟫ = (t : ℝ) * (1 - ⟪(q : E), (p : E)⟫) := by
      simp only [hw, inner_add_left, inner_smul_left, inner_sub_left, hp, mul_zero, zero_add,
        real_inner_self_eq_norm_sq, hnp, RCLike.conj_to_real]
      ring
    rw [ht, inner_zero_left] at h1
    rcases mul_eq_zero.1 h1.symm with h2 | h2
    · apply hw₀
      simpa [hw, h2] using ht
    · apply hpq
      exact Subtype.ext ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) hnq hnp).1 (by linarith)).symm
  set R₀ : E ≃ₗᵢ[ℝ] E := (ℝ ∙ w₀)ᗮ.reflection with hR₀
  have hnorm : ∀ (t : I) (x : sphere (0 : E) 1),
      (ℝ ∙ w t)ᗮ.reflection (R₀ x) ∈ sphere (0 : E) 1 := fun t x => by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.1 x.2
  -- the isotopy and its last stage
  let F : C(I × sphere (0 : E) 1, sphere (0 : E) 1) :=
    ⟨fun a => ⟨(ℝ ∙ w a.1)ᗮ.reflection (R₀ a.2), hnorm a.1 a.2⟩,
      (continuous_reflection_orthogonal_singleton (hwc.comp continuous_fst)
        (R₀.continuous.comp (continuous_subtype_val.comp continuous_snd))
        fun a => hw0 a.1).subtype_mk _⟩
  have hF : ∀ t : I, IsHomeomorph fun x => F (t, x) := fun t =>
    isHomeomorph_sphere_map (R₀.trans (ℝ ∙ w t)ᗮ.reflection) _ fun x => rfl
  have hw1 : w 1 = (p : E) - q := by simp [hw]
  have hwz : w 0 = w₀ := by simp [hw]
  refine ⟨(hF 1).homeomorph, (Homeomorph.isotopic_iff.2 ⟨F, fun x => ?_, fun x => rfl, hF⟩).symm,
    ?_⟩
  · refine Subtype.ext ?_
    change (ℝ ∙ w 0)ᗮ.reflection (R₀ x) = x
    rw [hwz, hR₀, Submodule.reflection_reflection]
  · refine Subtype.ext ?_
    change (ℝ ∙ w 1)ᗮ.reflection (R₀ p) = q
    rw [hw1, hR₀, Submodule.reflection_mem_subspace_eq_self
      (Submodule.mem_orthogonal_singleton_iff_inner_right.2 hp),
      Submodule.reflection_sub (hnp.trans hnq.symm)]

/-- In a real inner product space of finite dimension at least two, any point of the unit sphere
is moved to any other by a homeomorphism of the sphere isotopic to the identity. -/
theorem exists_isotopicB_refl_apply_eq_of_finrank [FiniteDimensional ℝ E]
    (hE : 1 < Module.finrank ℝ E) (p q : sphere (0 : E) 1) :
    ∃ h : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1, h.IsotopicB (Homeomorph.refl _) ∧ h p = q := by
  have hp0 : (p : E) ≠ 0 := ne_zero_of_mem_unit_sphere p
  have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (p : E))
  rw [finrank_span_singleton hp0] at h1
  have h2 : (ℝ ∙ (p : E))ᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at h1
    omega
  obtain ⟨w₀, hw₀, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h2
  exact exists_isotopicB_refl_apply_eq_of_inner_eq_zero p q hne
    (Submodule.mem_orthogonal_singleton_iff_inner_left.1 hw₀)

/-- Any point of the unit sphere of `ℝ³` is moved to any other by a homeomorphism of the sphere
isotopic to the identity. -/
theorem exists_isotopicB_refl_apply_eq (p q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ h : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      h.IsotopicB (Homeomorph.refl _) ∧ h p = q :=
  exists_isotopicB_refl_apply_eq_of_finrank (by simp) p q

end SphereMappingClass
