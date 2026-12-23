/-
The mapping classes of a sphere, given one reflection that represents the non-trivial one.
-/
import Canon.Lemmas.Topology.ConeExtension
import Canon.Lemmas.Topology.SphereIsotopyOrientation
import Canon.Surface.ExtendedMappingClassGroup
import Canon.Topology.Isotopy
import Canon.Topology.OrientationPreserving

/-!
# Homeomorphisms of a sphere up to isotopy and reflections

Any two reflections of a Euclidean space differ by an isometry joined to the identity, so their
restrictions to the unit sphere are isotopic, and a reflection does not preserve orientation.
Hence, if every homeomorphism of the sphere is isotopic to the identity or becomes so after one
reflection, the same holds with any other reflection, the extended mapping class group is
`{1, [r]}`, and the homeomorphisms that preserve orientation are those isotopic to the identity.

## Main results

* `Sphere.isotopicThrough_reflection`: restrictions of two reflections are isotopic.
* `Sphere.not_isOrientationPreserving_reflection`: a reflection does not preserve orientation.
* `Sphere.mappingClass_of_reflection`: the three conclusions from one reflection.
-/

open Metric Module

noncomputable section

namespace Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Isotopy in the sense of homotopy through homeomorphisms is isotopy through all
self-homeomorphisms. -/
theorem isotopicThrough_top_iff {X : Type*} [TopologicalSpace X] {f g : X ≃ₜ X} :
    Homeomorph.IsotopicThrough ⊤ f g ↔ f.IsotopicB g := by
  constructor
  · rintro ⟨H⟩
    refine ⟨{ H.toHomotopy with prop' := fun t => ?_ }⟩
    obtain ⟨k, -, hk⟩ := H.prop t
    show IsHomeomorph ⇑(H.toHomotopy.curry t)
    exact hk ▸ k.isHomeomorph
  · rintro ⟨H⟩
    refine ⟨{ H.toHomotopy with prop' := fun t => ?_ }⟩
    exact ⟨(H.prop t).homeomorph, Subgroup.mem_top _, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- Restrictions to the sphere of reflections in two hyperplanes are isotopic. -/
theorem isotopicThrough_reflection {v w : E} (hv : v ≠ 0) (hw : w ≠ 0) {r s : (sphere (0 : E) 1) ≃ₜ (sphere (0 : E) 1)}
    (hr : ∀ x, (r x : E) = (ℝ ∙ v)ᗮ.reflection (x : E))
    (hs : ∀ x, (s x : E) = (ℝ ∙ w)ᗮ.reflection (x : E)) :
    Homeomorph.IsotopicThrough ⊤ (r * s) 1 := by
  obtain ⟨Γ, hΓ, h0, h1⟩ := LinearIsometryEquiv.joinedToOne_reflection_mul_reflection hv hw
  have hm : ∀ (A : E ≃ₗᵢ[ℝ] E) (x : sphere (0 : E) 1), A (x : E) ∈ (sphere (0 : E) 1) := fun A x => by
    rw [mem_sphere_zero_iff_norm, A.norm_map, norm_eq_of_mem_sphere]
  refine Homeomorph.isotopicThrough_iff.2
    ⟨⟨fun p => ⟨Γ p.1 (p.2 : E), hm _ _⟩, Continuous.subtype_mk (hΓ.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))) _⟩,
      fun x => Subtype.ext ?_, fun x => Subtype.ext ?_, fun t => ?_⟩
  · show Γ (0 : ℝ) (x : E) = _
    rw [h0]
    exact ((hr (s x)).trans (by rw [hs x]; rfl)).symm
  · show Γ (1 : ℝ) (x : E) = _
    rw [h1]
    rfl
  · refine ⟨(Γ t).toHomeomorph.sets ?_, Subgroup.mem_top _, fun x => rfl⟩
    ext y
    simp

omit [FiniteDimensional ℝ E] in
/-- A restriction to the sphere of a reflection is its own inverse. -/
theorem reflection_mul_self {v : E} {r : (sphere (0 : E) 1) ≃ₜ (sphere (0 : E) 1)}
    (hr : ∀ x, (r x : E) = (ℝ ∙ v)ᗮ.reflection (x : E)) : r * r = 1 :=
  Homeomorph.ext fun x => Subtype.ext (by
    show (r (r x) : E) = x
    rw [hr, hr, Submodule.reflection_reflection])

/-- A homeomorphism isotopic to the identity preserves orientation. -/
theorem isOrientationPreserving_of_isotopicThrough {g : (sphere (0 : E) 1) ≃ₜ (sphere (0 : E) 1)}
    (hg : Homeomorph.IsotopicThrough ⊤ g 1) :
    IsOrientationPreserving (fun x : (Set.univ : Set (sphere (0 : E) 1)) =>
      (⟨g x, trivial⟩ : (Set.univ : Set (sphere (0 : E) 1)))) := by
  obtain ⟨H⟩ := hg.symm
  refine isOrientationPreserving_of_isotopy isOpen_univ
    (h := fun q => H (q.2, q.1)) (H.continuous.comp continuous_swap) (fun t => ?_)
    (fun x => H.apply_zero x) fun p => (H.apply_one _).symm
  obtain ⟨k, -, hk⟩ := H.prop t
  intro a b hab
  exact k.injective ((congrArg (fun φ : C(_, _) => φ a) hk).trans (hab.trans
    (congrArg (fun φ : C(_, _) => φ b) hk).symm))

/-- A reflection does not preserve orientation. -/
theorem not_isOrientationPreserving_reflection {v : E} (hv : v ≠ 0) {r : (sphere (0 : E) 1) ≃ₜ (sphere (0 : E) 1)}
    (hr : ∀ x, (r x : E) = (ℝ ∙ v)ᗮ.reflection (x : E)) :
    ¬ IsOrientationPreserving (fun x : (Set.univ : Set (sphere (0 : E) 1)) =>
      (⟨r x, trivial⟩ : (Set.univ : Set (sphere (0 : E) 1)))) := by
  intro h
  have : Nontrivial E := ⟨⟨v, 0, hv⟩⟩
  have hne : (interior (Set.univ : Set (sphere (0 : E) 1))).Nonempty := by
    rw [interior_univ]
    exact ⟨⟨‖v‖⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]⟩, trivial⟩
  have h1 := det_eq_one_of_isOrientationPreserving ((ℝ ∙ v)ᗮ.reflection) hne
    (fun p => hr p) h
  rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hv] at h1
  norm_num at h1

/-- If every homeomorphism of the sphere is isotopic to the identity, at once or after the
reflection `s`, then so it is with any reflection `r`, the extended mapping class group consists of
the classes of `1` and `r`, and a homeomorphism that preserves orientation is isotopic to the
identity. -/
theorem mappingClass_of_reflection {v w : E} (hv : v ≠ 0) (hw : w ≠ 0) {r s : (sphere (0 : E) 1) ≃ₜ (sphere (0 : E) 1)}
    (hr : ∀ x, (r x : E) = (ℝ ∙ v)ᗮ.reflection (x : E))
    (hs : ∀ x, (s x : E) = (ℝ ∙ w)ᗮ.reflection (x : E))
    (key : ∀ h : (sphere (0 : E) 1) ≃ₜ (sphere (0 : E) 1), (Homeomorph.refl _).IsotopicB h ∨
      (Homeomorph.refl _).IsotopicB (h.trans s)) :
    (∀ h : (sphere (0 : E) 1) ≃ₜ (sphere (0 : E) 1), (Homeomorph.refl _).IsotopicB h ∨
        (Homeomorph.refl _).IsotopicB (h.trans r)) ∧
      (∀ c : Homeomorph.MappingClassGroup (sphere (0 : E) 1), c = 1 ∨ c = Homeomorph.MappingClassGroup.mk r) ∧
      ∀ h : (sphere (0 : E) 1) ≃ₜ (sphere (0 : E) 1), IsOrientationPreserving (fun x : (Set.univ : Set (sphere (0 : E) 1)) =>
        (⟨h x, trivial⟩ : (Set.univ : Set (sphere (0 : E) 1)))) → (Homeomorph.refl _).IsotopicB h := by
  have main : ∀ h : (sphere (0 : E) 1) ≃ₜ (sphere (0 : E) 1), Homeomorph.IsotopicThrough ⊤ h 1 ∨
      Homeomorph.IsotopicThrough ⊤ (r * h) 1 := fun h =>
    (key h).imp (fun H => (isotopicThrough_top_iff.2 H).symm) fun H => by
      have h2 := (isotopicThrough_reflection hv hw hr hs).mul_one
        (isotopicThrough_top_iff.2 H).symm
      have e : r * s * (h.trans s) = r * h := by
        rw [show h.trans s = s * h from rfl, mul_assoc, ← mul_assoc s s, reflection_mul_self hs,
          one_mul]
      exact e ▸ h2
  refine ⟨fun h => (main h).imp (fun H => isotopicThrough_top_iff.1 H.symm)
    fun H => isotopicThrough_top_iff.1 H.symm, fun c => ?_, fun h ho => ?_⟩
  · obtain ⟨⟨g, hg⟩, rfl⟩ := QuotientGroup.mk_surjective c
    refine (main g).imp (fun H => ?_) fun H => ?_
    · exact (QuotientGroup.eq_one_iff _).2 H
    · refine Homeomorph.mk_eq_mk_iff_isotopicThrough.2 ?_
      have h2 := (Homeomorph.IsotopicThrough.refl (Subgroup.mem_top r)).mul H
      rwa [← mul_assoc, reflection_mul_self hr, one_mul, mul_one] at h2
  · refine (main h).elim (fun H => isotopicThrough_top_iff.1 H.symm) fun H => ?_
    refine absurd ?_ (not_isOrientationPreserving_reflection hv hr)
    let hU : (Set.univ : Set (sphere (0 : E) 1)) ≃ₜ (Set.univ : Set (sphere (0 : E) 1)) :=
      (Homeomorph.Set.univ _).trans (h.trans (Homeomorph.Set.univ _).symm)
    have h3 := (isOrientationPreserving_of_isotopicThrough H).comp isOpen_univ
      (IsOrientationPreserving.symm (f := hU) isOpen_univ isOpen_univ ho)
    refine Eq.mp (congrArg IsOrientationPreserving (funext fun x => Subtype.ext ?_)) h3
    show r (h (h.symm x)) = r x
    rw [h.apply_symm_apply]

end Sphere

end
