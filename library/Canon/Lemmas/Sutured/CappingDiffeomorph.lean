/-
Capped Seifert surfaces under diffeomorphisms over the exterior of the knot.
-/
import Canon.Sutured.KnotExterior

/-!
# Capped Seifert surfaces under diffeomorphisms over the exterior

A closure is glued from the exterior of a knot and from `[-1, 1] × T` along its boundary, so the
second piece is given up to diffeomorphisms that are the identity on the exterior.  Such a
diffeomorphism carries the strip over one arc of `T` to the strip over another one, and so a capped
Seifert surface to a capped Seifert surface.

## Main results

* `Sutured.SuturedManifold.Closure.IsSeifertCapping.comp_diffeomorph`
-/

open scoped Manifold ContDiff
open Set Topology

noncomputable section

namespace Sutured.SuturedManifold.Closure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  {oY : Manifold.Orientation I Y} {C : γ.Closure oY}

omit [IsManifold I ∞ Y] in
/-- After a diffeomorphism a circle-valued map is regular where it was regular. -/
theorem angularForm_comp_ne_zero (Φ : Y ≃ₘ^∞⟮I, I⟯ Y) {θ : Y → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ)
    {y : Y} (h : Manifold.angularForm I θ (Φ y) ≠ 0) : Manifold.angularForm I (θ ∘ Φ) y ≠ 0 := by
  refine fun h0 => h (ContinuousAlternatingMap.ext fun v => ?_)
  obtain ⟨w, hw⟩ := (Φ.mfderivToContinuousLinearEquiv (by simp) y).surjective (v 0)
  have e : mfderiv I 𝓘(ℝ, ℂ) (θ ∘ Φ) y w = mfderiv I 𝓘(ℝ, ℂ) θ (Φ y) (v 0) := by
    rw [← hw]
    exact mfderiv_comp_apply y (hθ.mdifferentiable (by simp) _) (Φ.mdifferentiable (by simp) y) w
  refine Eq.trans ?_ (DFunLike.congr_fun h0 fun _ => w)
  exact congrArg (fun z : ℂ => (2 * Real.pi)⁻¹ * ((starRingEnd ℂ (θ (Φ y))) * z).im) e.symm

/-- A map of the closed manifold that is the identity on the exterior and comes from a map of the
auxiliary surface fixes the boundary of that surface. -/
theorem apply_edge_eq {Φ : Y → Y} (hM : ∀ x, Φ (C.inclM x) = C.inclM x) {ψ : C.T → C.T}
    (hT : ∀ t y, Φ (C.inclT (t, y)) = C.inclT (t, ψ y)) (i : Fin γ.numAnnuli) (z : Circle) :
    ψ (C.edge i z) = C.edge i z := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have h := hT ⟨0, h0⟩ (C.edge i z)
  rw [C.glue, hM, ← C.glue] at h
  exact (congrArg Prod.snd (C.injOn_inclT_plus (by norm_num) (by norm_num) h)).symm

/-- **A diffeomorphism that is the identity on the exterior carries a capped Seifert surface to a
capped Seifert surface**, if it comes on the attached piece from a homeomorphism of the auxiliary
surface. -/
theorem IsSeifertCapping.comp_diffeomorph {Z : Type*} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
    {oZ : Manifold.Orientation (𝓡 3) Z} {K : Knot.Link (𝓡 3) Z 1} {j : M → Z} {F : Set Z}
    {θ : Y → ℂ} (h : C.IsSeifertCapping K j F θ oZ) (Φ : Y ≃ₘ^∞⟮I, I⟯ Y)
    (hM : ∀ x, Φ (C.inclM x) = C.inclM x) (ψ : C.T ≃ₜ C.T)
    (hT : ∀ t y, Φ (C.inclT (t, y)) = C.inclT (t, ψ y)) :
    C.IsSeifertCapping K j F (θ ∘ Φ) oZ := by
  obtain ⟨T, a, hj, hF, ⟨ha, ha', i, k, hik, hi, hk⟩, ⟨hθ, hn, hθ1, hreg⟩, ht⟩ := h
  have hedge : ∀ i z, ψ.symm (C.edge i z) = C.edge i z := fun i z =>
    ψ.symm_apply_eq.2 (apply_edge_eq hM hT i z).symm
  have hbd : ∀ y, ψ.symm y ∈ TopManifold.boundary 2 C.T ↔ y ∈ TopManifold.boundary 2 C.T := by
    intro y
    rw [C.boundary_eq]
    constructor
    · intro hy
      obtain ⟨i, z, hz⟩ := mem_iUnion.1 hy
      refine mem_iUnion.2 ⟨i, z, ?_⟩
      rw [ψ.symm_apply_eq.1 hz.symm, apply_edge_eq hM hT]
    · intro hy
      obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hy
      exact mem_iUnion.2 ⟨i, z, (hedge i z).symm⟩
  refine ⟨T, (ψ.symm : C(C.T, C.T)).comp a, hj, hF, ⟨ψ.symm.isEmbedding.comp ha,
    fun s => (hbd _).trans (ha' s), i, k, hik, ?_, ?_⟩,
    ⟨hθ.comp Φ.contMDiff, fun y => hn _, fun y => (hθ1 (Φ y)).trans ?_, fun y hy => ?_⟩, ?_⟩
  · obtain ⟨z, hz⟩ := hi
    exact ⟨z, by simp [← hz, hedge]⟩
  · obtain ⟨z, hz⟩ := hk
    exact ⟨z, by simp [← hz, hedge]⟩
  · constructor
    · rintro (⟨x, hx, e⟩ | ⟨⟨t, q⟩, ⟨s, hs⟩, e⟩)
      · exact Or.inl ⟨x, hx, Φ.injective ((hM x).trans e)⟩
      · refine Or.inr ⟨(t, ψ.symm q), ⟨s, congrArg ψ.symm hs⟩, Φ.injective ?_⟩
        exact (hT t _).trans (by rw [ψ.apply_symm_apply, e]; rfl)
    · rintro (⟨x, hx, rfl⟩ | ⟨⟨t, q⟩, ⟨s, hs⟩, rfl⟩)
      · exact Or.inl ⟨x, hx, (hM x).symm⟩
      · exact Or.inr ⟨(t, ψ q), ⟨s, ψ.symm_apply_eq.1 hs⟩, (hT t q).symm⟩
  · exact angularForm_comp_ne_zero Φ hθ (hreg (Φ y) hy)
  · show TurnsPositively T j fun x => θ (Φ (C.inclM x))
    simpa only [hM] using ht

end Sutured.SuturedManifold.Closure
