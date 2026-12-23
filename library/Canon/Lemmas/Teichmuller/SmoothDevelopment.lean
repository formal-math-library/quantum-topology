/-
A developing map with prescribed shear parameters that is compatible with the smooth structure.
-/
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.FlatComparison.SameFaces
import Canon.Lemmas.Surface.IdealTriangulation.LocalPositiveFace
import Canon.Lemmas.Teichmuller.DevelopmentManifold
import Canon.Lemmas.Teichmuller.ShearExistence
import Canon.Lemmas.Teichmuller.SmoothFacePlane

/-!
# Smooth developing maps with prescribed shear parameters

Let a smooth surface without boundary have a smooth ideal triangulation, and positive numbers on its
edges.  The hyperbolic structure with these shear parameters can be chosen compatible with the
smooth structure of the surface: the local inverses of its developing map, followed by the
projection to the surface, are local diffeomorphisms.

The faces are developed by parametrisations of the standard ideal triangle which are smooth up to
the sides (`Teichmuller.smoothFace`), so that the triangulation is smooth for the smooth structure
that the developing map gives to the surface.  A diffeomorphism from this structure to the given one
carries every face to itself and fixes its sides, and the developing map is moved by it.

## Main statements

* `Teichmuller.isSmooth_of_smoothFace`: the triangulation is smooth for the structure given by the
  developing map.
* `Teichmuller.exists_smooth_developedFaces`: the compatible hyperbolic structure.
-/

open UpperHalfPlane Topology Surface Set Filter
open scoped MatrixGroups Manifold ContDiff

noncomputable section

namespace Teichmuller

attribute [local instance] isManifold_real

universe u

variable {F E : Type*}

/-- An ideal triangulation whose faces are developed by the smooth parametrisations of the standard
ideal triangle is smooth for every smooth structure and orientation for which the local inverses of
the developing map, followed by the projection, are orientation-preserving local diffeomorphisms. -/
theorem isSmooth_of_smoothFace {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {o : Manifold.Orientation 𝓘(ℝ, ℂ) S}
    {T : IdealTriangulation S F E} {π : X → S} {dev : X → ℍ}
    (hψ : ∀ a, ∃ ψ : ℍ → S, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ (dev a) ∧
      planeOrientation.PreservesAt o ψ (dev a) ∧ ∀ᶠ b in 𝓝 a, ψ (dev b) = π b)
    (hJ : ∀ f, ∃ (J : idealTriangle → X) (κ : Fin 3 → ℝ) (hκ : ∀ i, 0 < κ i),
      IsFaceLift T π f J ∧ ∀ y, dev (J y) = smoothFace κ hκ y) :
    T.IsSmooth 𝓘(ℝ, ℂ) o := by
  refine ⟨Complex.finrank_real_complex, fun f =>
    isPositiveFace_of_preservesAt Complex.finrank_real_complex fun p hp => ?_⟩
  obtain ⟨J, κ, hκ, hJ, hd⟩ := hJ f
  obtain ⟨ψ, hψs, hψo, hψπ⟩ := hψ (J ⟨_, hp⟩)
  obtain ⟨G, hG, hGo, hGv⟩ := exists_preservesAt_smoothFace hκ hp
  have e : dev (J ⟨_, hp⟩) = G p := (hd _).trans (hGv p hp).symm
  rw [e] at hψs hψo
  refine ⟨ψ ∘ G, hψs.contMDiffAt.comp p hG, hψo.comp hGo (hψs.contMDiffAt.mdifferentiableAt
    (by simp)) (hG.mdifferentiableAt (by simp)), ?_⟩
  have hc : Continuous fun q : planeToTriangle ⁻¹' idealTriangle => J ⟨planeToTriangle q, q.2⟩ :=
    hJ.1.comp ((continuous_planeToTriangle.comp continuous_subtype_val).subtype_mk _)
  obtain ⟨U, hU, hUs⟩ := (mem_nhds_subtype _ (⟨p, hp⟩ : planeToTriangle ⁻¹' idealTriangle) _).1
    (hc.continuousAt.preimage_mem_nhds hψπ)
  filter_upwards [hU] with q hq hq'
  have h := hUs (show (⟨q, hq'⟩ : planeToTriangle ⁻¹' idealTriangle) ∈ _ from hq)
  change ψ (G q) = _
  rw [hGv q hq', ← hd]
  exact h.trans (hJ.2 _)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- A developing map of a surface is one of every homeomorphic surface. -/
theorem IsDevelopment.homeomorph_comp {S S' X : Type*} [TopologicalSpace S] [TopologicalSpace S']
    [TopologicalSpace X] {π : X → S} {dev : X → ℍ} (h : IsDevelopment π dev) (Ψ : S ≃ₜ S') :
    IsDevelopment (Ψ ∘ π) dev := by
  refine ⟨h.1.homeomorph_comp Ψ, h.2.1, h.2.2.1, fun a b hab => ?_⟩
  obtain ⟨φ, g, h1, h2, h3⟩ := h.2.2.2 a b (Ψ.injective hab)
  exact ⟨φ, g, h1, fun c => congrArg Ψ (h2 c), h3⟩

/-- **A hyperbolic structure with prescribed shear parameters, compatible with the smooth
structure.**  Let `T` be a smooth ideal triangulation of the oriented surface `S` without boundary
and let `x` attach a positive number to every edge.  Then `S` has a covering space `X` with a
developing map of a hyperbolic structure which sends every lifted face of `T` onto an ideal triangle
and two lifted faces that meet along an edge `e` onto two ideal triangles in the relative position
given by `x e`, and whose local inverses, followed by the projection, are local diffeomorphisms. -/
theorem exists_smooth_developedFaces [BoundarylessManifold (𝓡∂ 2) S] {F : Type u}
    {o : Manifold.Orientation (𝓡∂ 2) S} {T : IdealTriangulation S F E} (hT : T.IsSmooth (𝓡∂ 2) o)
    {x : E → ℝ} (hx : ∀ e, 0 < x e) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (π : X → S) (dev : X → ℍ),
      IsDevelopment π dev ∧ Function.Surjective π ∧
      (∀ (f : F) (J : idealTriangle → X), IsFaceLift T π f J →
        ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • dev (J y)) 0) ∧
      (∀ (f f' : F) (k k' : Fin 3), (f, k) ≠ (f', k') → T.side f k = T.side f' k' →
        ∀ J J' : idealTriangle → X, IsFaceLift T π f J → IsFaceLift T π f' J' →
          (∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 → (y' : Fin 3 → ℝ) (k' + 2) = 0 →
            T.faceMap f y = T.faceMap f' y' → J y = J' y') →
          ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • dev (J y)) k ∧
            Set.range (fun y => g • dev (J' y)) = shearedTriangle (x (T.side f k))) ∧
      ∀ a, ∃ ψ : ℍ → S, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ ψ (dev a) ∧
        ∀ᶠ b in 𝓝 a, ψ (dev b) = π b := by
  have hκ : ∀ f k, 0 < Real.sqrt (x (T.side f k)) := fun _ _ => Real.sqrt_pos.2 (hx _)
  obtain ⟨X, _, π, dev, hdev, hπ, hJ, h1, h2⟩ := exists_developedFaces_of_faces T hx
    (c := fun f => smoothFace (fun k => Real.sqrt (x (T.side f k))) (hκ f))
    (fun f => continuous_smoothFace (hκ f))
    (fun f => (isStandardFace_smoothFace (hκ f)).triRot_smul)
    (fun f k y => eq_zero_of_triRot_smul_smoothFace_re (hκ f) k y)
    fun f k f' k' y y' hs hy hy' e1 e2 => by
      rw [triRot_smul_smoothFace_mul (hκ f) (hκ f') (by rw [hs]) hy hy' e1 e2,
        Real.sq_sqrt (hx _).le]
  obtain ⟨_, _, o₂, hψ⟩ := hdev.exists_isManifold (hdev.isLocalHomeomorph_dev fun s =>
    (isPlanarAt_iff_isInteriorPoint (𝓡∂ 2) (by simp)).2 BoundarylessManifold.isInteriorPoint) hπ
    planeOrientation
  have hT₂ : T.IsSmooth 𝓘(ℝ, ℂ) o₂ := isSmooth_of_smoothFace hψ fun f => by
    obtain ⟨J, hJ, hJd⟩ := hJ f
    exact ⟨J, _, hκ f, hJ, hJd⟩
  obtain ⟨Ψ, -, hΨ⟩ := hT₂.exists_diffeomorph_faceMap hT rfl
  choose κ hΨ hfix using hΨ
  have hκs : ∀ f (k : Fin 3) (y : idealTriangle), (y : Fin 3 → ℝ) k = 0 →
      ((κ f).symm y : Fin 3 → ℝ) k = 0 := fun f k y hy => by
    rw [(κ f).symm_apply_eq.2 (hfix f k y hy).symm, hy]
  have hlift : ∀ {f : F} {J : idealTriangle → X}, IsFaceLift T (Ψ ∘ π) f J →
      IsFaceLift T π f fun y => J (κ f y) := fun {f J} hJ =>
    ⟨hJ.1.comp (κ f).continuous, fun y => Ψ.injective ((hJ.2 _).trans (hΨ f y).symm)⟩
  refine ⟨X, inferInstance, Ψ ∘ π, dev, hdev.homeomorph_comp Ψ.toHomeomorph,
    Ψ.surjective.comp hπ, fun f J hJ => ?_, fun f f' k k' hne hs J J' hJ hJ' hag => ?_, fun a => ?_⟩
  · obtain ⟨g, hg⟩ := h1 f _ (hlift hJ)
    exact ⟨g, by simpa using hg.comp_homeomorph (κ f).symm (hκs f)⟩
  · obtain ⟨g, hg, hr⟩ := h2 f f' k k' hne hs _ _ (hlift hJ) (hlift hJ') fun y y' hy hy' hyy => by
      rw [hfix f _ y hy, hfix f' _ y' hy']
      exact hag y y' hy hy' hyy
    exact ⟨g, by simpa using hg.comp_homeomorph (κ f).symm (hκs f), by
      rw [← hr]
      exact ((κ f').surjective.range_comp fun y => g • dev (J' y)).symm⟩
  · obtain ⟨ψ, hψs, -, hψπ⟩ := hψ a
    exact ⟨Ψ ∘ ψ, hψs.comp _ _ (Ψ.isLocalDiffeomorph _), hψπ.mono fun b hb => congrArg Ψ hb⟩

end Teichmuller
