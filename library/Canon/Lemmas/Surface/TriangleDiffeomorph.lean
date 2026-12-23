/-
The characteristic maps of the faces of a smooth ideal triangulation are smooth, and two smooth
ideal triangles are diffeomorphic.
-/
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.ParametrisationInverse
import Canon.Lemmas.Skein.TriangleCut
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation
import Canon.Lemmas.Surface.IdealTriangulation.SmoothInverse
import Canon.Surface.IdealTriangulation.Smooth

/-!
# Smooth triangles and the characteristic maps of the faces

A smooth ideal triangulation with one face whose three sides are three different edges
parametrises its surface by the closed triangle minus its vertices, smoothly up to the sides and
with invertible differential.  The inverse of such a parametrisation is smooth.  Hence a map
between two triangulated surfaces which carries the face of such a triangle to a face of the
other surface, point by point in barycentric coordinates, is smooth and preserves the
orientations; between two triangles it is a diffeomorphism.  In particular the characteristic
maps of the faces of a smooth ideal triangulation, read on a smooth ideal triangle
(`Surface.IdealTriangulation.IsFaceMapFamily`), exist, are unique, are smooth and preserve the
orientations.

## Main results

* `Surface.IdealTriangulation.IsSmooth.exists_contMDiff_planeInverse`: for a smooth triangulation
  of this kind the inverse, read in the plane, is smooth.
* `Surface.IdealTriangulation.IsSmooth.contMDiff_of_faceMap`,
  `Surface.IdealTriangulation.IsSmooth.preserves_of_faceMap`: a map that carries the face of a
  smooth triangle to a face of a smooth triangulation is smooth and preserves orientation.
* `Surface.IdealTriangulation.IsFaceMapFamily.contMDiff`,
  `Surface.IdealTriangulation.IsFaceMapFamily.preserves`: the case of the characteristic maps.
* `Surface.IdealTriangulation.IsSmooth.exists_inverse_pair`: two smooth triangles are related by
  a pair of inverse smooth orientation-preserving maps that match their faces.
-/

open Set Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Surface

namespace IdealTriangulation

section Topological

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {D : Type*} [TopologicalSpace D]

/-- The characteristic maps of the faces of an ideal triangulation, read on a triangle, exist. -/
theorem exists_isFaceMapFamily (T : IdealTriangulation S F E)
    (τ : IdealTriangulation D Unit (Fin 3)) : ∃ χ : F → D → S, T.IsFaceMapFamily τ χ :=
  ⟨fun f d => T.faceMap f (((isHomeomorph_faceMap_unit τ).homeomorph (τ.faceMap ())).symm d),
    fun f x => congrArg (T.faceMap f)
      (((isHomeomorph_faceMap_unit τ).homeomorph (τ.faceMap ())).symm_apply_apply x)⟩

end Topological

section Smooth

variable {F₁ E₁ F₂ E₂ : Type*}
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ V₁ H₁}
  {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace H₁ S₁] [IsManifold I₁ ∞ S₁]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ V₂ H₂}
  {S₂ : Type*} [TopologicalSpace S₂] [ChartedSpace H₂ S₂] [IsManifold I₂ ∞ S₂]
  {o₁ : Manifold.Orientation I₁ S₁} {o₂ : Manifold.Orientation I₂ S₂}
  {T₁ : IdealTriangulation S₁ F₁ E₁} {T₂ : IdealTriangulation S₂ F₂ E₂}

/-- A continuous linear map from the plane which sends the standard basis to a basis is
bijective. -/
theorem bijective_of_basis_eq_apply_single {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] W) (b : Basis (Fin 2) ℝ W)
    (hb : ∀ i, b i = L (EuclideanSpace.single i (1 : ℝ))) : Function.Bijective L := by
  have h : (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] W) =
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.equiv b (Equiv.refl _) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] W) := by
    refine (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext fun i => ?_
    rw [ContinuousLinearMap.coe_coe, LinearEquiv.coe_coe, Basis.equiv_apply, Equiv.refl_apply, hb,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  have h' : ⇑L = ⇑((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.equiv b (Equiv.refl _)) :=
    congrArg (fun l : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] W => ⇑l) h
  rw [h']
  exact LinearEquiv.bijective _

/-- **The inverse of a smooth triangle is smooth.**  For a smooth ideal triangulation with one
face whose three sides lie on three different edges, there is a smooth map from the surface to
the plane which sends every point to the plane coordinates of the point of the triangle above
it: composed with the parametrisation of the plane triangle and the characteristic map of the
face it is the identity. -/
theorem IsSmooth.exists_contMDiff_planeInverse [Subsingleton F₁] (h₁ : T₁.IsSmooth I₁ o₁)
    (f₁ : F₁) (hf₁ : Function.Injective (T₁.side f₁)) :
    ∃ h : S₁ → EuclideanSpace ℝ (Fin 2),
      ContMDiff I₁ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ h ∧
        ∀ s, ∃ hp : planeToTriangle (h s) ∈ idealTriangle,
          T₁.faceMap f₁ ⟨planeToTriangle (h s), hp⟩ = s := by
  obtain ⟨hrank, hfaces⟩ := h₁
  obtain ⟨g, hg1, hg2, hg3⟩ := hfaces f₁
  have : FiniteDimensional ℝ V₁ := Module.finite_of_finrank_pos (by rw [hrank]; norm_num)
  have : CompleteSpace V₁ := FiniteDimensional.complete ℝ V₁
  let e := (T₁.isHomeomorph_faceMap_of_injective f₁ hf₁).homeomorph (T₁.faceMap f₁)
  let h : S₁ → EuclideanSpace ℝ (Fin 2) := fun s => triangleToPlane (e.symm s : Fin 3 → ℝ)
  have hmem : ∀ s, planeToTriangle (h s) ∈ idealTriangle := fun s => by
    change planeToTriangle (triangleToPlane (e.symm s : Fin 3 → ℝ)) ∈ idealTriangle
    rw [planeToTriangle_triangleToPlane (e.symm s).2]
    exact (e.symm s).2
  have hval : ∀ s, T₁.faceMap f₁ ⟨planeToTriangle (h s), hmem s⟩ = s := fun s => by
    have hpt : (⟨planeToTriangle (h s), hmem s⟩ : idealTriangle) = e.symm s :=
      Subtype.ext (planeToTriangle_triangleToPlane (e.symm s).2)
    rw [hpt]
    exact e.apply_symm_apply s
  refine ⟨h, ?_, fun s => ⟨hmem s, hval s⟩⟩
  refine contMDiff_of_rightInverse_of_contMDiffOn uniqueDiffOn_planeTriangle hg2 ?_ hmem
    (fun s => (hg1 _ (hmem s)).trans (hval s)) ?_
  · exact continuous_triangleToPlane.comp (continuous_subtype_val.comp e.symm.continuous)
  · intro p hp
    obtain ⟨b, hb, -⟩ := hg3 p hp
    exact bijective_of_basis_eq_apply_single _ b hb

/-- A map that carries the face of a smooth triangle to a face of a smooth triangulation, point
by point in barycentric coordinates, is the parametrisation of that face composed with a smooth
map to the plane triangle. -/
theorem IsSmooth.exists_eq_comp_planeInverse [Subsingleton F₁] (h₁ : T₁.IsSmooth I₁ o₁) (f₁ : F₁)
    (hf₁ : Function.Injective (T₁.side f₁)) (f₂ : F₂) {c : S₁ → S₂}
    (hc : ∀ x : idealTriangle, c (T₁.faceMap f₁ x) = T₂.faceMap f₂ x)
    {g₂ : EuclideanSpace ℝ (Fin 2) → S₂}
    (hg₂ : ∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : planeToTriangle p ∈ idealTriangle),
      g₂ p = T₂.faceMap f₂ ⟨planeToTriangle p, hp⟩) :
    ∃ h : S₁ → EuclideanSpace ℝ (Fin 2),
      ContMDiff I₁ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ h ∧
        (∀ s, planeToTriangle (h s) ∈ idealTriangle) ∧ c = g₂ ∘ h := by
  obtain ⟨h, hh, hhv⟩ := h₁.exists_contMDiff_planeInverse f₁ hf₁
  refine ⟨h, hh, fun s => (hhv s).1, funext fun s => ?_⟩
  obtain ⟨hp, hs⟩ := hhv s
  calc c s = c (T₁.faceMap f₁ ⟨planeToTriangle (h s), hp⟩) := by rw [hs]
    _ = T₂.faceMap f₂ ⟨planeToTriangle (h s), hp⟩ := hc _
    _ = g₂ (h s) := (hg₂ _ hp).symm

/-- **A map that matches the face of a smooth triangle with a face of a smooth triangulation is
smooth.**  Let `T₁` be a smooth ideal triangulation with one face `f₁` whose three sides lie on
three different edges, and let `f₂` be a face of a smooth ideal triangulation `T₂`.  A map `c`
with `c (T₁.faceMap f₁ x) = T₂.faceMap f₂ x` for all points `x` of the triangle is smooth. -/
theorem IsSmooth.contMDiff_of_faceMap [Subsingleton F₁] (h₁ : T₁.IsSmooth I₁ o₁)
    (h₂ : T₂.IsSmooth I₂ o₂) (f₁ : F₁) (hf₁ : Function.Injective (T₁.side f₁)) (f₂ : F₂)
    {c : S₁ → S₂} (hc : ∀ x : idealTriangle, c (T₁.faceMap f₁ x) = T₂.faceMap f₂ x) :
    ContMDiff I₁ I₂ ∞ c := by
  obtain ⟨hrank₂, hfaces₂⟩ := h₂
  obtain ⟨g₂, hg1, hg2, -⟩ := hfaces₂ f₂
  obtain ⟨h, hh, hmem, rfl⟩ := h₁.exists_eq_comp_planeInverse f₁ hf₁ f₂ hc hg1
  exact hg2.comp_contMDiff hh hmem

/-- A map whose differential sends a basis defining the orientation at a point to a basis
defining the orientation at the image preserves the orientation at that point. -/
theorem preservesAt_of_mfderiv_basis {c : S₁ → S₂} {x : S₁} {y : S₂} (hy : c x = y) {n : ℕ}
    (hn₁ : finrank ℝ V₁ = n) (hn₂ : finrank ℝ V₂ = n)
    (b₁ : Basis (Fin n) ℝ (TangentSpace I₁ x)) (b₂ : Basis (Fin n) ℝ (TangentSpace I₂ y))
    (hb₁ : (b₁.reindex (finCongr hn₁.symm)).orientation = o₁.toFun x)
    (hb₂ : (b₂.reindex (finCongr hn₂.symm)).orientation = o₂.toFun y)
    (hd : ∀ i, (mfderiv I₁ I₂ c x (b₁ i) : V₂) = b₂ i) : o₁.PreservesAt o₂ c x := by
  subst hy
  refine Manifold.Orientation.preservesAt_of_basis_det_pos hn₁ hn₂ b₁ b₂ hb₁.symm hb₂.symm ?_
  have : (fun i => mfderiv I₁ I₂ c x (b₁ i)) = ⇑b₂ := funext hd
  rw [this, Basis.det_self]
  exact one_pos

/-- **A map that matches the face of a smooth triangle with a face of a smooth triangulation
preserves orientation.**  Let `T₁` be a smooth ideal triangulation with one face `f₁` whose three
sides lie on three different edges, and let `f₂` be a face of a smooth ideal triangulation `T₂`.
A map `c` with `c (T₁.faceMap f₁ x) = T₂.faceMap f₂ x` for all points `x` of the triangle
preserves the orientations. -/
theorem IsSmooth.preserves_of_faceMap [Subsingleton F₁] (h₁ : T₁.IsSmooth I₁ o₁)
    (h₂ : T₂.IsSmooth I₂ o₂) (f₁ : F₁) (hf₁ : Function.Injective (T₁.side f₁)) (f₂ : F₂)
    {c : S₁ → S₂} (hc : ∀ x : idealTriangle, c (T₁.faceMap f₁ x) = T₂.faceMap f₂ x) :
    o₁.Preserves o₂ c := by
  have hcm : ContMDiff I₁ I₂ ∞ c := h₁.contMDiff_of_faceMap h₂ f₁ hf₁ f₂ hc
  obtain ⟨h, -, hhv⟩ := h₁.exists_contMDiff_planeInverse f₁ hf₁
  obtain ⟨hrank₁, hfaces₁⟩ := h₁
  obtain ⟨hrank₂, hfaces₂⟩ := h₂
  obtain ⟨g₁, hg₁, hg₁s, hg₁b⟩ := hfaces₁ f₁
  obtain ⟨g₂, hg₂, hg₂s, hg₂b⟩ := hfaces₂ f₂
  intro s
  obtain ⟨hp, hs⟩ := hhv s
  set p := h s with hpdef
  have hPp : p ∈ planeToTriangle ⁻¹' idealTriangle := hp
  have hg₁p : g₁ p = s := (hg₁ p hp).trans hs
  have hcg : ∀ q ∈ planeToTriangle ⁻¹' idealTriangle, (c ∘ g₁) q = g₂ q := fun q hq => by
    change c (g₁ q) = g₂ q
    rw [hg₁ q hq, hc, hg₂ q hq]
  obtain ⟨b₁, hb₁, hb₁o⟩ := hg₁b p hPp
  obtain ⟨b₂, hb₂, hb₂o⟩ := hg₂b p hPp
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (planeToTriangle ⁻¹' idealTriangle)
      p := (uniqueDiffOn_planeTriangle p hPp).uniqueMDiffWithinAt
  have hchain : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I₂ (c ∘ g₁)
      (planeToTriangle ⁻¹' idealTriangle) p =
        (mfderiv I₁ I₂ c (g₁ p)).comp (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I₁ g₁
          (planeToTriangle ⁻¹' idealTriangle) p) :=
    mfderiv_comp_mfderivWithin p (hcm.mdifferentiableAt (by simp))
      ((hg₁s p hPp).mdifferentiableWithinAt (by simp)) hu
  have hcongr : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I₂ (c ∘ g₁)
      (planeToTriangle ⁻¹' idealTriangle) p =
        mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I₂ g₂
          (planeToTriangle ⁻¹' idealTriangle) p :=
    mfderivWithin_congr hcg (hcg p hPp)
  have hd : ∀ i, (mfderiv I₁ I₂ c (g₁ p) (b₁ i) : V₂) = b₂ i := fun i => by
    rw [hb₁ i, hb₂ i, ← hcongr, hchain]
    rfl
  have key : o₁.PreservesAt o₂ c (g₁ p) :=
    preservesAt_of_mfderiv_basis (hcg p hPp) hrank₁ hrank₂ b₁ b₂ hb₁o hb₂o hd
  rwa [hg₁p] at key

/-- **Two smooth triangles are diffeomorphic.**  Two smooth ideal triangulations, each with one
face whose three sides lie on three different edges, are related by a pair of smooth
orientation-preserving maps, inverse to each other, which match the two faces point by point in
barycentric coordinates. -/
theorem IsSmooth.exists_inverse_pair [Subsingleton F₁] [Subsingleton F₂]
    (h₁ : T₁.IsSmooth I₁ o₁) (h₂ : T₂.IsSmooth I₂ o₂) (f₁ : F₁)
    (hf₁ : Function.Injective (T₁.side f₁)) (f₂ : F₂) (hf₂ : Function.Injective (T₂.side f₂)) :
    ∃ (χ : S₁ → S₂) (χ' : S₂ → S₁), (∀ x, χ' (χ x) = x) ∧ (∀ y, χ (χ' y) = y) ∧
      ContMDiff I₁ I₂ ∞ χ ∧ ContMDiff I₂ I₁ ∞ χ' ∧ o₁.Preserves o₂ χ ∧ o₂.Preserves o₁ χ' ∧
      (∀ x : idealTriangle, χ (T₁.faceMap f₁ x) = T₂.faceMap f₂ x) ∧
      ∀ x : idealTriangle, χ' (T₂.faceMap f₂ x) = T₁.faceMap f₁ x := by
  let e₁ := (T₁.isHomeomorph_faceMap_of_injective f₁ hf₁).homeomorph (T₁.faceMap f₁)
  let e₂ := (T₂.isHomeomorph_faceMap_of_injective f₂ hf₂).homeomorph (T₂.faceMap f₂)
  have hc : ∀ x : idealTriangle, (e₂ ∘ e₁.symm) (T₁.faceMap f₁ x) = T₂.faceMap f₂ x :=
    fun x => congrArg e₂ (e₁.symm_apply_apply x)
  have hc' : ∀ x : idealTriangle, (e₁ ∘ e₂.symm) (T₂.faceMap f₂ x) = T₁.faceMap f₁ x :=
    fun x => congrArg e₁ (e₂.symm_apply_apply x)
  exact ⟨e₂ ∘ e₁.symm, e₁ ∘ e₂.symm, fun x => by simp, fun y => by simp,
    h₁.contMDiff_of_faceMap h₂ f₁ hf₁ f₂ hc, h₂.contMDiff_of_faceMap h₁ f₂ hf₂ f₁ hc',
    h₁.preserves_of_faceMap h₂ f₁ hf₁ f₂ hc, h₂.preserves_of_faceMap h₁ f₂ hf₂ f₁ hc', hc, hc'⟩

namespace IsFaceMapFamily

variable {τ : IdealTriangulation S₁ Unit (Fin 3)} {χ : F₂ → S₁ → S₂}

/-- **The characteristic maps of the faces of a smooth ideal triangulation are smooth**, when
they are read on a smooth triangle. -/
theorem contMDiff (hχ : T₂.IsFaceMapFamily τ χ) (hτ : τ.IsSmooth I₁ o₁)
    (h₂ : T₂.IsSmooth I₂ o₂) (f : F₂) : ContMDiff I₁ I₂ ∞ (χ f) :=
  hτ.contMDiff_of_faceMap h₂ () (side_unit_injective τ) f (hχ f)

/-- **The characteristic maps of the faces of a smooth ideal triangulation preserve the
orientations**, when they are read on a smooth triangle. -/
theorem preserves (hχ : T₂.IsFaceMapFamily τ χ) (hτ : τ.IsSmooth I₁ o₁)
    (h₂ : T₂.IsSmooth I₂ o₂) (f : F₂) : o₁.Preserves o₂ (χ f) :=
  hτ.preserves_of_faceMap h₂ () (side_unit_injective τ) f (hχ f)

/-- **The characteristic map of a single embedded face is a diffeomorphism.**  If a smooth ideal
triangulation has one face, whose three sides lie on three different edges, the characteristic
map of this face, read on a smooth triangle, has a smooth orientation-preserving inverse. -/
theorem exists_inverse [Subsingleton F₂] (hχ : T₂.IsFaceMapFamily τ χ) (hτ : τ.IsSmooth I₁ o₁)
    (h₂ : T₂.IsSmooth I₂ o₂) (f : F₂) (hf : Function.Injective (T₂.side f)) :
    ∃ χ' : S₂ → S₁, (∀ x, χ' (χ f x) = x) ∧ (∀ y, χ f (χ' y) = y) ∧
      ContMDiff I₂ I₁ ∞ χ' ∧ o₂.Preserves o₁ χ' ∧
      ∀ x : idealTriangle, χ' (T₂.faceMap f x) = τ.faceMap () x := by
  obtain ⟨χ₀, χ', h1, h2, -, hs, -, ho, hc, hc'⟩ :=
    hτ.exists_inverse_pair h₂ () (side_unit_injective τ) f hf
  have hχ₀ : χ₀ = χ f := by
    funext d
    obtain ⟨x, rfl⟩ := (isHomeomorph_faceMap_unit τ).surjective d
    rw [hχ f x, hc x]
  subst hχ₀
  exact ⟨χ', h1, h2, hs, ho, hc'⟩

end IsFaceMapFamily

end Smooth

end IdealTriangulation

end Surface
