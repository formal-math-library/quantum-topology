/-
Triangulations of the polyhedra of the canonical decomposition exist and can be changed.
-/
import Canon.Lemmas.Links3.Hyperbolic.HoroballSites
import Canon.Lemmas.Links3.Hyperbolic.KleinProjective
import Canon.Lemmas.SpineCalculus.Filling.EquivariantChoice
import Canon.Published3.ThreeDIndex.CellTriangulation

/-!
# Choices of triangulations of the polyhedra

The extension of an isometry to the sphere at infinity is a projective map of the Klein model, so it
carries regular ideal triangulations to regular ideal triangulations.  Since the deck
transformations permute the polyhedra freely, a regular ideal triangulation can be prescribed on one
polyhedron of each orbit.

## Main results

* `Published3.IsRegularIdealTriangulation.image_sphereMap`: the images under isometries.
* `Published3.IsCellTriangulation.exists_update`: the triangulation of one polyhedron can be
  replaced by any other one.
* `Published3.exists_isCellTriangulation`: the polyhedra can be triangulated.
-/

noncomputable section

open Set Function Hyperbolic SpineCalculus
open scoped MatrixGroups

namespace Published3

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {g : Fin k → SL(2, ℂ)}
  {P : Set (OnePoint ℂ)} {T : Set (Set (OnePoint ℂ))}
  {τ : Set (OnePoint ℂ) → Set (Set (OnePoint ℂ))}

/-- The extensions of the deck transformations to the sphere at infinity. -/
theorem mem_deckMapsAtInfinity_iff (S : CompleteStructure X) {f : OnePoint ℂ → OnePoint ℂ} :
    f ∈ deckMapsAtInfinity S ↔ ∃ γ ∈ S.Γ, f = sphereMap γ :=
  ⟨fun ⟨γ, hγ, hf⟩ => ⟨γ, hγ, funext fun p => (sphereMap_eq_of_tendsto (hf p)).symm⟩,
    fun ⟨γ, hγ, hf⟩ => ⟨γ, hγ, fun p => hf ▸ tendsto_sphereMap γ p⟩⟩

/-- The ideal tetrahedra have their vertices in the polyhedron. -/
theorem IsRegularIdealTriangulation.subset (hT : IsRegularIdealTriangulation P T)
    {F : Set (OnePoint ℂ)} (hF : F ∈ T) : F ⊆ P := by
  obtain ⟨-, h, -, hR⟩ := hT
  obtain ⟨f, -, e, -⟩ := hR.subset (mem_image_of_mem _ hF)
  have : kleinPoint '' F ⊆ kleinPoint '' P := fun x hx => (e.subset hx).1
  exact (image_subset_image_iff FurtherTheory.kleinPoint_injective).1 this

/-- **Projective maps** carry regular ideal triangulations to regular ideal triangulations. -/
theorem IsRegularIdealTriangulation.image (hT : IsRegularIdealTriangulation P T)
    {σ : OnePoint ℂ → OnePoint ℂ} {s : OnePoint ℂ → ℝ}
    (H : RegularFlip.IsProjective P kleinPoint (kleinPoint ∘ σ) s) :
    IsRegularIdealTriangulation (σ '' P) (Set.image σ '' T) := by
  have h := H.isRegularTriangulation (fun F hF => hT.subset hF) hT
  rw [IsRegularIdealTriangulation, image_image (Set.image kleinPoint)]
  simpa only [image_comp] using h

/-- **Isometries carry regular ideal triangulations to regular ideal triangulations.** -/
theorem IsRegularIdealTriangulation.image_sphereMap (hT : IsRegularIdealTriangulation P T)
    (f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) :
    IsRegularIdealTriangulation (sphereMap f '' P) (Set.image (sphereMap f) '' T) :=
  hT.image (isProjective_sphereMap f P).choose_spec

/-- Finitely many points at infinity have a regular ideal triangulation. -/
theorem exists_isRegularIdealTriangulation (hP : P.Finite) :
    ∃ T, IsRegularIdealTriangulation P T := by
  obtain ⟨R, hR⟩ := RegularFlip.exists_isRegularTriangulation (hP.image kleinPoint)
  refine ⟨(fun G => P ∩ kleinPoint ⁻¹' G) '' R, ?_⟩
  have e : Set.image kleinPoint '' ((fun G => P ∩ kleinPoint ⁻¹' G) '' R) = R := by
    rw [image_image]
    conv_rhs => rw [← image_id R]
    refine image_congr fun G hG => ?_
    obtain ⟨-, h, -, rfl⟩ := hR
    obtain ⟨f, -, rfl, -⟩ := hG
    rw [image_inter_preimage]
    exact inter_eq_right.2 fun x hx => hx.1
  rwa [IsRegularIdealTriangulation, e]

/-- The images of the sets of a family under the composite of two isometries. -/
theorem image_image_sphereMap_mul
    (f f' : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) (T : Set (Set (OnePoint ℂ))) :
    Set.image (sphereMap (f * f')) '' T =
      Set.image (sphereMap f) '' (Set.image (sphereMap f') '' T) := by
  rw [image_image]
  refine image_congr fun F _ => ?_
  rw [image_image]
  exact image_congr fun p _ => sphereMap_mul f f' p

/-- **The triangulation of one polyhedron can be replaced by any other one**, without a change
outside the translates of the polyhedron. -/
theorem IsCellTriangulation.exists_update (hτ : IsCellTriangulation S g τ)
    (hP : S.IsCanonicalCell g P) (hT : IsRegularIdealTriangulation P T) :
    ∃ τ', IsCellTriangulation S g τ' ∧ τ' P = T ∧ ∀ P', S.IsCanonicalCell g P' →
      (∀ f ∈ deckMapsAtInfinity S, f '' P ≠ P') → τ' P' = τ P' := by
  classical
  have himg : ∀ (γ δ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
      (Q : Set (OnePoint ℂ)), sphereMap γ '' (sphereMap δ '' Q) = sphereMap (γ * δ) '' Q :=
    fun γ δ Q => by
      rw [image_image]
      exact image_congr fun p _ => (sphereMap_mul γ δ p).symm
  have hone : ∀ Q : Set (OnePoint ℂ), sphereMap 1 '' Q = Q := fun Q => by
    rw [show sphereMap 1 = id from funext sphereMap_one, image_id]
  set τ' : Set (OnePoint ℂ) → Set (Set (OnePoint ℂ)) := fun Q =>
    if h : ∃ γ ∈ S.Γ, sphereMap γ '' P = Q then Set.image (sphereMap h.choose) '' T else τ Q
    with hτ'
  have hin : ∀ γ ∈ S.Γ, τ' (sphereMap γ '' P) = Set.image (sphereMap γ) '' T := fun γ hγ => by
    have h : ∃ δ ∈ S.Γ, sphereMap δ '' P = sphereMap γ '' P := ⟨γ, hγ, rfl⟩
    have e : h.choose = γ := by
      refine (inv_mul_eq_one.1 (hP.eq_one (mul_mem (inv_mem hγ) h.choose_spec.1) ?_)).symm
      rw [← himg, h.choose_spec.2, himg, inv_mul_cancel, hone]
    simp only [hτ', dif_pos h, e]
  have hout : ∀ Q, (¬∃ γ ∈ S.Γ, sphereMap γ '' P = Q) → τ' Q = τ Q := fun Q h => by
    simp only [hτ', dif_neg h]
  refine ⟨τ', fun Q hQ => ?_, ?_, fun P' _ h => hout P' fun ⟨γ, hγ, e⟩ =>
    h _ ((mem_deckMapsAtInfinity_iff S).2 ⟨γ, hγ, rfl⟩) e⟩
  · by_cases h : ∃ γ ∈ S.Γ, sphereMap γ '' P = Q
    · obtain ⟨γ, hγ, rfl⟩ := h
      refine ⟨hin γ hγ ▸ hT.image_sphereMap γ, fun f hf => ?_⟩
      obtain ⟨δ, hδ, rfl⟩ := (mem_deckMapsAtInfinity_iff S).1 hf
      rw [himg, hin _ (mul_mem hδ hγ), hin γ hγ, image_image_sphereMap_mul]
    · refine ⟨hout Q h ▸ (hτ Q hQ).1, fun f hf => ?_⟩
      rw [hout Q h, ← (hτ Q hQ).2 f hf]
      obtain ⟨δ, hδ, rfl⟩ := (mem_deckMapsAtInfinity_iff S).1 hf
      refine hout _ fun ⟨γ, hγ, e⟩ => h ⟨δ⁻¹ * γ, mul_mem (inv_mem hδ) hγ, ?_⟩
      rw [← himg, e, himg, inv_mul_cancel, hone]
  · have := hin 1 (one_mem _)
    rwa [hone, show Set.image (sphereMap 1) = id from funext hone, image_id] at this

/-- **The polyhedra of the canonical decomposition can be triangulated.** -/
theorem exists_isCellTriangulation (S : CompleteStructure X) (g : Fin k → SL(2, ℂ)) :
    ∃ τ, IsCellTriangulation S g τ := by
  let _ : MulAction S.Γ (Set (OnePoint ℂ)) :=
    { smul := fun γ Q => sphereMap γ '' Q
      one_smul := fun Q => by
        show sphereMap 1 '' Q = Q
        rw [show sphereMap 1 = id from funext sphereMap_one, image_id]
      mul_smul := fun γ δ Q => by
        show sphereMap (γ * δ) '' Q = sphereMap γ '' (sphereMap δ '' Q)
        rw [image_image]
        exact image_congr fun p _ => sphereMap_mul γ δ p }
  obtain ⟨τ, hmove, hτ⟩ := Filling.exists_equivariant_choice
    (G := S.Γ) (D := {P | S.IsCanonicalCell g P})
    (fun γ P hP => hP.image_sphereMap γ.2) (fun γ P hP e => Subtype.ext (hP.eq_one γ.2 e))
    (fun γ T => Set.image (sphereMap γ) '' T)
    (fun γ δ T => image_image_sphereMap_mul γ.1 δ.1 T)
    (fun P T => S.IsCanonicalCell g P → IsRegularIdealTriangulation P T)
    (fun γ P hP T hT _ => (hT hP).image_sphereMap γ)
    (fun P hP => (exists_isRegularIdealTriangulation hP.finite).imp fun T hT _ => hT)
  refine ⟨τ, fun P hP => ⟨hτ P hP hP, fun f hf => ?_⟩⟩
  obtain ⟨γ, hγ, rfl⟩ := (mem_deckMapsAtInfinity_iff S).1 hf
  exact hmove ⟨γ, hγ⟩ P hP

end Published3
