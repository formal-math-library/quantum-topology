/-
Orientability is invariant under homeomorphisms.
-/
import Canon.TopManifold.Orientation
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.SingularHomology.LocalMap

/-!
# Carrying orientations along homeomorphisms

A homeomorphism carries the interior onto the interior, the charts to charts and the classes
along subsets to classes along the images, so it carries orientations to orientations.

## Main results

* `NormalSurfaces.nonempty_orientation_congr`: homeomorphic spaces are orientable together.
-/

open AlgebraicTopology TopManifold Set Metric CategoryTheory

namespace NormalSurfaces

universe u

variable {n : ℕ} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism maps the interior onto the interior. -/
theorem mem_manifoldInterior_iff (e : X ≃ₜ Y) (x : X) :
    x ∈ manifoldInterior n X ↔ e x ∈ manifoldInterior n Y := by
  refine ⟨fun h hn hb => h ?_, fun h hn hb => h ?_⟩
  · rw [← preimage_boundary e]
    exact hb
  · rwa [← preimage_boundary e] at hb

/-- An orientation is carried along a homeomorphism. -/
theorem nonempty_orientation_of_homeomorph (e : X ≃ₜ Y) (o : Orientation n X) :
    Nonempty (Orientation n Y) := by
  let h : ↥(manifoldInterior n X) ≃ₜ ↥(manifoldInterior n Y) :=
    e.subtype (mem_manifoldInterior_iff e)
  let f : C(↥(manifoldInterior n X), ↥(manifoldInterior n Y)) := ⟨h, h.continuous⟩
  let g : C(↥(manifoldInterior n Y), ↥(manifoldInterior n X)) := ⟨h.symm, h.symm.continuous⟩
  -- maps along a set and its image, inverse to each other
  have hsurj : ∀ (A : Set ↥(manifoldInterior n X)) (B : Set ↥(manifoldInterior n Y))
      (hf : MapsTo f Aᶜ Bᶜ), MapsTo g Bᶜ Aᶜ →
      Function.Surjective (relativeHomology.map ℤ f (subset_univ Aᶜ) (subset_univ Bᶜ)
        (mapsTo_univ _ _) hf n).hom := fun A B hf hg β => by
    refine ⟨(relativeHomology.map ℤ g (subset_univ Bᶜ) (subset_univ Aᶜ)
      (mapsTo_univ _ _) hg n).hom β, ?_⟩
    have hgf : f.comp g = ContinuousMap.id _ := ContinuousMap.ext h.apply_symm_apply
    have h₁ := relativeHomology.map_comp ℤ g f (subset_univ Bᶜ) (subset_univ Aᶜ)
      (subset_univ Bᶜ) (mapsTo_univ _ _) hg (mapsTo_univ _ _) hf n
    have h₂ := relativeHomology.map_congr ℤ hgf (subset_univ Bᶜ) (subset_univ Bᶜ)
      ((mapsTo_univ _ _).comp (mapsTo_univ _ _)) (hf.comp hg) (mapsTo_univ _ _)
      (fun _ hy => hy) n
    have h₃ := relativeHomology.map_id ℤ (subset_univ Bᶜ) (mapsTo_univ _ _)
      (fun _ hy => hy) n
    exact congrArg (fun φ => φ.hom β) (h₁.symm.trans (h₂.trans h₃))
  have hgen : ∀ (A : Set ↥(manifoldInterior n X)) (B : Set ↥(manifoldInterior n Y))
      (hf : MapsTo f Aᶜ Bᶜ), MapsTo g Bᶜ Aᶜ → ∀ α : homologyAlong ℤ A n,
      Submodule.span ℤ {α} = ⊤ →
      Submodule.span ℤ {(relativeHomology.map ℤ f (subset_univ Aᶜ) (subset_univ Bᶜ)
        (mapsTo_univ _ _) hf n).hom α} = ⊤ := fun A B hf hg α hα => by
    rw [← Set.image_singleton, Submodule.span_image, hα, Submodule.map_top,
      LinearMap.range_eq_top]
    exact hsurj A B hf hg
  have hpt : ∀ y, MapsTo f {h.symm y}ᶜ {y}ᶜ := fun y z hz e' => hz <| by
    rw [mem_singleton_iff, ← show h z = y from e']
    exact (h.symm_apply_apply z).symm
  refine ⟨⟨fun y => ⟨_, hgen _ _ (hpt y) (fun z hz e' => hz (h.symm.injective e'))
    (o.toFun (h.symm y)).val (o.toFun (h.symm y)).span_eq_top⟩, fun y => ?_⟩⟩
  obtain ⟨c, hc, hct, r, hr, μB, hμB, hres⟩ := o.locally_consistent (h.symm y)
  refine ⟨h.symm.toOpenPartialHomeomorph.trans c, by simpa using hc, by simp [hct], r, hr, ?_⟩
  have hB : (h.symm.toOpenPartialHomeomorph.trans c).symm ''
      ball ((h.symm.toOpenPartialHomeomorph.trans c) y) r =
      h '' (c.symm '' ball (c (h.symm y)) r) := by
    simp [Set.image_image]
  rw [hB]
  have hfB : MapsTo f (c.symm '' ball (c (h.symm y)) r)ᶜ
      (h '' (c.symm '' ball (c (h.symm y)) r))ᶜ := fun z hz ⟨w, hw, e'⟩ =>
    hz (h.injective e' ▸ hw)
  refine ⟨_, hgen _ _ hfB (fun z hz hw => hz ⟨_, hw, h.apply_symm_apply z⟩) μB hμB,
    fun z hz => ?_⟩
  have hz' : h.symm z ∈ c.symm '' ball (c (h.symm y)) r := by
    obtain ⟨w, hw, rfl⟩ := hz
    rwa [h.symm_apply_apply]
  simp only
  rw [← hres _ hz']
  exact relativeHomology.map_map_eq_map_map ℤ f (ContinuousMap.id _) (ContinuousMap.id _) f rfl
    _ _ _ _ _ _ _ _ _ _ _ _ n μB

/-- **Homeomorphic spaces are orientable together.** -/
theorem nonempty_orientation_congr (e : X ≃ₜ Y) :
    Nonempty (Orientation n X) ↔ Nonempty (Orientation n Y) :=
  ⟨fun ⟨o⟩ => nonempty_orientation_of_homeomorph e o,
    fun ⟨o⟩ => nonempty_orientation_of_homeomorph e.symm o⟩

end NormalSurfaces
