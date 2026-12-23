/-
Two closed discs with the same boundary circle and nothing else in common form a sphere.
-/
import Canon.MarkedSurface.Skein
import Canon.Lemmas.Topology.BallGluing
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Two discs with a common boundary circle form a sphere

In a Hausdorff space, the union of two closed discs that have the same boundary circle and meet
only along it is homeomorphic to the unit sphere of three-space: each disc is a copy of the
closed unit disc of `ℂ`, the two copies are glued along the unit circle, and two closed balls
glued along their boundary spheres form a sphere.

## Main results

* `MarkedSurface.IsDisk.nonempty_homeomorph_union_sphere`: the union of the two discs is a
  sphere.
-/

open Set Metric Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- The range of an embedding `f` of `X`, as a subset of a subspace `U` that contains it, is a
copy of `X`: a homeomorphism onto `X` is inverse to `f`. -/
theorem exists_homeomorph_preimage_range {X : Type*} [TopologicalSpace X] {f : X → S}
    (hf : IsEmbedding f) {U : Set S} (hU : range f ⊆ U) :
    ∃ a : (Subtype.val ⁻¹' range f : Set U) ≃ₜ X, ∀ x, f (a x) = ((x : U) : S) := by
  have hfa : ∀ y : range f, f (hf.toHomeomorph.symm y) = y := fun y =>
    congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply y)
  exact ⟨
    { toFun := fun x => hf.toHomeomorph.symm ⟨((x : U) : S), x.2⟩
      invFun := fun z => ⟨⟨f z, hU (mem_range_self z)⟩, mem_range_self z⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (hfa ⟨((x : U) : S), x.2⟩))
      right_inv := fun z => hf.toHomeomorph.symm_apply_apply z
      continuous_toFun := hf.toHomeomorph.symm.continuous.comp
        (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)
      continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk hf.continuous _) _ },
    fun x => hfa ⟨((x : U) : S), x.2⟩⟩

/-- In a Hausdorff space, the union of two closed discs with the same boundary circle that meet
only along this circle is homeomorphic to the unit sphere of three-space. -/
theorem IsDisk.nonempty_homeomorph_union_sphere [T2Space S] {B₁ B₂ C : Set S}
    (h₁ : IsDisk B₁ C) (h₂ : IsDisk B₂ C) (h : B₁ ∩ B₂ = C) :
    Nonempty ((B₁ ∪ B₂ : Set S) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨f₁, hf₁, rfl, hC₁⟩ := h₁
  obtain ⟨f₂, hf₂, rfl, hC₂⟩ := h₂
  obtain ⟨a₁, ha₁⟩ := exists_homeomorph_preimage_range hf₁
    (U := range f₁ ∪ range f₂) subset_union_left
  obtain ⟨a₂, ha₂⟩ := exists_homeomorph_preimage_range hf₂
    (U := range f₁ ∪ range f₂) subset_union_right
  -- a point of one disc lies in the other exactly when its parameter is on the unit circle
  have key : ∀ {f g : closedBall (0 : ℂ) 1 → S}, Function.Injective f →
      f '' {z | ‖(z : ℂ)‖ = 1} = range f ∩ range g → ∀ z : closedBall (0 : ℂ) 1,
        f z ∈ range g ↔ ‖(z : ℂ)‖ = 1 := by
    intro f g hf hfg z
    constructor
    · intro hz
      have hmem : f z ∈ f '' {z | ‖(z : ℂ)‖ = 1} := hfg ▸ ⟨mem_range_self z, hz⟩
      obtain ⟨w, hw, hwz⟩ := hmem
      rwa [← hf hwz]
    · intro hz
      have hmem : f z ∈ range f ∩ range g := hfg ▸ mem_image_of_mem f hz
      exact hmem.2
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Module.finrank ℝ ℂ + 1 := by
    rw [finrank_euclideanSpace_fin, Complex.finrank_real_complex]
  obtain ⟨G, -, -⟩ := exists_homeomorph_sphere_of_ballGluing hd
    (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (by simp)
    (M := (range f₁ ∪ range f₂ : Set S)) (H₁ := Subtype.val ⁻¹' range f₁)
    (H₂ := Subtype.val ⁻¹' range f₂) (eq_univ_of_forall fun x => x.2) a₁
    (fun x => by
      have hx := key hf₁.injective (hC₁.trans h.symm) (a₁ x)
      rwa [ha₁ x] at hx)
    a₂
    (fun x => by
      have hx := key hf₂.injective (hC₂.trans (h.symm.trans (inter_comm _ _))) (a₂ x)
      rwa [ha₂ x] at hx)
  exact ⟨G⟩

end MarkedSurface
