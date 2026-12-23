/-
Bijections of the vertices acting on barycentric coordinates.
-/
import Canon.Lemmas.Manifold3.EquivariantSphere.Setting
import Mathlib.Algebra.Group.End
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Translated simplices

A bijection of the vertices moves barycentric coordinates by reindexing.  It takes simplices, rims
and rays to simplices, rims and rays, and so regions to regions.

## Main definitions

* `EquivariantSphere.translate`: the homeomorphism of the coordinates.
-/

open Set

noncomputable section

namespace EquivariantSphere

variable {V : Type*}

/-- The coordinates moved along a bijection of the vertices. -/
def translate (f : Equiv.Perm V) : (V → ℝ) ≃ₜ (V → ℝ) :=
  Homeomorph.piCongrLeft (Y := fun _ => ℝ) f

variable {f g : Equiv.Perm V} {p : V → ℝ} {s : Finset V}

/-- A moved point has the coordinate of the point it comes from. -/
theorem translate_apply_apply (f : Equiv.Perm V) (p : V → ℝ) (v : V) :
    translate f p (f v) = p v :=
  Homeomorph.piCongrLeft_apply_apply (Y := fun _ => ℝ) f p v

/-- The identity moves nothing. -/
theorem translate_one : translate (1 : Equiv.Perm V) p = p :=
  funext fun v => translate_apply_apply 1 p v

/-- Moves compose. -/
theorem translate_mul : translate (g * f) p = translate g (translate f p) := funext fun v => by
  obtain ⟨w, rfl⟩ := (g * f).surjective v
  rw [translate_apply_apply, Equiv.Perm.mul_apply, translate_apply_apply, translate_apply_apply]

/-- A moved simplex. -/
theorem translate_mem_cell_iff :
    translate f p ∈ cell (f.finsetCongr s) ↔ p ∈ cell s := by
  simp only [cell, mem_ofPred_eq, Equiv.finsetCongr_apply, Finset.sum_map, Equiv.coe_toEmbedding,
    translate_apply_apply]
  refine and_congr ?_ (and_congr_left fun _ => ?_)
  · rw [f.surjective.forall]
    simp [translate_apply_apply]
  · rw [f.surjective.forall]
    simp [translate_apply_apply]

/-- A moved simplex as an image. -/
theorem translate_image_cell : translate f '' cell s = cell (f.finsetCongr s) := by
  ext w
  obtain ⟨p, rfl⟩ := (translate f).surjective w
  rw [(translate f).injective.mem_set_image, translate_mem_cell_iff]

/-- A moved rim. -/
theorem translate_mem_rim_iff :
    translate f p ∈ rim (f.finsetCongr s) ↔ p ∈ rim s := by
  rw [rim, rim, mem_ofPred_eq, mem_ofPred_eq, translate_mem_cell_iff]
  refine and_congr_right fun _ => ?_
  rw [f.surjective.exists]
  simp [Equiv.finsetCongr_apply, translate_apply_apply]

/-- A moved rim as an image. -/
theorem translate_image_rim : translate f '' rim s = rim (f.finsetCongr s) := by
  ext w
  obtain ⟨p, rfl⟩ := (translate f).surjective w
  rw [(translate f).injective.mem_set_image, translate_mem_rim_iff]

/-- A moved barycentre. -/
theorem translate_centre : translate f (centre s) = centre (f.finsetCongr s) := funext fun v => by
  obtain ⟨w, rfl⟩ := f.surjective v
  by_cases hw : w ∈ s <;> simp [translate_apply_apply, centre, Equiv.finsetCongr_apply, hw]

/-- A moved ray. -/
theorem translate_radial {t : ℝ} :
    translate f (radial s t p) = radial (f.finsetCongr s) t (translate f p) := funext fun v => by
  obtain ⟨w, rfl⟩ := f.surjective v
  have h := congrFun (translate_centre (f := f) (s := s)) (f w)
  rw [translate_apply_apply] at h
  simp only [radial, Pi.add_apply, Pi.smul_apply, translate_apply_apply, ← h]

/-- A moved region. -/
theorem translate_image_region {c : Set (V → ℝ)} {q : V → ℝ} (hq : q ∈ rim s) (hqc : q ∉ c) :
    translate f '' region s c q = region (f.finsetCongr s) (translate f '' c) (translate f q) := by
  have hmem : q ∈ rim s \ c := ⟨hq, hqc⟩
  rw [region, image_sdiff (translate f).injective, (translate f).image_connectedComponentIn hmem,
    image_sdiff (translate f).injective, translate_image_rim, region]

end EquivariantSphere
