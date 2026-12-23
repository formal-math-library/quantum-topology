/-
Circles around the punctures of a plane.
-/
import Canon.Lemmas.Brouwer.Sphere
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.UnitInterval

/-!
# Circles around two punctures

The unit circle around a puncture of the plane does not contract off the punctures, and no
isotopy of the plane that keeps `0` where it is carries the unit circle around `0` onto the unit
circle around `3`, although a translation does.

## Main results

* `MarkedSurface.PlaneCircles.not_nullhomotopic_around`.
* `MarkedSurface.PlaneCircles.not_isotopic_around`.
-/

open Set Metric

noncomputable section

namespace MarkedSurface.PlaneCircles

/-- The unit circle around `c`. -/
def around (c : ℂ) : C(Circle, ℂ) :=
  ⟨fun z => c + z, continuous_const.add continuous_subtype_val⟩

/-- Its points have distance one from `c`. -/
theorem mem_sphere_around (c : ℂ) (z : Circle) : around c z ∈ sphere c 1 := by
  simp [around, Circle.norm_coe]

/-- It fills the sphere of radius one. -/
theorem range_around (c : ℂ) : range (around c) = sphere c 1 := by
  refine subset_antisymm (range_subset_iff.2 (mem_sphere_around c)) fun x hx => ?_
  exact ⟨⟨x - c, mem_sphere_zero_iff_norm.2 (by simpa [dist_eq_norm] using hx)⟩,
    add_sub_cancel c x⟩

/-- It takes no value twice. -/
theorem around_injective (c : ℂ) : Function.Injective (around c) :=
  fun _ _ h => Subtype.ext (add_left_cancel h)

/-- The direction of a vector that is not zero. -/
def direction {X : Type*} [TopologicalSpace X] (u : C(X, ℂ)) (hu : ∀ x, u x ≠ 0) :
    C(X, Circle) :=
  ⟨fun x => ⟨((‖u x‖⁻¹ : ℝ) : ℂ) * u x, mem_sphere_zero_iff_norm.2 (by
      rw [norm_mul, Complex.norm_real, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hu x))])⟩,
    Continuous.subtype_mk ((Complex.continuous_ofReal.comp
      (u.continuous.norm.inv₀ fun x => norm_ne_zero_iff.2 (hu x))).mul u.continuous) _⟩

/-- The direction of a unit vector is the vector. -/
theorem direction_eq {X : Type*} [TopologicalSpace X] (u : C(X, ℂ)) (hu : ∀ x, u x ≠ 0) {x : X}
    {z : Circle} (h : u x = z) : direction u hu x = z :=
  Subtype.ext (show ((‖u x‖⁻¹ : ℝ) : ℂ) * u x = z by rw [h, Circle.norm_coe]; simp)

/-- The identity of the circle does not contract. -/
theorem id_circle_not_nullhomotopic : ¬ (ContinuousMap.id Circle).Nullhomotopic := by
  intro h
  refine Brouwer.not_nullhomotopic_id_sphere (E := ℂ) ?_
  let e : C(sphere (0 : ℂ) 1, Circle) := ⟨fun z => ⟨z.1, z.2⟩, by fun_prop⟩
  let e' : C(Circle, sphere (0 : ℂ) 1) := ⟨fun z => ⟨z.1, z.2⟩, by fun_prop⟩
  exact (h.comp_right e').comp_left e

/-- The unit circle around a puncture does not contract in the punctured plane. -/
theorem not_nullhomotopic_around {P : Set ℂ} {c : ℂ} (hc : c ∈ P) (g : C(Circle, ↥(Pᶜ)))
    (hg : ∀ z, (g z : ℂ) = around c z) : ¬ g.Nullhomotopic := fun hn => by
  let u : C(↥(Pᶜ), ℂ) := ⟨fun x => (x : ℂ) - c, continuous_subtype_val.sub continuous_const⟩
  have hu : ∀ x, u x ≠ 0 := fun x h => x.2 (sub_eq_zero.1 h ▸ hc)
  have e : (direction u hu).comp g = ContinuousMap.id Circle :=
    ContinuousMap.ext fun z => direction_eq u hu (by simp [u, hg, around])
  exact id_circle_not_nullhomotopic (e ▸ hn.comp_right _)

/-- An isotopy of the plane that does not move `0` does not carry the unit circle around `0`
onto the one around `3`. -/
theorem not_isotopic_around {P : Set ℂ} (h0P : (0 : ℂ) ∈ P) :
    ¬ ∃ h : unitInterval → ℂ ≃ₜ ℂ, Continuous (fun x : unitInterval × ℂ => h x.1 x.2) ∧
      h 0 = Homeomorph.refl ℂ ∧ (∀ t, ∀ x ∈ P, h t x = x) ∧
      h 1 '' sphere 0 1 = sphere 3 1 := by
  rintro ⟨h, hc, h0, hfix, h1⟩
  let H : C(unitInterval × Circle, ℂ) := ⟨fun p => h p.1 (around 0 p.2),
    hc.comp (continuous_fst.prodMk ((around 0).continuous.comp continuous_snd))⟩
  have hH : ∀ p, H p ≠ 0 := fun p e => by
    have hz : around 0 p.2 = 0 := (h p.1).injective (e.trans (hfix p.1 0 h0P).symm)
    simpa [hz] using mem_sphere_around 0 p.2
  have : ContractibleSpace (closedBall (3 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace (nonempty_closedBall.2 zero_le_one)
  let u : C(closedBall (3 : ℂ) 1, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hu : ∀ x, u x ≠ 0 := fun x e => by
    have hx : dist (x : ℂ) 3 ≤ 1 := x.2
    rw [show (x : ℂ) = 0 from e] at hx
    norm_num at hx
  let last : C(Circle, closedBall (3 : ℂ) 1) := ⟨fun z => ⟨h 1 (around 0 z),
      sphere_subset_closedBall (h1 ▸ mem_image_of_mem _ (mem_sphere_around 0 z))⟩,
    ((h 1).continuous.comp (around 0).continuous).subtype_mk _⟩
  have hnull : ((direction u hu).comp last).Nullhomotopic :=
    ((id_nullhomotopic _).comp_left last).comp_right _
  let F : ContinuousMap.Homotopy (ContinuousMap.id Circle) ((direction u hu).comp last) :=
    { toFun := direction H hH
      continuous_toFun := (direction H hH).continuous
      map_zero_left := fun z => direction_eq H hH (by simp [H, h0, around])
      map_one_left := fun z => rfl }
  obtain ⟨y, hy⟩ := hnull
  exact id_circle_not_nullhomotopic ⟨y, (ContinuousMap.Homotopic.trans ⟨F⟩ hy)⟩

end MarkedSurface.PlaneCircles

end
