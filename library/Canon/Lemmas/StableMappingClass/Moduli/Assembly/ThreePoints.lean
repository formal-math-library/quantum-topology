/-
Three-pointed spheres form a point.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.GenusZero
import Canon.Lemmas.StableMappingClass.Moduli.Basic.Isomorphism
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Connected
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.Dimension
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Unstable

/-!
# The space of three-pointed spheres

A stable curve of genus zero with three points has at most one component, so it is a smooth
surface without forms, and affine coordinates make any two of them isomorphic.

## Main results

* `smooth_of_zero_three`, `subsingleton_moduli_zero_three`.
-/

open Function Set

noncomputable section

namespace StableMappingClass.Moduli

/-- A stable curve of genus zero with three points is a smooth connected surface without forms. -/
theorem smooth_of_zero_three (C : StableNodalCurve 0 3) : C.nodes = 0 ∧
    Module.finrank ℂ (RiemannSurface.holomorphicOneForms C.carrier) = 0 := by
  have := C.compactSpace
  have := card_components_le C
  have h := C.genus_eq
  rw [finrank_holomorphicOneForms_eq_finsum_genus]
  omega

/-- **The space of three-pointed spheres has one point.** -/
theorem subsingleton_moduli_zero_three : Subsingleton (StableNodalCurve.Moduli 0 3) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨C, rfl⟩ := exists_mk_eq x
  obtain ⟨D, rfl⟩ := exists_mk_eq y
  have hcoord : ∀ E : StableNodalCurve 0 3, ∃ f, IsAffineCoordinate f (E.mark 0) ∧
      f (E.mark 1) ≠ f (E.mark 2) := fun E => by
    have := E.compactSpace
    have := connectedSpace_carrier_of_nodes_eq_zero E (smooth_of_zero_three E).1
    obtain ⟨f, hf⟩ := exists_isAffineCoordinate (smooth_of_zero_three E).2 (E.mark 0)
    refine ⟨f, hf, fun h => absurd (E.injective_mark ?_) (show (1 : Fin 3) ≠ 2 by decide)⟩
    exact (hf.existsUnique _).unique ⟨E.injective_mark.ne (by decide), h⟩
      ⟨E.injective_mark.ne (by decide), rfl⟩
  obtain ⟨f, hf, hf12⟩ := hcoord C
  obtain ⟨h, hh, hh12⟩ := hcoord D
  set α := (h (D.mark 2) - h (D.mark 1)) / (f (C.mark 2) - f (C.mark 1))
  have hα : α ≠ 0 := div_ne_zero (sub_ne_zero.2 hh12.symm) (sub_ne_zero.2 hf12.symm)
  obtain ⟨e, he, hef⟩ := exists_biholomorph_of_isAffineCoordinate hf hh hα
    (h (D.mark 1) - α * f (C.mark 1))
  refine mk_eq_mk_iff.2 ⟨e, isNodalIso_of_equiv (finCongr
    ((smooth_of_zero_three C).1.trans (smooth_of_zero_three D).1.symm))
    (fun k => (Fin.cast (smooth_of_zero_three C).1 k).elim0) fun i => ?_⟩
  by_cases hi : i = 0
  · subst hi
    exact he.symm
  obtain ⟨hne, hval⟩ := hef (C.mark i) (C.injective_mark.ne hi)
  refine (hh.existsUnique (h (D.mark i))).unique ⟨D.injective_mark.ne hi, rfl⟩ ⟨hne, hval.trans ?_⟩
  have hd : f (C.mark 2) - f (C.mark 1) ≠ 0 := sub_ne_zero.2 hf12.symm
  obtain rfl | rfl : i = 1 ∨ i = 2 := by
    revert hi
    fin_cases i <;> simp
  · simp
  · simp only [α]
    field_simp
    ring

end StableMappingClass.Moduli
