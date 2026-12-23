/-
Linear functors out of a pointed category over a field preserve colimits.
-/
import Canon.Lemmas.TensorCat.PointedLinear
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Colimits in pointed categories over a field

In the pointed category of a bicharacter over a field morphisms are scalars between objects of
equal degree, so the cocones on a diagram to a fixed object form a vector space of dimension at
most one when a colimit exists, and a linear functor preserves the colimit.

* `TensorCat.Pointed.preservesFiniteColimits`: linear functors out of such a category preserve
  finite colimits.
-/

noncomputable section

namespace TensorCat.Pointed

open CategoryTheory CategoryTheory.Limits

universe u r v' u'

variable {G : Type u} {R : Type r} [AddCommGroup G] [Field R] {b : Bicharacter G R}
  {E : Type u'} [Category.{v'} E] [Preadditive E] [Linear R E]

/-- A linear functor out of a pointed category over a field preserves every colimit. -/
theorem preservesColimit {J : Type*} [Category J] (K : J ⥤ Pointed b) (F : Pointed b ⥤ E)
    [F.Linear R] : PreservesColimit K F := by
  classical
  constructor
  intro c hc
  obtain ⟨j₀, hj₀⟩ : ∃ j, scalar (c.ι.app j) ≠ 0 := by
    by_contra h
    push Not at h
    exact id_ne_zero c.pt (hc.hom_ext fun j => hom_ext (by simp [h j]))
  have hd : ∀ j, scalar (c.ι.app j) ≠ 0 → (K.obj j).deg = c.pt.deg := fun j h => by
    by_contra hne
    exact h (scalar_eq_zero (c.ι.app j) hne)
  let i : K.obj j₀ ⟶ c.pt := c.ι.app j₀
  let i' : c.pt ⟶ K.obj j₀ :=
    ofScalar (scalar i)⁻¹ (hd j₀ hj₀).symm
  have hi : i' ≫ i = 𝟙 _ := hom_ext (inv_mul_cancel₀ hj₀)
  refine ⟨{ desc := fun s => F.map i' ≫ s.ι.app j₀, fac := fun s j => ?_, uniq := fun s m hm => ?_ }⟩
  · refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff R _).mp fun φ => ?_)
    let g : G := (K.obj j).deg
    let Y : Pointed b := ⟨g⟩
    -- the values of `φ` on the legs of degree `g`, as a cocone to the object of degree `g`
    let leg : ∀ i : J, (K.obj i).deg = g → (F.obj (K.obj j) ⟶ F.obj (K.obj i)) := fun i h =>
      F.map (ofScalar 1 h.symm)
    let t : ∀ i : J, R := fun i =>
      if h : (K.obj i).deg = g then φ (leg i h ≫ s.ι.app i) else 0
    let T : Cocone K :=
      { pt := Y
        ι :=
          { app := fun i => ⟨t i, fun h => dif_neg h⟩
            naturality := fun x y f => hom_ext (by
              change scalar (K.map f) * t y = t x * 1
              rw [mul_one]
              by_cases hxy : (K.obj x).deg = (K.obj y).deg
              · by_cases hx : (K.obj x).deg = g
                · have hy : (K.obj y).deg = g := hxy ▸ hx
                  simp only [t, dif_pos hx, dif_pos hy]
                  rw [← smul_eq_mul, ← map_smul, ← Linear.smul_comp]
                  simp only [leg]
                  rw [← Functor.map_smul,
                    ← s.w f, Functor.comp_map, ← Category.assoc, ← Functor.map_comp]
                  congr 3
                  exact hom_ext (by simp [mul_comm])
                · simp only [t, dif_neg hx, dif_neg (hxy ▸ hx), mul_zero]
              · rw [scalar_eq_zero _ hxy, zero_mul]
                by_cases hx : (K.obj x).deg = g
                · simp only [t, dif_pos hx]
                  have h0 : K.map f = 0 := eq_zero_of_deg_ne _ hxy
                  rw [← s.w f, Functor.comp_map, h0, show F.map (0 : K.obj x ⟶ K.obj y) = 0 by
                    rw [← zero_smul R (0 : K.obj x ⟶ K.obj y), Functor.map_smul, zero_smul],
                    zero_comp, comp_zero, map_zero]
                · simp only [t, dif_neg hx]) } }
    let u : c.pt ⟶ Y := hc.desc T
    have hu : ∀ i, scalar (c.ι.app i) * scalar u = t i := fun i =>
      congrArg scalar (hc.fac T i)
    have hjj : leg j rfl = 𝟙 _ := F.map_id _
    let A : F.obj (K.obj j) ⟶ s.pt := F.map (c.ι.app j) ≫ F.map i' ≫ s.ι.app j₀
    let B : F.obj (K.obj j) ⟶ s.pt := s.ι.app j
    suffices φ (A - B) = 0 from this
    have htj : t j = φ (s.ι.app j) := (dif_pos (rfl : (K.obj j).deg = g)).trans
      (congrArg φ ((congrArg (· ≫ s.ι.app j) hjj).trans (Category.id_comp _)))
    rw [map_sub, sub_eq_zero]
    change φ (F.map (c.ι.app j) ≫ F.map i' ≫ s.ι.app j₀) = φ (s.ι.app j)
    rw [← htj, ← hu j, ← Category.assoc, ← F.map_comp]
    by_cases hj : scalar (c.ι.app j) = 0
    · have h0 : c.ι.app j ≫ i' = (0 : R) • (c.ι.app j ≫ i') := hom_ext (by simp [hj])
      rw [h0, Functor.map_smul, zero_smul, zero_comp, map_zero, hj, zero_mul]
    · have hg : (K.obj j₀).deg = g := (hd j₀ hj₀).trans (hd j hj).symm
      have h1 : c.ι.app j ≫ i' = (scalar (c.ι.app j) * (scalar i)⁻¹) •
          (ofScalar 1 hg.symm : K.obj j ⟶ K.obj j₀) :=
        hom_ext (by simp [i'])
      rw [h1, Functor.map_smul, Linear.smul_comp, map_smul, smul_eq_mul]
      have h2 := hu j₀
      simp only [t, dif_pos hg] at h2
      change _ * φ (leg j₀ hg ≫ s.ι.app j₀) = _
      rw [← h2, mul_assoc, inv_mul_cancel_left₀ hj₀]
  · have h : F.map i ≫ m = s.ι.app j₀ := hm j₀
    rw [← h, ← Category.assoc, ← F.map_comp, hi, CategoryTheory.Functor.map_id]
    exact (Category.id_comp m).symm

/-- A linear functor out of a pointed category over a field preserves finite colimits. -/
theorem preservesFiniteColimits (F : Pointed b ⥤ E) [F.Linear R] : PreservesFiniteColimits F :=
  ⟨fun _ _ _ => ⟨fun {K} => preservesColimit K F⟩⟩

end TensorCat.Pointed
