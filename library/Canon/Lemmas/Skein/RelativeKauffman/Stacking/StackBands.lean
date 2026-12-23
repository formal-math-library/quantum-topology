/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.StackMaps
import Canon.Lemmas.Skein.BandFamilyUnion

/-!
# The closed bands of a stack

The closed bands of two families of relative links of the cylinder, copied into the upper and
into the lower half-size copy of the cylinder, form a deformation of bands: the two copies of the
cylinder meet only along the axis, which the closed bands, lying in the interior, avoid.

## Main results

* `Skein.RelKauffmanCylinder.isBandDeformation_stackUp`,
  `Skein.RelKauffmanCylinder.isBandDeformation_stackDown`: the copies of the closed bands of one
  family, at the clamped time.
* `Skein.RelKauffmanCylinder.isBandDeformation_stackBands`: the closed bands `stackBands b₁ b₂`
  of the stack form a deformation of bands in the interior of the cylinder, which sweeps out the
  stack of the sets swept out by the closed bands of the two families.
-/

open scoped Manifold ContDiff Topology

open Set Function

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

variable {k n₁ m₁ n₂ m₂ : ℕ} {ξ : Fin k → ℝ → E3}

/-- The clamped time lies in `[0, 1]`. -/
theorem smoothTransition_mem_Icc (u : ℝ) : Real.smoothTransition u ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩

/-- The closed bands of a family of relative links of the cylinder, at the clamped time, are
carried by a smooth embedding `f` of space which maps the interior of the cylinder into itself
to a deformation of bands in the interior of the cylinder. -/
theorem isBandDeformation_comp_smoothTransition {n m : ℕ} {b : ℝ → Fin n → ℝ × ℝ → E3}
    {a : ℝ → Fin m → ℝ × ℝ → E3} (h : IsRelFamily ξ b a) {f : E3 → E3} (hf : ContDiff ℝ ∞ f)
    (hinj : Injective f) (hd : ∀ p, Injective (fderiv ℝ f p)) :
    IsBandDeformation 𝓘(ℝ, E3) fun u i q => f (b (Real.smoothTransition u) i q) := by
  refine ⟨fun i => ?_, fun u _ => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ((Real.smoothTransition p.1, p.2) : ℝ × ℝ × ℝ) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
    exact (hf.comp ((h.1 i).comp h1)).contMDiff
  · refine (h.2.2 _ (smoothTransition_mem_Icc u)).1.comp_of_injOn hf.contMDiff hinj.injOn
      (fun x _ => ?_) fun x _ => BoundarylessManifold.isInteriorPoint
    rw [mfderiv_eq_fderiv]
    exact hd x

/-- The copies in the upper half-size copy of the cylinder of the closed bands of a family of
relative links, at the clamped time, form a deformation of bands. -/
theorem isBandDeformation_stackUp {n m : ℕ} {b : ℝ → Fin n → ℝ × ℝ → E3}
    {a : ℝ → Fin m → ℝ × ℝ → E3} (h : IsRelFamily ξ b a) :
    IsBandDeformation 𝓘(ℝ, E3) fun u i q => stackUp (b (Real.smoothTransition u) i q) :=
  isBandDeformation_comp_smoothTransition h contDiff_stackUp stackUp_injective
    injective_fderiv_stackUp

/-- The copies in the lower half-size copy of the cylinder of the closed bands of a family of
relative links, at the clamped time, form a deformation of bands. -/
theorem isBandDeformation_stackDown {n m : ℕ} {b : ℝ → Fin n → ℝ × ℝ → E3}
    {a : ℝ → Fin m → ℝ × ℝ → E3} (h : IsRelFamily ξ b a) :
    IsBandDeformation 𝓘(ℝ, E3) fun u i q => stackDown (b (Real.smoothTransition u) i q) :=
  isBandDeformation_comp_smoothTransition h contDiff_stackDown stackDown_injective
    injective_fderiv_stackDown

/-- The upper copy of an interior point of the cylinder is not the lower copy of an interior
point: the two copies meet only along the axis, in the images of points of the lateral
surface. -/
theorem stackUp_ne_stackDown_of_mem_interior {p q : E3} (hp : p ∈ interior cyl)
    (hq : q ∈ interior cyl) : stackUp p ≠ stackDown q := fun h => by
  obtain ⟨h0, h1, -⟩ := eq_of_stackUp_eq_stackDown (interior_subset hp) (interior_subset hq) h
  have := sq_add_sq_lt_one_of_mem_interior_cyl hp
  rw [h0, h1] at this
  norm_num at this

/-- The closed bands of the stack of two families of closed bands sweep out the stack of the
sets swept out by the closed bands of the two families, at the clamped time. -/
theorem bandSet_stackBands (b₁ : ℝ → Fin n₁ → ℝ × ℝ → E3) (b₂ : ℝ → Fin n₂ → ℝ × ℝ → E3)
    (u : ℝ) :
    bandSet (stackBands b₁ b₂ u) =
      stackSet (bandSet (b₁ (Real.smoothTransition u)))
        (bandSet (b₂ (Real.smoothTransition u))) := by
  rw [stackBands, bandSet_append, bandSet_comp, bandSet_comp, stackSet]

/-- **The closed bands of a stack.**  The copies of the closed bands of two families of relative
links of the cylinder (`stackBands`) form a deformation of bands in the interior of the
cylinder, which sweeps out the stack of the sets swept out by the closed bands. -/
theorem isBandDeformation_stackBands {b₁ : ℝ → Fin n₁ → ℝ × ℝ → E3}
    {a₁ : ℝ → Fin m₁ → ℝ × ℝ → E3} {b₂ : ℝ → Fin n₂ → ℝ × ℝ → E3} {a₂ : ℝ → Fin m₂ → ℝ × ℝ → E3}
    (h₁ : IsRelFamily ξ b₁ a₁) (h₂ : IsRelFamily ξ b₂ a₂) :
    IsBandDeformation 𝓘(ℝ, E3) (stackBands b₁ b₂) ∧
      (∀ u i s t, |t| ≤ 1 → stackBands b₁ b₂ u i (s, t) ∈ interior cyl) ∧
      ∀ u, bandSet (stackBands b₁ b₂ u) =
        stackSet (bandSet (b₁ (Real.smoothTransition u)))
          (bandSet (b₂ (Real.smoothTransition u))) := by
  have hi₁ : ∀ u i s t, |t| ≤ 1 → b₁ (Real.smoothTransition u) i (s, t) ∈ interior cyl :=
    fun u => (h₁.2.2 _ (smoothTransition_mem_Icc u)).2.1
  have hi₂ : ∀ u i s t, |t| ≤ 1 → b₂ (Real.smoothTransition u) i (s, t) ∈ interior cyl :=
    fun u => (h₂.2.2 _ (smoothTransition_mem_Icc u)).2.1
  refine ⟨?_, fun u i s t ht => ?_, bandSet_stackBands b₁ b₂⟩
  · refine (isBandDeformation_stackUp h₁).append (isBandDeformation_stackDown h₂) fun u _ => ?_
    rw [Set.disjoint_left]
    rintro x ⟨i, s, t, ht, rfl⟩ ⟨i', s', t', ht', h⟩
    exact stackUp_ne_stackDown_of_mem_interior (hi₁ u i s t ht) (hi₂ u i' s' t' ht') h.symm
  · induction i using Fin.addCases with
    | left i =>
      rw [stackBands, Fin.append_left]
      exact stackUp_mem_interior_cyl_of_mem_interior (hi₁ u i s t ht)
    | right i =>
      rw [stackBands, Fin.append_right]
      exact stackDown_mem_interior_cyl_of_mem_interior (hi₂ u i s t ht)

end RelKauffmanCylinder

end Skein
