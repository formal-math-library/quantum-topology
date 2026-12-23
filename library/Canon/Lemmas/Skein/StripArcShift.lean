/-
The arc across the thickened strip, slid along the two edges.
-/
import Canon.Skein.OrderedAlong
import Canon.Lemmas.Skein.BoundaryOrder
import Canon.Lemmas.Skein.StripGluing
import Canon.Lemmas.Skein.TangleDiagram.Examples

/-!
# The arc across the strip, slid along the two edges

For each real `y` the vertical band over the segment `[0, 1] × {y}` of the strip `[0, 1] × ℝ`
gives a stated diagram that is ordered along every orientation of the boundary.  Different `y`
give different end points on the edges.

## Main definitions

* `Skein.shiftPath`, `Skein.shiftBand`, `Skein.shiftTangle`: the path, its band and the tangle.

## Main statements

* `Skein.isDiagramPosition_shiftBand`: the band stands in diagram position.
* `Skein.isOrderedAlong_shiftTangle`: the tangle is ordered along all signs.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open StripBoundary

/-- The straight path across the strip at the height `y` of the strip. -/
def shiftPath (y t : ℝ) : Icc (0 : ℝ) 1 × ℝ :=
  (projIcc 0 1 zero_le_one t, y)

/-- The first coordinate of the shifted path is the parameter. -/
theorem shiftPath_fst_coe {y t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ((shiftPath y t).1 : ℝ) = t :=
  stripPath_fst_coe ht

/-- The shifted path has a velocity that does not vanish. -/
theorem mfderivWithin_shiftPath_ne_zero (y : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (shiftPath y) (Icc 0 1) t ≠ 0 := by
  have hπ : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : Icc (0 : ℝ) 1 × ℝ => (p.1 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_fst
  have hs : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ (shiftPath y) (Icc 0 1) :=
    contMDiffOn_projIcc.prodMk contMDiffOn_const
  refine Manifold.mfderivWithin_ne_zero_of_comp (c := 1) ((hπ.mdifferentiable (by simp)) _)
    ((hs.mdifferentiableOn (by simp)) t ht)
    (uniqueDiffOn_Icc zero_lt_one t ht) ?_ one_ne_zero
  exact (hasDerivWithinAt_id t _).congr (fun s hs => shiftPath_fst_coe hs) (shiftPath_fst_coe ht)

/-- The band over the shifted path, with both ends at the height `0`. -/
def shiftBand (y : ℝ) : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ :=
  verticalBand (shiftPath y) (fun t => 0 + (0 - 0) * t) 1

/-- The band over the shifted path is a boundary tangle. -/
theorem isTangleParam_shiftBand (y : ℝ) :
    IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => shiftBand y) := by
  have hb : ∀ t ∈ Icc (0 : ℝ) 1,
      shiftPath y t ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) ↔ t = 0 ∨ t = 1 :=
    fun t ht => by rw [mem_boundary_strip_iff, shiftPath_fst_coe ht]
  have h0 := (hb 0 (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl)
  have h1 := (hb 1 (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl)
  refine isTangleParam_verticalArc _ (contMDiffOn_projIcc.prodMk contMDiffOn_const)
    (fun t ht => mfderivWithin_shiftPath_ne_zero y ht) (by fun_prop) one_pos ?_ hb h0 h1 ?_
  · intro t ht t' ht' h
    rw [← shiftPath_fst_coe (y := y) ht, ← shiftPath_fst_coe (y := y) ht', h]
  · intro h
    rw [connectedComponentIn_boundary_strip h0, connectedComponentIn_boundary_strip h1] at h
    have := h.subset (show shiftPath y 0 ∈ {z : Icc (0 : ℝ) 1 × ℝ |
      (z.1 : ℝ) = ((shiftPath y 0).1 : ℝ)} from rfl)
    rw [mem_ofPred, shiftPath_fst_coe (left_mem_Icc.2 zero_le_one),
      shiftPath_fst_coe (right_mem_Icc.2 zero_le_one)] at this
    norm_num at this

/-- The band over the shifted path stands in diagram position. -/
theorem isDiagramPosition_shiftBand (y : ℝ) :
    IsDiagramPosition ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => shiftBand y) := by
  have hinj : InjOn (shiftPath y) (Icc 0 1) := fun t ht t' ht' h => by
    rw [← shiftPath_fst_coe (y := y) ht, ← shiftPath_fst_coe (y := y) ht', h]
  refine isDiagramPosition_verticalArcs (γ := fun _ => shiftPath y)
    (η := fun _ t => 0 + (0 - 0) * t) (r := fun _ => 1) _ (isTangleParam_shiftBand y) ?_ ?_ ?_
  · exact fun j t ht => mfderivWithin_shiftPath_ne_zero y ht
  · refine finite_empty.subset ?_
    rintro z ⟨j, j', t, ht, t', ht', hne, hz, hz'⟩
    exact hne (Prod.ext (Subsingleton.elim _ _) (hinj ht ht' (hz.trans hz'.symm)))
  · exact fun j j' t ht t' ht' hne heq =>
      absurd (Prod.ext (Subsingleton.elim _ _) (hinj ht ht' heq)) hne

/-- The tangle over the shifted path. -/
def shiftTangle (y : ℝ) (ε₀ ε₁ : ℤˣ) :
    StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) :=
  arcTangle (isTangleParam_shiftBand y) ε₀ ε₁

/-- The tangle over the shifted path stands over the segment at the height `y` of the strip. -/
theorem snd_eq_of_mem_shiftTangle {y : ℝ} {ε₀ ε₁ : ℤˣ} {p : (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hp : p ∈ (shiftTangle y ε₀ ε₁).1.1) : p.1.2 = y := by
  rw [shiftTangle, arcTangle_bands] at hp
  obtain ⟨q, -, rfl⟩ := hp
  rfl

/-- The end of the tangle over the shifted path on the left edge. -/
theorem left_mem_image_fst_shiftTangle (y : ℝ) (ε₀ ε₁ : ℤˣ) :
    shiftPath y 0 ∈ Prod.fst '' (shiftTangle y ε₀ ε₁).1.1 ∩
      ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := by
  refine ⟨⟨shiftBand y (0, 0), ?_, rfl⟩, ?_⟩
  · rw [shiftTangle, arcTangle_bands]
    exact mem_image_of_mem _ ⟨by norm_num, by norm_num⟩
  · rw [mem_boundary_strip_iff]
    exact Or.inl (shiftPath_fst_coe (left_mem_Icc.2 zero_le_one))

/-- The tangle over the shifted path is ordered along every orientation of the boundary. -/
theorem isOrderedAlong_shiftTangle
    (o : Manifold.Orientation ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
    (d : ConnectedComponents (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) → ℤˣ)
    (y : ℝ) (ε₀ ε₁ : ℤˣ) : (shiftTangle y ε₀ ε₁).IsOrderedAlong o d := by
  have hnot : ∀ p ∈ (shiftTangle y ε₀ ε₁).1.1,
      ∀ q ∈ (shiftTangle y ε₀ ε₁).1.1, ¬ BoundaryPrecedes o p.1 q.1 := by
    rintro p hp q hq ⟨ψ, hψ, x, hxD, z, hzD, hx, hz, hzx, hpx, hqz⟩
    have h1 := fst_eq_of_boundary_iff hψ.1.continuous hψ.2.2.2 hx hz
    have h2 : (ψ x).2 = (ψ z).2 := by
      rw [hpx, hqz, snd_eq_of_mem_shiftTangle hp, snd_eq_of_mem_shiftTangle hq]
    rw [hψ.2.2.1 hxD hzD (Prod.ext (Subtype.ext h1) h2)] at hzx
    exact absurd hzx (lt_irrefl _)
  exact ⟨⟨0, 1, _, _, _, isDiagramPosition_shiftBand y, rfl⟩, fun p hp q hq _ =>
    ⟨fun _ h => absurd h (hnot p hp q hq), fun _ h => absurd h (hnot q hq p hp)⟩⟩

end Skein
