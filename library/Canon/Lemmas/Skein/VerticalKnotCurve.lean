/-
Vertical knots are the vertical bands over immersed closed curves of the surface.
-/
import Canon.Lemmas.Skein.VerticalTangle
import Canon.Skein.VerticalArc

/-!
# The curve and the heights of a vertical knot

## Main results

* `Skein.StatedSurfaceTangle.isVerticalKnot_iff_exists_height`.
-/

open Set
open scoped ContDiff Manifold

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]

/-- **The tangles that are vertical knots over `γ`**, `Skein.StatedSurfaceTangle.IsVerticalKnot`:
the curve `γ` is closed, smooth and immersed, it runs inside the surface, and the tangle consists
of the vertical segments of one length `2 ρ` about the points `(γ t, h t)`, for smooth heights `h`
for which the segments at the double points of `γ` do not meet. -/
theorem StatedSurfaceTangle.isVerticalKnot_iff_exists_height {T : StatedSurfaceTangle I S}
    {γ : ℝ → S} :
    T.IsVerticalKnot γ ↔
      (Function.Periodic γ 1 ∧ ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧
        ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0 ∧ I.IsInteriorPoint (γ t)) ∧
      ∃ (h : ℝ → ℝ) (ρ : ℝ), 0 < ρ ∧ Function.Periodic h 1 ∧ ContDiff ℝ ∞ h ∧
        (∀ t t', γ t = γ t' → |h t - h t'| ≤ 2 * ρ → ∃ k : ℤ, t' = t + k) ∧
        T.1.1 = ⋃ t, {γ t} ×ˢ Icc (h t - ρ) (h t + ρ) := by
  have hset : ∀ (h : ℝ → ℝ) (r : ℝ), bandSet (fun _ : Fin 1 => verticalBand γ h r) =
      ⋃ t, {γ t} ×ˢ Icc (h t - |r|) (h t + |r|) := fun h r => by
    ext p
    simp only [bandSet_verticalBand_fin_one, mem_ofPred_eq, mem_iUnion, mem_prod,
      mem_singleton_iff, mem_Icc, abs_le, neg_le_sub_iff_le_add, sub_le_iff_le_add,
      add_comm (|r|)]
  constructor
  · rintro ⟨h, r, hp, hT, -⟩
    have hb := hp.1.1
    exact ⟨⟨VerticalBandFamily.periodic_curve hb, VerticalBandFamily.contMDiff_curve hb, fun t =>
        ⟨VerticalBandFamily.mfderiv_curve_ne_zero hb t,
          VerticalBandFamily.isInteriorPoint_curve hb t⟩⟩,
      h, |r|, abs_pos.2 (VerticalBandFamily.ne_zero hb), VerticalBandFamily.periodic_height hb,
      VerticalBandFamily.contDiff_height hb,
      fun _ _ => VerticalBandFamily.exists_int_of_curve_eq hb, hT.trans (hset h r)⟩
  · rintro ⟨⟨hγp, hγ, hγ'⟩, h, ρ, hρ, hhp, hh, hsep, hT⟩
    have hb := isBandFamily_verticalBand_fin_one hρ hγ hh hγp hhp (fun t => (hγ' t).1)
      (fun t t' e => (le_or_gt _ _).imp_left (hsep t t' e)) fun t => (hγ' t).2
    have hT' : T.1.1 = bandSet fun _ : Fin 1 => verticalBand γ h ρ := by
      rw [hT, hset, abs_of_pos hρ]
    refine ⟨h, ρ, isTangleParam_of_isBandFamily hb _, hT',
      StatedTangle.ends_eq_empty_of_isInteriorPoint T ?_⟩
    rw [hT']
    rintro _ ⟨i, t, s, hs, rfl⟩
    exact hb.2.2.2.2 i t s hs

end Skein
