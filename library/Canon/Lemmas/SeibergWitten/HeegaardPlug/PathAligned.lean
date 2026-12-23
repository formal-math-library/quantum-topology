/-
Spinors of monopoles are nearly parallel to the field where it is not zero, for a path of fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MildMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MildSegment

/-!
# Spinors off the zeros of a path of exact fields

The monopoles of a large perturbation along an exact field are nearly parallel to the field where it
has no zeros, with one bound for the fields of a path.

## Main result

* `SeibergWitten.HeegaardPlug.IsMildPath.exists_norm_betaPart_le`
-/

open Set SeibergWitten.LargeField
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M} {n : M → Fin 3 → ℝ}
  {G : ℝ → ExactField o}

/-- **Where the fields of a path have no zeros** the part `β` of the spinor of a solution is of the
order `1 / √r`, with one bound for the whole path. -/
theorem IsMildPath.exists_norm_betaPart_le (hG : IsMildPath G)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ y, n y ⬝ᵥ n y = 1) {K : Set M}
    (hK : IsCompact K) (hK0 : ∀ y ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, (G s).field y ≠ 0) :
    ∃ D R, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ≥ R, ∀ x,
      IsPath (G s).isFrame (fun y => (G s).vector (n y) y) (G s).field 0 r (fun _ => x) →
        ∀ y ∈ K, ‖betaPart ((√((G s).field y ⬝ᵥ (G s).field y))⁻¹ • (G s).field y) (n y)
          (x.2 y)‖ ≤ D / √r := by
  have hv := hG.isSmoothFunctionFamily_field
  have hdir (s : ℝ) := ExactField.direction_eq (G := G s) hn1
  obtain ⟨κ, hκ, h⟩ := exists_norm_sq_betaPart_le_of_le_family (he := fun s => (G s).isFrame)
    (u := fun s y => (G s).vector (n y) y) (b := 0) hG.isFrameFamily (fun s => by rwa [hdir])
    (fun s y => by rw [hdir, hn1]) (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hv
    (isSmoothFunctionFamily_const contMDiff_const)
  obtain ⟨c, hc, hcK⟩ := (isCompact_Icc.prod hK).exists_forall_le' (a := 0)
    (f := fun q : ℝ × M => √((G q.1).field q.2 ⬝ᵥ (G q.1).field q.2))
    (hv.continuous.dotProduct hv.continuous).sqrt.continuousOn fun q hq =>
      Real.sqrt_pos.2 (Matrix.dotProduct_self_star_pos_iff.2 (hK0 _ hq.2 _ hq.1))
  refine ⟨√(κ / c ^ 2 + κ ^ 2 / c ^ 5), max 1 ((κ / c) ^ 3), fun s hs r hr x hx y hy => ?_⟩
  rw [ge_iff_le, max_le_iff] at hr
  have hr0 : 0 < r := by linarith
  have hφ : FurtherProofs.MonopoleKnot.IsSmoothFunctionFamily fun _ : ℝ => x.2 := hx.smooth.2
  obtain ⟨B, -, hB⟩ := exists_norm_le_of_continuous (ι := Unit) fun _ =>
    (hφ.contMDiff 0).continuous
  have h1 : κ * r ^ (-(1 / 3) : ℝ) ≤ c := by
    have h2 : κ / c ≤ r ^ (1 / 3 : ℝ) := by
      refine (Real.le_rpow_inv_iff_of_pos (by positivity) hr0.le (by norm_num : (0 : ℝ) < 3)).2 ?_
        |>.trans_eq (by norm_num)
      exact_mod_cast hr.2
    rw [Real.rpow_neg hr0.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm]
    exact (div_le_iff₀ hc).1 h2
  have hw := hcK (s, y) ⟨hs, hy⟩
  obtain ⟨-, h2⟩ := h s hs r hr.1 _ B hx (fun _ => hB ()) 0 y _ rfl (h1.trans hw)
  rw [hdir] at h2
  dsimp only at hw
  set w := √((G s).field y ⬝ᵥ (G s).field y)
  have hw0 : 0 < w := hc.trans_le hw
  rw [← Real.sqrt_div' _ hr0.le]
  refine Real.le_sqrt_of_sq_le ?_
  calc _ ≤ κ * (w + κ / (r * w ^ 2)) / (r * w ^ 3) := by
        rw [le_div_iff₀' (by positivity)]
        exact h2.trans (by gcongr; exact sub_le_self _ (sq_nonneg _))
    _ = (κ / w ^ 2 + κ ^ 2 / w ^ 5 / r) / r := by field_simp
    _ ≤ (κ / c ^ 2 + κ ^ 2 / c ^ 5) / r := div_le_div_of_nonneg_right (add_le_add (by gcongr)
        ((div_le_self (by positivity) hr.1).trans (by gcongr))) hr0.le

end SeibergWitten.HeegaardPlug
