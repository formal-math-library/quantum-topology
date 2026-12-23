/-
The stable points of the part of the multiplicative quiver variety where the loops are invertible.
-/
import Canon.Lemmas.ShortProofs.QuiverReduction.ChartTransport

/-!
# The stable locus and the open part where the loops are invertible

`Proj` of the semi-invariants of the centre of `D_q(Mat(Q, d))°` is the open part of the
multiplicative quiver variety where the determinants of the loops do not vanish.  Its stable points
are those of the multiplicative quiver variety that lie in it.

## Main result

* `Supplements.preimage_stableLocus`: the stable locus of the open part.
-/

open AlgebraicGeometry QuantumGroup SourceTargetQuiver ShortProofs.QuiverReduction

namespace Supplements

/-- **A point of the open part where the loops are invertible is stable exactly when it is stable in
the multiplicative quiver variety.** -/
theorem preimage_stableLocus {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [Fintype Q.I₀]
    [Fintype Q.I₁] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}
    {χ : FramedLocusRing ℂ Q d →ₐ[ℂ] FramedCoordinateRing ℂ Q d} (hχ : IsMomentChart χ)
    (g : Q.I₀ → ℂ) (θ : Q.I₀ → ℤ) :
    (hχ.isInvariantChart g θ).morphism ⁻¹ᵁ stableLocus Q d g θ = frobeniusStableLocus Q d g θ := by
  have h := hχ.isInvariantChart g θ
  refine le_antisymm (hχ.preimage_stableLocus_le g θ)
    (iSup_le fun m => iSup_le fun f => iSup_le fun hm => iSup_le fun hf => ?_)
  obtain ⟨n, w, hw, e⟩ := h.exists_semiInvariant h.equivariant h.invariant
    ((congrArg (f.1 ∈ GlModuleAlgebra.semiInvariants _ · θ m) h.ideal).mp f.2)
  have hδw : loopDeterminant Q d * w ∈ (FramedLocusRing.action Q d).semiInvariants
      (FramedLocusRing.fibreIdeal ℂ Q d g) θ m := by
    have h0 := (FramedLocusRing.action Q d).mul_semiInvariant _ θ h.invariant hw
    rwa [zero_add] at h0
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.1 (h.isUnit.pow (n + 1))
  have hu' := inv_mem_semiInvariants (pow_mem_semiInvariants (h.map ⟨_, h.invariant⟩).2 (n + 1)) hu
  have hle : basicLocus f ≤ (hχ.isInvariantChart g θ).morphism ⁻¹ᵁ basicLocus ⟨_, hδw⟩ := by
    rw [h.preimage_basicLocus]
    refine Proj.basicOpen_mono _ _ _ (Dvd.intro_left _
      (homogeneous_pow_mul hu' 1 (h.map ⟨_, hδw⟩) f ?_))
    change f.1 = u ^ 1 * χ (_ * w)
    rw [map_mul, ← e]
    linear_combination (-f.1) * hu
  refine hle.trans ((Scheme.Hom.preimage_mono _ ?_))
  refine le_iSup_of_le m (le_iSup_of_le ⟨_, hδw⟩ (le_iSup_of_le hm (le_iSup_of_le
    (fun x hx hxw => ?_) le_rfl)))
  rw [map_mul] at hxw
  obtain ⟨y, hy⟩ := h.exists_comp_eq (left_ne_zero_of_mul hxw)
  obtain rfl : y.comp χ = x := AlgHom.ext hy
  refine (hχ.stable θ y).1 (hf y (fun z hz => ?_) fun h0 => right_ne_zero_of_mul hxw ?_)
  · rw [h.ideal] at hz
    exact (Ideal.map_le_iff_le_comap (K := RingHom.ker y)).2 hx hz
  · rw [AlgHom.comp_apply, ← e, map_mul, h0, mul_zero]

end Supplements
