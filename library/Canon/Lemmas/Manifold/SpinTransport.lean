/-
Change of the base frame of a spin structure, and spin boundaries.
-/
import Canon.Manifold.SpinBoundary
import Canon.Lemmas.FundamentalGroup.FreeLoopValue

/-!
# Change of base frame for spin structures

A spin structure is a homomorphism from the fundamental group of the oriented frame bundle at a
base frame.  A path of frames from `p₀` to `p₁` carries the spin structures at `p₀` to the spin
structures at `p₁`, by composition with the change of base point; since the values lie in a
commutative group, the result does not depend on the path, and the change of base frame along
the reversed path is its inverse.

A spin boundary stays a spin boundary when the base frame is moved along a path, and when the
map of frame bundles is replaced by a homotopic one; in both cases the spin structure of the
bounding manifold is moved to the new base frame.

## Main definitions and statements

* `Manifold.SpinStructureB.transport γ σ`: the spin structure at `p₁` obtained from the spin
  structure `σ` at `p₀` by the change of base frame along the path `γ` from `p₀` to `p₁`.
* `Manifold.SpinStructureB.transport_eq`: it does not depend on the path.
* `Manifold.SpinStructureB.IsBoundaryOf.transport`, `Manifold.SpinStructureB.IsBoundaryOf.of_homotopy`
-/

open scoped Manifold
open Module

noncomputable section

namespace Manifold

namespace SpinStructureB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [ConnectedSpace M]
  {o : Orientation I M} {p₀ p₁ : OrientedFrameBundle o}

/-- The change of base frame of a spin structure along a path `γ` of frames from `p₀` to `p₁`:
the spin structure at `p₁` whose value on the class of a loop `ℓ` at `p₁` is the value of `σ` on
the class of the loop `γ · ℓ · γ⁻¹` at `p₀`. -/
def transport (γ : Path p₀ p₁) (σ : SpinStructureB o p₀) : SpinStructureB o p₁ :=
  ⟨σ.1.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath γ.symm).toMonoidHom,
    fun p i j h _ hg => σ.2 p i j h _
      ((FundamentalGroup.representsLoop_mulEquivOfPath_iff γ.symm).2 hg)⟩

/-- The value of a spin structure moved to another base frame. -/
theorem transport_apply (γ : Path p₀ p₁) (σ : SpinStructureB o p₀)
    (g : FundamentalGroup (OrientedFrameBundle o) p₁) :
    (transport γ σ).1 g = σ.1 (FundamentalGroup.fundamentalGroupMulEquivOfPath γ.symm g) :=
  rfl

/-- The change of base frame of a spin structure does not depend on the path. -/
theorem transport_eq (γ γ' : Path p₀ p₁) (σ : SpinStructureB o p₀) :
    transport γ σ = transport γ' σ := by
  refine Subtype.ext (MonoidHom.ext fun g => ?_)
  exact FundamentalGroup.monoidHom_mulEquivOfPath_eq σ.1 γ.symm γ'.symm g

/-- Moving a spin structure along a path and back along the reversed path gives it back. -/
theorem transport_symm_transport (γ : Path p₀ p₁) (σ : SpinStructureB o p₀) :
    transport γ.symm (transport γ σ) = σ := by
  refine Subtype.ext (MonoidHom.ext fun g => ?_)
  rw [transport_apply, transport_apply, Path.symm_symm,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]

/-- Moving a spin structure back along the reversed path and forth along the path gives it
back. -/
theorem transport_transport_symm (γ : Path p₀ p₁) (σ : SpinStructureB o p₁) :
    transport γ (transport γ.symm σ) = σ := by
  refine Subtype.ext (MonoidHom.ext fun g => ?_)
  rw [transport_apply, transport_apply]
  have h := FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply γ.symm g
  rw [Path.symm_symm] at h
  rw [Path.symm_symm, h]

/-- The change of base frame along a path is a bijection between the spin structures at the two
end frames. -/
theorem bijective_transport (γ : Path p₀ p₁) :
    Function.Bijective (transport (o := o) γ) :=
  ⟨fun σ σ' h => by
    rw [← transport_symm_transport γ σ, ← transport_symm_transport γ σ', h],
    fun σ => ⟨transport γ.symm σ, transport_transport_symm γ σ⟩⟩

section Boundary

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H' W] [IsManifold J 1 W] [ConnectedSpace W]
  {oW : Orientation J W} {σ : SpinStructureB o p₀} {j : M → W}
  {F : C(OrientedFrameBundle o, OrientedFrameBundle oW)} {τ : SpinStructureB oW (F p₀)}

/-- A spin boundary stays a spin boundary when the base frame is moved along a path: both spin
structures are moved, that of the bounding manifold along the image path. -/
theorem IsBoundaryOf.transport (h : σ.IsBoundaryOf j F τ) (γ : Path p₀ p₁) :
    (σ.transport γ).IsBoundaryOf j F (τ.transport (γ.map F.continuous)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, h4, fun g => ?_⟩
  rw [transport_apply, transport_apply, h5,
    FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
  rfl

/-- A spin boundary stays a spin boundary when the map of frame bundles is replaced by a
homotopic map that satisfies the frame condition: the spin structure of the bounding manifold is
moved to the new base frame along the track of the base frame. -/
theorem IsBoundaryOf.of_homotopy (h : σ.IsBoundaryOf j F τ)
    {F' : C(OrientedFrameBundle o, OrientedFrameBundle oW)} (K : F.Homotopy F')
    (hd : finrank ℝ E + 1 = finrank ℝ E')
    (hF' : ∀ p : OrientedFrameBundle o,
      (F' p).1.1 = j p.1.1 ∧
        IsOutwardPointing J (F' p).1.1 (OrientedFrameBundle.vec (F' p) (Fin.cast hd 0)) ∧
        ∀ i : Fin (finrank ℝ E), (F' p).1.2 (Fin.cast hd i.succ) =
          ⟨j p.1.1, mfderiv I J j p.1.1 (OrientedFrameBundle.vec p i)⟩) :
    σ.IsBoundaryOf j F' (τ.transport (K.evalAt p₀)) := by
  obtain ⟨h1, h2, h3, ⟨hd', -, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, ⟨hd, hF', h4⟩, fun g => ?_⟩
  rw [transport_apply, h5, FundamentalGroup.map_eq_mulEquivOfPath_evalAt K,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]

end Boundary

end SpinStructureB

end Manifold
