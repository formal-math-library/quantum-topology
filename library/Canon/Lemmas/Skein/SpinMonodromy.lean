/-
The spin monodromy of a framed knot at a base frame: uniqueness, frame loops and twisted spin
structures.
-/
import Canon.Lemmas.Skein.ThickenedPlaneEight

/-!
# The spin monodromy of a framed knot, at a base frame

This file works with a spin structure given at one base frame `p₀`, a homomorphism from the
fundamental group of the frame bundle at `p₀` to `{1, -1}` with value `-1` on the rotation loops,
and with the relation `Skein.IsBasedSpinMonodromy` that reads the monodromy of a framed knot on
the elements of the fundamental group at `p₀` representing a frame loop of its band.  The
relation `Skein.IsSpinMonodromy`, for spin structures given at all base frames, is reduced to it
in `Canon.Lemmas.Skein.SpinMonodromyUnbased`.

Two frame loops of one band are homotopic, so the monodromy can be read on any frame loop of
the band.  Twisting the spin structure by a class of `H¹(F × ℝ; ℤ/2)` adds the
value of the class on the knot to the monodromy.

## Main definitions and results

* `Skein.IsBasedSpinMonodromy σ b s`: the monodromy relation for a spin structure at a base
  frame.
* `Skein.isBasedSpinMonodromy_iff_of_representsLoop`: the monodromy is read on any frame loop and
  any element of the fundamental group representing it.
* `Skein.isBasedSpinMonodromy_iff_forall`: on a connected surface, the monodromy in terms of all
  the elements representing a frame loop.
* `Skein.IsBasedSpinMonodromy.twist`: the monodromy with respect to a twisted spin structure.
* `Skein.ThickenedPlane.isBasedSpinMonodromy_circle`: the round circle of the plane with its
  vertical framing has monodromy `1` with respect to every spin structure of the thickened plane.
* `Skein.ThickenedPlane.isBasedSpinMonodromy_eight`: the lifted figure-eight curve with its
  vertical framing has monodromy `0`.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Skein

open Manifold FundamentalGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : Manifold.Orientation I F} {p₀ : OrientedFrameBundle (thickenedOrientation o)}
  {σ : {ξ : FundamentalGroup (OrientedFrameBundle (thickenedOrientation o)) p₀ →* ℤˣ //
    IsSpinClass ξ}}
  {h : 3 = finrank ℝ (E × ℝ)} {b : ℝ × ℝ → F × ℝ}
  {φ : C(Circle, OrientedFrameBundle (thickenedOrientation o))} {s s' : ZMod 2}

/-- The element `s` of `ℤ/2` is the monodromy of the band `b` with respect to a spin structure
given at the base frame `p₀`, a homomorphism `σ` from the fundamental group of the frame bundle
at `p₀` to `{1, -1}` with value `-1` on the rotation loops: `b` is a band, `F × ℝ` has dimension
three, and `σ` takes the value `(-1) ^ s` on an element of the fundamental group at `p₀` that
represents a frame loop of `b`.  A knot outside the path component of the base frame has no
monodromy in this sense. -/
def IsBasedSpinMonodromy
    (σ : {ξ : FundamentalGroup (OrientedFrameBundle (thickenedOrientation o)) p₀ →* ℤˣ //
      IsSpinClass ξ}) (b : ℝ × ℝ → F × ℝ) (s : ZMod 2) : Prop :=
  IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => b) ∧
    ∃ (h : 3 = finrank ℝ (E × ℝ)) (φ : C(Circle, OrientedFrameBundle (thickenedOrientation o)))
      (g : FundamentalGroup (OrientedFrameBundle (thickenedOrientation o)) p₀),
      IsBandFrameLoop o h b φ ∧ RepresentsLoop g φ ∧ σ.1 g = (-1) ^ s.val

/-- The spin monodromy of a band can be read on any of its frame loops and on any element of
the fundamental group that represents it: `s` is the monodromy exactly when the spin structure
takes the value `(-1) ^ s` on this element. -/
theorem isBasedSpinMonodromy_iff_of_representsLoop
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => b)) (hφ : IsBandFrameLoop o h b φ)
    {g : FundamentalGroup (OrientedFrameBundle (thickenedOrientation o)) p₀}
    (hg : RepresentsLoop g φ) : IsBasedSpinMonodromy σ b s ↔ σ.1 g = (-1) ^ s.val := by
  constructor
  · rintro ⟨-, h', φ', g', hφ', hg', hval⟩
    rw [← hval]
    exact RepresentsLoop.map_eq σ.1 (hg.of_homotopic (hφ.homotopic hφ')) hg'
  · intro hval
    exact ⟨hb, h, φ, g, hφ, hg, hval⟩

/-- On a connected surface, the spin monodromy in terms of all the elements of the fundamental
group that represent a frame loop: `s` is the monodromy exactly when the spin structure takes
the value `(-1) ^ s` on each of them. -/
theorem isBasedSpinMonodromy_iff_forall [ConnectedSpace F]
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => b)) (hφ : IsBandFrameLoop o h b φ) :
    IsBasedSpinMonodromy σ b s ↔
      ∀ g : FundamentalGroup (OrientedFrameBundle (thickenedOrientation o)) p₀,
        RepresentsLoop g φ → σ.1 g = (-1) ^ s.val := by
  have := pathConnectedSpace_orientedFrameBundle p₀
  obtain ⟨g₀, hg₀⟩ := exists_representsLoop p₀ φ
  constructor
  · intro hs g hg
    exact (isBasedSpinMonodromy_iff_of_representsLoop hb hφ hg).1 hs
  · intro hval
    exact (isBasedSpinMonodromy_iff_of_representsLoop hb hφ hg₀).2 (hval g₀ hg₀)

/-- The monodromy with respect to a twisted spin structure.  Let `α` be a class of
`H¹(F × ℝ; ℤ/2)`, a homomorphism from the fundamental group of the thickened surface to
`{1, -1}`, with value `(-1) ^ e` on the elements representing the core `c` of the band `b`.  If
`s` is the monodromy of `b` with respect to `σ`, then `s + e` is its monodromy with respect to
the spin structure `σ` twisted by `α`. -/
theorem IsBasedSpinMonodromy.twist [ConnectedSpace F]
    {σ : SpinStructureB (thickenedOrientation o) p₀}
    (α : FundamentalGroup (F × ℝ) (OrientedFrameBundle.proj p₀) →* ℤˣ) {c : C(Circle, F × ℝ)}
    (hc : ∀ t : ℝ, c (Circle.exp (2 * Real.pi * t)) = b (t, 0)) {e : ZMod 2}
    (hα : ∀ k : FundamentalGroup (F × ℝ) (OrientedFrameBundle.proj p₀),
      RepresentsLoop k c → α k = (-1) ^ e.val)
    (hs : IsBasedSpinMonodromy σ b s) :
    IsBasedSpinMonodromy (SpinStructureB.twist α σ) b (s + e) := by
  obtain ⟨hb, h, φ, g, hφ, hg, hval⟩ := hs
  refine ⟨hb, h, φ, g, hφ, hg, ?_⟩
  have hproj : OrientedFrameBundle.proj.comp φ = c := by
    ext1 z
    obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
    rw [hc]
    exact IsBandFrameLoop.proj_eq hφ t
  have h1 : (SpinStructureB.twist α σ).1 g =
      σ.1 g * α (FundamentalGroup.map OrientedFrameBundle.proj p₀ g) := rfl
  have h2 := hg.map OrientedFrameBundle.proj
  rw [hproj] at h2
  rw [h1, hval, hα _ h2, neg_one_pow_val_mul]

/-! ### The thickened Euclidean plane -/

namespace ThickenedPlane

variable {p₀ : OrientedFrameBundle orientation}

/-- The round circle of the plane with its vertical framing has monodromy `1` with respect to
every spin structure of the thickened plane. -/
theorem isBasedSpinMonodromy_circle (σ : SpinStructureB orientation p₀) :
    IsBasedSpinMonodromy σ (verticalBand planeCircleTurn (fun _ => 0) 1) 1 :=
  (isBasedSpinMonodromy_iff_forall isBandFamily_verticalBand_planeCircleTurn
    isBandFrameLoop_circleFrameLoop).2 fun g hg => by
      rw [spinStructure_circleFrameLoop σ hg]
      rfl

/-- The lifted figure-eight curve with its vertical framing, a knot whose projection to the plane
has one double point, has monodromy `0` with respect to every spin structure of the thickened
plane. -/
theorem isBasedSpinMonodromy_eight (σ : SpinStructureB orientation p₀) :
    IsBasedSpinMonodromy σ (verticalBand eightCurve FigureEight.height (1 / 2)) 0 :=
  (isBasedSpinMonodromy_iff_forall isBandFamily_eightBand isBandFrameLoop_eightFrameLoop).2
    fun g hg => by
      rw [spinStructure_eightFrameLoop σ hg]
      rfl

end ThickenedPlane

end Skein
