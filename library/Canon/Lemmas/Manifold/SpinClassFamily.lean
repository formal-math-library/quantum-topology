/-
Spin classes at all base frames of a connected manifold.
-/
import Canon.Manifold.SpinStructure
import Canon.Lemmas.Manifold.FrameBundleConnected
import Canon.Lemmas.FundamentalGroup.FreeLoopValue

/-!
# Spin classes at all base frames

A mod 2 class of a space is given by homomorphisms from its fundamental groups at all base
points to `{1, -1}` that correspond under the changes of base point along paths.  On a
path-connected space such a family is determined by the homomorphism at one base point, and
every homomorphism at one base point extends to a family.  For the frame bundle of a connected
oriented manifold, the extension of a spin class consists of spin classes.

## Main statements

* `FundamentalGroup.exists_family_of_monoidHom`: extension of a homomorphism to a commutative
  group at one base point to a family at all base points.
* `FundamentalGroup.family_eq_of_apply_eq`: two families that agree at one base point are equal.
* `Manifold.exists_spinClass_family`: a spin class at one base frame of a connected manifold
  extends to a family of spin classes at all base frames.
-/

open scoped Manifold

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X] {A : Type*} [CommGroup A]

/-- On a path-connected space, a homomorphism `ξ` from the fundamental group at `x₀` to a
commutative group extends to homomorphisms at all base points that correspond under the changes
of base point along paths. -/
theorem exists_family_of_monoidHom [PathConnectedSpace X] {x₀ : X}
    (ξ : FundamentalGroup X x₀ →* A) :
    ∃ f : ∀ x : X, FundamentalGroup X x →* A,
      (∀ (x y : X) (γ : Path x y) (g : FundamentalGroup X x),
        f y (fundamentalGroupMulEquivOfPath γ g) = f x g) ∧ f x₀ = ξ := by
  refine ⟨fun x => ξ.comp
    (fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x x₀)).toMonoidHom,
    fun x y γ g => ?_, MonoidHom.ext fun g => ?_⟩
  · change ξ (fundamentalGroupMulEquivOfPath _ (fundamentalGroupMulEquivOfPath γ g)) =
      ξ (fundamentalGroupMulEquivOfPath _ g)
    rw [← fundamentalGroupMulEquivOfPath_trans]
    exact monoidHom_mulEquivOfPath_eq ξ _ _ g
  · change ξ (fundamentalGroupMulEquivOfPath _ g) = ξ g
    rw [monoidHom_mulEquivOfPath_eq ξ _ (Path.refl x₀) g, fundamentalGroupMulEquivOfPath_refl]

/-- On a path-connected space, two families of homomorphisms from the fundamental groups at all
base points that correspond under the changes of base point along paths are equal as soon as
they agree at one base point. -/
theorem family_eq_of_apply_eq [PathConnectedSpace X] {f f' : ∀ x : X, FundamentalGroup X x →* A}
    (hf : ∀ (x y : X) (γ : Path x y) (g : FundamentalGroup X x),
      f y (fundamentalGroupMulEquivOfPath γ g) = f x g)
    (hf' : ∀ (x y : X) (γ : Path x y) (g : FundamentalGroup X x),
      f' y (fundamentalGroupMulEquivOfPath γ g) = f' x g)
    {x₀ : X} (h : f x₀ = f' x₀) : f = f' := by
  funext x
  refine MonoidHom.ext fun g => ?_
  rw [← hf x x₀ (PathConnectedSpace.somePath x x₀) g,
    ← hf' x x₀ (PathConnectedSpace.somePath x x₀) g, h]

end FundamentalGroup

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Orientation I M}

/-- A homomorphism that corresponds to a spin class under the change of base frame along a path
is a spin class. -/
theorem IsSpinClass.of_mulEquivOfPath {p q : OrientedFrameBundle o} (γ : Path p q)
    {ξ : FundamentalGroup (OrientedFrameBundle o) p →* ℤˣ}
    {ξ' : FundamentalGroup (OrientedFrameBundle o) q →* ℤˣ}
    (h : ∀ g, ξ' (FundamentalGroup.fundamentalGroupMulEquivOfPath γ g) = ξ g)
    (hξ' : IsSpinClass ξ') : IsSpinClass ξ := fun r i j hij g hg => by
  rw [← h g]
  exact hξ' r i j hij _ ((FundamentalGroup.representsLoop_mulEquivOfPath_iff γ).2 hg)

/-- On a connected oriented manifold, a spin class `ξ` at the base frame `p₀` extends to spin
classes at all base frames that correspond under the changes of base frame along paths. -/
theorem exists_spinClass_family [ConnectedSpace M] {p₀ : OrientedFrameBundle o}
    {ξ : FundamentalGroup (OrientedFrameBundle o) p₀ →* ℤˣ} (hξ : IsSpinClass ξ) :
    ∃ f : ∀ p : OrientedFrameBundle o, FundamentalGroup (OrientedFrameBundle o) p →* ℤˣ,
      (∀ (p q : OrientedFrameBundle o) (γ : Path p q)
        (g : FundamentalGroup (OrientedFrameBundle o) p),
        f q (FundamentalGroup.fundamentalGroupMulEquivOfPath γ g) = f p g) ∧
      (∀ p, IsSpinClass (f p)) ∧ f p₀ = ξ := by
  have : PathConnectedSpace (OrientedFrameBundle o) :=
    ⟨⟨p₀⟩, fun p q => OrientedFrameBundle.joined p q⟩
  obtain ⟨f, hf, rfl⟩ := FundamentalGroup.exists_family_of_monoidHom ξ
  exact ⟨f, hf, fun p => IsSpinClass.of_mulEquivOfPath (PathConnectedSpace.somePath p p₀)
    (hf p p₀ _) hξ, rfl⟩

end Manifold
