/-
Tests for spin structures.
-/
import Canon.Manifold.SpinStructure
import Canon.Manifold.Orientation.Euclidean
import Canon.Lemmas.Manifold.SpinHalfPlane
import Canon.Lemmas.Manifold.SpinTransport
import Canon.Lemmas.Manifold.SpinReverse
import Canon.Lemmas.Manifold.CircleSpinCount
import Canon.Lemmas.Manifold.CircleFrameProj
import Canon.Lemmas.Manifold.FrameBundleLift
import Canon.Lemmas.Manifold.SpinTorsor
import Canon.Lemmas.Manifold.FrameBundleConnected
import Canon.Lemmas.FundamentalGroup.HomClass
import Canon.Lemmas.FurtherNotions.Agreement.SpinComponents
import Canon.Lemmas.FurtherNotions.Agreement.SpinProjectivePlane
import Canon.Manifold.Models.SphereFramesThree
import Canon.Manifold.Models.ClosedBallSpin

/-!
# Tests for spin structures

Spin structures are defined on connected manifolds; every test below is on a connected manifold.

* the rotation loops of the base frame are represented in the fundamental group, and a spin
  structure is `-1` on them, hence `1` on a product of two of them;
* in dimension at least two the trivial homomorphism is not a spin structure, in particular
  on Euclidean space `ℝ³`;
* in dimension at most one every homomorphism is a spin structure, in particular on the line;
* the circle has exactly two spin structures, told apart by their value on the loop of unit
  tangent vectors;
* the plane `ℝ²` and the closed half-plane have a spin structure, for every orientation and base
  frame: the parity of the winding number of the first vector of a loop of frames;
* the three-sphere has exactly one spin structure, at every base frame: the fundamental group
  of its frame bundle has two elements, and the spin structures are the homomorphisms to
  `{1, -1}` other than the trivial one;
* two spin structures agree on the classes of rotation loops;
* the twist by classes in `H¹(M; ℤ/2)` is an action by involutions, and it is free and
  transitive on every connected manifold: two spin structures agree on the kernel of the
  projection of the frame bundle on fundamental groups, and differ by the twist by exactly one
  class; so a manifold with a spin structure has as many spin structures as classes in
  `H¹(M; ℤ/2)`, a manifold with a perfect or trivial fundamental group has at most one, and
  the plane has exactly one;
* the base frame is harmless: a path of frames carries the spin structures at its origin
  bijectively to those at its end, the bijection does not depend on the path, and any two
  frames of a connected manifold are joined by a path of frames;
* a spin structure for the opposite orientation gives one for the orientation, by negating one
  vector of the frames, so that having a spin structure does not depend on the orientation;
* the spin structures correspond one to one to the principal `Spin(n)`-bundles `P` with an
  isomorphism of `P ×_{Spin(n)} ℝⁿ` with the tangent bundle, up to isomorphism and homotopy; over a
  manifold with several components these are families of a spin structure on each component;
* the complex projective plane has no spin structure.
-/

namespace Manifold

namespace SpinStructureB

open scoped Manifold ContDiff
open Module

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Orientation I M} {p₀ : OrientedFrameBundle o}

/-- Every rotation loop of the base frame is represented by an element of the fundamental group
of the frame bundle at the base frame. -/
theorem exists_representsLoop_rotationLoop (p₀ : OrientedFrameBundle o)
    (i j : Fin (finrank ℝ E)) (h : i ≠ j) :
    ∃ g : FundamentalGroup (OrientedFrameBundle o) p₀,
      FundamentalGroup.RepresentsLoop g (OrientedFrameBundle.rotationLoop p₀ i j h) := by
  have h1 : OrientedFrameBundle.rotationLoop p₀ i j h 1 = p₀ :=
    OrientedFrameBundle.rotationLoop_one p₀ i j h
  let q : Path p₀ (OrientedFrameBundle.rotationLoop p₀ i j h 1) := (Path.refl p₀).cast rfl h1
  exact ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop _))), q,
    by rw [MulEquiv.apply_symm_apply]⟩

/-- A spin structure takes the value `-1` on every element representing a rotation loop. -/
theorem apply_eq_neg_one [ConnectedSpace M] (σ : SpinStructureB o p₀) {p : OrientedFrameBundle o}
    {i j : Fin (finrank ℝ E)} {h : i ≠ j} {g : FundamentalGroup (OrientedFrameBundle o) p₀}
    (hg : FundamentalGroup.RepresentsLoop g (OrientedFrameBundle.rotationLoop p i j h)) :
    σ.1 g = -1 :=
  σ.2 p i j h g hg

/-- A spin structure takes the value `1` on the product of two elements representing rotation
loops: it is a class modulo `2`. -/
theorem apply_mul_eq_one [ConnectedSpace M] (σ : SpinStructureB o p₀) {p p' : OrientedFrameBundle o}
    {i j i' j' : Fin (finrank ℝ E)} {h : i ≠ j} {h' : i' ≠ j'}
    {g g' : FundamentalGroup (OrientedFrameBundle o) p₀}
    (hg : FundamentalGroup.RepresentsLoop g (OrientedFrameBundle.rotationLoop p i j h))
    (hg' : FundamentalGroup.RepresentsLoop g' (OrientedFrameBundle.rotationLoop p' i' j' h')) :
    σ.1 (g * g') = 1 := by
  rw [map_mul, apply_eq_neg_one σ hg, apply_eq_neg_one σ hg']
  decide

/-- In dimension at least two, where there are two distinct indices, the trivial homomorphism
is not a spin structure. -/
theorem ne_one [ConnectedSpace M] (σ : SpinStructureB o p₀) (i j : Fin (finrank ℝ E))
    (h : i ≠ j) : σ.1 ≠ 1 := by
  obtain ⟨g, hg⟩ := exists_representsLoop_rotationLoop p₀ i j h
  intro h1
  have h2 := apply_eq_neg_one σ hg
  rw [h1, MonoidHom.one_apply] at h2
  exact absurd h2 (by decide)

/-- In dimension at least two, if the fundamental group of the frame bundle has two elements,
there is at most one spin structure: an element representing a rotation loop is the element
other than `1`, and a spin structure takes the value `-1` on it. -/
theorem subsingleton_of_natCard_eq_two [ConnectedSpace M] (i j : Fin (finrank ℝ E)) (h : i ≠ j)
    (hc : Nat.card (FundamentalGroup (OrientedFrameBundle o) p₀) = 2) :
    Subsingleton (SpinStructureB o p₀) := by
  obtain ⟨g₀, hg₀⟩ := exists_representsLoop_rotationLoop p₀ i j h
  obtain ⟨g₁, -, hg₁⟩ :=
    (Nat.card_eq_two_iff' (1 : FundamentalGroup (OrientedFrameBundle o) p₀)).1 hc
  refine ⟨fun σ τ => Subtype.ext (MonoidHom.ext fun g => ?_)⟩
  have hne : g₀ ≠ 1 := by
    intro h1
    have h2 := apply_eq_neg_one σ hg₀
    rw [h1, map_one] at h2
    exact absurd h2 (by decide)
  by_cases hg : g = 1
  · rw [hg, map_one, map_one]
  · rw [(hg₁ g hg).trans (hg₁ g₀ hne).symm, apply_eq_neg_one σ hg₀, apply_eq_neg_one τ hg₀]

/-- Two spin structures take the same value on every element representing a rotation loop, so
their pointwise product is trivial there. -/
theorem mul_apply_eq_one [ConnectedSpace M] (σ τ : SpinStructureB o p₀) {p : OrientedFrameBundle o}
    {i j : Fin (finrank ℝ E)} {h : i ≠ j} {g : FundamentalGroup (OrientedFrameBundle o) p₀}
    (hg : FundamentalGroup.RepresentsLoop g (OrientedFrameBundle.rotationLoop p i j h)) :
    σ.1 g * τ.1 g = 1 := by
  rw [apply_eq_neg_one σ hg, apply_eq_neg_one τ hg]
  decide

/-- In dimension at most one there are no rotation loops, and every homomorphism from the
fundamental group of the frame bundle to `{1, -1}` is a spin structure. -/
theorem exists_eq_of_finrank_le_one [ConnectedSpace M] (hE : finrank ℝ E ≤ 1)
    (ξ : FundamentalGroup (OrientedFrameBundle o) p₀ →* ℤˣ) :
    ∃ σ : SpinStructureB o p₀, σ.1 = ξ :=
  ⟨⟨ξ, fun p i j h => absurd (Fin.ext (by have := i.2; have := j.2; omega)) h⟩, rfl⟩

/-- The value of a twisted spin structure. -/
theorem twist_apply [ConnectedSpace M] (α : FundamentalGroup M (OrientedFrameBundle.proj p₀) →* ℤˣ)
    (σ : SpinStructureB o p₀) (g : FundamentalGroup (OrientedFrameBundle o) p₀) :
    (twist α σ).1 g = σ.1 g * α (FundamentalGroup.map OrientedFrameBundle.proj p₀ g) := rfl

/-- The trivial class acts trivially on spin structures. -/
theorem twist_one [ConnectedSpace M] (σ : SpinStructureB o p₀) : twist 1 σ = σ := by
  apply Subtype.ext
  ext g
  rw [twist_apply, MonoidHom.one_apply, mul_one]

/-- Twisting by a product is twisting twice. -/
theorem twist_mul [ConnectedSpace M] (α β : FundamentalGroup M (OrientedFrameBundle.proj p₀) →* ℤˣ)
    (σ : SpinStructureB o p₀) : twist (α * β) σ = twist α (twist β σ) := by
  apply Subtype.ext
  ext g
  rw [twist_apply, twist_apply, twist_apply, MonoidHom.mul_apply, mul_assoc,
    mul_comm (α _) (β _)]

/-- Twisting twice by the same class gives the spin structure back. -/
theorem twist_twist [ConnectedSpace M] (α : FundamentalGroup M (OrientedFrameBundle.proj p₀) →* ℤˣ)
    (σ : SpinStructureB o p₀) : twist α (twist α σ) = σ := by
  apply Subtype.ext
  ext g
  rw [twist_apply, twist_apply, mul_assoc, Int.units_mul_self, mul_one]

/-- The twist action is free: two classes that twist a spin structure to the same spin structure
are equal.  The projection of the frame bundle is onto on fundamental groups. -/
theorem twist_injective [ConnectedSpace M] (σ : SpinStructureB o p₀) :
    Function.Injective fun α : FundamentalGroup M (OrientedFrameBundle.proj p₀) →* ℤˣ =>
      twist α σ := by
  intro α β hαβ
  ext h
  obtain ⟨g, rfl⟩ := OrientedFrameBundle.surjective_fundamentalGroup_map_proj p₀ h
  have h1 : σ.1 g * α (FundamentalGroup.map OrientedFrameBundle.proj p₀ g) =
      σ.1 g * β (FundamentalGroup.map OrientedFrameBundle.proj p₀ g) :=
    congrArg (fun ρ : SpinStructureB o p₀ => ρ.1 g) hαβ
  exact congrArg Units.val (mul_left_cancel h1)

/-- Two spin structures that agree on the kernel of the projection of the frame bundle on
fundamental groups differ by the twist by exactly one class: their pointwise product factors
through the projection, which is onto. -/
theorem existsUnique_twist_eq [ConnectedSpace M] {σ τ : SpinStructureB o p₀}
    (hker : ∀ g, FundamentalGroup.map OrientedFrameBundle.proj p₀ g = 1 → σ.1 g = τ.1 g) :
    ∃! α, twist α σ = τ := by
  have hπ := OrientedFrameBundle.surjective_fundamentalGroup_map_proj p₀
  have hk : (FundamentalGroup.map OrientedFrameBundle.proj p₀).ker ≤ (σ.1 * τ.1).ker := by
    intro g hg
    rw [MonoidHom.mem_ker] at hg ⊢
    rw [MonoidHom.mul_apply, hker g hg, Int.units_mul_self]
  refine ⟨(FundamentalGroup.map OrientedFrameBundle.proj p₀).liftOfSurjective hπ ⟨σ.1 * τ.1, hk⟩,
    ?_, fun β hβ => twist_injective σ (hβ.trans ?_)⟩
  · apply Subtype.ext
    ext g
    rw [twist_apply, MonoidHom.liftOfRightInverse_comp_apply, MonoidHom.mul_apply, ← mul_assoc,
      Int.units_mul_self, one_mul]
  · symm
    apply Subtype.ext
    ext g
    rw [twist_apply, MonoidHom.liftOfRightInverse_comp_apply, MonoidHom.mul_apply, ← mul_assoc,
      Int.units_mul_self, one_mul]

/-- Two spin structures take the same value on every class of loops of frames whose projection
to the manifold is the trivial class: such a class is the class of a loop of frames over one
point, a product of classes of rotation loops and their inverses. -/
theorem apply_eq_of_proj_eq_one [ConnectedSpace M] (σ τ : SpinStructureB o p₀)
    {g : FundamentalGroup (OrientedFrameBundle o) p₀}
    (hg : FundamentalGroup.map OrientedFrameBundle.proj p₀ g = 1) : σ.1 g = τ.1 g :=
  apply_eq_of_map_proj_eq_one σ τ hg

/-- Property. The spin structures of a connected oriented manifold at a base frame, if there are
any, form a torsor under `H¹(M; ℤ/2)`: for two spin structures `σ`, `τ`, exactly one class `α`
twists `σ` to `τ`. -/
theorem existsUnique_twist [ConnectedSpace M] (σ τ : SpinStructureB o p₀) :
    ∃! α, twist α σ = τ :=
  existsUnique_twist_eq fun _ hg => apply_eq_of_map_proj_eq_one σ τ hg

/-- Value. A connected oriented manifold with a spin structure has as many spin structures as
there are classes in `H¹(M; ℤ/2)`, that is, homomorphisms from its fundamental group to
`{1, -1}`. -/
theorem natCard_eq_natCard_hom [ConnectedSpace M] (σ : SpinStructureB o p₀) :
    Nat.card (SpinStructureB o p₀) =
      Nat.card (FundamentalGroup M (OrientedFrameBundle.proj p₀) →* ℤˣ) :=
  (Nat.card_congr (Equiv.ofBijective (fun α => twist α σ)
    ⟨twist_injective σ, fun τ => (existsUnique_twist σ τ).exists⟩)).symm

/-- A connected oriented manifold with trivial fundamental group has at most one spin
structure. -/
theorem subsingleton_of_subsingleton_fundamentalGroup [ConnectedSpace M]
    [Subsingleton (FundamentalGroup M (OrientedFrameBundle.proj p₀))] :
    Subsingleton (SpinStructureB o p₀) := by
  refine ⟨fun σ τ => ?_⟩
  obtain ⟨α, hα, -⟩ := existsUnique_twist σ τ
  have h1 : α = 1 := MonoidHom.ext fun h => by rw [Subsingleton.elim h 1, map_one, map_one]
  rw [← hα, h1, twist_one]

/-- A connected oriented manifold whose fundamental group is perfect, that is, equal to its
commutator subgroup, has at most one spin structure: every homomorphism from a perfect group to
`{1, -1}` is trivial.  Homology spheres are such manifolds. -/
theorem subsingleton_of_commutator_eq_top [ConnectedSpace M]
    (h : commutator (FundamentalGroup M (OrientedFrameBundle.proj p₀)) = ⊤) :
    Subsingleton (SpinStructureB o p₀) := by
  have : Subsingleton (Abelianization (FundamentalGroup M (OrientedFrameBundle.proj p₀))) := by
    unfold Abelianization
    rw [h]
    exact QuotientGroup.subsingleton_quotient_top
  exact subsingleton_of_subsingleton_abelianization

/-- Choice of the base frame. The value of a spin structure moved from the base frame `p₀` to the
base frame `p₁` along a path `γ` of frames, on the class of a loop `ℓ` at `p₁`, is the value of
the spin structure on the class of the loop `γ · ℓ · γ⁻¹` at `p₀`. -/
theorem transport_apply_eq [ConnectedSpace M] {p₁ : OrientedFrameBundle o} (γ : Path p₀ p₁)
    (σ : SpinStructureB o p₀) (g : FundamentalGroup (OrientedFrameBundle o) p₁) :
    (transport γ σ).1 g = σ.1 (FundamentalGroup.fundamentalGroupMulEquivOfPath γ.symm g) :=
  rfl

/-- Choice of the base frame. The change of base frame of a spin structure does not depend on
the path of frames along which the base frame is moved. -/
theorem transport_eq_of_paths [ConnectedSpace M] {p₁ : OrientedFrameBundle o} (γ γ' : Path p₀ p₁)
    (σ : SpinStructureB o p₀) : transport γ σ = transport γ' σ :=
  transport_eq γ γ' σ

/-- Choice of the base frame. Two frames joined by a path of frames carry the same spin
structures: the change of base frame along the path is a bijection. -/
theorem transport_bijective [ConnectedSpace M] {p₁ : OrientedFrameBundle o} (γ : Path p₀ p₁) :
    Function.Bijective (transport (o := o) γ) :=
  bijective_transport γ

/-- Choice of the base frame. On a connected manifold any two frames are joined by a path of
frames, so the spin structures at any two base frames correspond bijectively. -/
theorem nonempty_equiv_of_frames [ConnectedSpace M] (p₀ p₁ : OrientedFrameBundle o) :
    Nonempty (SpinStructureB o p₀ ≃ SpinStructureB o p₁) := by
  obtain ⟨γ⟩ := OrientedFrameBundle.joined p₀ p₁
  exact ⟨Equiv.ofBijective (transport γ) (bijective_transport γ)⟩

/-- The opposite orientation. A spin structure `σ` for the orientation `-o` gives a spin
structure for `o`, whose value on the class of a loop of frames is the value of `σ` on the class
of the loop of frames with `k`-th vector negated; these are positively oriented frames for
`-o`. -/
theorem reverse_apply_negVec [ConnectedSpace M] (k : Fin (finrank ℝ E))
    (σ : SpinStructureB (-o) (OrientedFrameBundle.negVec k p₀))
    (g : FundamentalGroup (OrientedFrameBundle o) p₀) :
    (reverse k σ).1 g = σ.1 (FundamentalGroup.map (OrientedFrameBundle.negVec k) p₀ g) :=
  rfl

/-- The opposite orientation. Having a spin structure does not depend on the orientation: there
is a spin structure for `-o`, at the frame obtained from `p₀` by negating its `k`-th vector,
exactly when there is one for `o` at `p₀`. -/
theorem nonempty_opposite_iff [ConnectedSpace M] (k : Fin (finrank ℝ E))
    (p₀ : OrientedFrameBundle o) :
    Nonempty (SpinStructureB (-o) (OrientedFrameBundle.negVec k p₀)) ↔
      Nonempty (SpinStructureB o p₀) :=
  nonempty_neg_iff k p₀

end General

/-- On Euclidean space `ℝ³` no spin structure is the trivial homomorphism. -/
theorem euclidean_ne_one (p₀ : OrientedFrameBundle (Orientation.euclidean 3))
    (σ : SpinStructureB (Orientation.euclidean 3) p₀) : σ.1 ≠ 1 := by
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  refine ne_one σ ⟨0, by rw [hfin]; norm_num⟩ ⟨1, by rw [hfin]; norm_num⟩ ?_
  intro h
  exact absurd (congrArg Fin.val h) (by norm_num)

/-- On the real line, of dimension one, every homomorphism from the fundamental group of the
frame bundle to `{1, -1}` is a spin structure. -/
theorem line_exists_eq (p₀ : OrientedFrameBundle (Orientation.euclidean 1))
    (ξ : FundamentalGroup (OrientedFrameBundle (Orientation.euclidean 1)) p₀ →* ℤˣ) :
    ∃ σ : SpinStructureB (Orientation.euclidean 1) p₀, σ.1 = ξ :=
  exists_eq_of_finrank_le_one (le_of_eq finrank_euclideanSpace_fin) ξ

section Circle

attribute [local instance] connectedSpace_sphere

/-- Value. The circle has exactly two spin structures, at every base frame: the fundamental
group of its frame bundle is infinite cyclic, and in dimension one every homomorphism to
`{1, -1}` is a spin structure. -/
theorem natCard_circle_eq_two (p₀ : OrientedFrameBundle (sphereOrientation 1)) :
    Nat.card (SpinStructureB (sphereOrientation 1) p₀) = 2 :=
  natCard_circle p₀

/-- Value. A spin structure of the circle is determined by its value on the class of the loop of
positive unit tangent vectors of the circle, which generates the fundamental group of the frame
bundle. -/
theorem circle_eq_of_apply_eq
    {σ σ' : SpinStructureB (sphereOrientation 1) (circleTangentLoop 1)}
    (h : σ.1 (FundamentalGroup.circleClass circleTangentLoop) =
      σ'.1 (FundamentalGroup.circleClass circleTangentLoop)) : σ = σ' :=
  eq_of_apply_circleClass_eq h

/-- Property. On the circle the action of `H¹(S¹; ℤ/2)` on spin structures is free and
transitive: for two spin structures `σ`, `τ` at a base frame, exactly one class `α` twists `σ`
to `τ`.  The projection of the frame bundle of the circle is a homotopy equivalence. -/
theorem existsUnique_twist_circle {p₀ : OrientedFrameBundle (sphereOrientation 1)}
    (σ τ : SpinStructureB (sphereOrientation 1) p₀) : ∃! α, twist α σ = τ := by
  have hb := bijective_map_proj_circle p₀
  refine existsUnique_twist_eq fun g hg => ?_
  have h1 : g = 1 := hb.1 (hg.trans (map_one _).symm)
  rw [h1, map_one, map_one]

end Circle

section SphereThree

attribute [local instance] connectedSpace_sphere

/-- Value. The three-sphere, with its standard orientation, has exactly one spin structure, at
every base frame.  There is one, induced by a spin structure of the closed unit ball of `ℝ⁴`;
and the fundamental group of the frame bundle of the three-sphere has two elements, so that a
homomorphism to `{1, -1}` with value `-1` on the class of a rotation loop is determined. -/
theorem natCard_sphere_three (p₀ : OrientedFrameBundle (sphereOrientation 3)) :
    Nat.card (SpinStructureB (sphereOrientation 3) p₀) = 1 := by
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨τ⟩ := ClosedBall.nonempty_spinStructure_four (ClosedBall.boundaryFrame 3 p₀)
  have hs : Subsingleton (SpinStructureB (sphereOrientation 3) p₀) :=
    subsingleton_of_natCard_eq_two ⟨0, by rw [hfin]; norm_num⟩ ⟨1, by rw [hfin]; norm_num⟩
      (fun h => absurd (congrArg Fin.val h) (by norm_num))
      (ClosedBall.natCard_fundamentalGroup_frameBundle_sphere_three p₀)
  exact Nat.card_eq_one_iff_unique.2 ⟨hs, ⟨ClosedBall.boundarySpin τ⟩⟩

/-- Value. On the three-sphere a homomorphism from the fundamental group of the frame bundle to
`{1, -1}` is a spin structure exactly when it is not the trivial one: the spin structure of the
three-sphere is the nontrivial homomorphism of a group with two elements. -/
theorem exists_eq_sphere_three_iff {p₀ : OrientedFrameBundle (sphereOrientation 3)}
    (ξ : FundamentalGroup (OrientedFrameBundle (sphereOrientation 3)) p₀ →* ℤˣ) :
    (∃ σ : SpinStructureB (sphereOrientation 3) p₀, σ.1 = ξ) ↔ ξ ≠ 1 := by
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  refine ⟨?_, fun hξ => ?_⟩
  · rintro ⟨σ, rfl⟩
    exact ne_one σ ⟨0, by rw [hfin]; norm_num⟩ ⟨1, by rw [hfin]; norm_num⟩
      (fun h => absurd (congrArg Fin.val h) (by norm_num))
  obtain ⟨τ⟩ := ClosedBall.nonempty_spinStructure_four (ClosedBall.boundaryFrame 3 p₀)
  obtain ⟨g₁, -, hg₁⟩ := (Nat.card_eq_two_iff'
    (1 : FundamentalGroup (OrientedFrameBundle (sphereOrientation 3)) p₀)).1
    (ClosedBall.natCard_fundamentalGroup_frameBundle_sphere_three p₀)
  have key : ∀ η : FundamentalGroup (OrientedFrameBundle (sphereOrientation 3)) p₀ →* ℤˣ,
      η ≠ 1 → η g₁ = -1 := by
    intro η hη
    by_contra h1
    refine hη (MonoidHom.ext fun g => ?_)
    by_cases hg : g = 1
    · rw [hg, map_one, map_one]
    · rw [hg₁ g hg, MonoidHom.one_apply]
      exact (Int.units_eq_one_or (η g₁)).resolve_right h1
  have hτ : (ClosedBall.boundarySpin τ).1 ≠ 1 :=
    ne_one (ClosedBall.boundarySpin τ) ⟨0, by rw [hfin]; norm_num⟩ ⟨1, by rw [hfin]; norm_num⟩
      (fun h => absurd (congrArg Fin.val h) (by norm_num))
  have hξτ : ξ = (ClosedBall.boundarySpin τ).1 := by
    refine MonoidHom.ext fun g => ?_
    by_cases hg : g = 1
    · rw [hg, map_one, map_one]
    · rw [hg₁ g hg, key ξ hξ, key _ hτ]
  exact ⟨ClosedBall.boundarySpin τ, hξτ.symm⟩

end SphereThree

/-- Example in dimension two.  The plane `ℝ²` has a spin structure, for every orientation and
every base frame: the homomorphism that sends a loop of frames to `-1` to the power of the winding
number of the direction of its first vector. -/
theorem nonempty_plane (o : Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)))
    (p₀ : OrientedFrameBundle o) : Nonempty (SpinStructureB o p₀) :=
  ⟨OrientedFrameBundle.planeSpin o p₀⟩

/-- Value.  The plane `ℝ²` has exactly one spin structure, for every orientation and every base
frame: it is simply connected, so `H¹(ℝ²; ℤ/2)` is trivial. -/
theorem natCard_plane (o : Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)))
    (p₀ : OrientedFrameBundle o) : Nat.card (SpinStructureB o p₀) = 1 :=
  Nat.card_eq_one_iff_unique.2
    ⟨subsingleton_of_subsingleton_fundamentalGroup, ⟨OrientedFrameBundle.planeSpin o p₀⟩⟩

/-- Example with boundary.  The closed half-plane has a spin structure, for every orientation
and every base frame. -/
theorem nonempty_halfPlane (o : Orientation (𝓡∂ 2) (EuclideanHalfSpace 2))
    (p₀ : OrientedFrameBundle o) : Nonempty (SpinStructureB o p₀) :=
  ⟨OrientedFrameBundle.planeSpin o p₀⟩

section PrincipalBundles

open InnerProductSpace FurtherNotions SpinSurface

attribute [local instance] spinVectorAction

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {o : Orientation I M}

/-- **Agreement with principal `Spin(n)`-bundles.**  The spin structures of a connected oriented
manifold correspond one to one to the principal `Spin(n)`-bundles `P` with an isomorphism `Φ` of
`P ×_{Spin(n)} ℝⁿ` with the tangent bundle that gives the orientation, up to isomorphism and
homotopy.  A spin structure is `1` on a loop of frames exactly when the loop can be deformed to the
frames `Φ [p, eᵢ]` for a loop of points `p` of `P`. -/
theorem exists_equiv_vectorBundleSpinStructure [ConnectedSpace M] (p₀ : OrientedFrameBundle o) :
    ∃ F : SpinStructureB o p₀ ≃ Quot (fun σ σ' : {σ : VectorBundleSpinStructure.{max u v} E
        (TangentSpace I : M → Type _) // σ.Induces o.toFun} => σ.1.Equivalent σ'.1),
      ∀ s σ, F s = Quot.mk _ σ ↔ ∀ (ℓ : C(Circle, OrientedFrameBundle o))
        (g : FundamentalGroup (OrientedFrameBundle o) p₀), FundamentalGroup.RepresentsLoop g ℓ →
          (s.1 g = 1 ↔ ∃ (p : C(Circle, σ.1.principal.E)) (ℓ' : C(Circle, OrientedFrameBundle o)),
            ℓ'.Homotopic ℓ ∧ ∀ z, (ℓ' z).1 = (σ.1.principal.proj (p z),
              fun i => σ.1.toBundle (.mk _ (p z, EuclideanSpace.single i 1)))) := by
  obtain ⟨F, hF⟩ := VectorBundleSpinStructure.exists_equiv_spinStructureB.{u, v, w, 0} p₀
  refine ⟨F, fun s σ => (hF s σ).trans (forall_congr' fun ℓ => forall_congr' fun g =>
    imp_congr_right fun _ => iff_congr Iff.rfl (exists_congr fun p =>
      ⟨fun h => ⟨_, h, fun _ => rfl⟩, fun ⟨ℓ', h, hℓ⟩ => ?_⟩))⟩
  have h' : ℓ' = (σ.1.toReduction σ.2).toFrame.comp p :=
    ContinuousMap.ext fun z => Subtype.ext (hℓ z)
  exact h' ▸ h

/-- Manifolds with several components.  The principal `Spin(n)`-bundles `P` over an oriented
manifold, with an isomorphism of `P ×_{Spin(n)} ℝⁿ` with the tangent bundle that gives the
orientation, up to isomorphism and homotopy, correspond one to one to the families of a spin
structure on each connected component `U i`. -/
theorem exists_equiv_pi_components {ι : Type v} {U : ι → TopologicalSpace.Opens M}
    [∀ i, ConnectedSpace (U i)] (hU : ∀ x, ∃! i, x ∈ U i)
    (p₀ : ∀ i, OrientedFrameBundle (o.restrictOpens (U i))) :
    ∃ F : (∀ i, SpinStructureB (o.restrictOpens (U i)) (p₀ i)) ≃
        Quot (fun σ σ' : {σ : VectorBundleSpinStructure.{max u v} E
          (TangentSpace I : M → Type _) // σ.Induces o.toFun} => σ.1.Equivalent σ'.1),
      ∀ s σ, F s = Quot.mk _ σ ↔ ∀ i (ℓ : C(Circle, OrientedFrameBundle (o.restrictOpens (U i))))
        (g : FundamentalGroup (OrientedFrameBundle (o.restrictOpens (U i))) (p₀ i)),
          FundamentalGroup.RepresentsLoop g ℓ →
            ((s i).1 g = 1 ↔ ∃ (p : C(Circle, σ.1.principal.E))
              (ℓ' : C(Circle, OrientedFrameBundle o)), ℓ'.Homotopic ((openFrames o (U i)).comp ℓ) ∧
                ∀ z, (ℓ' z).1 = (σ.1.principal.proj (p z),
                  fun i => σ.1.toBundle (.mk _ (p z, EuclideanSpace.single i 1)))) := by
  obtain ⟨F, hF⟩ := VectorBundleSpinStructure.exists_equiv_pi_spinStructureB.{u, v, w, 0} hU p₀
  refine ⟨F, fun s σ => (hF s σ).trans (forall_congr' fun i => forall_congr' fun ℓ =>
    forall_congr' fun g => imp_congr_right fun _ => iff_congr Iff.rfl (exists_congr fun p =>
      ⟨fun h => ⟨_, h, fun _ => rfl⟩, fun ⟨ℓ', h, hℓ⟩ => ?_⟩))⟩
  have h' : ℓ' = (σ.1.toReduction σ.2).toFrame.comp p :=
    ContinuousMap.ext fun z => Subtype.ext (hℓ z)
  exact h' ▸ h

end PrincipalBundles

section ProjectivePlane

attribute [local instance] FurtherNotions.ProjectivePlaneSpin.connectedSpace

/-- Non-example. **The complex projective plane has no spin structure**, for any orientation: a
rotation loop of its frames, run three times, can be contracted. -/
theorem isEmpty_projectivePlane (o : Orientation (𝓡 4) Kirby.ProjectivePlane)
    (p₀ : OrientedFrameBundle o) : IsEmpty (SpinStructureB o p₀) :=
  FurtherNotions.ProjectivePlaneSpin.isEmpty_spinStructureB o p₀

end ProjectivePlane

end SpinStructureB

end Manifold
