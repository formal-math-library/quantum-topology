/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.GraphHQFT.Unique.FramedSeam
import Canon.Lemmas.Supplements.GraphHQFT.Unique.GluedDiffeomorph

/-!
# Composites of the same coloured cobordisms match on both parts

Two coloured cobordisms are composed of the same two.  A diffeomorphism of their manifolds carries
both parts of the one to those of the other, up to isotopies of these parts that keep the framed
arcs and may be kept off a given closed set.

## Main definitions

* `Supplements.GraphHQFT.KeepsGraph`: isotopies that keep the framed arcs of a ribbon graph.

## Main results

* `Supplements.GraphHQFT.exists_partsMatch`: the diffeomorphism.
-/

open Set Topology Filter Function Manifold StableMappingClass HQFT CategoryTheory
open MonoidalCategory TensorCat ShortProofs.SurgeryHQFT FurtherTheory.GraphHQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

/-- The homotopy `T` begins at the identity and consists of injective maps that fix the points of
`A` and keep the arcs of the ribbon graph `Γ` with their framing. -/
structure KeepsGraph {V : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph V) (A : Set V.W)
    (T : C(unitInterval × V.W, V.W)) : Prop where
  zero : ∀ w, T (0, w) = w
  injective : ∀ t, Injective fun w => T (t, w)
  fixed : ∀ t, ∀ w ∈ A, T (t, w) = w
  carries : ∀ t w, CarriesAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (framing Γ) (framing Γ) (fun w => T (t, w)) w
  mdifferentiable : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) fun w => T (1, w)

/-- **Collars of a face that run along the arcs** are matched by an isotopy that keeps the graph. -/
theorem exists_keepsGraph {V : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph V} {N : Type}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N] [IsManifold (𝓡 2) ∞ N]
    [T2Space N] [CompactSpace N] {ι : N → V.W} {c c' : EuclideanHalfSpace 1 × N → V.W}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c ∧ Injective c ∧
      (∀ y, c (halfLineMk 0, y) = ι y) ∧
      ∀ p, CarriesAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) (levelwise (endFraming ι Γ)) (framing Γ) c p)
    (hc' : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c' ∧ Injective c' ∧
      (∀ y, c' (halfLineMk 0, y) = ι y) ∧
      ∀ p, CarriesAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) (levelwise (endFraming ι Γ)) (framing Γ) c' p)
    {A : Set V.W} (hA : IsClosed A) (hι : ∀ y, ι y ∉ A) :
    ∃ (Φ : V.W ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V.W) (ε : ℝ) (T : C(unitInterval × V.W, V.W)), 0 < ε ∧
      (∀ p : EuclideanHalfSpace 1 × N, halfLineCoord p.1 < ε → Φ (c p) = c' p) ∧
      V.orientation.IsPreserving V.orientation Φ ∧ (∀ w, T (1, w) = Φ w) ∧
      KeepsGraph Γ (A ∪ range ι) T := by
  obtain ⟨hc, hi, h0, hV⟩ := hc
  obtain ⟨hc', hi', h0', hV'⟩ := hc'
  obtain ⟨Φ, ε, T, hε, hΦ, ho, hT0, hT1, hTi, hTf, ⟨L, -, -, hLA, hL⟩, hTV⟩ :=
    exists_collar_change hc hi hc' hi' (fun y => (h0 y).trans (h0' y).symm) hV hV' hA
      fun y => (h0' y).symm ▸ hι y
  obtain ⟨oP, hoP, -⟩ := Orientation.existsUnique_preserves V.orientation.toOrientation
    (hc'.contMDiff.of_le (by simp)) fun p =>
      ((hc' p).mfderivToContinuousLinearEquiv (by simp)).bijective
  refine ⟨Φ, ε, T, hε, hΦ, (ManifoldOrientation.isPreserving_iff_preservesAt _ _).2 (ho _ _ hoP),
    hT1, hT0, hTi, ?_, hTV, (funext hT1 : (fun w => T (1, w)) = Φ) ▸ Φ.mdifferentiable (by simp)⟩
  rintro t w (hw | ⟨y, rfl⟩)
  · exact hL t w fun h => disjoint_left.1 hLA h hw
  · exact h0' y ▸ hTf t y

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {L M N : ColouredSurface S φ} {P : ColouredCobordism L M} {R : ColouredCobordism M N}
  {Q Q' : ColouredCobordism L N}

/-- **The parts of two composites** of the same coloured cobordisms are matched by a diffeomorphism,
up to isotopies of the parts that keep their graphs. -/
theorem exists_partsMatch (K : P.Composite R Q) (K' : P.Composite R Q') {A₀ : Set P.space.W}
    {A₁ : Set R.space.W} (hA₀ : IsClosed A₀) (hA₁ : IsClosed A₁) (h₀ : ∀ y, P.space.incl₁ y ∉ A₀)
    (h₁ : ∀ y, R.space.incl₀ y ∉ A₁) :
    ∃ (Ψ : Q.space.W ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ Q'.space.W)
      (T₀ : C(unitInterval × P.space.W, P.space.W)) (T₁ : C(unitInterval × R.space.W, R.space.W)),
      Q.space.orientation.IsPreserving Q'.space.orientation Ψ ∧
      KeepsGraph P.graph (A₀ ∪ range P.space.incl₁) T₀ ∧
      KeepsGraph R.graph (A₁ ∪ range R.space.incl₀) T₁ ∧
      (∀ w, Ψ (K.j₀ w) = K'.j₀ (T₀ (1, w))) ∧ ∀ w, Ψ (K.j₁ w) = K'.j₁ (T₁ (1, w)) := by
  obtain ⟨c₀, c₁, hc₀, hc₁, hs⟩ := exists_framedSeam K
  obtain ⟨c₀', c₁', hc₀', hc₁', hs'⟩ := exists_framedSeam K'
  obtain ⟨Φ₀, ε₀, T₀, hε₀, hΦ₀, ho₀, hT₀, hk₀⟩ := exists_keepsGraph hc₀ hc₀' hA₀ h₀
  obtain ⟨Φ₁, ε₁, T₁, hε₁, hΦ₁, ho₁, hT₁, hk₁⟩ := exists_keepsGraph hc₁ hc₁' hA₁ fun y => h₁ _
  obtain ⟨Ψ, ho, hΨ₀, hΨ₁⟩ := exists_diffeomorph_glued K.toManifoldGluing K'.toManifoldGluing
    hc₀.2.2.1 hc₁.2.2.1 hs hs' hε₀ hε₁ hΦ₀ hΦ₁
    (fun y => (hT₀ _).symm.trans (hk₀.fixed 1 _ (.inr ⟨y, rfl⟩)))
    (fun y => (hT₁ _).symm.trans (hk₁.fixed 1 _ (.inr ⟨y, rfl⟩))) ho₀ ho₁
  refine ⟨Ψ, T₀, T₁, ho, hk₀, ?_, fun w => (hΨ₀ w).trans (congrArg K'.j₀ (hT₀ w).symm),
    fun w => (hΨ₁ w).trans (congrArg K'.j₁ (hT₁ w).symm)⟩
  have hr : range (fun y => R.space.incl₀
      ((P.target.toDiffeomorph.symm.trans R.source.toDiffeomorph) y)) = range R.space.incl₀ :=
    (P.target.toDiffeomorph.symm.trans R.source.toDiffeomorph).surjective.range_comp R.space.incl₀
  exact hr ▸ hk₁

end Supplements.GraphHQFT
