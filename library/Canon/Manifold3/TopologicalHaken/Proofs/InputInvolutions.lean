/-
Involutions in the fundamental group of a closed input and of an irreducible side.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Assembly
import Canon.Manifold3.TopologicalHaken.Proofs.CoverTest.ListTriangulation
import Canon.Manifold3.TopologicalHaken.Proofs.Klein
import Canon.Manifold3.TopologicalHaken.Proofs.Orientable
import Canon.Manifold3.TopologicalHaken.Proofs.TorsionFree.Involution
import Canon.Manifold3.TopologicalHaken.Proofs.WitnessTree
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.InfiniteSurfaceGroup

/-!
# Involutions of a closed input

In the fundamental group of a closed input a character that is odd on an involution has a kernel
without involutions: an infinite group has no involution at all, and a finite one is that of a
triangulated closed manifold.

## Main results

* `NormalSurfaces.Haken.IsHakenInput.eq_one_of_hom_eq_one`.
* `NormalSurfaces.Haken.IsHakenInput.eq_one_of_mul_self`: none in a Haken input.
-/

open Set Topology Manifold3

namespace NormalSurfaces.Haken

/-- **The kernel of a character odd on an involution has no involution.** -/
theorem IsHakenInput.eq_one_of_hom_eq_one {d : ℕ × List (List ℕ)}
    {g : TetrahedralGluing (Fin (tetraList d).length)} (hin : IsHakenInput g)
    (hd : IsTriangulatedClosedManifold d) (hg : g.numberList = listedGluing d) {x : g.space}
    (χ : FundamentalGroup g.space x →* Multiplicative (ZMod 2)) {a k : FundamentalGroup g.space x}
    (ha : a * a = 1) (hχa : χ a ≠ 1) (hk : k * k = 1) (hχk : χ k = 1) : k = 1 := by
  have := hin.connected
  obtain ⟨hM, hc, hb⟩ := TopManifold.isClosedManifold_iff_isTopologicalManifold.1 hin.closed
  have := hc
  cases finite_or_infinite (FundamentalGroup g.space x) with
  | inl hfin =>
    obtain ⟨g', hg', ⟨e⟩⟩ := exists_gluing_of_isTriangulatedClosedManifold hd
    obtain rfl : g = g' := numberList_injective (hg.trans hg'.symm)
    let T := listTriangulation d
    exact NormalSurfaces.Haken.eq_one_of_hom_eq_one
      ⟨T.numVertices, T.complex, T.homeo.trans e.symm⟩ hM.toOther
      (by rw [← hM.boundary_eq_other]; exact hb) χ ha hχa hk hχk
  | inr hinf =>
    obtain ⟨o⟩ := hin.orientable
    exact eq_one_of_mul_self (isOrientableManifold_of_orientation hM o)
      (hin.irreducible.toOther hM) hk

/-- An irreducible compact orientable manifold whose boundary has no sphere and is not empty has
no involution in its fundamental group. -/
theorem eq_one_of_mul_self_of_boundary {X : Type} [TopologicalSpace X] [CompactSpace X]
    [ConnectedSpace X] (hor : Canon.IsOrientableManifold 3 X) (hirr : Canon.IsIrreducible X)
    (hb : (Canon.manifoldBoundary 3 X).Nonempty)
    (hsphere : ∀ x ∈ Canon.manifoldBoundary 3 X,
      IsEmpty (connectedComponentIn (Canon.manifoldBoundary 3 X) x ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {x : X} {g : FundamentalGroup X x} (hg : g * g = 1) : g = 1 :=
  have := infinite_fundamentalGroup_of_boundary hor hb hsphere x
  eq_one_of_mul_self hor hirr hg

/-- The fundamental group of a Haken input is infinite, as that of a witness surface is. -/
theorem IsHakenInput.infinite_fundamentalGroup {n : ℕ} {g : TetrahedralGluing (Fin n)}
    (hin : IsHakenInput g) (hH : IsPi1Haken g.space) (x : g.space) :
    Infinite (FundamentalGroup g.space x) := by
  obtain ⟨hc, hcon, hM, ⟨o⟩, -, S, hS, hp, h2, hsph, hinj, -⟩ := hH
  have := hc
  have := hcon
  have := hM.t2Space
  have := hM.toOther.locallyPathConnectedSpace
  have : PathConnectedSpace g.space := pathConnectedSpace_iff_connectedSpace.2 hcon
  have hb := (TopManifold.isClosedManifold_iff_isTopologicalManifold.1 hin.closed).2.2
  have hSc : IsCompact S := hp.2.1.isCompact
  obtain ⟨b, hbe, h0, hn⟩ := (Manifold3.isTwoSided_iff_of_isCompact hSc).1 h2
  obtain ⟨c, hc', hc0⟩ := Manifold3.exists_isOpenEmbedding_real_of_bicollarNhd hSc hbe h0 hn
  let C : Canon.TwoSidedCut g.space := ⟨S, c, hSc, hc', hc0⟩
  have : ConnectedSpace C.surface := isConnected_iff_connectedSpace.1 hS
  have hSi : Canon.manifoldInterior 2 C.surface = univ :=
    Canon.manifoldBoundary_eq_empty_iff.1 (image_eq_empty.1
      ((hp.isProperlyEmbeddedSurface h2 hM).boundary_eq.trans
        (by rw [← hM.boundary_eq_other, hb, inter_empty])))
  let s : C.surface := Classical.arbitrary _
  have := C.infinite_fundamentalGroup (isOrientableManifold_of_orientation hM o) hSi
    ⟨fun e => hsph ⟨e⟩⟩ s
  have hinf : Infinite (FundamentalGroup g.space s.1) := Infinite.of_injective _ (hinj s)
  exact Infinite.of_injective _ (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected
    (s.1) x).injective

/-- **The fundamental group of a Haken input has no involution.** -/
theorem IsHakenInput.eq_one_of_mul_self {n : ℕ} {g : TetrahedralGluing (Fin n)}
    (hin : IsHakenInput g) (hH : IsPi1Haken g.space) {x : g.space}
    {k : FundamentalGroup g.space x} (hk : k * k = 1) : k = 1 := by
  have := hin.infinite_fundamentalGroup hH x
  obtain ⟨hc, hcon, hM, ⟨o⟩, hirr, -⟩ := hH
  have := hc
  have := hcon
  exact NormalSurfaces.Haken.eq_one_of_mul_self (isOrientableManifold_of_orientation hM o)
    (hirr.toOther hM) hk

end NormalSurfaces.Haken
