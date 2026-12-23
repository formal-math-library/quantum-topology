/-
The sphere and the annulus by their Euler characteristics.
-/
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Topology.SurfaceDoubleCover
import Canon.Lemmas.Manifold.OrientationCover.Smooth
import Canon.Manifold3.Fibration.Proofs.BoundarySurface
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CappedAnnulus
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SphereClassification

/-!
# The sphere and the annulus by their Euler characteristics

A closed connected surface of Euler characteristic at least two is a sphere: orientable, it has
genus zero; otherwise its connected orientation double cover would have at least four.  So a
connected surface of Euler characteristic zero with two boundary circles is an annulus.

## Main results

* `Canon.IsTopologicalManifoldWithBoundary.nonempty_homeomorph_sphere_of_two_le`
* `Canon.IsTopologicalManifoldWithBoundary.nonempty_homeomorph_annulus_of_hasEulerChar_zero`
-/

open Set Function Topology Metric Manifold.TwistedIBundle
open scoped Manifold ContDiff

namespace Manifold.TwistedIBundle.Cover

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I 1 S]

/-- The fibres of the orientation double cover have two points. -/
theorem natCard_preimage_proj [FiniteDimensional ℝ E] (x : S) :
    Nat.card (proj ⁻¹' {x} : Set (Cover I S)) = 2 := by
  obtain ⟨ξ, rfl⟩ := surjective_proj (I := I) x
  have h : (proj ⁻¹' {proj ξ} : Set (Cover I S)) = {ξ, deck ξ} := by
    ext η
    refine ⟨eq_or_eq_deck_of_proj_eq, ?_⟩
    rintro (rfl | rfl) <;> rfl
  rw [h, Nat.card_coe_set_eq, Set.ncard_pair (deck_ne ξ).symm]

end Manifold.TwistedIBundle.Cover

namespace Canon

/-- A closed connected orientable surface has Euler characteristic at most two, and exactly two
only when simply connected. -/
theorem IsOrientableManifold.eulerChar_le_two {C : Type} [TopologicalSpace C] [CompactSpace C]
    [ConnectedSpace C] (h : IsOrientableManifold 2 C) (hint : manifoldInterior 2 C = univ) {χ : ℤ}
    (hχ : HasEulerChar C χ) : χ ≤ 2 ∧ (2 ≤ χ → SimplyConnectedSpace C) := by
  obtain ⟨g, hg, hπ⟩ := h.exists_surfaceGroup hint
  have := hχ.unique hg
  refine ⟨by omega, fun h2 => ?_⟩
  obtain rfl : g = 0 := by omega
  have := h.1.locallyPathConnectedSpace
  have : PathConnectedSpace C := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨inferInstance, fun y γ => ?_⟩
  obtain ⟨d⟩ := hπ y
  have : Subsingleton (FundamentalGroup C y) := d.toEquiv.subsingleton_congr.2 ⟨fun a b => by
    induction a using QuotientGroup.induction_on with | _ a =>
    induction b using QuotientGroup.induction_on with | _ b =>
    exact congrArg _ (Subsingleton.elim a b)⟩
  exact Path.Homotopic.Quotient.eq.1
    (Subsingleton.elim (FundamentalGroup.fromPath ⟦γ⟧) (FundamentalGroup.fromPath ⟦Path.refl y⟧))

/-- A closed connected surface of Euler characteristic at least two has characteristic two and
is simply connected. -/
theorem IsTopologicalManifoldWithBoundary.eulerChar_le_two_of_two_le {C : Type}
    [TopologicalSpace C] [CompactSpace C] [ConnectedSpace C]
    (hC : IsTopologicalManifoldWithBoundary 2 C) (hint : manifoldInterior 2 C = univ) {χ : ℤ}
    (hχ : HasEulerChar C χ) (h2 : 2 ≤ χ) : χ ≤ 2 ∧ SimplyConnectedSpace C := by
  have := hC.t2Space
  have := hC.secondCountable
  obtain ⟨cs, hcs⟩ := exists_chartedSpace_isManifold_of_surface hint
  have : IsManifold (𝓡 2) 1 C := IsManifold.of_le (n := ∞) (by simp)
  by_cases hor : Manifold.IsOrientableB (𝓡 2) C
  · have h := (Bridge.isOrientableManifold_of_isOrientableB hor).eulerChar_le_two hint hχ
    exact ⟨h.1, h.2 h2⟩
  · exfalso
    have := Cover.connectedSpace_of_not_isOrientableB hor
    have : CompactSpace (Cover (𝓡 2) C) :=
      ⟨by simpa using Cover.isCompact_preimage_proj (I := 𝓡 2) (isCompact_univ (X := C))⟩
    have : SecondCountableTopology (Cover (𝓡 2) C) :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) _
    obtain ⟨χ', h₁, h₂⟩ := exists_hasEulerChar_of_two_sheeted hC
      (Cover.isCoveringMap_proj (I := 𝓡 2) (S := C)) Cover.natCard_preimage_proj
    have hint' : manifoldInterior 2 (Cover (𝓡 2) C) = univ := by
      rw [← preimage_manifoldInterior
        (Cover.isCoveringMap_proj (I := 𝓡 2) (S := C)).isLocalHomeomorph, hint, preimage_univ]
    have := ((Bridge.isOrientableManifold_of_isOrientableB
      ⟨Cover.orientation⟩).eulerChar_le_two hint' h₂).1
    have := h₁.unique hχ
    omega

/-- **The sphere by its Euler characteristic.**  A closed connected surface of Euler
characteristic at least two is a sphere. -/
theorem IsTopologicalManifoldWithBoundary.nonempty_homeomorph_sphere_of_two_le {C : Type}
    [TopologicalSpace C] [CompactSpace C] [ConnectedSpace C]
    (hC : IsTopologicalManifoldWithBoundary 2 C) (hint : manifoldInterior 2 C = univ) {χ : ℤ}
    (hχ : HasEulerChar C χ) (h2 : 2 ≤ χ) :
    Nonempty (C ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have := hC.t2Space
  have := hC.secondCountable
  have := (hC.eulerChar_le_two_of_two_le hint hχ h2).2
  exact nonempty_homeomorph_sphere_of_simplyConnected hint

open scoped unitInterval in
/-- **The annulus by its Euler characteristic.**  A compact connected surface of Euler
characteristic zero with two boundary points on different circles is an annulus. -/
theorem IsTopologicalManifoldWithBoundary.nonempty_homeomorph_annulus_of_hasEulerChar_zero
    {K : Type} [TopologicalSpace K] [CompactSpace K] [ConnectedSpace K]
    (h : IsTopologicalManifoldWithBoundary 2 K) (hχ : HasEulerChar K 0)
    {a b : manifoldBoundary 2 K}
    (hab : ConnectedComponents.mk a ≠ ConnectedComponents.mk b) :
    Nonempty (Circle × I ≃ₜ K) := by
  classical
  have := h.t2Space
  obtain ⟨κ, _, ⟨B⟩⟩ := h.nonempty_circleBoundary
  obtain ⟨q⟩ := B.nonempty_connectedComponents_equiv
  have hne : q (ConnectedComponents.mk a) ≠ q (ConnectedComponents.mk b) := q.injective.ne hab
  have : Nonempty κ := ⟨q (ConnectedComponents.mk a)⟩
  have : ConnectedSpace B.cappedSet := B.connectedSpace_cappedSet
  have : CompactSpace B.cappedSet := isCompact_iff_compactSpace.1 B.isCompact_cappedSet
  have hint := B.manifoldInterior_cappedSet h
  have hC := isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hint
  obtain ⟨c⟩ := B.nonempty_homotopyEquiv_puncturedSet
  have hcap := B.hasEulerChar_cappedSet (hχ.of_homotopyEquiv c)
  have h1 : 2 ≤ Fintype.card κ := Fintype.one_lt_card_iff.2 ⟨_, _, hne⟩
  obtain ⟨φ⟩ := hC.nonempty_homeomorph_sphere_of_two_le hint hcap (by omega)
  have hcard := (hC.eulerChar_le_two_of_two_le hint hcap (by omega)).1
  refine B.nonempty_homeomorph_annulus h φ hne fun k => ?_
  by_contra! hk
  have := Fintype.two_lt_card_iff.2 ⟨_, _, _, hne, hk.1.symm, hk.2.symm⟩
  omega

end Canon
