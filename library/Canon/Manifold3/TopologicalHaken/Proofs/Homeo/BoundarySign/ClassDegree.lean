/-
The sign of a homeomorphism is its degree on the components of the boundary.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.BoundarySign.PieceSurface
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.BoundarySign.SignClasses
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ClosedFibred.Codes
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.PieceSpace.Basic
import Canon.Manifold3.Fibration.Proofs.BoundarySurface

/-!
# The sign is the degree

When every component of the boundary has degree `e`, a homeomorphism has the sign `e`.  The
converse holds at each component that has a non-trivial homomorphism to the integers, as every
component of the boundary of a piece has, being a closed orientable surface that is no sphere.

## Main results

* `LowDimensionalTopology.BoundarySign.hasSign_of_forall_degree`, `degree_eq_of_hasSign`.
* `LowDimensionalTopology.IsPiece.exists_hom_int_classSpace`.
* `LowDimensionalTopology.hasSign_iff_forall_degree`.
-/

open AlgebraicTopology Set Topology
open LowDimensionalTopology.ListedGroup LowDimensionalTopology.BoundarySign
open Manifold3 (tetrahedraSpace)
open NormalSurfaces (tetraList)
open scoped Manifold ContDiff

noncomputable section

namespace LowDimensionalTopology

namespace BoundarySign

variable {x y : PieceInput} (hS : IsSignedSurface x.1.1 (tetraList x.1) x.2.1 (sideList x.1))
  (hS' : IsSignedSurface y.1.1 (tetraList y.1) y.2.1 (sideList y.1))
  (h : x.space ≃ₜ y.space) (g : tetrahedraSpace x.sides ≃ₜ tetrahedraSpace y.sides)
  (hg : ∀ (p : tetrahedraSpace x.sides) (q : x.space),
    (q : Fin (x.1.1 + 1) → ℝ) = (p : Fin (x.1.1 + 1) → ℝ) →
      (h q : Fin (y.1.1 + 1) → ℝ) = g p) {e : Bool}

include hg

/-- **Degree `e` on every component gives the sign `e`.** -/
theorem hasSign_of_forall_degree
    (hd : ∀ (v v' : ℕ), SameMember x.sides v v → SameMember y.sides v' v' →
      ∀ k : classSpace x.1.1 (sideList x.1) v ≃ₜ classSpace y.1.1 (sideList y.1) v',
        (∀ p, classInclusion y.1.1 (sideList y.1) v' (k p) =
          g (classInclusion x.1.1 (sideList x.1) v p)) →
        HomologousRel ∅ (singularChainPush 2 (k : C(classSpace x.1.1 (sideList x.1) v,
          classSpace y.1.1 (sideList y.1) v')) (classChain hS v))
          (signOf e • classChain hS' v')) :
    HasSign x y h e := by
  refine (hasSign_iff_forall_class hS hS' h g hg e).2 fun v v' hv hv' k hk x₀ q q' c c' => ?_
  obtain ⟨d, -, -, hloc, hpair⟩ := exists_degree_cupPairing hS hv hS' hv' k
  rw [hloc x₀ (signOf e) (HomologousRel.mono (empty_subset _) (hd v v' hv hv' k hk))]
  exact hpair x₀ q q' c c'

/-- **The sign is the degree** at a component with a non-trivial homomorphism to the integers. -/
theorem degree_eq_of_hasSign (hs : HasSign x y h e) {v v' : ℕ} (hv : SameMember x.sides v v)
    (hv' : SameMember y.sides v' v')
    (k : classSpace x.1.1 (sideList x.1) v ≃ₜ classSpace y.1.1 (sideList y.1) v')
    (hk : ∀ p, classInclusion y.1.1 (sideList y.1) v' (k p) =
      g (classInclusion x.1.1 (sideList x.1) v p))
    {x₀ : classSpace x.1.1 (sideList x.1) v}
    (hne : ∃ c : FundamentalGroup (classSpace y.1.1 (sideList y.1) v') (k x₀) →*
      Multiplicative ℤ, c ≠ 1) :
    HomologousRel ∅ (singularChainPush 2 (k : C(classSpace x.1.1 (sideList x.1) v,
      classSpace y.1.1 (sideList y.1) v')) (classChain hS v))
      (signOf e • classChain hS' v') := by
  obtain ⟨d, -, hrel, -, hpair⟩ := exists_degree_cupPairing hS hv hS' hv' k
  obtain ⟨hpc, -⟩ := exists_isOrientation_classChain hS hv
  obtain ⟨hpc', -⟩ := exists_isOrientation_classChain hS' hv'
  let q : ∀ a, Path x₀ a := fun a => PathConnectedSpace.somePath x₀ a
  let q' : ∀ a, Path (k x₀) a := fun a => PathConnectedSpace.somePath (k x₀) a
  obtain ⟨c, hc⟩ := hne
  obtain ⟨c', hc'⟩ := exists_cupPairing_classLabel_ne_zero q' hS' hv' hc
  have h1 := (hasSign_iff_forall_class hS hS' h g hg e).1 hs v v' hv hv' k hk x₀ q q' c c'
  rw [hpair x₀ q q' c c'] at h1
  rwa [← mul_right_cancel₀ hc' h1]

end BoundarySign

variable {x y : PieceInput}

/-- **A component of the boundary of a piece has a non-trivial homomorphism to the integers.** -/
theorem IsPiece.exists_hom_int_classSpace (hx : IsPiece x) {v : ℕ}
    (hv : SameMember x.sides v v) (p : classSpace x.1.1 (sideList x.1) v) :
    ∃ c : FundamentalGroup (classSpace x.1.1 (sideList x.1) v) p →* Multiplicative ℤ, c ≠ 1 := by
  have := hx.compactSpace
  have hor := hx.isOrientableManifold
  have := hor.1.t2Space
  obtain ⟨cs, _⟩ := Manifold3.exists_smoothStructure_halfSpace hx.isTopologicalManifold
  let := cs
  have : CompactSpace (Canon.manifoldBoundary 3 x.space) :=
    isCompact_iff_compactSpace.1 Canon.isClosed_manifoldBoundary.isCompact
  obtain ⟨hB, hBb⟩ := hor.manifoldBoundary_two
  have := hB.1.locallyPathConnectedSpace
  have := hB.1.t2Space
  let b : Canon.manifoldBoundary 3 x.space := hx.boundaryEquiv.symm (labelVertex hv)
  let L : Set (Canon.manifoldBoundary 3 x.space) := connectedComponent b
  have : CompactSpace L := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace L := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hL : Canon.manifoldInterior 2 L = univ :=
    Canon.manifoldBoundary_eq_empty_iff.1 (eq_empty_of_forall_notMem fun z hz => hBb.le
      ((Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding
        isOpen_connectedComponent.isOpenEmbedding_subtypeVal z).2 hz))
  have hmem : ∀ a, a ∈ L ↔
      (a.1 : Fin (x.1.1 + 1) → ℝ) ∈ classSpace x.1.1 (sideList x.1) v := fun a => by
    rw [show L = pathComponent b from (pathComponent_eq_connectedComponent b).symm,
      show (a.1 : Fin (x.1.1 + 1) → ℝ) = hx.boundaryEquiv a from rfl,
      mem_classSpace_iff hx.isSignedSurface hv]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' := (h : Joined b a).map hx.boundaryEquiv.continuous
      rwa [hx.boundaryEquiv.apply_symm_apply] at h'
    · have h' := h.map hx.boundaryEquiv.symm.continuous
      rwa [hx.boundaryEquiv.symm_apply_apply] at h'
  let φ : L ≃ₜ classSpace x.1.1 (sideList x.1) v :=
    { toFun := fun a => ⟨_, (hmem a).1 a.2⟩
      invFun := fun q => ⟨hx.boundaryEquiv.symm (classInclusion x.1.1 (sideList x.1) v q),
        (hmem _).2 q.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := (hx.boundaryEquiv.symm.continuous.comp
        (classInclusion x.1.1 (sideList x.1) v).continuous).subtype_mk _ }
  obtain ⟨f, hf⟩ := ClosedFibred.exists_surjective_surface
    (hB.of_isOpenEmbedding isOpen_connectedComponent.isOpenEmbedding_subtypeVal) hL
    (hx.isEmpty_sphere b) (φ.symm p)
  obtain ⟨a, ha⟩ := hf (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)))
  let c : FundamentalGroup (classSpace x.1.1 (sideList x.1) v) p →* Multiplicative ℤ :=
    (AddMonoidHom.toMultiplicative (AddMonoidHom.fst ℤ ℤ)).comp
      (f.comp (FundamentalGroup.map (φ.symm : C(classSpace x.1.1 (sideList x.1) v, L)) p))
  refine ⟨c, fun hc => ?_⟩
  obtain ⟨a', rfl⟩ := (FundamentalGroup.map_homeomorph_bijective φ.symm p).2 a
  have h1 := DFunLike.congr_fun hc a'
  simp only [c, MonoidHom.comp_apply] at h1
  rw [ha] at h1
  exact absurd (congrArg Multiplicative.toAdd h1) one_ne_zero

/-- **A homeomorphism of pieces has sign `e` exactly when every component has degree `e`.** -/
theorem hasSign_iff_forall_degree (hx : IsPiece x) (hy : IsPiece y) (h : x.space ≃ₜ y.space)
    (e : Bool) :
    HasSign x y h e ↔ ∀ (v v' : ℕ), SameMember x.sides v v → SameMember y.sides v' v' →
      ∀ k : classSpace x.1.1 (sideList x.1) v ≃ₜ classSpace y.1.1 (sideList y.1) v',
        (∀ p, classInclusion y.1.1 (sideList y.1) v' (k p) =
          hx.sideMap hy h (classInclusion x.1.1 (sideList x.1) v p)) →
        HomologousRel ∅ (singularChainPush 2 (k : C(classSpace x.1.1 (sideList x.1) v,
          classSpace y.1.1 (sideList y.1) v')) (classChain hx.isSignedSurface v))
          (signOf e • classChain hy.isSignedSurface v') := by
  refine ⟨fun hs v v' hv hv' k hk => ?_,
    hasSign_of_forall_degree hx.isSignedSurface hy.isSignedSurface h (hx.sideMap hy h)
      (hx.coe_sideMap hy h)⟩
  have hvL : SameMember (x.1.1, classList x.1.1 (sideList x.1) v) v v :=
    sameMember_classList hv ⟨[v], isWalk_singleton.2 ⟨rfl, rfl, hv⟩⟩
  exact degree_eq_of_hasSign hx.isSignedSurface hy.isSignedSurface h (hx.sideMap hy h)
    (hx.coe_sideMap hy h) hs hv hv' k hk (x₀ := labelVertex hvL)
    (hy.exists_hom_int_classSpace hv' _)

end LowDimensionalTopology
