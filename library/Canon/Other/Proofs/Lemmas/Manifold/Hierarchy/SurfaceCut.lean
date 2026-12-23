import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSideTopology
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CutSide
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Surface

/-!
# The side cut along the surface of a map to the circle

A map to the circle without lift on the edge of a connected compact side gives a bounded surface
in the side and a map with the same values on the edge. The rounded cut along the surface is
a compact side in the open side, in which spheres bound balls and on which the new map has a lift.

## Main results

* `Canon.Chartwise.IsCompactSide.exists_surfaceCut`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}

/-- A map to the circle without lift on the edge cuts a connected compact side along a bounded
surface of the side, read as a manifold with boundary, to a side in the open side on which a map
with the same values on the edge has a lift, and which is the part of the manifold where the cut
function is at least one half. -/
theorem IsCompactSide.exists_surfaceCut (hh : IsCompactSide h) (hconn : IsConnected {x | 0 ≤ h x})
    (hb : SpheresBoundBalls {x | 0 < h x}) {g : N → Circle} (hg : ContinuousOn g {x | 0 ≤ h x})
    (hno : ¬ ∃ θ : N → ℝ,
      ContinuousOn θ {x | h x = 0} ∧ ∀ x, h x = 0 → Circle.exp (θ x) = g x) :
    ∃ (g' : N → Circle) (_ : ContinuousOn g' {x | 0 ≤ h x}) (_ : EqOn g' g {x | h x = 0})
      (_ : ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ h x})
      (_ : IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ h x})
      (_ : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : {x // 0 ≤ h x} → N))
      (_ : manifoldBoundary 3 {x // 0 ≤ h x} = {x : {x // 0 ≤ h x} | h x = 0})
      (_ : ∀ r : N → {x // 0 ≤ h x}, (∀ x : {x // 0 ≤ h x}, r x = x) →
        ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r {x | 0 ≤ h x})
      (S : Set {x // 0 ≤ h x}) (D : CutFrame S) (h' : N → ℝ),
      IsSmoothTwoSidedSurface S ∧ IsPi1Injective S ∧
      (∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 {x // 0 ≤ h x}).Nonempty) ∧
      IsCompactSide h' ∧ SpheresBoundBalls {x | 0 < h' x} ∧
      {x | 0 ≤ h' x} ⊆ {x | 0 < h x} ∧
      (∃ θ : N → ℝ, ContinuousOn θ {x | 0 ≤ h' x} ∧ ∀ x, 0 ≤ h' x → Circle.exp (θ x) = g' x) ∧
      {x | 0 ≤ h' x} = Subtype.val '' {x | 1 / 2 ≤ D.cutFunction x} := by
  classical
  obtain ⟨cs, hM, hval, hbd, hinv⟩ := hh.exists_sideManifold
  let M := {x // 0 ≤ h x}
  have : CompactSpace M := isCompact_iff_compactSpace.1 hh.isCompact
  have : ConnectedSpace M := isConnected_iff_connectedSpace.1 hconn
  let f : C(M, Circle) := ⟨fun x => g x.1, hg.comp_continuous continuous_subtype_val fun x => x.2⟩
  obtain ⟨S, f', hS, hinj, hSb, hf', θ, hθ, hθf⟩ := exists_boundedSurface f fun ⟨θ, hθ⟩ => by
    refine hno ⟨extend Subtype.val θ 0, ?_, fun x hx => ?_⟩
    · refine continuousOn_iff_continuous_domRestrict.2 ((θ.continuous.comp
        (continuous_inclusion (show {x | h x = 0} ⊆ {x | 0 ≤ h x} from fun x hx => hx.ge))).congr
          fun x => (Subtype.val_injective.extend_apply θ 0
            (⟨x.1, x.2.ge⟩ : M)).symm)
    · exact (congrArg Circle.exp (Subtype.val_injective.extend_apply θ 0 ⟨x, hx.ge⟩)).trans (hθ _)
  let g' : N → Circle := extend Subtype.val f' 1
  have hg'f : ∀ x : M, g' x = f' x := fun x => Subtype.val_injective.extend_apply _ _ _
  obtain ⟨D⟩ := hS.nonempty_cutFrame
  obtain ⟨h', hside, hb', hsub, hset⟩ := hh.exists_cutSide hb hval hbd hinv hS hSb D
  refine ⟨g',
    continuousOn_iff_continuous_domRestrict.2 (f'.continuous.congr fun x => (hg'f x).symm),
    fun x hx => (hg'f ⟨x, le_of_eq hx.symm⟩).trans (hf' (hbd.ge hx)), cs, hM, hval, hbd, hinv, S, D,
    h', hS, hinj, hSb, hside, hb', hsub, ?_, hset⟩
  -- the lift
  let i : C({x | 0 ≤ h' x}, M) := ⟨fun y => ⟨y, le_of_lt (show 0 < h y from hsub y.2)⟩, by fun_prop⟩
  have hi : ∀ y, i y ∉ S := fun y ht => by
    obtain ⟨x, hx, hxe⟩ := hset.subset y.2
    obtain rfl : x = i y := Subtype.ext hxe
    replace hx : 1 / 2 ≤ D.cutFunction (i y) := hx
    rw [D.cutFunction_eq_zero ht] at hx
    norm_num at hx
  refine ⟨extend Subtype.val (fun y => θ (i y)) 0, continuousOn_iff_continuous_domRestrict.2
    ((hθ.comp_continuous i.continuous hi).congr fun y =>
      (Subtype.val_injective.extend_apply (fun y => θ (i y)) 0 y).symm), fun y hy => ?_⟩
  exact
    (congrArg Circle.exp (Subtype.val_injective.extend_apply (fun y => θ (i y)) 0 ⟨y, hy⟩)).trans
    ((hθf _ (hi _)).trans (hg'f _).symm)

end Canon.Chartwise
