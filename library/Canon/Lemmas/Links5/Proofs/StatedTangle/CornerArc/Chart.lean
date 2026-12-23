/-
Charts at a marked boundary point as charts at a boundary puncture.
-/
import Canon.Bridge.Proofs.Export.Skein.ReturningArc.EdgeOrder
import Canon.Lemmas.Links5.Proofs.MullerBasis.Punctured
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Skein.TwoPunctures
import Canon.Other.Proofs.Lemmas.Skein.Reduced.CornerArc

/-!
# Charts at a marked boundary point as charts at a boundary puncture

## Main result

* `Links5.exists_puncturedChart`: a half plane chart at a marked boundary point, without its centre,
  is a chart at a boundary puncture.
-/

noncomputable section

open Set Skein
open Canon.Skein (IsCornerChart)
open scoped Manifold ContDiff Topology

namespace Links5

variable {S : Canon.MarkedSurface} {p : S.carrier} {φ : EuclideanHalfSpace 2 → S.carrier}

/-- A half plane chart at a marked boundary point sends the origin to this point. -/
theorem cornerChart_zero (hφ : IsCornerChart S p φ) : φ 0 = p := by
  rw [← hφ.origin]
  refine congrArg φ (Subtype.ext ?_)
  ext i
  fin_cases i
  exacts [(max_self 0).symm, rfl]

/-- A half plane chart at a marked boundary point is an oriented half disc. -/
theorem isOrientedHalfDisc_cornerChart (hφ : IsCornerChart S p φ) :
    IsOrientedHalfDisc (Manifold.Orientation.ofOther S.orientation) φ :=
  Export.isOrientedHalfDisc_of_isPositiveHalfPlaneChart
    ((Manifold.Orientation.toOther_ofOther S.orientation).symm ▸ hφ.chart)

/-- A map of the half plane that is a chart at a boundary puncture away from the origin, as a map to
the open set of the surface where its values lie. -/
theorem exists_opensChart {K : Type*} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 2) K]
    [IsManifold (𝓡∂ 2) ∞ K] {o : Manifold.Orientation (𝓡∂ 2) K} {U : TopologicalSpace.Opens K}
    {o' : Manifold.Orientation (𝓡∂ 2) U} (ho : o'.Preserves o Subtype.val)
    {g : EuclideanHalfSpace 2 → K} (hU : ∀ x ≠ 0, g x ∈ U)
    (h₁ : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ g {0}ᶜ)
    (h₂ : ∀ x ≠ 0, halfPlaneOrientation.PreservesAt o g x)
    (h₃ : Topology.IsEmbedding ((standardHalfDisc \ {0}).domRestrict g))
    (h₃' : IsClosed (Subtype.val ⁻¹' (g '' (standardHalfDisc \ {0})) : Set U))
    (h₄ : ∀ x ≠ 0, (g x ∈ (𝓡∂ 2).boundary K ↔ x.1 0 = 0)) :
    ∃ χ : EuclideanHalfSpace 2 → U, (∀ x ≠ 0, (χ x : K) = g x) ∧
      ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ χ {0}ᶜ ∧
      (∀ x ≠ 0, halfPlaneOrientation.PreservesAt o' χ x) ∧
      Topology.IsClosedEmbedding ((standardHalfDisc \ {0}).domRestrict χ) ∧
      ∀ x ≠ 0, (χ x ∈ (𝓡∂ 2).boundary U ↔ x.1 0 = 0) := by
  classical
  have h1 : halfPlanePt 1 0 ≠ 0 := fun h => one_ne_zero ((max_eq_left zero_le_one).symm.trans
    (congrArg (fun x : EuclideanHalfSpace 2 => x.1 0) h))
  let χ : EuclideanHalfSpace 2 → U := fun x =>
    if h : x = 0 then ⟨_, hU _ h1⟩ else ⟨g x, hU x h⟩
  have hχ : ∀ x ≠ 0, (χ x : K) = g x := fun x hx => congrArg Subtype.val (dif_neg hx)
  have hs : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ χ {0}ᶜ := fun x hx =>
    Manifold.contMDiffWithinAt_opens_iff.2 ((h₁.congr hχ) x hx)
  have e : Subtype.val ∘ (standardHalfDisc \ {0}).domRestrict χ =
      (standardHalfDisc \ {0}).domRestrict g := funext fun x => hχ x x.2.2
  refine ⟨χ, hχ, hs, fun x hx => ?_, ⟨.of_comp (hs.continuousOn.mono fun x hx => hx.2).domRestrict
    continuous_subtype_val (e ▸ h₃), ?_⟩, fun x hx => ?_⟩
  · have hn := isOpen_compl_zero.mem_nhds hx
    exact (ho (χ x)).of_comp_left ((h₂ x hx).congr_of_eventuallyEq
      (Filter.eventually_of_mem hn fun y hy => (hχ y hy).symm))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      (((hs x hx).contMDiffAt hn).mdifferentiableAt (by simp))
  · rwa [← Subtype.val_injective.preimage_image (range _), ← range_comp, e, range_domRestrict]
  · rw [← h₄ x hx, ← hχ x hx]
    exact ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val

/-- **Charts at boundary punctures.**  A half plane chart at a marked boundary point that holds no
other marked point gives a chart of the punctured surface: away from the origin it is smooth and
keeps the orientation and the boundary, and the half disc without its centre is embedded as a closed
set. -/
theorem exists_puncturedChart (hφ : IsCornerChart S p φ) :
    ∃ χ : EuclideanHalfSpace 2 → S.punctured, (∀ x ≠ 0, (χ x : S.carrier) = φ x) ∧
      ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ χ {0}ᶜ ∧
      (∀ x ≠ 0, halfPlaneOrientation.PreservesAt (puncturedOrientation S) χ x) ∧
      Topology.IsClosedEmbedding ((standardHalfDisc \ {0}).domRestrict χ) ∧
      ∀ x ≠ 0, (χ x ∈ (𝓡∂ 2).boundary S.punctured ↔ x.1 0 = 0) := by
  have hO := isOrientedHalfDisc_cornerChart hφ
  have hmem : ∀ x, φ x ∈ S.punctured ↔ x ≠ 0 := fun x => ⟨fun hx e => hx (by
    rw [e, cornerChart_zero hφ]
    exact hφ.mem), fun hx hm => hx (hφ.chart.1.injective
      ((hφ.isolated x hm).trans (cornerChart_zero hφ).symm))⟩
  refine exists_opensChart (preserves_subtypeVal S) (fun x hx => (hmem x).2 hx)
    hφ.chart.2.1.contMDiffOn (fun x _ => hO.2.1 x) (hφ.chart.1.isEmbedding.comp .subtypeVal) ?_
    fun x _ => hO.2.2.2 x
  have e : (Subtype.val ⁻¹' (φ '' (standardHalfDisc \ {0})) : Set S.punctured) =
      Subtype.val ⁻¹' (φ '' standardHalfDisc) :=
    Set.ext fun y => ⟨fun ⟨x, hx, e⟩ => ⟨x, hx.1, e⟩, fun ⟨x, hx, e⟩ =>
      ⟨x, ⟨hx, (hmem x).1 (e ▸ y.2)⟩, e⟩⟩
  rw [e]
  exact (TwoPunctures.isCompact_standardHalfDisc.image
    hφ.chart.1.continuous).isClosed.preimage continuous_subtype_val

end Links5
