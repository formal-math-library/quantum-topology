import Canon.Lemmas.Links3.Manifold3.PuncturedHalfSpace
import Canon.Lemmas.Links3.Proofs.UniversalPairing.DiscCut
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Published3.Manifold3.DiscCut

/-!
# Manifolds bounded by a surface, cut along a disc

The proofs cut a 3-manifold bounded by a surface along a properly embedded disc, and the surface
along the edge of the disc.  On the manifold this is the official cut along the disc.

## Main results

* `Published3.Links.CutAlongDisc.isDiscCut_iff`: the manifold is cut along the disc in the official
  sense, the surface along the edge of the disc, and the maps and the orientations are compatible.
-/

open Set Function Topology UniversalPairing BordismB
open scoped Manifold ContDiff

namespace Published3.Links.CutAlongDisc

/-- Polar coordinates of the half-space are continuous outside the origin. -/
theorem continuousAt_halfPolar (b : Bool) {x : EuclideanHalfSpace 3} (hx : x ≠ 0) :
    ContinuousAt (halfPolar b) x := by
  have h (m : Fin 3) : Continuous fun x : EuclideanHalfSpace 3 => x.1 m :=
    (EuclideanSpace.proj (𝕜 := ℝ) m).continuous.comp continuous_subtype_val
  have h1 : Continuous fun x : EuclideanHalfSpace 3 => ‖x.1‖ :=
    continuous_norm.comp continuous_subtype_val
  have h2 : Continuous fun x : EuclideanHalfSpace 3 => lastTwo x.1 :=
    Complex.equivRealProdCLM.symm.continuous.comp ((h 1).prodMk (h 2))
  refine ContinuousAt.prodMk (IsInducing.subtypeVal.continuousAt_iff.2 ?_)
    (continuous_const.mul h1).continuousAt
  exact ((h1.add (h 0)).continuousAt.inv₀ (norm_add_pos hx).ne').smul h2.continuousAt

/-- The two ends of the cut in the official polar coordinates. -/
theorem bandEnds_halfPolar {P : Type} (d : Disc × ℝ → P) :
    bandEnds halfPolar d = Sum.elim (fun x => d (Manifold3.direction x, ‖x.1‖))
      fun x => d (Manifold3.direction x, -‖x.1‖) := by
  have h : ∀ b x, (halfPolar b x).1 = Manifold3.direction x := fun b x =>
    Subtype.ext (HalfSpace.coe_halfPolar_fst b x)
  refine funext (Sum.rec (fun x => congrArg d ?_) fun x => congrArg d ?_)
  · exact Prod.ext (h true x) (one_mul _)
  · exact Prod.ext (h false x) (neg_one_mul _)

/-- The middle disc. -/
theorem image_middle {P : Type} (d : Disc × ℝ → P) :
    d '' {q | q.2 = 0} = range fun z => d (z, 0) := by
  ext y
  constructor
  · rintro ⟨⟨z, t⟩, rfl : t = 0, rfl⟩
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨(z, 0), rfl, rfl⟩

variable {S S' : ClosedOrientedManifold 2} {A : SigmaManifold S} {A' : SigmaManifold S'}
  {k : Circle × ℝ → S.carrier} {d : Disc × ℝ → A.carrier}
  {i : EuclideanSpace ℝ (Fin 2) ⊕ EuclideanSpace ℝ (Fin 2) → S'.carrier}
  {e : S.carrier → S'.carrier} {j : EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3 → A'.carrier}
  {f : A.carrier → A'.carrier}

/-- **Cutting along a disc.**  A manifold bounded by a surface is cut along a disc in the sense of
the proofs exactly if it is in the official sense, if also the surface is cut along the edge of the
disc and capped, and if the maps and the orientations are compatible. -/
theorem isDiscCut_iff : IsDiscCut A A' k d i e j f ↔
    Manifold3.IsCutAlongDisc d f j ∧ IsBand k ∧
      (∀ u t, d (rimPoint u, t) = A.boundaryMap (k (u, t))) ∧
      IsCapped (𝓡 2) (k '' {q | q.2 = 0}) (centres 0) (bandEnds planePolar k) i e ∧
      (∀ b v, A'.boundaryMap (i (onSide b v)) = j (onSide b (floor v))) ∧
      (∀ p ∉ k '' {q | q.2 = 0}, f (A.boundaryMap p) = A'.boundaryMap (e p)) ∧
      ∀ x ∉ d '' {q | q.2 = 0}, A.orientation.PreservesAt A'.orientation f x := by
  have hb : range A.boundaryMap = (𝓡∂ 3).boundary A.carrier := A.isBoundary_boundaryMap.2.2.1
  have hg : IsGluedIn (𝓡∂ 3) (𝓡∂ 3) (𝓡∂ 3) (range fun z => d (z, 0)) {.inl 0, .inr 0}
      (Sum.elim (fun x => d (Manifold3.direction x, ‖x.1‖))
        fun x => d (Manifold3.direction x, -‖x.1‖)) f j ↔ IsClosed (d '' {q | q.2 = 0}) ∧
      IsCapped (𝓡∂ 3) (d '' {q | q.2 = 0}) (centres 0) (bandEnds halfPolar d) j f := by
    rw [← bandEnds_halfPolar, ← image_middle]
    exact isGluedIn_iff_isCapped
  constructor
  · intro h
    exact ⟨⟨hb ▸ (isThickDisc_iff_isProductNeighbourhood.1 h.isThickDisc).1,
      hg.2 ⟨h.isThickDisc.isClosed_middle, h.isCapped⟩⟩, h.isBand, h.isThickDisc.apply_rimPoint,
      h.isCapped_boundary, h.boundaryMap_onSide, h.apply_boundaryMap, h.preservesAt⟩
  · rintro ⟨h, hk, hr, hc, hi, he, ho⟩
    have hcap := (hg.1 h.isGluedIn).2
    refine ⟨hk, isThickDisc_iff_isProductNeighbourhood.2 ⟨hb ▸ h.isProductNeighbourhood, hr,
      fun b x hx => ?_⟩, hc, hcap, hi, he, ho⟩
    have hz : onSide b x ∉ centres 0 := fun hz => hx (onSide_mem_centres_iff.1 hz)
    refine IsLocalDiffeomorphAt.of_comp_left (q := f) (I₃ := 𝓡∂ 3)
      (h.isProductNeighbourhood.isOpenEmbedding.continuous.continuousAt.comp
        (continuousAt_halfPolar b hx)) ?_ ?_
    · have h1 := hcap.isLocalDiffeomorphAt _ (hcap.notMem _ hz)
      rwa [bandEnds_onSide] at h1
    · have h1 : IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ (j ∘ onSide b) x := by
        cases b
        · exact isLocalDiffeomorphAt_comp_inr_iff.2 (hcap.isLocalDiffeomorph _)
        · exact isLocalDiffeomorphAt_comp_inl_iff.2 (hcap.isLocalDiffeomorph _)
      have : T2Space (EuclideanHalfSpace 3) :=
        inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h1 ?_
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      have h2 := hcap.apply_eq (onSide b y) fun hz => hy (onSide_mem_centres_iff.1 hz)
      rw [bandEnds_onSide] at h2
      exact h2.symm

end Published3.Links.CutAlongDisc
