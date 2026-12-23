/-
Collar neighbourhoods: the identity collar of a zero section and the collar of the boundary of a
compact surface.
-/
import Canon.Manifold.CollarNeighbourhood
import Canon.Lemmas.Manifold.SurfaceCollar
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.Manifold.LeftInverse
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Examples of collar neighbourhoods

Two sources of collar neighbourhoods in the sense of `Manifold.IsCollarNeighbourhood`.

* The zero section `{0} × P` of the product `[0, ∞) × P` of the half line and a manifold `P`,
  possibly with corners, has the identity collar: the points with coordinate at most `1`.
* The boundary of a compact smooth surface with boundary has a collar neighbourhood.

## Main results

* `Manifold.zeroSection`, `Manifold.zeroSectionHomeomorph`: the zero section of `[0, ∞) × P` and
  its identification with `P`.
* `Manifold.isCollarNeighbourhood_zeroSection`: the identity collar of the zero section.
* `Manifold.exists_isCollarNeighbourhood_boundary`: the boundary of a compact smooth surface has
  a collar neighbourhood of width `1`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Manifold

section ZeroSection

variable {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  (JP : ModelWithCorners ℝ EP HP) (P : Type) [TopologicalSpace P] [ChartedSpace HP P]

/-- The zero section `{0} × P` of the product `[0, ∞) × P` of the half line and a space `P`. -/
def zeroSection : Set (EuclideanHalfSpace 1 × P) := {p | halfLineCoord p.1 = 0}

/-- The zero section `{0} × P` of `[0, ∞) × P` is homeomorphic to `P`, by the projection. -/
def zeroSectionHomeomorph : zeroSection P ≃ₜ P where
  toFun x := x.1.2
  invFun y := ⟨(halfLineMk 0, y), halfLineCoord_mk_of_nonneg le_rfl⟩
  left_inv x := by
    refine Subtype.ext (Prod.ext ?_ rfl)
    have h : halfLineCoord x.1.1 = 0 := x.2
    show halfLineMk 0 = x.1.1
    rw [← h, halfLineMk_coord]
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _

/-- **The identity collar of a zero section.**  Let `P` be a smooth manifold, possibly with
corners.  In the product `[0, ∞) × P` the zero section `{0} × P`, with the manifold structure of
`P`, has a collar neighbourhood of width `1`: the set of the points `(s, y)` with `s ≤ 1`, with
the map `(t, (0, y)) ↦ (t, y)`. -/
theorem isCollarNeighbourhood_zeroSection [IsManifold JP ∞ P] :
    letI : ChartedSpace HP (zeroSection P) := (zeroSectionHomeomorph P).chartedSpacePullback
    haveI : IsManifold JP ∞ (zeroSection P) := (zeroSectionHomeomorph P).isManifold_pullback JP ∞
    IsCollarNeighbourhood ((𝓡∂ 1).prod JP) JP (zeroSection P) 1
      {p : EuclideanHalfSpace 1 × P | halfLineCoord p.1 ≤ 1}
      (fun q : Icc (0 : ℝ) 1 × zeroSection P => (halfLineMk q.1, q.2.1.2)) := by
  let _ : ChartedSpace HP (zeroSection P) := (zeroSectionHomeomorph P).chartedSpacePullback
  have : IsManifold JP ∞ (zeroSection P) := (zeroSectionHomeomorph P).isManifold_pullback JP ∞
  have he : ContMDiff JP JP ∞ (zeroSectionHomeomorph P) :=
    (zeroSectionHomeomorph P).contMDiff_pullback JP ∞
  have he' : ContMDiff JP JP ∞ (zeroSectionHomeomorph P).symm :=
    (zeroSectionHomeomorph P).contMDiff_pullback_symm JP ∞
  refine ⟨?_, ?_, fun _ => ⟨fun p => (projIcc (0 : ℝ) 1 zero_le_one (halfLineCoord p.1),
    (zeroSectionHomeomorph P).symm p.2), ?_, ?_⟩, ?_, ?_⟩
  · exact (contMDiff_halfLineMk_comp (contMDiff_subtypeVal_Icc.comp contMDiff_fst)
      (fun q => q.1.2.1)).prodMk (he.comp contMDiff_snd)
  · ext p
    constructor
    · rintro ⟨q, rfl⟩
      show halfLineCoord (halfLineMk q.1) ≤ 1
      rw [halfLineCoord_mk_of_nonneg q.1.2.1]
      exact q.1.2.2
    · intro hp
      have hp' : halfLineCoord p.1 ≤ 1 := hp
      refine ⟨(⟨halfLineCoord p.1, halfLineCoord_nonneg _, hp'⟩,
        (zeroSectionHomeomorph P).symm p.2), ?_⟩
      exact Prod.ext (halfLineMk_coord p.1) rfl
  · refine ContMDiffOn.prodMk ?_ (he'.comp contMDiff_snd).contMDiffOn
    exact (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp
      (contMDiff_halfLineCoord.comp contMDiff_fst).contMDiffOn
      (fun p hp => ⟨halfLineCoord_nonneg _, hp⟩)
  · intro q
    refine Prod.ext ?_ ((zeroSectionHomeomorph P).symm_apply_apply q.2)
    show projIcc (0 : ℝ) 1 zero_le_one (halfLineCoord (halfLineMk q.1)) = q.1
    rw [halfLineCoord_mk_of_nonneg q.1.2.1, projIcc_val]
  · have hopen : IsOpen {p : EuclideanHalfSpace 1 × P | halfLineCoord p.1 < 1} :=
      isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
    refine Filter.mem_of_superset (hopen.mem_nhdsSet.2 fun p hp => ?_)
      fun p (hp : halfLineCoord p.1 < 1) => (le_of_lt hp : halfLineCoord p.1 ≤ 1)
    have hp' : halfLineCoord p.1 = 0 := hp
    show halfLineCoord p.1 < 1
    rw [hp']
    exact zero_lt_one
  · intro t x ht
    have hx : halfLineCoord x.1.1 = 0 := x.2
    refine Prod.ext ?_ rfl
    show halfLineMk t = x.1.1
    rw [ht, ← hx, halfLineMk_coord]

end ZeroSection

section Surface

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- **The boundary of a compact surface has a collar neighbourhood.**  Let `S` be a compact
smooth surface with boundary.  Its boundary `∂S`, a closed smooth curve with the restricted
charts, has a collar neighbourhood of width `1`: a neighbourhood `N` of `∂S` in `S` and a
diffeomorphism `φ` of `[0, 1] × ∂S` onto `N` with `φ (0, b) = b`. -/
theorem exists_isCollarNeighbourhood_boundary :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary S) :=
      BoundaryChart.boundaryChartedSpace 2 S
    haveI : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary S) := BoundaryChart.isManifold_boundary 2 S
    ∃ (N : Set S) (φ : Icc (0 : ℝ) 1 × (𝓡∂ 2).boundary S → S),
      IsCollarNeighbourhood (𝓡∂ 2) (𝓡 1) ((𝓡∂ 2).boundary S) 1 N φ := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary S) :=
    BoundaryChart.boundaryChartedSpace 2 S
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary S) := BoundaryChart.isManifold_boundary 2 S
  obtain ⟨c, hloc, hinj, hc0, -, -⟩ := exists_collar_boundary (F := S)
  have hj : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞
      (fun q : Icc (0 : ℝ) 1 × (𝓡∂ 2).boundary S => (halfLineMk q.1, q.2)) :=
    (contMDiff_halfLineMk_comp (contMDiff_subtypeVal_Icc.comp contMDiff_fst)
      (fun q => q.1.2.1)).prodMk contMDiff_snd
  obtain ⟨φ, hφ⟩ : ∃ φ : Icc (0 : ℝ) 1 × (𝓡∂ 2).boundary S → S,
      ∀ q, φ q = c (halfLineMk q.1, q.2) := ⟨fun q => c (halfLineMk q.1, q.2), fun _ => rfl⟩
  have hφc : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ φ :=
    (hloc.contMDiff.comp hj).congr hφ
  refine ⟨range φ, φ, hφc, rfl, fun hne => ?_, ?_, ?_⟩
  · -- the inverse
    have : Nonempty (EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S) := ⟨(halfLineMk 0, hne.some)⟩
    have hg : ∀ p, Function.invFun c (c p) = p := Function.leftInverse_invFun hinj
    have hinv : ContMDiffOn (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) ∞ (Function.invFun c) (range φ) := by
      rintro _ ⟨q, rfl⟩
      rw [hφ]
      exact (contMDiffAt_of_leftInverse_of_isLocalDiffeomorph hloc hg _).contMDiffWithinAt
    have h1 : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ) ∞ (fun y => halfLineCoord (Function.invFun c y).1)
        (range φ) :=
      (contMDiff_halfLineCoord.comp contMDiff_fst).comp_contMDiffOn hinv
    have hmaps : MapsTo (fun y => halfLineCoord (Function.invFun c y).1) (range φ)
        (Icc (0 : ℝ) 1) := by
      rintro _ ⟨r, rfl⟩
      show halfLineCoord (Function.invFun c (φ r)).1 ∈ Icc (0 : ℝ) 1
      rw [hφ, hg, halfLineCoord_mk_of_nonneg r.1.2.1]
      exact r.1.2
    have h2 : ContMDiffOn (𝓡∂ 2) (𝓡∂ 1) ∞
        (fun y => projIcc (0 : ℝ) 1 zero_le_one (halfLineCoord (Function.invFun c y).1))
        (range φ) :=
      (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp h1 hmaps
    refine ⟨fun y => (projIcc (0 : ℝ) 1 zero_le_one (halfLineCoord (Function.invFun c y).1),
      (Function.invFun c y).2), h2.prodMk (contMDiff_snd.comp_contMDiffOn hinv), fun q => ?_⟩
    show (projIcc (0 : ℝ) 1 zero_le_one (halfLineCoord (Function.invFun c (φ q)).1),
      (Function.invFun c (φ q)).2) = q
    rw [hφ, hg]
    refine Prod.ext ?_ rfl
    show projIcc (0 : ℝ) 1 zero_le_one (halfLineCoord (halfLineMk q.1)) = q.1
    rw [halfLineCoord_mk_of_nonneg q.1.2.1, projIcc_val]
  · -- a neighbourhood of the boundary: the image of the open collar `[0, 1) × ∂S`
    have hopen : IsOpen (c '' {p : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S |
        halfLineCoord p.1 < 1}) :=
      hloc.isOpenMap _ (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const)
    refine Filter.mem_of_superset (hopen.mem_nhdsSet.2 fun b hb => ?_) ?_
    · refine ⟨(halfLineMk 0, ⟨b, hb⟩), ?_, hc0 ⟨b, hb⟩⟩
      show halfLineCoord (halfLineMk 0) < 1
      rw [halfLineCoord_mk_of_nonneg le_rfl]
      exact zero_lt_one
    · rintro _ ⟨p, hp, rfl⟩
      have hp' : halfLineCoord p.1 < 1 := hp
      refine ⟨(⟨halfLineCoord p.1, halfLineCoord_nonneg _, hp'.le⟩, p.2), ?_⟩
      rw [hφ]
      show c (halfLineMk (halfLineCoord p.1), p.2) = c p
      rw [halfLineMk_coord]
  · intro t b ht
    rw [hφ, ht]
    exact hc0 b

end Surface

end Manifold
