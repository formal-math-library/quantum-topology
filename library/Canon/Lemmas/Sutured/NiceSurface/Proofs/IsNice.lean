/-
Nice decomposing surfaces in terms of their oriented boundary curves.
-/
import Canon.Lemmas.CassonGordon.ZeroSurgery.CircleClasses.Basic
import Canon.Lemmas.Links2.Homology.CurveClass
import Canon.Lemmas.Sutured.NiceSurface.Proofs.Parallel

/-!
# Nice decomposing surfaces

A decomposing surface of a balanced sutured manifold is nice when it is open and its boundary curves
in every component of `R(γ)` are parallel oriented boundary-coherent simple closed curves.

## Main definitions

* `Sutured.SuturedManifold.IsCoherentCurve`: boundary-coherent curves in a component of `R(γ)`.

## Main results

* `Sutured.DecomposingSurface.isNice_iff`
-/

open Set Function Topology TopManifold AlgebraicTopology SingularHomology
open StandardForms.Blanchfield
open scoped Manifold ContDiff

noncomputable section

namespace Sutured

open TraceClass GoodSurface Checks.CurveSides NiceSurface

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (S : DecomposingSurface γ) {v : M} {b : Circle → S.Surface}

/-- A closed curve is null homologous exactly when it induces zero in the first homology. -/
theorem NiceSurface.homologyMap_eq_zero_iff {X : Type} [TopologicalSpace X] (l : C(Circle, X)) :
    HomologicalComplex.homologyMap (singularChainMap ℤ l) 1 = 0 ↔ curveClass l = 0 := by
  have h1 : integralH1.map l integralH1.circleGenerator = curveClass l :=
    (integralH1.map_circleGenerator l).trans
      (Published2.Homology.curveClass_eq_loopClass
        (FundamentalGroup.representsLoop_circleClass l)).symm
  rw [← h1]
  constructor
  · intro h
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) integralH1.circleGenerator
  · intro h
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨k, rfl⟩ := integralH1.exists_zsmul_circleGenerator x
    have h2 : integralH1.map l (k • integralH1.circleGenerator) = 0 := by
      rw [map_zsmul, h]
      exact zsmul_zero k
    exact h2

/-- A boundary curve in a component of `R(γ)` with boundary is null homologous exactly when it cuts
off a piece that misses the boundary. -/
theorem NiceSurface.curveClass_eq_zero_iff (hv : v ∈ γ.surfaceR)
    (hA : (connectedComponentIn γ.surfaceR v ∩ γ.annuli).Nonempty) (hb : IsBoundaryLoop o S.tube b)
    {l : C(Circle, connectedComponentIn γ.surfaceR v)} (hl : ∀ z, (l z : M) = S.tube (b z, 0)) :
    curveClass l = 0 ↔ ∃ w ∈ connectedComponentIn γ.surfaceR v \ range fun z => S.tube (b z, 0),
      Disjoint (connectedComponentIn (connectedComponentIn γ.surfaceR v \
        range fun z => S.tube (b z, 0)) w) γ.annuli := by
  obtain ⟨u, hu, hub⟩ := exists_sideBand S hv hb fun z => hl z ▸ (l z).2
  have : CompactSpace (connectedComponentIn γ.surfaceR v) := compactSpace_component v
  have : PreconnectedSpace (connectedComponentIn γ.surfaceR v) :=
    Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  obtain ⟨μ⟩ := nonempty_rOrientation_component hv
  obtain ⟨a, haV, haA⟩ := hA
  have hz : ∀ z, (u (z, 0) : M) = S.tube (b z, 0) := fun z => by rw [hub, squeeze_zero]
  have hlu : l = core hu.continuous :=
    ContinuousMap.ext fun z => Subtype.ext ((hl z).trans (hz z).symm)
  rw [← homologyMap_eq_zero_iff, hlu, homologyMap_core_eq_zero_iff
    (isTopologicalManifold_component hv) ⟨⟨a, haV⟩, (mem_boundary_component_iff hv _).2 haA⟩ μ hu]
  have hoff : ∀ w : connectedComponentIn γ.surfaceR v, (∀ z, u (z, 0) ≠ w) ↔
      (w : M) ∈ connectedComponentIn γ.surfaceR v \ range fun z => S.tube (b z, 0) := fun w =>
    ⟨fun h => ⟨w.2, fun ⟨z, hzw⟩ => h z (Subtype.ext ((hz z).trans hzw))⟩,
      fun h z hzw => h.2 ⟨z, (hz z).symm.trans (congrArg Subtype.val hzw)⟩⟩
  have hdis : ∀ w : connectedComponentIn γ.surfaceR v,
      Disjoint (connectedComponentIn {y | ∀ z, u (z, 0) ≠ y} w)
        (boundary 2 (connectedComponentIn γ.surfaceR v)) ↔
      Disjoint (connectedComponentIn (connectedComponentIn γ.surfaceR v \
        range fun z => S.tube (b z, 0)) w) γ.annuli := fun w => by
    rw [disjoint_left, disjoint_left]
    constructor
    · intro h q hq hqA
      have hqV := (connectedComponentIn_subset _ _ hq).1
      exact h ((mem_piece_iff S hub w ⟨q, hqV⟩).1 hq)
        ((mem_boundary_component_iff hv ⟨q, hqV⟩).2 hqA)
    · exact fun h y hy hyb => h ((mem_piece_iff S hub w y).2 hy)
        ((mem_boundary_component_iff hv y).1 hyb)
  constructor
  · rintro ⟨w, hw, h⟩
    exact ⟨w, (hoff w).1 hw, (hdis w).1 h⟩
  · rintro ⟨w, hw, h⟩
    exact ⟨⟨w, hw.1⟩, (hoff ⟨w, hw.1⟩).2 hw, (hdis ⟨w, hw.1⟩).2 h⟩

/-- The oriented simple closed curve `l` in a component `V` of `R(γ)` is **boundary-coherent**: it
is not null homologous in `V`, or it has the orientation of the boundary of its interior, the
component of `V ∖ l` that misses the boundary of `R(γ)`. -/
def SuturedManifold.IsCoherentCurve (γ : SuturedManifold o) {v : M}
    (l : C(Circle, connectedComponentIn γ.surfaceR v)) : Prop :=
  curveClass l ≠ 0 ∨ ∃ w ∈ connectedComponentIn γ.surfaceR v \ range fun z => (l z : M),
    Disjoint (connectedComponentIn (connectedComponentIn γ.surfaceR v \
      range fun z => (l z : M)) w) γ.annuli ∧
    γ.IsOrientedAsBoundary (connectedComponentIn (connectedComponentIn γ.surfaceR v \
      range fun z => (l z : M)) w) fun z => (l z : M)

/-- **Boundary-coherent curves.**  A boundary curve of a decomposing surface in a component of
`R(γ)` with boundary is boundary-coherent for the positive normal of the surface exactly when it is
so with its orientation as a boundary curve. -/
theorem NiceSurface.isBoundaryCoherent_iff (hv : v ∈ γ.surfaceR)
    (hA : (connectedComponentIn γ.surfaceR v ∩ γ.annuli).Nonempty) (hb : IsBoundaryLoop o S.tube b)
    {l : C(Circle, connectedComponentIn γ.surfaceR v)} (hl : ∀ z, (l z : M) = S.tube (b z, 0)) :
    S.IsBoundaryCoherent (connectedComponentIn γ.surfaceR v) (range fun z => (l z : M)) ↔
      γ.IsCoherentCurve l := by
  have hbV : ∀ z, S.tube (b z, 0) ∈ connectedComponentIn γ.surfaceR v := fun z => hl z ▸ (l z).2
  rw [DecomposingSurface.IsBoundaryCoherent, SuturedManifold.IsCoherentCurve, Ne,
    curveClass_eq_zero_iff S hv hA hb hl, show (fun z => (l z : M)) = _ from funext hl]
  constructor
  · intro h
    by_contra hn
    rw [not_or, not_not] at hn
    obtain ⟨⟨w, hw, hd⟩, hn⟩ := hn
    exact hn ⟨w, hw, hd,
      (pointsInto_iff_isOrientedAsBoundary S hv hb hbV hA hw hd).1 (h hA w hw hd)⟩
  · rintro (h | ⟨w, hw, hd, h⟩) - y hy hyd
    · exact absurd ⟨y, hy, hyd⟩ h
    · refine (pointsInto_iff_isOrientedAsBoundary S hv hb hbV hA hy hyd).2 ?_
      rwa [piece_eq S hv hb hbV hA hy hw hyd hd]

/-- The closed components of the intersection of a decomposing surface with a component of `R(γ)`
are the boundary curves of the surface there. -/
theorem NiceSurface.isBoundaryCurve_iff (hv : v ∈ γ.surfaceR) (C : Set M) :
    (∃ l : C(Circle, connectedComponentIn γ.surfaceR v), IsBoundaryCurve o S.tube l ∧
        (range fun z => (l z : M)) = C) ↔
      ∃ y ∈ S.carrier ∩ connectedComponentIn γ.surfaceR v,
        connectedComponentIn (S.carrier ∩ connectedComponentIn γ.surfaceR v) y = C ∧
          Nonempty (C ≃ₜ Circle) := by
  have hc := isTube S
  constructor
  · rintro ⟨l, ⟨b, hb, hl⟩, rfl⟩
    have hbV : ∀ z, S.tube (b z, 0) ∈ connectedComponentIn γ.surfaceR v := fun z => hl z ▸ (l z).2
    obtain ⟨σ, hσ⟩ := exists_curve_subset_openPart S hv hb hbV 1
    rw [show (fun z => (l z : M)) = _ from funext hl, ← curve_eq S hb 1]
    exact ⟨curvePoint S ⟨b 1, hb.mem_boundary 1⟩,
      ⟨(curve_subset S _ (mem_curve_self S _)).1, hbV 1⟩, connectedComponentIn_trace S hσ (hbV 1),
      nonempty_homeomorph_curve S _⟩
  · rintro ⟨y, hy, rfl, hC⟩
    have := hc.isEmbedding_zero.t2Space
    obtain ⟨x, hx⟩ := exists_curve_eq S hy hC
    obtain ⟨b, hb, hr⟩ := exists_isBoundaryLoop hc.contMDiff hc.bijective
      (fun x hx t => hc.mem_boundary hx t) o x.2
    obtain ⟨z, hz⟩ : x.1 ∈ range b := hr ▸ mem_connectedComponentIn x.2
    obtain rfl : ⟨b z, hb.mem_boundary z⟩ = x := Subtype.ext hz
    rw [curve_eq S hb] at hx
    have hbV : ∀ z, S.tube (b z, 0) ∈ connectedComponentIn γ.surfaceR v := fun z =>
      (connectedComponentIn_subset _ _ (hx.subset (mem_range_self z))).2
    exact ⟨⟨fun z => ⟨S.tube (b z, 0), hbV z⟩, (hc.isEmbedding_zero.continuous.comp
      hb.contMDiff.continuous).subtype_mk _⟩, ⟨b, hb, fun z => rfl⟩, hx⟩

/-- **Nice decomposing surfaces.**  A decomposing surface of a balanced sutured manifold is nice
exactly when each of its components has boundary and, in every component of `R(γ)`, its boundary
curves with their orientations are boundary-coherent and any two different ones are parallel: they
are the ends of an embedded annulus. -/
theorem DecomposingSurface.isNice_iff (hγ : γ.IsBalanced) : S.IsNice ↔
    (∀ x : S.Surface, (connectedComponent x ∩ (𝓡∂ 2).boundary S.Surface).Nonempty) ∧
      ∀ v ∈ γ.surfaceR, ∀ l : C(Circle, connectedComponentIn γ.surfaceR v),
        IsBoundaryCurve o S.tube l → γ.IsCoherentCurve l ∧
          ∀ l' : C(Circle, connectedComponentIn γ.surfaceR v), IsBoundaryCurve o S.tube l' →
            range l ≠ range l' →
              ∃ e : C(Circle × unitInterval, connectedComponentIn γ.surfaceR v), IsEmbedding e ∧
                (∀ z, e (z, 0) = l z) ∧ ∀ z, e (z, 1) = l' z := by
  refine and_congr_right fun _ => forall₂_congr fun v hv => ?_
  have hA := nonempty_component_inter_annuli hγ hv
  have hr : ∀ l l' : C(Circle, connectedComponentIn γ.surfaceR v),
      (range fun z => (l z : M)) = (range fun z => (l' z : M)) ↔ range l = range l' := by
    intro l l'
    rw [show (fun z => (l z : M)) = Subtype.val ∘ l from rfl,
      show (fun z => (l' z : M)) = Subtype.val ∘ l' from rfl, range_comp, range_comp]
    exact Subtype.val_injective.image_injective.eq_iff
  constructor
  · intro h l hl
    obtain ⟨y, hy, hyC, hC⟩ := (isBoundaryCurve_iff S hv _).1 ⟨l, hl, rfl⟩
    obtain ⟨b, hb, hlb⟩ := hl
    have h1 := h y hy (hyC ▸ hC)
    rw [hyC] at h1
    refine ⟨(isBoundaryCoherent_iff S hv hA hb hlb).1 h1.1, fun l' hl' hne => ?_⟩
    obtain ⟨y', hy', hyC', hC'⟩ := (isBoundaryCurve_iff S hv _).1 ⟨l', hl', rfl⟩
    obtain ⟨b', hb', hlb'⟩ := hl'
    have h2 := h1.2 y' hy' (hyC' ▸ hC')
    rw [hyC'] at h2
    exact (areParallel_iff S hv hb hb' hlb hlb').1 (h2 fun he => hne ((hr l l').1 he))
  · intro h y hy hC
    obtain ⟨l, ⟨b, hb, hlb⟩, hlC⟩ := (isBoundaryCurve_iff S hv _).2 ⟨y, hy, rfl, hC⟩
    obtain ⟨h1, h2⟩ := h l ⟨b, hb, hlb⟩
    rw [← hlC]
    refine ⟨(isBoundaryCoherent_iff S hv hA hb hlb).2 h1, fun y' hy' hC' hne => ?_⟩
    obtain ⟨l', ⟨b', hb', hlb'⟩, hlC'⟩ := (isBoundaryCurve_iff S hv _).2 ⟨y', hy', rfl, hC'⟩
    rw [← hlC'] at hne ⊢
    exact (areParallel_iff S hv hb hb' hlb hlb').2
      (h2 l' ⟨b', hb', hlb'⟩ fun he => hne ((hr l l').2 he))

end Sutured
