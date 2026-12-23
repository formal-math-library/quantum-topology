/-
Boundary-incompressible surfaces with a boundary slope: all paths with fixed ends.
-/
import Canon.Lemmas.Manifold3.CircleMapBoundary
import Canon.Lemmas.Manifold3.EssentialPaths.GroupLoops
import Canon.Lemmas.Manifold3.EssentialPaths.Proofs.SurfacePaths
import Canon.Lemmas.Manifold3.SurfaceSetting
import Canon.Lemmas.TopManifold.SubmanifoldBoundary

/-!
# Boundary-incompressible surfaces and paths

A two-sided surface in an oriented 3-manifold bounded by a torus is injective on fundamental groups
and has a boundary slope: its boundary circles are freely homotopic in the torus.  If it is
boundary-incompressible, which is a condition on its simple arcs, then all of its paths are as well,
with fixed ends: a path of the surface between boundary points that is homotopic in the manifold
to a path of the torus is homotopic in the surface to a path of its boundary.

The path conjugates the boundary circles at its ends, as the fundamental group of the torus is
commutative.  If it joins two circles, then the component of the surface is an annulus, and the
path is homotopic to a simple arc between the circles, which contradicts the condition on arcs.  If
its ends are on one circle, then up to an arc of that circle it is a power of the circle.

## Main results

* `Manifold3.exists_homotopic_of_boundary`, `Manifold3.exists_homotopic_arc_of_boundary`
* `Manifold3.IsBoundaryIncompressible.isBoundaryIncompressibleRel`
-/

open Set Function Topology
open scoped unitInterval
open FundamentalGroup (circleLoop)

namespace Manifold3

variable {M : Type} [TopologicalSpace M] {S : Set M} {T : Circle × Circle → M}

/-- A curve of the surface in the torus stays in one component of the trace. -/
theorem mem_component_of_curve (hT : IsEmbedding T) {f : I → M} (hf : Continuous f)
    (hfS : ∀ t, f t ∈ S) (hfT : ∀ t, f t ∈ range T) {a b : Circle × Circle} {s t : I}
    (ha : f s = T a) (hb : f t = T b) : b ∈ connectedComponentIn (T ⁻¹' S) a := by
  choose g hg using hfT
  have hgc : Continuous g := hT.isInducing.continuous_iff.2 (by
    simpa [Function.comp_def, hg] using hf)
  obtain rfl : g s = a := hT.injective ((hg s).trans ha)
  obtain rfl : g t = b := hT.injective ((hg t).trans hb)
  exact (isPreconnected_range hgc).subset_connectedComponentIn (mem_range_self s)
    (range_subset_iff.2 fun t => show T (g t) ∈ S from hg t ▸ hfS t) (mem_range_self t)

/-- A path in the image of an embedding is the image of a path. -/
theorem exists_path_map_eq (hT : IsEmbedding T) {a b : Circle × Circle} {β : Path (T a) (T b)}
    (hβ : range β ⊆ range T) : ∃ β' : Path a b, β'.map hT.continuous = β := by
  choose g hg using fun t => hβ (mem_range_self t)
  exact ⟨⟨⟨g, hT.isInducing.continuous_iff.2 (by simpa [comp_def, hg] using β.continuous)⟩,
    hT.injective ((hg 0).trans β.source), hT.injective ((hg 1).trans β.target)⟩,
    Path.ext (funext hg)⟩

/-- A curve of the trace as a curve of the surface. -/
noncomputable abbrev liftCurve (hT : Continuous T) (c : C(Circle, Circle × Circle))
    (h : ∀ z, T (c z) ∈ S) : C(Circle, S) :=
  ⟨fun z => ⟨T (c z), h z⟩, by fun_prop⟩

/-- A path of the surface between two freely homotopic curves of the torus conjugates them if it is
homotopic in the manifold to a path of the torus. -/
theorem circleLoop_trans_homotopic_liftCurve (hinj : IsPi1Injective S) (hT : Continuous T)
    {c d : C(Circle, Circle × Circle)} (hc : ∀ z, T (c z) ∈ S) (hd : ∀ z, T (d z) ∈ S)
    (hcd : c.Homotopic d) (α : Path (⟨T (c 1), hc 1⟩ : S) ⟨T (d 1), hd 1⟩) {β : Path (c 1) (d 1)}
    (h : (α.map continuous_subtype_val).Homotopic (β.map hT)) :
    ((circleLoop (liftCurve hT c hc)).trans α).Homotopic
      (α.trans (circleLoop (liftCurve hT d hd))) := by
  refine hinj.homotopic_of_map_homotopic ?_
  have h4 := (FundamentalGroup.circleLoop_trans_homotopic hcd β).map
    (⟨T, hT⟩ : C(Circle × Circle, M))
  rw [Path.map_trans, Path.map_trans] at h4 ⊢
  exact ((Path.Homotopic.refl _).hcomp h).trans (h4.trans (h.symm.hcomp (Path.Homotopic.refl _)))

variable (hM : TopManifold.IsTopologicalManifold 3 M) (o : TopManifold.Orientation 3 M)
  (hSc : IsCompact S) (hSp : TopManifold.IsProperSubmanifold 3 2 S) {q : S × ℝ → M}
  (hq : Continuous q) (hqi : Injective q) (hinj : IsPi1Injective S) (hT : IsEmbedding T)
  (hTr : range T = TopManifold.boundary 3 M) {s : C(Circle, Circle × Circle)}
  (hs : ∀ a ∈ T ⁻¹' S, ∃ c : C(Circle, Circle × Circle), Injective c ∧
    range c = connectedComponentIn (T ⁻¹' S) a ∧ c.Homotopic s)

omit [TopologicalSpace M] in
include hs in
/-- A boundary circle of the surface, parametrised from one of its points. -/
private theorem exists_curve {a : Circle × Circle} (ha : T a ∈ S) :
    ∃ c : C(Circle, Circle × Circle), c 1 = a ∧ Injective c ∧
      range c = connectedComponentIn (T ⁻¹' S) a ∧ (∀ z, T (c z) ∈ S) ∧ c.Homotopic s := by
  have := Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  obtain ⟨c, hc, hcr, hcs⟩ := hs a ha
  obtain ⟨w, hw⟩ := hcr.superset (mem_connectedComponentIn ha)
  let γ := PathConnectedSpace.somePath w 1
  have h : (ContinuousMap.mulLeft w).Homotopic (.id Circle) :=
    ⟨{ toFun := fun p => γ p.1 * p.2
       map_zero_left := fun z => by simp
       map_one_left := fun z => by simp }⟩
  refine ⟨c.comp (.mulLeft w), by simpa using hw, hc.comp (mul_right_injective w), ?_, fun z =>
    connectedComponentIn_subset (T ⁻¹' S) a (hcr.subset (mem_range_self _)),
    ((ContinuousMap.Homotopic.refl c).comp h).trans hcs⟩
  exact ((Homeomorph.mulLeft w).surjective.range_comp c).trans hcr

include hM o hSc hSp hq hqi hinj hTr hs in
/-- **Paths between two boundary circles.**  A path of the surface between two of its boundary
circles that is homotopic in the manifold to a path of the torus is homotopic in the surface to an
arc that meets the torus in its ends only. -/
theorem exists_homotopic_arc_of_boundary {a b : Circle × Circle} {ha : T a ∈ S} {hb : T b ∈ S}
    (hab : b ∉ connectedComponentIn (T ⁻¹' S) a) (α : Path (⟨T a, ha⟩ : S) ⟨T b, hb⟩)
    {β : Path a b} (h : (α.map continuous_subtype_val).Homotopic (β.map hT.continuous)) :
    ∃ α' : Path (⟨T a, ha⟩ : S) ⟨T b, hb⟩, Injective α' ∧
      (∀ t, (α' t : M) ∈ TopManifold.boundary 3 M → t = 0 ∨ t = 1) ∧ α.Homotopic α' := by
  have hS := hSp.isTopologicalManifold hM
  have : CompactSpace S := isCompact_iff_compactSpace.1 hSc
  have hTc := hT.continuous
  obtain ⟨c, rfl, hc, hcr, hcS, hcs⟩ := exists_curve hs ha
  obtain ⟨d, rfl, hd, hdr, hdS, hds⟩ := exists_curve hs hb
  have hcd : Disjoint (range (liftCurve hTc c hcS)) (range (liftCurve hTc d hdS)) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, h⟩
    have h1 : d w = c z := hT.injective (congrArg Subtype.val h)
    have h2 := connectedComponentIn_eq (hcr.subset (mem_range_self z))
    have h3 := connectedComponentIn_eq (hdr.subset (mem_range_self w))
    exact hab (h2.trans ((h1 ▸ h3).symm) ▸ mem_connectedComponentIn hb)
  have hbd : ∀ (c : C(Circle, Circle × Circle)) (h : ∀ z, T (c z) ∈ S),
      range (liftCurve hTc c h) ⊆ TopManifold.boundary 2 S := fun c h => by
    rintro _ ⟨z, rfl⟩
    exact (hSp.mem_boundary_subtype_iff _).2 (hTr ▸ mem_range_self _)
  have h2 := circleLoop_trans_homotopic_liftCurve hinj hTc hcS hdS (hcs.trans hds.symm) α h
  obtain ⟨α', hα', hαb, hαα'⟩ := exists_homotopic_arc hS hM o hq hqi
    (fun z w e => hc (hT.injective (congrArg Subtype.val e)))
    (fun z w e => hd (hT.injective (congrArg Subtype.val e)))
    (hbd c hcS) (hbd d hdS) hcd α h2
  exact ⟨α', hα', fun t ht => hαb t ((hSp.mem_boundary_subtype_iff _).2 ht), hαα'⟩

include hM o hSc hSp hq hqi hinj hTr in
/-- **Paths on one boundary circle.**  A path of the surface between two points of a boundary circle
that is homotopic in the manifold to a path of the torus is homotopic in the surface to a path of
the boundary. -/
theorem exists_homotopic_of_boundary {c : C(Circle, Circle × Circle)} (hc : Injective c)
    (hcS : ∀ z, T (c z) ∈ S) {w : Circle} (α : Path (⟨T (c 1), hcS 1⟩ : S) ⟨T (c w), hcS w⟩)
    {β : Path (c 1) (c w)} (h : (α.map continuous_subtype_val).Homotopic (β.map hT.continuous)) :
    ∃ α' : Path (⟨T (c 1), hcS 1⟩ : S) ⟨T (c w), hcS w⟩,
      (∀ t, (α' t : M) ∈ TopManifold.boundary 3 M) ∧ α.Homotopic α' := by
  have hS := hSp.isTopologicalManifold hM
  have : CompactSpace S := isCompact_iff_compactSpace.1 hSc
  have := Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have hTc := hT.continuous
  have hcb : range (liftCurve hTc c hcS) ⊆ TopManifold.boundary 2 S := by
    rintro _ ⟨z, rfl⟩
    exact (hSp.mem_boundary_subtype_iff _).2 (hTr ▸ mem_range_self _)
  let τ : Path w 1 := PathConnectedSpace.somePath w 1
  let ρ : Path (⟨T (c w), hcS w⟩ : S) ⟨T (c 1), hcS 1⟩ := τ.map (liftCurve hTc c hcS).continuous
  have h1 := FundamentalGroup.mul_comm_iff_homotopic.1
    (FundamentalGroup.mul_comm_of_isTopologicalGroup (c 1)) (circleLoop c)
    (β.trans (τ.map c.continuous))
  have h2 : ((circleLoop (liftCurve hTc c hcS)).trans (α.trans ρ)).Homotopic
      ((α.trans ρ).trans (circleLoop (liftCurve hTc c hcS))) := by
    refine hinj.homotopic_of_map_homotopic ?_
    have h3 : ((α.trans ρ).map continuous_subtype_val).Homotopic
        ((β.trans (τ.map c.continuous)).map hTc) := by
      rw [Path.map_trans, Path.map_trans]
      exact h.hcomp (Path.Homotopic.refl _)
    have h4 := h1.map (⟨T, hTc⟩ : C(Circle × Circle, M))
    rw [Path.map_trans _ (β.trans _), Path.map_trans (β.trans _)] at h4
    rw [Path.map_trans _ (α.trans ρ), Path.map_trans (α.trans ρ)]
    exact ((Path.Homotopic.refl _).hcomp h3).trans
      (h4.trans (h3.symm.hcomp (Path.Homotopic.refl _)))
  obtain ⟨p, hp⟩ := exists_homotopic_map hS hM o hq hqi
    (fun z w e => hc (hT.injective (congrArg Subtype.val e))) hcb (α.trans ρ) h2
  refine ⟨(p.map (liftCurve hTc c hcS).continuous).trans ρ.symm, fun t => ?_, ?_⟩
  · have h3 : ((p.map (liftCurve hTc c hcS).continuous).trans ρ.symm) t ∈
        range (liftCurve hTc c hcS) := by
      have h4 := mem_range_self (f := (p.map (liftCurve hTc c hcS).continuous).trans ρ.symm) t
      rw [Path.trans_range, Path.symm_range] at h4
      exact h4.elim (fun ⟨t, h⟩ => ⟨p t, h⟩) fun ⟨t, h⟩ => ⟨τ t, h⟩
    exact (hSp.mem_boundary_subtype_iff _).1 (hcb h3)
  · rw [← Path.Homotopic.Quotient.eq] at hp ⊢
    rw [Path.Homotopic.Quotient.mk_trans, ← hp, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm]
    simp

include hM hSp hTr in
/-- A simple arc of a boundary-incompressible surface that can be moved into the torus with its ends
fixed has its ends on one circle. -/
theorem IsBoundaryIncompressible.mem_connectedComponentIn (hinc : IsBoundaryIncompressible S)
    {a b : Circle × Circle} {ha : T a ∈ S} {hb : T b ∈ S} {α : Path (⟨T a, ha⟩ : S) ⟨T b, hb⟩}
    (hα : Injective α) {β : Path a b}
    (h : (α.map continuous_subtype_val).Homotopic (β.map hT.continuous)) :
    b ∈ connectedComponentIn (T ⁻¹' S) a := by
  have := (hSp.isTopologicalManifold hM).t2Space
  obtain ⟨G⟩ := h
  have hend : ∀ a, T a ∈ TopManifold.boundary 3 M := fun a => hTr ▸ mem_range_self a
  obtain ⟨H, hH0, hH1, hH⟩ := hinc α.toContinuousMap
    (α.continuous.isClosedEmbedding hα).isEmbedding
    ((hSp.mem_boundary_subtype_iff _).2 (by simpa using hend a))
    ((hSp.mem_boundary_subtype_iff _).2 (by simpa using hend b))
    ⟨⟨fun z => G (z.2, z.1), by fun_prop⟩, fun t => G.apply_zero t,
      fun t => mem_of_eq_of_mem (G.apply_one t) (hend (β t)),
      fun s => ⟨mem_of_eq_of_mem (G.source s) (hend _), mem_of_eq_of_mem (G.target s) (hend _)⟩⟩
  have hT' : ∀ x : S, x ∈ TopManifold.boundary 2 S → (x : M) ∈ range T := fun x hx =>
    hTr ▸ (hSp.mem_boundary_subtype_iff x).1 hx
  obtain ⟨a₁, ha₁⟩ := hT' _ (hH1 0)
  obtain ⟨a₂, ha₂⟩ := hT' _ (hH1 1)
  have h3 := mem_component_of_curve hT (f := fun s => (H (0, s) : M)) (by fun_prop)
    (fun s => (H (0, s)).2) (fun s => hT' _ (hH s).1) (a := a) (b := a₁) (s := 0) (t := 1)
    ((congrArg Subtype.val (hH0 0)).trans (congrArg Subtype.val α.source)) ha₁.symm
  have h4 := mem_component_of_curve hT (f := fun t => (H (t, 1) : M)) (by fun_prop)
    (fun t => (H (t, 1)).2) (fun t => hT' _ (hH1 t)) (s := 0) (t := 1) ha₁.symm ha₂.symm
  have h5 := mem_component_of_curve hT (f := fun s => (H (1, s) : M)) (by fun_prop)
    (fun s => (H (1, s)).2) (fun s => hT' _ (hH s).2) (b := b) (s := 1) (t := 0) ha₂.symm
    ((congrArg Subtype.val (hH0 1)).trans (congrArg Subtype.val α.target))
  rwa [← connectedComponentIn_eq h4, ← connectedComponentIn_eq h3] at h5

include hM o hSc hSp hq hqi hinj hT hTr hs in
/-- **From arcs to paths.**  A two-sided boundary-incompressible surface, injective on fundamental
groups and with a boundary slope on the torus that bounds an oriented 3-manifold, is
boundary-incompressible for all paths with fixed ends. -/
theorem IsBoundaryIncompressible.isBoundaryIncompressibleRel (hb : IsBoundaryIncompressible S) :
    IsBoundaryIncompressibleRel (TopManifold.boundary 3 M) S := by
  rintro ⟨x, hxS⟩ ⟨y, hyS⟩ α hx hy ⟨β, hβ, hαβ⟩
  obtain ⟨a, rfl⟩ : x ∈ range T := hTr ▸ hx
  obtain ⟨b, rfl⟩ : y ∈ range T := hTr ▸ hy
  obtain ⟨β', rfl⟩ := exists_path_map_eq hT (hβ.trans hTr.ge)
  by_cases hbc : b ∈ connectedComponentIn (T ⁻¹' S) a
  · -- on one circle
    obtain ⟨c, rfl, hc, hcr, hcS, -⟩ := exists_curve hs hxS
    obtain ⟨w, rfl⟩ := hcr.superset hbc
    exact exists_homotopic_of_boundary hM o hSc hSp hq hqi hinj hT hTr hc hcS α hαβ
  · -- on two circles
    obtain ⟨α', hα', -, hαα'⟩ :=
      exists_homotopic_arc_of_boundary hM o hSc hSp hq hqi hinj hT hTr hs hbc α hαβ
    exact absurd (hb.mem_connectedComponentIn hM hSp hT hTr hα' <|
      (hαα'.symm.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M))).trans hαβ) hbc

end Manifold3
