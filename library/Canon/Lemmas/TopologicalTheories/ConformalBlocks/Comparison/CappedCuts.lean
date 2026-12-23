/-
Cuts of a capped surface.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.Capping
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.CutLift
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.CutRank
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.GlueingLift
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.GlueingUnion
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.TorusStep

/-!
# Cuts of a capped surface

A disc off the curve of a cut is carried by the diffeomorphism and the collapse of the cut to
discs of the glued and of the cut surface.  So the cut is one of the surface with the centre for
one more marked point, and beside the sphere which caps it this lifts through the capping to the
given cut: capping commutes with collapsing, as it changes nothing outside the disc.

## Main definitions and results

* `FarTopology.ConformalBlocks.CapChart.carry`: a disc carried by a map; `collapse_carry`: the
  collapses commute with it.
* `FarTopology.ConformalBlocks.CapChart.exists_cappedCut`: the cut with one more point, beside
  the sphere, lifts to the given one.
-/

open Set Function Filter Metric AlgebraicTopology
open Manifold BordismB BordismB.MarkedSurface
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks.CapChart

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {X Y : MarkedSurface} (φ : CapChart X) (κ : CapModel)

/-- A disc carried by a map which is an orientation preserving local diffeomorphism and injective
on it. -/
def carry (g : X.surface.carrier → Y.surface.carrier)
    (hl : ∀ x ∈ ball (0 : E2) 4, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ g (φ.toFun x) ∧
      X.surface.orientation.PreservesAt Y.surface.orientation g (φ.toFun x))
    (hinj : InjOn g (φ.toFun '' ball 0 4))
    (hpts : ∀ x ∈ ball (0 : E2) 4, g (φ.toFun x) ∉ Y.points) : CapChart Y where
  toFun := g ∘ φ.toFun
  isLocalDiffeomorphAt x hx := (φ.isLocalDiffeomorphAt x hx).comp (𝓡 2) _ (hl x hx).1
  injOn := hinj.comp φ.injOn (mapsTo_image _ _)
  preservesAt x hx := (hl x hx).2.comp (φ.preservesAt x hx)
    ((hl x hx).1.mdifferentiableAt (by simp))
    ((φ.isLocalDiffeomorphAt x hx).mdifferentiableAt (by simp))
  notMem_points := hpts

/-- **The capping collapses commute** with a map which carries the one disc to the other and is
injective on a set containing it. -/
theorem collapse_carry {ψ : CapChart Y} {g : X.surface.carrier → Y.surface.carrier}
    (hψ : ψ.toFun = g ∘ φ.toFun) {U : Set X.surface.carrier}
    (hU : φ.toFun '' ball 0 4 ⊆ U) (hinj : InjOn g U) {y : X.surface.carrier} (hy : y ∈ U) :
    ψ.collapse κ (g y) = Sum.map g id (φ.collapse κ y) := by
  by_cases h : y ∈ φ.toFun '' ball 0 4
  · obtain ⟨x, hx, rfl⟩ := h
    have hg : g (φ.toFun x) = ψ.toFun x := (congrFun hψ x).symm
    rcases lt_trichotomy ‖x‖ 1 with h | h | h
    · rw [hg, ψ.collapse_of_lt_one κ h, φ.collapse_of_lt_one κ h]
      rfl
    · rw [hg, ψ.collapse_of_eq_one κ h, φ.collapse_of_eq_one κ h, hψ]
      rfl
    · rw [hg, ψ.collapse_of_one_lt κ (mem_ball_zero_iff.1 hx) h,
        φ.collapse_of_one_lt κ (mem_ball_zero_iff.1 hx) h, hψ]
      rfl
  · rw [φ.collapse_of_notMem κ h, ψ.collapse_of_notMem κ ?_]
    · rfl
    · rintro ⟨x, hx, he⟩
      rw [hψ] at he
      exact h ⟨x, hx, hinj (hU ⟨x, hx, rfl⟩) hy he⟩

/-- A diffeomorphism of marked surfaces carrying the one disc to the other is one of the surfaces
with one more point. -/
theorem isMarkedDiffeo_base {ψ : CapChart Y} (e : Morphism.MarkedDiffeo X Y)
    (hψ : ψ.toFun = e.1 ∘ φ.toFun) : Morphism.IsMarkedDiffeo φ.base ψ.base e.1 := by
  have h0 : e.1 (φ.toFun 0) = ψ.toFun 0 := (congrFun hψ 0).symm
  have hmem : ∀ {x}, x ∈ X.points → e.1 x ∈ Y.points := fun {x} hx =>
    (Set.ext_iff.1 e.2.2.1 _).1 ⟨x, hx, rfl⟩
  refine ⟨e.2.1, ?_, ?_⟩
  · ext y
    refine ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      rcases φ.mem_base_points.1 hx with rfl | hx
      · exact ψ.mem_base_points.2 (Or.inl h0)
      · exact ψ.mem_base_points.2 (Or.inr (hmem hx))
    · rcases ψ.mem_base_points.1 hy with rfl | hy
      · exact ⟨φ.toFun 0, φ.mem_base_points.2 (Or.inl rfl), h0⟩
      · obtain ⟨x, hx, rfl⟩ := (Set.ext_iff.1 e.2.2.1 _).2 hy
        exact ⟨x, φ.mem_base_points.2 (Or.inr hx), rfl⟩
  · rintro ⟨x, hx⟩ hp
    rcases φ.mem_base_points.1 hx with rfl | hxX
    · change ψ.base.ray _ = Module.Ray.map _ (φ.base.ray φ.point)
      refine (Morphism.ray_congr ψ.base h0 hp ψ.point.2).trans ?_
      have hd : ∀ v, mfderiv (𝓡 2) (𝓡 2) ψ.toFun 0 v =
          mfderiv (𝓡 2) (𝓡 2) e.1 (φ.toFun 0) (mfderiv (𝓡 2) (𝓡 2) φ.toFun 0 v) := fun v => by
        rw [hψ]
        exact mfderiv_comp_apply (0 : E2) (e.1.mdifferentiable (by simp) _)
          ((φ.isLocalDiffeomorphAt 0 (mem_ball_self (by norm_num))).mdifferentiableAt (by simp)) v
      change ψ.base.ray ψ.point = _
      rw [ψ.ray_point, φ.ray_point]
      induction planeRay 0 using Module.Ray.ind with
      | h v hv =>
        refine (Module.Ray.map_apply _ v hv).trans (Eq.trans ?_
          ((congrArg _ (Module.Ray.map_apply _ v hv)).trans (Module.Ray.map_apply _ _ _)).symm)
        congr 1
        exact hd v
    · rw [φ.base_ray_of_mem (x := ⟨x, hx⟩) hxX, ψ.base_ray_of_mem (x := ⟨_, hp⟩) (hmem hxX)]
      exact e.2.2.2 ⟨x, hxX⟩ (hmem hxX)

variable {S T : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- **Glueing data with one more point** on both surfaces, at centres of discs which the collapse
carries to each other. -/
theorem exists_glueing_base (G : S.Glueing p q c T) (ψ : CapChart T) (χ : CapChart S)
    (hχ : χ.toFun = G.collapse ∘ ψ.toFun)
    (hoff : ∀ x ∈ ball (0 : E2) 4, ψ.toFun x ∉ range G.seam) :
    ∃ G' : χ.base.Glueing ⟨p.1, χ.mem_base_points.2 (Or.inr p.2)⟩
        ⟨q.1, χ.mem_base_points.2 (Or.inr q.2)⟩ c ψ.base,
      G'.collapse = G.collapse ∧ G'.seam = G.seam := by
  have h0 : (0 : E2) ∈ ball (0 : E2) 4 := mem_ball_self (by norm_num)
  refine ⟨{
    isGlueingMap := ?_
    seam := G.seam
    collapse := G.collapse
    injective_seam := G.injective_seam
    collapse_seam := G.collapse_seam
    bijOn_collapse := G.bijOn_collapse
    contMDiffOn_collapse := G.contMDiffOn_collapse
    preservesAt_collapse := G.preservesAt_collapse
    exists_polar := G.exists_polar
    continuous_pinch := G.continuous_pinch
    mem_points_iff := fun y => ?_
    ray_eq := ?_
    lagrangian_eq := G.lagrangian_eq }, rfl, rfl⟩
  · obtain ⟨hpq, A, hA, hAo, hAr⟩ := G.isGlueingMap
    refine ⟨fun h => hpq (Subtype.ext (congrArg Subtype.val h :)), A, hA, hAo, ?_⟩
    rw [χ.base_ray_of_mem p.2, χ.base_ray_of_mem q.2]
    exact hAr
  · refine ⟨fun hy => ?_, fun ⟨hy, hc⟩ => ?_⟩
    · rcases ψ.mem_base_points.1 hy with rfl | hy
      · exact ⟨hoff 0 h0, χ.mem_base_points.2 (Or.inl (congrFun hχ 0).symm)⟩
      · exact ⟨((G.mem_points_iff y).1 hy).1,
          χ.mem_base_points.2 (Or.inr ((G.mem_points_iff y).1 hy).2)⟩
    · rcases χ.mem_base_points.1 hc with h | h
      · exact ψ.mem_base_points.2 (Or.inl (G.bijOn_collapse.injOn hy (hoff 0 h0)
          (h.trans (congrFun hχ 0))))
      · exact ψ.mem_base_points.2 (Or.inr ((G.mem_points_iff y).2 ⟨hy, h⟩))
  · rintro ⟨y, hy⟩ ⟨x, hx⟩ hyx
    obtain rfl : G.collapse y = x := hyx
    rcases ψ.mem_base_points.1 hy with rfl | hyT
    · obtain ⟨A, hA, -⟩ := G.preservesAt_collapse _ (hoff 0 h0)
      refine ⟨A, hA, ?_⟩
      change Module.Ray.map A (ψ.base.ray ψ.point) = _
      rw [show (⟨_, hx⟩ : χ.base.points) = χ.point from Subtype.ext (congrFun hχ 0).symm,
        ψ.ray_point, χ.ray_point]
      induction planeRay 0 using Module.Ray.ind with
      | h v hv =>
        refine (((congrArg _ (Module.Ray.map_apply _ v hv)).trans
          (Module.Ray.map_apply _ _ _)).trans (Eq.trans ?_ (Module.Ray.map_apply _ v hv).symm))
        congr 1
        refine (hA _).trans (Eq.symm ?_)
        show mfderiv (𝓡 2) (𝓡 2) χ.toFun 0 v = _
        rw [hχ]
        exact mfderiv_comp_apply (0 : E2) ((G.contMDiffAt_collapse (hoff 0 h0)).mdifferentiableAt
          (by simp)) ((ψ.isLocalDiffeomorphAt 0 h0).mdifferentiableAt (by simp)) v
    · have hcy := ((G.mem_points_iff y).1 hyT).2
      rw [ψ.base_ray_of_mem (x := ⟨y, hy⟩) hyT, χ.base_ray_of_mem (x := ⟨_, hx⟩) hcy]
      exact G.ray_eq ⟨y, hyT⟩ ⟨_, hcy⟩ rfl

/-- **The cut with one more point, beside the sphere, lifts to the given cut**, for a disc off
its curve. -/
theorem exists_cappedCut (D : SurfaceCut X) (hD : HasRankLE 0 D.source)
    (hdisj : ∀ x ∈ ball (0 : E2) 4, φ.toFun x ∉ D.curve)
    {a : Module.RaySpace (TangentSpace (𝓡 2) (φ.base.sumInl (standardSphere 1) φ.point :
          (φ.base.union (standardSphere 1)).surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2)
          (φ.base.sumInr (standardSphere 1) (standardNumbering 1 0) :
            (φ.base.union (standardSphere 1)).surface.carrier))}
    (L : (φ.base.union (standardSphere 1)).Glueing (φ.base.sumInl (standardSphere 1) φ.point)
      (φ.base.sumInr (standardSphere 1) (standardNumbering 1 0)) a X)
    (hL : L.collapse = φ.collapse κ) :
    ∃ (A : SurfaceCut φ.base) (Q : SumCut A (standardSphere 1)) (M : CutLift Q.cut L),
      A.curve = D.curve ∧ HasRankLE 0 A.source ∧ M.cut.pullback (idDiffeo X) = D := by
  have he : ∀ z, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ D.diffeo.1 z :=
    D.diffeo.1.isLocalDiffeomorph
  let ψ : CapChart D.target := φ.carry D.diffeo.1 (fun x _ => ⟨he _, D.diffeo.2.1 _⟩)
    D.diffeo.1.injective.injOn fun x hx h => φ.notMem_points x hx <| by
      obtain ⟨y, hy, hye⟩ := (Set.ext_iff.1 D.diffeo.2.2.1 _).2 h
      exact D.diffeo.1.injective hye ▸ hy
  have hoff : ∀ x ∈ ball (0 : E2) 4, ψ.toFun x ∉ range D.glueing.seam := fun x hx h =>
    hdisj x hx ⟨_, h, D.diffeo.1.symm_apply_apply _⟩
  have hsub : ψ.toFun '' ball 0 4 ⊆ (range D.glueing.seam)ᶜ := by
    rintro _ ⟨x, hx, rfl⟩
    exact hoff x hx
  let χ : CapChart D.source := ψ.carry D.glueing.collapse
    (fun x hx => ⟨ConformalBlocks.isLocalDiffeomorphAt_collapse D.glueing (hoff x hx),
      D.glueing.preservesAt_collapse _ (hoff x hx)⟩)
    (D.glueing.bijOn_collapse.injOn.mono hsub)
    fun x hx h => ψ.notMem_points x hx ((D.glueing.mem_points_iff _).2 ⟨hoff x hx, h⟩)
  obtain ⟨G', hG'c, hG's⟩ := exists_glueing_base D.glueing ψ χ rfl hoff
  let A : SurfaceCut φ.base :=
    ⟨χ.base, ψ.base, _, _, _, G', ⟨D.diffeo.1, φ.isMarkedDiffeo_base D.diffeo rfl⟩⟩
  obtain ⟨c', G'', hG''⟩ := exists_glueing_union G' (standardSphere 1)
  have : Subsingleton (singularCohomologyB ℤ (standardSphere 1).surface.carrier ℤ 1) :=
    subsingleton_singularCohomology_one_sphere ℤ ℤ le_rfl
  let Q : SumCut A (standardSphere 1) :=
    ⟨c', G'', hG'', HasRankLE.union (S := χ.base) hD (hasRankLE_of_subsingleton _ _)⟩
  obtain ⟨cT, GT, hGT, -⟩ := ψ.exists_glueing κ
  obtain ⟨cS, GS, hGS, -⟩ := χ.exists_glueing κ
  have hcomm : ∀ y ∉ range D.glueing.seam,
      GS.collapse (D.glueing.collapse y) = G''.collapse (GT.collapse y) := fun y hy => by
    rw [hGS, hGT, hG'', hG'c]
    exact ψ.collapse_carry κ rfl hsub D.glueing.bijOn_collapse.injOn hy
  have hpts : ∀ z : D.source.points, GS.collapse z = Sum.inl z.1 := fun z => by
    rw [hGS]
    refine χ.collapse_of_notMem κ ?_
    rintro ⟨x, hx, hxz⟩
    exact χ.notMem_points x hx (hxz ▸ z.2)
  let M : CutLift Q.cut L :=
    { target := D.target
      source := D.source
      left := ψ.base.sumInl (standardSphere 1) ψ.point
      right := ψ.base.sumInr (standardSphere 1) (standardNumbering 1 0)
      targetMap := cT
      glueTarget := GT
      sourceLeft := χ.base.sumInl (standardSphere 1) χ.point
      sourceRight := χ.base.sumInr (standardSphere 1) (standardNumbering 1 0)
      sourceMap := cS
      glueSource := GS
      fst := D.fst
      snd := D.snd
      glueingMap := D.glueingMap
      glueing := D.glueing
      diffeo := D.diffeo
      isGlued := ⟨rfl, Q.cut.diffeo, D.diffeo, rfl, rfl, rfl, rfl, fun y _ => by
        rw [hGT, hL]
        exact φ.collapse_carry κ rfl (subset_univ _) D.diffeo.1.injective.injOn (mem_univ y)⟩
      collapse_fst := hpts D.fst
      collapse_snd := hpts D.snd
      collapse_left := (hG'' _).trans (congrArg Sum.inl (congrFun hG'c _))
      collapse_right := hG'' _
      collapse_comm := fun y hy _ => hcomm y hy
      hasRankLE_source := hD }
  refine ⟨A, Q, M, ?_, hD, ?_⟩
  · show D.diffeo.1.symm '' range G'.seam = _
    rw [hG's]
    rfl
  · show (⟨D.source, D.target, D.fst, D.snd, D.glueingMap, D.glueing,
      (idDiffeo X).trans D.diffeo⟩ : SurfaceCut X) = D
    rw [show (idDiffeo X).trans D.diffeo = D.diffeo from
      Subtype.ext (Diffeomorph.ext fun _ => rfl)]

end FarTopology.ConformalBlocks.CapChart

end
