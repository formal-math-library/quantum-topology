/-
Isotopies of disjoint planes move objects of the plane that are placed inside them.
-/
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.InPlanes

/-!
# Moving planes

Isotopies of embeddings of the plane into disjoint pieces of a surface give a natural isomorphism
between the images beside each other under the first and the last embeddings. Its components are
made of the strands of the single framed points.

## Main definitions

* `RibbonGraphB.SkeinCat.planesMotion`: the natural isomorphism.

## Main statements

* `RibbonGraphB.SurfaceDiagram.figure_mapLevel_verticals_iSup`: the strands are those of the
  points.
* `RibbonGraphB.SkeinCat.exists_arrow_mk_planesMotion_app`: the components.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]

variable [MonoidalCategory C] [RightRigidCategory C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N] {U : Opens M} {V : Opens N}

/-- A boundary with one of the points of a boundary. -/
abbrev SurfaceBoundary.restrictPoint (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (a : X.pts) :
    SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C :=
  SurfaceBoundary.single U a.1.1 (X.mem_surface _ a.2) (X.framing_ne_zero _ a.2) a.1.2.1 a.1.2.2

/-- Moved vertical ribbons are the moved ribbons over the single points. -/
theorem SurfaceDiagram.figure_mapLevel_verticals_iSup {f : ℝ → M → N} {c φ : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hf : IsEmbeddingIsotopy f U V) (hL : IsLevelChange c φ t₀ t₁)
    (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    ((verticals X).mapLevel hf hL).figure =
      ⨆ a : X.pts, ((verticals (X.restrictPoint a)).mapLevel hf hL).figure := by
  have hc : X.cylinder = ⨆ a : X.pts, (X.restrictPoint a).cylinder := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_iSup, iSup_eq_iUnion]
      ext z
      simp [SurfaceBoundary.cylinder, SurfaceBoundary.single]
    · rw [Prod.snd_iSup]
      exact (iSup_eq_bot.2 fun _ => rfl).symm
  rw [figure_mapLevel, isVertical_verticals X, hc, SurfaceFigure.across_iSup]
  exact iSup_congr fun a => by rw [figure_mapLevel, isVertical_verticals (X.restrictPoint a)]

namespace SkeinCat

variable [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) [T2Space N] {r : ℕ}
  {W : Opens N} {V : Fin r → Opens N} (hV : ∀ i, V i ≤ W)
  (hVd : Pairwise fun i j => Disjoint (V i : Set N) (V j))
  {F : Fin r → ℝ → ℝ × ℝ → N}
  (hF : ∀ i, IsEmbeddingIsotopy (F i) (⊤ : Opens (ℝ × ℝ)) (V i))

/-- The embeddings at one time, placed beside each other. -/
abbrev planesAt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (Fin r → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)) ⥤ SkeinCat k θ W :=
  Functor.pi (fun i => induced k θ (F i t) ((hF i).mapsTo t ht) ((hF i).injOn t ht)
      fun p hp => (hF i).det_pos t ht p hp) ⋙ juxtaposeFamily k θ hV hVd

/-- The natural isomorphism that the isotopies trace. -/
def planesMotion : planesAt k θ (C := C) hV hVd hF (left_mem_Icc.2 zero_le_one) ≅
    planesAt k θ hV hVd hF (right_mem_Icc.2 zero_le_one) :=
  Functor.isoWhiskerRight (NatIso.pi fun i => inducedIsoOfIsotopy k θ (hF i)
      (fun _ _ h => (hF i).injOn 0 (left_mem_Icc.2 zero_le_one) trivial trivial h)
      (fun _ _ h => (hF i).injOn 1 (right_mem_Icc.2 zero_le_one) trivial trivial h)
      (fun p => (hF i).det_pos 0 (left_mem_Icc.2 zero_le_one) p trivial)
      (fun p => (hF i).det_pos 1 (right_mem_Icc.2 zero_le_one) p trivial))
    (juxtaposeFamily k θ hV hVd)

/-- **The components.** The strands of the single framed points, beside each other. -/
theorem exists_arrow_mk_planesMotion_app
    (A : Fin r → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)) :
    ∃ (P Q : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C) (D : SurfaceDiagram W P Q),
      Arrow.mk ((planesMotion k θ hV hVd hF).hom.app A) = Arrow.mk (homMk k θ D) ∧
        D.figure = ⨆ i, ⨆ a : (boundary k θ (A i)).pts,
          ((SurfaceDiagram.verticals ((boundary k θ (A i)).restrictPoint a)).mapLevel (hF i)
            isLevelChange_time).figure := by
  set T := fun i => (SurfaceDiagram.verticals (boundary k θ (A i))).mapLevel (hF i)
    isLevelChange_time with hT
  obtain ⟨D, hD⟩ := SurfaceDiagram.exists_figure_iSup hV hVd T
  refine ⟨_, _, D, ?_, hD.trans (iSup_congr fun i =>
    SurfaceDiagram.figure_mapLevel_verticals_iSup _ _ _)⟩
  have hslot : ∀ i, Arrow.mk ((inducedIsoOfIsotopy k θ (hF i)
      (fun _ _ h => (hF i).injOn 0 (left_mem_Icc.2 zero_le_one) trivial trivial h)
      (fun _ _ h => (hF i).injOn 1 (right_mem_Icc.2 zero_le_one) trivial trivial h)
      (fun p => (hF i).det_pos 0 (left_mem_Icc.2 zero_le_one) p trivial)
      (fun p => (hF i).det_pos 1 (right_mem_Icc.2 zero_le_one) p trivial)).hom.app (A i)) =
      Arrow.mk (homMk k θ (T i)) := fun i => by
    exact (congrArg Arrow.mk (inducedIsoOfIsotopy_hom_app k θ (hF i) _ _ _ _
      (boundary k θ (A i)))).trans (arrow_mk_eqToHom_comp _ _ _)
  refine (congrArg (juxtaposeFamily k θ hV hVd).mapArrow.obj
    (arrow_mk_pi (g := fun i => homMk k θ (T i)) hslot)).trans ?_
  exact congrArg Arrow.mk (juxtaposeFamily_map_homMk k θ hV hVd T hD)

end SkeinCat

end RibbonGraphB

end
