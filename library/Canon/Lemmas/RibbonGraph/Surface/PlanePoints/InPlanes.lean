/-
Objects of the plane placed inside several embedded planes of a surface.
-/
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.FamilyMotion
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.PointsMap

/-!
# Planes inside planes

Objects of the skein category of the plane, one for each of finitely many disjoint embedded
planes, give their images beside each other. Points at planes which lie inside these planes are
the composite of this functor with the points of the plane grouped by the planes around them.

## Main definitions

* `RibbonGraphB.SkeinCat.inPlanes`: the images beside each other.
* `RibbonGraphB.SkeinCat.pointsIn`: points of several copies of the plane.

## Main statements

* `RibbonGraphB.SkeinCat.pointsIn_comp_inPlanes`: planes inside planes.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

/-- An enumeration of a fibre of a map of finite ordinals. -/
def planeFibre {s r : ℕ} (t : Fin s → Fin r) (j : Fin r) :
    Fin (Fintype.card {i // t i = j}) ≃ {i // t i = j} :=
  (Fintype.equivFin _).symm

namespace SkeinCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θ)
  {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace (ℝ × ℝ) N]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N] {U : Opens N} {r s : ℕ}
  {φ : Fin r → PlaneEmbedding N} (hφ : PlaneEmbedding.PairwiseDisjoint φ)
  (hle : ∀ i, (φ i).range ≤ U)

/-- Objects of the plane inside disjoint embedded planes, beside each other. -/
def inPlanes : (Fin r → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)) ⥤ SkeinCat k θ U :=
  Functor.pi (fun i => planeInduced k θ (φ i)) ⋙ juxtaposeFamily k θ hle hφ

/-- The value on diagrams: the union of their images. -/
theorem exists_inPlanes_map_eq_homMk {A B : Fin r → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)}
    (f : A ⟶ B) (T : ∀ i, SurfaceDiagram ⊤ (boundary k θ (A i)) (boundary k θ (B i)))
    (hf : ∀ i, f i = homMk k θ (T i)) :
    ∃ D : SurfaceDiagram U (boundary k θ ((inPlanes k θ hφ hle).obj A))
        (boundary k θ ((inPlanes k θ hφ hle).obj B)),
      (inPlanes k θ hφ hle).map f = homMk k θ D ∧
        D.figure = ⨆ i, (T i).figure.map (φ i).toFun := by
  have h : ∀ i, ∃ S : SurfaceDiagram (φ i).range
      (boundary k θ ((planeInduced k θ (φ i)).obj (A i)))
      (boundary k θ ((planeInduced k θ (φ i)).obj (B i))),
      (planeInduced k θ (φ i)).map (f i) = homMk k θ S ∧
        S.figure = (T i).figure.map (φ i).toFun := fun i => by
    rw [hf i]
    obtain ⟨S, hS, hSf⟩ := exists_eq_homMk_of_arrow_mk_eq k θ (arrow_mk_eq_of_heq
      (induced_obj k θ (φ i).toFun (φ i).contMDiff (φ i).injective (φ i).det_pos
        (fun p _ => (φ i).mem_range p) _)
      (induced_obj k θ (φ i).toFun (φ i).contMDiff (φ i).injective (φ i).det_pos
        (fun p _ => (φ i).mem_range p) _)
      (induced_map_homMk k θ (φ i).toFun (φ i).contMDiff (φ i).injective (φ i).det_pos
        (fun p _ => (φ i).mem_range p) (T i)))
    exact ⟨S, hS, hSf.trans (SurfaceDiagram.figure_map _ _ _ _ _ _ _)⟩
  choose S hS hSf using h
  obtain ⟨D, hD⟩ := SurfaceDiagram.exists_figure_iSup hle hφ S
  exact ⟨D, (congrArg (juxtaposeFamily k θ hle hφ).map (funext hS)).trans
    (juxtaposeFamily_map_homMk k θ hle hφ S hD), hD.trans (iSup_congr hSf)⟩

/-- The points of the objects inside the planes. -/
theorem pts_inPlanes_obj (A : Fin r → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)) :
    (boundary k θ ((inPlanes k θ hφ hle).obj A)).pts = ⋃ i,
      (fun a => (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (φ i).toFun a.1, a.2)) ''
        (boundary k θ (A i)).pts := by
  refine iUnion_congr fun i => ?_
  show (boundary k θ ((planeInduced k θ (φ i)).obj (A i))).pts = _
  rw [← obj_boundary k θ (A i),
    induced_obj k θ (φ i).toFun (φ i).contMDiff (φ i).injective (φ i).det_pos
      (fun p _ => (φ i).mem_range p)]
  rfl

/-- Pieces around the planes give the same. -/
theorem pi_induced_comp_juxtaposeFamily {V : Fin r → Opens N} (hV : ∀ i, V i ≤ U)
    (hVd : Pairwise fun i j => _root_.Disjoint (V i : Set N) (V j))
    (hr : ∀ i, (φ i).range ≤ V i) :
    Functor.pi (fun i => induced k θ (φ i).toFun (U := (⊤ : Opens (ℝ × ℝ))) (V := V i)
      (fun p _ => hr i ((φ i).mem_range p)) (φ i).injective.injOn fun p _ => (φ i).det_pos p) ⋙
      juxtaposeFamily k θ hV hVd = inPlanes k θ (C := C) hφ hle := by
  have hi : ∀ i, induced k θ (C := C) (φ i).toFun (U := (⊤ : Opens (ℝ × ℝ))) (V := V i)
      (fun p _ => hr i ((φ i).mem_range p)) (φ i).injective.injOn (fun p _ => (φ i).det_pos p) =
        planeInduced k θ (φ i) ⋙ inclusion k θ (hr i) := fun i =>
    ((induced_comp k θ (φ i).toFun (φ i).contMDiff (φ i).injective (φ i).det_pos
      (fun p _ => (φ i).mem_range p) id contMDiff_id Function.injective_id det_mfderiv_id_pos
      (fun p hp => hr i hp) (φ i).contMDiff (φ i).injective (φ i).det_pos
      (fun p _ => hr i ((φ i).mem_range p))).symm.trans
        (congrArg (planeInduced k θ (φ i) ⋙ ·) (induced_id k θ (hr i) contMDiff_id
          Function.injective_id det_mfderiv_id_pos fun p hp => hr i hp)))
  simp only [hi]
  show Functor.pi (fun i => planeInduced k θ (φ i)) ⋙ Functor.pi (fun i => inclusion k θ (hr i)) ⋙
    juxtaposeFamily k θ hV hVd = _
  rw [pi_inclusion_comp_juxtaposeFamily k θ hV hVd hle hφ hr le_rfl, inclusion_le_rfl]
  exact congrArg (Functor.pi (fun i => planeInduced k θ (φ i)) ⋙ ·) (Functor.comp_id _)

variable (t : Fin s → Fin r) {κ : Fin s → PlaneEmbedding (ℝ × ℝ)}
  (hκ : ∀ i i', i ≠ i' → t i = t i' →
    _root_.Disjoint ((κ i).range : Set (ℝ × ℝ)) (κ i').range)

omit [IsOrientedAtlas N] [T2Space N] in
include hκ in
theorem pairwiseDisjoint_fibre (j : Fin r) :
    PlaneEmbedding.PairwiseDisjoint fun m => κ (planeFibre t j m).1 := fun m m' h =>
  hκ _ _ (fun e => h ((planeFibre t j).injective (Subtype.ext e)))
    ((planeFibre t j m).2.trans (planeFibre t j m').2.symm)

/-- Points at planes of several copies of the plane, grouped by the copies. -/
def pointsIn : (Fin s → C) ⥤ (Fin r → SkeinCat k θ (⊤ : Opens (ℝ × ℝ))) :=
  Functor.pi' fun j => Pi.comap (fun _ => C) (fun m => (planeFibre t j m).1) ⋙
    pointsOf k θ hθ (pairwiseDisjoint_fibre t hκ j) fun _ => le_top

/-- The points of one copy. -/
theorem pts_pointsIn_obj (X : Fin s → C) (j : Fin r) :
    (boundary k θ ((pointsIn k θ hθ t hκ).obj X j)).pts =
      (fun i => ((κ i).framed, X i, true)) '' {i | t i = j} := by
  refine (pts_pointsOf_obj k θ hθ (pairwiseDisjoint_fibre t hκ j) (fun _ => le_top) _).trans ?_
  ext z
  exact ⟨fun ⟨m, hm⟩ => ⟨_, (planeFibre t j m).2, hm⟩, fun ⟨i, hi, hz⟩ =>
    ⟨(planeFibre t j).symm ⟨i, hi⟩, by simpa [Pi.comap] using hz⟩⟩

omit [T2Space N] [IsOrientedAtlas N] in
include hφ hκ in
theorem pairwiseDisjoint_push_fibre : PlaneEmbedding.PairwiseDisjoint fun i =>
    (κ i).push (φ (t i)).toFun (φ (t i)).contMDiff (φ (t i)).injective (φ (t i)).det_pos := by
  intro i i' h
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  by_cases e : t i = t i'
  · have hq' : (φ (t i)).toFun ((κ i').toFun q) = (φ (t i)).toFun ((κ i).toFun p) :=
      (congrArg (fun j => (φ j).toFun ((κ i').toFun q)) e).trans hq
    exact Set.disjoint_left.1 (hκ i i' h e) ((κ i).mem_range p)
      ((φ (t i)).injective hq' ▸ (κ i').mem_range q)
  · exact Set.disjoint_left.1 (hφ e) ((φ (t i)).mem_range _) ⟨(κ i').toFun q, hq⟩

/-- **Planes inside planes.** -/
theorem pointsIn_comp_inPlanes {ψ : Fin s → PlaneEmbedding N}
    (hψ : PlaneEmbedding.PairwiseDisjoint ψ) (hψU : ∀ i, (ψ i).range ≤ U)
    (h : ∀ i, (ψ i).framed =
      tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (φ (t i)).toFun (κ i).framed) :
    pointsIn k θ hθ t hκ ⋙ inPlanes k θ hφ hle = pointsOf k θ hθ hψ hψU := by
  set χ := fun i =>
    (κ i).push (φ (t i)).toFun (φ (t i)).contMDiff (φ (t i)).injective (φ (t i)).det_pos with hχ
  have hχU : ∀ i, (χ i).range ≤ U := fun i _ ⟨p, hp⟩ =>
    hle (t i) ⟨(κ i).toFun p, hp⟩
  have hfr : ∀ i, (χ i).framed =
      tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (φ (t i)).toFun (κ i).framed := fun i =>
    (κ i).framed_push _ _ _ _
  rw [pointsOf_congr k θ hθ hψ (pairwiseDisjoint_push_fibre hφ t hκ) hψU hχU
    fun i => (h i).trans (hfr i).symm]
  refine eq_pointsOf k θ hθ _ hχU (fun X => ?_) fun {X Y} f => ?_
  · show (boundary k θ ((inPlanes k θ hφ hle).obj ((pointsIn k θ hθ t hκ).obj X))).pts = _
    rw [pts_inPlanes_obj]
    simp only [pts_pointsIn_obj, image_image]
    ext z
    simp only [mem_iUnion, mem_image, mem_ofPred_eq, mem_range]
    exact ⟨fun ⟨j, i, hi, hz⟩ => ⟨i, by subst hi; rw [hfr]; exact hz⟩,
      fun ⟨i, hz⟩ => ⟨t i, i, rfl, by rw [← hfr]; exact hz⟩⟩
  · choose T hT hTf using fun j => exists_pointsOf_map_eq_homMk k θ hθ
      (pairwiseDisjoint_fibre t hκ j) (U := ⊤) (fun _ => le_top)
      ((Pi.comap (fun _ => C) (fun m => (planeFibre t j m).1)).map f)
    obtain ⟨D, hD, hDf⟩ := exists_inPlanes_map_eq_homMk k θ hφ hle
      ((pointsIn k θ hθ t hκ).map f) T hT
    refine ⟨D, hD, hDf.trans ?_⟩
    have hmm : ∀ i, ((couponDiagram (f i)).toSurface.figure.map (κ i).toFun).map
        (φ (t i)).toFun = (couponDiagram (f i)).toSurface.figure.map (χ i).toFun := fun i =>
      SurfaceFigure.map_map _ (fun p => (κ i).contMDiff.mdifferentiableAt (by simp))
        fun p => (φ (t i)).contMDiff.mdifferentiableAt (by simp)
    refine le_antisymm (iSup_le fun j => ?_) (iSup_le fun i => ?_)
    · refine (congrArg (SurfaceFigure.map (φ j).toFun) (hTf j)).le.trans ?_
      rw [SurfaceFigure.map_iSup]
      refine iSup_le fun m => le_iSup_of_le (planeFibre t j m).1 (le_of_eq ?_)
      rw [← hmm, (planeFibre t j m).2]
      rfl
    · refine le_iSup_of_le (t i) (le_trans ?_
        (congrArg (SurfaceFigure.map (φ (t i)).toFun) (hTf (t i))).ge)
      rw [SurfaceFigure.map_iSup]
      refine le_iSup_of_le ((planeFibre t (t i)).symm ⟨i, rfl⟩) (le_of_eq ?_)
      rw [← hmm]
      exact congrArg (fun a => ((couponDiagram (f a)).toSurface.figure.map (κ a).toFun).map
        (φ (t i)).toFun) (congrArg Subtype.val
          ((planeFibre t (t i)).apply_symm_apply ⟨i, rfl⟩)).symm

end SkeinCat

end RibbonGraphB

end
