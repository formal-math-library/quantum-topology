/-
The discs among the oriented manifolds of dimension two and among the oriented surfaces.
-/
import Canon.Lemmas.SharedLemmasB.SurfaceDiscs.Functor
import Canon.Lemmas.ChainFactorization.OperadicNerveFunctor
import Canon.Lemmas.FactorizationHomology.OrientedUnion
import Canon.Lemmas.FactorizationHomology.PlaneModelMap
import Canon.Lemmas.FactorizationHomology.SurfaceFactor
import Canon.Lemmas.FactorizationHomology.SurfaceIso
import Canon.Lemmas.FactorizationHomology.SurfaceUnion

/-!
# The two categories of oriented discs in dimension two

The functor from oriented manifolds of dimension two to oriented surfaces gives a map from the
symmetric monoidal ∞-category `OrientedMfld.mfldOp 2` to `FactorizationHomology.Mfld2Op false`,
over the nerve of pointed finite sets.  The discs `OrientedMfld.discOp 2` are exactly what this map
sends to the disks `FactorizationHomology.Disk2Op false false`, and every disjoint union of disks
is isomorphic to the image of a disjoint union of discs.  So the two categories of discs have the
same objects, up to isomorphism, and the same embeddings; the spaces of embeddings carry the smooth
compact-open topology in the first and the compact-open topology in the second.

## Main definitions and results

* `SharedLemmasB.SurfaceDiscs.isDiskUnion_toSurface_iff`: the disjoint unions of discs are those of
  disks.
* `SharedLemmasB.SurfaceDiscs.exists_iso_toSurface`: every disjoint union of disks is obtained.
* `SharedLemmasB.SurfaceDiscs.mfldOpToSurface`: the map of symmetric monoidal ∞-categories.
* `SharedLemmasB.SurfaceDiscs.discOp_eq_preimage`: the discs are the preimage of the disks.
-/

open CategoryTheory FactorizationHomology Topology
open scoped Manifold ContDiff

noncomputable section

namespace SharedLemmasB.SurfaceDiscs

/-- The differential of the coordinates of the copy of the plane is the identity. -/
theorem mfderiv_modelDisk_toPlane (x : ModelDisk.{0} (Orthant ∅)) :
    mfderiv (orthantCorners ∅) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ModelDisk.toPlane x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  have hw : writtenInExtChartAt (orthantCorners ∅) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x
      ModelDisk.toPlane = id := funext fun y => by
    change ModelDisk.toPlane (ModelDisk.up.{0} ((orthantCorners ∅).symm y)) = y
    rw [ModelDisk.orthantCorners_symm_apply]
    rfl
  rw [((ModelDisk.contMDiff_toPlane 1 x).mdifferentiableAt one_ne_zero).mfderiv, hw,
    (orthantCorners ∅).range_eq_univ, fderivWithin_univ]
  exact fderiv_id

/-- The coordinates of the copy of the plane, as a diffeomorphism onto the plane. -/
def planeDiffeomorph : ModelDisk.{0} (Orthant ∅) ≃ₘ^∞⟮orthantCorners ∅,
    𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2) where
  toFun := ModelDisk.toPlane
  invFun := ModelDisk.ofPlane
  left_inv := ModelDisk.ofPlane_toPlane
  right_inv := ModelDisk.toPlane_ofPlane
  contMDiff_toFun := ModelDisk.contMDiff_toPlane ∞
  contMDiff_invFun := ModelDisk.contMDiff_ofPlane ∞

/-- The plane among the oriented manifolds is, as a surface, the model disk without boundary. -/
theorem nonempty_planeIso :
    Nonempty (Surface.disk.{0} false ∅ ≅ toSurface.obj (OrientedMfld.euclidean 2)) := by
  obtain ⟨e, -⟩ := Surface.exists_iso_of_oriented (Surface.disk.{0} false ∅)
    (surfaceOf (OrientedMfld.euclidean 2)) planeDiffeomorph fun x => by
      have h := Manifold.CarriesOrientation.id (E := EuclideanSpace ℝ (Fin 2))
        ((Manifold.Orientation.euclidean 2).toFun 0)
      rw [← mfderiv_modelDisk_toPlane x] at h
      exact h
  exact ⟨e⟩

/-- The image of a composite is the image of the image of the first morphism. -/
theorem range_comp_eq_image {X Y Z : Surface.{0} false} (i : X ⟶ Y) (f : Y ⟶ Z) :
    Set.range (Surface.Hom.toContinuousMap (i ≫ f)) =
      Surface.Hom.toContinuousMap f '' Set.range (Surface.Hom.toContinuousMap i) := by
  rw [Surface.Hom.toContinuousMap_comp]
  exact Set.range_comp (Surface.Hom.toContinuousMap f) (Surface.Hom.toContinuousMap i)

/-- An isomorphism of surfaces in front of a morphism does not change its image. -/
theorem range_isIso_comp {X Y Z : Surface.{0} false} (i : X ⟶ Y) [IsIso i] (f : Y ⟶ Z) :
    Set.range (Surface.Hom.toContinuousMap (i ≫ f)) =
      Set.range (Surface.Hom.toContinuousMap f) := by
  refine ((range_comp_eq_image i f).trans_subset (Set.image_subset_range _ _)).antisymm ?_
  have h := range_comp_eq_image (inv i) (i ≫ f)
  rw [IsIso.inv_hom_id_assoc] at h
  exact h.trans_subset (Set.image_subset_range _ _)

/-- An oriented manifold of dimension two is a disjoint union of discs exactly when it is, as a
surface, a disjoint union of disks without boundary. -/
theorem isDiskUnion_toSurface_iff (M : OrientedMfld 2) :
    (toSurface.obj M).IsDiskUnion false ↔ OrientedMfld.IsDiscUnion M := by
  obtain ⟨e⟩ := nonempty_planeIso
  constructor
  · rintro ⟨k, σ, φ, hσ, -, hd, hc⟩
    have hψ (a : Fin k) : ∃ ψ : OrientedMfld.euclidean 2 ⟶ M,
        Set.range ψ.1 = Set.range (Surface.Hom.toContinuousMap (φ a)) := by
      have h := Finset.mem_singleton.1 (hσ a)
      generalize φ a = g
      revert g
      rw [h]
      intro g
      obtain ⟨ψ, hψ⟩ := (bijective_toSurface_map (OrientedMfld.euclidean 2) M).2 (e.inv ≫ g)
      refine ⟨ψ, ?_⟩
      rw [← range_isIso_comp e.inv g]
      exact congrArg (fun f => Set.range (Surface.Hom.toContinuousMap f)) hψ
    choose ψ hψ using hψ
    refine ⟨k, ψ, fun a b hab => ?_, (Set.iUnion_congr hψ).trans hc⟩
    have h := hd hab
    simp only [Function.onFun, ← hψ] at h
    exact h
  · rintro ⟨k, ι, hd, hc⟩
    have h (a : Fin k) : Set.range (Surface.Hom.toContinuousMap (e.hom ≫ toSurface.map (ι a))) =
        Set.range (ι a).1 := range_isIso_comp e.hom _
    refine ⟨k, fun _ => ∅, fun a => e.hom ≫ toSurface.map (ι a),
      fun _ => Finset.mem_singleton_self _, fun _ => trivial, fun a b hab => ?_,
      (Set.iUnion_congr h).trans hc⟩
    have h' := hd hab
    simp only [← h] at h'
    exact h'

/-- A surjective morphism of oriented surfaces is an isomorphism. -/
theorem isIso_of_range_eq_univ {X Y : Surface.{0} false} (f : X ⟶ Y)
    (hf : Set.range (Surface.Hom.toContinuousMap f) = Set.univ) : IsIso f := by
  obtain ⟨j, hj⟩ := Surface.exists_comp_eq_of_range_subset f (𝟙 Y)
    (hf.symm ▸ Set.subset_univ _)
  refine ⟨j, Subtype.ext (ContinuousMap.ext fun x => ?_), hj⟩
  refine (Surface.Hom.isEmbedding f).1 ?_
  exact congrArg (fun g : Y ⟶ Y =>
    Surface.Hom.toContinuousMap g (Surface.Hom.toContinuousMap f x)) hj

/-- Two oriented manifolds embedded in a surface with disjoint images are embedded in it as a
disjoint union. -/
theorem exists_toSurface_tensor {M N : OrientedMfld 2} {S : Surface.{0} false}
    (f : toSurface.obj M ⟶ S) (g : toSurface.obj N ⟶ S)
    (h : Disjoint (Set.range (Surface.Hom.toContinuousMap f))
      (Set.range (Surface.Hom.toContinuousMap g))) :
    ∃ k : toSurface.obj (MonoidalCategoryStruct.tensorObj M N) ⟶ S,
      Set.range (Surface.Hom.toContinuousMap k) =
        Set.range (Surface.Hom.toContinuousMap f) ∪ Set.range (Surface.Hom.toContinuousMap g) := by
  obtain ⟨A, l, r, -, -, -, -, hA, -, hex⟩ :=
    Surface.exists_isBinaryDisjointUnion (toSurface.obj M) (toSurface.obj N)
  obtain ⟨hinj, hdisj, hcover, -, -⟩ := OrientedMfld.isBinaryDisjointUnion M N
  obtain ⟨e, hl, hr⟩ := hex _ (toSurface.map (OrientedMfld.inl M N))
    (toSurface.map (OrientedMfld.inr M N)) hinj.1 hinj.2 hdisj
  obtain ⟨k, rfl, rfl⟩ := hex S f g (Surface.Hom.isEmbedding f).1 (Surface.Hom.isEmbedding g).1 h
  have : IsIso e := isIso_of_range_eq_univ e <| Set.univ_subset_iff.1 <| by
    refine Eq.trans_subset (Eq.symm hcover) (Set.union_subset ?_ ?_)
    · have h1 := range_comp_eq_image l e
      rw [hl] at h1
      exact h1.trans_subset (Set.image_subset_range _ _)
    · have h1 := range_comp_eq_image r e
      rw [hr] at h1
      exact h1.trans_subset (Set.image_subset_range _ _)
  refine ⟨inv e ≫ k, (range_isIso_comp _ _).trans ?_⟩
  rw [range_comp_eq_image, range_comp_eq_image, ← Set.image_union]
  exact Set.image_univ.symm.trans (congrArg _ hA.symm)

/-- Discs embedded in a surface with disjoint images make up an oriented manifold embedded in
it. -/
theorem exists_toSurface_cover {S : Surface.{0} false} :
    ∀ (k : ℕ) (φ : Fin k → (toSurface.obj (OrientedMfld.euclidean 2) ⟶ S)),
      Pairwise (Function.onFun Disjoint fun a => Set.range (Surface.Hom.toContinuousMap (φ a))) →
      ∃ M : OrientedMfld 2, OrientedMfld.IsDiscUnion M ∧ ∃ g : toSurface.obj M ⟶ S,
        Set.range (Surface.Hom.toContinuousMap g) =
          ⋃ a, Set.range (Surface.Hom.toContinuousMap (φ a))
  | 0, φ, _ => by
    obtain ⟨M, hM, hempty, -⟩ := OrientedMfld.exists_empty 2
    have : IsEmpty (toSurface.obj M) := hempty
    obtain ⟨u⟩ := Surface.nonempty_unique_hom_of_isEmpty (toSurface.obj M) S
    exact ⟨M, hM, u.default, by rw [Set.range_eq_empty, Set.iUnion_of_empty]⟩
  | k + 1, φ, h => by
    obtain ⟨M, hM, g, hg⟩ := exists_toSurface_cover k (fun a => φ a.castSucc)
      fun a b hab => h fun e => hab (Fin.castSucc_injective k e)
    obtain ⟨f, hf⟩ := exists_toSurface_tensor g (φ (Fin.last k)) <| by
      rw [hg, Set.disjoint_iUnion_left]
      exact fun a => h (Fin.castSucc_lt_last a).ne
    refine ⟨MonoidalCategoryStruct.tensorObj M (OrientedMfld.euclidean 2),
      OrientedMfld.isDiscUnion_tensor hM (Disc.euclidean 2).property, f, ?_⟩
    rw [hf, hg]
    ext x
    simp only [Set.mem_union, Set.mem_iUnion]
    exact (Fin.exists_fin_succ' (P := fun a =>
      x ∈ Set.range (Surface.Hom.toContinuousMap (φ a)))).symm

/-- Every disjoint union of disks without boundary is, up to isomorphism, a disjoint union of discs
among the oriented manifolds. -/
theorem exists_iso_toSurface {S : Surface.{0} false} (hS : S.IsDiskUnion false) :
    ∃ M : OrientedMfld 2, OrientedMfld.IsDiscUnion M ∧ Nonempty (toSurface.obj M ≅ S) := by
  obtain ⟨e⟩ := nonempty_planeIso
  obtain ⟨k, σ, φ, hσ, -, hd, hc⟩ := hS
  obtain rfl : σ = fun _ => ∅ := funext fun a => Finset.mem_singleton.1 (hσ a)
  have h (a : Fin k) := range_isIso_comp e.inv (φ a)
  obtain ⟨M, hM, g, hg⟩ := exists_toSurface_cover k (fun a => e.inv ≫ φ a) fun a b hab => by
    have h' := hd hab
    simp only [Function.onFun, ← h] at h'
    exact h'
  have := isIso_of_range_eq_univ g (hg.trans ((Set.iUnion_congr h).trans hc))
  exact ⟨M, hM, ⟨asIso g⟩⟩

open ChainFactorization InfinityCat in
/-- The map from the symmetric monoidal ∞-category of oriented manifolds of dimension two to that
of oriented surfaces. -/
def mfldOpToSurface : (OrientedMfld.mfldOp 2).1 ⟶ (Mfld2Op.{0} false).1 :=
  operadicNerveMap (U := OrientedMfld.points 2) (U' := Surface.forget.{0} false) (G := toSurface)
    (hC := OrientedMfld.continuous_comp) (hC' := Surface.continuous_comp.{0} false)
    ⟨fun _ h => h, fun _ _ h => h⟩ continuous_toSurface_map

/-- The map lies over the nerve of pointed finite sets. -/
theorem mfldOpToSurface_comp_proj :
    mfldOpToSurface ≫ (Mfld2Op.{0} false).2 = (OrientedMfld.mfldOp 2).2 :=
  ChainFactorization.operadicNerveMap_comp_proj _ _

/-- The discs among the oriented manifolds of dimension two are the disks without boundary among
the oriented surfaces. -/
theorem discOp_eq_preimage :
    OrientedMfld.discOp 2 = (Disk2Op.{0} false false).preimage mfldOpToSurface := by
  ext Δ x
  refine forall_congr' fun v => ?_
  rw [← NatTrans.naturality_apply mfldOpToSurface v.op x]
  exact forall_congr' fun i => (isDiskUnion_toSurface_iff _).symm

end SharedLemmasB.SurfaceDiscs
