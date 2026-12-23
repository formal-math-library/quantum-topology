import Canon.CobordismSingularities.Datum
import Canon.Lemmas.Supplements.CobordismAction.PictureFrames
import Canon.Lemmas.Supplements.CobordismAction.Proofs.BaseChangeStratum

/-!
# Cutting singularities out of bordisms along their pictures

Let the strand region of a cell be given as a manifold with singularities of a datum `X`: its strata
are framed relations between positions and points of the region, constant near the first two slabs,
with the cones of the datum.  Then the singularities can be cut out of every framed bordism with a
picture to the cell.  The framing of the bordism is moved until it follows the picture, and the
strata are the base changes of those of the region.  This is a strict map of `Γ`-objects.

## Main definitions

* `Supplements.RegionModel J X`: the region of `J` as a manifold with singularities of `X`.
* `Supplements.RegionModel.cut`: the map from bordisms with pictures to bordisms of `X`.
-/

open CategoryTheory Bundle Function HigherBord HigherFusion CobordismSingularities
  CobordismSingularities.Collar
open scoped Matrix

noncomputable section

namespace Supplements

/-- A manifold with singularities of the datum `X` over the strand region of the cell `J`: the
strata are framed relations between positions in `ℝ^dim` and the points of the region, constant
outside of a core, with the cones of the datum. -/
structure RegionModel (J : Cell) {k : ℕ} (X : SingularityDatum 3 k) where
  /-- How the framings of bordisms follow their pictures. -/
  motion : FrameMotion J
  /-- The part of the region outside of which nothing changes. -/
  core : Set (Fin 3 → ℝ)
  /-- The number of the coordinates of the positions. -/
  dim : ℕ
  /-- The coordinates in which the positions of the bordisms are placed. -/
  place : ℕ → ℕ
  /-- The doubles of the strata. -/
  points (j : Fin (k + 1)) : Set (Total dim 3 J.dim)
  /-- The graphs of the framings of the strata. -/
  graph (j : Fin (k + 1)) : Set (X.toShape.Graph j J.dim)
  /-- The radial coordinates are among those of the positions. -/
  le_dim : k ≤ dim
  /-- Different coordinates of the bordisms have different places. -/
  place_injective : place.Injective
  /-- These places are behind the coordinates of the positions. -/
  dim_le_place : ∀ p, dim ≤ place p
  /-- Every stratum may use these places. -/
  dvd_place : ∀ p, 2 ^ k ∣ place p - k + 1
  /-- The doubles are given by equations. -/
  isPictureRelation : ∀ j, IsPictureRelation J OrderHom.id core (points j) (dim + j)
  /-- The doubles are symmetric in the radial coordinates of greater codimension. -/
  isWallSymmetric : ∀ j : Fin (k + 1), IsWallSymmetric (points j) (k - j)
  /-- The strata are framed. -/
  isFramedRegion : ∀ j : Fin (k + 1), IsFramedRegion (points j) (k - j) (graph j)
  /-- Outside of the core the framings do not depend on the point of the region. -/
  constant : ∀ j, ∀ z ∈ graph j, z.1.1.2.1 ∉ core → ∀ q ∉ core,
    (((z.1.1.1, (q, z.1.1.2.2)), z.1.2), z.2) ∈ graph j
  /-- Where the framings do not follow the pictures the strata do not depend on the point of the
  region, and where they follow them in the first two coordinates alone the strata do not depend on
  the last one. -/
  adapted : ∀ j, ∀ e ∈ points j, (∀ w, (0, w) ∈ verticalSpace (points j) e) ∨
    motion.time e.2 = 0 ∧
      ((0, Pi.single 2 1) ∈ verticalSpace (points j) e ∨ motion.factor e.2 = 0)
  /-- The strata use the coordinates that their codimension allows. -/
  coords : ∀ j, ∀ z ∈ graph j, ∀ p ∉ stratumCoords k (j : ℕ), z.1.1.1 p = 0 ∧ z.1.2.1 p = 0
  /-- Over the region of the strands, and where nothing changes, the strata are products with the
  cones on the links near the radial coordinate zero. -/
  cones : ∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)), ∃ ε : ℝ, 0 < ε ∧
    ∀ z : X.toShape.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) J.dim,
      z.1.1.2 ∈ J.tubeSpace ∨ z.1.1.2.1 ∉ core → z.1.1.1 (radialCoord k i) < ε →
        (z ∈ graph (j.castLE (Nat.succ_le_succ i.isLt.le)) ↔
          z ∈ X.toShape.coneGraph i j (graph i.succ))

namespace RegionModel

variable {J : Cell} {k₀ : ℕ} {X : SingularityDatum 3 k₀} (R : RegionModel J X) {m m' l l' : ℕ}
  {k k' : Fin 3 → ℕ}

/-- The bordisms of which the model takes the base change: the framings follow the pictures. -/
def follow (q : PictureTuple J m k l) : PictureTuple J m k l :=
  q.reframe R.motion (ContinuousMap.const _ 1)

/-- The pictures that the framings follow are adapted to the strata of the model. -/
theorem isAdapted_follow (q : PictureTuple J m k l) (j : Fin (k₀ + 1)) (β : Fin m) :
    IsAdapted (Total.map q.1.1 ⁻¹' R.points j) ((R.follow q).1.2.2 β) := by
  intro z hz y hy w
  rw [(R.isPictureRelation j).verticalSpace_preimage q.1.1 hy]
  rcases R.adapted j _ hy with h | ⟨ht, h | hf⟩
  · exact h _
  · have hw : z.2.2 0 *ᵥ w - w = (z.2.2 0 *ᵥ w - w) 2 • Pi.single 2 1 := by
      funext i
      by_cases hi : i = 2
      · subst hi
        simp
      · have h₀ : (z.2.2 0 *ᵥ w) i = w i :=
          (congrArg (· ⬝ᵥ w) (PictureTuple.reframe_apply_of_ne R.motion hz ht hi 0)).trans
            (congrFun (Matrix.one_mulVec w) i)
        simp [h₀, hi]
    rw [hw]
    have := (verticalSpace (R.points j) _).smul_mem ((z.2.2 0 *ᵥ w - w) 2) h
    rwa [Prod.smul_mk, smul_zero] at this
  · rw [PictureTuple.reframe_eq_one R.motion hz ht hf, ContinuousMap.one_apply, Matrix.one_mulVec,
      sub_self]
    exact Submodule.zero_mem _

/-- The strata of a bordism with its singularities cut out. -/
def cutGraph (q : PictureTuple J m k l) (j : Fin (k₀ + 1)) (β : Fin m) :
    Set (X.toShape.Graph j l) :=
  baseChange R.place R.core (GraphInf.map q.1.1 ⁻¹' R.graph j) ((R.follow q).1.2.1.1.2 β)
    ((R.follow q).1.2.2 β)

/-- The strata of a bordism with its singularities cut out form a bordism with singularities. -/
theorem isTuple_cutGraph (q : PictureTuple J m k l) :
    X.toShape.IsTuple q.1.2.1.1.1 (R.cutGraph q) := by
  have hk : k₀ ≤ 3 := X.length_le
  refine ⟨fun j => ?_, ?_, X.toShape_isLink, hk⟩
  · exact isStratum_baseChange ((R.isPictureRelation j).preimage q.1.1)
      (by have := j.isLt; omega) (fun x hx i hi => R.isWallSymmetric j _ hx i hi)
      ((Nat.sub_le _ _).trans R.le_dim)
      ((R.isFramedRegion j).preimage q.1.1 fun x hx =>
        (R.isPictureRelation j).verticalSpace_preimage q.1.1 hx)
      (fun z hz hzC q hq => R.constant j _ hz hzC q hq) R.place_injective R.dim_le_place
      (R.follow q).1.2.1 (R.follow q).2 (R.isAdapted_follow q j)
  · refine hasCones_baseChange (U := fun j => GraphInf.map q.1.1 ⁻¹' R.graph j)
      (R := {y | (y.1, ExtSimplex.map q.1.1 y.2) ∈ J.tubeSpace ∨ y.1 ∉ R.core}) _
      (fun p => ⟨R.le_dim.trans (R.dim_le_place p), R.dvd_place p⟩)
      (fun j z hz p hp => R.coords j _ hz p hp) (fun i j => ?_) fun β z _ y hy =>
        hy.imp (fun ⟨_, hB⟩ => ((R.follow q).2 β).mapsTo _ hB) And.right
    obtain ⟨ε, hε, h⟩ := R.cones i j
    refine ⟨ε, hε, fun z hzR hz => ?_⟩
    rw [SingularityShape.coneGraph_preimage]
    exact h _ hzR hz

/-- The bordism with singularities that are cut out of a bordism along its picture. -/
def cutTuple (q : PictureTuple J m k l) : X.toShape.Tuple m k l :=
  ⟨(q.1.2.1.1.1, R.cutGraph q), R.isTuple_cutGraph q⟩

/-- Where the strata of the model are products with cones, those of a bordism with its singularities
cut out are. -/
theorem mem_cutTuple_iff_coneGraph {i : Fin k₀} {j : Fin ((i : ℕ) + 1)} {ε : ℝ}
    (h : ∀ z : X.toShape.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) J.dim,
      z.1.1.2 ∈ J.tubeSpace ∨ z.1.1.2.1 ∉ R.core → z.1.1.1 (radialCoord k₀ i) < ε →
        (z ∈ R.graph (j.castLE (Nat.succ_le_succ i.isLt.le)) ↔
          z ∈ X.toShape.coneGraph i j (R.graph i.succ))) (q : PictureTuple J m k l) (β : Fin m)
    {z : X.toShape.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l}
    (hz : z.1.1.1 (radialCoord k₀ i) < ε) :
    z ∈ (R.cutTuple q).1.2 (j.castLE (Nat.succ_le_succ i.isLt.le)) β ↔
      z ∈ X.toShape.coneGraph i j ((R.cutTuple q).1.2 i.succ β) := by
  refine mem_baseChange_iff_coneGraph (U := fun j => GraphInf.map q.1.1 ⁻¹' R.graph j)
    (R := {y | (y.1, ExtSimplex.map q.1.1 y.2) ∈ J.tubeSpace ∨ y.1 ∉ R.core})
    (fun p => R.le_dim.trans (R.dim_le_place p)) (fun z hzR hz => ?_)
    (fun z _ y hy => hy.imp (fun ⟨_, hB⟩ => ((R.follow q).2 β).mapsTo _ hB) And.right) hz
  rw [SingularityShape.coneGraph_preimage]
  exact h _ hzR hz

/-- Following the pictures commutes with the spatial structure maps. -/
theorem follow_spatial (f : Fin (l' + 1) →o Fin (l + 1)) (q : PictureTuple J m k l) :
    R.follow (q.spatial f) = (R.follow q).spatial f :=
  (PictureTuple.reframe_spatial R.motion (ContinuousMap.const _ 1) f q).symm

/-- Cutting out the singularities commutes with the spatial structure maps. -/
theorem cutTuple_spatial (f : Fin (l' + 1) →o Fin (l + 1)) (q : PictureTuple J m k l) :
    R.cutTuple (q.spatial f) = (R.cutTuple q).spatial f := by
  refine Subtype.ext (Prod.ext rfl (funext fun j => funext fun β => ?_))
  change baseChange _ _ (GraphInf.map (q.1.1 ∘ f) ⁻¹' R.graph j)
    ((R.follow (q.spatial f)).1.2.1.1.2 β) ((R.follow (q.spatial f)).1.2.2 β) =
      GraphInf.map f ⁻¹' R.cutGraph q j β
  rw [R.follow_spatial, cutGraph, ← baseChange_preimage]
  congr 1
  ext z
  rw [Set.mem_preimage, GraphInf.map_comp]
  rfl

/-- Cutting out the singularities commutes with the simplicial structure maps. -/
theorem cutTuple_reindex (g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1))
    (q : PictureTuple J m k l) : R.cutTuple (q.reindex g) = (R.cutTuple q).reindex g := by
  refine Subtype.ext (Prod.ext rfl (funext fun j => funext fun β => ?_))
  change R.cutGraph (q.reindex g) j β = R.cutGraph q j β ∩ _
  rw [cutGraph, follow, ← PictureTuple.reframe_reindex]
  exact baseChange_inter _

/-- Cutting out the singularities commutes with the action of pointed maps. -/
theorem cutTuple_gamma (f : Fin (m + 1) → Fin (m' + 1)) (q : PictureTuple J m k l) :
    R.cutTuple (q.gamma f) = (R.cutTuple q).gamma f := by
  refine Subtype.ext (Prod.ext rfl (funext fun j => funext fun b => ?_))
  change R.cutGraph (q.gamma f) j b = _
  rw [cutGraph, follow, ← PictureTuple.reframe_gamma]
  exact baseChange_gamma (R.follow q) f b

/-- **The map that cuts singularities out of framed bordisms along their pictures.** -/
def cut : pictureGamma J ⟶ X.bord where
  app m :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom R.cutTuple
          naturality := fun L L' f => by
            ext q : 3
            exact R.cutTuple_spatial f.unop.toOrderHom q }
      naturality := fun K K' g => by
        ext L q : 4
        exact R.cutTuple_reindex (fun i => (g.unop i).toOrderHom) q }
  naturality m m' f := by
    ext K L q : 6
    exact R.cutTuple_gamma f.hom.toFun q

end RegionModel

end Supplements
