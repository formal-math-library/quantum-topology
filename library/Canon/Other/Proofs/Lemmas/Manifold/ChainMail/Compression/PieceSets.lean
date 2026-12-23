import Canon.Other.Proofs.Lemmas.Knot.SphereChart
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Compression.Bands
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Compression.CellChart
import Canon.Other.Proofs.Lemmas.Manifold.OrientedSphereThree
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Smoothing.Basic
import Canon.Other.Proofs.Manifold.Oriented

/-!
# The three pieces of a compressed chain mail surgery

The first piece is the part of the triangulated manifold up to height `1/2` with the handles of the
edges, the second the layer between the heights `2/5` and `1/2` with both families of handles, and
the third what the placed sublevel set of height `2/5` leaves of the sphere, with the placed handles
of the triangles.

## Main definitions

* `Canon.ChainMail.firstPiece`, `secondPiece`, `thirdPiece`

## Main results

* `Canon.ChainMail.isOpen_image_sphereMap`: a placement in the sphere is open below height `2/3`.
-/

open Set
open scoped Manifold

noncomputable section

namespace Canon.ChainMail

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}
  {L : SpatialFramedLink}

variable (T) in
/-- The sublevel set of height `1/2` with the handles of the edges. -/
def firstPiece : Set (Space T) := lowSet T (1 / 2) ∪ ⋃ e, handle T (Sum.inl e)

variable (T) in
/-- The layer between the heights `2/5` and `1/2` with the handles of the rings. -/
def secondPiece : Set (Space T) := slab T (2 / 5) (1 / 2) ∪ ⋃ c, ringHandle T c

/-- The complement of the placed open sublevel set of height `2/5`, with the placed handles of the
triangles. -/
def thirdPiece (P : Placement T L) : Set SphereThree :=
  (sphereMap P '' {x | height x < 2 / 5})ᶜ ∪ ⋃ s, sphereMap P '' triangleBelow T s

/-- A point of height under `2/3` lies in the domain of the placement. -/
theorem mem_lowSet_of_height_lt [Nontrivial V] {c : ℝ} (hc : c ≤ 2 / 3) {x : Space T}
    (h : height x < c) : x ∈ lowSet T (2 / 3) :=
  (mem_lowSet_iff_cutHeight (by norm_num) x).2 (h.le.trans hc)

/-- The placement in the sphere carries open sets below height `1/2` to open sets, as there a
cell chart makes the complex a manifold. -/
theorem isOpen_image_sphereMap_of_lt_half [Nontrivial V] (P : Placement T L)
    {M : ClosedOrientedManifold 3} {h : Space T → M.carrier} (hh : IsCellChart h)
    {U : Set (Space T)} (hU : IsOpen U) (hsub : ∀ x ∈ U, height x < 1 / 2) :
    IsOpen (sphereMap P '' U) := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, -⟩
  · simp
  have : Nonempty (Space T) := ⟨x₀⟩
  have : Nonempty M.carrier := ⟨h x₀⟩
  have hoff : U ⊆ offCells T := fun x hx => mem_offCells_of_height_lt (hsub x hx)
  have hlow : U ⊆ lowSet T (2 / 3) := fun x hx =>
    mem_lowSet_of_height_lt (by norm_num : (1 : ℝ) / 2 ≤ 2 / 3) (hsub x hx)
  have hg : LeftInvOn (Function.invFunOn h (offCells T)) h (offCells T) :=
    hh.injOn.leftInvOn_invFunOn
  obtain ⟨hc, hi⟩ := hh.continuousOn_injOn_comp hg hoff
    ((continuousOn_sphereMap (P := P)).mono hlow) ((injOn_sphereMap (P := P)).mono hlow)
  obtain ⟨e, hes, hef⟩ := PLSmoothing.exists_openPartialHomeomorph_of_injOn (n := 3)
    (X := M.carrier) (Y := SphereThree)
    (fun y => by rw [manifoldInterior_eq_univ_of_chartedSpace]; exact mem_univ y)
    (fun y => by rw [manifoldInterior_eq_univ_of_chartedSpace]; exact mem_univ y)
    (hh.isOpen_image hU hoff) hc hi
  have himage : sphereMap P '' U = e '' e.source := by
    rw [hef, hes, image_image]
    exact image_congr fun x hx => congrArg (sphereMap P) (hg (hoff hx)).symm
  rw [himage, e.image_source_eq_target]
  exact e.open_target

/-- The placement in the sphere carries open sets below height `2/3` to open sets: a shift of
the height lowers a layer of such points below height `1/2`. -/
theorem isOpen_image_sphereMap [Nontrivial V] (P : Placement T L) {M : ClosedOrientedManifold 3}
    {h : Space T → M.carrier} (hh : IsCellChart h) {U : Set (Space T)} (hU : IsOpen U)
    (hsub : ∀ x ∈ U, height x < 2 / 3) : IsOpen (sphereMap P '' U) := by
  let B : Set (Space T) := {x | 1 / 5 < height x ∧ height x < 2 / 3}
  let B' : Set (Space T) := {x | 3 / 20 < height x ∧ height x < 1 / 2}
  have hsplit : U = U ∩ {x | height x < 2 / 5} ∪ U ∩ B := Subset.antisymm (fun x hx => by
    by_cases hx' : height x < 2 / 5
    · exact Or.inl ⟨hx, hx'⟩
    · exact Or.inr ⟨hx, by linarith, hsub x hx⟩) (union_subset inter_subset_left inter_subset_left)
  rw [hsplit, image_union]
  refine (isOpen_image_sphereMap_of_lt_half P hh
    (hU.inter (isOpen_lt continuous_height continuous_const)) fun x hx =>
      lt_trans hx.2 (by norm_num)).union ?_
  -- the layer is lowered by the factor `3/4`
  set S : Space T → Space T := levelShift fun h => 3 / 4 * h
  set S' : Space T → Space T := levelShift fun h => 4 / 3 * h
  have hS : ∀ x ∈ B, height (S x) = 3 / 4 * height x ∧ S' (S x) = x := fun x hx =>
    ⟨height_levelShift (by linarith [hx.1]) (by linarith [hx.2]) (by linarith [hx.1])
      (by linarith [hx.2]),
    levelShift_levelShift (by linarith [hx.1]) (by linarith [hx.2]) (by linarith [hx.1])
      (by linarith [hx.2]) (by ring)⟩
  have hS' : ∀ x ∈ B', height (S' x) = 4 / 3 * height x ∧ S (S' x) = x := fun x hx =>
    ⟨height_levelShift (by linarith [hx.1]) (by linarith [hx.2]) (by linarith [hx.1])
      (by linarith [hx.2]),
    levelShift_levelShift (by linarith [hx.1]) (by linarith [hx.2]) (by linarith [hx.1])
      (by linarith [hx.2]) (by ring)⟩
  have hB' : IsOpen B' := (isOpen_lt continuous_const continuous_height).inter
    (isOpen_lt continuous_height continuous_const)
  have hc' : ContinuousOn S' B' := (continuousOn_levelShift (a := 3 / 20) (b := 1 / 2)
    (by norm_num) (by norm_num) (φ := fun h => 4 / 3 * h) (continuousOn_const.mul continuousOn_id)
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).mono fun x hx => ⟨hx.1.le, hx.2.le⟩
  have hopen : IsOpen (S '' (U ∩ B)) := by
    have e : S '' (U ∩ B) = B' ∩ S' ⁻¹' U := by
      ext y
      constructor
      · rintro ⟨x, ⟨hxU, hx⟩, rfl⟩
        exact ⟨⟨by rw [(hS x hx).1]; linarith [hx.1], by rw [(hS x hx).1]; linarith [hx.2]⟩,
          by rw [mem_preimage, (hS x hx).2]; exact hxU⟩
      · rintro ⟨hy, hyU⟩
        exact ⟨S' y, ⟨hyU, by rw [(hS' y hy).1]; linarith [hy.1],
          by rw [(hS' y hy).1]; linarith [hy.2]⟩, (hS' y hy).2⟩
    rw [e]
    exact hc'.isOpen_inter_preimage hB' hU
  -- invariance of domain carries the lowered layer back
  rcases (U ∩ B).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
  · simp [he]
  have : Nonempty (Space T) := ⟨x₀⟩
  have : Nonempty M.carrier := ⟨h x₀⟩
  have hoff : S '' (U ∩ B) ⊆ offCells T := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_offCells_of_height_lt (by rw [(hS x hx.2).1]; linarith [hx.2.2])
  have hsub' : S '' (U ∩ B) ⊆ B' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨by rw [(hS x hx.2).1]; linarith [hx.2.1], by rw [(hS x hx.2).1]; linarith [hx.2.2]⟩
  have hmaps : MapsTo S' (S '' (U ∩ B)) (lowSet T (2 / 3)) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [(hS x hx.2).2]
    exact mem_lowSet_of_height_lt le_rfl hx.2.2
  have hg : LeftInvOn (Function.invFunOn h (offCells T)) h (offCells T) :=
    hh.injOn.leftInvOn_invFunOn
  obtain ⟨hc, hi⟩ := hh.continuousOn_injOn_comp hg hoff
    (φ := sphereMap P ∘ S') ((continuousOn_sphereMap (P := P)).comp (hc'.mono hsub') hmaps)
    ((injOn_sphereMap (P := P)).comp
      (fun x hx y hy e => by rw [← (hS' x (hsub' hx)).2, e, (hS' y (hsub' hy)).2]) hmaps)
  obtain ⟨e, hes, hef⟩ := PLSmoothing.exists_openPartialHomeomorph_of_injOn (n := 3)
    (X := M.carrier) (Y := SphereThree)
    (fun y => by rw [manifoldInterior_eq_univ_of_chartedSpace]; exact mem_univ y)
    (fun y => by rw [manifoldInterior_eq_univ_of_chartedSpace]; exact mem_univ y)
    (hh.isOpen_image hopen hoff) hc hi
  have himage : sphereMap P '' (U ∩ B) = e '' e.source := by
    rw [hef, hes, image_image, image_image]
    refine image_congr fun x hx => ?_
    show _ = sphereMap P (S' (Function.invFunOn h (offCells T) (h (S x))))
    rw [hg (hoff (mem_image_of_mem S hx)), (hS x hx.2).2]
  rw [himage, e.image_source_eq_target]
  exact e.open_target

end Canon.ChainMail

end
