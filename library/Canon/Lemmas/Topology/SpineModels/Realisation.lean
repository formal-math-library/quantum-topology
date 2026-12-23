/-
Finite abstract complexes realised on the basis vectors of a function space.
-/
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary
import Canon.Lemmas.SimplicialComplex.SquareCircle
import Canon.Lemmas.SimplicialComplex.LinearImage

/-!
# Realisations in a function space

The standard realisation of an abstract complex on a finite type `ι`, moved to the normed space
`ι → ℝ`: its points are the weights with sum `1` supported on a face.  Its boundary is the
realisation of the abstract boundary.

This file contains lemmas and auxiliary definitions.
-/

noncomputable section

open Set Geometry

namespace SpineModels

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- The coercion of weights to functions is injective on every set. -/
theorem injOn_lcoeFun (s : Set (ι →₀ ℝ)) :
    InjOn (Finsupp.lcoeFun : (ι →₀ ℝ) →ₗ[ℝ] ι → ℝ) s :=
  fun _ _ _ _ h => DFunLike.coe_injective h

/-- The realisation of `P` in `ι → ℝ`. -/
def realise (P : PreAbstractSimplicialComplex ι) : SimplicialComplex ℝ (ι → ℝ) :=
  (SimplicialComplex.onFinsupp (𝕜 := ℝ) P).imageOfInjOn Finsupp.lcoeFun (injOn_lcoeFun _)

/-- The point of `ι → ℝ` for the label `i`. -/
def corner (i : ι) : ι → ℝ :=
  Pi.single i 1

omit [Fintype ι] in
/-- Different labels have different points. -/
theorem corner_injective : Function.Injective (corner : ι → ι → ℝ) := fun i j h => by
  by_contra hij
  have := congrFun h i
  simp [corner, hij] at this

/-- The faces of the realisation are the sets of points of the faces. -/
theorem mem_faces_realise_iff {P : PreAbstractSimplicialComplex ι} {t : Finset (ι → ℝ)} :
    t ∈ (realise P).faces ↔ ∃ a ∈ P.faces, a.image corner = t := by
  have key : ∀ a : Finset ι, (a.image fun i => Finsupp.single i (1 : ℝ)).image
      (Finsupp.lcoeFun : (ι →₀ ℝ) →ₗ[ℝ] ι → ℝ) = a.image corner := fun a => by
    rw [Finset.image_image]
    exact Finset.image_congr fun i _ => Finsupp.single_eq_pi_single i 1
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨a, ha, rfl⟩ := SimplicialComplex.exists_image_single_eq_of_mem_faces_onFinsupp hs
    exact ⟨a, ha, (key a).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, (SimplicialComplex.image_single_mem_faces_onFinsupp P a).2 ha, key a⟩

/-- A set of points of labels is a face exactly when the labels form one. -/
theorem image_corner_mem_faces_iff {P : PreAbstractSimplicialComplex ι} {a : Finset ι} :
    a.image corner ∈ (realise P).faces ↔ a ∈ P.faces := by
  rw [mem_faces_realise_iff]
  exact ⟨fun ⟨b, hb, he⟩ => Finset.image_injective corner_injective he ▸ hb,
    fun h => ⟨a, h, rfl⟩⟩

/-- The realisation of a finite complex has finitely many faces. -/
theorem finite_faces_realise (P : PreAbstractSimplicialComplex ι) : (realise P).faces.Finite :=
  ((finite_univ (α := Finset ι)).image fun a => a.image corner).subset fun t ht => by
    obtain ⟨a, -, rfl⟩ := mem_faces_realise_iff.1 ht
    exact ⟨a, mem_univ a, rfl⟩

/-- The weights in the realisation: nonnegative, of sum `1`, supported on a face. -/
theorem mem_space_realise_iff {P : PreAbstractSimplicialComplex ι} {x : ι → ℝ} :
    x ∈ (realise P).space ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧
      (Finset.univ.filter fun i => x i ≠ 0) ∈ P.faces := by
  rw [realise, SimplicialComplex.space_imageOfInjOn]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨h0, h1, hs⟩ := (SimplicialComplex.mem_space_onFinsupp_iff_sum P y).1 hy
    refine ⟨h0, h1, ?_⟩
    convert hs using 1
    ext i
    exact ⟨fun h => Finsupp.mem_support_iff.2 (Finset.mem_filter.1 h).2,
      fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, Finsupp.mem_support_iff.1 h⟩⟩
  · rintro ⟨h0, h1, hs⟩
    refine ⟨Finsupp.equivFunOnFinite.symm x,
      (SimplicialComplex.mem_space_onFinsupp_iff_sum P _).2 ⟨h0, h1, ?_⟩, rfl⟩
    convert hs using 1
    ext i
    simp

/-- The subcomplex of the faces below a face with `n` labels that lies in exactly one face with
`n + 1` labels. -/
def freePart (P : PreAbstractSimplicialComplex ι) (n : ℕ) : PreAbstractSimplicialComplex ι where
  faces := {a | a ∈ P.faces ∧ ∃ u ∈ P.faces, a ⊆ u ∧ u.card = n ∧
    ∃! w, w ∈ P.faces ∧ u ⊆ w ∧ w.card = n + 1}
  isRelLowerSet_faces := fun _ ha => ⟨(P.isRelLowerSet_faces ha.1).1, fun _ hba hb =>
    ⟨(P.isRelLowerSet_faces ha.1).2 hba hb, ha.2.imp fun _ h =>
      ⟨h.1, Finset.Subset.trans hba h.2.1, h.2.2⟩⟩⟩

/-- The boundary of a realisation is the realisation of the free part. -/
theorem boundary_realise (P : PreAbstractSimplicialComplex ι) (n : ℕ) :
    (realise P).boundary n = realise (freePart P n) := by
  have card_image : ∀ a : Finset ι, (a.image corner).card = a.card := fun a =>
    Finset.card_image_of_injective _ corner_injective
  have sub : ∀ a b : Finset ι, a.image corner ⊆ b.image corner ↔ a ⊆ b := fun a b =>
    Finset.image_subset_image_iff corner_injective
  refine SimplicialComplex.ext (Set.ext fun t => ?_)
  constructor
  · rintro ⟨ht, u, hu, htu, hc, w, ⟨hw, huw, hwc⟩, huniq⟩
    obtain ⟨a, ha, rfl⟩ := mem_faces_realise_iff.1 ht
    obtain ⟨b, hb, rfl⟩ := mem_faces_realise_iff.1 hu
    obtain ⟨c, hcc, rfl⟩ := mem_faces_realise_iff.1 hw
    refine mem_faces_realise_iff.2 ⟨a, ⟨ha, b, hb, (sub a b).1 htu, by rwa [card_image] at hc, c,
      ⟨hcc, (sub b c).1 huw, by rwa [card_image] at hwc⟩, fun d hd => ?_⟩, rfl⟩
    exact Finset.image_injective corner_injective (huniq _
      ⟨image_corner_mem_faces_iff.2 hd.1, (sub b d).2 hd.2.1, by rw [card_image]; exact hd.2.2⟩)
  · intro ht
    obtain ⟨a, ⟨ha, b, hb, hab, hc, c, ⟨hcc, hbc, hcd⟩, huniq⟩, rfl⟩ :=
      mem_faces_realise_iff.1 ht
    refine ⟨image_corner_mem_faces_iff.2 ha, b.image corner, image_corner_mem_faces_iff.2 hb,
      (sub a b).2 hab, by rw [card_image, hc], c.image corner,
      ⟨image_corner_mem_faces_iff.2 hcc, (sub b c).2 hbc, by rw [card_image, hcd]⟩, ?_⟩
    rintro w ⟨hw, hbw, hwc⟩
    obtain ⟨d, hd, rfl⟩ := mem_faces_realise_iff.1 hw
    rw [huniq d ⟨hd, (sub b d).1 hbw, by rwa [card_image] at hwc⟩]

end SpineModels

end
