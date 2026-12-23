/-
Images of polyhedra and of plane slices of simplices are polyhedra of bounded size.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedralComplex

/-!
# Images as polyhedra

A continuous map with `K` pieces takes a simplex of space to as many simplices as a complex adapted
to the pieces has.  A simplex with four corners in any space is the image of one in space under an
affine map, and a plane slice of a simplex of space is triangulated by the signs of the functions
of the simplex and the plane, so the image of such a slice is a polyhedron of bounded size as well.

## Main results

* `LowDimensionalTopology.Tower.IsPolyhedronWith.image`: images of polyhedra.
* `LowDimensionalTopology.Tower.HasPiecesOn.isPolyhedronWith_image_slice`: images of slices of simplices.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {K t : ℕ}

/-- The hull of at most four points is a polyhedron of size one. -/
theorem isPolyhedronWith_convexHull_finset {u : Finset (EuclideanSpace ℝ (Fin 3))}
    (hne : u.Nonempty) (h4 : u.card ≤ 4) :
    IsPolyhedronWith 1 (convexHull ℝ (u : Set (EuclideanSpace ℝ (Fin 3)))) := by
  obtain ⟨f⟩ : Nonempty (u ↪ Fin 4) := Function.Embedding.nonempty_of_card_le (by simpa using h4)
  have : Nonempty u := hne.to_subtype
  convert isPolyhedronWith_convexHull fun j => (Function.invFun f j : u).1
  rw [show (fun j => (Function.invFun f j : u).1) = Subtype.val ∘ Function.invFun f from rfl,
    range_comp, (Function.invFun_surjective f.injective).range_eq, image_univ,
    Subtype.range_coe_subtype]
  rfl

/-- **Images of polyhedra.**  A continuous map with `K` pieces takes a polyhedron of size `t` to
one of size `(6 * K ^ 2 + 128 * t + 2) ^ 12`. -/
theorem IsPolyhedronWith.image {X : Set (EuclideanSpace ℝ (Fin 3))}
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hX : IsPolyhedronWith t X)
    (hg : HasPiecesOn K g X) (hc : ContinuousOn g X) :
    IsPolyhedronWith ((6 * K ^ 2 + 128 * t + 2) ^ 12) (g '' X) := by
  classical
  obtain ⟨T, hcard, hT, -, hun, -⟩ := hX.exists_complex_affine hg hc
  rw [hun, image_iUnion₂]
  refine ((IsPolyhedronWith.biUnion_finset T (B := 1)) fun u hu => ?_).mono
    ((mul_one _).trans_le (hcard.trans (le_of_eq ?_)))
  · obtain ⟨hne, h4, -, -, B, hB⟩ := hT u hu
    rw [hB.image_eq, B.image_convexHull, ← Finset.coe_image]
    exact isPolyhedronWith_convexHull_finset (hne.image B) (Finset.card_image_le.trans h4)
  · rw [finrank_euclideanSpace, Fintype.card_fin]
    ring

/-- Four points are the images of four points of space under an affine map. -/
theorem exists_affineMap_corners (Q : Fin 4 → U) :
    ∃ (α : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] U) (c : Fin 4 → EuclideanSpace ℝ (Fin 3)),
      α '' convexHull ℝ (range c) = convexHull ℝ (range Q) := by
  let α : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] U := (∑ j : Fin 3, LinearMap.smulRight
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap
      (Q j.succ - Q 0)).toAffineMap + AffineMap.const ℝ _ (Q 0)
  let c : Fin 4 → EuclideanSpace ℝ (Fin 3) := Fin.cons 0 fun j => EuclideanSpace.single j 1
  refine ⟨α, c, ?_⟩
  rw [α.image_convexHull, ← range_comp]
  congr 2
  funext i
  induction i using Fin.cases with
  | zero => simp [α, c]
  | succ j => simp [α, c, PiLp.single_apply, Finset.sum_ite_eq']

/-- **Slices of simplices.**  The part of a simplex of space in a plane is a polyhedron of size
`200 ^ 12`. -/
theorem isPolyhedronWith_slice (c : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ) :
    IsPolyhedronWith (200 ^ 12) (convexHull ℝ (range c) ∩ {x | f x = 0}) := by
  classical
  set S : Finset (EuclideanSpace ℝ (Fin 3)) := Finset.univ.image c
  obtain ⟨ψ, hψ⟩ := exists_hull_coords (S := S) (d := 4)
    (Finset.card_image_le.trans (Finset.card_fin 4).le)
  rw [show (S : Set (EuclideanSpace ℝ (Fin 3))) = range c by simp [S]] at hψ
  let φ := Sum.elim ψ fun _ : Unit => f
  set X := convexHull ℝ (range c) ∩ {x | f x = 0}
  have hX : IsSignClosed φ X := fun x hx y hy => by
    refine ⟨hψ x hx.1 y fun i => hy (.inl i), ?_⟩
    have h0 : SignType.sign (f x) = 0 := by rw [show f x = 0 from hx.2, sign_zero]
    rcases hy (.inr ()) with h | h
    · exact sign_eq_zero_iff.1 (h.trans h0)
    · exact sign_eq_zero_iff.1 h
  obtain ⟨T, hcard, hT, -, hsub⟩ := exists_sign_triangulation hX
    (((finite_range c).isCompact_convexHull ℝ).isBounded.subset inter_subset_left)
  have hun : X = ⋃ u ∈ T, convexHull ℝ (u : Set _) := by
    refine subset_antisymm (fun x hx => ?_) (iUnion₂_subset fun u hu => ?_)
    · obtain ⟨u, hu, -, hxu⟩ := (hsub X subset_rfl hX).2 x hx
      exact mem_iUnion₂.2 ⟨u, hu, hxu⟩
    · exact (hsub X subset_rfl hX).1 u hu (hT u hu).2.2.2.1
  rw [hun]
  refine ((IsPolyhedronWith.biUnion_finset T (B := 1)) fun u hu => ?_).mono
    ((mul_one _).trans_le (hcard.trans ?_))
  · refine isPolyhedronWith_convexHull_finset (hT u hu).1 ?_
    have h := (hT u hu).2.1.card_le_finrank_succ
    rw [Fintype.card_coe] at h
    exact h.trans (Nat.add_le_add_right ((Submodule.finrank_le _).trans
      finrank_euclideanSpace_fin.le) 1)
  · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, finrank_euclideanSpace]
    norm_num

/-- **Images of slices.**  A map with `K` pieces, continuous on the part of a simplex with four
corners in a hyperplane, takes it to a polyhedron of size
`(6 * K ^ 2 + 128 * 200 ^ 12 + 2) ^ 12`. -/
theorem HasPiecesOn.isPolyhedronWith_image_slice (Q : Fin 4 → U) (f : U →ᵃ[ℝ] ℝ)
    {g : U → EuclideanSpace ℝ (Fin 3)}
    (hg : HasPiecesOn K g (convexHull ℝ (range Q) ∩ {x | f x = 0}))
    (hc : ContinuousOn g (convexHull ℝ (range Q) ∩ {x | f x = 0})) :
    IsPolyhedronWith ((6 * K ^ 2 + 128 * 200 ^ 12 + 2) ^ 12)
      (g '' (convexHull ℝ (range Q) ∩ {x | f x = 0})) := by
  obtain ⟨α, c, hα⟩ := exists_affineMap_corners Q
  have hmaps : MapsTo α (convexHull ℝ (range c) ∩ {x | f.comp α x = 0})
      (convexHull ℝ (range Q) ∩ {x | f x = 0}) :=
    fun x hx => ⟨hα ▸ mem_image_of_mem _ hx.1, hx.2⟩
  convert (isPolyhedronWith_slice c (f.comp α)).image
    ((hg.comp (hasPiecesOn_affine α _) hmaps).mono (mul_one K).le)
    (hc.comp α.continuous_of_finiteDimensional.continuousOn hmaps) using 1
  rw [image_comp, ← hα]
  congr 1
  exact (image_inter_preimage α _ _).symm

end LowDimensionalTopology.Tower
