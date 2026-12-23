import Canon.Lemmas.TensorCat.TubeCategory
import Canon.Lemmas.TensorCat.TubeNetPointed

/-!
# The category of cut nets of the pointed category of a monoid

Over a field, the dimension of the space of morphisms between two families of points in the
category of cut nets of `TensorCat.PointedSkel k A` is the number of labels `x` with
`x * v = w * x`, where `v` and `w` are the products of the labels of the two families
(`TensorCat.CutNetCat.finrank_hom_pointedSkel`). For a finite group two points are isomorphic in
the category of cut nets exactly when their labels are conjugate
(`TensorCat.CutNetCat.nonempty_iso_pointedSkel_iff`).
-/

universe w u

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory PointedSkel

namespace CutNetCat

open Autonomous

variable {k : Type w} [Field k] {A : Type u} [Monoid A]

/-- The dimension of the space of morphisms between two families of coloured points in the
category of cut nets of the skeletal pointed category of a finite monoid: the number of labels
`x` with `x * v = w * x`, where `v` and `w` are the products of the labels of the two
families. -/
theorem finrank_hom_pointedSkel [Fintype A] [DecidableEq A] (L L' : List (PointedSkel k A)) :
    Module.finrank k (CutNetCat.obj k L ⟶ CutNetCat.obj k L') =
      Fintype.card {x : A // x * (L.map PointedSkel.as).prod = (L'.map PointedSkel.as).prod * x} := by
  rw [← PointedSkel.listObj_as, ← PointedSkel.listObj_as]
  exact Tube.finrank_hom_pointedSkel _ _

/-- Two points of the circle whose labels are conjugate by `x` are isomorphic objects of the
category of cut nets: the strand `x` across the radius carries one label to the other. -/
def pointedIso {G : Type u} [Group G] {v w x : G} (h : x * v = w * x) :
    CutNetCat.obj k [(⟨v⟩ : PointedSkel k G)] ≅ CutNetCat.obj k [(⟨w⟩ : PointedSkel k G)] where
  hom := Tube.pointedNet (k := k) (x := x) (show x * (v * 1) = w * 1 * x by simpa using h)
  inv := Tube.pointedNet (k := k) (x := x⁻¹) (show x⁻¹ * (w * 1) = v * 1 * x⁻¹ by
    rw [mul_one, mul_one, eq_mul_inv_iff_mul_eq, mul_assoc, ← h, inv_mul_cancel_left])
  hom_inv_id := by
    refine (Tube.pointedNet_comp _ _).trans ?_
    rw [Tube.pointedNet_congr (inv_mul_cancel x)]
    exact Tube.pointedNet_one _
  inv_hom_id := by
    refine (Tube.pointedNet_comp _ _).trans ?_
    rw [Tube.pointedNet_congr (mul_inv_cancel x)]
    exact Tube.pointedNet_one _

/-- In the category of cut nets of the skeletal pointed category of a finite group, two points
of the circle are isomorphic exactly when their labels are conjugate. -/
theorem nonempty_iso_pointedSkel_iff {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (v w : G) :
    Nonempty
        (CutNetCat.obj k [(⟨v⟩ : PointedSkel k G)] ≅ CutNetCat.obj k [(⟨w⟩ : PointedSkel k G)]) ↔
      IsConj v w := by
  rw [isConj_iff]
  constructor
  · rintro ⟨e⟩
    by_contra hne
    have hcard : Module.finrank k
        (CutNetCat.obj k [(⟨v⟩ : PointedSkel k G)] ⟶
          CutNetCat.obj k [(⟨w⟩ : PointedSkel k G)]) = 0 := by
      rw [finrank_hom_pointedSkel, Fintype.card_eq_zero_iff]
      refine ⟨fun x => hne ⟨x.1, ?_⟩⟩
      have hx := x.2
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hx
      rw [hx, mul_inv_cancel_right]
    have hfin : Module.Finite k
        (CutNetCat.obj k [(⟨v⟩ : PointedSkel k G)] ⟶ CutNetCat.obj k [(⟨w⟩ : PointedSkel k G)]) :=
      Tube.finite_hom_pointedSkel _ _
    have hsub := Module.finrank_zero_iff.1 hcard
    have h0 : e.hom = 0 := Subsingleton.elim _ _
    have hid : 𝟙 (CutNetCat.obj k [(⟨v⟩ : PointedSkel k G)]) = 0 := by
      rw [← e.hom_inv_id, h0, Limits.zero_comp]
    have hend : Module.finrank k
        (CutNetCat.obj k [(⟨v⟩ : PointedSkel k G)] ⟶
          CutNetCat.obj k [(⟨v⟩ : PointedSkel k G)]) = 0 := by
      have : Subsingleton
          (CutNetCat.obj k [(⟨v⟩ : PointedSkel k G)] ⟶ CutNetCat.obj k [(⟨v⟩ : PointedSkel k G)]) :=
        ⟨fun f g => by rw [← Category.comp_id f, ← Category.comp_id g, hid,
          Limits.comp_zero, Limits.comp_zero]⟩
      exact Module.finrank_zero_of_subsingleton
    rw [finrank_hom_pointedSkel, Fintype.card_eq_zero_iff] at hend
    exact hend.false ⟨1, by simp⟩
  · rintro ⟨x, hx⟩
    exact ⟨pointedIso (x := x) (by rw [← hx, inv_mul_cancel_right])⟩

end CutNetCat

end TensorCat
