import Canon.Lemmas.StatementNotions.WebsterWilliamson.AlgebraicQuotient
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebStack

/-!
# The atlas of the quotient stack of a coloured web

The block diagonal matrices have arbitrary entries in the blocks, and invertible determinants. So a
product of groups of block diagonal matrices has a universal point.

## Main definitions

* `WebsterWilliamson.blockSubgroup.CoordinateRing b k`: the coordinate ring of the product of the
  groups of block diagonal matrices, for a family `b` of partitions.

## Main results

* `WebsterWilliamson.Web.isAtlas_universalPoint`: the universal point of a web is an atlas.
* `WebsterWilliamson.Web.isAlgebraic_stack`: the quotient stack of a web is algebraic.
-/

open CategoryTheory Matrix

noncomputable section

namespace WebsterWilliamson

variable {N : ℕ}

namespace blockSubgroup

variable {ι : Type} (b : ι → Fin N → Fin N)

/-- The places of the entries of a family of block diagonal matrices that may be different from
zero. -/
abbrev Place : Type := {i : ι × Fin N × Fin N // b i.1 i.2.1 = b i.1 i.2.2}

variable {b} in
/-- The block diagonal matrices with the given entries. -/
def ofEntries {A : Type*} [Zero A] (v : Place b → A) (a : ι) : Matrix (Fin N) (Fin N) A :=
  .of fun p q ↦ if h : b a p = b a q then v ⟨(a, p, q), h⟩ else 0

variable {b} in
theorem ofEntries_eq_zero {A : Type*} [Zero A] (v : Place b → A) (a : ι) (p q : Fin N)
    (h : b a p ≠ b a q) : ofEntries v a p q = 0 :=
  dif_neg h

variable {b} in
theorem map_ofEntries {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (v : Place b → A)
    (a : ι) : (ofEntries v a).map f = ofEntries (fun i ↦ f (v i)) a := by
  ext p q
  simp only [ofEntries, map_apply, of_apply]
  split_ifs <;> simp

variable {b} in
theorem ofEntries_apply {A : Type*} [CommRing A] (y : ∀ a, blockSubgroup (b a) A) (a : ι) :
    ofEntries (fun i : Place b ↦ (y i.1.1).1.1 i.1.2.1 i.1.2.2) a = (y a).1.1 := by
  ext p q
  simp only [ofEntries, of_apply]
  split_ifs with h
  · rfl
  · exact ((y a).2 p q h).symm

variable [Fintype ι] (k : Type) [CommRing k]

/-- The product of the determinants of the universal matrices. -/
def determinant : MvPolynomial (Place b) k := ∏ a, (ofEntries (MvPolynomial.X (σ := Place b)) a).det

variable {b k} in
theorem isUnit_map_determinant {B : Type*} [CommRing B] (f : MvPolynomial (Place b) k →+* B) :
    IsUnit (f (determinant b k)) ↔ ∀ a, IsUnit (ofEntries (fun i ↦ f (.X i)) a).det := by
  rw [determinant, map_prod, IsUnit.prod_univ_iff]
  exact forall_congr' fun a ↦ by rw [f.map_det, RingHom.mapMatrix_apply, map_ofEntries]

/-- The coordinate ring of the product of the groups of block diagonal matrices. -/
abbrev CoordinateRing : Type := Localization.Away (determinant b k)

variable {b} in
/-- The coordinates of the product of the groups of block diagonal matrices. -/
def coordinate (i : Place b) : CoordinateRing b k := algebraMap (MvPolynomial (Place b) k) _ (.X i)

/-- The universal block diagonal matrices. -/
def universal (a : ι) : blockSubgroup (b a) (CoordinateRing b k) :=
  ⟨.mk'' (ofEntries (coordinate k) a) ((isUnit_map_determinant (algebraMap _ _)).1
    (IsLocalization.Away.algebraMap_isUnit (determinant b k)) a), fun p q h ↦
      ofEntries_eq_zero (coordinate k) a p q h⟩

variable {k} {B : Type} [CommRing B] [Algebra k B]

theorem map_universal_eq_iff (f : CoordinateRing b k →ₐ[k] B) (y : ∀ a, blockSubgroup (b a) B) :
    (fun a ↦ map (b a) f.toRingHom (universal b k a)) = y ↔
      ∀ i : Place b, f (coordinate k i) = (y i.1.1).1.1 i.1.2.1 i.1.2.2 := by
  have h (a) : (map (b a) f.toRingHom (universal b k a)).1.1 =
    ofEntries (fun i ↦ f (coordinate k i)) a := map_ofEntries f.toRingHom _ a
  constructor
  · rintro rfl i
    rw [h, ofEntries, of_apply, dif_pos i.2]
  · intro h'
    refine funext fun a ↦ Subtype.ext (Units.ext ?_)
    rw [h]
    simp_rw [h']
    exact ofEntries_apply y a

theorem existsUnique_map_universal (y : ∀ a, blockSubgroup (b a) B) :
    ∃! f : CoordinateRing b k →ₐ[k] B, (fun a ↦ map (b a) f.toRingHom (universal b k a)) = y := by
  let v (i : Place b) : B := (y i.1.1).1.1 i.1.2.1 i.1.2.2
  let f : MvPolynomial (Place b) k →ₐ[k] B := MvPolynomial.aeval v
  have hf (i : Place b) : f.toRingHom (.X i) = v i := MvPolynomial.aeval_X ..
  have h : IsUnit (f (determinant b k)) := (isUnit_map_determinant f.toRingHom).2 fun a ↦ by
    simp_rw [hf]
    rw [ofEntries_apply y a]
    exact (isUnit_iff_isUnit_det _).1 (y a).1.isUnit
  let g : CoordinateRing b k →ₐ[k] B :=
    IsLocalization.liftAlgHom (M := Submonoid.powers (determinant b k)) (f := f) (by
      rintro ⟨_, n, rfl⟩
      simpa using h.pow n)
  have hg (i : Place b) : g (coordinate k i) = v i := (IsLocalization.lift_eq _ _).trans (hf i)
  simp_rw [map_universal_eq_iff]
  exact ⟨g, hg, fun g' hg' ↦ Localization.algHom_ext _ (MvPolynomial.algHom_ext fun i ↦
    (hg' i).trans (hg i).symm)⟩

variable (k) in
instance : Algebra.Smooth k (CoordinateRing b k) :=
  have : Algebra.Smooth (MvPolynomial (Place b) k) (CoordinateRing b k) :=
    .of_isLocalization_Away (determinant b k)
  have : Algebra.Smooth k (MvPolynomial (Place b) k) := ⟨inferInstance, inferInstance⟩
  .comp k (MvPolynomial (Place b) k) _

end blockSubgroup

namespace Web

variable (W : Web N) [Fintype W.Vertex] (k : Type) [Field k]

/-- The universal point of the space of a web. -/
def universalPoint : (W.stack k).Points (blockSubgroup.CoordinateRing W.vertex k) :=
  (W.points _).symm (blockSubgroup.universal W.vertex k)

variable {k} in
theorem existsUnique_mapPoint {B : Type} [CommRing B] [Algebra k B] (y : (W.stack k).Points B) :
    ∃! f : blockSubgroup.CoordinateRing W.vertex k →ₐ[k] B,
      QuotientStack.mapPoint f (W.universalPoint k) = y :=
  blockSubgroup.existsUnique_map_universal W.vertex (W.points B y)

/-- The universal point is an atlas. -/
theorem isAtlas_universalPoint : QuotientStack.IsAtlas (W.universalPoint k) :=
  .of_existsUnique (fun _ _ _ ↦ W.existsUnique_mapPoint) fun _ _ _ _ ↦ W.surjective_mapGroup

omit [Fintype W.Vertex] in
instance isAlgebraic_stack [Finite W.Vertex] [Finite W.Edge] : (W.stack k).IsAlgebraic :=
  have := Fintype.ofFinite W.Vertex
  have := Fintype.ofFinite W.Edge
  .of_corepresentableBy (H := .of k (blockSubgroup.CoordinateRing W.edge k))
    (A := .of k (blockSubgroup.CoordinateRing W.vertex k))
    (corepresentableByOfExistsUnique (blockSubgroup.universal W.edge k) fun B y ↦
      let ⟨f, hf, hf'⟩ := blockSubgroup.existsUnique_map_universal (k := k) (B := B) W.edge y
      ⟨CommAlgCat.ofHom f, hf, fun g hg ↦ CommAlgCat.hom_ext (hf' g.hom hg)⟩)
    (corepresentableByOfExistsUnique (W.universalPoint k) fun B y ↦
      let ⟨f, hf, hf'⟩ := W.existsUnique_mapPoint (B := B) y
      ⟨CommAlgCat.ofHom f, hf, fun g hg ↦ CommAlgCat.hom_ext (hf' g.hom hg)⟩)

end Web

end WebsterWilliamson
