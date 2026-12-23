import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Atlas
import Canon.StatementNotions.WebsterWilliamson.BraidStack
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The atlas of the quotient stack of a closed braid

The matrices between the levels of a closed braid are block matrices with arbitrary entries in the
blocks and above them, and invertible determinants. So there is a universal point.

## Main results

* `WebsterWilliamson.braidStack.existsUnique_mapPoint`: the universal point.
* `WebsterWilliamson.braidStack.isAtlas_universalPoint`: it is an atlas.
-/

open CategoryTheory Matrix

noncomputable section

namespace WebsterWilliamson

namespace braidStack

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k]

variable (w) in
/-- The places of the entries of the matrices between the levels of a closed braid that may be
different from zero. -/
abbrev Place : Type :=
  {i : Fin (w.length + 1) × Fin n × Fin n // levelBlocks w i.1 i.2.1 = levelBlocks w i.1 i.2.2}

section

variable {A B : Type} [CommRing A] [CommRing B]

/-- The block matrices with the given entries. -/
def blockMatrix (v : Place w → A) (a : Fin (w.length + 1)) : Matrix (Fin n) (Fin n) A :=
  .of fun p q ↦ if h : levelBlocks w a p = levelBlocks w a q then v ⟨(a, p, q), h⟩ else 0

theorem blockMatrix_eq_zero (v : Place w → A) (a p q) (h : levelBlocks w a p ≠ levelBlocks w a q) :
    blockMatrix v a p q = 0 :=
  dif_neg h

theorem map_blockMatrix (f : A →+* B) (v : Place w → A) (a) :
    (blockMatrix v a).map f = blockMatrix (fun i ↦ f (v i)) a := by
  ext p q
  simp only [blockMatrix, map_apply, of_apply]
  split_ifs <;> simp

theorem blockMatrix_entries (y : LevelMatrices w A) (a) :
    blockMatrix (fun i : Place w ↦ (y i.1.1).1.1 i.1.2.1 i.1.2.2) a = (y a).1.1 := by
  ext p q
  simp only [blockMatrix, of_apply]
  split_ifs with h
  · rfl
  · exact ((y a).2 p q h).symm

end

variable (w k)

/-- The product of the determinants of the universal block matrices. -/
def determinant : MvPolynomial (Place w) k :=
  ∏ a, (blockMatrix (MvPolynomial.X (σ := Place w)) a).det

variable {w k} in
theorem isUnit_map_determinant {B : Type} [CommRing B] (f : MvPolynomial (Place w) k →+* B) :
    IsUnit (f (determinant w k)) ↔ ∀ a, IsUnit (blockMatrix (fun i ↦ f (.X i)) a).det := by
  rw [determinant, map_prod, IsUnit.prod_univ_iff]
  exact forall_congr' fun a ↦ by rw [f.map_det, RingHom.mapMatrix_apply, map_blockMatrix]

/-- The coordinate ring of the product of the groups of block matrices. -/
abbrev CoordinateRing : Type := Localization.Away (determinant w k)

variable {w} in
/-- The coordinates of the product of the groups of block matrices. -/
def coordinate (i : Place w) : CoordinateRing w k :=
  algebraMap (MvPolynomial (Place w) k) _ (.X i)

theorem isUnit_det (a : Fin (w.length + 1)) :
    IsUnit (blockMatrix (coordinate (w := w) k) a).det :=
  (isUnit_map_determinant (algebraMap _ (CoordinateRing w k))).1
    (IsLocalization.Away.algebraMap_isUnit _) a

/-- The universal point of the product of the groups of block matrices. -/
def universalPoint : (braidStack w k).Points (CoordinateRing w k) :=
  fun a ↦ ⟨.mk'' _ (isUnit_det w k a), blockMatrix_eq_zero _ a⟩

variable {w k} {B : Type} [CommRing B] [Algebra k B]

theorem mapPoint_universalPoint (f : CoordinateRing w k →ₐ[k] B) (y : (braidStack w k).Points B) :
    QuotientStack.mapPoint f (universalPoint w k) = y ↔
      ∀ i : Place w, f (coordinate k i) = ((y : LevelMatrices w B) i.1.1).1.1 i.1.2.1 i.1.2.2 := by
  have h (a) : (((QuotientStack.mapPoint f (universalPoint w k) : LevelMatrices w B) a).1.1) =
    blockMatrix (fun i ↦ f (coordinate k i)) a := map_blockMatrix f.toRingHom _ a
  constructor
  · rintro rfl i
    rw [h, blockMatrix, of_apply, dif_pos i.2]
  · intro h'
    refine funext fun a ↦ Subtype.ext (Units.ext ?_)
    rw [h]
    simp_rw [h']
    exact blockMatrix_entries y a

theorem existsUnique_mapPoint (y : (braidStack w k).Points B) :
    ∃! f : CoordinateRing w k →ₐ[k] B, QuotientStack.mapPoint f (universalPoint w k) = y := by
  let v (i : Place w) : B := ((y : LevelMatrices w B) i.1.1).1.1 i.1.2.1 i.1.2.2
  let f : MvPolynomial (Place w) k →ₐ[k] B := MvPolynomial.aeval v
  have h : IsUnit (f (determinant w k)) := by
    refine (isUnit_map_determinant f.toRingHom).2 fun a ↦ ?_
    have e (i : Place w) : f.toRingHom (.X i) = v i := MvPolynomial.aeval_X ..
    simp_rw [e]
    rw [blockMatrix_entries (y : LevelMatrices w B) a]
    exact (isUnit_iff_isUnit_det _).1 ((y : LevelMatrices w B) a).1.isUnit
  let g : CoordinateRing w k →ₐ[k] B :=
    IsLocalization.liftAlgHom (M := Submonoid.powers (determinant w k)) (f := f) (by
      rintro ⟨_, n, rfl⟩
      simpa using h.pow n)
  have hg (i : Place w) : g (coordinate k i) = v i :=
    (IsLocalization.lift_eq _ _).trans (MvPolynomial.aeval_X ..)
  simp_rw [mapPoint_universalPoint]
  exact ⟨g, hg, fun g' hg' ↦ Localization.algHom_ext _ (MvPolynomial.algHom_ext fun i ↦
    (hg' i).trans (hg i).symm)⟩

theorem surjective_mapGroup (I : Ideal B) (hI : I ^ 2 = ⊥) : Function.Surjective
    (QuotientStack.mapGroup (S := braidStack w k) (Ideal.Quotient.mkₐ k I)) := by
  intro t
  let t' : Fin (w.length + 1) × Fin n → (B ⧸ I)ˣ := t
  have h (j) : ∃ u : Bˣ, Units.map (Ideal.Quotient.mk I).toMonoidHom u = t' j := by
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (t' j).1
    exact ⟨((IsNilpotent.isUnit_quotient_mk_iff ⟨2, hI⟩).1 (hb ▸ (t' j).isUnit)).unit, Units.ext hb⟩
  choose u hu using h
  exact ⟨u, funext hu⟩

variable (w k) in
/-- The universal point is an atlas. -/
theorem isAtlas_universalPoint : QuotientStack.IsAtlas (universalPoint w k) :=
  .of_existsUnique (fun _ _ _ ↦ existsUnique_mapPoint) fun _ _ _ ↦ surjective_mapGroup

end braidStack

end WebsterWilliamson
