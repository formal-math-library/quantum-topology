import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.LinearStack
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.AffineBundle
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ChernClasses

/-!
# The coordinates of a linear stack

Some of the coordinates of the quotient of an affine space by a split torus give a map to the
quotient of a smaller affine space, whose fibres are affine spaces. The part where one coordinate is
invertible is the line bundle of the character of this coordinate, without its zero section, over
the quotient of the affine space with the other coordinates.

## Main definitions

* `WebsterWilliamson.linearStack.restrict`: the map that forgets coordinates.
* `WebsterWilliamson.linearStack.exponentCharacter`: the character with given exponents.
* `WebsterWilliamson.linearStack.nonzeroPart`: the part where a coordinate is invertible.

## Main results

* `WebsterWilliamson.linearStack.isAffineBundle_restrict`: the fibres are affine spaces.
* `WebsterWilliamson.linearStack.isSmooth_nonzeroPart`, `injective_onPoints_nonzeroPart`,
  `mem_range_nonzeroPart_iff`: the inclusion of this part.
* `WebsterWilliamson.linearStack.restrict_comp_nonzeroPart`: its map to the quotient of the affine
  space with the other coordinates.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson

open QuotientStack

namespace linearStack

variable {ι κ : Type} [Fintype κ] (χ : ι → κ → ℤ) (k : Type) [CommRing k]

section Restrict

variable (p : ι → Prop)

/-- The map that forgets the coordinates without the property `p`. -/
def restrict : Map (linearStack χ ∅ k) (linearStack (fun i : {i // p i} ↦ χ i) ∅ k) where
  onGroup _ _ _ := .id _
  onPoints {A} _ _ x := (⟨fun i ↦ (x : openPoints ∅ A).1 i, fun _ h ↦ h.elim⟩ :
    openPoints (∅ : Set (Finset {i // p i})) A)
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint _ _ := rfl
  onPoints_smul _ _ := rfl

open scoped Classical in
/-- The fibres of the map that forgets coordinates are affine spaces. -/
theorem isAffineBundle_restrict : (restrict χ k p).IsAffineBundle {i // ¬ p i} := by
  intro A _ _ y
  let y' : openPoints (∅ : Set (Finset {i // p i})) A := y
  let x {C : Type} [CommRing C] [Algebra k C] (f : A →ₐ[k] C) (v : {i // ¬ p i} → C) :
      (linearStack χ ∅ k).Points C :=
    (⟨fun i ↦ if h : p i then f (y'.1 ⟨i, h⟩) else v ⟨i, h⟩, fun _ h ↦ h.elim⟩ :
      openPoints (∅ : Set (Finset ι)) C)
  refine ⟨_, _, Map.IsUniversal.of_bijective (φ := restrict χ k p) (y := y) (x := @x)
    (fun _ _ _ ↦ Function.bijective_id) ?_ ?_ ?_⟩
  · exact fun g f v ↦ Subtype.ext (funext fun i ↦ apply_dite g _ _ _)
  · exact fun f v ↦ Subtype.ext (funext fun i ↦ dif_pos i.2)
  intro C _ _ f x' hx'
  let x₀ : openPoints (∅ : Set (Finset ι)) C := x'
  have h (i : {i // p i}) : x₀.1 i = f (y'.1 i) :=
    congrFun (congrArg (fun x : openPoints (∅ : Set (Finset {i // p i})) C ↦ x.1) hx') i
  refine ⟨fun i ↦ x₀.1 i, Subtype.ext (funext fun i ↦ ?_), fun v hv ↦ funext fun i ↦ ?_⟩
  · by_cases hi : p i
    · exact (dif_pos hi).trans (h ⟨i, hi⟩).symm
    · exact dif_neg hi
  · exact (dif_neg i.2).symm.trans
      (congrFun (congrArg (fun x : openPoints (∅ : Set (Finset ι)) C ↦ x.1) hv) i)

end Restrict

/-- The character of the torus with given exponents. -/
def exponentCharacter (C : Set (Finset ι)) (e : κ → ℤ) : Character (linearStack χ C k) where
  value A _ _ := torusCharacter (fun _ : Unit ↦ e) A ()
  map_value f g := map_torusCharacter (fun _ : Unit ↦ e) f.toRingHom () g

open scoped Classical in
/-- The point with the given value of one coordinate and the given other coordinates. -/
def insertPoint (j : ι) {A : Type*} [CommRing A]
    (v : openPoints (∅ : Set (Finset {i // i ≠ j})) A) (z : A) :
    openPoints (∅ : Set (Finset ι)) A :=
  ⟨fun i ↦ if h : i = j then z else v.1 ⟨i, h⟩, fun _ h ↦ h.elim⟩

section Insert

variable {j : ι} {A : Type*} [CommRing A] (v : openPoints (∅ : Set (Finset {i // i ≠ j})) A) (z : A)

theorem insertPoint_self : (insertPoint j v z).1 j = z :=
  dif_pos rfl

theorem insertPoint_apply (i : {i // i ≠ j}) : (insertPoint j v z).1 i = v.1 i :=
  dif_neg i.2

theorem insertPoint_restrict (v : openPoints (∅ : Set (Finset ι)) A) :
    insertPoint j ⟨fun i ↦ v.1 i, fun _ h ↦ h.elim⟩ (v.1 j) = v :=
  Subtype.ext (funext fun i ↦ by
    by_cases hi : i = j
    · subst hi
      exact insertPoint_self _ _
    · exact insertPoint_apply _ _ ⟨i, hi⟩)

end Insert

variable (j : ι)

/-- The inclusion of the part where a coordinate is invertible. Its points are given by the other
coordinates and this one. -/
def nonzeroPart : Map (exponentCharacter (fun i : {i // i ≠ j} ↦ χ i) k ∅ (χ j)).puncture
    (linearStack χ ∅ k) where
  onGroup _ _ _ := .id _
  onPoints {A} _ _ x := insertPoint j x.1 (x.2 : Aˣ)
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint f x := Subtype.ext (funext fun i ↦ by
    classical exact (apply_dite f _ _ _).symm)
  onPoints_smul g x := Subtype.ext (funext fun i ↦ by
    by_cases hi : i = j
    · subst hi
      exact (insertPoint_self _ _).trans (congrArg (_ * ·) (insertPoint_self _ _).symm)
    · exact (insertPoint_apply _ _ ⟨i, hi⟩).trans
        (congrArg (_ * ·) (insertPoint_apply _ _ ⟨i, hi⟩).symm))

theorem injective_onPoints_nonzeroPart (A : Type) [CommRing A] [Algebra k A] :
    Function.Injective ((nonzeroPart χ k j).onPoints (A := A)) := fun x x' h ↦ by
  have h (i : ι) := congrFun (congrArg (fun x : openPoints (∅ : Set (Finset ι)) A ↦ x.1) h) i
  exact Prod.ext (Subtype.ext (funext fun i ↦
      (insertPoint_apply _ _ i).symm.trans ((h i).trans (insertPoint_apply _ _ i))))
    (Units.ext ((insertPoint_self _ _).symm.trans ((h j).trans (insertPoint_self _ _))))

variable {χ k j} in
/-- The points of the part where a coordinate is invertible. -/
theorem mem_range_nonzeroPart_iff {A : Type} [CommRing A] [Algebra k A]
    {x : (linearStack χ ∅ k).Points A} :
    x ∈ Set.range (nonzeroPart χ k j).onPoints ↔ IsUnit ((coordinate χ ∅ k j).value x) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x.2, (insertPoint_self _ _).symm⟩
  · exact ⟨(⟨fun i ↦ (x : openPoints ∅ A).1 i, fun _ h ↦ h.elim⟩, h.unit), insertPoint_restrict _⟩

theorem isSmooth_nonzeroPart : (nonzeroPart χ k j).IsSmooth := by
  intro A _ _ x hx B _ _ I hI y f g hg
  let φ := nonzeroPart χ k j
  let u : (exponentCharacter (fun i : {i // i ≠ j} ↦ χ i) k ∅ (χ j)).puncture.Group (B ⧸ I) := g
  have hu : φ.onPoints (u • mapPoint f x) = mapPoint (Ideal.Quotient.mkₐ k I) y := by
    rw [← hg, φ.onPoints_smul, φ.onPoints_mapPoint]
    rfl
  have h := mem_range_nonzeroPart_iff.1 ⟨_, hu⟩
  rw [← SemiInvariant.map_value] at h
  obtain ⟨y, rfl⟩ := mem_range_nonzeroPart_iff.2 ((IsNilpotent.isUnit_quotient_mk_iff ⟨2, hI⟩).1 h)
  obtain ⟨f', g', h₁, h₂, h₃⟩ := hx B I hI y f u (injective_onPoints_nonzeroPart χ k j _
    (hu.trans (φ.onPoints_mapPoint _ _).symm))
  refine ⟨f', g', h₁, h₂, ?_⟩
  rw [← h₃, φ.onPoints_smul, φ.onPoints_mapPoint]
  rfl

/-- The part where a coordinate is invertible maps to the quotient of the affine space with the
other coordinates as the line bundle of its character without the zero section. -/
theorem restrict_comp_nonzeroPart : (restrict χ k (· ≠ j)).comp (nonzeroPart χ k j) =
    (exponentCharacter (fun i : {i // i ≠ j} ↦ χ i) k ∅ (χ j)).projection := by
  have h : @((restrict χ k (· ≠ j)).comp (nonzeroPart χ k j)).onPoints =
      @(exponentCharacter (fun i : {i // i ≠ j} ↦ χ i) k ∅ (χ j)).projection.onPoints :=
    funext fun A ↦ funext fun _ ↦ funext fun _ ↦ funext fun x ↦
      Subtype.ext (funext fun i ↦ insertPoint_apply _ _ i)
  exact (Map.mk.injEq ..).mpr ⟨rfl, h⟩

end linearStack

end WebsterWilliamson
