import Canon.Lemmas.ClassicalLanglands.SixOperations.BaseChangeProjection
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLineSections
import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# Operations without duality

Poincaré duality for a smooth proper variety needs only few properties of the operations on
holonomic complexes: the adjunction along closed immersions, the adjunction between the shifted
inverse image and the direct image along smooth maps, detection of zero by points, and three
computations of maps between constant objects. They are collected in a structure over any family
of triangulated categories; neither duality nor proper direct images enter.

## Main definitions

* `SatakeTheory.TraceOperations`: the properties.
* `SatakeTheory.TraceOperations.constant`: the constant object of a variety.
* `SatakeTheory.TraceOperations.HasTrace`: a map from the direct image of the constant object to
  that of the point that kills no point.
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry TopologicalSpace
  ClassicalLanglands ClassicalLanglands.ProperComparison

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k]

/-- A point in an open factors through its inclusion. -/
theorem exists_lift_openInclusion {X : SmoothVariety k} {U : X.obj.left.Opens} (x : point ⟶ X)
    (hx : pointImage x ∈ U) : ∃ x' : point ⟶ restrictOpen X U, x' ≫ openInclusion X U = x := by
  have hsub : Set.range (toSchemeHom x) ⊆ Set.range U.ι := by
    rintro _ ⟨p, rfl⟩
    exact U.range_ι.ge (Subsingleton.elim default p ▸ hx)
  let l : point.obj.left ⟶ U.toScheme := IsOpenImmersion.lift U.ι (toSchemeHom x) hsub
  exact ⟨ObjectProperty.homMk (Over.homMk l
      ((IsOpenImmersion.lift_fac_assoc U.ι (toSchemeHom x) hsub X.obj.hom).trans (Over.w x.hom))),
    ObjectProperty.hom_ext _
      (Over.OverMorphism.ext (IsOpenImmersion.lift_fac U.ι (toSchemeHom x) hsub))⟩

variable (H : SmoothVariety k → Type v) [∀ X, Category.{w} (H X)] [∀ X, HasShift (H X) ℤ]
  [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)]

/-- The properties of `f^!` and `f_*` on holonomic complexes which give the trace of a proper
smooth variety. -/
structure TraceOperations where
  /-- Extraordinary inverse image. -/
  pull {X Y : SmoothVariety k} (f : X ⟶ Y) : H Y ⥤ H X
  /-- Direct image. -/
  push {X Y : SmoothVariety k} (f : X ⟶ Y) : H X ⥤ H Y
  /-- Shifts commute with inverse images. -/
  pullCommShift {X Y : SmoothVariety k} (f : X ⟶ Y) : (pull f).CommShift ℤ
  /-- Shifts commute with direct images. -/
  pushCommShift {X Y : SmoothVariety k} (f : X ⟶ Y) : (push f).CommShift ℤ
  isTriangulated_pull {X Y : SmoothVariety k} (f : X ⟶ Y) :
    letI := pullCommShift f
    (pull f).IsTriangulated
  isTriangulated_push {X Y : SmoothVariety k} (f : X ⟶ Y) :
    letI := pushCommShift f
    (push f).IsTriangulated
  pullComp {X Y Z : SmoothVariety k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Nonempty (pull g ⋙ pull f ≅ pull (f ≫ g))
  pull_id (X : SmoothVariety k) : Nonempty (pull (𝟙 X) ≅ 𝟭 (H X))
  /-- Along a closed immersion `g_* ⊣ g^!`. -/
  closedAdj {X Y : SmoothVariety k} (g : X ⟶ Y) (hg : IsClosedImmersion (toSchemeHom g)) :
    push g ⊣ pull g
  isIso_closedAdj_unit {X Y : SmoothVariety k} (g : X ⟶ Y)
    (hg : IsClosedImmersion (toSchemeHom g)) : IsIso (closedAdj g hg).unit
  pushComp {X Y Z : SmoothVariety k} (g : X ⟶ Y) (p : Y ⟶ Z)
    (hg : IsClosedImmersion (toSchemeHom g)) : Nonempty (push g ⋙ push p ≅ push (g ≫ p))
  isZero_pull_push {X Y : SmoothVariety k} (g : X ⟶ Y)
    (_ : IsClosedImmersion (toSchemeHom g)) (U : Y.obj.left.Opens)
    (_ : (U : Set Y.obj.left) = (Set.range (toSchemeHom g))ᶜ) (M : H X) :
    IsZero ((pull (openInclusion Y U)).obj ((push g).obj M))
  essImage_push {X Y : SmoothVariety k} (g : X ⟶ Y)
    (_ : IsClosedImmersion (toSchemeHom g)) (U : Y.obj.left.Opens)
    (_ : (U : Set Y.obj.left) = (Set.range (toSchemeHom g))ᶜ) (M : H Y) :
    IsZero ((pull (openInclusion Y U)).obj M) → (push g).essImage M
  /-- Along a smooth map of relative dimension `n`, `f^![-2n] ⊣ f_*`. -/
  smoothAdj {X Y : SmoothVariety k} (f : X ⟶ Y) (n : ℕ)
    (hf : SmoothOfRelativeDimension n (toSchemeHom f)) :
    pull f ⋙ shiftFunctor (H X) (-(2 * n : ℤ)) ⊣ push f
  /-- Objects are detected by points. -/
  isZero_of_point {X : SmoothVariety k} (M : H X) :
    (∀ x : point ⟶ X, IsZero ((pull x).obj M)) → IsZero M
  /-- The constant object on the point. -/
  unitObject : H point
  id_unitObject_ne_zero : 𝟙 unitObject ≠ 0
  isIso_of_ne_zero (n : ℤ) (g : unitObject⟦n⟧ ⟶ unitObject⟦n⟧) : g ≠ 0 → IsIso g
  prop_point (P : ObjectProperty (H point)) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] :
    P unitObject → ∀ N, P N
  /-- A non-zero map to the unit object is non-zero on a section. -/
  exists_comp_ne_zero {V : H point} (ψ : V ⟶ unitObject) :
    ψ ≠ 0 → ∃ ξ : unitObject ⟶ V, ξ ≫ ψ ≠ 0
  subsingleton_hom_shift_of_neg (X : SmoothVariety k) (b : ℤ) (_ : b < 0) :
    Subsingleton ((pull (toPoint X)).obj unitObject ⟶ ((pull (toPoint X)).obj unitObject)⟦b⟧)
  isIso_of_isIntegral (X : SmoothVariety k) (_ : IsIntegral X.obj.left)
    (e : (pull (toPoint X)).obj unitObject ⟶ (pull (toPoint X)).obj unitObject) :
    e ≠ 0 → IsIso e
  subsingleton_hom_shift_affineLine :
    Subsingleton ((pull (toPoint affineLineVariety)).obj unitObject ⟶
      ((pull (toPoint affineLineVariety)).obj unitObject)⟦(1 : ℤ)⟧)

namespace TraceOperations

variable {H} (O : TraceOperations H) {X Y Z : SmoothVariety k}

instance (f : X ⟶ Y) : (O.pull f).CommShift ℤ := O.pullCommShift f

instance (f : X ⟶ Y) : (O.push f).CommShift ℤ := O.pushCommShift f

instance (f : X ⟶ Y) : (O.pull f).IsTriangulated := O.isTriangulated_pull f

instance (f : X ⟶ Y) : (O.push f).IsTriangulated := O.isTriangulated_push f

/-- The constant object `p^! U`. -/
abbrev constant (X : SmoothVariety k) : H X := (O.pull (toPoint X)).obj O.unitObject

/-- A map from `p_* p^! U` to `U` which is non-zero on each non-zero map to `p^! U` from a
point. -/
def HasTrace (X : SmoothVariety k) : Prop :=
  ∃ T : (O.push (toPoint X)).obj (O.constant X) ⟶ O.unitObject,
    ∀ (x : point ⟶ X) (c : (O.push x).obj O.unitObject ⟶ O.constant X), c ≠ 0 →
      (O.push (toPoint X)).map c ≫ T ≠ 0

/-- The objects vanishing on an open. -/
abbrev vanishesOn (X : SmoothVariety k) (U : X.obj.left.Opens) : ObjectProperty (H X) :=
  (O.pull (openInclusion X U)).kernel

theorem nonempty_pullComp_eq (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z} (e : f ≫ g = h) :
    Nonempty (O.pull g ⋙ O.pull f ≅ O.pull h) :=
  e ▸ O.pullComp f g

theorem nonempty_pushComp_eq (f : X ⟶ Y) (g : Y ⟶ Z) [hf : IsClosedImmersion (toSchemeHom f)]
    {h : X ⟶ Z} (e : f ≫ g = h) : Nonempty (O.push f ⋙ O.push g ≅ O.push h) :=
  e ▸ O.pushComp f g hf

instance (g : X ⟶ Y) [hg : IsClosedImmersion (toSchemeHom g)] :
    IsIso (O.closedAdj g hg).unit :=
  O.isIso_closedAdj_unit g hg

/-- The direct image along a closed immersion is fully faithful. -/
def pushFullyFaithful (g : X ⟶ Y) [hg : IsClosedImmersion (toSchemeHom g)] :
    (O.push g).FullyFaithful :=
  (O.closedAdj g hg).fullyFaithfulLOfIsIsoUnit

theorem push_id (X : SmoothVariety k) : Nonempty (O.push (𝟙 X) ≅ 𝟭 (H X)) := by
  have hg : IsClosedImmersion (toSchemeHom (𝟙 X)) :=
    inferInstanceAs (IsClosedImmersion (𝟙 X.obj.left))
  exact ⟨((O.closedAdj (𝟙 X) hg).ofNatIsoRight (O.pull_id X).some).leftAdjointUniq Adjunction.id⟩

theorem vanishesOn_mono {U U' : X.obj.left.Opens} (h : U' ≤ U) {M : H X}
    (hM : O.vanishesOn X U M) : O.vanishesOn X U' M :=
  ((O.pull (restrictLE X h)).map_isZero hM).of_iso
    ((O.nonempty_pullComp_eq (restrictLE X h) (openInclusion X U)
      (restrictLE_comp X h)).some.app M).symm

/-- An object vanishing on an open has zero fibre at the points in it. -/
theorem isZero_pull_of_vanishesOn {U : X.obj.left.Opens} {M : H X} (hM : O.vanishesOn X U M)
    (x : point ⟶ X) (hx : pointImage x ∈ U) : IsZero ((O.pull x).obj M) := by
  obtain ⟨x', hx'⟩ := exists_lift_openInclusion x hx
  exact ((O.pull x').map_isZero hM).of_iso
    ((O.nonempty_pullComp_eq x' (openInclusion X U) hx').some.app M).symm

/-- An object vanishing on the members of a cover is zero. -/
theorem isZero_of_cover {ι : Type*} (U : ι → X.obj.left.Opens) (hU : ∀ p, ∃ i, p ∈ U i)
    {M : H X} (hM : ∀ i, O.vanishesOn X (U i) M) : IsZero M := by
  refine O.isZero_of_point M fun x => ?_
  obtain ⟨i, hi⟩ := hU (pointImage x)
  exact O.isZero_pull_of_vanishesOn (hM i) x hi

/-- A map inverted at the points is invertible. -/
theorem isIso_of_point {M N : H X} (φ : M ⟶ N) (h : ∀ x : point ⟶ X, IsIso ((O.pull x).map φ)) :
    IsIso φ := by
  obtain ⟨C, a, b, hT⟩ := distinguished_cocone_triangle φ
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).1 (O.isZero_of_point C fun x =>
    Triangle.isZero₃_of_isIso₁ _ ((O.pull x).map_distinguished _ hT) (h x))

end TraceOperations

end SatakeTheory
