import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StackMap
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.FiniteType

/-!
# Line bundles without their zero sections

A character of the group of a quotient stack gives a line bundle. Its part without the zero section
is a quotient stack again. Over a chart it is the spectrum of the ring of the Laurent polynomials.

## Main definitions

* `WebsterWilliamson.QuotientStack.Character`: the characters of the group.
* `WebsterWilliamson.QuotientStack.Character.puncture`: the line bundle without its zero section.
* `WebsterWilliamson.QuotientStack.Character.projection`: its map to the quotient stack.
* `WebsterWilliamson.QuotientStack.Character.charts`: its charts over those of the stack.
* `WebsterWilliamson.QuotientStack.Character.adjunction`: the charts over a chart represent the maps
  to it.
-/

open CategoryTheory LaurentPolynomial

noncomputable section

namespace WebsterWilliamson

section Laurent

variable {k A B C : Type*} [CommRing k] [CommRing A] [CommRing B] [CommRing C] [Algebra k A]
  [Algebra k B] [Algebra k C]

/-- The variable, as an invertible Laurent polynomial. -/
def laurentUnit (A : Type*) [CommRing A] : A[T;T⁻¹]ˣ := (isUnit_T 1).unit

/-- The homomorphism on the Laurent polynomials that is given by the value of the variable. -/
def laurentLift (f : A →ₐ[k] B) (u : Bˣ) : A[T;T⁻¹] →ₐ[k] B where
  __ := eval₂ f.toRingHom u
  commutes' c := (eval₂_C _ _ _).trans (f.commutes c)

theorem laurentLift_C (f : A →ₐ[k] B) (u : Bˣ) (a : A) :
    laurentLift f u (LaurentPolynomial.C a) = f a :=
  eval₂_C _ _ _

theorem map_laurentLift (f : A →ₐ[k] B) (u : Bˣ) :
    Units.map (laurentLift f u : A[T;T⁻¹] →* B) (laurentUnit A) = u :=
  Units.ext ((eval₂_T _ _ _).trans (by rw [zpow_one]))

theorem laurent_hom_ext {f g : A[T;T⁻¹] →ₐ[k] B}
    (h : ∀ a, f (LaurentPolynomial.C a) = g (LaurentPolynomial.C a))
    (h' : Units.map (f : A[T;T⁻¹] →* B) (laurentUnit A) =
      Units.map (g : A[T;T⁻¹] →* B) (laurentUnit A)) : f = g := by
  replace h' : f (T 1) = g (T 1) := congrArg Units.val h'
  refine AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext
    (Submonoid.powers (Polynomial.X : Polynomial A)) (Polynomial.ringHom_ext (fun a ↦ ?_) ?_))
  · simpa [algebraMap_eq_toLaurent] using h a
  · simpa [algebraMap_eq_toLaurent] using h'

theorem formallySmooth_laurent (A : Type*) [CommRing A] : Algebra.FormallySmooth A A[T;T⁻¹] :=
  have := Algebra.FormallySmooth.of_isLocalization (Rₘ := A[T;T⁻¹])
    (Submonoid.powers (Polynomial.X : Polynomial A))
  have : IsScalarTower A (Polynomial A) A[T;T⁻¹] :=
    .of_algebraMap_eq fun a ↦ (Polynomial.toLaurent_C a).symm
  .comp A (Polynomial A) A[T;T⁻¹]

end Laurent

namespace QuotientStack

section Character

variable {k : Type} [CommRing k] (S : QuotientStack k)

/-- A character of the group of a quotient stack. -/
structure Character where
  /-- The values of the character. -/
  value (A : Type) [CommRing A] [Algebra k A] : S.Group A →* Aˣ
  map_value {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (f : A →ₐ[k] B)
    (g : S.Group A) : Units.map (f : A →* B) (value A g) = value B (mapGroup f g)

variable {S} (χ : Character S)

namespace Character

/-- The line bundle of a character without its zero section. -/
def puncture : QuotientStack k :=
  QuotientStack.mk S.group
    { obj A := S.space.obj A × Aˣ
      map f := ↾Prod.map (S.space.map f) (Units.map f.hom.toRingHom.toMonoidHom) }
    (fun A ↦
      letI := S.2.2.2.1 A
      { smul g x := (g • x.1, χ.value A g * x.2)
        one_smul x := Prod.ext (one_smul _ _) ((congrArg (· * x.2) (map_one _)).trans (one_mul _))
        mul_smul g h x := Prod.ext (mul_smul _ _ _)
          ((congrArg (· * x.2) (map_mul _ _ _)).trans (mul_assoc _ _ _)) })
    (fun f g x ↦ Prod.ext (S.space_map_smul f g x.1) ((map_mul _ _ _).trans
      (congrArg (· * _) (χ.map_value f.hom g))))

/-- The projection to the quotient stack. -/
def projection : Map χ.puncture S where
  onGroup _ _ _ := .id _
  onPoints x := x.1
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint _ _ := rfl
  onPoints_smul _ _ := rfl

variable {A : Type} [CommRing A] [Algebra k A]

/-- The points are a point of the quotient stack and a unit. -/
def point (x : S.Points A) (u : Aˣ) : χ.puncture.Points A := (x, u)

/-- The fibre over a point is given by the Laurent polynomials. -/
theorem isUniversal_projection (y : S.Points A) : χ.projection.IsUniversal y
    (χ.point (mapPoint (IsScalarTower.toAlgHom k A A[T;T⁻¹]) y) (laurentUnit A)) 1 where
  smul_onPoints := one_smul _ _
  existsUnique {C} _ _ f x' h' hx' := by
    obtain ⟨x', u⟩ : S.Points C × Cˣ := x'
    have hx' : h' • x' = mapPoint f y := hx'
    have hf (v : Cˣ) : (laurentLift f v).comp (IsScalarTower.toAlgHom k A A[T;T⁻¹]) = f :=
      AlgHom.ext (laurentLift_C f v)
    refine ⟨(laurentLift f (χ.value C h' * u), h'), ⟨hf _, Prod.ext ?_ ?_, ?_⟩, ?_⟩
    · exact hx'.trans ((congrArg (mapPoint · y) (hf _).symm).trans (mapPoint_comp _ _ _))
    · exact (map_laurentLift _ _).symm
    · exact (congrArg (· * h') (map_one _)).trans (one_mul _)
    · rintro ⟨σ, g⟩ ⟨h₁, h₂, h₃⟩
      obtain rfl : g = h' := ((congrArg (· * g) (map_one _)).trans (one_mul _)).symm.trans h₃
      refine Prod.ext (laurent_hom_ext (fun a ↦ ?_) ?_) rfl
      · exact congr($h₁ a).trans (laurentLift_C _ _ _).symm
      · exact congr($h₂.2).symm.trans (map_laurentLift _ _).symm

/-- The projection is smooth. -/
theorem isSmooth_projection : χ.projection.IsSmooth :=
  Map.IsSmooth.of_isUniversal fun A _ _ y ↦
    ⟨A[T;T⁻¹], _, _, _, inferInstance, _, _, formallySmooth_laurent A, χ.isUniversal_projection y⟩

end Character

end Character

namespace Character

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  (χ : Character S)

/-- The chart over a chart of the quotient stack. -/
def chart (q : Chart S F) : Chart χ.puncture F :=
  haveI : Algebra.FiniteType F q.ring[T;T⁻¹] := .trans (S := q.ring) inferInstance inferInstance
  (χ.isUniversal_projection q.point).chart

variable {p q r : Chart S F}

/-- The functions on a chart, as functions on the chart over it. -/
def constants (q : Chart S F) : q.ring →ₐ[k] (χ.chart q).ring :=
  IsScalarTower.toAlgHom k q.ring q.ring[T;T⁻¹]

/-- The coordinate of the line bundle. -/
def coordinate (q : Chart S F) : (χ.chart q).ringˣ := laurentUnit q.ring

/-- The homomorphism that is given by the image of the coordinate. -/
def lift {A : Type} [CommRing A] [Algebra k A] (f : q.ring →ₐ[k] A) (u : Aˣ) :
    (χ.chart q).ring →ₐ[k] A :=
  laurentLift f u

theorem lift_constants {A : Type} [CommRing A] [Algebra k A] (f : q.ring →ₐ[k] A) (u : Aˣ) :
    (χ.lift f u).comp (χ.constants q) = f :=
  AlgHom.ext (laurentLift_C f u)

theorem map_lift_coordinate {A : Type} [CommRing A] [Algebra k A] (f : q.ring →ₐ[k] A) (u : Aˣ) :
    Units.map (χ.lift f u : _ →* A) (χ.coordinate q) = u :=
  map_laurentLift f u

theorem chart_hom_ext {A : Type} [CommRing A] [Algebra k A] {f g : (χ.chart q).ring →ₐ[k] A}
    (h : f.comp (χ.constants q) = g.comp (χ.constants q))
    (h' : Units.map (f : _ →* A) (χ.coordinate q) = Units.map (g : _ →* A) (χ.coordinate q)) :
    f = g :=
  laurent_hom_ext (fun a ↦ congr($h a)) h'

variable [Fintype k] [Algebra.IsAlgebraic k F]

/-- The map of Laurent polynomials that a morphism of charts induces. -/
def laurentMap (f : p ⟶ q) : (χ.chart q).ring →ₐ[k] (χ.chart p).ring :=
  χ.lift ((χ.constants p).comp f.algHom)
    (χ.value _ (mapGroup (χ.constants p) f.translation) * χ.coordinate p)

theorem laurentMap_constants (f : p ⟶ q) :
    (χ.laurentMap f).comp (χ.constants q) = (χ.constants p).comp f.algHom :=
  χ.lift_constants _ _

theorem map_laurentMap_coordinate (f : p ⟶ q) :
    Units.map (χ.laurentMap f : _ →* (χ.chart p).ring) (χ.coordinate q) =
      χ.value _ (mapGroup (χ.constants p) f.translation) * χ.coordinate p :=
  χ.map_lift_coordinate _ _

theorem laurentMap_id : χ.laurentMap (𝟙 q) = AlgHom.id k _ := by
  refine χ.chart_hom_ext (χ.laurentMap_constants _) ?_
  rw [map_laurentMap_coordinate, Chart.translation_id, map_one, map_one, one_mul]
  exact congr($(Units.map_id _) _).symm

theorem laurentMap_comp (f : p ⟶ q) (g : q ⟶ r) :
    χ.laurentMap (f ≫ g) = (χ.laurentMap f).comp (χ.laurentMap g) := by
  refine χ.chart_hom_ext ?_ ?_
  · rw [AlgHom.comp_assoc, laurentMap_constants, laurentMap_constants, ← AlgHom.comp_assoc,
      laurentMap_constants]
    rfl
  · rw [map_laurentMap_coordinate, Chart.translation_comp, map_mul, map_mul, ← mapGroup_comp,
      ← χ.laurentMap_constants f, mapGroup_comp, ← χ.map_value, mul_assoc,
      ← map_laurentMap_coordinate, ← map_mul, ← map_laurentMap_coordinate]
    rfl

/-- The morphism of charts over a morphism of charts of the quotient stack. -/
def chartHom (f : p ⟶ q) : χ.chart p ⟶ χ.chart q :=
  .mk (χ.laurentMap f) f.power
    (fun c ↦ (laurentLift_C _ _ _).trans (congrArg (χ.constants p) (f.algHom_frobenius c)))
    (mapGroup (χ.constants p) f.translation) (by
      refine (Prod.ext ?_ (χ.map_laurentMap_coordinate f).symm : χ.point _ _ = χ.point _ _)
      exact (mapPoint_smul _ _ _).symm.trans <| (congrArg _ f.translation_smul).trans <|
        (mapPoint_comp _ _ _).symm.trans <|
          (congrArg (mapPoint · q.point) (χ.laurentMap_constants f).symm).trans <|
            mapPoint_comp _ _ _) f.level_le

theorem translation_chartHom (f : p ⟶ q) :
    (χ.chartHom f).translation = mapGroup (χ.constants p) f.translation :=
  rfl

theorem chartHom_id : χ.chartHom (𝟙 q) = 𝟙 _ := by
  refine Chart.Hom.ext χ.laurentMap_id rfl ?_
  rw [translation_chartHom, Chart.translation_id, map_one]
  rfl

theorem power_chartHom (f : p ⟶ q) : (χ.chartHom f).power = f.power := rfl

theorem algHom_chartHom (f : p ⟶ q) : (χ.chartHom f).algHom = χ.laurentMap f := rfl

theorem chartHom_comp (f : p ⟶ q) (g : q ⟶ r) :
    χ.chartHom (f ≫ g) = χ.chartHom f ≫ χ.chartHom g := by
  refine Chart.Hom.ext ?_ ?_ ?_
  · rw [Chart.algHom_comp, algHom_chartHom, algHom_chartHom, algHom_chartHom, laurentMap_comp]
  · rw [Chart.power_comp, power_chartHom, power_chartHom, power_chartHom, Chart.power_comp]
  · rw [Chart.translation_comp, translation_chartHom, algHom_chartHom, translation_chartHom,
      translation_chartHom, Chart.translation_comp, map_mul, ← mapGroup_comp,
      ← χ.laurentMap_constants f, mapGroup_comp]
    rfl

/-- The functor of the charts over the charts of the quotient stack. -/
def charts : Chart S F ⥤ Chart χ.puncture F where
  obj q := χ.chart q
  map f := χ.chartHom f
  map_id _ := χ.chartHom_id
  map_comp f g := χ.chartHom_comp f g

/-- The map from the chart over a chart of the quotient stack to this chart. -/
def chartProjection (q : Chart S F) : (chartMap χ.isSmooth_projection).obj (χ.chart q) ⟶ q :=
  haveI : Algebra.FiniteType F q.ring[T;T⁻¹] := .trans (S := q.ring) inferInstance inferInstance
  (χ.isUniversal_projection q.point).projection χ.isSmooth_projection

theorem power_chartProjection : (χ.chartProjection q).power = 0 := rfl

theorem translation_chartProjection : (χ.chartProjection q).translation = 1 := rfl

theorem bijective_chartProjection (p : Chart χ.puncture F) (q : Chart S F) :
    Function.Bijective fun f : p ⟶ χ.chart q ↦
      (chartMap χ.isSmooth_projection).map f ≫ χ.chartProjection q :=
  haveI : Algebra.FiniteType F q.ring[T;T⁻¹] := .trans (S := q.ring) inferInstance inferInstance
  (χ.isUniversal_projection q.point).bijective_projection χ.isSmooth_projection p

theorem chartHom_chartProjection (f : p ⟶ q) :
    (chartMap χ.isSmooth_projection).map (χ.chartHom f) ≫ χ.chartProjection q =
      χ.chartProjection p ≫ f := by
  refine Chart.Hom.ext ?_ ?_ ?_
  · exact χ.laurentMap_constants f
  · rw [Chart.power_comp, Chart.power_comp, power_chartProjection, power_chartProjection, add_comm]
    rfl
  · rw [Chart.translation_comp, Chart.translation_comp, translation_chartProjection,
      translation_chartProjection, map_one, one_mul, mul_one]
    rfl

/-- The charts over a chart of the quotient stack represent the maps to this chart. -/
def adjunction : chartMap (F := F) χ.isSmooth_projection ⊣ χ.charts :=
  .mkOfHomEquiv
    { homEquiv p q := (Equiv.ofBijective _ (χ.bijective_chartProjection p q)).symm
      homEquiv_naturality_left_symm f g :=
        (congrArg (· ≫ χ.chartProjection _) (Functor.map_comp _ f g)).trans (Category.assoc _ _ _)
      homEquiv_naturality_right {p q r} f g := by
        obtain ⟨f, rfl⟩ := (χ.bijective_chartProjection p q).2 f
        refine (Equiv.symm_apply_eq _).2 (Eq.trans ?_ (congrArg (fun h ↦ (chartMap _).map h ≫ _)
          (congrArg (· ≫ χ.charts.map g) (Equiv.ofBijective_symm_apply_apply _
            (χ.bijective_chartProjection p q) f).symm)))
        refine Eq.trans ?_ (congrArg (· ≫ χ.chartProjection r) (Functor.map_comp _ f _)).symm
        exact (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (χ.chartHom_chartProjection g).symm).trans
            (Category.assoc _ _ _).symm) }

end Character

end QuotientStack

end WebsterWilliamson
