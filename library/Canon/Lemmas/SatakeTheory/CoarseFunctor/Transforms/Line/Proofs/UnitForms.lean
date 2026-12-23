import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.UniversalForms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.Acyclic
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.PointImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.TrivialBundles

/-!
# Linear forms with value one at the points of affine space

The linear forms with value one at the vectors in affine space are given by maps out of smooth
algebras, which are polynomial near each vector over a field.  They are the splittings of trivial
vector bundles.

## Main definition

* `SatakeTheory.Transforms.unitForms`

## Main results

* `SatakeTheory.Transforms.hasUniversalPoints_unitForms`
* `SatakeTheory.Transforms.hasUniversalPoints_polynomialMaps_unitForms`
* `SatakeTheory.Transforms.exists_isPointEquivalence_unitForms`: splittings of trivial bundles.
-/

noncomputable section

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.ClassicalPrestack
open AlgebraicGeometry (Scheme Spec algSpec)

namespace SatakeTheory.Transforms

variable (k : Type u) [Field k] (n : ℕ)

variable {k n} in
/-- The coordinates of a point of affine space. -/
def affineCoordinate (z : (schemePoints (affineSpace k n)).obj) (i : Fin n) : z.1 :=
  (universalHom z).1.hom (MvPolynomial.X i)

variable {k n} in
/-- Maps of points keep the coordinates. -/
theorem affineCoordinate_map {z z' : (schemePoints (affineSpace k n)).obj} (f : z ⟶ z')
    (i : Fin n) : affineCoordinate z' i = f.1.hom (affineCoordinate z i) :=
  congrArg (fun g => g.1.hom (MvPolynomial.X i)) (universalHom_comp f).symm

/-- The linear forms with value one at the points of affine space. -/
def unitForms : (schemePoints (affineSpace k n)).obj ⥤ Type u where
  obj z := {y : Fin n → z.1 // ∑ i, affineCoordinate z i * y i = 1}
  map {z z'} f := TypeCat.ofHom fun y => ⟨fun i => f.1.hom (y.1 i), by
    simp_rw [affineCoordinate_map f, ← map_mul, ← map_sum, y.2, map_one]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable {k n} {G : CommAlgCat.{u} k ⥤ Type u}

/-- Linear forms with value one are affine over each map to affine space. -/
theorem hasUniversalPoints_comp_unitForms {Q : MorphismProperty (CommAlgCat.{u} k)}
    (a : G ⟶ (Scheme.schemePoints (.of k)).obj (affineSpace k n))
    (h : ∀ (z : (ofFunctor G).obj) {B : CommAlgCat.{u} k} {j : z.1 ⟶ B} {v : Fin n → B},
      j.hom.toRingHom.FinitePresentation →
        IsUniversalForm (affineCoordinate ((ofFunctorMap a).obj z)) j v → Q j) :
    HasUniversalPoints Q (elementsProj _ ((ofFunctorMap a).toFunctor ⋙ unitForms k n)) := by
  refine hasUniversalPoints_elementsProj fun z => ?_
  obtain ⟨B, j, v, hj, hv⟩ := exists_isUniversalForm (affineCoordinate ((ofFunctorMap a).obj z))
  have hc {z z' : (ofFunctor G).obj} (f : z ⟶ z') (i : Fin n) :
      affineCoordinate ((ofFunctorMap a).obj z') i =
        f.1.hom (affineCoordinate ((ofFunctorMap a).obj z) i) :=
    affineCoordinate_map ((ofFunctorMap a).map f) i
  let c : (ofFunctor G).obj := ⟨B, G.map j z.2⟩
  let m : z ⟶ c := ⟨j, rfl⟩
  refine ⟨c, m, ⟨v, (Finset.sum_congr rfl fun i _ => congrArg (· * v i) (hc m i)).trans hv.1⟩,
    h z hj hv, fun {y} f w => ?_⟩
  obtain ⟨t, ⟨ht, ht'⟩, ht₀⟩ := hv.2 y.1 f.1 w.1
    ((Finset.sum_congr rfl fun i _ => congrArg (· * w.1 i) (hc f i).symm).trans w.2)
  refine ⟨⟨t, ?_⟩, ⟨CategoryOfElements.ext _ _ _ ht, Subtype.ext (funext ht')⟩, fun t' h' =>
    CategoryOfElements.ext _ _ _ (ht₀ _ ⟨congrArg Subtype.val h'.1,
      congrFun (congrArg Subtype.val h'.2)⟩)⟩
  exact (Functor.map_comp_apply G j t z.2).symm.trans
    ((congrArg (fun f => G.map f z.2) ht).trans f.2)

variable (k n) in
/-- **Linear forms with value one** are affine and smooth over affine space. -/
theorem hasUniversalPoints_unitForms :
    HasUniversalPoints (smoothMaps k) (elementsProj _ (unitForms k n)) :=
  hasUniversalPoints_comp_unitForms (𝟙 _) fun _ _ _ _ hj h =>
    RingHom.smooth_def.2 ⟨h.formallySmooth, hj⟩

/-- They are polynomial at points over fields. -/
theorem hasUniversalPoints_polynomialMaps_unitForms {K : Type u} [Field K] [Algebra k K]
    (y : (algSpec (.of k)).obj (op (.of k K)) ⟶ affineSpace k n) {i : Fin n}
    (hy : affineCoordinate ⟨.of k K, y⟩ i ≠ 0) :
    HasUniversalPoints (polynomialMaps k)
      (elementsProj _ ((schemeMap y).toFunctor ⋙ unitForms k n)) :=
  hasUniversalPoints_comp_unitForms _ fun z _ _ _ _ h => h.mem_polynomialMaps (i := i) (by
    have e : ⟨.of k K, y⟩ = (schemeMap y).obj (universalPoint (.of k K)) :=
      Sigma.ext rfl (heq_of_eq (Category.id_comp y).symm)
    have h' : IsUnit (affineCoordinate ((schemeMap y).obj (universalPoint (.of k K))) i) :=
      e ▸ (isUnit_iff_ne_zero (G₀ := K)).2 hy
    rw [affineCoordinate_map ((schemeMap y).map (universalHom z))]
    exact h'.map _)

/-- The linear form with given coefficients. -/
abbrev linearForm {R : Type*} [CommRing R] (y : Fin n → R) : (Fin n → R) →ₗ[R] R :=
  Fintype.linearCombination R y

theorem linearForm_apply {R : Type*} [CommRing R] (y v : Fin n → R) :
    linearForm y v = ∑ i, v i * y i :=
  Fintype.linearCombination_apply R y v

/-- Maps of algebras between splittings by linear forms keep the vectors and the forms. -/
theorem splittings_map_eq_iff {R S : CommAlgCat.{u} k} (g : R ⟶ S) {v y : Fin n → R}
    {v' y' : Fin n → S} (h : linearForm y v = 1) (h' : linearForm y' v' = 1) :
    ((trivialBundle k n).toFunctor ⋙ splittings k n).map g
        ⟨(v, LinearMap.ker (linearForm y)), isCompl_span_ker h⟩ =
      ⟨(v', LinearMap.ker (linearForm y')), isCompl_span_ker h'⟩ ↔
        (∀ i, g (v i) = v' i) ∧ ∀ i, g (y i) = y' i := by
  have hle : Submodule.span S ((fun (x : Fin n → R) i => g (x i)) '' LinearMap.ker (linearForm y)) ≤
      LinearMap.ker (linearForm fun i => g (y i)) := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have hx' := congrArg g (hx : linearForm y x = 0)
    rw [linearForm_apply, map_sum, map_zero] at hx'
    exact (linearForm_apply _ _).trans ((Finset.sum_congr rfl fun i _ =>
      (map_mul g.hom _ _).symm).trans hx')
  have h₁ : linearForm (fun i => g (y i)) (fun i => g (v i)) = 1 := by
    have h' := congrArg g h
    rw [linearForm_apply, map_sum, map_one] at h'
    exact (linearForm_apply _ _).trans ((Finset.sum_congr rfl fun i _ =>
      (map_mul g.hom _ _).symm).trans h')
  refine ⟨fun e => ?_, fun ⟨hv, hy⟩ => ?_⟩
  · obtain rfl : (fun i => g (v i)) = v' := congrArg (fun p => p.1.1) e
    have e' := eq_of_ker_le h' h₁ ((congrArg (fun p => p.1.2) e).symm.trans_le hle)
    refine ⟨fun _ => rfl, fun i => ?_⟩
    have := congrArg (· (Pi.single i 1)) e'
    simpa using this.symm
  · obtain rfl : (fun i => g (v i)) = v' := funext hv
    obtain rfl : (fun i => g (y i)) = y' := funext hy
    let p := ((trivialBundle k n).toFunctor ⋙ splittings k n).map g
      ⟨(v, LinearMap.ker (linearForm y)), isCompl_span_ker h⟩
    obtain ⟨χ, hχ, hχ'⟩ := exists_ker_eq p.2.1 p.2.2
    exact Subtype.ext (Prod.ext rfl
      (hχ'.symm.trans (congrArg LinearMap.ker (eq_of_ker_le hχ h' (hχ'.trans_le hle)))))

/-- Maps of algebras that keep the coordinates are maps of points. -/
theorem exists_hom_of_coordinates {z z' : (schemePoints (affineSpace k n)).obj} (g : z.1 ⟶ z'.1)
    (h : ∀ i, g (affineCoordinate z i) = affineCoordinate z' i) : ∃ f : z ⟶ z', f.1 = g := by
  have hg : (universalHom z).1 ≫ g = (universalHom z').1 :=
    CommAlgCat.hom_ext (MvPolynomial.algHom_ext h)
  let F := (Scheme.schemePoints (.of k)).obj (affineSpace k n)
  exact ⟨⟨g, (congrArg (F.map g) (universalHom z).2.symm).trans
    ((Functor.map_comp_apply F _ g _).symm.trans ((congrArg (fun f => F.map f _) hg).trans
      (universalHom z').2))⟩, rfl⟩

/-- The point of affine space with given coordinates. -/
theorem exists_affineCoordinate_eq {R : CommAlgCat.{u} k} (v : Fin n → R) :
    ∃ x : (algSpec (.of k)).obj (op R) ⟶ affineSpace k n, affineCoordinate ⟨R, x⟩ = v := by
  let φ : .of k (MvPolynomial (Fin n) k) ⟶ R := CommAlgCat.ofHom (MvPolynomial.aeval v)
  refine ⟨((affineMap φ).obj (universalPoint R)).2, funext fun i => ?_⟩
  exact (congrArg (fun f => f.hom (MvPolynomial.X i)) (universalHom_affineMap φ)).trans
    (MvPolynomial.aeval_X v i)

variable (k n) in
/-- **Splittings of trivial vector bundles** are linear forms with value one at vectors. -/
theorem exists_isPointEquivalence_unitForms :
    ∃ e : (elementsPrestack (base k) ((trivialBundle k n).toFunctor ⋙
        splittings k n)).toBasedCategory ⥤ᵇ (elementsPrestack _ (unitForms k n)).toBasedCategory,
      IsPointEquivalence e := by
  have h (a : (elementsPrestack _ (unitForms k n)).obj) :
      linearForm a.2.1 (affineCoordinate a.1) = 1 := (linearForm_apply _ _).trans a.2.2
  let E : (elementsPrestack _ (unitForms k n)).toBasedCategory ⥤ᵇ
      (elementsPrestack (base k) ((trivialBundle k n).toFunctor ⋙
        splittings k n)).toBasedCategory :=
    { obj a := ⟨a.1.1, ⟨(affineCoordinate a.1, LinearMap.ker (linearForm a.2.1)),
        isCompl_span_ker (h a)⟩⟩
      map {a b} f := ⟨f.1.1, (splittings_map_eq_iff f.1.1 (h a) (h b)).2
        ⟨fun i => (affineCoordinate_map f.1 i).symm, congrFun (congrArg Subtype.val f.2)⟩⟩
      map_id _ := rfl
      map_comp _ _ := rfl
      w := rfl }
  have hE : IsPointEquivalence E := by
    refine ⟨fun a b => ⟨fun f g e => ?_, fun f => ?_⟩, fun y => ?_⟩
    · have e' : f.1.1 = g.1.1 := congrArg (·.1) e
      exact CategoryOfElements.ext _ _ _ (CategoryOfElements.ext _ _ _ e')
    · obtain ⟨h₁, h₂⟩ := (splittings_map_eq_iff f.1 (h a) (h b)).1 f.2
      obtain ⟨g, hg⟩ := exists_hom_of_coordinates f.1 h₁
      exact ⟨⟨g, Subtype.ext (funext fun i => (congrArg (fun f => f.hom (a.2.1 i)) hg).trans
        (h₂ i))⟩, CategoryOfElements.ext _ _ _ hg⟩
    · let R : CommAlgCat.{u} k := y.1
      obtain ⟨χ, hχ, hχ'⟩ := exists_ker_eq (R := R) (M := Fin n → R) y.2.2.1 y.2.2.2
      obtain ⟨x, hx⟩ := exists_affineCoordinate_eq (R := R) y.2.1.1
      have hw : linearForm (fun i => χ (Pi.single i (1 : R))) = χ :=
        (Pi.basisFun R (Fin n)).ext fun i => by simp
      let a : (elementsPrestack _ (unitForms k n)).obj :=
        ⟨⟨R, x⟩, ⟨fun i => χ (Pi.single i (1 : R)), (linearForm_apply _ _).symm.trans
          ((congrArg₂ (fun f v => f v) hw hx).trans hχ)⟩⟩
      have ha : E.obj a = y := Sigma.ext rfl (heq_of_eq (Subtype.ext (Prod.ext hx
        ((congrArg LinearMap.ker hw).trans hχ'))))
      exact ha ▸ ⟨a, 𝟙 _, IsHomLift.id rfl⟩
  obtain ⟨e, he, -⟩ := hE.exists_extension (E := BasedFunctor.id _)
    ⟨fun _ _ => Function.bijective_id, fun y => ⟨y, 𝟙 y, IsHomLift.id rfl⟩⟩
  exact ⟨e, he⟩

end SatakeTheory.Transforms

end
