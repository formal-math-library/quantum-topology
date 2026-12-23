import Canon.Lemmas.DerivedGeometry.Covectors.Descent
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.CharacteristicActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartCohomology
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.SmoothCoproducts

/-!
# Characteristic covectors of crystals on prestacks

A crystal on a prestack has a characteristic variety: a covector at a point belongs to it if its
values on a smooth chart belong to the characteristic variety of a cohomology module over the
operators.  This does not depend on the chart.  If an algebra `A` acts on the crystal the points
may have values in an `A`-algebra.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.HasFibreProducts`: the diagonal is affine of finite type.
* `SatakeTheory.CoarseFunctor.Joint.IsCharacteristic`: the characteristic variety.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.isCharacteristic_iff`: independence of the chart.
* `SatakeTheory.CoarseFunctor.Joint.exists_isCharacteristic`: covectors of a chart descend.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack TensorProduct
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh)

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] (X : ClassicalPrestack k)

/-- Any two points of the prestack have a fibre product, of finite type if they are. -/
def HasFibreProducts : Prop :=
  ∀ a b : X.obj, ∃ (c : X.obj) (m : a ⟶ c) (n : b ⟶ c),
    (∀ {y : X.obj} (f : a ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g) ∧
      (Algebra.FiniteType k (X.p.obj a) → Algebra.FiniteType k (X.p.obj b) →
        Algebra.FiniteType k (X.p.obj c))

/-- Smooth charts have smooth fibre products. -/
theorem HasFibreProducts.haveSmoothCoproduct {X : ClassicalPrestack k} (hX : X.HasFibreProducts)
    {a b : X.obj}
    (ha : X.HasInfinitesimalLifting a) (hb : X.HasInfinitesimalLifting b)
    [Algebra.Smooth k (X.p.obj a)] [Algebra.Smooth k (X.p.obj b)] : HaveSmoothCoproduct a b := by
  obtain ⟨c, m, n, h, hc⟩ := hX a b
  have := hc inferInstance inferInstance
  exact ⟨c, m, n, h, SatakeTheory.CoarseFunctor.smooth_of_coproduct hb h,
    SatakeTheory.CoarseFunctor.smooth_of_coproduct ha fun f g => by simpa only [and_comm] using h g f⟩

open AlgebraicGeometry ClassicalLanglands LanglandsStatement in
/-- The gerbe of square roots on the stack of bundles has fibre products of points. -/
theorem hasFibreProducts_squareRootGerbe_bunStack [IsAlgClosed k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] {C : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve C.hom]
    (L : StackLine (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))) :
    (squareRootGerbe L).HasFibreProducts :=
  exists_coproduct_squareRootGerbe_bunStack L

end DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k} {F : StableHomotopy (isStableCategory_qcoh X.deRham)}
  {A : Type u} [CommRing A] [Algebra k A] (α : A →ₐ[k] End F)

section Chart

variable {w : X.obj} [Algebra.Smooth k (X.p.obj w)] {n : ℕ}
  (c : CoordinateSystem k (X.p.obj w) (Fin n)) (i : ℤ)

/-- The action of an algebra on the cohomology modules of a crystal. -/
def chartAction : A →ₐ[k] End ((chartCohomology w i).obj F) :=
  haveI := linear_chartCohomology i c
  ((chartCohomology w i).mapEndAlgHom F).comp α

end Chart

variable {x : X.obj} [IsDomain (X.p.obj x)] (χ : A →ₐ[k] X.p.obj x)

/-- In coordinates on a smooth chart, a covector belongs to the characteristic variety of a
cohomology module. -/
def IsChartCharacteristic ⦃w : X.obj⦄ ⦃n : ℕ⦄ (c : CoordinateSystem k (X.p.obj w) (Fin n))
    (g : w ⟶ x) (η : Fin n → X.p.obj x) : Prop :=
  ∃ (_ : Algebra.Smooth k (X.p.obj w)) (i : ℤ), c.IsCharacteristic (chartAction α c i)
    (Algebra.TensorProduct.productMap χ (X.p.map g).hom).toRingHom η

/-- The condition is local for smooth maps. -/
theorem isSmoothLocal_isChartCharacteristic [IsNoetherianRing A] :
    IsSmoothLocal (IsChartCharacteristic α χ) := by
  intro w w' n n' c c' m g ζ hw hm
  have hw' : Algebra.Smooth k (X.p.obj w') := smooth_of_smooth_map hm
  let _ := (X.p.map m).hom.toRingHom.toAlgebra
  have : IsScalarTower k (X.p.obj w) (X.p.obj w') :=
    IsScalarTower.of_algebraMap_eq fun c => ((X.p.map m).hom.commutes c).symm
  have : Algebra.Smooth (X.p.obj w) (X.p.obj w') := hm
  have key (i : ℤ) : c'.IsCharacteristic (chartAction α c' i)
      (Algebra.TensorProduct.productMap χ (X.p.map g).hom).toRingHom ζ ↔
        ∃ η : Fin n → X.p.obj x,
          (∀ i, ζ i = ∑ l, (X.p.map g).hom (c'.deriv i ((X.p.map m).hom (c.coord l))) * η l) ∧
            c.IsCharacteristic (chartAction α c i)
              (Algebra.TensorProduct.productMap χ (X.p.map (m ≫ g)).hom).toRingHom η := by
    obtain ⟨e⟩ := nonempty_chartCohomology_iso i m hm
    refine (c.isCharacteristic_inverseImage_iff c' (chartAction α c i) (chartAction α c' i)
      (e.app F) (fun a => e.hom.naturality (α a)) _ ζ).trans ?_
    have hq : (Algebra.TensorProduct.productMap χ (X.p.map g).hom).comp
        (Algebra.TensorProduct.map (AlgHom.id k A)
          (IsScalarTower.toAlgHom k (X.p.obj w) (X.p.obj w'))) =
        Algebra.TensorProduct.productMap χ (X.p.map (m ≫ g)).hom := by
      refine Algebra.TensorProduct.ext' fun a r => ?_
      rw [Functor.map_comp]
      rfl
    refine exists_congr fun η => and_congr (forall_congr' fun j => ?_)
      (iff_of_eq (congrArg (fun f => c.IsCharacteristic (chartAction α c i) f η)
        (congrArg AlgHom.toRingHom hq)))
    refine iff_of_eq (congrArg (ζ j = ·) (Finset.sum_congr rfl fun l _ => congrArg (· * η l) ?_))
    exact (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _).trans
      ((congrArg (· * _) (map_one χ)).trans (one_mul _))
  refine ⟨fun ⟨_, i, h⟩ => ?_, fun ⟨η, h, _, i, h'⟩ => ⟨hw', i, (key i).2 ⟨η, h, h'⟩⟩⟩
  obtain ⟨η, h, h'⟩ := (key i).1 h
  exact ⟨η, h, hw, i, h'⟩

/-- **The characteristic variety of a crystal**: a covector belongs to it if it does on a smooth
chart. -/
def IsCharacteristic (ξ : Covector x) : Prop :=
  ∃ (w : X.obj) (_ : X.HasInfinitesimalLifting w) (n : ℕ)
    (c : CoordinateSystem k (X.p.obj w) (Fin n)) (g : w ⟶ x),
      IsChartCharacteristic α χ c g (ξ.coordinates c g)

variable {α χ} [IsNoetherianRing A] (hX : X.HasFibreProducts) (hx : IsField (X.p.obj x)) {w : X.obj}
  [Algebra.Smooth k (X.p.obj w)] (hw : X.HasInfinitesimalLifting w) {n : ℕ}
  (c : CoordinateSystem k (X.p.obj w) (Fin n)) (g : w ⟶ x)

include hX hx hw

/-- **Independence of the chart**. -/
theorem isCharacteristic_iff {ξ : Covector x} :
    IsCharacteristic α χ ξ ↔ IsChartCharacteristic α χ c g (ξ.coordinates c g) := by
  refine ⟨fun ⟨w', hw', n', c', g', h⟩ => ?_, fun h => ⟨w, hw, n, c, g, h⟩⟩
  obtain ⟨_, -⟩ := id h
  exact ((isSmoothLocal_isChartCharacteristic α χ).coordinates_iff c' c ξ hx
    (hX.haveSmoothCoproduct hw' hw) g' g).1 h

/-- **Characteristic covectors of a chart descend**. -/
theorem exists_isCharacteristic {η : Fin n → X.p.obj x} (h : IsChartCharacteristic α χ c g η) :
    ∃ ξ : Covector x, IsCharacteristic α χ ξ ∧ ξ.coordinates c g = η := by
  obtain ⟨ξ, rfl⟩ := (isSmoothLocal_isChartCharacteristic α χ).exists_covector c hx hw
    (fun b => (hX w b).imp fun _ h => h.imp fun _ h => h.imp fun _ h _ f g => h.1 f g)
    (hX.haveSmoothCoproduct hw hw) h
  exact ⟨ξ, ⟨w, hw, n, c, g, h⟩, rfl⟩

end SatakeTheory.CoarseFunctor.Joint

end
