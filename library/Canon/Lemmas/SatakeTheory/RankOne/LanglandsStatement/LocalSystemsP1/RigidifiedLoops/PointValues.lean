import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.ChartLoopsConnected.CoordinateSheets
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.ConstantFamilies
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.DiscreteRigidified.FinitePoints
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.DiscreteSections.Charts

/-!
# Natural families on the points of a chart are determined at a rational point

Let the functions on a chart sheet with equal images in the first order thickening be the
constants.  A family of maps out of an
algebra `H` into the values in an algebra `R` of the points of finite type and of a rational
point, natural in the point, is determined by its value at the rational point.

## Main results

* `LanglandsStatement.PointedPoints.map_values_some`: the values of a map of points.
* `LanglandsStatement.PointedPoints.eq_of_eq_ratIndex`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry
open DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
  SatakeTheory.RankOne.DerivedGeometry.DeRhamLine.LinePoint
open LanglandsStatement.FormalLine (SheetsOf sheetsIncl thickPoint IsChartSheet)
open scoped TensorProduct

noncomputable section

namespace SatakeTheory.RankOne.LanglandsStatement.PointedPoints

open SatakeTheory.RankOne.LanglandsStatement.ProjectiveLine (pointsFunctorOf)

variable {k : Type u} [Field k] {Ψ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k}
  {X : Over (Spec (CommRingCat.of k))} {p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {R : CommAlgCat.{u} k}

/-- Between points of finite type the values are the maps of the pushed points. -/
theorem map_values_some {z w : FinitePoints Ψ X} (f : z ⟶ w) :
    (values Ψ p R).map ((someFunctor Ψ p).map f) =
      CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id k R) f.1.hom.hom) := by
  simp [values, someFunctor, pushed]
  rfl

variable [CharZero k] {c : ∀ A : CommAlgCat.{u} k, (pointsFunctorOf k X).obj A → A}
  {hmap : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) (q : (pointsFunctorOf k X).obj A),
    c B ((pointsFunctorOf k X).map f q) = f.hom (c A q)}
  {t : SheetsOf (coordinateSheets hmap)}
  {H : CommAlgCat.{u} k} {φ φ' : ∀ i : Index Ψ p, H ⟶ (values Ψ p R).obj i}

/-- **Natural families are determined at the rational point.** -/
theorem eq_of_eq_ratIndex (e : Ψ ≅ CommAlgCat.nilradicalReduction k)
    (ht : IsChartSheet t finitePoints_thickening_mem)
    (hconst : ∀ q : t ⟶ thickPoint finitePoints_thickening_mem t 2,
      ((sheetsIncl _).map q).toAlgHom (coord k ((sheetsIncl _).obj t).alg) =
          coord k (((sheetsIncl _).obj t).thickening 2).alg →
        ∀ a, ((sheetsIncl _).map q).toAlgHom a =
            (((sheetsIncl _).obj t).toThickening 2).toAlgHom a →
          a ∈ Set.range (algebraMap k ((sheetsIncl _).obj t).alg))
    (hφ : ∀ {i j} (f : i ⟶ j), φ i ≫ (values Ψ p R).map f = φ j)
    (hφ' : ∀ {i j} (f : i ⟶ j), φ' i ≫ (values Ψ p R).map f = φ' j)
    (h : φ (ratIndex Ψ p) = φ' (ratIndex Ψ p)) (i : Index Ψ p) : φ i = φ' i := by
  let L : CoordinatePoints hmap ⥤ FinitePoints Ψ X := sheetsElements hmap ⋙
    CategoryOfElements.map
      (Functor.whiskerLeft finiteTypeProp.ι (Functor.whiskerRight e.inv (pointsFunctorOf k X)))
  have : L.EssSurj := by
    have : (CategoryOfElements.map (Functor.whiskerLeft finiteTypeProp.ι
        (Functor.whiskerRight e.inv (pointsFunctorOf k X)))).IsEquivalence :=
      InfinityCat.isEquivalence_elementsMap _
    have : L.IsEquivalence := inferInstance
    infer_instance
  obtain ⟨z₀, ⟨i₀⟩⟩ : ∃ z, Nonempty (L.obj z ≅ groundPoint Ψ p) :=
    ⟨L.objPreimage _, ⟨L.objObjPreimageIso _⟩⟩
  have : Nontrivial z₀.1.obj.alg :=
    have : Nontrivial (groundPoint Ψ p).1.obj := inferInstanceAs (Nontrivial k)
    RingHom.domain_nontrivial i₀.hom.1.hom.hom.toRingHom
  -- equality at the index of a point moves along maps
  have move : ∀ {i j : Index Ψ p}, (i ⟶ j) → φ i = φ' i → φ j = φ' j := fun f hij => by
    rw [← hφ f, hij, hφ' f]
  have h₀ : φ (some (L.obj z₀)) = φ' (some (L.obj z₀)) :=
    move (InducedCategory.homMk i₀.inv : ratIndex Ψ p ⟶ some (L.obj z₀)) h
  have hsome : ∀ z, φ (some (L.obj z)) = φ' (some (L.obj z)) := by
    intro z
    refine CommAlgCat.hom_ext (AlgHom.ext fun a => ?_)
    let Pts := SheetsOf (coordinateSheets hmap)
    let inc := sheetsIncl (coordinateSheets hmap)
    let σ (z : Pts) : (R ⊗[k] (inc.obj z).alg) ≃ₗ[k]
        (inc.obj z).alg ⊗[k] R := TensorProduct.comm k _ _
    let x (ψ : ∀ i : Index Ψ p, H ⟶ (values Ψ p R).obj i) (z : Pts) :
        (inc.obj z).alg ⊗[k] R :=
      σ z ((ψ (some (L.obj (AsSmall.down.obj z)))).hom a)
    have nat : ∀ ψ : ∀ i : Index Ψ p, H ⟶ (values Ψ p R).obj i,
        (∀ {i j} (f : i ⟶ j), ψ i ≫ (values Ψ p R).map f = ψ j) → ∀ {z w : Pts} (f : z ⟶ w),
          LinearMap.rTensor R (inc.map f).toAlgHom.toLinearMap (x ψ z) = x ψ w := by
      intro ψ hψ z w f
      have e₁ := hψ ((someFunctor Ψ p).map (L.map (AsSmall.down.map f)))
      rw [map_values_some] at e₁
      have h₁ := AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom e₁) a
      refine Eq.trans ?_ (congrArg (σ w) h₁)
      exact LinearMap.congr_fun
        (f := LinearMap.rTensor R (inc.map f).toAlgHom.toLinearMap ∘ₗ
          (σ z).toLinearMap)
        (g := (σ w).toLinearMap ∘ₗ
          (Algebra.TensorProduct.map (AlgHom.id k R)
            (inc.map f).toAlgHom).toLinearMap)
        (TensorProduct.ext' fun _ _ => rfl) ((ψ (some (L.obj (AsSmall.down.obj z)))).hom a)
    obtain ⟨n, hn⟩ := FormalLine.exists_eq_one_tmul ht hconst (fun z => x φ z - x φ' z)
      fun f => by rw [map_sub, nat φ hφ f, nat φ' hφ' f]
    let u₀ : SheetsOf (coordinateSheets hmap) := AsSmall.up.obj z₀
    have hn₀ : (1 : z₀.1.obj.alg) ⊗ₜ[k] n = 0 :=
      (hn u₀).symm.trans (sub_eq_zero.2 (congrArg (fun g => σ u₀ (g.hom a)) h₀))
    have hn' : n = 0 := Algebra.TensorProduct.includeRight_injective (A := z₀.1.obj.alg) (B := R)
      (RingHom.injective _) (hn₀.trans (map_zero _).symm)
    refine (σ (AsSmall.up.obj z)).injective (sub_eq_zero.1 ((hn (AsSmall.up.obj z)).trans ?_))
    rw [hn', TensorProduct.tmul_zero]
  match i with
  | none => exact h
  | some w =>
    exact move (i := some (L.obj (L.objPreimage w))) (j := some w)
      (InducedCategory.homMk (L.objObjPreimageIso w).hom) (hsome _)

end SatakeTheory.RankOne.LanglandsStatement.PointedPoints

end
