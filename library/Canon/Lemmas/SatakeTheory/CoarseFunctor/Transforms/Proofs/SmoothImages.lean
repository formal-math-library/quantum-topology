import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.CovectorValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.AffineCohomology

/-!
# Characteristic covectors of smooth inverse images

If a chart of a prestack maps smoothly to a chart of another one, the characteristic covectors of
the inverse image of a crystal on this chart are the pullbacks of those of the crystal.

## Main results

* `SatakeTheory.Transforms.Crystals.isCharacteristic_pull_iff`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsSpectral
  SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint TensorProduct
open SmoothCrystals (inverseImage)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X Y : ClassicalPrestack k} (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) {b : Y.obj} {w : X.obj}
  [Algebra.Smooth k (Y.p.obj b)] [Algebra.Smooth k (X.p.obj w)] (m : b ⟶ f.obj w)
  (hm : (imageMap f m).hom.toRingHom.Smooth)

include hm in
/-- **The cohomology modules of an inverse image** along a smooth map of charts. -/
theorem nonempty_chartCohomology_pull (i : ℤ) :
    letI := (imageMap f m).hom.toRingHom.toAlgebra
    haveI : IsScalarTower k (Y.p.obj b) (X.p.obj w) :=
      IsScalarTower.of_algebraMap_eq fun c => ((imageMap f m).hom.commutes c).symm
    Nonempty ((Crystals.toStable Y ⋙ chartCohomology b i) ⋙
        inverseImage k (Y.p.obj b) (X.p.obj w) ≅
      Crystals.pull f ⋙ Crystals.toStable X ⋙ chartCohomology w i) := by
  let := (imageMap f m).hom.toRingHom.toAlgebra
  have : IsScalarTower k (Y.p.obj b) (X.p.obj w) :=
    IsScalarTower.of_algebraMap_eq fun c => ((imageMap f m).hom.commutes c).symm
  have : Algebra.Smooth (Y.p.obj b) (X.p.obj w) := hm
  have : Module.Flat (Y.p.obj b) (X.p.obj w) := inferInstance
  obtain ⟨_, _⟩ := SmoothCrystals.preservesFiniteLimits_colimits_inverseImage (k := k)
    (R := Y.p.obj b) (S := X.p.obj w)
  obtain ⟨e⟩ := nonempty_chartComplex_pull f m
  obtain ⟨d⟩ := IsDerivedInverseImage.nonempty_iso_mapDerivedCategory
    (isInverseImageAlong_derivedPullback (imageMap f m).hom)
  let H := DerivedCategory.homologyFunctor
    (ModuleCat.{u} (differentialOperators k (X.p.obj w))) i
  exact ⟨Functor.isoWhiskerLeft (Crystals.toStable Y ⋙ chartComplex b)
    (((inverseImage k (Y.p.obj b) (X.p.obj w)).mapDerivedHomologyIso i).symm ≪≫
      Functor.isoWhiskerRight d.symm H) ≪≫ Functor.isoWhiskerRight e H⟩

variable {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A] {n n' : ℕ}
  (c : CoordinateSystem k (Y.p.obj b) (Fin n)) {x : X.obj} [IsDomain (X.p.obj x)]
  [IsDomain (Y.p.obj (f.obj x))] (χ : A →ₐ[k] X.p.obj x) (g : w ⟶ x)

omit [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [Algebra.Smooth k (Y.p.obj b)] [Algebra.Smooth k (X.p.obj w)] [IsNoetherianRing A] in
/-- The covectors of a module on a chart at the image of a point. -/
theorem isCharacteristic_image_iff {M : ModuleCat.{u} (differentialOperators k (Y.p.obj b))}
    (α : A →ₐ[k] End M) (η : Fin n → Y.p.obj (f.obj x)) :
    c.IsCharacteristic α (Algebra.TensorProduct.productMap χ
        ((X.p.map g).hom.comp (imageMap f m).hom)).toRingHom (algebraIso f x ∘ η) ↔
      c.IsCharacteristic α (Algebra.TensorProduct.productMap ((algebraIso f x).symm.toAlgHom.comp χ)
        (Y.p.map (m ≫ f.map g)).hom).toRingHom η := by
  let τ := algebraIso f x
  have hτ : τ.toAlgHom.comp (Algebra.TensorProduct.productMap (τ.symm.toAlgHom.comp χ)
      (Y.p.map (m ≫ f.map g)).hom) =
        Algebra.TensorProduct.productMap χ ((X.p.map g).hom.comp (imageMap f m).hom) := by
    refine Algebra.TensorProduct.ext' fun a r => ?_
    have h := AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom (imageMap_map f m g)) r
    refine (map_mul τ _ _).trans (congrArg₂ (· * ·) (τ.apply_symm_apply (χ a)) h)
  rw [← hτ]
  exact c.isCharacteristic_comp_iff _ (τ := τ.toRingEquiv.toRingHom) τ.injective _ η

variable {M : Crystals Y} (α : A →ₐ[k] End M) (c' : CoordinateSystem k (X.p.obj w) (Fin n'))

include hm in
/-- **Covectors of an inverse image on charts** are pullbacks. -/
theorem isChartCharacteristic_pull_iff (ζ : Fin n' → X.p.obj x) :
    IsChartCharacteristic (mapAction (Crystals.toStable X) (mapAction (Crystals.pull f) α)) χ c' g
        ζ ↔ ∃ η : Fin n → Y.p.obj (f.obj x),
      (∀ i, ζ i = ∑ l, (X.p.map g).hom (c'.deriv i ((imageMap f m).hom (c.coord l))) *
        algebraIso f x (η l)) ∧
      IsChartCharacteristic (mapAction (Crystals.toStable Y) α)
        ((algebraIso f x).symm.toAlgHom.comp χ) c (m ≫ f.map g) η := by
  let _ := (imageMap f m).hom.toRingHom.toAlgebra
  have : IsScalarTower k (Y.p.obj b) (X.p.obj w) :=
    IsScalarTower.of_algebraMap_eq fun c => ((imageMap f m).hom.commutes c).symm
  have : Algebra.Smooth (Y.p.obj b) (X.p.obj w) := hm
  have key (i : ℤ) : c'.IsCharacteristic (chartAction
      (mapAction (Crystals.toStable X) (mapAction (Crystals.pull f) α)) c' i)
      (Algebra.TensorProduct.productMap χ (X.p.map g).hom).toRingHom ζ ↔
        ∃ η : Fin n → X.p.obj x, (∀ i, ζ i = ∑ l,
          (X.p.map g).hom (c'.deriv i ((imageMap f m).hom (c.coord l))) * η l) ∧
            c.IsCharacteristic (chartAction (mapAction (Crystals.toStable Y) α) c i)
              (Algebra.TensorProduct.productMap χ
                ((X.p.map g).hom.comp (imageMap f m).hom)).toRingHom η := by
    obtain ⟨e⟩ := nonempty_chartCohomology_pull f m hm i
    refine (c.isCharacteristic_inverseImage_iff c'
      (chartAction (mapAction (Crystals.toStable Y) α) c i) (chartAction
        (mapAction (Crystals.toStable X) (mapAction (Crystals.pull f) α)) c' i)
      (e.app M) (fun a => e.hom.naturality (α a)) _ ζ).trans ?_
    have hq : (Algebra.TensorProduct.productMap χ (X.p.map g).hom).comp
        (Algebra.TensorProduct.map (AlgHom.id k A)
          (IsScalarTower.toAlgHom k (Y.p.obj b) (X.p.obj w))) =
        Algebra.TensorProduct.productMap χ ((X.p.map g).hom.comp (imageMap f m).hom) :=
      Algebra.TensorProduct.ext' fun a r => rfl
    refine exists_congr fun η => and_congr (forall_congr' fun j => ?_)
      (iff_of_eq (congrArg (fun q => c.IsCharacteristic
        (chartAction (mapAction (Crystals.toStable Y) α) c i) q η) (congrArg AlgHom.toRingHom hq)))
    refine iff_of_eq (congrArg (ζ j = ·) (Finset.sum_congr rfl fun l _ => congrArg (· * η l) ?_))
    exact (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _).trans
      ((congrArg (· * _) (map_one χ)).trans (one_mul _))
  let τ := algebraIso f x
  have hη (i : ℤ) (η : Fin n → Y.p.obj (f.obj x)) :=
    isCharacteristic_image_iff f m c χ g (chartAction (mapAction (Crystals.toStable Y) α) c i) η
  refine ⟨fun ⟨_, i, h⟩ => ?_, fun ⟨η, h, _, i, h'⟩ =>
    ⟨‹_›, i, (key i).2 ⟨τ ∘ η, h, (hη i η).2 h'⟩⟩⟩
  obtain ⟨η, h, h'⟩ := (key i).1 h
  have h₁ : τ ∘ τ.symm ∘ η = η := funext fun l => τ.apply_symm_apply (η l)
  refine ⟨τ.symm ∘ η, fun j => (h j).trans (Finset.sum_congr rfl fun l _ =>
    congrArg (_ * ·) (congrFun h₁ l).symm), ‹_›, i, (hη i _).1 (h₁.symm ▸ h')⟩

variable {α χ g} (hX : X.HasFibreProducts) (hY : Y.HasFibreProducts) (hx : IsField (X.p.obj x))
  (hw : X.HasInfinitesimalLifting w) (hb : Y.HasInfinitesimalLifting b)

include hm hX hY hx hw hb c c' g in
/-- **Covectors of an inverse image** are pullbacks, near a point with a chart that maps smoothly to
a chart. -/
theorem Crystals.isCharacteristic_pull_iff {ξ : Covector x} :
    Crystals.IsCharacteristic (mapAction (Crystals.pull f) α) χ ξ ↔
      ∃ η : Covector (f.obj x), η.pullback f = ξ ∧
        Crystals.IsCharacteristic α ((algebraIso f x).symm.toAlgHom.comp χ) η := by
  have hfx : IsField (Y.p.obj (f.obj x)) := MulEquiv.isField hx (algebraIso f x).toMulEquiv
  have hc (b : X.obj) : ∃ (v : X.obj) (m : w ⟶ v) (n : b ⟶ v),
      ∀ ⦃y : X.obj⦄ (f : w ⟶ y) (g : b ⟶ y), ∃! t : v ⟶ y, m ≫ t = f ∧ n ≫ t = g :=
    (hX w b).imp fun _ h => h.imp fun _ h => h.imp fun _ h _ f g => h.1 f g
  refine (isCharacteristic_iff hX hx hw c' g).trans
    ((isChartCharacteristic_pull_iff f m hm c χ g α c' _).trans ?_)
  constructor
  · rintro ⟨η, h, h'⟩
    obtain ⟨ζ, hζ, rfl⟩ := exists_isCharacteristic hY hfx hb c (m ≫ f.map g) h'
    refine ⟨ζ, Covector.eq_of_coordinates_eq hw hc c' (g := g) (funext fun i => ?_), hζ⟩
    exact (Covector.coordinates_pullback f m c c' ζ i).trans (h i).symm
  · rintro ⟨η, rfl, h⟩
    exact ⟨_, Covector.coordinates_pullback f m c c' η, (isCharacteristic_iff hY hfx hb c _).1 h⟩

end SatakeTheory.Transforms

end
