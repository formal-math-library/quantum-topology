import Canon.Lemmas.Subfactor.EvenPartForm
import Canon.Lemmas.Subfactor.InnerProductBimoduleEquivalence
import Canon.Lemmas.Subfactor.SectorModel.EssImage
import Canon.Lemmas.Subfactor.UnitaryLift
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.SubcategoryLift
import Canon.Subfactor.UnitaryBimodFunctor
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# The unitary monoidal equivalence onto the even part

Let `Φ` be a fully faithful linear monoidal functor from a fusion category `D` with a dagger to
the bimodules over an algebra `A` with an involution, whose essential image is a monoidal class
`K` of bimodules. Its lift through the full subcategory on `K` is a tensor equivalence; it
carries a monoid object `a` of `D` to a monoid object `b` of the subcategory as soon as `Φ`
carries `a` to `b`, and a unitary lift of `Φ` (`Subfactor.UnitaryLift`) makes it a unitary
functor to the bimodules of `K` for the inner products of the lift
(`Subfactor.IsUnitaryBimodFunctor`). When `D` is a unitary fusion category in the sense of
C*-categories and the involution of `A` is definite, every bimodule of `K` with every inner
product is isometrically isomorphic to a value of the lift, so that the lift with its inner
products is a unitary monoidal equivalence onto the bimodules of `K` with their inner products
(`Subfactor.IsUnitaryBimodEquivalence`).

For a subfactor `N ≤ R` of finite index and a functor `Φ` to the bimodules over `N` that carries
an algebra object `a` generating `D` to the algebra `R`, the class `K` is that of the even
bimodules: `Φ`, seen as a functor to the even part of `N ≤ R`, with the inner products of the
lift is a unitary monoidal equivalence onto the even part
(`Subfactor.EvenPart.UnitaryMonoidalEquivalence`) that carries `a` to the algebra `R` of the even
part.

## Main statements

* `Subfactor.UnitaryLift.isUnitaryBimodFunctor_lift`: a unitary lift of `Φ` makes the lift of
  `Φ` through a full subcategory a unitary functor for its inner products.
* `Subfactor.UnitaryLift.exists_iso_lift_isometry`: a bimodule with an inner product that is
  isomorphic to a value of `Φ` is isometrically isomorphic to it.
* `Subfactor.exists_isUnitaryBimodEquivalence_of_unitaryLift`: the lift of `Φ` through its
  essential image is a unitary monoidal equivalence that carries `a` to `b`.
* `Subfactor.exists_unitaryMonoidalEquivalence_of_carriesAlgebra`: the unitary monoidal
  equivalence of `D` onto the even part of a subfactor.
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped MonObj

universe w v₁ u₁ u

namespace Subfactor

section Algebra

variable {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A]
  (K : ObjectProperty (BimodCatB ℂ A)) [K.IsMonoidal]
  {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [DaggerCategory D] (Φ : D ⥤ BimodCatB ℂ A) [Φ.Monoidal]

/-- A unitary lift of a monoidal functor `Φ` to bimodules whose values lie in a monoidal class
`K` makes the lift of `Φ` through the full subcategory on `K` a unitary functor for the inner
products of the lift: the images of morphisms and the structure maps are those of `Φ`. -/
theorem UnitaryLift.isUnitaryBimodFunctor_lift (L : UnitaryLift Φ) (hK : ∀ d, K (Φ.obj d)) :
    letI := SubcategoryLift.monoidal K Φ hK
    IsUnitaryBimodFunctor (K.lift Φ hK) L.form :=
  ⟨fun g y x => L.map_dagger g y x,
    fun u v x x' y y' => (L.μ_isometry u v _ _).trans
      (BimodPairing.tensor_tmul (L.form u) (L.form v) x x' y y'),
    fun a b => (L.ε_isometry _ _).trans (BimodPairing.unit_apply a b)⟩

omit [K.IsMonoidal] in
/-- A bimodule `X` of the class `K` with an inner product `ψ` that is isomorphic to a value
`Φ d` of a full and faithful functor `Φ` on a unitary fusion category in the sense of
C*-categories is isometrically isomorphic to it, for the inner product of a unitary lift of `Φ`:
a unitary isomorphism of bimodules with inner products preserves the inner products. -/
theorem UnitaryLift.exists_iso_lift_isometry [StarModule ℂ A] [IsStarDefinite A] [IsFusion ℂ D]
    [IsCStarFusion D] [Φ.Additive] [Φ.Linear ℂ] [Φ.Full] [Φ.Faithful] (L : UnitaryLift Φ)
    (hK : ∀ d, K (Φ.obj d)) (X : K.FullSubcategory) (ψ : BimodPairing X.obj.toModuleCat) {d : D}
    (i₀ : Φ.obj d ≅ X.obj) :
    ∃ i : (K.lift Φ hK).obj d ≅ X, ∀ x y : Φ.obj d,
      ψ (i.hom.hom.hom x) (i.hom.hom.hom y) = L.form d x y := by
  obtain ⟨u, hu⟩ := FormBimod.exists_unitary_iso_lift K Φ hK L ⟨X, ψ⟩ i₀
  refine ⟨(inducedFunctor FormBimod.obj).mapIso u, fun x y => ?_⟩
  exact BimodPairing.apply_apply_of_adjoint_eq (L.form d) ψ (f := u.hom.hom.hom)
    (g := u.inv.hom.hom)
    (congrArg (fun f => f.hom.hom) hu) (congrArg (fun f => f.hom.hom) u.hom_inv_id) x y

/-- **The unitary monoidal equivalence onto the essential image.** Let `Φ` be a fully faithful
linear monoidal functor from a unitary fusion category `D`, in the sense of C*-categories, to the
bimodules over an algebra with a definite involution, with a unitary lift, whose essential image
is a monoidal class `K`. Then the full subcategory on `K` is a fusion category, and `Φ` with the
inner products of the lift is a unitary monoidal equivalence `T` of `D` onto the bimodules of `K`
with their inner products. If `Φ` carries a monoid object `a` of `D` to a monoid object `b` of
the subcategory, by an isomorphism compatible with the units and the multiplications, then so
does `T`. -/
theorem exists_isUnitaryBimodEquivalence_of_unitaryLift [StarModule ℂ A] [IsStarDefinite A]
    [IsFusion ℂ D] [IsCStarFusion D] [Φ.Additive] [Φ.Linear ℂ] [Φ.Full] [Φ.Faithful]
    (hK : ∀ d, K (Φ.obj d)) (hess : ∀ Y, K Y → ∃ d, Nonempty (Φ.obj d ≅ Y)) (L : UnitaryLift Φ)
    (a : Mon D) (b : Mon K.FullSubcategory) (i : Φ.obj a.X ≅ b.X.obj)
    (hone : Functor.LaxMonoidal.ε Φ ≫ Φ.map η[a.X] ≫ i.hom =
      (η[b.X] : 𝟙_ K.FullSubcategory ⟶ b.X).hom)
    (hmul : Functor.LaxMonoidal.μ Φ a.X a.X ≫ Φ.map μ[a.X] ≫ i.hom =
      (i.hom ⊗ₘ i.hom) ≫ (μ[b.X] : b.X ⊗ b.X ⟶ b.X).hom) :
    ∃ (_ : IsFusion ℂ K.FullSubcategory) (T : D ⥤ K.FullSubcategory) (_ : T.Monoidal)
      (φ : ∀ d : D, BimodPairing (T.obj d).obj.toModuleCat),
      IsUnitaryBimodEquivalence T φ ∧ Nonempty (T.mapMon.obj a ≅ b) := by
  let _ := SubcategoryLift.monoidal K Φ hK
  have := SubcategoryLift.additive K Φ hK
  have := SubcategoryLift.linear (k := ℂ) K Φ hK
  have : (K.lift Φ hK).EssSurj :=
    ⟨fun Y => by
      obtain ⟨d, ⟨e⟩⟩ := hess Y.obj Y.property
      exact ⟨d, ⟨K.isoMk e⟩⟩⟩
  have hT : (K.lift Φ hK).IsEquivalence := { }
  have hfus : IsFusion ℂ K.FullSubcategory := by
    let e : D ≌ K.FullSubcategory := (K.lift Φ hK).asEquivalence
    let _ : e.functor.Monoidal := SubcategoryLift.monoidal K Φ hK
    have : e.functor.Additive := SubcategoryLift.additive K Φ hK
    have : e.functor.Linear ℂ := SubcategoryLift.linear (k := ℂ) K Φ hK
    exact IsFusion.of_equivalence ℂ e
  refine ⟨hfus, K.lift Φ hK, inferInstance, L.form,
    ⟨IsTensorFunctor.of_isEquivalence _, hT, L.isUnitaryBimodFunctor_lift K Φ hK, fun X ψ => ?_⟩,
    ⟨Mon.mkIso (K.isoMk i) ?_ ?_⟩⟩
  · obtain ⟨d, ⟨i₀⟩⟩ := hess X.obj X.property
    exact ⟨d, L.exists_iso_lift_isometry K Φ hK X ψ i₀⟩
  · ext
    rw [ObjectProperty.FullSubcategory.comp_hom]
    exact (Category.assoc (Functor.LaxMonoidal.ε Φ) (Φ.map η[a.X]) i.hom).trans hone
  · ext
    rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom]
    exact (Category.assoc (Functor.LaxMonoidal.μ Φ a.X a.X) (Φ.map μ[a.X]) i.hom).trans hmul

end Algebra

section Subfactor

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [IsFusion ℂ D] [DaggerCategory D] [IsCStarFusion D] (a : D) [MonObj a]
  {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (N R : VonNeumannAlgebra H)
  (Φ : D ⥤ BimodCatB ℂ (Subalgebra.comap R.toSubalgebra.val N.toSubalgebra))
  [Φ.Monoidal] [Φ.Additive] [Φ.Linear ℂ] [Φ.Full] [Φ.Faithful]

/-- **The unitary monoidal equivalence of the even part with the unitary fusion category that it
carries.** Let `N ≤ R` be factors of type II₁ of finite index, `D` a unitary fusion category, in
the sense of C*-categories, generated by an algebra object `a`, and `Φ` a fully faithful linear
monoidal functor from `D` to the bimodules over `N` that carries `a` to the algebra `R` and has a
unitary lift for the adjoint of operators as the involution of `N`. Then the even part of `N ≤ R`
is a fusion category, and `Φ`, seen as a functor to the even part, with the inner products of
the lift is a unitary monoidal equivalence `E` of `D` onto the even part that carries `a` to the
algebra `R` of the even part. -/
theorem exists_unitaryMonoidalEquivalence_of_carriesAlgebra (hN : N.IsIIOneFactor)
    (hR : R.IsIIOneFactor) (hNR : N ≤ R) (hfin : VonNeumannAlgebra.jonesIndex N R ≠ ⊤)
    (hgen : ∀ Y : D, fusionClosure ℂ (ObjectProperty.singleton a) Y)
    (hΦ : CarriesAlgebra a N R Φ)
    (hU : Nonempty (@UnitaryLift D _ _ _ _ _ _ _ _ (comapStarRing N R) Φ _)) :
    ∃ (_ : IsFusion ℂ (EvenPart N R hN hR hNR hfin))
      (E : EvenPart.UnitaryMonoidalEquivalence D N R hN hR hNR hfin),
      Nonempty (E.functor.mapMon.obj ({ X := a, mon := inferInstance } : Mon D) ≅
        EvenPart.algebra N R hN hR hNR hfin) := by
  obtain ⟨i, hone, hmul⟩ := hΦ
  obtain ⟨L⟩ := hU
  have hX1 := isEvenBimodule_iff_of_carriesAlgebra a N R Φ hgen ⟨i, hone, hmul⟩
  have hM : @StarModule ℂ R.toSubalgebra _
      (starRingOfStarMem R.toSubalgebra (fun _ ha => star_mem (s := R) ha)).toStar _ :=
    starModule_of_starMem R.toSubalgebra (fun _ ha => star_mem (s := R) ha)
  have : IsStarDefinite (H →L[ℂ] H) := isStarDefinite_continuousLinearMap
  have hD : @IsStarDefinite R.toSubalgebra _
      (starRingOfStarMem R.toSubalgebra (fun _ ha => star_mem (s := R) ha)).toStar :=
    isStarDefinite_of_starMem R.toSubalgebra (fun _ ha => star_mem (s := R) ha)
  have hM' : @StarModule ℂ (Subalgebra.comap R.toSubalgebra.val N.toSubalgebra) _
      (comapStarRing N R).toStar _ :=
    @starModule_of_starMem _ _ _
      (starRingOfStarMem R.toSubalgebra (fun _ ha => star_mem (s := R) ha)) _
      (star_mem_comap N R) hM
  have hD' : @IsStarDefinite (Subalgebra.comap R.toSubalgebra.val N.toSubalgebra) _
      (comapStarRing N R).toStar :=
    @isStarDefinite_of_starMem _ _ _
      (starRingOfStarMem R.toSubalgebra (fun _ ha => star_mem (s := R) ha)) _
      (star_mem_comap N R) hD
  obtain ⟨hfus, T, hTm, φ, hT, hTa⟩ :=
    @exists_isUnitaryBimodEquivalence_of_unitaryLift _ _ _ (comapStarRing N R)
      (IsEvenBimodule (Subalgebra.comap R.toSubalgebra.val N.toSubalgebra)) _ D _ _ _ _ _ Φ _ hM'
      hD' _ _ _ _ _ _ (fun d => (hX1 _).2 ⟨d, ⟨Iso.refl _⟩⟩) (fun Y hY => (hX1 Y).1 hY) L
      ({ X := a, mon := inferInstance } : Mon D) (EvenPart.algebra N R hN hR hNR hfin) i hone
      hmul
  exact ⟨hfus, { functor := T, monoidal := hTm, form := φ, isUnitaryBimodEquivalence := hT },
    hTa⟩

end Subfactor

end Subfactor
