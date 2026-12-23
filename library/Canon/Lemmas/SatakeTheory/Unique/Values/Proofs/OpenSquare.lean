import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DeRhamOpens
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ElementsPrestack
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictPoints
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.OpenPushforward
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.EvaluationRoundTrip

/-!
# De Rham prestacks over an affine open

The de Rham prestack of an affine open of a separated scheme is affine over that of the scheme, and
its base change to a prestack over the scheme is the de Rham prestack of the points over the open.

## Main results

* `SatakeTheory.isAffineMorphism_openDeRham`: affineness.
* `SatakeTheory.exists_isPullback_restrictPoints`: base change.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
open DerivedGeometry.ClassicalPrestack (restrictPoints restrictPointsι deRhamMap)
open LanglandsTheory.CrystalPoint (schemePrestack openDeRham)

noncomputable section

namespace SatakeTheory

/-- A functor to the elements of a functor lifts to the elements of a subfunctor that contains its
values. -/
theorem exists_comp_elementsMap_eq {k : Type u} [CommRing k] {F G : CommAlgCat.{u} k ⥤ Type u}
    {α : F ⟶ G} (hα : ∀ c, Function.Injective (α.app c)) {J : Type*} [Category* J]
    (σ : J ⥤ G.Elements) (h : ∀ i, ∃ a, α.app (σ.obj i).1 a = (σ.obj i).2) :
    ∃ τ : J ⥤ F.Elements, τ ⋙ CategoryOfElements.map α = σ := by
  choose a ha using h
  refine ⟨{
    obj := fun i => ⟨(σ.obj i).1, a i⟩
    map := fun {i j} f => CategoryOfElements.homMk _ _ (σ.map f).1 (hα _ (by
      rw [NatTrans.naturality_apply, ha, ha]
      exact (σ.map f).2))
    map_id := fun i => CategoryOfElements.ext F _ _ (congrArg Subtype.val (σ.map_id i) :)
    map_comp := fun f g => CategoryOfElements.ext F _ _ (congrArg Subtype.val (σ.map_comp f g) :) },
    CategoryTheory.Functor.ext (fun i => congrArg (Sigma.mk (σ.obj i).1) (ha i)) fun i j f =>
      CategoryOfElements.ext G _ _ ?_⟩
  refine Eq.trans ?_ (elements_conj_val _ _ _).symm
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- **The inclusion of an affine open is affine** on de Rham prestacks. -/
theorem isAffineMorphism_openDeRham [CharZero k] [IsSeparated X.hom] {V : X.left.Opens}
    (hV : IsAffineOpen V) :
    leftFibrations (Prestack.Hom.points (openDeRham V)) ∧
      IsAffineMorphism (Prestack.Hom.points (openDeRham V)) ∧
        Mono (Prestack.Hom.points (openDeRham V)) := by
  have := LanglandsTheory.CrystalPoint.mono_schemePoints_openι V
  exact ⟨(Prestack.isDiscreteLeftFibration_functorDeRham _).leftFibrations_of_comp
    (Prestack.Hom.points_proj _) (schemePrestack (openOver V)).deRham.property,
    LanglandsSpectral.isAffineMorphism_points_of_dgPointsMap _
      (LanglandsTheory.isAffineMorphism_dgPointsMap_functorDeRham _ (isEquivalence_toAnimated k)
        (LanglandsTheory.CrystalPoint.exists_isInitial_elementsFibre_openι V hV)),
    Prestack.mono_points_functorDeRham _⟩

/-- **The points over an open are the base change** of its de Rham prestack. -/
theorem exists_isPullback_restrictPoints (V : X.left.Opens) {P : ClassicalPrestack k}
    (f : P.toBasedCategory ⥤ᵇ (schemePrestack X).toBasedCategory) (L : ObjectProperty P.obj)
    (hL : ∀ {a b : P.obj}, (a ⟶ b) → L a → L b)
    (h : ∀ a, L a ↔ Set.range (f.obj a).2.left ⊆ (V : Set X.left)) :
    ∃ g : (restrictPoints P L hL).deRham ⟶ (schemePrestack (openOver V)).deRham,
      g ≫ openDeRham V = deRhamMap (restrictPointsι P L hL) ≫ deRhamMap f ∧
        IsPullback (Prestack.Hom.points g)
          (Prestack.Hom.points (deRhamMap (restrictPointsι P L hL)))
          (Prestack.Hom.points (openDeRham V)) (Prestack.Hom.points (deRhamMap f)) := by
  let α := (Scheme.schemePoints (CommRingCat.of k)).map (openι V)
  have hα : ∀ c, Function.Injective (α.app c) := fun c x y e => openι_cancel e
  have hf : ∀ a, L a ↔ ∃ y, α.app (f.obj a).1 y = (f.obj a).2 := fun a =>
    (h a).trans (LanglandsTheory.CrystalPoint.mem_pointsIn_iff_exists V _)
  obtain ⟨τ, hτ⟩ := exists_comp_elementsMap_eq hα (L.ι ⋙ f.toFunctor)
    fun a => (hf a.obj).1 a.property
  let g : (restrictPoints P L hL).toBasedCategory ⥤ᵇ
      (schemePrestack (openOver V)).toBasedCategory :=
    { toFunctor := τ
      w := (congrArg (· ⋙ CategoryOfElements.π _) hτ).trans (congrArg (L.ι ⋙ ·) f.w) }
  have hg : g.comp (ClassicalPrestack.ofFunctorMap α) = (restrictPointsι P L hL).comp f :=
    (BasedFunctor.mk.injEq _ _ _ _).mpr hτ
  have w : deRhamMap g ≫ deRhamMap (ClassicalPrestack.ofFunctorMap α) =
      deRhamMap (restrictPointsι P L hL) ≫ deRhamMap f := by
    rw [show deRhamMap g ≫ deRhamMap (ClassicalPrestack.ofFunctorMap α) =
      deRhamMap (g.comp (ClassicalPrestack.ofFunctorMap α)) from rfl, hg]
    rfl
  refine ⟨deRhamMap g, w, ClassicalPrestack.isPullback_points_deRhamMap
    (.of_forall_isPullback_app fun n => (Limits.Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩) w⟩
  · exact congrArg (fun F => (ClassicalPrestack.pointsMap F).app n) hg
  · rintro σ σ' ⟨-, e⟩
    have := ClassicalPrestack.mono_pointsMap_restrictPointsι (X := P) (P := L) (hP := hL)
    exact (mono_iff_injective ((ClassicalPrestack.pointsMap (restrictPointsι P L hL)).app n)).1
      inferInstance e
  · intro σ σ' e
    let ρ : ComposableArrows ((Scheme.schemePoints (CommRingCat.of k)).obj (openOver V)).Elements
      n.unop.len := σ
    let ρ' : ComposableArrows P.obj n.unop.len := σ'
    have e' : ρ ⋙ CategoryOfElements.map α = ρ' ⋙ f.toFunctor := e
    have hρ : ∀ i, L (ρ'.obj i) := fun i => (hf _).2 (Eq.subst
      (motive := fun z : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements =>
        ∃ y, α.app z.1 y = z.2) (CategoryTheory.Functor.congr_obj e' i) ⟨(ρ.obj i).2, rfl⟩)
    exact ⟨L.lift ρ' hρ, eq_of_comp_elementsMap α hα _ _
      ((congrArg (L.lift ρ' hρ ⋙ ·) hτ).trans e'.symm), rfl⟩

end SatakeTheory

end
