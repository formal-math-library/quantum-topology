import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.FibreEquivalence
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.Descent
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.FramedCharts

/-!
# Maps of crystals from one chart

In the setting of `trivialFibrations_toUnit_mapSpace_of_chart` let the spaces of maps from a crystal
to the loops of another one be contractible over the smooth affine schemes over the chart.  Then a
map between the two is determined by its pullback to the chart.

## Main results

* `SatakeTheory.isEquivalence_dmodPullback_of_isEquivalence`: crystals on equivalent prestacks;
* `SatakeTheory.injective_hoPullback_chartPoints`: maps of crystals from one chart;
* `SatakeTheory.injective_hoPullback_of_frames`: maps of crystals on a prestack with frames.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
open DerivedGeometry.ClassicalPrestack (dmodPullback elementsPrestack elementsProj ofFunctor)
open DerivedGeometry.ReductionPoint (schemePointsPrestack)
open LanglandsStatement (schemeDeRham)
open LanglandsTheory.BunPicard (ReachesPoints isEquivalence_fibre_of_fullyFaithful)

namespace SatakeTheory

section Equivalence

variable {k : Type u} [CommRing k] {Y Z : ClassicalPrestack k}
  (F : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory)

/-- An essentially surjective morphism of prestacks in groupoids reaches every point over the
identity of its algebra. -/
theorem reachesPoints_of_essSurj [F.toFunctor.EssSurj] : ReachesPoints F := fun z => by
  let y := F.toFunctor.objPreimage z
  let e : F.obj y ⟶ z := (F.toFunctor.objObjPreimageIso z).hom
  obtain ⟨y', φ, hφ⟩ := Y.exists_lift y (eqToHom (F.w_obj y).symm ≫ Z.p.map e)
  have hy : Z.p.obj (F.obj y') = Z.p.obj z := (F.w_obj y').trans (IsHomLift.codomain_eq Y.p
    (eqToHom (F.w_obj y).symm ≫ Z.p.map e) φ)
  have := (F.isHomLift_iff (eqToHom (F.w_obj y).symm ≫ Z.p.map e) φ).2 hφ
  obtain ⟨χ, ⟨hχ, -⟩, -⟩ := Z.existsUnique_factor (F.map φ) e (eqToHom hy) (by
    have h := IsHomLift.fac' Z.p (eqToHom (F.w_obj y).symm ≫ Z.p.map e) (F.map φ)
    rw [h]
    simp)
  exact ⟨y', χ, IsHomLift.of_fac' Z.p _ χ hy rfl (by simp [hχ])⟩

/-- **Crystals on equivalent prestacks.** -/
theorem isEquivalence_dmodPullback_of_isEquivalence [Algebra ℚ k] [F.toFunctor.IsEquivalence] :
    InfinityCat.IsEquivalence (dmodPullback F) := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  exact ClassicalPrestack.isEquivalence_pullback_deRhamMap F fun R _ =>
    isEquivalence_fibre_of_fullyFaithful F (reachesPoints_of_essSurj F) R

end Equivalence

section Resize

variable {C : Type (u + 1)} [Category.{u} C] {E : C ⥤ Type (u + 1)} {F : C ⥤ Type u}
  (δ : ∀ c, E.obj c ≃ F.obj c)
  (hδ : ∀ {c d : C} (f : c ⟶ d) (x : E.obj c), F.map f (δ c x) = δ d (E.map f x))

/-- The elements of a functor as those of one with values in a smaller universe. -/
def resizeElements : E.Elements ⥤ F.Elements where
  obj e := ⟨e.1, δ _ e.2⟩
  map f := CategoryOfElements.homMk _ _ f.1 ((hδ _ _).trans (congrArg (δ _) f.2))
  map_id _ := CategoryOfElements.ext _ _ _ rfl
  map_comp _ _ := CategoryOfElements.ext _ _ _ rfl

/-- The elements are the same. -/
theorem isEquivalence_resizeElements : (resizeElements δ hδ).IsEquivalence where
  faithful := ⟨fun h => by
    have h' := congrArg Subtype.val h
    exact CategoryOfElements.ext _ _ _ h'⟩
  full := ⟨fun f => ⟨CategoryOfElements.homMk _ _ f.1 ((δ _).injective
    ((hδ _ _).symm.trans f.2)), rfl⟩⟩
  essSurj := ⟨fun e => ⟨⟨e.1, (δ _).symm e.2⟩, ⟨eqToIso (congrArg (Sigma.mk e.1)
    ((δ _).apply_symm_apply e.2))⟩⟩⟩

end Resize

/-- Spheres of arrows fill when the space of maps is contractible. -/
theorem arrowsFill_of_trivialFibrations {C : SSet.{u}} {v y : C _⦋0⦌}
    (h : SSet.trivialFibrations (toUnit (C.mapSpace v y))) (n : ℕ) : ArrowsFill v y n := by
  intro R h₀ h₁
  obtain ⟨σ, hσ⟩ := exists_homSpaceCylinder_eq (x := v) (y := y)
    ((β_ Δ[1] (∂Δ[n] : SSet.{u})).hom ≫ R) h₀ h₁
  obtain ⟨τ, hτ⟩ := (trivialFibrations_toUnit_iff_boundary _).1 h n σ
  refine ⟨(β_ Δ[n] Δ[1]).hom ≫ homSpaceCylinder τ, lift_const_zero_homSpaceCylinder τ,
    lift_const_one_homSpaceCylinder τ, ?_⟩
  have e : Δ[1] ◁ ∂Δ[n].ι ≫ homSpaceCylinder τ = (β_ Δ[1] (∂Δ[n] : SSet.{u})).hom ≫ R :=
    (homSpaceCylinder_comp _ _).symm.trans ((congrArg homSpaceCylinder hτ).trans hσ)
  rw [BraidedCategory.braiding_naturality_left_assoc, e, SymmetricCategory.symmetry_assoc]

variable {k : Type u} [Field k] [CharZero k]

/-- **Spaces of maps over a scheme that contracts to a smooth one** are discrete if those to the
loops are contractible over all smooth ones. -/
theorem HasContractibleMaps.spheresBound {A B : Type u} [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    {a b w : (QCoh (schemeDeRham (specOver (CommAlgCat.of k A))) : SSet.{u + 1}) _⦋0⦌}
    (h : HasContractibleMaps a w) (hw : InfinityCat.IsSuspension _ w b)
    (hB : ContractsToSmooth A B) :
    SpheresBound ((QCoh (schemeDeRham (specOver (CommAlgCat.of k B))) : SSet.{u + 1}).mapSpace
      ((underlyingPullback (specDeRhamMap (CommAlgCat.ofHom
        (IsScalarTower.toAlgHom k A B)))).app _ a)
      ((underlyingPullback (specDeRhamMap (CommAlgCat.ofHom
        (IsScalarTower.toAlgHom k A B)))).app _ b)) :=
  LanglandsTheory.exists_filler_mapSpace_of_loop (isStableCategory_qcoh _)
    (isSuspension_underlyingPullback _ hw)
    (arrowsFill_of_trivialFibrations (h.trivialFibrations hB))

/-- The points of an affine scheme with elements of a functor. -/
def schemeToElements {X : ClassicalPrestack k} {E : X.obj ⥤ Type u} {A : CommAlgCat.{u} k}
    (P : (coyoneda.obj (op A)).Elements ⥤ E.Elements)
    (hP : (P ⋙ CategoryOfElements.π E) ⋙ X.p = CategoryOfElements.π _) :
    (schemePointsPrestack (specOver A)).toBasedCategory ⥤ᵇ
      (elementsPrestack X E).toBasedCategory where
  toFunctor := algebraPoints A ⋙ P
  w := congrArg (algebraPoints A ⋙ ·) hP

omit [CharZero k] in
/-- Crystals on the elements when these are the points of an affine scheme. -/
theorem isEquivalence_dmodPullback_toElements [CharZero k] {X : ClassicalPrestack k}
    {E : X.obj ⥤ Type u} {A : CommAlgCat.{u} k} (P : (coyoneda.obj (op A)).Elements ⥤ E.Elements)
    (hP : (P ⋙ CategoryOfElements.π E) ⋙ X.p = CategoryOfElements.π _) [P.IsEquivalence] :
    InfinityCat.IsEquivalence (dmodPullback (schemeToElements P hP)) :=
  have : (schemeToElements P hP).toFunctor.IsEquivalence :=
    inferInstanceAs (algebraPoints A ⋙ P).IsEquivalence
  isEquivalence_dmodPullback_of_isEquivalence _

/-- **Maps of crystals from one chart.** -/
theorem injective_hoPullback_chartPoints {X : ClassicalPrestack k} {F : X.obj ⥤ Type u}
    (hF : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
      ∃ (b : X.obj) (m : x ⟶ b), Nonempty (F.obj b) ∧ (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))
    {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] (hB : ContractsToSmooth A B)
    (T : (coyoneda.obj (op (CommAlgCat.of k A))).Elements ⥤ (F ⋙ uliftFunctor.{u + 1}).Elements)
    (hT : (T ⋙ CategoryOfElements.π _) ⋙ X.p = CategoryOfElements.π _) [T.IsEquivalence]
    (κ : ∀ z : (coyoneda.obj (op (CommAlgCat.of k A))).Elements,
      {β : CommAlgCat.of k B ⟶ z.1 // CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B) ≫ β = z.2} →
        (F ⋙ uliftFunctor.{u + 1}).obj (T.obj z).1) (hκ : ∀ z, Function.Bijective (κ z))
    (hκ' : ∀ {z w : (coyoneda.obj (op (CommAlgCat.of k A))).Elements} (g : z ⟶ w) β γ,
      β.1 ≫ g.1 = γ.1 → (F ⋙ uliftFunctor.{u + 1}).map (T.map g).1 (κ z β) = κ w γ)
    {a b w : (QCoh X.deRham : SSet.{u + 1}) _⦋0⦌} (hw : InfinityCat.IsSuspension _ w b)
    (hab : HasContractibleMaps ((underlyingPullback (chartDeRham T hT)).app _ a)
      ((underlyingPullback (chartDeRham T hT)).app _ w)) :
    Function.Injective ((hoPullback (chartPoints T hT)).map : (hoObj a ⟶ hoObj b) → _) := by
  have := fun Z : Prestack k => quasicategory_qcoh Z
  let R := resizeElements (E := F ⋙ uliftFunctor.{u + 1}) (F := F) (fun _ => Equiv.ulift)
    fun _ _ => rfl
  have : R.IsEquivalence := isEquivalence_resizeElements _ _
  obtain ⟨-, h, -⟩ := exists_descended_map F hF (M := a) (N := b) fun m => by
    obtain ⟨C, _, _, _, _, hC, P, _, hP⟩ := exists_powerElements hB T κ hκ hκ' m
    let R' := resizeElements (E := elementFamilies (F ⋙ uliftFunctor.{u + 1}) (Fin (m + 1)))
      (F := families F (Fin (m + 1))) (fun _ => Equiv.piCongrRight fun _ => Equiv.ulift)
      fun _ _ => rfl
    have : R'.IsEquivalence := isEquivalence_resizeElements _ _
    let S := schemeToElements (P ⋙ R') ((congrArg (· ⋙ X.p) hP).trans
      (congrArg (basePoint _ ⋙ ·) hT))
    have hS (c : (QCoh X.deRham : SSet.{u + 1}) _⦋0⦌) :
        (dmodPullback S).app _ ((dmodPullback (elementsProj X _)).app _ c) =
          (underlyingPullback (specDeRhamMap (CommAlgCat.ofHom
            (IsScalarTower.toAlgHom k A C)))).app _
              ((underlyingPullback (chartDeRham T hT)).app _ c) := by
      rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← underlyingPullback_comp,
        ← deRhamMap_eq_comp_chartDeRham T hT (Q := S.comp (elementsProj X _))
          (congrArg (algebraPoints (CommAlgCat.of k C) ⋙ ·) hP)]
      exact congrArg (fun t => t.app _ c) (LanglandsTheory.dmodPullback_comp_eq S _).symm
    obtain ⟨g, ⟨H⟩, -⟩ :=
      isFullyFaithful_iff.1 (isEquivalence_dmodPullback_toElements _ _ : InfinityCat.IsEquivalence
      (dmodPullback S)).isFullyFaithful
      ((dmodPullback (elementsProj X _)).app _ a) ((dmodPullback (elementsProj X _)).app _ b)
    have := underObjects.kanComplex_mapSpace ((dmodPullback (elementsProj X _)).app _ a)
      ((dmodPullback (elementsProj X (families F (Fin (m + 1))))).app _ b)
    refine SpheresBound.of_homotopy H ?_
    rw [hS, hS]
    exact hab.spheresBound (isSuspension_underlyingPullback _ hw) hC
  let S := schemeToElements (T ⋙ R) hT
  have := isEquivalence_hoFunctor_map
    (isEquivalence_dmodPullback_toElements (T ⋙ R) hT)
  have e : hoPullback (chartPoints T hT) = hoPullback (elementsProj X F) ⋙ hoPullback S := by
    rw [hoPullback, show dmodPullback (chartPoints T hT) = _ from
      LanglandsTheory.dmodPullback_comp_eq S (elementsProj X F), Functor.map_comp]
    rfl
  exact e ▸ (hoPullback S).map_injective.comp h

/-- **Maps of crystals on a prestack with frames** are determined by their pullbacks along the
framed points. -/
theorem injective_hoPullback_of_frames {S : ClassicalPrestack k} {P : CommAlgCat.{u} k ⥤ Type u}
    {G : (ofFunctor P).toBasedCategory ⥤ᵇ S.toBasedCategory}
    {V : S.toBasedCategory ⥤ᵇ (ofFunctor P).toBasedCategory}
    (hV : G.toFunctor ⋙ V.toFunctor = CategoryTheory.Functor.id _)
    (hG : ∀ b : S.obj, IsReduced (S.p.obj b) → ∀ p : PrimeSpectrum (S.p.obj b),
      ∃ (y : (ofFunctor P).obj) (m : b ⟶ G.obj y), (S.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (S.p.map m).hom.toRingHom))
    {A : Type u} [CommRing A] [Algebra k A] (x : P.obj (.of k A))
    (hx : ∀ {R : CommAlgCat.{u} k} (y : P.obj R), ∃ (R' : CommAlgCat.{u} k) (f : R ⟶ R')
      (s : CommAlgCat.of k A ⟶ R'), f.hom.toRingHom.Smooth ∧
        Function.Surjective (PrimeSpectrum.comap f.hom.toRingHom) ∧ P.map s x = P.map f y)
    {B : Type u} [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra.Smooth A B] (t : CommAlgCat.of k A ⟶ CommAlgCat.of k B)
    (ht : ∀ {R : CommAlgCat.{u} k} (β : CommAlgCat.of k B ⟶ R), P.map (t ≫ β) x =
      P.map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B) ≫ β) x)
    (ht' : ∀ {R : CommAlgCat.{u} k} (f g : CommAlgCat.of k A ⟶ R), P.map f x = P.map g x →
      ∃! β : CommAlgCat.of k B ⟶ R,
        CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B) ≫ β = g ∧ t ≫ β = f)
    {C : Type u} [CommRing C] [Algebra k C] [Algebra A C] [IsScalarTower k A C]
    (hC : ContractsToSmooth A C)
    (α : ∀ z : (coyoneda.obj (op (CommAlgCat.of k A))).Elements,
      {γ : CommAlgCat.of k C ⟶ z.1 // CommAlgCat.ofHom (IsScalarTower.toAlgHom k A C) ≫ γ = z.2} →
        {g : G.obj ((pointChart x).obj z) ⟶ G.obj ((pointChart x).obj z) // S.p.map g = 𝟙 _})
    (hα : ∀ z, Function.Bijective (α z))
    (hα' : ∀ {z w : (coyoneda.obj (op (CommAlgCat.of k A))).Elements} (g : z ⟶ w) γ δ,
      γ.1 ≫ g.1 = δ.1 → G.map ((pointChart x).map g) ≫ (α w δ).1 =
        (α z γ).1 ≫ G.map ((pointChart x).map g))
    {a b w : (QCoh S.deRham : SSet.{u + 1}) _⦋0⦌} (hw : InfinityCat.IsSuspension _ w b)
    (hab : HasContractibleMaps ((dmodPullback ((specToFunctor x).comp G)).app _ a)
      ((dmodPullback ((specToFunctor x).comp G)).app _ w)) :
    Function.Injective ((hoPullback G).map : (hoObj a ⟶ hoObj b) → _) := by
  obtain ⟨E, _, _, _, _, hE, κ, hκ, hκ'⟩ := exists_framedElements hV x t ht ht' hC α hα hα'
  have h : Function.Injective ((hoPullback ((specToFunctor x).comp G)).map :
      (hoObj a ⟶ hoObj b) → _) :=
    injective_hoPullback_chartPoints (F := liftedFrames G V x) (fun b hb p => by
      obtain ⟨y, m, hm, hp⟩ := hG b hb p
      obtain ⟨d, n, ⟨f⟩, hn⟩ := exists_framedLift hV x hx p m hm hp
      exact ⟨d, n, ⟨f.down⟩, hn⟩) hE (chartSection x hV) (chartSection_base x hV) κ hκ hκ' hw hab
  rw [hoPullback, LanglandsTheory.dmodPullback_comp_eq, Functor.map_comp] at h
  exact fun f g hfg => h (congrArg (hoPullback (specToFunctor x)).map hfg)

end SatakeTheory

end
