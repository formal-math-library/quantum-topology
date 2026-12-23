import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.FibreEquivalence
import Canon.Lemmas.MainEquivalence.Centre.Proofs.PointCrystals
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.BasePoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.UniversalCofibres
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.FramedStructure
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.SheafSections

/-!
# Endomorphisms of the crystal that gives the value at a point

Crystals at a point over the ground field are sheaves on the point.  So the maps from a shift of the
structure sheaf to its shifts are the scalars.  The same holds for a crystal on the prestack whose
value at the point is such a shift, if its maps to its shifts are those of this value.

## Main results

* `SatakeTheory.MainEquivalence.isEquivalence_hoPull_toPoint`: crystals at a point over the field.
* `SatakeTheory.MainEquivalence.hom_shift_of_isUniversal_value`: the maps to the shifts.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry.ClassicalPrestack Limits MonoidalCategory Opposite
open DerivedGeometry hiding tensorLeft unitObject
open DerivedGeometry.Prestack (isStableCategory_qcoh point
  preservesSmallColimits_underlyingPullback_field toPoint)
open LanglandsTheory LanglandsTheory.BunPicard LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

section Unit

variable {Y : Prestack k}

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  linearColours monoidalLinearColours commShiftLeftColours commShiftToColours

/-- If all functions are constant, the endomorphisms of a shift of the structure sheaf are
scalars. -/
theorem exists_eq_smul_shift_unitObject
    (h : ∀ f : End (unitObject Y), ∃ c : k, f = c • 𝟙 (unitObject Y)) {n : ℤ}
    (f : End ((unitObject Y)⟦n⟧)) : ∃ c : k, f = c • 𝟙 ((unitObject Y)⟦n⟧) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let E := toColours hm Y
  obtain ⟨e⟩ := nonempty_toColours_unitObject_iso hm Y
  let L : ColoursQCoh hm Y := (𝟙_ (ColoursQCoh hm Y))⟦n⟧
  let i : E.obj ((unitObject Y)⟦n⟧) ≅ L :=
    (E.commShiftIso n).app _ ≪≫ (shiftFunctor _ n).mapIso e
  have : (tensorLeft L).IsEquivalence := isEquivalence_tensorLeft_of_tensorIso
    (Y := (𝟙_ (ColoursQCoh hm Y))⟦-n⟧)
    (((tensorLeft L).commShiftIso (-n)).app (𝟙_ _) ≪≫ (shiftFunctor _ (-n)).mapIso (ρ_ L) ≪≫
      shiftShiftNeg _ n)
    (((tensorLeft _).commShiftIso n).app (𝟙_ _) ≪≫ (shiftFunctor _ n).mapIso (ρ_ _) ≪≫
      shiftNegShift _ n)
  obtain ⟨g, hg⟩ := (tensorLeft L).map_surjective
    ((ρ_ L).hom ≫ (i.inv ≫ E.map f ≫ i.hom) ≫ (ρ_ L).inv)
  obtain ⟨a, ha⟩ := E.map_surjective (e.hom ≫ g ≫ e.inv)
  obtain ⟨c, rfl⟩ := h a
  have hg' : g = c • 𝟙 _ := by
    rw [← cancel_epi e.hom, ← cancel_mono e.inv, Category.assoc, ← ha]
    simp [E]
  refine ⟨c, E.map_injective ?_⟩
  rw [← cancel_epi i.inv, ← cancel_mono i.hom, ← cancel_epi (ρ_ L).hom, ← cancel_mono (ρ_ L).inv]
  simp only [Category.assoc] at hg ⊢
  rw [← hg, hg']
  simp [MonoidalLinear.whiskerLeft_smul]

end Unit

variable {X : ClassicalPrestack k} {x : X.obj}
  (hx : Function.Bijective (algebraMap k (X.p.obj x)))

include hx

/-- **Crystals at a point over the ground field** are sheaves on the point. -/
theorem isEquivalence_hoPull_toPoint :
    (hoPull (toPoint (elementsPrestack X (coyoneda.obj (op x))).deRham)).IsEquivalence := by
  let Y := elementsPrestack X (coyoneda.obj (op x))
  have hext {R : CommAlgCat.{u} k} (f g : X.p.obj x ⟶ R) : f = g := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun a => ?_)
    obtain ⟨c, rfl⟩ := hx.2 a
    exact (f.hom.commutes c).trans (g.hom.commutes c).symm
  have : Y.toFinal.toFunctor.Full := ⟨fun {a b} f => by
    obtain ⟨χ, ⟨hχ, h⟩, -⟩ := X.existsUnique_factor a.2 b.2 f (hext _ _)
    exact ⟨CategoryOfElements.homMk a b χ h, hχ⟩⟩
  have : Y.toFinal.toFunctor.Faithful := ⟨fun {a b} f g h => by
    exact CategoryOfElements.ext _ _ _ ((X.existsUnique_factor a.2 b.2 _ (hext _ _)).unique
      ⟨h, f.2⟩ ⟨rfl, g.2⟩)⟩
  have hr : ReachesPoints Y.toFinal := fun (R : CommAlgCat.{u} k) => by
    let e : X.p.obj x ⟶ R := CommAlgCat.ofHom
      ((Algebra.ofId k R).comp (AlgEquiv.ofBijective (Algebra.ofId k (X.p.obj x)) hx).symm)
    obtain ⟨b, φ, hφ⟩ := Y.exists_lift ⟨x, 𝟙 x⟩ e
    have hb : Y.p.obj b = R := @IsHomLift.codomain_eq _ _ _ _ Y.p _ _ _ _ _ φ hφ
    subst hb
    exact ⟨b, 𝟙 _, IsHomLift.map (𝟭 (CommAlgCat.{u} k)) (𝟙 _)⟩
  have := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have := quasicategory_moduleFamily k
  have h : (hoPull (deRhamMap Y.toFinal)).IsEquivalence :=
    have := (isStableCategory_qcoh (ClassicalPrestack.base k).deRham).quasicategory
    have := (isStableCategory_qcoh Y.deRham).quasicategory
    InfinityCat.isEquivalence_hoFunctor_map (isEquivalence_pullback_deRhamMap Y.toFinal
      fun R _ => isEquivalence_fibre_of_fullyFaithful _ hr R)
  obtain ⟨s⟩ := nonempty_pointToBase k
  have := isEquivalence_hoPull_basePoint s
  have : (hoPull s ⋙ hoPull (toPoint Y.deRham)).IsEquivalence :=
    hoPull_basePoint_comp s Y.toFinal ▸ h
  exact Functor.isEquivalence_of_comp_left (hoPull s) _

/-- **The crystal that gives the value at a point over the ground field.** Let its value be a shift
of the structure sheaf, and let its maps to its shifts be those of this value. Its endomorphisms are
the scalars, and it has no other maps to its shifts. -/
theorem hom_shift_of_isUniversal_value {y : StableHomotopy (isStableCategory_qcoh X.deRham)}
    {V : crystalsAt x} {u : V ⟶ (valuesAt x).obj y} [IsIso u]
    (hu : ∀ i : ℤ, Function.Bijective fun f : y ⟶ y⟦i⟧ => u ≫ (valuesAt x).map f) {n : ℤ}
    (e : V ≅ (unitObject _)⟦n⟧) :
    (∀ f : y ⟶ y, ∃! c : k, f = c • 𝟙 y) ∧ ∀ i : ℤ, i ≠ 0 → ∀ f : y ⟶ y⟦i⟧, f = 0 := by
  let Y := (elementsPrestack X (coyoneda.obj (op x))).deRham
  let T := hoPull (toPoint Y)
  have : T.IsEquivalence := isEquivalence_hoPull_toPoint hx
  have := quasicategory_dgAlgebra k
  obtain ⟨O, hO, -, ⟨ρ, hρ⟩, -, -, hsh⟩ :=
    exists_scalars_structureSheaf_point (isCoCartesianFamily_moduleFamilyProj k)
  subst hO
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh (point k))
    (hD := isStableCategory_qcoh Y) (preservesSmallColimits_underlyingPullback_field (toPoint Y))
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh X.deRham)
    (hD := isStableCategory_qcoh Y) (preservesSmallColimits_underlyingPullback_field
      (deRhamMap (elementsProj X (coyoneda.obj (op x)))))
  have h₀ (f : End (unitObject Y)) : ∃ c : k, f = c • 𝟙 _ := by
    revert f
    rw [← hoPull_obj_unitObject (toPoint Y)]
    intro f
    obtain ⟨a, rfl⟩ := T.map_surjective f
    obtain ⟨c, rfl⟩ := exists_eq_smul_unitObject a
    exact ⟨c, by simp [T]⟩
  have h₁ (m : ℤ) (hm : m ≠ 0) : Subsingleton (unitObject Y ⟶ (unitObject Y)⟦m⟧) := by
    have h : Subsingleton (unitObject (point k) ⟶ (unitObject (point k))⟦m⟧) := by
      refine subsingleton_of_forall_eq 0 fun f => ?_
      let e := (shiftFunctorZero (StableHomotopy (isStableCategory_qcoh (point k))) ℤ).app
        (unitObject (point k))
      have h' : e.hom ≫ f = 0 := hsh 0 m hm.symm (e.hom ≫ f)
      exact (cancel_epi e.hom).1 (h'.trans comp_zero.symm)
    have := subsingleton_hom_map_shift T h
    rwa [hoPull_obj_unitObject] at this
  have h₂ (i : ℤ) (hi : i ≠ 0) : Subsingleton (V ⟶ (valuesAt x).obj (y⟦i⟧)) := by
    have := h₁ i hi
    have : Subsingleton ((unitObject Y)⟦n⟧ ⟶ ((unitObject Y)⟦i⟧)⟦n⟧) :=
      (shiftFunctor (crystalsAt x) n).map_surjective.subsingleton
    let j : (valuesAt x).obj (y⟦i⟧) ≅ ((unitObject Y)⟦i⟧)⟦n⟧ :=
      ((valuesAt x).commShiftIso i).app y ≪≫
        (shiftFunctor _ i).mapIso ((asIso u).symm ≪≫ e) ≪≫ shiftComm _ _ _
    exact (e.homCongr j).subsingleton
  have hinj (f f' : y ⟶ y) (h : u ≫ (valuesAt x).map f = u ≫ (valuesAt x).map f') : f = f' := by
    let z := (shiftFunctorZero (StableHomotopy (isStableCategory_qcoh X.deRham)) ℤ).symm.app y
    refine (cancel_mono z.hom).1 ((hu 0).1 ?_)
    simp only [Functor.map_comp]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _))
  refine ⟨fun f => ?_, fun i hi f => (hu i).1 ((h₂ i hi).elim _ _)⟩
  obtain ⟨c, hc⟩ := exists_eq_smul_shift_unitObject h₀
    (e.inv ≫ (u ≫ (valuesAt x).map f ≫ inv u) ≫ e.hom)
  have h₃ : u ≫ (valuesAt x).map f ≫ inv u = c • 𝟙 V := by
    rw [← cancel_epi e.inv, ← cancel_mono e.hom, Category.assoc, hc]
    simp [Y]
  have h₄ : f = c • 𝟙 y := hinj _ _ (by
    rw [← cancel_mono (inv u), Category.assoc, h₃]
    simp)
  refine ⟨c, h₄, fun c' h₅ => smul_left_injective k (fun h₆ : 𝟙 y = 0 => ?_) (h₅.symm.trans h₄)⟩
  have h₇ : IsZero ((unitObject Y)⟦n⟧) :=
    ((valuesAt x).map_isZero ((IsZero.iff_id_eq_zero y).2 h₆)).of_iso (e.symm ≪≫ asIso u)
  have h₈ : IsZero (T.obj (unitObject (point k))) :=
    hoPull_obj_unitObject (toPoint Y) ▸
      IsZero.of_full_of_faithful_of_isZero (shiftFunctor (crystalsAt x) n) _ h₇
  exact one_ne_zero (hρ.1 ((IsZero.of_full_of_faithful_of_isZero T _ h₈).eq_of_src (ρ 1) (ρ 0)))

end SatakeTheory.MainEquivalence

end
