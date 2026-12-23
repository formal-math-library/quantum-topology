import Canon.Lemmas.Algebra.Homology.DerivedCategory.FreeGenerator
import Canon.Lemmas.CategoryTheory.Triangulated.CompactLifting
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Compact generators with a noetherian ring of endomorphisms

Let `G` be a compact object of a triangulated category with coproducts. The morphisms from `G` are a
homological functor to modules over its endomorphisms that preserves coproducts. If the translates
of `G` detect zero objects, `G` has no morphisms to its other translates and its endomorphisms form
a noetherian ring, then the morphisms from `G` to a compact object form a finite module. In the
derived category of modules over a noetherian ring the free module of rank one is such an object.

## Main definitions

* `SatakeTheory.CoarseFunctor.Vanishing.IsNoetherianGenerator`: such objects.
* `SatakeTheory.CoarseFunctor.Vanishing.HasNoetherianHomology`: homological functors to modules over
  noetherian rings that detect zero objects and take compact objects to finite modules.

## Main results

* `SatakeTheory.CoarseFunctor.Vanishing.preservesColimit_preadditiveCoyonedaObj`: coproducts.
* `SatakeTheory.CoarseFunctor.Vanishing.IsNoetherianGenerator.finite_hom`: finite modules.
* `SatakeTheory.CoarseFunctor.Vanishing.isNoetherianGenerator_free`: the free module of rank one.
* `SatakeTheory.CoarseFunctor.Vanishing.hasNoetherianHomology_of_functors`
-/

universe t t' w' w v v' u u'

open CategoryTheory Limits Pretriangulated Triangulated.CompactThick
open scoped ZeroObject

noncomputable section

namespace SatakeTheory.CoarseFunctor.Vanishing

variable {C : Type u} [Category.{v} C] [Preadditive C]

section Sums

variable {G : C} {J : Type w} {Y : J → C} [HasCoproduct Y]

/-- A map that factors through the summands in `s` has zero projections to the others. -/
theorem comp_sigmaProj_eq_zero {f : G ⟶ ∐ Y} {s : Finset J} (h : f ≫ sigmaRestrict Y s = f)
    {j : J} (hj : j ∉ s) : f ≫ sigmaProj Y j = 0 := by
  rw [← h, sigmaRestrict, Category.assoc, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hij : i ≠ j := fun e => hj (by rwa [← e])
  rw [Category.assoc, ι_sigmaProj_of_ne Y hij, comp_zero, comp_zero]

/-- A map that factors through finitely many summands is the sum of its projections. -/
theorem finsum_comp_sigmaProj {f : G ⟶ ∐ Y} {s : Finset J} (h : f ≫ sigmaRestrict Y s = f)
    {M : Type*} [AddCommMonoid M] (a : ∀ j, (G ⟶ Y j) →+ M) :
    (Function.support fun j => a j (f ≫ sigmaProj Y j)).Finite ∧
      ∀ b : (G ⟶ ∐ Y) →+ M, (∀ j g, b (g ≫ Sigma.ι Y j) = a j g) →
        ∑ᶠ j, a j (f ≫ sigmaProj Y j) = b f := by
  have h₀ : (Function.support fun j => a j (f ≫ sigmaProj Y j)) ⊆ s := fun j hj =>
    by_contra fun hjs => hj ((congrArg (a j) (comp_sigmaProj_eq_zero h hjs)).trans (map_zero _))
  refine ⟨s.finite_toSet.subset h₀, fun b hb => ?_⟩
  rw [finsum_eq_sum_of_support_subset _ h₀]
  conv_rhs => rw [← h, sigmaRestrict, Preadditive.comp_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← hb, Category.assoc]

/-- If every map from `G` to a coproduct factors through finitely many summands, the morphisms from
`G` preserve the coproduct. -/
theorem preservesColimit_preadditiveCoyonedaObj
    (hG : ∀ f : G ⟶ ∐ Y, ∃ s : Finset J, f ≫ sigmaRestrict Y s = f) :
    PreservesColimit (Discrete.functor Y) (preadditiveCoyonedaObj G) := by
  let F := preadditiveCoyonedaObj G
  let φ (t : Cofan fun j => F.obj (Y j)) (j : J) : (G ⟶ Y j) →ₗ[(End G)ᵐᵒᵖ] t.pt := (t.inj j).hom
  have hfin t f := (finsum_comp_sigmaProj (hG f).choose_spec fun j => (φ t j).toAddMonoidHom).1
  refine preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct Y)
    ((isColimitMapCoconeCofanMkEquiv F Y _).symm ?_)
  refine Cofan.IsColimit.mk _ (fun t => ModuleCat.ofHom (X := G ⟶ ∐ Y)
    { toFun := fun f => ∑ᶠ j, φ t j (f ≫ sigmaProj Y j)
      map_add' := fun f g => ?_
      map_smul' := fun r f => ?_ }) (fun t j => ?_) fun t m hm => ?_
  · refine .trans (finsum_congr fun j => ?_) (finsum_add_distrib (hfin t f) (hfin t g))
    exact (congrArg (φ t j) (Preadditive.add_comp _ _ _ _ _ _)).trans (map_add _ _ _)
  · refine .trans (finsum_congr fun j => ?_) (smul_finsum' r (hfin t f)).symm
    exact (congrArg (φ t j) (Category.assoc _ _ _)).trans ((φ t j).map_smul r (f ≫ sigmaProj Y j))
  · ext (f : G ⟶ Y j)
    refine (finsum_eq_single _ j fun i hi => ?_).trans ?_
    · change φ t i ((f ≫ Sigma.ι Y j) ≫ sigmaProj Y i) = 0
      rw [Category.assoc, ι_sigmaProj_of_ne Y hi.symm, comp_zero, map_zero]
    · change φ t j ((f ≫ Sigma.ι Y j) ≫ sigmaProj Y j) = φ t j f
      rw [Category.assoc, ι_sigmaProj_self, Category.comp_id]
  · ext (f : G ⟶ ∐ Y)
    exact ((finsum_comp_sigmaProj (hG f).choose_spec fun j => (φ t j).toAddMonoidHom).2
      m.hom.toAddMonoidHom fun j g => DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (hm j)) g).symm

end Sums

/-- Retracts of objects with a noetherian module of morphisms have one. -/
theorem isNoetherian_of_retract {G X Y : C} (h : Retract X Y)
    [IsNoetherian (End G)ᵐᵒᵖ ((preadditiveCoyonedaObj G).obj Y)] :
    IsNoetherian (End G)ᵐᵒᵖ ((preadditiveCoyonedaObj G).obj X) :=
  isNoetherian_of_surjective ((preadditiveCoyonedaObj G).map h.r).hom
    (LinearMap.range_eq_top.2 fun (f : G ⟶ X) => ⟨f ≫ h.i, (Category.assoc _ _ _).trans
      ((congrArg (f ≫ ·) h.retract).trans (Category.comp_id f))⟩)

/-- The endomorphisms of the image of an object under a fully faithful additive functor. -/
def endEquiv {D : Type u'} [Category.{v'} D] [Preadditive D] (E : C ⥤ D) [E.Full] [E.Faithful]
    [E.Additive] (G : C) : End G ≃+* End (E.obj G) :=
  { (Functor.FullyFaithful.ofFullyFaithful E).mulEquivEnd G with map_add' := fun _ _ => E.map_add }

variable [HasShift C ℤ]

/-- A compact object whose translates detect zero objects, without morphisms to its other translates
and with a noetherian ring of endomorphisms that contains the rational numbers. -/
structure IsNoetherianGenerator (G : C) : Prop where
  /-- It is compact. -/
  compact : factorsFiniteSums.{w} C G
  /-- Its endomorphisms form a noetherian ring. -/
  isNoetherianRing : IsNoetherianRing (End G)ᵐᵒᵖ
  /-- Natural numbers other than zero are invertible endomorphisms. -/
  isUnit_natCast (n : ℕ) (hn : n ≠ 0) : IsUnit (n : (End G)ᵐᵒᵖ)
  /-- It has no morphisms to its other translates. -/
  eq_zero (n : ℤ) (hn : n ≠ 0) (f : G ⟶ G⟦n⟧) : f = 0
  /-- Its translates detect zero objects. -/
  isZero (X : C) (hX : ∀ (n : ℤ) (f : G⟦n⟧ ⟶ X), f = 0) : IsZero X

namespace IsNoetherianGenerator

variable {G : C} (h : IsNoetherianGenerator.{w} G)

include h

/-- Equivalences that keep the translates of the generator keep the property. -/
theorem obj [HasCoproducts.{w} C] {D : Type u'} [Category.{v'} D] [Preadditive D] [HasShift D ℤ]
    (E : C ⥤ D) [E.IsEquivalence] [E.Additive]
    (hE : ∀ n : ℤ, Nonempty (E.obj (G⟦n⟧) ≅ (E.obj G)⟦n⟧)) :
    IsNoetherianGenerator.{w} (E.obj G) where
  compact :=
    have : E.asEquivalence.functor.Additive := ‹E.Additive›
    Triangulated.factorsFiniteSums_obj E.asEquivalence.toAdjunction h.compact
  isNoetherianRing :=
    have := h.isNoetherianRing
    isNoetherianRing_of_ringEquiv _ (endEquiv E G).op
  isUnit_natCast n hn := by
    simpa using (h.isUnit_natCast n hn).map (endEquiv E G).op
  eq_zero n hn f := by
    obtain ⟨i⟩ := hE n
    obtain ⟨g, hg⟩ := E.map_surjective (f ≫ i.inv)
    rw [← cancel_mono i.inv, ← hg, h.eq_zero n hn g, E.map_zero, zero_comp]
  isZero X hX := by
    refine IsZero.of_full_of_faithful_of_isZero E.inv X (h.isZero _ fun n f => ?_)
    obtain ⟨i⟩ := hE n
    refine E.map_injective ((cancel_epi i.inv).1
      ((cancel_mono (E.asEquivalence.counitIso.hom.app X)).1 ?_))
    exact (hX n _).trans (hX n _).symm

/-- The translates have the property. -/
theorem shift [HasCoproducts.{w} C] [∀ n : ℤ, (shiftFunctor C n).Additive] (m : ℤ) :
    IsNoetherianGenerator.{w} (G⟦m⟧) :=
  h.obj (shiftFunctor C m) fun n => ⟨shiftComm G n m⟩

end IsNoetherianGenerator

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (G : C)

instance : (preadditiveCoyonedaObj G).IsHomological where
  exact T hT := (ShortComplex.moduleCat_exact_iff _).2 fun (f : G ⟶ T.obj₂) (hf : f ≫ T.mor₂ = 0) =>
    let ⟨g, hg⟩ := T.coyoneda_exact₂ hT f hf
    ⟨g, hg.symm⟩

/-- The objects to whose translates the morphisms from `G` form noetherian modules. -/
def noetherianHom : ObjectProperty C := fun X =>
  ∀ n : ℤ, IsNoetherian (End G)ᵐᵒᵖ ((preadditiveCoyonedaObj G).obj (X⟦n⟧))

variable {G}

instance : (noetherianHom G).IsStableUnderRetracts where
  of_retract h hY n :=
    have := hY n
    isNoetherian_of_retract (h.map (shiftFunctor C n))

instance : (noetherianHom G).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun n => by
    have : Subsingleton ((preadditiveCoyonedaObj G).obj ((0 : C)⟦n⟧)) :=
      ⟨fun f g => ((shiftFunctor C n).map_isZero (isZero_zero C)).eq_of_tgt f g⟩
    infer_instance⟩
  isStableUnderShiftBy a := ⟨fun X h n =>
    have := h (a + n)
    isNoetherian_of_retract (.ofIso ((shiftFunctorAdd C a n).app X).symm)⟩
  ext₂' T hT h₁ h₃ := ObjectProperty.le_isoClosure _ _ fun n => by
    let S := (shortComplexOfDistTriangle _ (T.shift_distinguished hT n)).map
      (preadditiveCoyonedaObj G)
    have : IsNoetherian (End G)ᵐᵒᵖ S.X₁ := h₁ n
    have : IsNoetherian (End G)ᵐᵒᵖ S.X₃ := h₃ n
    have h : S.Exact := (preadditiveCoyonedaObj G).map_distinguished_exact _ _
    exact isNoetherian_of_range_eq_ker S.f.hom S.g.hom h.moduleCat_range_eq_ker

/-- **The morphisms to a compact object form a finite module** over the endomorphisms. -/
theorem IsNoetherianGenerator.finite_hom [IsTriangulated C] [HasCoproducts.{w} C]
    [LocallySmall.{w} C] (h : IsNoetherianGenerator.{w} G) {F : C}
    (hF : factorsFiniteSums.{w} C F) :
    Module.Finite (End G)ᵐᵒᵖ ((preadditiveCoyonedaObj G).obj F) := by
  have := h.isNoetherianRing
  have hGG : noetherianHom G G := fun n => by
    by_cases hn : n = 0
    · subst hn
      have : IsNoetherian (End G)ᵐᵒᵖ ((preadditiveCoyonedaObj G).obj ((𝟭 C).obj G)) :=
        isNoetherian_of_surjective (LinearMap.toSpanSingleton (End G)ᵐᵒᵖ _ (𝟙 G : G ⟶ G))
          (LinearMap.range_eq_top.2 fun (f : G ⟶ G) => ⟨.op f, Category.comp_id f⟩)
      exact isNoetherian_of_retract (.ofIso ((shiftFunctorZero C ℤ).app G))
    · have : Subsingleton ((preadditiveCoyonedaObj G).obj (G⟦n⟧)) :=
        ⟨fun f g => (h.eq_zero n hn f).trans (h.eq_zero n hn g).symm⟩
      infer_instance
  have := prop_of_factorsFiniteSums.{w} (fun _ : PUnit.{w + 1} => G) (noetherianHom G)
    (fun _ => h.compact) (fun _ => hGG) (fun X hX => h.isZero X (hX .unit)) hF 0
  have : IsNoetherian (End G)ᵐᵒᵖ ((preadditiveCoyonedaObj G).obj F) :=
    isNoetherian_of_retract (.ofIso ((shiftFunctorZero C ℤ).app F).symm)
  infer_instance

variable (C) in
/-- Homological functors to modules over noetherian rings that contain the rational numbers which
preserve coproducts, detect zero objects and take compact objects to finite modules. -/
def HasNoetherianHomology : Prop :=
  ∃ (κ : Type t') (E : κ → Type t) (_ : ∀ i, Ring (E i)) (_ : ∀ i, IsNoetherianRing (E i))
    (H : ∀ i, C ⥤ ModuleCat.{t} (E i)) (_ : ∀ i, (H i).IsHomological)
    (_ : ∀ i (J : Type w), PreservesColimitsOfShape (Discrete J) (H i)),
    (∀ i (n : ℕ), n ≠ 0 → IsUnit (n : E i)) ∧ (∀ M, (∀ i, IsZero ((H i).obj M)) → IsZero M) ∧
      ∀ i M, factorsFiniteSums.{w} C M → Module.Finite (E i) ((H i).obj M)

/-- **Noetherian homology from noetherian generators**: exact functors that preserve coproducts and
compact objects and detect zero objects give it. -/
theorem hasNoetherianHomology_of_functors {Λ : Type t'} {D : Λ → Type u'} [∀ l, Category.{v'} (D l)]
    [∀ l, Preadditive (D l)] [∀ l, HasZeroObject (D l)] [∀ l, HasShift (D l) ℤ]
    [∀ l (n : ℤ), (shiftFunctor (D l) n).Additive] [∀ l, Pretriangulated (D l)]
    [∀ l, IsTriangulated (D l)] [∀ l, HasCoproducts.{w} (D l)] [∀ l, LocallySmall.{w} (D l)]
    {G : ∀ l, D l} (hG : ∀ l, IsNoetherianGenerator.{w} (G l)) (F : ∀ l, C ⥤ D l)
    [∀ l, (F l).CommShift ℤ] [∀ l, (F l).IsTriangulated]
    [∀ l (J : Type w), PreservesColimitsOfShape (Discrete J) (F l)]
    (hF : ∀ M, (∀ l, IsZero ((F l).obj M)) → IsZero M)
    (hc : ∀ l M, factorsFiniteSums.{w} C M → factorsFiniteSums.{w} (D l) ((F l).obj M)) :
    HasNoetherianHomology.{v', t', w} C := by
  have h (i : Λ × ℤ) := (hG i.1).shift i.2
  have h₀ (i : Λ × ℤ) := (h i).isNoetherianRing
  have h₁ (i : Λ × ℤ) (J : Type w) :
      PreservesColimitsOfShape (Discrete J) (preadditiveCoyonedaObj ((G i.1)⟦i.2⟧)) :=
    have (Y : J → D i.1) := preservesColimit_preadditiveCoyonedaObj (Y := Y) ((h i).compact Y)
    preservesColimitsOfShape_of_discrete _
  refine ⟨Λ × ℤ, fun i => (End ((G i.1)⟦i.2⟧))ᵐᵒᵖ, inferInstance, h₀,
    fun i => F i.1 ⋙ preadditiveCoyonedaObj ((G i.1)⟦i.2⟧), inferInstance, inferInstance,
    fun i => (h i).isUnit_natCast, fun M hM => hF M fun l => (hG l).isZero _ fun n f => ?_,
    fun i M hM => (h i).finite_hom (hc i.1 M hM)⟩
  exact (ModuleCat.subsingleton_of_isZero (hM (l, n))).elim f (0 : (G l)⟦n⟧ ⟶ (F l).obj M)

/-- The endomorphisms of the free module of rank one in the derived category. -/
def freeEndEquiv (R : Type u) [Ring R] [HasDerivedCategory.{w'} (ModuleCat.{u} R)] :
    R ≃+* (End ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)))ᵐᵒᵖ :=
  let e : Module.End R R ≃+* End (ModuleCat.of R R) :=
    { toFun := fun f => ModuleCat.ofHom f
      invFun := fun f => f.hom
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  (RingEquiv.opOp R).trans ((RingEquiv.moduleEndSelf R).trans (e.trans (endEquiv _ _))).op

/-- **The free module of rank one** over a noetherian ring that contains the rational numbers. -/
theorem isNoetherianGenerator_free (R : Type u) [Ring R] [IsNoetherianRing R]
    (h : ∀ n : ℕ, n ≠ 0 → IsUnit (n : R)) [HasDerivedCategory.{w'} (ModuleCat.{u} R)] :
    IsNoetherianGenerator.{u}
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)) where
  compact := DerivedCategory.factorsFiniteSums_free
  isNoetherianRing := isNoetherianRing_of_ringEquiv R (freeEndEquiv R)
  isUnit_natCast n hn := by simpa using (h n hn).map (freeEndEquiv R)
  eq_zero n hn f := by
    refine DerivedCategory.eq_zero_of_homologyMap_eq_zero f (IsZero.eq_of_tgt ?_ _ _)
    have h : IsZero ((DerivedCategory.homologyFunctor _ 0).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) (-n)).obj (ModuleCat.of R R))) :=
      (lt_or_gt_of_ne (show 0 ≠ -n by lia)).elim
        (fun h => DerivedCategory.isZero_of_isGE _ (-n) 0 h)
        fun h => DerivedCategory.isZero_of_isLE _ (-n) 0 h
    exact h.of_iso ((DerivedCategory.homologyFunctor _ 0).mapIso
      (((DerivedCategory.singleFunctors (ModuleCat.{u} R)).shiftIso n (-n) 0 (by lia)).app _))
  isZero _ hX := DerivedCategory.isZero_of_free_shift hX

end SatakeTheory.CoarseFunctor.Vanishing

end
