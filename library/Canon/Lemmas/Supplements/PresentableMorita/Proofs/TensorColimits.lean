import Canon.Bridge.Proofs.InfinityCat.SpectrumModules.AlgebraSegal
import Canon.Lemmas.FoundationalLemmas.PrL.Components
import Canon.Lemmas.InfinityCat.CatElements.EdgeTransport
import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction
import Canon.Lemmas.InfinityCat.PrLTensor.Proofs.Members
import Canon.Lemmas.Supplements.PresentableMorita.Presentable
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.OppositeFunctor
import Canon.Lemmas.FurtherTheorems.FunctorFamilies.Proofs.Opposite

/-!
# Tensoring with points keeps small colimits

An operation takes the objects of the members of a family of presentable infinity-categories to an
object of another one.  If all but one of these objects are fixed, then this is a functor of the
remaining one, and it preserves small colimits.

## Main results

* `InfinityCat.PrLTensor.exists_insertion`: in the operad of presentable infinity-categories.
* `Supplements.PrLModel.exists_insertion`: for the points over a model of it, which are objects
  with the opposite arrows.
-/

universe w v u

open CategoryTheory Simplicial Opposite SSet

/-- An edge in a larger universe. -/
abbrev SSet.Edge.ulift {K : SSet.{u}} {s t : K _⦋0⦌} (e : Edge s t) :
    Edge (X := SSet.uliftFunctor.{v}.obj K) ⟨s⟩ ⟨t⟩ :=
  Edge.mk ⟨e.edge⟩ (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq)

namespace InfinityCat

/-- The opposite of a square one of whose sides is an opposite. -/
theorem AreNaturallyEquivalent.transpose {X Y C D : SSet.{u}} [Quasicategory D]
    {φ : X ⟶ opFunctor.obj C} {φ' : Y ⟶ opFunctor.obj D} {F : X ⟶ Y} {g : C ⟶ D}
    (h : AreNaturallyEquivalent (F ≫ φ') (φ ≫ opFunctor.map g)) : AreNaturallyEquivalent
      (opFunctor.map F ≫ opFunctor.map φ' ≫ opFunctorCompOpFunctorIso.hom.app D)
      ((opFunctor.map φ ≫ opFunctorCompOpFunctorIso.hom.app C) ≫ g) := by
  have := JoyalHorn.quasicategory_op (S := D)
  have h' := h.symm.op.comp_right (opFunctorCompOpFunctorIso.hom.app D)
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc] at h'
  rw [Category.assoc]
  exact opFunctorCompOpFunctorIso.hom.naturality g ▸ h'

namespace PrLTensor

/-- If functors on a product are projections followed by equivalences, then there is a functor to
the product for which one of them varies and the others are fixed. -/
theorem exists_section {n : ℕ} {X Y : Fin n → SSet.{u}} {E : ∀ j, X j ⟶ Y j}
    (hE : ∀ j, IsEquivalence (E j)) {F : ∀ j, piSSet X ⟶ Y j}
    (hF : ∀ j, AreNaturallyEquivalent (F j) (piSSetProj j ≫ E j)) {Z : SSet.{u}}
    {G : piSSet X ⟶ Z} (hG : PreservesColimitsSeparately.{w} G) (i : Fin n)
    (V : ∀ j, (Y j) _⦋0⦌) :
    ∃ L : Y i ⟶ piSSet X, AreNaturallyEquivalent (L ≫ F i) (𝟙 _) ∧
      (∀ j, j ≠ i → AreNaturallyEquivalent (L ≫ F j) (const (V j))) ∧
        PreservesSmallColimits.{w} (L ≫ G) := by
  choose h₀ h₁ E' hE₁ hE₂ using hE
  let x j : j ≠ i → (X j) _⦋0⦌ := fun _ => (E' j).app _ (V j)
  refine ⟨E' i ≫ piSSetInsert i x, ?_, fun j hj => ?_, ?_⟩
  · have h := (hF i).comp_left (E' i ≫ piSSetInsert i x)
    rw [Category.assoc _ _ (piSSetProj i ≫ _), ← Category.assoc (piSSetInsert i x),
      piSSetInsert_proj_self, Category.id_comp] at h
    exact h.trans (hE₂ i)
  · have h := (hF j).comp_left (E' i ≫ piSSetInsert i x)
    have h₂ := (hE₂ j).comp_left (const (X := Y i) (V j))
    rw [Category.assoc _ _ (piSSetProj j ≫ _), ← Category.assoc (piSSetInsert i x),
      piSSetInsert_proj_of_ne i x hj, ← Category.assoc, comp_const, const_comp] at h
    rw [← Category.assoc, const_comp, const_comp, Category.comp_id] at h₂
    exact h.trans h₂
  · rw [Category.assoc]
    exact PresentableObj.preservesSmallColimits_comp (IsEquivalence.preservesSmallColimits
      ⟨h₁ i, h₀ i, E i, (hE₂ i).symm, (hE₁ i).symm⟩) (hG i x)

/-- **Operations preserve small colimits in each variable**: an object of one member of a family and
fixed objects of the others give an object of the family. -/
theorem exists_insertion {n : ℕ} {x z : PrLTensor.{w, u} _⦋0⦌} {y : Fin n → PrLTensor.{w, u} _⦋0⦌}
    {e : ∀ j, Edge x (y j)} (he : ∀ j, PrLTensor.proj.app _ (e j).edge = (NFin.rho n j).edge ∧
      IsCoCartesianEdge PrLTensor.proj (e j).edge) {f : Edge x z}
    (hf : PrLTensor.proj.app _ f.edge = (NFin.fold n).edge) (i : Fin n)
    (V : ∀ j, (CatInfty.obj (toCatInfty.app _ (y j))).obj _⦋0⦌) :
    ∃ L : (CatInfty.obj (toCatInfty.app _ (y i))).obj ⟶ (CatInfty.obj (toCatInfty.app _ x)).obj,
      AreNaturallyEquivalent (L ≫ (CatInfty.functor ((e i).map toCatInfty)).hom) (𝟙 _) ∧
      (∀ j, j ≠ i → AreNaturallyEquivalent (L ≫ (CatInfty.functor ((e j).map toCatInfty)).hom)
        (const (V j))) ∧
      PreservesSmallColimits.{w} (L ≫ (CatInfty.functor (f.map toCatInfty)).hom) := by
  obtain ⟨⟨k, C⟩, rfl⟩ := CoherentNerve.exists_eq_vertexOf x
  obtain rfl : k = n := congrArg (fun v : NFin.{u + 1} _⦋0⦌ => (nerveEquiv v).card)
    ((f.map PrLTensor.proj).src_eq.symm.trans
      ((congrArg (NFin.{u + 1}.δ 1) hf).trans (NFin.fold n).src_eq))
  choose E hE hF using fun j => exists_isEquivalence_of_rho (e j) (he j).2 j (he j).1 j rfl
  exact exists_section hE hF (preservesColimitsSeparately_of_fold f hf) i V

end PrLTensor

end InfinityCat

namespace Supplements

open InfinityCat
open FoundationalLemmas.PrL (preservesSmallColimits_iff_of_areNaturallyEquivalent)
open FurtherTheorems.FunctorFamilies (areNaturallyEquivalent_of_op)

/-- The opposites of the fibres of the elements of a family of opposite infinity-categories are the
infinity-categories of the family. -/
theorem IsOpposite.exists_isEquivalence_fibre {T : CatInfty.{u} ⟶ CatInfty.{u}} (hT : IsOpposite T)
    {K : SSet.{u}} (p : SSet.uliftFunctor.{u + 1}.obj K ⟶ CatInfty.{u}) :
    ∃ ψ : ∀ s : K _⦋0⦌, opFunctor.obj (fibre (catElements.proj (p ≫ T)) s : SSet.{u}) ⟶
        (CatInfty.obj (p.app _ ⟨s⟩)).obj,
      (∀ s, InfinityCat.IsEquivalence (ψ s)) ∧ ∀ {s t : K _⦋0⦌} (e : Edge s t)
        (F : (fibre (catElements.proj (p ≫ T)) s : SSet.{u}) ⟶ fibre (catElements.proj (p ≫ T)) t),
          IsAssociatedFunctor (catElements.proj (p ≫ T)) e F → AreNaturallyEquivalent
            (opFunctor.map F ≫ ψ t) (ψ s ≫ (CatInfty.functor (e.ulift.map p)).hom) := by
  obtain ⟨ε, hε, hεF⟩ := hT.exists_functor
  choose h₀ h₁ β hβ hβ' using fun s : K _⦋0⦌ => isEquivalence_fibreInclusion (p ≫ T) s
  have hψ s : InfinityCat.IsEquivalence (opFunctor.map (β s ≫ ε (p.app _ ⟨s⟩))) :=
    (InfinityCat.IsEquivalence.comp ⟨h₁ s, h₀ s, _, (hβ' s).symm, (hβ s).symm⟩ (hε _)).op
  have hQ s : Quasicategory (CatInfty.obj (p.app _ ⟨s⟩)).obj := (CatInfty.obj _).property
  refine ⟨fun s => opFunctor.map (β s ≫ ε _) ≫ opFunctorCompOpFunctorIso.hom.app _, fun s =>
    have := (hψ s).2.1
    (hψ s).comp (isEquivalence_of_isIso _), fun {s t} e F hF => ?_⟩
  have := (hε (p.app _ ⟨t⟩)).2.1
  have a₁ := ((hβ' s).comp_right (F ≫ β t ≫ ε _)).symm
  have a₂ := ((areNaturallyEquivalent_fibreInclusion_comp_associated (p ≫ T) e F hF).comp_left
    (β s)).comp_right (β t ≫ ε _)
  have a₃ := (((hβ t).comp_left (β s ≫ (CatInfty.functor (e.ulift.map (p ≫ T))).hom)).comp_right
    (ε _)).symm
  have a₄ := (hεF (e.ulift.map p)).comp_left (β s)
  simp only [Category.assoc, Category.id_comp, Category.comp_id] at a₁ a₂ a₃ a₄
  exact (((a₁.trans a₂).trans a₃).trans a₄).transpose

namespace PrLModel

variable (S : PrLModel)

/-- CoCartesian edges of the model are coCartesian in the operad of presentable
infinity-categories. -/
theorem isCoCartesianEdge_toPrL {x y : S.V _⦋0⦌} {e : Edge x y}
    (he : IsCoCartesianEdge S.proj e.edge) :
    IsCoCartesianEdge PrLTensor.proj (e.ulift.map S.toPrL).edge :=
  let h := isSymmetricMonoidal_ulift_of_prLTensor S.isSymmetricMonoidal.isCoCartesianFibration
    S.isEquivalence S.comp_proj
  (CatTransfer.exists_inverse_preserving h.1.isCoCartesianFibration
    FurtherNotions.LinearPresentable.isSymmetricMonoidal_prLTensor.isCoCartesianFibration h.2).2.1 _
      ((isCoCartesianEdge_ulift_comp_iff S.proj NFin.uliftIso e.edge).2 he)

/-- Edges of the model lie over the same maps in the operad of presentable infinity-categories. -/
theorem proj_toPrL {x y : S.V _⦋0⦌} (e : Edge x y) :
    PrLTensor.proj.app _ (e.ulift.map S.toPrL).edge = NFin.ofULift.app _ ⟨S.proj.app _ e.edge⟩ :=
  ConcreteCategory.congr_hom (NatTrans.congr_app S.comp_proj _) _

variable {n : ℕ} {x z : S.V _⦋0⦌} {y : Fin n → S.V _⦋0⦌} {e : ∀ j, Edge x (y j)} {f : Edge x z}

/-- Operations preserve small colimits in each variable. -/
theorem exists_insertion_categories (he : ∀ j, S.proj.app _ (e j).edge = (NFin.rho n j).edge ∧
      IsCoCartesianEdge S.proj (e j).edge) (hf : S.proj.app _ f.edge = (NFin.fold n).edge)
    (i : Fin n) (V : ∀ j, (CatInfty.obj (S.categories.app _ ⟨y j⟩)).obj _⦋0⦌) :
    ∃ L : (CatInfty.obj (S.categories.app _ ⟨y i⟩)).obj ⟶
        (CatInfty.obj (S.categories.app _ ⟨x⟩)).obj,
      AreNaturallyEquivalent (L ≫ (CatInfty.functor ((e i).ulift.map S.categories)).hom) (𝟙 _) ∧
      (∀ j, j ≠ i → AreNaturallyEquivalent
        (L ≫ (CatInfty.functor ((e j).ulift.map S.categories)).hom) (const (V j))) ∧
      PreservesSmallColimits.{0} (L ≫ (CatInfty.functor (f.ulift.map S.categories)).hom) :=
  PrLTensor.exists_insertion (e := fun j => (e j).ulift.map S.toPrL)
    (fun j => ⟨(S.proj_toPrL (e j)).trans ((congrArg (fun a => NFin.ofULift.app _ ⟨a⟩)
      (he j).1).trans (PrLTensor.ofULift_rho n j)), S.isCoCartesianEdge_toPrL (he j).2⟩)
    (f := f.ulift.map S.toPrL) ((S.proj_toPrL f).trans ((congrArg (fun a =>
      NFin.ofULift.app _ ⟨a⟩) hf).trans (PrLTensor.ofULift_fold n))) i V

/-- **Tensoring with points keeps small colimits**: a point of one member of a family and fixed
points of the others give a point of the family. -/
theorem exists_insertion {T : CatInfty.{1} ⟶ CatInfty.{1}} (hT : IsOpposite T)
    (he : ∀ j, S.proj.app _ (e j).edge = (NFin.rho n j).edge ∧
      IsCoCartesianEdge S.proj (e j).edge) (hf : S.proj.app _ f.edge = (NFin.fold n).edge)
    {F : ∀ j, (fibre (S.pointsProj T) x : SSet.{1}) ⟶ fibre (S.pointsProj T) (y j)}
    (hF : ∀ j, IsAssociatedFunctor (S.pointsProj T) (e j) (F j))
    {G : (fibre (S.pointsProj T) x : SSet.{1}) ⟶ fibre (S.pointsProj T) z}
    (hG : IsAssociatedFunctor (S.pointsProj T) f G) (i : Fin n)
    (V : ∀ j, (fibre (S.pointsProj T) (y j) : SSet.{1}) _⦋0⦌) :
    ∃ L : (fibre (S.pointsProj T) (y i) : SSet.{1}) ⟶ fibre (S.pointsProj T) x,
      AreNaturallyEquivalent (L ≫ F i) (𝟙 _) ∧
      (∀ j, j ≠ i → AreNaturallyEquivalent (L ≫ F j) (const (V j))) ∧
      PreservesSmallColimits.{0} (opFunctor.map (L ≫ G)) := by
  obtain ⟨ψ, hψ, hψF⟩ := hT.exists_isEquivalence_fibre S.categories
  obtain ⟨Q, h₁, h₂, h₃⟩ := S.exists_insertion_categories he hf i fun j =>
    (ψ (y j)).app _ (opObjEquiv.symm (V j))
  choose q₁ q₂ ψ' hψ₁ hψ₂ using hψ
  have := opFunctor_isEquivalence.{1}
  obtain ⟨L, hL⟩ := opFunctor.map_surjective (ψ (y i) ≫ Q ≫ ψ' x)
  have key {t : S.V _⦋0⦌} {g : Edge x t} {A : (fibre (S.pointsProj T) x : SSet.{1}) ⟶ _}
      (hA : IsAssociatedFunctor (S.pointsProj T) g A) : AreNaturallyEquivalent
        (opFunctor.map (L ≫ A)) (ψ (y i) ≫
          (Q ≫ (CatInfty.functor (g.ulift.map S.categories)).hom) ≫ ψ' t) := by
    have := q₁ t
    have a₁ := (hψ₁ t).comp_left (ψ (y i) ≫ Q ≫ ψ' x ≫ opFunctor.map A)
    have a₂ := ((hψF g A hA).comp_left (ψ (y i) ≫ Q ≫ ψ' x)).comp_right (ψ' t)
    have a₃ := ((hψ₂ x).comp_left (ψ (y i) ≫ Q)).comp_right
      ((CatInfty.functor (g.ulift.map S.categories)).hom ≫ ψ' t)
    rw [Functor.map_comp, hL]
    simp only [Category.assoc, Category.comp_id] at a₁ a₂ a₃ ⊢
    exact (a₁.trans a₂).trans a₃
  have hq j := q₁ (y j)
  refine ⟨L, areNaturallyEquivalent_of_op ?_, fun j hj => areNaturallyEquivalent_of_op ?_,
    (preservesSmallColimits_iff_of_areNaturallyEquivalent (key hG)).2 ?_⟩
  · have a := (h₁.comp_left (ψ (y i))).comp_right (ψ' (y i))
    rw [Category.comp_id, Category.assoc] at a
    rw [opFunctor.map_id]
    exact ((key (hF i)).trans (a.trans (hψ₁ (y i)).symm)).symm
  · have a := ((h₂ j hj).comp_left (ψ (y i))).comp_right (ψ' (y j))
    have b := (hψ₁ (y j)).comp_left (const (opObjEquiv.symm (V j)) :
      opFunctor.obj (fibre (S.pointsProj T) (y i)) ⟶ _)
    rw [comp_const, Category.assoc] at a
    rw [Category.comp_id, ← Category.assoc, const_comp] at b
    exact ((key (hF j)).trans (a.trans b.symm)).symm
  · exact PresentableObj.preservesSmallColimits_comp
      (IsEquivalence.preservesSmallColimits ⟨q₁ _, q₂ _, _, hψ₁ _, hψ₂ _⟩)
      (PresentableObj.preservesSmallColimits_comp h₃ (IsEquivalence.preservesSmallColimits
        ⟨q₂ _, q₁ _, _, (hψ₂ _).symm, (hψ₁ _).symm⟩))

end PrLModel

end Supplements
