/-
Equivalent bimodule categories have equivalent monoidal bimodules of endofunctors.
-/
import Canon.Lemmas.CategoryTheory.MonoidalMopMap
import Canon.Lemmas.TensorCat.Dual.BimoduleEquivalence
import Canon.Lemmas.TensorCat.KongZheng.Invariance.CentreConj
import Canon.Lemmas.TensorCat.KongZheng.Invariance.ProductIso
import Canon.TensorCat.BimoduleEndBimodule
import Canon.TensorCat.BimoduleEquivalent

/-!
# Invariance of the monoidal bimodule of bimodule endofunctors

If the bimodule categories `M` and `N` are equivalent, conjugation by an equivalence identifies
their monoidal bimodules of bimodule endofunctors over the two centres, in both conventions.

* `TensorCat.FinBimodCat.IsEquivalent.oppositeEndBimodule`: for `F ⊗ G = G ∘ F`.
* `TensorCat.FinBimodCat.IsEquivalent.endBimodule`: for `F ⊗ G = F ∘ G`.
-/

noncomputable section

namespace TensorCat.FinBimodCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

open DrinfeldCenter (linearMonoidalCat)

universe w v u

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} {M N : FinBimodCat k C D}
  (e : Bicategory.Equivalence M N)

section Identities

variable {A : Type*} [Category* A] {B : Type*} [Category* B]

/-- Two identities inside a composite under a functor cancel. -/
theorem map_comp_id (F : A ⥤ B) {a : A} {z z' : B} (m : z ⟶ F.obj a) {b c : A} (f : a ⟶ b)
    (g : b ⟶ c) (r : F.obj c ⟶ z') :
    ((m ≫ F.map (𝟙 a)) ≫ F.map ((𝟙 a ≫ f) ≫ g)) ≫ r =
      m ≫ F.map f ≫ F.map g ≫ r := by
  simp

/-- Two identities inside a composite cancel. -/
theorem comp_id_id {a b c d : A} (t : a ⟶ b) (f : b ⟶ c) (g : c ⟶ d) :
    t ≫ 𝟙 b ≫ (𝟙 b ≫ f) ≫ g = t ≫ f ≫ g := by
  simp

end Identities

/-- Conjugation carries the canonical functor to the centre to that of `N`. -/
def oppositeEndCentreConjIso :
    M.oppositeEndCentreFunctor ⋙ centreConj e ≅ N.oppositeEndCentreFunctor :=
  prodCompTensorIso (centreConj e) (leftCentreConjIso e) (rightCentreConjIso e)

/-- The isomorphism `oppositeEndCentreConjIso` is monoidal. -/
theorem isMonoidal_oppositeEndCentreConjIso :
    NatTrans.IsMonoidal (oppositeEndCentreConjIso e).hom :=
  haveI := isMonoidal_leftCentreConjIso e
  haveI := isMonoidal_rightCentreConjIso e
  isMonoidal_prodCompTensorIso (centreConj e) (leftCentreConjIso e) (rightCentreConjIso e)

/-- The underlying isomorphism of `oppositeEndCentreConjIso`. -/
def conjEndCentralIso :
    M.oppositeEndCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat ⋙ conjEnd e ≅
      N.oppositeEndCentreFunctor ⋙ DrinfeldCenter.forget N.oppositeEndCat :=
  NatIso.ofComponents
    (fun x => (DrinfeldCenter.forget N.oppositeEndCat).mapIso
      ((oppositeEndCentreConjIso e).app x))
    (fun f => congrArg (fun t => (DrinfeldCenter.forget N.oppositeEndCat).map t)
      ((oppositeEndCentreConjIso e).hom.naturality f))

/-- The isomorphism `conjEndCentralIso` is monoidal. -/
theorem isMonoidal_conjEndCentralIso : NatTrans.IsMonoidal (conjEndCentralIso e).hom := by
  have h := isMonoidal_oppositeEndCentreConjIso e
  refine ⟨?_, fun x y => ?_⟩
  · have := congrArg (fun t => (DrinfeldCenter.forget N.oppositeEndCat).map t) h.unit
    simp only [Functor.map_comp, Functor.LaxMonoidal.comp_ε] at this
    simp only [Functor.LaxMonoidal.comp_ε, Category.assoc, Functor.comp_map]
    have hM : ε (DrinfeldCenter.forget M.oppositeEndCat) = 𝟙 _ := rfl
    have hN : ε (DrinfeldCenter.forget N.oppositeEndCat) = 𝟙 _ := rfl
    rw [hM, hN]
    erw [CategoryTheory.Functor.map_id]
    erw [Category.id_comp, Category.id_comp]
    exact (Category.assoc _ _ _).symm.trans this
  · have := congrArg (fun t => (DrinfeldCenter.forget N.oppositeEndCat).map t) (h.tensor x y)
    simp only [Functor.map_comp, Functor.LaxMonoidal.comp_μ] at this
    simp only [Functor.LaxMonoidal.comp_μ, Category.assoc, Functor.comp_map]
    have hM : ∀ a b, μ (DrinfeldCenter.forget M.oppositeEndCat) a b = 𝟙 _ := fun _ _ => rfl
    have hN : ∀ a b, μ (DrinfeldCenter.forget N.oppositeEndCat) a b = 𝟙 _ := fun _ _ => rfl
    rw [hM, hN]
    erw [CategoryTheory.Functor.map_id]
    erw [Category.id_comp, Category.id_comp]
    exact (Category.assoc _ _ _).symm.trans this

/-- The isomorphism carries the half-braidings to the half-braidings. -/
theorem conjEndCentralIso_comm (x : DrinfeldCenter C.carrier × DrinfeldCenter D.carrier)
    (U : M.oppositeEndCat) :
    (conjEndCentralIso e).hom.app x ▷ (conjEnd e).obj U ≫
        (DrinfeldCenter.halfBraiding (N.oppositeEndCentreFunctor.obj x) ((conjEnd e).obj U)).hom =
      μ (conjEnd e) ((DrinfeldCenter.forget M.oppositeEndCat).obj
          (M.oppositeEndCentreFunctor.obj x)) U ≫
        (conjEnd e).map (DrinfeldCenter.halfBraiding (M.oppositeEndCentreFunctor.obj x) U).hom ≫
          δ (conjEnd e) U ((DrinfeldCenter.forget M.oppositeEndCat).obj
            (M.oppositeEndCentreFunctor.obj x)) ≫
            (conjEnd e).obj U ◁ (conjEndCentralIso e).hom.app x := by
  have h := ((oppositeEndCentreConjIso e).hom.app x).comm ((conjEnd e).obj U)
  refine h.trans ?_
  refine (congrArg (· ≫ _) (CenterTransport.pushIso_functor_obj (conjEquiv e) _ U)).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

/-- Equivalent bimodule categories have equivalent monoidal bimodules of bimodule endofunctors,
in the convention `F ⊗ G = G ∘ F`. -/
theorem IsEquivalent.oppositeEndBimodule (h : M.IsEquivalent N) :
    M.oppositeEndBimodule.IsEquivalent N.oppositeEndBimodule := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨a', ⟨η⟩, ⟨c⟩⟩ := exists_inverse_of_isEquivalence a ha
  let e : Bicategory.Equivalence M N := Bicategory.Equivalence.mkOfAdjointifyCounit η.symm c
  exact ⟨conjEnd e, conjEndMonoidal e, isTensorFunctor_conjEnd e, conjEnd_isEquivalence e,
    conjEndCentralIso e, isMonoidal_conjEndCentralIso e, conjEndCentralIso_comm e⟩

/-- Conjugation between the categories of endofunctors in the convention `F ⊗ G = F ∘ G`. -/
def conjEndOp : M.endCat ⥤ N.endCat :=
  (conjEnd e).mopLift

/-- Conjugation is monoidal in the other convention as well. -/
instance conjEndOpMonoidal : (conjEndOp e).Monoidal :=
  inferInstanceAs (conjEnd e).mopLift.Monoidal

/-- Conjugation in the other convention is an equivalence. -/
instance conjEndOp_isEquivalence : (conjEndOp e).IsEquivalence :=
  inferInstanceAs (conjEnd e).mopLift.IsEquivalence

/-- Conjugation in the other convention is additive. -/
instance conjEndOp_additive : (conjEndOp e).Additive where
  map_add {_ _ f g} := Quiver.Hom.unmop_inj ((conjEnd e).map_add (f := f.unmop) (g := g.unmop))

/-- Conjugation in the other convention is linear. -/
instance conjEndOp_linear : (conjEndOp e).Linear k where
  map_smul f r := Quiver.Hom.unmop_inj ((conjEnd e).map_smul r f.unmop)

/-- The underlying comparison in the other convention. -/
def conjEndOpCentralIso :
    M.endCentreFunctor ⋙ DrinfeldCenter.forget M.endCat ⋙ conjEndOp e ≅
      N.endCentreFunctor ⋙ DrinfeldCenter.forget N.endCat :=
  NatIso.ofComponents (fun x => ((conjEndCentralIso e).app x).mop)
    (fun f => Quiver.Hom.unmop_inj ((conjEndCentralIso e).hom.naturality f))

/-- The inverse half-braidings correspond. -/
theorem conjEndCentralIso_comm_inv (x : DrinfeldCenter C.carrier × DrinfeldCenter D.carrier)
    (U : M.oppositeEndCat) :
    (conjEnd e).obj U ◁ (conjEndCentralIso e).hom.app x ≫
        (DrinfeldCenter.halfBraiding (N.oppositeEndCentreFunctor.obj x) ((conjEnd e).obj U)).inv =
      μ (conjEnd e) U ((DrinfeldCenter.forget M.oppositeEndCat).obj
          (M.oppositeEndCentreFunctor.obj x)) ≫
        (conjEnd e).map (DrinfeldCenter.halfBraiding (M.oppositeEndCentreFunctor.obj x) U).inv ≫
          δ (conjEnd e) ((DrinfeldCenter.forget M.oppositeEndCat).obj
            (M.oppositeEndCentreFunctor.obj x)) U ≫
            (conjEndCentralIso e).hom.app x ▷ (conjEnd e).obj U := by
  rw [Iso.comp_inv_eq]
  simp only [Category.assoc]
  erw [conjEndCentralIso_comm e x U]
  rw [Functor.Monoidal.δ_μ_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id]
  erw [Category.id_comp, Functor.Monoidal.μ_δ_assoc]

variable (M) in
/-- The composite of the canonical functor with `DrinfeldCenter.toMonoidalOpposite`: it is
`endCentreFunctor M` with another monoidal structure. -/
def endCentreComposite :
    DrinfeldCenter C.carrier × DrinfeldCenter D.carrier ⥤ DrinfeldCenter M.endCat :=
  M.oppositeEndCentreFunctor ⋙ DrinfeldCenter.toMonoidalOpposite M.oppositeEndCat

variable (M) in
/-- The monoidal structure of the composite. -/
instance endCentreCompositeMonoidal : (endCentreComposite M).Monoidal :=
  inferInstanceAs
    (M.oppositeEndCentreFunctor ⋙
      DrinfeldCenter.toMonoidalOpposite M.oppositeEndCat).Monoidal

/-- The comparison in the other convention, between the composites with
`DrinfeldCenter.toMonoidalOpposite`. -/
def conjEndOpCompositeIso :
    endCentreComposite M ⋙ DrinfeldCenter.forget M.endCat ⋙ conjEndOp e ≅
      endCentreComposite N ⋙ DrinfeldCenter.forget N.endCat :=
  conjEndOpCentralIso e

/-- The comparison of the composites with `DrinfeldCenter.toMonoidalOpposite` is monoidal. -/
theorem isMonoidal_conjEndOpCompositeIso : NatTrans.IsMonoidal (conjEndOpCompositeIso e).hom := by
  have h := isMonoidal_oppositeEndCentreConjIso e
  refine ⟨?_, fun x y => ?_⟩
  · apply Quiver.Hom.unmop_inj
    have := congrArg (fun t => (DrinfeldCenter.forget N.oppositeEndCat).map t) h.unit
    simp only [Functor.map_comp, Functor.LaxMonoidal.comp_ε] at this
    change ((ε (conjEnd e) ≫ (conjEnd e).map (𝟙 _)) ≫ (conjEnd e).map (𝟙 _ ≫
      (DrinfeldCenter.forget M.oppositeEndCat).map (ε M.oppositeEndCentreFunctor))) ≫ _ =
      𝟙 _ ≫ 𝟙 _ ≫ (DrinfeldCenter.forget N.oppositeEndCat).map (ε N.oppositeEndCentreFunctor)
    erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp, Category.id_comp,
      Category.id_comp]
    exact this
  · apply Quiver.Hom.unmop_inj
    let X := M.oppositeEndCentreFunctor.obj x
    let Y := M.oppositeEndCentreFunctor.obj y
    have hb : (μ (conjEnd e) ((DrinfeldCenter.forget M.oppositeEndCat).obj Y)
          ((DrinfeldCenter.forget M.oppositeEndCat).obj X)) ≫
        (conjEnd e).map ((DrinfeldCenter.forget M.oppositeEndCat).map (β_ X Y).inv) =
      (DrinfeldCenter.forget N.oppositeEndCat).map
          (β_ ((centreConj e).obj X) ((centreConj e).obj Y)).inv ≫
        μ (conjEnd e) ((DrinfeldCenter.forget M.oppositeEndCat).obj X)
          ((DrinfeldCenter.forget M.oppositeEndCat).obj Y) := by
      have h1 : μ (centreConj e) Y X ≫ (centreConj e).map (β_ X Y).inv =
          (β_ ((centreConj e).obj X) ((centreConj e).obj Y)).inv ≫ μ (centreConj e) X Y := by
        rw [Iso.eq_inv_comp, ← Category.assoc, ← Functor.LaxBraided.braided, Category.assoc,
          ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
      have := congrArg (fun t => (DrinfeldCenter.forget N.oppositeEndCat).map t) h1
      simp only [Functor.map_comp] at this
      exact this
    have hnat := congrArg (fun t => (DrinfeldCenter.forget N.oppositeEndCat).map t)
      (BraidedCategory.braiding_inv_naturality ((oppositeEndCentreConjIso e).hom.app y)
        ((oppositeEndCentreConjIso e).hom.app x))
    have hten := congrArg (fun t => (DrinfeldCenter.forget N.oppositeEndCat).map t) (h.tensor x y)
    simp only [Functor.map_comp, Functor.LaxMonoidal.comp_μ] at hten hnat
    refine (map_comp_id (conjEnd e) _ _ _ _).trans (Eq.trans ?_ (comp_id_id _ _ _).symm)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hb).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      hten)).trans ?_)
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hnat.symm)).trans
      (Category.assoc _ _ _)

/-- The comparison in the other convention is monoidal. -/
theorem isMonoidal_conjEndOpCentralIso : NatTrans.IsMonoidal (conjEndOpCentralIso e).hom := by
  have h := isMonoidal_conjEndOpCompositeIso e
  let T := endCentreComposite M
  let T' := endCentreComposite N
  let K := DrinfeldCenter.forget M.endCat ⋙ conjEndOp e
  let K' := DrinfeldCenter.forget N.endCat
  let i := (conjEndOpCompositeIso e).hom
  refine ⟨?_, fun x y => ?_⟩
  · let u : 𝟙_ (DrinfeldCenter C.carrier × DrinfeldCenter D.carrier) ⟶ 𝟙_ _ :=
      Prod.mkHom (𝟙 _) (𝟙 _ ≫ 𝟙 _)
    have hu : u = 𝟙 _ := Prod.ext rfl (Category.id_comp _)
    change (ε K ≫ K.map (ε T ≫ T.map u)) ≫ i.app _ = ε K' ≫ K'.map (ε T' ≫ T'.map u)
    rw [hu, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
      Category.comp_id]
    exact h.unit
  · let t : x ⊗ y ⟶ x ⊗ y :=
      Prod.mkHom (𝟙 (x.1 ⊗ y.1)) ((β_ y.2 x.2).inv ≫ (β_ x.2 y.2).inv)
    change (μ K (T.obj x) (T.obj y) ≫ K.map (μ T x y ≫ T.map t)) ≫ i.app (x ⊗ y) =
      (i.app x ⊗ₘ i.app y) ≫ μ K' (T'.obj x) (T'.obj y) ≫ K'.map (μ T' x y ≫ T'.map t)
    rw [K.map_comp, K'.map_comp]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (i.naturality t)))).trans ?_)
    exact ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
      (Category.assoc _ _ _).symm).trans ((congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
        (h.tensor x y))).trans ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (Category.assoc _ _ _))))

/-- Equivalent bimodule categories have equivalent monoidal bimodules of bimodule endofunctors,
in the convention `F ⊗ G = F ∘ G`. -/
theorem IsEquivalent.endBimodule (h : M.IsEquivalent N) :
    M.endBimodule.IsEquivalent N.endBimodule := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨a', ⟨η⟩, ⟨c⟩⟩ := exists_inverse_of_isEquivalence a ha
  let e : Bicategory.Equivalence M N := Bicategory.Equivalence.mkOfAdjointifyCounit η.symm c
  exact ⟨conjEndOp e, conjEndOpMonoidal e, IsTensorFunctor.of_isEquivalence (k := k) (conjEndOp e),
    conjEndOp_isEquivalence e, conjEndOpCentralIso e, isMonoidal_conjEndOpCentralIso e,
    fun x U => Quiver.Hom.unmop_inj ((conjEndCentralIso_comm_inv e x U.unmop).trans
      (by rfl))⟩

end TensorCat.FinBimodCat
