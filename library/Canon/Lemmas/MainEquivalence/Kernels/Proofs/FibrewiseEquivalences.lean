import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.PointEquivalences
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.UniversalElements
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Modification.GroupTensor

/-!
# Morphisms that are equivalences over algebras

A morphism of prestacks in groupoids is an equivalence when it is one over every algebra.  Morphisms
to a fibre product are pairs of morphisms, up to isomorphism.

## Main results

* `SatakeTheory.IsPointEquivalence.of_isEquivalence_fibre`: equivalences over every algebra.
* `SatakeTheory.IsPointEquivalence.isEquivalence_fibre_of_comp_hom`: equivalences over one algebra and
  composites.
* `SatakeTheory.exists_hom_pairLift`: morphisms to a fibre product with given components.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry SatakeTheory.HeckeKernel
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq fiberProduct fiberProductFst
  fiberProductSnd FiberProductPoint)

namespace SatakeTheory

variable {k : Type u} [CommRing k] {P Q S : ClassicalPrestack k}
  {F : P.toBasedCategory ⥤ᵇ Q.toBasedCategory}

/-- **A morphism that is an equivalence over every algebra is an equivalence.** -/
theorem IsPointEquivalence.of_isEquivalence_fibre
    (h : ∀ R, (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq F R)).IsEquivalence) :
    IsPointEquivalence F where
  bijective_map a b := by
    let E := Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq F (P.p.obj b))
    have : E.IsEquivalence := h (P.p.obj b)
    have hQ {x y z : Q.obj} (m : x ⟶ y) {f g : y ⟶ z} (hf : Q.p.map f = Q.p.map g)
        (hm : m ≫ f = m ≫ g) : f = g :=
      (Q.existsUnique_factor m (m ≫ f) (Q.p.map f) (Q.p.map_comp m f).symm).unique
        ⟨rfl, rfl⟩ ⟨hf.symm, hm.symm⟩
    let b' : P.p.Fiber (P.p.obj b) := ⟨b, rfl⟩
    refine ⟨fun m n e => ?_, fun g => ?_⟩
    · have hn : P.p.IsHomLift (P.p.map m) n :=
        (F.isHomLift_iff _ n).1 (e ▸ (F.isHomLift_iff _ m).2 (IsHomLift.map P.p m))
      obtain ⟨u, ⟨hu, hm⟩, -⟩ := P.existsUnique_factor m n (𝟙 _)
        ((Category.comp_id _).trans (IsHomLift.eq_of_isHomLift P.p (P.p.map m) n))
      have h₁ : P.p.IsHomLift (𝟙 (P.p.obj b)) u := hu ▸ IsHomLift.map P.p u
      have := (F.isHomLift_iff (𝟙 (P.p.obj b)) u).2 h₁
      have h₃ : F.map u = 𝟙 (F.obj b) := hQ (F.map m)
        ((IsHomLift.fac' Q.p (𝟙 (P.p.obj b)) (F.map u)).trans (by simp))
        ((F.map_comp m u).symm.trans ((congrArg F.map hm).trans (e.symm.trans
          (Category.comp_id _).symm)))
      let u' : b' ⟶ b' := ⟨u, h₁⟩
      have h₄ : u' = 𝟙 b' := E.map_injective (Subtype.ext (h₃.trans (F.map_id b).symm))
      exact (Category.comp_id m).symm.trans
        ((congrArg (m ≫ ·) (congrArg Subtype.val h₄).symm).trans hm)
    · let f := eqToHom (F.w_obj a).symm ≫ Q.p.map g ≫ eqToHom (F.w_obj b)
      obtain ⟨c, φ, hφ⟩ := P.exists_lift a f
      have hc := IsHomLift.codomain_eq P.p f φ
      have := (F.isHomLift_iff f φ).2 hφ
      obtain ⟨v, ⟨hv, hg⟩, -⟩ := Q.existsUnique_factor (F.map φ) g
        (eqToHom ((F.w_obj c).trans (hc.trans (F.w_obj b).symm)))
        ((congrArg (· ≫ _) (IsHomLift.fac' Q.p f (F.map φ))).trans (by simp [f]))
      let c' : P.p.Fiber (P.p.obj b) := ⟨c, hc⟩
      let v' : E.obj c' ⟶ E.obj b' := ⟨v, IsHomLift.of_fac' Q.p _ _ ((F.w_obj c).trans hc)
        (F.w_obj b) (hv.trans (by rw [Category.id_comp]; exact (eqToHom_trans _ _).symm))⟩
      obtain ⟨u, hu⟩ := E.map_surjective v'
      exact ⟨φ ≫ u.1, (F.map_comp φ u.1).trans
        ((congrArg (F.map φ ≫ ·) (congrArg Subtype.val hu)).trans hg)⟩
  reachesPoints y := by
    have := h (Q.p.obj y)
    let i := (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq F (Q.p.obj y))).objObjPreimageIso
      ⟨y, rfl⟩
    exact ⟨_, i.hom.1, i.hom.2⟩

/-- Transformations between composites with an equivalence come from the factors. -/
theorem IsPointEquivalence.nonempty_hom_of_comp (hF : IsPointEquivalence F)
    {A B : S.toBasedCategory ⥤ᵇ P.toBasedCategory} (α : A.comp F ⟶ B.comp F) : Nonempty (A ⟶ B) :=
  have : F.toFunctor.Full := ⟨(hF.1 _ _).2⟩
  have : F.toFunctor.Faithful := ⟨fun {_ _} _ _ e => (hF.1 _ _).1 e⟩
  Tori.nonempty_hom_of_comp_fullyFaithful α

/-- Isomorphic morphisms are equivalences over the same algebras. -/
theorem isEquivalence_fibre_of_hom {F G : P.toBasedCategory ⥤ᵇ Q.toBasedCategory} (α : F ⟶ G)
    {R : CommAlgCat.{u} k}
    (h : (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq F R)).IsEquivalence) :
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq G R)).IsEquivalence := by
  let T := CoarseFunctor.invTransformation α
  have hα (a : P.obj) := CoarseFunctor.isIso_transformation_app α a
  let i : Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq F R) ≅
      Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq G R) :=
    NatIso.ofComponents (fun a =>
      { hom := ⟨α.toNatTrans.app a.1, α.isHomLift a.2⟩
        inv := ⟨T.toNatTrans.app a.1, T.isHomLift a.2⟩
        hom_inv_id := Subtype.ext (IsIso.hom_inv_id _ (I := hα a.1))
        inv_hom_id := Subtype.ext (IsIso.inv_hom_id _ (I := hα a.1)) })
      fun φ => Subtype.ext (α.toNatTrans.naturality φ.1)
  exact Functor.isEquivalence_of_iso i

/-- **A morphism is an equivalence over an algebra** when its composite with an equivalence is. -/
theorem IsPointEquivalence.isEquivalence_fibre_of_comp_hom
    {Ψ : P.toBasedCategory ⥤ᵇ Q.toBasedCategory} {F : Q.toBasedCategory ⥤ᵇ S.toBasedCategory}
    {G : P.toBasedCategory ⥤ᵇ S.toBasedCategory} (hF : IsPointEquivalence F) (α : Ψ.comp F ⟶ G)
    {R : CommAlgCat.{u} k}
    (h : (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq G R)).IsEquivalence) :
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq Ψ R)).IsEquivalence := by
  have := hF.isEquivalence_fibre R
  have : (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq Ψ R) ⋙
      Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq F R)).IsEquivalence :=
    isEquivalence_fibre_of_hom (CoarseFunctor.invTransformation α) h
  exact Functor.isEquivalence_of_comp_right _
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq F R))

/-- **Morphisms to a fibre product** are pairs of morphisms isomorphic to their components. -/
theorem exists_hom_pairLift {V : ClassicalPrestack k} {p : P.toBasedCategory ⥤ᵇ S.toBasedCategory}
    {q : Q.toBasedCategory ⥤ᵇ S.toBasedCategory}
    {Φ : V.toBasedCategory ⥤ᵇ (fiberProduct p q).toBasedCategory}
    {A : V.toBasedCategory ⥤ᵇ P.toBasedCategory} {B : V.toBasedCategory ⥤ᵇ Q.toBasedCategory}
    (α : Φ.comp (fiberProductFst p q) ⟶ A) (β : Φ.comp (fiberProductSnd p q) ⟶ B) :
    ∃ θ : A.comp p ⟶ B.comp q, Nonempty (Φ ⟶ pairLift A B θ) := by
  let θ : A.comp p ⟶ B.comp q := BasedCategory.whiskerRight (CoarseFunctor.invTransformation α) p ≫
    BasedCategory.whiskerLeft Φ (LanglandsTheory.Hecke.pairTransformation p q) ≫
      BasedCategory.whiskerRight β q
  refine ⟨θ, ⟨{ app := fun v => ⟨α.toNatTrans.app v, β.toNatTrans.app v, ?_⟩,
                naturality := fun _ _ φ => FiberProductPoint.Hom.ext (α.toNatTrans.naturality φ)
                  (β.toNatTrans.naturality φ),
                isHomLift' := fun v => ?_ }⟩⟩
  · have := CoarseFunctor.isIso_transformation_app α v
    have h : p.map (α.toNatTrans.app v) ≫
        p.map ((CoarseFunctor.invTransformation α).toNatTrans.app v) = 𝟙 _ :=
      (p.map_comp _ _).symm.trans ((congrArg p.map (IsIso.hom_inv_id _)).trans (p.map_id _))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.id_comp _))
  · exact IsHomLift.of_fac' _ _ _ (Φ.w_obj v) (A.w_obj v)
      (@IsHomLift.fac' _ _ _ _ P.p _ _ _ _ (𝟙 (V.p.obj v)) (α.toNatTrans.app v) (α.isHomLift' v))

end SatakeTheory

end
