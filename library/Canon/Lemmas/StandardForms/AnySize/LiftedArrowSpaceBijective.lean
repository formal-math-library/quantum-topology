import Canon.Lemmas.StandardForms.AnySize.LiftedArrowSpace

/-!
# Every arrow of a lifted space is a lifted arrow

A small n-uple simplicial space, regarded level by level as one in a larger universe, gains no
paths, no arrows and no composition witnesses: each of those of the lift is the lift of exactly one
of the small space. So two objects are equivalent as soon as their lifts are.

## Main definitions

* `StandardForms.AnySize.liftArrowEquiv X x y`: the bijection from the arrows from `x` to `y` to
  those between the lifts of `x` and `y`.

## Main results

* `StandardForms.AnySize.exists_objMap_liftWitness`: every composition witness of a lifted space is
  a lifted one.
* `StandardForms.AnySize.isEquivalentObj_of_up`: objects with equivalent lifts are equivalent.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace StandardForms.AnySize

section Spaces

variable {X Y Z : SSet.{0}} {X' Y' Z' : SSet.{w}}

/-- A map out of a lifted simplicial set is an isomorphism if every map to its target from a lifted
simplicial set comes from exactly one small map. -/
theorem isIso_of_bijective (φ : SSet.uliftFunctor.{w, 0}.obj X ⟶ X')
    (h : ∀ K : SSet.{0}, Function.Bijective fun a : K ⟶ X => SSet.uliftFunctor.{w, 0}.map a ≫ φ) :
    IsIso φ := by
  refine (NatTrans.isIso_iff_isIso_app φ).2 fun m => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · intro x y hxy
    have key : ∀ z : (SSet.uliftFunctor.{w, 0}.obj X).obj m,
        SSet.yonedaEquiv ((SSet.Ulift.simplexIso.{w} m.unop).inv ≫
          SSet.uliftFunctor.{w, 0}.map (SSet.yonedaEquiv.symm z.down) ≫ φ) = φ.app m z := fun z =>
      congrArg (fun a => φ.app m (ULift.up a)) (SSet.yonedaEquiv.apply_symm_apply z.down)
    refine ULift.ext _ _ (SSet.yonedaEquiv.symm.injective ((h _).1 ?_))
    exact (cancel_epi (SSet.Ulift.simplexIso.{w} m.unop).inv).1
      (SSet.yonedaEquiv.injective ((key x).trans (hxy.trans (key y).symm)))
  · intro x
    obtain ⟨a, ha⟩ := (h (SSet.stdSimplex.obj m.unop)).2
      ((SSet.Ulift.simplexIso.{w} m.unop).hom ≫ SSet.yonedaEquiv.symm x)
    exact ⟨ULift.up (SSet.yonedaEquiv a),
      (SSet.yonedaEquiv.symm_apply_eq.1 ((Iso.inv_comp_eq _).2 ha).symm).symm⟩

/-- Every family of paths in a lifted space comes from exactly one small family. -/
theorem bijective_liftedPathMap (γ : SSet.uliftFunctor.{w, 0}.obj Z ⟶ Z') [IsIso γ] (K : SSet.{0}) :
    Function.Bijective fun p : K ⟶ pathSpace Z =>
      SSet.uliftFunctor.{w, 0}.map p ≫ liftedPathMap γ := by
  constructor
  · intro p q h
    have h' := congrArg MonoidalClosed.uncurry h
    simp only [uncurry_map_liftedPathMap, cancel_epi, cancel_mono] at h'
    exact MonoidalClosed.uncurry_injective (SSet.Ulift.fullyFaithful.map_injective h')
  · intro p
    let q : Δ[1] ⊗ K ⟶ Z := SSet.Ulift.fullyFaithful.preimage ((SSet.Ulift.tensorIso.{w} _ _).hom ≫
      (SSet.Ulift.simplexIso.{w} ⦋1⦌).hom ▷ _ ≫ MonoidalClosed.uncurry p ≫ inv γ)
    refine ⟨MonoidalClosed.curry q, MonoidalClosed.uncurry_injective ?_⟩
    simp [uncurry_map_liftedPathMap, q, Functor.FullyFaithful.map_preimage]

variable {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}

/-- Lifting commutes with homotopy fibre products. -/
theorem isIso_liftedHoPullbackMap (α : SSet.uliftFunctor.{w, 0}.obj X ⟶ X')
    (β : SSet.uliftFunctor.{w, 0}.obj Y ⟶ Y') (γ : SSet.uliftFunctor.{w, 0}.obj Z ⟶ Z')
    (hf : SSet.uliftFunctor.{w, 0}.map f ≫ γ = α ≫ f')
    (hg : SSet.uliftFunctor.{w, 0}.map g ≫ γ = β ≫ g') [IsIso α] [IsIso β] [IsIso γ] :
    IsIso (liftedHoPullbackMap α β γ hf hg) := by
  refine isIso_of_bijective _ fun K => ⟨fun a b h => ?_, fun b => ?_⟩
  · have h₁ := congrArg (· ≫ hoPullback.fst f' g') h
    have h₂ := congrArg (· ≫ hoPullback.snd f' g') h
    have h₃ := congrArg (· ≫ hoPullback.path f' g') h
    simp only [liftedHoPullbackMap, Category.assoc, hoPullback.mk_fst, hoPullback.mk_snd,
      hoPullback.mk_path, ← Functor.map_comp_assoc, cancel_mono] at h₁ h₂ h₃
    exact hoPullback.hom_ext (SSet.Ulift.fullyFaithful.map_injective h₁)
      (SSet.Ulift.fullyFaithful.map_injective h₂) ((bijective_liftedPathMap γ K).1 h₃)
  · obtain ⟨p, hp⟩ := (bijective_liftedPathMap γ K).2 (b ≫ hoPullback.path f' g')
    let a₁ : K ⟶ X := SSet.Ulift.fullyFaithful.preimage (b ≫ hoPullback.fst f' g' ≫ inv α)
    let a₂ : K ⟶ Y := SSet.Ulift.fullyFaithful.preimage (b ≫ hoPullback.snd f' g' ≫ inv β)
    have h₁ : SSet.uliftFunctor.{w, 0}.map a₁ ≫ α = b ≫ hoPullback.fst f' g' := by
      simp [a₁, Functor.FullyFaithful.map_preimage]
    have h₂ : SSet.uliftFunctor.{w, 0}.map a₂ ≫ β = b ≫ hoPullback.snd f' g' := by
      simp [a₂, Functor.FullyFaithful.map_preimage]
    have e₁ : a₁ ≫ f = p ≫ pathSpace.ev Z 0 := by
      refine SSet.Ulift.fullyFaithful.map_injective ((cancel_mono γ).1 ?_)
      rw [Functor.map_comp_assoc, Functor.map_comp_assoc, hf, ← liftedPathMap_ev, reassoc_of% h₁,
        hoPullback.condition₀]
      exact congrArg (· ≫ pathSpace.ev Z' 0) hp.symm
    have e₂ : a₂ ≫ g = p ≫ pathSpace.ev Z 1 := by
      refine SSet.Ulift.fullyFaithful.map_injective ((cancel_mono γ).1 ?_)
      rw [Functor.map_comp_assoc, Functor.map_comp_assoc, hg, ← liftedPathMap_ev, reassoc_of% h₂,
        hoPullback.condition₁]
      exact congrArg (· ≫ pathSpace.ev Z' 1) hp.symm
    refine ⟨hoPullback.mk a₁ a₂ p e₁ e₂, hoPullback.hom_ext ?_ ?_ ?_⟩ <;>
      simp only [liftedHoPullbackMap, Category.assoc, hoPullback.mk_fst, hoPullback.mk_snd,
        hoPullback.mk_path, ← Functor.map_comp_assoc]
    exacts [h₁, h₂, hp]

end Spaces

section Levelwise

variable {J : Type*} [Category J] {F G H : J ⥤ SSet.{0}} {F' G' H' : J ⥤ SSet.{w}}
  {f : F ⟶ H} {g : G ⟶ H} {f' : F' ⟶ H'} {g' : G' ⟶ H'}

/-- Lifting commutes with levelwise homotopy fibre products. -/
theorem isIso_liftedHoPullbackFunctorMap {a : F ⋙ SSet.uliftFunctor.{w, 0} ⟶ F'}
    {b : G ⋙ SSet.uliftFunctor.{w, 0} ⟶ G'} {c : H ⋙ SSet.uliftFunctor.{w, 0} ⟶ H'}
    (h₁ : Functor.whiskerRight f _ ≫ c = a ≫ f') (h₂ : Functor.whiskerRight g _ ≫ c = b ≫ g')
    (ha : IsIso a) (hb : IsIso b) (hc : IsIso c) :
    IsIso (liftedHoPullbackFunctorMap a b c h₁ h₂) :=
  (NatTrans.isIso_iff_isIso_app _).2 fun j =>
    isIso_liftedHoPullbackMap _ _ _ (NatTrans.congr_app h₁ j) (NatTrans.congr_app h₂ j)

/-- Lifting commutes with products of diagrams. -/
theorem isIso_lift_whiskerRight (F G : J ⥤ SSet.{0}) :
    IsIso (lift (Functor.whiskerRight (fst F G) SSet.uliftFunctor.{w, 0})
      (Functor.whiskerRight (snd F G) SSet.uliftFunctor.{w, 0})) :=
  (NatTrans.isIso_iff_isIso_app _).2 fun j =>
    (SSet.Ulift.tensorIso.{w} (F.obj j) (G.obj j)).isIso_hom

/-- Lifting commutes with triple products of diagrams. -/
theorem isIso_lift_lift_whiskerRight (F G H : J ⥤ SSet.{0}) :
    IsIso (lift (Functor.whiskerRight (fst F (G ⊗ H)) SSet.uliftFunctor.{w, 0})
      (lift (Functor.whiskerRight (snd F (G ⊗ H) ≫ fst G H) SSet.uliftFunctor.{w, 0})
        (Functor.whiskerRight (snd F (G ⊗ H) ≫ snd G H) SSet.uliftFunctor.{w, 0}))) :=
  (NatTrans.isIso_iff_isIso_app _).2 fun j =>
    (SSet.Ulift.tensorIso.{w} (F.obj j) (G.obj j ⊗ H.obj j) ≪≫
      whiskerLeftIso _ (SSet.Ulift.tensorIso.{w} (G.obj j) (H.obj j))).isIso_hom

/-- The lift of the constant diagram on the point is the constant diagram on the point. -/
theorem isIso_liftedPoint : IsIso (liftedPoint.{w} J) :=
  (NatTrans.isIso_iff_isIso_app _).2 fun _ => (SSet.Ulift.simplexIso.{w} ⦋0⦌).isIso_hom

end Levelwise

section Arrows

variable {n : ℕ} (X : NUpleSimplicialSpace.{0} (n + 1))

/-- The space of arrows of a lifted space is the lift of the space of arrows. -/
instance isIso_liftArrow (x y : X.Obj) : IsIso (liftArrow.{w} X x y) :=
  isIso_liftedHoPullbackFunctorMap _ _ (IsIso.id _) isIso_liftedPoint (isIso_lift_whiskerRight _ _)

/-- Lifting is a bijection from the arrows from `x` to `y` to the arrows from the lift of `x` to
that of `y`. -/
def liftArrowEquiv (x y : X.Obj) :
    (X.homSpace x y).Obj ≃ ((liftUple.{w} X).homSpace (ULift.up x) (ULift.up y)).Obj where
  toFun a := objMap (liftArrow X x y) (ULift.up a)
  invFun b := (objMap (inv (liftArrow X x y)) b).down
  left_inv a := congrArg (fun φ : liftUple.{w} (X.homSpace x y) ⟶ liftUple (X.homSpace x y) =>
    (objMap φ (ULift.up a)).down) (IsIso.hom_inv_id (liftArrow X x y))
  right_inv b := congrArg (fun φ => objMap φ b) (IsIso.inv_hom_id (liftArrow X x y))

variable {X} in
/-- Every composition witness of a lifted space is the lift of one: its two sides and its composite
are the lifts of those of a small composition witness. -/
theorem exists_objMap_liftWitness {x y z : X.Obj}
    (t : ((liftUple.{w} X).compSpace (ULift.up x) (ULift.up y) (ULift.up z)).Obj) :
    ∃ s : (X.compSpace x y z).Obj,
      objMap ((liftUple.{w} X).compFirst _ _ _) t =
          liftArrowEquiv X x y (objMap (X.compFirst x y z) s) ∧
        objMap ((liftUple.{w} X).compSecond _ _ _) t =
          liftArrowEquiv X y z (objMap (X.compSecond x y z) s) ∧
        objMap ((liftUple.{w} X).compComposite _ _ _) t =
          liftArrowEquiv X x z (objMap (X.compComposite x y z) s) := by
  have : IsIso (liftWitness.{w} X x y z) := isIso_liftedHoPullbackFunctorMap _ _ (IsIso.id _)
    isIso_liftedPoint (isIso_lift_lift_whiskerRight _ _ _)
  obtain ⟨s, rfl⟩ : ∃ s : (X.compSpace x y z).Obj, objMap (liftWitness X x y z) (ULift.up s) = t :=
    ⟨(objMap (inv (liftWitness X x y z)) t).down,
      congrArg (fun φ => objMap φ t) (IsIso.inv_hom_id (liftWitness X x y z))⟩
  exact ⟨s, congrArg (fun φ => objMap φ (ULift.up s)) (liftWitness_compFirst X x y z).symm,
    congrArg (fun φ => objMap φ (ULift.up s)) (liftWitness_compSecond X x y z).symm,
    congrArg (fun φ => objMap φ (ULift.up s)) (liftWitness_compComposite X x y z).symm⟩

end Arrows

/-- Objects with equivalent lifts are equivalent. -/
theorem isEquivalentObj_of_up : ∀ {n : ℕ} {X : NUpleSimplicialSpace.{0} n} {x y : X.Obj},
    IsEquivalentObj (liftUple.{w} X) (ULift.up x) (ULift.up y) → IsEquivalentObj X x y
  | 0, X, _, _, h =>
    congrArg (SSet.π₀.lift (X := SSet.uliftFunctor.{w, 0}.obj (X.obj (op (zeroIndex 0))))
      (fun v => SSet.π₀.mk v.down) fun _ _ e => SSet.π₀.sound
      (.mk e.edge.down (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq))) h
  | n + 1, X, x, y, ⟨u, v, ⟨t, h₁, h₂, h₃⟩, ⟨t', h₁', h₂', h₃'⟩⟩ => by
    let G : ∀ a b : X.Obj,
        Quot (IsEquivalentObj ((liftUple.{w} X).homSpace (ULift.up a) (ULift.up b))) →
          Quot (IsEquivalentObj (X.homSpace a b)) := fun a b =>
      Quot.map (liftArrowEquiv X a b).symm fun _ _ h =>
        isEquivalentObj_of_up (isEquivalentObj_objMap (inv (liftArrow X a b)) h)
    have hG : ∀ {a b : X.Obj} (c : (X.homSpace a b).Obj),
        G a b (Quot.mk _ (liftArrowEquiv X a b c)) = Quot.mk _ c := fun c =>
      congrArg (Quot.mk _) ((liftArrowEquiv X _ _).symm_apply_apply c)
    have hid : ∀ a : X.Obj,
        G a a (Quot.mk _ ((liftUple.{w} X).idHom (ULift.up a))) = Quot.mk _ (X.idHom a) := fun a =>
      (congrArg (fun b => G a a (Quot.mk _ b)) (liftArrow_idHom X a)).symm.trans (hG _)
    obtain ⟨s, e₁, e₂, e₃⟩ := exists_objMap_liftWitness t
    obtain ⟨s', e₁', e₂', e₃'⟩ := exists_objMap_liftWitness t'
    rw [e₁] at h₁
    rw [e₂] at h₂
    rw [e₃] at h₃
    rw [e₁'] at h₁'
    rw [e₂'] at h₂'
    rw [e₃'] at h₃'
    exact ⟨G x y u, G y x v,
      ⟨s, by rw [← h₁, hG], by rw [← h₂, hG], by rw [← hG, h₃, hid]⟩,
      ⟨s', by rw [← h₁', hG], by rw [← h₂', hG], by rw [← hG, h₃', hid]⟩⟩

end StandardForms.AnySize
