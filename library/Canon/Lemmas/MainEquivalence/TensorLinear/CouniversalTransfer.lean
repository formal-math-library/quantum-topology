import Canon.Lemmas.MainEquivalence.TensorLinear.CouniversalArrows

/-!
# Couniversal arrows in equivalent squares of functors

## Main results

* `SatakeTheory.CoarseFunctor.isIso_of_bijective_image`: images under an equivalence of objects that
  detect isomorphisms detect them.
* `SatakeTheory.CoarseFunctor.KeepsCouniversal.of_isEquivalence`: squares of functors that
  equivalences carry into each other keep couniversal arrows together.
-/

open CategoryTheory

namespace SatakeTheory.CoarseFunctor

/-- **Images under an equivalence** of objects that detect isomorphisms detect them. -/
theorem isIso_of_bijective_image {C D : Type*} [Category* C] [Category* D] (U : C ⥤ D)
    [U.IsEquivalence] {ι : Type*} {S : ι → C}
    (hS : ∀ {M N : C} (f : M ⟶ N), (∀ i, Function.Bijective fun g : S i ⟶ M => g ≫ f) → IsIso f)
    {S' : ι → D} (e : ∀ i, Nonempty (U.obj (S i) ≅ S' i)) {M N : D} (f : M ⟶ N)
    (hf : ∀ i, Function.Bijective fun g : S' i ⟶ M => g ≫ f) : IsIso f := by
  let adj := U.asEquivalence.toAdjunction
  have : IsIso (U.inv.map f) := hS _ fun i => by
    obtain ⟨e⟩ := e i
    refine (Function.Bijective.of_comp_iff _
      (e.homFromEquiv.symm.trans (adj.homEquiv (S i) M)).bijective).1 ?_
    refine (congrArg Function.Bijective (funext fun g => ?_)).mp
      ((e.homFromEquiv.symm.trans (adj.homEquiv (S i) N)).bijective.comp (hf i))
    exact (congrArg (adj.homEquiv (S i) N) (Category.assoc e.hom g f).symm).trans
      (adj.homEquiv_naturality_right (e.hom ≫ g) f)
  exact isIso_of_reflects_iso f U.inv

variable {B C D E B' C' D' E' : Type*} [Category* B] [Category* C] [Category* D] [Category* E]
  [Category* B'] [Category* C'] [Category* D'] [Category* E'] {p : B ⥤ C} {A : C ⥤ E} {b : B ⥤ D}
  {G : D ⥤ E} {p' : B' ⥤ C'} {A' : C' ⥤ E'} {b' : B' ⥤ D'} {G' : D' ⥤ E'} (UB : B ⥤ B')
  (UC : C ⥤ C') (UD : D ⥤ D') (UE : E ⥤ E') [UB.IsEquivalence] [UC.Full] [UC.Faithful] [UD.Full]
  [UD.Faithful] [UE.Full] [UE.Faithful]

/-- **Equivalent squares of functors** keep couniversal arrows together. -/
theorem KeepsCouniversal.of_isEquivalence (h : KeepsCouniversal p' A' b' G')
    (ep : p ⋙ UC ≅ UB ⋙ p') (eA : A ⋙ UE ≅ UC ⋙ A') (eb : b ⋙ UD ≅ UB ⋙ b')
    (eG : G ⋙ UE ≅ UD ⋙ G') : KeepsCouniversal p A b G := by
  intro α R Y κ hκ N
  -- the isomorphism in the other square
  let β : UB ⋙ p' ⋙ A' ≅ UB ⋙ b' ⋙ G' :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight ep.symm A' ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft p eA.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight α UE ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft b eG ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight eb G' ≪≫ Functor.associator _ _ _
  let α' : p' ⋙ A' ≅ b' ⋙ G' := ((Functor.whiskeringLeft _ _ E').obj UB).preimageIso β
  have hα : α'.hom.app (UB.obj R) = A'.map (ep.inv.app R) ≫ eA.inv.app (p.obj R) ≫
      UE.map (α.hom.app R) ≫ eG.hom.app (b.obj R) ≫ G'.map (eb.hom.app R) :=
    (congrArg (fun f => NatTrans.app f R)
      (((Functor.whiskeringLeft _ _ E').obj UB).map_preimage β.hom)).trans (by simp [β])
  have hκ' (M) : Function.Bijective
      fun g : M ⟶ UB.obj R => b'.map g ≫ eb.inv.app R ≫ UD.map κ := by
    let i := UB.objObjPreimageIso M
    refine (Function.Bijective.of_comp_iff _ ((i.homFromEquiv (Z := UB.obj R)).bijective.comp
      ((Functor.FullyFaithful.ofFullyFaithful UB).map_bijective _ R))).1 ?_
    refine (congrArg Function.Bijective (funext fun g => ?_)).mp
      (((b'.mapIso i).homFromEquiv (Z := UD.obj Y)).bijective.comp
        (((eb.app _).homFromEquiv (Z := UD.obj Y)).bijective.comp
          (((Functor.FullyFaithful.ofFullyFaithful UD).map_bijective _ Y).comp (hκ _))))
    have h₃ := eb.inv.naturality g
    dsimp at h₃
    simp [Iso.homFromEquiv, reassoc_of% h₃]
  have key := h α' (eb.inv.app R ≫ UD.map κ) hκ' (UC.obj N)
  have h₂ (f : N ⟶ p.obj R) : A'.map (UC.map f ≫ ep.hom.app R) ≫ α'.hom.app (UB.obj R) ≫
      G'.map (eb.inv.app R ≫ UD.map κ) =
        eA.inv.app N ≫ UE.map (A.map f ≫ α.hom.app R ≫ G.map κ) ≫ eG.hom.app Y := by
    rw [hα]
    have h₁ := eA.inv.naturality f
    have h₂ := eG.hom.naturality κ
    dsimp at h₁ h₂
    simp [h₂, reassoc_of% h₁]
  have h₃ := (key.comp ((ep.app R).homToEquiv (Z := UC.obj N)).bijective).comp
    ((Functor.FullyFaithful.ofFullyFaithful UC).map_bijective N (p.obj R))
  have h₄ := (((eA.app N).homFromEquiv (Z := G'.obj (UD.obj Y))).bijective.comp
    ((eG.app Y).homToEquiv (Z := UE.obj (A.obj N))).bijective).comp
      ((Functor.FullyFaithful.ofFullyFaithful UE).map_bijective (A.obj N) (G.obj Y))
  refine (Function.Bijective.of_comp_iff' h₄ _).1 ?_
  refine (congrArg Function.Bijective (funext fun f => ?_)).mp h₃
  refine Eq.trans (h₂ f) ?_
  simp [Iso.homFromEquiv]

end SatakeTheory.CoarseFunctor
