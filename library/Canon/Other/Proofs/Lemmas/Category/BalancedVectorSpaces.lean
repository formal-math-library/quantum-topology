import Canon.Other.Proofs.Lemmas.Category.CocontinuousModule

/-!
# Balanced functors over vector spaces

Over vector spaces a balancing carries no information on bifunctors cocontinuous in each
variable: a transformation of the underlying bifunctors is balanced, so a balanced functor whose
underlying bifunctor is universal among bifunctors cocontinuous in each variable is universal
among balanced ones.
-/

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonoidalRightAction

namespace Canon

universe u u₁ u₂ u₃ u'

variable {k : Type u} [Field k]
  {M : Type u₁} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction (ModuleCat.{u} k) M]
  {N : Type u₂} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction (ModuleCat.{u} k) N]
  (hM : ∀ m : M, IsCocontinuousLinear k (MonoidalRightAction.actionLeft (ModuleCat.{u} k) m))

include hM in
/-- Over vector spaces a transformation of bifunctors cocontinuous in each variable commutes with
any balancings. -/
theorem BalancedFunctor.comm_moduleCat {L : Type u'} [Category.{u} L] [Preadditive L] [Linear k L]
    {F G : BalancedFunctor k (ModuleCat.{u} k) M N L} (hF : IsCocontinuousBilinear k F.toFunctor)
    (η : F.toFunctor ⟶ G.toFunctor) (m : M) (c : ModuleCat.{u} k) (n : N) :
    (F.balance m c n).hom ≫ (η.app m).app (c ⊙ₗ n) =
      (η.app (m ⊙ᵣ c)).app n ≫ (G.balance m c n).hom := by
  let S : ModuleCat.{u} k ⥤ L :=
    MonoidalRightAction.actionLeft (ModuleCat.{u} k) m ⋙ F.toFunctor.flip.obj n
  let T : ModuleCat.{u} k ⥤ L :=
    MonoidalLeftAction.actionRight (ModuleCat.{u} k) n ⋙ G.toFunctor.obj m
  have hS : IsCocontinuousLinear k S := by
    obtain ⟨_, _, _⟩ := hM m
    obtain ⟨_, _, _⟩ := hF.cocontinuousLinear_right n
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  let α : S ⟶ T :=
    { app := fun c ↦ (F.balance m c n).hom ≫ (η.app m).app (c ⊙ₗ n)
      naturality := fun c c' g ↦ by
        simp only [S, T, Functor.comp_map]
        exact (reassoc_of% F.balance_naturality_middle m g n) ((η.app m).app (c' ⊙ₗ n))
          |>.trans ((congrArg (_ ≫ ·) ((η.app m).naturality _)).trans (Category.assoc _ _ _).symm) }
  let β : S ⟶ T :=
    { app := fun c ↦ (η.app (m ⊙ᵣ c)).app n ≫ (G.balance m c n).hom
      naturality := fun c c' g ↦ by
        change (F.toFunctor.map (m ⊴ᵣ g)).app n ≫ (η.app (m ⊙ᵣ c')).app n ≫
            (G.balance m c' n).hom =
          ((η.app (m ⊙ᵣ c)).app n ≫ (G.balance m c n).hom) ≫ (G.toFunctor.obj m).map (g ⊵ₗ n)
        rw [Category.assoc, ← G.balance_naturality_middle m g n, ← Category.assoc,
          ← Category.assoc]
        exact congrArg (· ≫ _) (NatTrans.congr_app (η.naturality (m ⊴ᵣ g)) n) }
  suffices h : α = β from congr(($h).app c)
  refine CocontinuousModule.natTrans_ext hS ?_
  change (F.balance m (𝟙_ _) n).hom ≫ (η.app m).app _ =
    (η.app (m ⊙ᵣ 𝟙_ _)).app n ≫ (G.balance m (𝟙_ _) n).hom
  rw [← cancel_mono ((G.toFunctor.obj m).map
    (MonoidalLeftAction.actionUnitIso (C := ModuleCat.{u} k) n).hom), Category.assoc,
    Category.assoc, G.triangle, ← (η.app m).naturality, reassoc_of% F.triangle]
  exact NatTrans.congr_app (η.naturality _) n

variable {P : Type u₃} [Category.{u} P] [Preadditive P] [Linear k P] [IsLocallyPresentable.{u} P]

include hM in
/-- Over vector spaces a balanced functor is a balanced Deligne–Kelly product once composition
with the underlying bifunctor is an equivalence onto bifunctors cocontinuous in each variable. -/
theorem BalancedFunctor.isBalancedDeligneKellyProduct_moduleCat
    (B : BalancedFunctor k (ModuleCat.{u} k) M N P) (hB : IsCocontinuousBilinear k B.toFunctor)
    (h : ∀ (L : Type (max u₃ (u + 1))) [Category.{u} L] [Preadditive L] [Linear k L],
      (hB.postcomp k L).IsEquivalence) :
    B.IsBalancedDeligneKellyProduct where
  isLocallyPresentable := inferInstance
  isCocontinuousBilinear := hB
  isEquivalence L _ _ _ _ :=
    have := h L
    { faithful := ⟨fun {_ _} s t e ↦ (hB.postcomp k L).map_injective
        (ObjectProperty.hom_ext _ congr(($e).hom.toNatTrans))⟩
      full := ⟨fun {G G'} τ ↦ by
        obtain ⟨s, hs⟩ := (hB.postcomp k L).map_surjective
          (X := G) (Y := G') (ObjectProperty.homMk τ.hom.toNatTrans)
        exact ⟨s, ObjectProperty.hom_ext _ (BalancedFunctor.hom_ext congr(($hs).hom))⟩⟩
      essSurj := ⟨fun F ↦ by
        obtain ⟨G, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := hB.postcomp k L)
          ⟨F.obj.toFunctor, F.property⟩
        let F' := (BalancedFunctor.cocontinuousPostcomp hB L).obj G
        refine ⟨G, ⟨ObjectProperty.isoMk _
          { hom := ⟨e.hom.hom,
              fun m c n ↦ comm_moduleCat hM F'.property (G := F.obj) e.hom.hom m c n⟩
            inv := ⟨e.inv.hom,
                fun m c n ↦ comm_moduleCat hM F.property (G := F'.obj) e.inv.hom m c n⟩
            hom_inv_id := BalancedFunctor.hom_ext congr(($(e.hom_inv_id)).hom)
            inv_hom_id := BalancedFunctor.hom_ext congr(($(e.inv_hom_id)).hom) }⟩⟩⟩ }

end Canon
