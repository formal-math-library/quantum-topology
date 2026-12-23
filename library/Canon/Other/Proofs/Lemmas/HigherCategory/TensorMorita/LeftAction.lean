import Canon.Other.Proofs.HigherCategory.TensorMorita.RelativeTensor

/-!
# The left action as a universal balanced functor

For a category `N` with a left action of `C`, right exact linear in each variable, the action
`C × N ⥤ N` exhibits `N` as a relative tensor product of the regular module category `C` and `N`
over `C`.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v₁ v₂ v u₁ u₂ u

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {N : Type u₂} [Category.{v₂} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  (h₁ : ∀ c : C, IsRightExactLinear k (MonoidalLeftAction.actionLeft N c))
  (h₂ : ∀ n : N, IsRightExactLinear k (MonoidalLeftAction.actionRight C n))

/-- The left action of `C` on `N`, as a balanced functor out of `C` and `N`. -/
def leftActionBalanced : BalancedFunctor k C C N N where
  toFunctor := MonoidalLeftAction.curriedAction C N
  rightExactLinear_left c := h₁ c
  rightExactLinear_right n := h₂ n
  balance c d n := αₗ c d n
  balance_naturality_left f d n := by
    change (f ▷ d) ⊵ₗ n ≫ (αₗ _ d n).hom = (αₗ _ d n).hom ≫ f ⊵ₗ (d ⊙ₗ n)
    simp
  balance_naturality_middle c d d' g n := by
    change (c ◁ g) ⊵ₗ n ≫ (αₗ c d' n).hom = (αₗ c d n).hom ≫ c ⊴ₗ (g ⊵ₗ n)
    simp
  balance_naturality_right c d n n' h := by
    change (c ⊗ d) ⊴ₗ h ≫ (αₗ c d n').hom = (αₗ c d n).hom ≫ c ⊴ₗ (d ⊴ₗ h)
    simp
  pentagon c d d' n := by
    change (αₗ c (d ⊗ d') n).hom ≫ c ⊴ₗ (αₗ d d' n).hom =
      (α_ c d d').inv ⊵ₗ n ≫ (αₗ (c ⊗ d) d' n).hom ≫ (αₗ c d (d' ⊙ₗ n)).hom
    rw [← associator_actionHom, ← Category.assoc, MonoidalLeftAction.inv_hom_actionHomLeft,
        Category.id_comp]
  triangle c n := by
    change (αₗ c (𝟙_ C) n).hom ≫ c ⊴ₗ (MonoidalLeftAction.actionUnitIso (C := C) n).hom
        = (ρ_ c).hom ⊵ₗ n
    simp

namespace leftActionBalanced

variable {h₁ h₂} {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

theorem postcomp_faithful : ((leftActionBalanced h₁ h₂).postcomp L).Faithful where
  map_injective {G H} η θ h := by
    ext n
    have h' := congrArg (fun t ↦ (t.toNatTrans.app (𝟙_ C)).app n) h
    change η.hom.app (𝟙_ C ⊙ₗ n) = θ.hom.app (𝟙_ C ⊙ₗ n) at h'
    rw [← cancel_epi (G.obj.map (MonoidalLeftAction.actionUnitIso (C := C) n).hom),
        η.hom.naturality, θ.hom.naturality, h']

theorem postcomp_full : ((leftActionBalanced h₁ h₂).postcomp L).Full where
  map_surjective {G H} τ := by
    let t (c : C) (n : N) : G.obj.obj (c ⊙ₗ n) ⟶ H.obj.obj (c ⊙ₗ n) := (τ.toNatTrans.app c).app n
    have natN : ∀ (c : C) {n n' : N} (g : n ⟶ n'),
        G.obj.map (c ⊴ₗ g) ≫ t c n' = t c n ≫ H.obj.map (c ⊴ₗ g) :=
      fun c _ _ g ↦ (τ.toNatTrans.app c).naturality g
    have natC : ∀ {c c' : C} (f : c ⟶ c') (n : N),
        G.obj.map (f ⊵ₗ n) ≫ t c' n = t c n ≫ H.obj.map (f ⊵ₗ n) :=
      fun f n ↦ NatTrans.congr_app (τ.toNatTrans.naturality f) n
    have comm : ∀ c d n, G.obj.map (αₗ c d n).hom ≫ t c (d ⊙ₗ n) =
        t (c ⊗ d) n ≫ H.obj.map (αₗ c d n).hom := fun c d n ↦ τ.comm c d n
    refine ⟨ObjectProperty.homMk
      { app := fun n ↦ G.obj.map (MonoidalLeftAction.actionUnitIso (C := C) n).inv ≫ t (𝟙_ C) n ≫
          H.obj.map (MonoidalLeftAction.actionUnitIso (C := C) n).hom
        naturality := fun n n' g ↦ ?_ }, ?_⟩
    · rw [← Functor.map_comp_assoc, ← MonoidalLeftAction.actionUnitIso_inv_naturality,
        Functor.map_comp_assoc, reassoc_of% natN, ← Functor.map_comp,
        ← MonoidalLeftAction.actionUnitIso_hom_naturality]
      simp
    · ext c n
      change G.obj.map (MonoidalLeftAction.actionUnitIso (C := C) (c ⊙ₗ n)).inv ≫ t (𝟙_ C)
          (c ⊙ₗ n) ≫ H.obj.map (MonoidalLeftAction.actionUnitIso (C := C) (c ⊙ₗ n)).hom = t c n
      rw [← cancel_epi (G.obj.map (MonoidalLeftAction.actionUnitIso (C := C) (c ⊙ₗ n)).hom),
          ← Functor.map_comp_assoc, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.id_comp,
        ← cancel_epi (G.obj.map (αₗ (𝟙_ C) c n).hom), reassoc_of% (comm (𝟙_ C) c n),
        ← Functor.map_comp, ← Functor.map_comp_assoc, ← MonoidalLeftAction.leftUnitor_actionHom]
      exact (natC (λ_ c).hom n).symm

/-- The functor `N ⥤ L` obtained from a balanced functor by fixing the unit of `C`. -/
def factor (F : BalancedFunctor k C C N L) : RightExactLinearFunctor k N L :=
  ⟨F.toFunctor.obj (𝟙_ C), F.rightExactLinear_left _⟩

/-- The comparison between a balanced functor and its factorisation through the left action. -/
def factorIso (F : BalancedFunctor k C C N L) (c : C) (n : N) :
    (F.toFunctor.obj (𝟙_ C)).obj (c ⊙ₗ n) ≅ (F.toFunctor.obj c).obj n :=
  (F.balance (𝟙_ C) c n).symm ≪≫ (F.toFunctor.mapIso (λ_ c)).app n

theorem postcomp_essSurj : ((leftActionBalanced h₁ h₂).postcomp L).EssSurj where
  mem_essImage F := by
    let e : (MonoidalLeftAction.curriedAction C N) ⋙
        (Functor.whiskeringRight N N L).obj (F.toFunctor.obj (𝟙_ C)) ≅ F.toFunctor :=
      NatIso.ofComponents
        (fun c ↦ NatIso.ofComponents (fun n ↦ factorIso F c n) fun {n n'} g ↦ by
          change (F.toFunctor.obj (𝟙_ C)).map (c ⊴ₗ g) ≫
              (F.balance (𝟙_ C) c n').inv ≫ (F.toFunctor.map (λ_ c).hom).app n' =
            ((F.balance (𝟙_ C) c n).inv ≫ (F.toFunctor.map (λ_ c).hom).app n) ≫
              (F.toFunctor.obj c).map g
          rw [Category.assoc, ← NatTrans.naturality, Iso.eq_inv_comp,
            ← reassoc_of% (F.balance_naturality_right (𝟙_ C) c g), Iso.hom_inv_id_assoc]
          rfl)
        fun {c c'} f ↦ by
          ext n
          change (F.toFunctor.obj (𝟙_ C)).map (f ⊵ₗ n) ≫
              (F.balance (𝟙_ C) c' n).inv ≫ (F.toFunctor.map (λ_ c').hom).app n =
            ((F.balance (𝟙_ C) c n).inv ≫ (F.toFunctor.map (λ_ c).hom).app n) ≫
              (F.toFunctor.map f).app n
          rw [Category.assoc, Iso.eq_inv_comp,
            ← reassoc_of% (F.balance_naturality_middle (𝟙_ C) f n), Iso.hom_inv_id_assoc,
            ← NatTrans.comp_app, ← Functor.map_comp, ← NatTrans.comp_app, ← Functor.map_comp]
          exact congrArg (fun q ↦ (F.toFunctor.map q).app n) (leftUnitor_naturality f)
    have he : ∀ c d n, (F.toFunctor.obj (𝟙_ C)).map (αₗ c d n).hom ≫ (factorIso F c (d ⊙ₗ n)).hom =
        (factorIso F (c ⊗ d) n).hom ≫ (F.balance c d n).hom := fun c d n ↦ ?_
    · refine ⟨factor F, ⟨⟨⟨e.hom, he⟩, ⟨e.inv, fun c d n ↦ ?_⟩, ?_, ?_⟩⟩⟩
      · change (F.balance c d n).hom ≫ (factorIso F c (d ⊙ₗ n)).inv =
          (factorIso F (c ⊗ d) n).inv ≫ (F.toFunctor.obj (𝟙_ C)).map (αₗ c d n).hom
        rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
        exact (he c d n).symm
      · ext c n
        exact (factorIso F c n).hom_inv_id
      · ext c n
        exact (factorIso F c n).inv_hom_id
    change (F.toFunctor.obj (𝟙_ C)).map (αₗ c d n).hom ≫
        (F.balance (𝟙_ C) c (d ⊙ₗ n)).inv ≫ (F.toFunctor.map (λ_ c).hom).app (d ⊙ₗ n) =
      ((F.balance (𝟙_ C) (c ⊗ d) n).inv ≫ (F.toFunctor.map (λ_ (c ⊗ d)).hom).app n) ≫
        (F.balance c d n).hom
    have p := F.pentagon (𝟙_ C) c d n
    change (F.balance (𝟙_ C) (c ⊗ d) n).hom ≫ (F.toFunctor.obj (𝟙_ C)).map (αₗ c d n).hom =
      (F.toFunctor.map (α_ (𝟙_ C) c d).inv).app n ≫ (F.balance (𝟙_ C ⊗ c) d n).hom ≫
        (F.balance (𝟙_ C) c (d ⊙ₗ n)).hom at p
    have q := F.balance_naturality_left (λ_ c).hom d n
    change (F.toFunctor.map ((λ_ c).hom ▷ d)).app n ≫ (F.balance c d n).hom =
      (F.balance (𝟙_ C ⊗ c) d n).hom ≫ (F.toFunctor.map (λ_ c).hom).app (d ⊙ₗ n) at q
    rw [Category.assoc, Iso.eq_inv_comp, reassoc_of% p, Iso.hom_inv_id_assoc, ← q,
      ← NatTrans.comp_app_assoc, ← Functor.map_comp]
    exact congrArg (fun q ↦ (F.toFunctor.map q).app n ≫ (F.balance c d n).hom) (by simp)

end leftActionBalanced

/-- The left action exhibits `N` as a relative tensor product of `C` and `N` over `C`. -/
theorem isRelativeTensor_leftActionBalanced {N : Type u₂} [Category.{v₂} N] [Abelian N]
    [Linear k N] [MonoidalLeftAction C N]
    (h₁ : ∀ c : C, IsRightExactLinear k (MonoidalLeftAction.actionLeft N c))
    (h₂ : ∀ n : N, IsRightExactLinear k (MonoidalLeftAction.actionRight C n)) :
    (leftActionBalanced h₁ h₂).IsRelativeTensor := fun _ ↦
  { faithful := leftActionBalanced.postcomp_faithful
    full := leftActionBalanced.postcomp_full
    essSurj := leftActionBalanced.postcomp_essSurj }

end Canon
