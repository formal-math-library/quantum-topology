import Canon.CategoryTheory.Monoidal.Module.Presentable

/-!
# The relative tensor product with the regular module

For a tensor category `A` in `Pr` and a left `A`-module category `N`, the action `A ⊠ N ⟶ N`,
balanced by the associativity constraint of the action, is a relative Deligne–Kelly tensor
product: `A ⊠_A N ≃ N`. Two relative tensor products of the same modules have equivalent
underlying categories, by an equivalence that carries one universal functor to the other.

This file contains lemmas and the auxiliary constructions for them only.
-/

universe w v u

namespace CategoryTheory.Pr.RelativeUnit

open MonoidalCategory MonoidalLeftAction MonoidalRightAction

variable {k : Type w} [CommRing k] {A N E : Pr.{w, v, u} k} [MonoidalCategory A]
  [IsTensorCategory k A]

/-- A tensor category is a right module category over itself. -/
theorem isRightModuleCategory_self : IsRightModuleCategory k A A :=
  ⟨IsTensorCategory.isBilinearCocontinuous_tensor⟩

attribute [local instance] isRightModuleCategory_self

variable [MonoidalLeftAction A N] [IsLeftModuleCategory k A N]

variable (A N) in
/-- The action `A ⊠ N ⟶ N` as a balanced functor; its balancing is the associativity
constraint. -/
def actionBalanced : BalancedFunctor A A N N where
  functor := MonoidalLeftAction.curriedAction A N
  isBilinearCocontinuous := IsLeftModuleCategory.isBilinearCocontinuous_leftAction
  balancing m a n := αₗ m a n
  naturality_left f a n := by
    change (f ▷ a) ⊵ₗ n ≫ (αₗ _ a n).hom = (αₗ _ a n).hom ≫ f ⊵ₗ (a ⊙ₗ n)
    simp
  naturality_mid m a a' g n := by
    change (m ◁ g) ⊵ₗ n ≫ (αₗ m a' n).hom = (αₗ m a n).hom ≫ m ⊴ₗ g ⊵ₗ n
    simp
  naturality_right m a n n' h := by
    change (m ⊗ a) ⊴ₗ h ≫ (αₗ m a n').hom = (αₗ m a n).hom ≫ m ⊴ₗ a ⊴ₗ h
    simp [tensor_actionHomRight]
  balancing_assoc m a a' n := by
    change (αₗ m (a ⊗ a') n).hom ≫ m ⊴ₗ (αₗ a a' n).hom =
      (α_ m a a').inv ⊵ₗ n ≫ (αₗ (m ⊗ a) a' n).hom ≫ (αₗ m a (a' ⊙ₗ n)).hom
    rw [← MonoidalLeftAction.associator_actionHom,
      MonoidalLeftAction.inv_hom_actionHomLeft_assoc]
  balancing_unit m n := by
    change (αₗ m (𝟙_ A) n).hom ≫ m ⊴ₗ (λₗ n).hom = (ρ_ m).hom ⊵ₗ n
    simp

section

variable {F F' : N ⟶ E}
  (η : (precomp (actionBalanced A N).functor E).obj F ⟶
    (precomp (actionBalanced A N).functor E).obj F')

/-- The component `η_{x, n}`. -/
def component (x : A) (n : N) : F.functor.obj (x ⊙ₗ n) ⟶ F'.functor.obj (x ⊙ₗ n) :=
  (η.app x).app n

@[reassoc]
theorem component_naturality_left {x y : A} (f : x ⟶ y) (n : N) :
    F.functor.map (f ⊵ₗ n) ≫ component η y n = component η x n ≫ F'.functor.map (f ⊵ₗ n) :=
  congrArg (fun t => NatTrans.app t n) (η.naturality f)

@[reassoc]
theorem component_naturality_right (x : A) {n n' : N} (g : n ⟶ n') :
    F.functor.map (x ⊴ₗ g) ≫ component η x n' = component η x n ≫ F'.functor.map (x ⊴ₗ g) :=
  (η.app x).naturality g

/-- The transformation read off from the components at the unit of `A`. -/
def descend : F.functor ⟶ F'.functor where
  app n := F.functor.map (λₗ[A] n).inv ≫ component η (𝟙_ A) n ≫ F'.functor.map (λₗ[A] n).hom
  naturality n n' g := by
    simp only [Category.assoc]
    rw [← F.functor.map_comp_assoc, ← MonoidalLeftAction.actionUnitIso_inv_naturality,
      F.functor.map_comp_assoc, component_naturality_right_assoc, ← F'.functor.map_comp,
      ← F'.functor.map_comp, MonoidalLeftAction.actionUnitIso_hom_naturality]

/-- A balanced transformation between composites with the action comes from exactly one
transformation. -/
theorem existsUnique_descend
    (hη : IsBalancedNatTrans A η
      (fun m a n => F.functor.mapIso ((actionBalanced A N).balancing m a n))
      (fun m a n => F'.functor.mapIso ((actionBalanced A N).balancing m a n))) :
    ∃! θ : F ⟶ F', (precomp (actionBalanced A N).functor E).map θ = η := by
  refine ⟨descend η, ?_, fun θ hθ => ?_⟩
  · ext m n
    change (descend η).app (m ⊙ₗ n) = component η m n
    have hb : F.functor.map (αₗ (𝟙_ A) m n).hom ≫ component η (𝟙_ A) (m ⊙ₗ n) =
        component η (𝟙_ A ⊗ m) n ≫ F'.functor.map (αₗ (𝟙_ A) m n).hom := hη (𝟙_ A) m n
    have hi : (λₗ[A] (m ⊙ₗ n)).inv = (λ_ m).inv ⊵ₗ n ≫ (αₗ (𝟙_ A) m n).hom := by
      rw [← cancel_mono (λₗ[A] (m ⊙ₗ n)).hom, Iso.inv_hom_id, Category.assoc,
        ← MonoidalLeftAction.leftUnitor_actionHom, MonoidalLeftAction.inv_hom_actionHomLeft]
    have hh : (αₗ (𝟙_ A) m n).hom ≫ (λₗ[A] (m ⊙ₗ n)).hom = (λ_ m).hom ⊵ₗ n :=
      (leftUnitor_actionHom m n).symm
    show F.functor.map (λₗ[A] (m ⊙ₗ n)).inv ≫ component η (𝟙_ A) (m ⊙ₗ n) ≫
        F'.functor.map (λₗ[A] (m ⊙ₗ n)).hom = component η m n
    rw [hi, F.functor.map_comp_assoc, reassoc_of% hb, ← F'.functor.map_comp, hh,
      component_naturality_left_assoc, ← F'.functor.map_comp,
      MonoidalLeftAction.inv_hom_actionHomLeft,
      F'.functor.map_id, Category.comp_id]
  · have hx (n : N) : θ.app ((𝟙_ A) ⊙ₗ n) = component η (𝟙_ A) n :=
      congrArg (fun t => NatTrans.app (NatTrans.app t (𝟙_ A)) n) hθ
    refine NatTrans.ext (funext fun n => ?_)
    show θ.app n = F.functor.map (λₗ[A] n).inv ≫ component η (𝟙_ A) n ≫
      F'.functor.map (λₗ[A] n).hom
    rw [← hx, θ.naturality_assoc, ← F'.functor.map_comp, Iso.inv_hom_id, F'.functor.map_id,
      Category.comp_id]

end

section

variable (G : BalancedFunctor A A N E)

/-- The 1-morphism `n ↦ G (𝟙, n)`. -/
def lift : N ⟶ E where
  functor := G.functor.obj (𝟙_ A)
  additive := (G.isBilinearCocontinuous.1 (𝟙_ A)).fst
  linear := (G.isBilinearCocontinuous.1 (𝟙_ A)).snd.1
  preservesColimits := (G.isBilinearCocontinuous.1 (𝟙_ A)).snd.2

/-- The isomorphism `G (𝟙, m ⊙ₗ n) ≅ G (m, n)`. -/
def liftApp (m : A) (n : N) :
    (G.functor.obj (𝟙_ A)).obj (m ⊙ₗ n) ≅ (G.functor.obj m).obj n :=
  (G.balancing (𝟙_ A) m n).symm ≪≫ (G.functor.mapIso (λ_ m)).app n

/-- `liftApp` as a natural isomorphism. -/
def liftIso : (precomp (actionBalanced A N).functor E).obj (lift G) ≅ G.functor :=
  NatIso.ofComponents
    (fun m => NatIso.ofComponents (fun n => liftApp G m n) fun {n n'} g => by
      change (G.functor.obj (𝟙_ A)).map (m ⊴ₗ g) ≫ (G.balancing (𝟙_ A) m n').inv ≫
          (G.functor.map (λ_ m).hom).app n' =
        ((G.balancing (𝟙_ A) m n).inv ≫ (G.functor.map (λ_ m).hom).app n) ≫
          (G.functor.obj m).map g
      have h : (G.functor.obj (𝟙_ A ⊗ m)).map g ≫ (G.balancing (𝟙_ A) m n').hom =
          (G.balancing (𝟙_ A) m n).hom ≫ (G.functor.obj (𝟙_ A)).map (m ⊴ₗ g) :=
        G.naturality_right (𝟙_ A) m g
      rw [Category.assoc, ← NatTrans.naturality, ← cancel_epi (G.balancing (𝟙_ A) m n).hom,
        ← reassoc_of% h, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc])
    fun {m m'} f => by
      ext n
      change (G.functor.obj (𝟙_ A)).map (f ⊵ₗ n) ≫ (G.balancing (𝟙_ A) m' n).inv ≫
          (G.functor.map (λ_ m').hom).app n =
        ((G.balancing (𝟙_ A) m n).inv ≫ (G.functor.map (λ_ m).hom).app n) ≫
          (G.functor.map f).app n
      have h : (G.functor.map (𝟙_ A ◁ f)).app n ≫ (G.balancing (𝟙_ A) m' n).hom =
          (G.balancing (𝟙_ A) m n).hom ≫ (G.functor.obj (𝟙_ A)).map (f ⊵ₗ n) :=
        G.naturality_mid (𝟙_ A) f n
      rw [Category.assoc, ← cancel_epi (G.balancing (𝟙_ A) m n).hom, ← reassoc_of% h,
        Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, ← NatTrans.comp_app, ← NatTrans.comp_app,
        ← G.functor.map_comp, ← G.functor.map_comp, leftUnitor_naturality]

theorem liftApp_balanced (m a : A) (n : N) :
    (G.functor.obj (𝟙_ A)).map (αₗ m a n).hom ≫ (liftApp G m (a ⊙ₗ n)).hom =
      (liftApp G (m ⊗ a) n).hom ≫ (G.balancing m a n).hom := by
  simp only [liftApp, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Functor.mapIso_hom,
    Category.assoc]
  rw [← cancel_epi (G.balancing (𝟙_ A) (m ⊗ a) n).hom, Iso.hom_inv_id_assoc]
  have h₁ : (G.balancing (𝟙_ A) (m ⊗ a) n).hom ≫ (G.functor.obj (𝟙_ A)).map (αₗ m a n).hom =
      (G.functor.map (α_ (𝟙_ A) m a).inv).app n ≫ (G.balancing (𝟙_ A ⊗ m) a n).hom ≫
        (G.balancing (𝟙_ A) m (a ⊙ₗ n)).hom := G.balancing_assoc (𝟙_ A) m a n
  have h₂ : (G.functor.map ((λ_ m).hom ▷ a)).app n ≫ (G.balancing m a n).hom =
      (G.balancing (𝟙_ A ⊗ m) a n).hom ≫ (G.functor.map (λ_ m).hom).app (a ⊙ₗ n) :=
    G.naturality_left (λ_ m).hom a n
  rw [reassoc_of% h₁, Iso.hom_inv_id_assoc, ← h₂, ← NatTrans.comp_app_assoc,
    ← G.functor.map_comp, ← leftUnitor_tensor_hom]

/-- `liftIso` is balanced. -/
theorem isBalancedNatTrans_liftIso :
    IsBalancedNatTrans A (liftIso G).hom
      (fun m a n => (lift G).functor.mapIso ((actionBalanced A N).balancing m a n))
      G.balancing :=
  fun m a n => liftApp_balanced G m a n

end

variable (A N) in
/-- **`A ⊠_A N ≃ N`**: the action is a relative Deligne–Kelly tensor product of the regular
right module and `N`. -/
def regularTensor : RelativeDeligneKellyTensor A A N where
  pt := N
  ι := actionBalanced A N
  existsUnique_hom _ _ _ η hη := existsUnique_descend η hη
  exists_iso _ G := ⟨lift G, liftIso G, isBalancedNatTrans_liftIso G⟩

section Uniqueness

variable {M : Pr.{w, v, u} k} [MonoidalRightAction A M] [IsRightModuleCategory k A M]

omit [IsTensorCategory k A] in
theorem isBalancedNatTrans_inv {P Q : M ⥤ N ⥤ E} (e : P ≅ Q)
    {β : ∀ (m : M) (a : A) (n : N), (P.obj (m ⊙ᵣ a)).obj n ≅ (P.obj m).obj (a ⊙ₗ n)}
    {β' : ∀ (m : M) (a : A) (n : N), (Q.obj (m ⊙ᵣ a)).obj n ≅ (Q.obj m).obj (a ⊙ₗ n)}
    (h : IsBalancedNatTrans A e.hom β β') : IsBalancedNatTrans A e.inv β' β := fun m a n => by
  rw [← cancel_epi ((e.hom.app (m ⊙ᵣ a)).app n), ← reassoc_of% h m a n]
  simp [← NatTrans.comp_app, ← NatTrans.comp_app_assoc]

/-- A balanced functor that two 1-morphisms out of a relative tensor product both extend
determines an isomorphism between them. -/
theorem nonempty_iso_of_extends (T : RelativeDeligneKellyTensor A M N)
    {P : M ⥤ N ⥤ E}
    {β : ∀ (m : M) (a : A) (n : N), (P.obj (m ⊙ᵣ a)).obj n ≅ (P.obj m).obj (a ⊙ₗ n)}
    {F F' : T.pt ⟶ E} (e : (precomp T.ι.functor E).obj F ≅ P)
    (e' : (precomp T.ι.functor E).obj F' ≅ P)
    (he : IsBalancedNatTrans A e.hom (fun m a n => F.functor.mapIso (T.ι.balancing m a n)) β)
    (he' : IsBalancedNatTrans A e'.hom (fun m a n => F'.functor.mapIso (T.ι.balancing m a n)) β) :
    Nonempty (F ≅ F') := by
  have comp {P Q R : M ⥤ N ⥤ E} {η : P ⟶ Q} {θ : Q ⟶ R} {β₁ β₂ β₃}
      (h : IsBalancedNatTrans A η β₁ β₂) (h' : IsBalancedNatTrans A θ β₂ β₃) :
      IsBalancedNatTrans A (η ≫ θ) β₁ β₃ := fun m a n => by
    rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
      ← Category.assoc, h m a n, Category.assoc, h' m a n, Category.assoc]
  have h₁ := comp he (isBalancedNatTrans_inv e' he')
  have h₂ := comp he' (isBalancedNatTrans_inv e he)
  obtain ⟨θ, hθ, -⟩ := T.existsUnique_hom E F F' _ h₁
  obtain ⟨θ', hθ', -⟩ := T.existsUnique_hom E F' F _ h₂
  refine ⟨⟨θ, θ', ?_, ?_⟩⟩
  · refine (T.existsUnique_hom E F F (𝟙 _) fun m a n => ?_).unique ?_
      ((precomp T.ι.functor E).map_id F)
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · rw [Functor.map_comp, hθ, hθ']
      simp
  · refine (T.existsUnique_hom E F' F' (𝟙 _) fun m a n => ?_).unique ?_
      ((precomp T.ι.functor E).map_id F')
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · rw [Functor.map_comp, hθ, hθ']
      simp

/-- Two relative tensor products of the same modules are equivalent, compatibly with their
universal functors. -/
theorem exists_equivalence (T T' : RelativeDeligneKellyTensor A M N) :
    ∃ (F : T.pt ⟶ T'.pt) (G : T'.pt ⟶ T.pt),
      Nonempty ((precomp T.ι.functor T'.pt).obj F ≅ T'.ι.functor) ∧
      Nonempty (F ≫ G ≅ 𝟙 T.pt) ∧ Nonempty (G ≫ F ≅ 𝟙 T'.pt) := by
  obtain ⟨F, e, he⟩ := T.exists_iso _ T'.ι
  obtain ⟨G, f, hf⟩ := T'.exists_iso _ T.ι
  have key : ∀ (S S' : RelativeDeligneKellyTensor A M N) (F : S.pt ⟶ S'.pt) (G : S'.pt ⟶ S.pt)
      (e : (precomp S.ι.functor S'.pt).obj F ≅ S'.ι.functor)
      (f : (precomp S'.ι.functor S.pt).obj G ≅ S.ι.functor),
      IsBalancedNatTrans A e.hom (fun m a n => F.functor.mapIso (S.ι.balancing m a n))
          S'.ι.balancing →
        IsBalancedNatTrans A f.hom (fun m a n => G.functor.mapIso (S'.ι.balancing m a n))
          S.ι.balancing →
        Nonempty (F ≫ G ≅ 𝟙 S.pt) := by
    intro S S' F G e f he hf
    refine nonempty_iso_of_extends S (β := S.ι.balancing)
      ((NatIso.ofComponents (fun m => NatIso.ofComponents
            (fun n => G.functor.mapIso ((e.app m).app n)) fun {n n'} g => ?_) fun {m m'} g => ?_ :
          (precomp S.ι.functor S.pt).obj (F ≫ G) ≅ (precomp S'.ι.functor S.pt).obj G) ≪≫ f)
      (Iso.refl _) (fun m a n => ?_) (fun m a n => ?_)
    · exact (G.functor.map_comp _ _).symm.trans
        ((congrArg G.functor.map ((e.hom.app m).naturality g)).trans (G.functor.map_comp _ _))
    · ext n
      exact (G.functor.map_comp _ _).symm.trans
        ((congrArg G.functor.map (congrArg (fun t => NatTrans.app t n) (e.hom.naturality g))).trans
          (G.functor.map_comp _ _))
    · change G.functor.map (F.functor.map (S.ι.balancing m a n).hom) ≫
          G.functor.map ((e.hom.app m).app (a ⊙ₗ n)) ≫ (f.hom.app m).app (a ⊙ₗ n) =
        (G.functor.map ((e.hom.app (m ⊙ᵣ a)).app n) ≫ (f.hom.app (m ⊙ᵣ a)).app n) ≫
          (S.ι.balancing m a n).hom
      have h₁ : G.functor.map (F.functor.map (S.ι.balancing m a n).hom) ≫
          G.functor.map ((e.hom.app m).app (a ⊙ₗ n)) =
          G.functor.map ((e.hom.app (m ⊙ᵣ a)).app n) ≫
            G.functor.map (S'.ι.balancing m a n).hom :=
        (G.functor.map_comp _ _).symm.trans
          ((congrArg G.functor.map (he m a n)).trans (G.functor.map_comp _ _))
      have h₂ : G.functor.map (S'.ι.balancing m a n).hom ≫ (f.hom.app m).app (a ⊙ₗ n) =
          (f.hom.app (m ⊙ᵣ a)).app n ≫ (S.ι.balancing m a n).hom := hf m a n
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  exact ⟨F, G, ⟨e⟩, key T T' F G e f he hf, key T' T G F f e hf he⟩

end Uniqueness

end CategoryTheory.Pr.RelativeUnit
