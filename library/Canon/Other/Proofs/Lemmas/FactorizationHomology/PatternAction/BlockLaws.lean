import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternAction.ListAppend
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.JumpBlock
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.ListRenumber

/-!
# Renumbering, splitting and forgetting beside a last label

Appending a last label to the free modules on lists of discs commutes with renumbering the discs,
with splitting the first one and with leaving it out, the appended index keeping its place in the
lists.

## Main results

* `Canon.ListedMove.appendObjIso_relabel`, `Canon.ListedMove.appendObjIso_merge`,
  `Canon.ListedMove.appendObjIso_addUnit`
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {r : ℕ}

/-- A square of rebracketings after a further factor, up to equal objects. -/
theorem whiskerLeft_append_square {x x' T R R' S S' G U z : A} (hx : x = x') {m : R' ⟶ S}
    {w : S' ⟶ G ⊗ z} {w₀ : R ⟶ U ⊗ z} {m₀ : U ⟶ G} {hR : R = R'} {hS : S = S'}
    (h : eqToHom hR ≫ m ≫ eqToHom hS ≫ w = w₀ ≫ m₀ ▷ z) (hT : x ⊗ R = T)
    (hT' : T = x' ⊗ R') :
    eqToHom (hT.trans hT') ≫ x' ◁ m ≫ eqToHom (show x' ⊗ S = x ⊗ S' by rw [hx, hS]) ≫
        (x ◁ w ≫ (α_ x G z).inv) =
      (x ◁ w₀ ≫ (α_ x U z).inv) ≫ (x ◁ m₀) ▷ z := by
  subst hx hR hS hT
  simp only [eqToHom_refl, Category.id_comp] at h ⊢
  rw [← whiskerLeft_comp_assoc, h, whiskerLeft_comp_assoc, Category.assoc,
    associator_inv_naturality_middle]

namespace DiscTuple

/-- The split first disc beside a last one. -/
theorem mergeListIso_appendZero (a b c : A) (T : Fin r → A) : ∀ (L : List (Fin (r + 1)))
    (hs : tensorList (Fin.cons a (Fin.cons b (Fin.cons c T)))
        (appendZero (L.flatMap (mergeBlocks r)))
      = tensorList (Fin.cons b (Fin.cons c (Fin.cons a T)))
        (((appendZero L).map (swapFirst r)).flatMap (mergeBlocks (r + 1))))
    (ht : tensorList ((merge A (r + 1)).obj (Fin.cons b (Fin.cons c (Fin.cons a T))))
      ((appendZero L).map (swapFirst r)) =
      tensorList (Fin.cons a ((merge A r).obj (Fin.cons b (Fin.cons c T)))) (appendZero L)),
    eqToHom hs ≫
        (mergeListIso A ((appendZero L).map (swapFirst r))).hom.app
          (Fin.cons b (Fin.cons c (Fin.cons a T))) ≫
        eqToHom ht ≫
        (tensorListAppendZeroIso (Fin.cons a ((merge A r).obj (Fin.cons b (Fin.cons c T)))) L).hom =
      (tensorListAppendZeroIso (Fin.cons a (Fin.cons b (Fin.cons c T)))
          (L.flatMap (mergeBlocks r))).hom ≫
        (mergeListIso A L).hom.app (Fin.cons b (Fin.cons c T)) ▷ a
  | [], hs, ht => by
    have key {x : A} (g : x ⊗ 𝟙_ A ⟶ x ⊗ 𝟙_ A) (hg : g = x ◁ (𝟙 (𝟙_ A) ≫ 𝟙 (𝟙_ A))) :
        eqToHom rfl ≫ g ≫ eqToHom rfl ≫ ((ρ_ x).hom ≫ (λ_ x).inv) =
          ((ρ_ x).hom ≫ (λ_ x).inv) ≫ (𝟙 (𝟙_ A) ≫ 𝟙 (𝟙_ A)) ▷ x := by
      subst hg
      simp
    exact key _ (mergeListIso_succ_cons 0 [] _)
  | j :: L, hs, ht => by
    have hR : ∀ L : List (Fin (r + 1)),
        tensorList (Fin.cons a (Fin.cons b (Fin.cons c T))) (appendZero (L.flatMap (mergeBlocks r)))
          = tensorList (Fin.cons b (Fin.cons c (Fin.cons a T)))
            (((appendZero L).map (swapFirst r)).flatMap (mergeBlocks (r + 1))) := fun L => by
      induction L with
      | nil => rfl
      | cons j L ih =>
        induction j using Fin.cases with
        | zero => exact congrArg (fun t => b ⊗ c ⊗ t) ih
        | succ i => exact congrArg (T i ⊗ ·) ih
    have hS : ∀ L : List (Fin (r + 1)),
        tensorList ((merge A (r + 1)).obj (Fin.cons b (Fin.cons c (Fin.cons a T))))
            ((appendZero L).map (swapFirst r)) =
          tensorList (Fin.cons a ((merge A r).obj (Fin.cons b (Fin.cons c T)))) (appendZero L) :=
      fun L => by
        induction L with
        | nil => rfl
        | cons j L ih =>
          induction j using Fin.cases with
          | zero => exact congrArg ((b ⊗ c) ⊗ ·) ih
          | succ i => exact congrArg (T i ⊗ ·) ih
    have ih := mergeListIso_appendZero a b c T L (hR L) (hS L)
    induction j using Fin.cases with
    | zero =>
      have key {R R' S S' G U : A} {m : R' ⟶ S} {w : S' ⟶ G ⊗ a} {w₀ : R ⟶ U ⊗ a} {m₀ : U ⟶ G}
          {eR : R = R'} {eS : S = S'} (h : eqToHom eR ≫ m ≫ eqToHom eS ≫ w = w₀ ≫ m₀ ▷ a) :
          eqToHom (congrArg (fun t => b ⊗ c ⊗ t) eR) ≫
              ((α_ b c R').inv ≫ (b ⊗ c) ◁ m) ≫ eqToHom (congrArg ((b ⊗ c) ⊗ ·) eS) ≫
              ((b ⊗ c) ◁ w ≫ (α_ (b ⊗ c) G a).inv) =
            (b ◁ (c ◁ w₀ ≫ (α_ c U a).inv) ≫ (α_ b (c ⊗ U) a).inv) ≫
              ((α_ b c U).inv ≫ (b ⊗ c) ◁ m₀) ▷ a := by
        subst eR eS
        simp only [eqToHom_refl, Category.id_comp] at h ⊢
        calc
          _ = (α_ b c R).inv ≫ (b ⊗ c) ◁ (m ≫ w) ≫ (α_ (b ⊗ c) G a).inv := by simp
          _ = _ := by rw [h]; monoidal
      refine (congrArg (fun t => eqToHom hs ≫ t ≫ eqToHom ht ≫ _)
          (mergeListIso_zero_cons _ _)).trans
        ((key ih).trans (congrArg (fun t => _ ≫ t ▷ a) (mergeListIso_zero_cons _ _).symm))
    | succ i =>
      refine (congrArg (fun t => eqToHom hs ≫ t ≫ eqToHom ht ≫ _)
        (mergeListIso_succ_cons i.succ _ _)).trans
        ((whiskerLeft_append_square rfl ih rfl (congrArg (T i ⊗ ·) (hR L))).trans
          (congrArg (fun t => _ ≫ t ▷ a)
            (mergeListIso_succ_cons i L (Fin.cons b (Fin.cons c T))).symm))

/-- The left out first disc beside a last one. -/
theorem addUnitListIso_appendZero (a : A) (T : Fin r → A) : ∀ (L : List (Fin (r + 1)))
    (hs : tensorList (Fin.cons a T) (appendZero (L.flatMap (addUnitBlocks r))) =
      tensorList (Fin.cons a T)
        (((appendZero L).map (swapFirst r)).flatMap (addUnitBlocks (r + 1))))
    (ht : tensorList ((addUnit A (r + 1)).obj (Fin.cons a T)) ((appendZero L).map (swapFirst r)) =
      tensorList (Fin.cons a ((addUnit A r).obj T)) (appendZero L)),
    eqToHom hs ≫
        (addUnitListIso A ((appendZero L).map (swapFirst r))).hom.app (Fin.cons a T) ≫
        eqToHom ht ≫ (tensorListAppendZeroIso (Fin.cons a ((addUnit A r).obj T)) L).hom =
      (tensorListAppendZeroIso (Fin.cons a T) (L.flatMap (addUnitBlocks r))).hom ≫
        (addUnitListIso A L).hom.app T ▷ a
  | [], hs, ht => by
    have key {x : A} (g : x ⊗ 𝟙_ A ⟶ x ⊗ 𝟙_ A) (hg : g = x ◁ (𝟙 (𝟙_ A) ≫ 𝟙 (𝟙_ A))) :
        eqToHom rfl ≫ g ≫ eqToHom rfl ≫ ((ρ_ x).hom ≫ (λ_ x).inv) =
          ((ρ_ x).hom ≫ (λ_ x).inv) ≫ (𝟙 (𝟙_ A) ≫ 𝟙 (𝟙_ A)) ▷ x := by
      subst hg
      simp
    exact key _ (addUnitListIso_succ_cons 0 [] _)
  | j :: L, hs, ht => by
    have hR : ∀ L : List (Fin (r + 1)),
        tensorList (Fin.cons a T) (appendZero (L.flatMap (addUnitBlocks r))) =
          tensorList (Fin.cons a T)
            (((appendZero L).map (swapFirst r)).flatMap (addUnitBlocks (r + 1))) := fun L => by
      induction L with
      | nil => rfl
      | cons j L ih =>
        induction j using Fin.cases with
        | zero => exact ih
        | succ i => exact congrArg (T i ⊗ ·) ih
    have hS : ∀ L : List (Fin (r + 1)),
        tensorList ((addUnit A (r + 1)).obj (Fin.cons a T)) ((appendZero L).map (swapFirst r)) =
          tensorList (Fin.cons a ((addUnit A r).obj T)) (appendZero L) := fun L => by
      induction L with
      | nil => rfl
      | cons j L ih =>
        induction j using Fin.cases with
        | zero => exact congrArg (𝟙_ A ⊗ ·) ih
        | succ i => exact congrArg (T i ⊗ ·) ih
    have ih := addUnitListIso_appendZero a T L (hR L) (hS L)
    induction j using Fin.cases with
    | zero =>
      have key {R R' S S' G U : A} {m : R' ⟶ S} {w : S' ⟶ G ⊗ a} {w₀ : R ⟶ U ⊗ a} {m₀ : U ⟶ G}
          {eR : R = R'} {eS : S = S'} (h : eqToHom eR ≫ m ≫ eqToHom eS ≫ w = w₀ ≫ m₀ ▷ a) :
          eqToHom eR ≫ ((λ_ R').inv ≫ 𝟙_ A ◁ m) ≫ eqToHom (congrArg (𝟙_ A ⊗ ·) eS) ≫
              (𝟙_ A ◁ w ≫ (α_ (𝟙_ A) G a).inv) =
            w₀ ≫ ((λ_ U).inv ≫ 𝟙_ A ◁ m₀) ▷ a := by
        subst eR eS
        simp only [eqToHom_refl, Category.id_comp] at h ⊢
        calc
          _ = (λ_ R).inv ≫ 𝟙_ A ◁ (m ≫ w) ≫ (α_ (𝟙_ A) G a).inv := by simp
          _ = _ := by rw [h]; monoidal
      refine (congrArg (fun t => eqToHom hs ≫ t ≫ eqToHom ht ≫ _)
        (addUnitListIso_zero_cons _ _)).trans
        ((key ih).trans (congrArg (fun t => _ ≫ t ▷ a) (addUnitListIso_zero_cons _ _).symm))
    | succ i =>
      refine (congrArg (fun t => eqToHom hs ≫ t ≫ eqToHom ht ≫ _)
        (addUnitListIso_succ_cons i.succ _ _)).trans
        ((whiskerLeft_append_square rfl ih rfl (congrArg (T i ⊗ ·) (hR L))).trans
          (congrArg (fun t => _ ≫ t ▷ a) (addUnitListIso_succ_cons i _ _).symm))

end DiscTuple

/-- Renumbered discs beside a last one. -/
theorem tensorListAppendZeroIso_renumber (c : A) (τ : Equiv.Perm (Fin r)) (X : Fin r → A) :
    ∀ (L : List (Fin r))
      (hs : tensorList (Fin.cons c (X ∘ τ)) (appendZero L) =
        tensorList (Fin.cons c X) (appendZero (L.map τ)))
      (hu : tensorList (X ∘ τ) L = tensorList X (L.map τ)),
      eqToHom hs ≫ (tensorListAppendZeroIso (Fin.cons c X) (L.map τ)).hom =
        (tensorListAppendZeroIso (Fin.cons c (X ∘ τ)) L).hom ≫ eqToHom hu ▷ c
  | [], hs, hu => by
    show 𝟙 _ ≫ ((ρ_ c).hom ≫ (λ_ c).inv) = ((ρ_ c).hom ≫ (λ_ c).inv) ≫ (𝟙 (𝟙_ A)) ▷ c
    simp
  | j :: L, hs, hu => by
    have hR : ∀ L : List (Fin r), tensorList (Fin.cons c (X ∘ τ)) (appendZero L) =
        tensorList (Fin.cons c X) (appendZero (L.map τ)) := fun L => by
      induction L with
      | nil => rfl
      | cons j L ih => exact congrArg (X (τ j) ⊗ ·) ih
    have hU : ∀ L : List (Fin r), tensorList (X ∘ τ) L = tensorList X (L.map τ) := fun L => by
      induction L with
      | nil => rfl
      | cons j L ih => exact congrArg (X (τ j) ⊗ ·) ih
    have ih := tensorListAppendZeroIso_renumber c τ X L (hR L) (hU L)
    have key {x R R' U U' : A} {w : R' ⟶ U' ⊗ c} {w₀ : R ⟶ U ⊗ c} {eR : R = R'} {eU : U = U'}
        (h : eqToHom eR ≫ w = w₀ ≫ eqToHom eU ▷ c) :
        eqToHom (congrArg (x ⊗ ·) eR) ≫ (x ◁ w ≫ (α_ x U' c).inv) =
          (x ◁ w₀ ≫ (α_ x U c).inv) ≫ eqToHom (congrArg (x ⊗ ·) eU) ▷ c := by
      subst eR eU
      simp_all
    exact key ih

namespace ListedMove

variable (a : Mon A)

/-- Appending commutes with renumbering. -/
theorem appendObjIso_relabel {L M : List (Fin r)} {L₁ M₁ : List (Fin (r + 1))} {c : A}
    {τ : Equiv.Perm (Fin r)} {X : Fin r → A} (hM : M = L.map τ) (h₁ : L₁ = appendZero L)
    (h₂ : M₁ = appendZero M) (hu : (value a L).obj (X ∘ τ) = (value a M).obj X)
    (hs : (value a L₁).obj (Fin.cons c (X ∘ τ)) = (value a M₁).obj (Fin.cons c X)) :
    ((moduleRightAction a).obj c).map (eqToHom hu) ≫ (appendObjIso a h₂ c X).hom =
      (appendObjIso a h₁ c (X ∘ τ)).hom ≫ eqToHom hs := by
  subst hM h₁ h₂
  have hu' : tensorList (X ∘ τ) L = tensorList X (L.map τ) := by
    clear hu hs
    induction L with
    | nil => rfl
    | cons j L ih => exact congrArg (X (τ j) ⊗ ·) ih
  have hs' : tensorList (Fin.cons c (X ∘ τ)) (appendZero L) =
      tensorList (Fin.cons c X) (appendZero (L.map τ)) := by
    clear hu hs hu'
    induction L with
    | nil => rfl
    | cons j L ih => exact congrArg (X (τ j) ⊗ ·) ih
  have e₁ : eqToHom hu = (freeModule a).map (eqToHom hu') :=
    (eqToHom_map (freeModule a) hu').symm
  have e₂ : eqToHom hs = (freeModule a).map (eqToHom hs') :=
    (eqToHom_map (freeModule a) hs').symm
  rw [e₁, e₂]
  refine freeModuleAppendIso_map a _ _ _ _ ?_
  rw [tensorListConsIso_rfl, tensorListConsIso_rfl]
  exact tensorListAppendZeroIso_renumber c τ X L hs' hu'

/-- Appending commutes with splitting the first disc. -/
theorem appendObjIso_merge {L : List (Fin (r + 1))} {M : List (Fin (r + 2))}
    {L₁ : List (Fin (r + 2))} {M₁ : List (Fin (r + 3))} {L₂ : List (Fin (r + 2))}
    {M₂ : List (Fin (r + 3))} {c b d : A} {T : Fin r → A}
    (h : M = L.flatMap (DiscTuple.mergeBlocks r)) (h₁ : L₁ = appendZero L)
    (h₂ : M₁ = appendZero M) (hL₂ : L₂ = L₁.map (swapFirst r))
    (h₃ : M₂ = L₂.flatMap (DiscTuple.mergeBlocks (r + 1)))
    (hs : (value a M₁).obj (Fin.cons c (Fin.cons b (Fin.cons d T))) =
      (value a M₂).obj (Fin.cons b (Fin.cons d (Fin.cons c T))))
    (ht : (value a L₂).obj ((DiscTuple.merge A (r + 1)).obj
        (Fin.cons b (Fin.cons d (Fin.cons c T))))
      = (value a L₁).obj (Fin.cons c ((DiscTuple.merge A r).obj (Fin.cons b (Fin.cons d T))))) :
    ((moduleRightAction a).obj c).map
        ((blockValueIso a (DiscTuple.mergeBlockIso A) h).hom.app (Fin.cons b (Fin.cons d T))) ≫
        (appendObjIso a h₁ c ((DiscTuple.merge A r).obj (Fin.cons b (Fin.cons d T)))).hom =
      (appendObjIso a h₂ c (Fin.cons b (Fin.cons d T))).hom ≫ eqToHom hs ≫
        (blockValueIso a (DiscTuple.mergeBlockIso A) h₃).hom.app
          (Fin.cons b (Fin.cons d (Fin.cons c T))) ≫ eqToHom ht := by
  subst h h₁ h₂ hL₂ h₃
  have hs' : tensorList (Fin.cons c (Fin.cons b (Fin.cons d T)))
      (appendZero (L.flatMap (DiscTuple.mergeBlocks r))) =
      tensorList (Fin.cons b (Fin.cons d (Fin.cons c T)))
        (((appendZero L).map (swapFirst r)).flatMap (DiscTuple.mergeBlocks (r + 1))) := by
    clear hs ht
    induction L with
    | nil => rfl
    | cons j L ih =>
      induction j using Fin.cases with
      | zero => exact congrArg (fun t => b ⊗ d ⊗ t) ih
      | succ i => exact congrArg (T i ⊗ ·) ih
  have ht' : tensorList ((DiscTuple.merge A (r + 1)).obj (Fin.cons b (Fin.cons d (Fin.cons c T))))
      ((appendZero L).map (swapFirst r)) =
      tensorList (Fin.cons c ((DiscTuple.merge A r).obj (Fin.cons b (Fin.cons d T))))
        (appendZero L) := by
    clear hs ht hs'
    induction L with
    | nil => rfl
    | cons j L ih =>
      induction j using Fin.cases with
      | zero => exact congrArg ((b ⊗ d) ⊗ ·) ih
      | succ i => exact congrArg (T i ⊗ ·) ih
  have e₁ : eqToHom hs = (freeModule a).map (eqToHom hs') :=
    (eqToHom_map (freeModule a) hs').symm
  have e₂ : eqToHom ht = (freeModule a).map (eqToHom ht') :=
    (eqToHom_map (freeModule a) ht').symm
  have hb : ∀ {n m : ℕ} {B : Fin n → List (Fin m)} {G : (Fin m → A) ⥤ (Fin n → A)}
      (e : ∀ b, tensorListFunctor A (B b) ≅ G ⋙ Pi.eval (fun _ => A) b) (N : List (Fin n))
      (X : Fin m → A), (blockValueIso a e (rfl : N.flatMap B = _)).hom.app X =
        (freeModule a).map ((DiscTuple.blocksListIso e N).hom.app X) := fun e N X =>
    (blockValueIso_app e _ X).trans (congrArg (freeModule a).map (Category.id_comp _))
  rw [e₁, e₂, hb, hb]
  refine Eq.trans (freeModuleAppendIso_map a
    ((DiscTuple.mergeListIso A L).hom.app (Fin.cons b (Fin.cons d T)))
    (eqToHom hs' ≫ (DiscTuple.mergeListIso A ((appendZero L).map (swapFirst r))).hom.app
      (Fin.cons b (Fin.cons d (Fin.cons c T))) ≫ eqToHom ht') _ _ ?_)
    (congrArg (_ ≫ ·) (((freeModule a).map_comp _ _).trans
      (congrArg (_ ≫ ·) ((freeModule a).map_comp _ _))))
  rw [tensorListConsIso_rfl, tensorListConsIso_rfl]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
    (DiscTuple.mergeListIso_appendZero c b d T L hs' ht'))

/-- Appending commutes with leaving out the first disc. -/
theorem appendObjIso_addUnit {L : List (Fin (r + 1))} {M : List (Fin r)}
    {L₁ : List (Fin (r + 2))} {M₁ : List (Fin (r + 1))} {L₂ : List (Fin (r + 2))}
    {M₂ : List (Fin (r + 1))} {c : A} {T : Fin r → A}
    (h : M = L.flatMap (DiscTuple.addUnitBlocks r)) (h₁ : L₁ = appendZero L)
    (h₂ : M₁ = appendZero M) (hL₂ : L₂ = L₁.map (swapFirst r))
    (h₃ : M₂ = L₂.flatMap (DiscTuple.addUnitBlocks (r + 1)))
    (hs : (value a M₁).obj (Fin.cons c T) = (value a M₂).obj (Fin.cons c T))
    (ht : (value a L₂).obj ((DiscTuple.addUnit A (r + 1)).obj (Fin.cons c T)) =
      (value a L₁).obj (Fin.cons c ((DiscTuple.addUnit A r).obj T))) :
    ((moduleRightAction a).obj c).map
        ((blockValueIso a (DiscTuple.addUnitBlockIso A) h).hom.app T) ≫
        (appendObjIso a h₁ c ((DiscTuple.addUnit A r).obj T)).hom =
      (appendObjIso a h₂ c T).hom ≫ eqToHom hs ≫
        (blockValueIso a (DiscTuple.addUnitBlockIso A) h₃).hom.app (Fin.cons c T) ≫ eqToHom ht := by
  subst h h₁ h₂ hL₂ h₃
  have hs' : tensorList (Fin.cons c T) (appendZero (L.flatMap (DiscTuple.addUnitBlocks r))) =
      tensorList (Fin.cons c T)
        (((appendZero L).map (swapFirst r)).flatMap (DiscTuple.addUnitBlocks (r + 1))) := by
    clear hs ht
    induction L with
    | nil => rfl
    | cons j L ih =>
      induction j using Fin.cases with
      | zero => exact ih
      | succ i => exact congrArg (T i ⊗ ·) ih
  have ht' : tensorList ((DiscTuple.addUnit A (r + 1)).obj (Fin.cons c T))
      ((appendZero L).map (swapFirst r)) =
      tensorList (Fin.cons c ((DiscTuple.addUnit A r).obj T)) (appendZero L) := by
    clear hs ht hs'
    induction L with
    | nil => rfl
    | cons j L ih =>
      induction j using Fin.cases with
      | zero => exact congrArg (𝟙_ A ⊗ ·) ih
      | succ i => exact congrArg (T i ⊗ ·) ih
  have e₁ : eqToHom hs = (freeModule a).map (eqToHom hs') :=
    (eqToHom_map (freeModule a) hs').symm
  have e₂ : eqToHom ht = (freeModule a).map (eqToHom ht') :=
    (eqToHom_map (freeModule a) ht').symm
  have hb : ∀ {n m : ℕ} {B : Fin n → List (Fin m)} {G : (Fin m → A) ⥤ (Fin n → A)}
      (e : ∀ b, tensorListFunctor A (B b) ≅ G ⋙ Pi.eval (fun _ => A) b) (N : List (Fin n))
      (X : Fin m → A), (blockValueIso a e (rfl : N.flatMap B = _)).hom.app X =
        (freeModule a).map ((DiscTuple.blocksListIso e N).hom.app X) := fun e N X =>
    (blockValueIso_app e _ X).trans (congrArg (freeModule a).map (Category.id_comp _))
  rw [e₁, e₂, hb, hb]
  refine Eq.trans (freeModuleAppendIso_map a ((DiscTuple.addUnitListIso A L).hom.app T)
    (eqToHom hs' ≫ (DiscTuple.addUnitListIso A ((appendZero L).map (swapFirst r))).hom.app
      (Fin.cons c T) ≫ eqToHom ht') _ _ ?_)
    (congrArg (_ ≫ ·) (((freeModule a).map_comp _ _).trans
      (congrArg (_ ≫ ·) ((freeModule a).map_comp _ _))))
  rw [tensorListConsIso_rfl, tensorListConsIso_rfl]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
    (DiscTuple.addUnitListIso_appendZero c T L hs' ht'))

end ListedMove

end Canon

end
