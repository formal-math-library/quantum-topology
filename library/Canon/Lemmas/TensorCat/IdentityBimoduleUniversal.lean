/-
The tensor product of a linear braided category is universal among balanced functors on the
identity bimodule.
-/
import Canon.Lemmas.TensorCat.IdentityBimoduleTensor
import Canon.Lemmas.TensorCat.RelativeDeligneUnit

/-!
# The unit law for the identity bimodule

A right module category `M` over `B` is the relative Deligne product of `M` and the identity
bimodule of `B`, through `(m, y) ↦ m ⊙ᵣ y`; for `M` the identity bimodule itself the tensor
product is universal.

* `TensorCat.CentralBimodule.isRelativeDeligneProduct_actionBalanced`: the unit law.
* `TensorCat.CentralBimodule.isRelativeDeligneProduct_identityBalanced`: the tensor product of an
  abelian linear braided category is universal.
-/

noncomputable section

namespace TensorCat.CentralBimodule

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

attribute [local instance] sectLUnitMonoidal sectRUnitMonoidal endofunctorMonoidalCategory
  leftAction

variable {k : Type w} [Field k] (B : LinearMonoidalCat.{w, v, u} k) [BraidedCategory B]

/-- The comparison `(c ⊗ 𝟙) ⊗ n ≅ c ⊗ n` of the action on the identity bimodule with the
tensor product. -/
def unitorIso (c n : B.carrier) : (c ⊗ 𝟙_ B.carrier) ⊗ n ≅ c ⊗ n :=
  whiskerRightIso (ρ_ c) n

omit [BraidedCategory B] in
/-- A rearrangement of composites used for the pentagon. -/
private theorem comp_rearrange {L : Type u} [Category.{v} L] {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ : L}
    {a : X₀ ⟶ X₁} {b : X₁ ⟶ X₂} {u : X₂ ⟶ X₃} {d : X₃ ⟶ X₄} {e : X₄ ⟶ X₅} {d' : X₂ ⟶ X₆}
    {x : X₆ ⟶ X₄} {p : X₀ ⟶ X₇} {t : X₇ ⟶ X₆} {q : X₇ ⟶ X₈} {r : X₈ ⟶ X₅}
    (h1 : a ≫ b ≫ d' = p ≫ t) (h2 : u ≫ d = d' ≫ x) (h3 : t ≫ x ≫ e = q ≫ r) :
    a ≫ b ≫ u ≫ d ≫ e = p ≫ q ≫ r := by
  rw [reassoc_of% h2, reassoc_of% h1, h3]

omit [BraidedCategory B] in
/-- A rearrangement of composites used for the comparison of balancings. -/
private theorem comp_cancel {L : Type u} [Category.{v} L] {X₀ X₁ X₂ X₃ X₄ X₅ : L}
    {g : X₀ ⟶ X₁} {s : X₁ ⟶ X₂} {β' : X₂ ⟶ X₃} {β : X₁ ⟶ X₄} {p : X₀ ⟶ X₅} {f : X₅ ⟶ X₃}
    {r : X₃ ⟶ X₄} {r' : X₄ ⟶ X₃} (h1 : g ≫ β = p ≫ f ≫ r) (h2 : s ≫ β' = β ≫ r')
    (h3 : r ≫ r' = 𝟙 X₃) : (g ≫ s) ≫ β' = p ≫ f := by
  rw [Category.assoc, h2, reassoc_of% h1, h3, Category.comp_id]

variable [∀ X : B.carrier, Limits.PreservesFiniteColimits (tensorLeft X)]

section Action

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction B.carrier M]

/-- The right action as a balanced functor on the product with the identity bimodule. -/
def actionBalanced (h : IsRightExactBilinear k (MonoidalRightAction.curriedAction B.carrier M)) :
    BalancedFunctor k B.carrier M (identity B).carrier M where
  functor := (MonoidalRightAction.curriedAction B.carrier M).flip
  isRightExactBilinear := ⟨h.2, h.1⟩
  balancing m c n := (αᵣ m c n).symm ≪≫
    ((MonoidalRightAction.curriedAction B.carrier M).flip.obj m).mapIso (unitorIso B c n).symm
  balancing_naturality {m m' c c'} {n n' : B.carrier} f g (e : n ⟶ n') := by
    have hT := (BalancedFunctor.ofRightAction k B.carrier M h).balancing_naturality
      (c := c) (c' := c') (n := n) (n' := n') f g e
    have hg : (g ⊗ₘ e) ≫ (unitorIso B c' n').inv = (unitorIso B c n).inv ≫
        ((g ⊗ₘ 𝟙 (𝟙_ B.carrier)) ▷ n ≫ (c' ⊗ 𝟙_ B.carrier) ◁ e) := by
      simp [unitorIso, tensorHom_def]
    change (f ⊙ᵣₘ g) ⊵ᵣ n ≫ (m' ⊙ᵣ c') ⊴ᵣ e ≫ (αᵣ m' c' n').inv =
      (αᵣ m c n).inv ≫ f ⊵ᵣ (c ⊗ n) ≫ m' ⊴ᵣ (g ⊗ₘ e) at hT
    change (f ⊙ᵣₘ g) ⊵ᵣ n ≫ (m' ⊙ᵣ c') ⊴ᵣ e ≫
        (αᵣ m' c' n').inv ≫ m' ⊴ᵣ (unitorIso B c' n').inv =
      ((αᵣ m c n).inv ≫ m ⊴ᵣ (unitorIso B c n).inv) ≫ f ⊵ᵣ ((c ⊗ 𝟙_ B.carrier) ⊗ n) ≫
        m' ⊴ᵣ ((g ⊗ₘ 𝟙 (𝟙_ B.carrier)) ▷ n ≫ (c' ⊗ 𝟙_ B.carrier) ◁ e)
    rw [reassoc_of% hT]
    simp only [Category.assoc, ← MonoidalRightAction.actionHomRight_comp]
    rw [hg, MonoidalRightAction.actionHomRight_comp, MonoidalRightAction.action_exchange_assoc]
  pentagon m c c' (n : B.carrier) := by
    have e2 := αₗ_identity B n c c'
    have hp := (BalancedFunctor.ofRightAction k B.carrier M h).pentagon m c c'
      n
    erw [e2]
    change (αᵣ m c c').hom ⊵ᵣ n ≫ (αᵣ (m ⊙ᵣ c) c' n).inv ≫ (αᵣ m c (c' ⊗ n)).inv =
      (αᵣ m (c ⊗ c') n).inv ≫ m ⊴ᵣ (α_ c c' n).hom at hp
    change (αᵣ m c c').hom ⊵ᵣ n ≫
        ((αᵣ (m ⊙ᵣ c) c' n).inv ≫ (m ⊙ᵣ c) ⊴ᵣ (unitorIso B c' n).inv) ≫
          (αᵣ m c ((c' ⊗ 𝟙_ B.carrier) ⊗ n)).inv ≫ m ⊴ᵣ (unitorIso B c _).inv =
      ((αᵣ m (c ⊗ c') n).inv ≫ m ⊴ᵣ (unitorIso B (c ⊗ c') n).inv) ≫
        m ⊴ᵣ (((ρ_ (c ⊗ c')).hom ≫ ((ρ_ c).inv ⊗ₘ (ρ_ c').inv)) ▷ n ≫ (α_ _ _ _).hom)
    have hn : (m ⊙ᵣ c) ⊴ᵣ (unitorIso B c' n).inv ≫ (αᵣ m c ((c' ⊗ 𝟙_ B.carrier) ⊗ n)).inv =
        (αᵣ m c (c' ⊗ n)).inv ≫ m ⊴ᵣ (c ◁ (unitorIso B c' n).inv) := by
      rw [Iso.eq_inv_comp]
      simp
    simp only [Category.assoc]
    rw [reassoc_of% hn, reassoc_of% hp]
    simp only [← MonoidalRightAction.actionHomRight_comp]
    congr 2
    simp [unitorIso, tensorHom_def]
    monoidal
  triangle m (n : B.carrier) := by
    have ht := (BalancedFunctor.ofRightAction k B.carrier M h).triangle m
      n
    change (αᵣ m (𝟙_ B.carrier) n).inv ≫ m ⊴ᵣ (λ_ n).hom =
      (ρᵣ m).hom ⊵ᵣ n at ht
    change ((αᵣ m (𝟙_ B.carrier) n).inv ≫ m ⊴ᵣ (unitorIso B (𝟙_ B.carrier) n).inv) ≫
        m ⊴ᵣ (Functor.OplaxMonoidal.η
          ((identity B).left ⋙ DrinfeldCenter.forget (identity B).carrier) ▷ n ≫
            (λ_ n).hom) =
      (ρᵣ m).hom ⊵ᵣ n
    erw [η_left_identity]
    rw [← ht, Category.assoc, ← MonoidalRightAction.actionHomRight_comp]
    congr 2
    simp [unitorIso]
    monoidal

/-- The unit law: the right action is universal among balanced functors on the product with
the identity bimodule. -/
theorem isRelativeDeligneProduct_actionBalanced
    (h : IsRightExactBilinear k (MonoidalRightAction.curriedAction B.carrier M))
    (hM : ∃ a : Abelian M, a.toPreadditive = ‹Preadditive M›) :
    IsRelativeDeligneProduct k (actionBalanced B h) where
  abelian := hM
  isEquivalence L _ _ _ := by
    let T := BalancedFunctor.ofRightAction k B.carrier M h
    have := BalancedFunctor.ofRightAction_postcompFunctor_isEquivalence (L := L) h
    refine { faithful := ⟨fun {X Y} a b e => ?_⟩, full := ⟨fun {X Y} η => ?_⟩,
             essSurj := ⟨fun F => ?_⟩ }
    · exact (T.postcompFunctor L).map_injective
        (BalancedFunctor.Hom.ext (by exact congrArg (fun t => t.natTrans) e))
    · let η' : (T.postcompFunctor L).obj X ⟶ (T.postcompFunctor L).obj Y :=
        { natTrans := η.natTrans
          comm := fun m c (n : B.carrier) => by
            have h1 : X.obj.map ((αᵣ m c n).inv ≫ m ⊴ᵣ (unitorIso B c n).inv) ≫
                (η.natTrans.app m).app ((c ⊗ 𝟙_ B.carrier) ⊗ n) =
              (η.natTrans.app (m ⊙ᵣ c)).app n ≫
                Y.obj.map ((αᵣ m c n).inv ≫ m ⊴ᵣ (unitorIso B c n).inv) := by exact η.comm m c n
            have h2 : X.obj.map (m ⊴ᵣ (unitorIso B c n).inv) ≫
                (η.natTrans.app m).app ((c ⊗ 𝟙_ B.carrier) ⊗ n) =
              (η.natTrans.app m).app (c ⊗ n) ≫ Y.obj.map (m ⊴ᵣ (unitorIso B c n).inv) :=
                (η.natTrans.app m).naturality (unitorIso B c n).inv
            change X.obj.map (αᵣ m c n).inv ≫ (η.natTrans.app m).app (c ⊗ n) =
              (η.natTrans.app (m ⊙ᵣ c)).app n ≫ Y.obj.map (αᵣ m c n).inv
            refine (cancel_mono (Y.obj.map (m ⊴ᵣ (unitorIso B c n).inv))).1 ?_
            exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) h2.symm).trans <|
              (Category.assoc _ _ _).symm.trans <|
              (congrArg (· ≫ _) (X.obj.map_comp _ _).symm).trans <|
              h1.trans <| (congrArg (_ ≫ ·) (Y.obj.map_comp _ _)).trans
                (Category.assoc _ _ _).symm }
      obtain ⟨θ, hθ⟩ := (T.postcompFunctor L).map_surjective η'
      exact ⟨θ, BalancedFunctor.Hom.ext (by exact congrArg (fun t => t.natTrans) hθ)⟩
    · let F' : BalancedFunctor k B.carrier M B.carrier L :=
        { functor := F.functor
          isRightExactBilinear := F.isRightExactBilinear
          balancing := fun m c n =>
            F.balancing m c n ≪≫ (F.functor.obj m).mapIso (unitorIso B c n)
          balancing_naturality := fun {m m' c c'} {n n' : B.carrier} f g e => by
            have h1 := F.balancing_naturality (n := n) (n' := n') f g e
            have h2 : ((g ⊗ₘ 𝟙 (𝟙_ B.carrier)) ▷ n ≫ (c' ⊗ 𝟙_ B.carrier) ◁ e) ≫
                (unitorIso B c' n').hom = (unitorIso B c n).hom ≫ (g ⊗ₘ e) := by
              simp [unitorIso, tensorHom_def]
            simp only [Iso.trans_hom, Category.assoc]
            rw [reassoc_of% h1]
            erw [← Functor.map_comp, h2, Functor.map_comp]
            erw [(F.functor.map f).naturality_assoc]
            rfl
          pentagon := fun m c c' (n : B.carrier) => by
            have h1 := F.pentagon m c c' n
            have h2 : (F.functor.obj (m ⊙ᵣ c)).map (unitorIso B c' n).hom ≫
                (F.balancing m c (c' ⊗ n)).hom =
              (F.balancing m c ((c' ⊗ 𝟙_ B.carrier) ⊗ n)).hom ≫
                (F.functor.obj m).map ((c ⊗ 𝟙_ B.carrier) ◁ (unitorIso B c' n).hom) := by
              have := F.balancing_naturality (n := (show (identity B).carrier from
                (c' ⊗ 𝟙_ B.carrier) ⊗ n)) (n' := (show (identity B).carrier from c' ⊗ n))
                (𝟙 m) (𝟙 c) (unitorIso B c' n).hom
              simp only [MonoidalRightAction.id_actionHom, MonoidalRightAction.actionHomRight_id,
                CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at this
              erw [MonoidalLeftAction.id_actionHom] at this
              exact this
            erw [αₗ_identity B n c c'] at h1
            change (F.functor.map (αᵣ m c c').hom).app n ≫
                ((F.balancing (m ⊙ᵣ c) c' n).hom ≫
                  (F.functor.obj (m ⊙ᵣ c)).map (unitorIso B c' n).hom) ≫
                  (F.balancing m c (c' ⊗ n)).hom ≫
                    (F.functor.obj m).map (unitorIso B c (c' ⊗ n)).hom =
              ((F.balancing m (c ⊗ c') n).hom ≫
                  (F.functor.obj m).map (unitorIso B (c ⊗ c') n).hom) ≫
                (F.functor.obj m).map (α_ c c' n).hom
            simp only [Category.assoc]
            refine comp_rearrange h1 h2 ((congrArg (_ ≫ ·)
              ((F.functor.obj m).map_comp _ _).symm).trans <|
              ((F.functor.obj m).map_comp _ _).symm.trans <| Eq.trans (congrArg _ ?_)
                ((F.functor.obj m).map_comp _ _))
            simp [unitorIso, tensorHom_def]
            monoidal
          triangle := fun m (n : B.carrier) => by
            have h1 := F.triangle m n
            rw [← h1]
            refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
            change (F.functor.obj m).map (unitorIso B (𝟙_ B.carrier) n).hom ≫
                (F.functor.obj m).map (λ_ n).hom = _
            refine ((F.functor.obj m).map_comp _ _).symm.trans (congrArg _ ?_)
            change _ = Functor.OplaxMonoidal.η
              ((identity B).left ⋙ DrinfeldCenter.forget (identity B).carrier) ▷ n ≫
                (λ_ n).hom
            erw [η_left_identity]
            simp [unitorIso]
            monoidal }
      let G := (T.postcompFunctor L).objPreimage F'
      let φ := (T.postcompFunctor L).objObjPreimageIso F'
      let e := BalancedFunctor.functorIso φ
      refine ⟨G, ⟨BalancedFunctor.isoMk e fun m c (n : B.carrier) => ?_⟩⟩
      have h1 : G.obj.map (αᵣ m c n).inv ≫ (φ.hom.natTrans.app m).app (c ⊗ n) =
          (φ.hom.natTrans.app (m ⊙ᵣ c)).app n ≫ (F.balancing m c n).hom ≫
            (F.functor.obj m).map (unitorIso B c n).hom := φ.hom.comm m c n
      have h2 : G.obj.map (m ⊴ᵣ (unitorIso B c n).inv) ≫
          (φ.hom.natTrans.app m).app ((c ⊗ 𝟙_ B.carrier) ⊗ n) =
        (φ.hom.natTrans.app m).app (c ⊗ n) ≫ (F.functor.obj m).map (unitorIso B c n).inv :=
          (φ.hom.natTrans.app m).naturality (unitorIso B c n).inv
      change G.obj.map ((αᵣ m c n).inv ≫ m ⊴ᵣ (unitorIso B c n).inv) ≫
          (φ.hom.natTrans.app m).app ((c ⊗ 𝟙_ B.carrier) ⊗ n) =
        (φ.hom.natTrans.app (m ⊙ᵣ c)).app n ≫ (F.balancing m c n).hom
      rw [Functor.map_comp]
      exact comp_cancel h1 h2 ((F.functor.obj m).mapIso (unitorIso B c n)).hom_inv_id

end Action

attribute [local instance] rightAction

/-- The tensor product of an abelian linear braided category exhibits the identity bimodule as
the relative Deligne product of two copies of itself. -/
theorem isRelativeDeligneProduct_identityBalanced
    (h : IsRightExactBilinear k (curriedTensor B.carrier))
    (hB : ∃ a : Abelian B.carrier, a.toPreadditive = B.preadditive) :
    IsRelativeDeligneProduct k (identityBalanced B h) := by
  let e : curriedTensor B.carrier ≅
      (MonoidalRightAction.curriedAction B.carrier (identity B).carrier).flip :=
    NatIso.ofComponents (fun x => NatIso.ofComponents
      (fun y => whiskerLeftIso x (λ_ y).symm) (fun {y y'} f => by
        change x ◁ f ≫ x ◁ (λ_ y').inv = x ◁ (λ_ y).inv ≫ x ◁ (𝟙 (𝟙_ B.carrier) ⊗ₘ f)
        simp))
      (fun {x x'} f => by
        ext y
        exact (whisker_exchange f (λ_ y).inv).symm)
  have hh := h.of_iso e
  have hh' : IsRightExactBilinear k
      (MonoidalRightAction.curriedAction B.carrier (identity B).carrier) := ⟨hh.2, hh.1⟩
  have hu := isRelativeDeligneProduct_actionBalanced B hh' hB
  refine hu.of_iso (BalancedFunctor.isoMk e.symm ?_)
  intro (x : B.carrier) b (y : B.carrier)
  have e1 : (αᵣ (show (identity B).carrier from x) b y).inv =
      (show (x ⊗ (𝟙_ B.carrier ⊗ b)) ⊗ (𝟙_ B.carrier ⊗ y) ⟶ x ⊗ (𝟙_ B.carrier ⊗ (b ⊗ y)) from
        (α_ _ _ _).hom ≫ x ◁ (((λ_ b).hom ⊗ₘ (λ_ y).hom) ≫ (λ_ (b ⊗ y)).inv)) := by
    refine (cancel_epi (αᵣ (show (identity B).carrier from x) b y).hom).1
      ((Iso.hom_inv_id _).trans ?_)
    erw [αᵣ_identity B x b y]
    change 𝟙 (x ⊗ (𝟙_ B.carrier ⊗ (b ⊗ y))) =
      (x ◁ ((λ_ (b ⊗ y)).hom ≫ ((λ_ b).inv ⊗ₘ (λ_ y).inv)) ≫ (α_ _ _ _).inv) ≫
        (α_ _ _ _).hom ≫ x ◁ (((λ_ b).hom ⊗ₘ (λ_ y).hom) ≫ (λ_ (b ⊗ y)).inv)
    simp
  change ((αᵣ (show (identity B).carrier from x) b y).inv ≫
      x ◁ (𝟙 (𝟙_ B.carrier) ⊗ₘ (unitorIso B b y).inv)) ≫
      x ◁ (λ_ ((b ⊗ 𝟙_ B.carrier) ⊗ y)).hom =
    (x ⊗ (𝟙_ B.carrier ⊗ b)) ◁ (λ_ y).hom ≫ (balancingIso B x b y).hom
  rw [e1]
  simp [unitorIso, balancingIso]
  monoidal

end TensorCat.CentralBimodule
