import Canon.Lemmas.Links3.Proofs.TensorCat.FiniteLeftConverse
import Canon.Lemmas.TensorCat.InducedFunctorExistence

/-!
# The zigzag at the right adjoint of finite bimodule categories, from balanced functors

A zigzag of the proofs is a balanced functor with comparisons.  Along the unit, the inverse of the
associativity equivalence and the counit it gives the identity of the right adjoint, as in an
official adjunction.

## Main result

* `Published3.Links.FiniteAdjunctions.nonempty_right_zigzag`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

open TensorCat.BimoduleCategory (middleAssocIso)

universe w

namespace Published3.Links.FiniteAdjunctions

attribute [local instance] preservesFiniteColimits_tensorLeft preservesFiniteColimits_tensorRight

variable {k : Type w} [Field k]

section Lineators

variable {C D E : FinTensorCat.{w, w, w + 1} k} {L : FinBimodCat k C D} {R : FinBimodCat k D E}
  {Q : FinBimodCat k C E}
  (T : Canon.BimoduleBalancedFunctor k C.toOther.carrier D.toOther.carrier E.toOther.carrier
    L.toOther.carrier R.toOther.carrier Q.toOther.carrier)

/-- The lineators of a bimodule balanced functor of the proofs make it a balanced
functor of bimodule categories. -/
theorem isBimoduleBalanced_ofOther :
    letI : ∀ n, Functor.LeftLinear
        ((TensorCat.BalancedFunctor.ofOther T.toBalancedFunctor).functor.flip.obj n) C.carrier :=
      fun n => balancedLeftLinear T n
    letI : ∀ m, Functor.RightLinear
        ((TensorCat.BalancedFunctor.ofOther T.toBalancedFunctor).functor.obj m) E.carrier :=
      fun m => balancedRightLinear T m
    (TensorCat.BalancedFunctor.ofOther T.toBalancedFunctor).IsBimoduleBalanced C.carrier
      E.carrier := by
  refine ⟨fun a m n n' g => ?_, fun {m m'} f n e => ?_, fun a m n e => ?_,
      fun a m d n => ?_, fun m d n e => ?_⟩
  · change (T.toFunctor.obj (a ⊙ₗ m)).map g ≫ (T.leftIso a m n').inv =
      (T.leftIso a m n).inv ≫ a ⊴ₗ (T.toFunctor.obj m).map g
    rw [Iso.eq_inv_comp, ← reassoc_of% (T.leftIso_naturality_right a m g), Iso.hom_inv_id,
      Category.comp_id]
  · change (T.toFunctor.map f).app (n ⊙ᵣ e) ≫ (T.rightIso m' n e).inv =
      (T.rightIso m n e).inv ≫ (T.toFunctor.map f).app n ⊵ᵣ e
    rw [Iso.eq_inv_comp, ← reassoc_of% (T.rightIso_naturality_left f n e), Iso.hom_inv_id,
      Category.comp_id]
  · change (T.leftIso a m (n ⊙ᵣ e)).inv ≫ a ⊴ₗ (T.rightIso m n e).inv =
      (T.rightIso (a ⊙ₗ m) n e).inv ≫ (T.leftIso a m n).inv ⊵ᵣ e ≫
        (middleAssocIso a ((T.toFunctor.obj m).obj n) e).hom
    rw [Iso.eq_inv_comp, ← cancel_epi ((T.leftIso a m n).hom ⊵ᵣ e)]
    erw [reassoc_of% (T.leftIso_rightIso a m n e)]
    simp [← MonoidalRightAction.comp_actionHomLeft_assoc,
      ← MonoidalLeftAction.actionHomRight_comp]
    rfl
  · change (T.balance (a ⊙ₗ m) d n).hom ≫ (T.leftIso a m (d ⊙ₗ n)).inv =
      (T.toFunctor.map (middleAssocIso a m d).hom).app n ≫
        (T.leftIso a (m ⊙ᵣ d) n).inv ≫ a ⊴ₗ (T.balance m d n).hom
    rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, T.leftIso_balance,
      Iso.inv_hom_id_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp]
    erw [Iso.hom_inv_id]
    simp
  · change (T.balance m d (n ⊙ᵣ e)).hom ≫
        (T.toFunctor.obj m).map (middleAssocIso d n e).inv ≫
          (T.rightIso m (d ⊙ₗ n) e).inv =
      (T.rightIso (m ⊙ᵣ d) n e).inv ≫ (T.balance m d n).hom ⊵ᵣ e
    rw [Iso.eq_inv_comp, ← cancel_mono (T.rightIso m (d ⊙ₗ n) e).hom, Category.assoc,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, T.rightIso_balance]
    rfl

end Lineators

/-- Functors of finite bimodule categories induced by the same pair are isomorphic. -/
theorem nonempty_iso_of_inducedFunctor {A B E : FinTensorCat.{w, w, w + 1} k}
    {M₁ M₂ : FinBimodCat k A B} {N₁ N₂ : FinBimodCat k B E} {Q Q' : FinBimodCat k A E}
    {c : FinBimodCat.Composite M₁ N₁ Q} {c' : FinBimodCat.Composite M₂ N₂ Q'} {F : M₁ ⟶ M₂}
    {G : N₁ ⟶ N₂} {H H' : Q ⟶ Q'} (h : c.IsInduced c' F G H) (h' : c.IsInduced c' F G H') :
    Nonempty (H ≅ H') :=
  IsInducedFunctor.nonempty_iso c.isRelativeDeligneProduct Q'.isFiniteAbelian.abelian
    Q.leftAction_bilinear.1 Q.rightAction_bilinear.1 Q'.leftAction_bilinear.1
    Q'.rightAction_bilinear.1 h h'

variable {C D : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k C D} {N : FinBimodCat k D C}
  {MN : FinBimodCat k C C} {NM : FinBimodCat k D D} {cMN : FinBimodCat.Composite M N MN}
  {cNM : FinBimodCat.Composite N M NM} {η : FinBimodCat.regular C ⟶ MN}
  {ε : NM ⟶ FinBimodCat.regular D}

section Zigzag

variable (z : Canon.BimoduleZigzagRightData cMN.toOther cNM.toOther (FinBimodCat.toOtherFunctor η)
  (FinBimodCat.toOtherFunctor ε))

/-- The balanced functor of the zigzag data at the right adjoint. -/
private abbrev zigzagFunctor :
    TensorCat.BalancedFunctor k C.carrier N.carrier MN.carrier N.carrier :=
  TensorCat.BalancedFunctor.ofOther z.1.toBalancedFunctor

/-- It is left linear in the first variable. -/
@[implicit_reducible]
private noncomputable def zigzagFunctorLeftLinear (p : MN.carrier) :
    Functor.LeftLinear ((zigzagFunctor z).functor.flip.obj p) D.carrier :=
  balancedLeftLinear (L := N) (R := MN) (Q := N) z.1 p

/-- It is right linear in the second variable. -/
@[implicit_reducible]
private noncomputable def zigzagFunctorRightLinear (n : N.carrier) :
    Functor.RightLinear ((zigzagFunctor z).functor.obj n) C.carrier :=
  balancedRightLinear (L := N) (R := MN) (Q := N) z.1 n

attribute [local instance] zigzagFunctorLeftLinear zigzagFunctorRightLinear

variable {P Q : FinBimodCat k D C} {cP : FinBimodCat.Composite N MN P}
  {cQ : FinBimodCat.Composite NM N Q} {G : P ⟶ N}
  {ψ : ∀ (n : N.carrier) (p : MN.carrier),
    G.toFunctor.obj ((cP.functor.functor.obj n).obj p) ≅
      ((zigzagFunctor z).functor.obj n).obj p}
  (hψ : PrTensorLemmas.IsBalancedComparison cP.functor (zigzagFunctor z)
    G.toFunctor ψ)
  (hψl : ∀ (d : D.carrier) (n : N.carrier) (p : MN.carrier),
    G.toFunctor.map (δₗ (cP.functor.functor.flip.obj p) d n) ≫
        δₗ G.toFunctor d ((cP.functor.functor.obj n).obj p) ≫
          d ⊴ₗ (ψ n p).hom =
      (ψ (d ⊙ₗ n) p).hom ≫ δₗ ((zigzagFunctor z).functor.flip.obj p) d n)
  (hψr : ∀ (n : N.carrier) (p : MN.carrier) (c : C.carrier),
    G.toFunctor.map (δᵣ (cP.functor.functor.obj n) p c) ≫
        δᵣ G.toFunctor ((cP.functor.functor.obj n).obj p) c ≫
          (ψ n p).hom ⊵ᵣ c =
      (ψ n (p ⊙ᵣ c)).hom ≫ δᵣ ((zigzagFunctor z).functor.obj n) p c)

include hψ hψl hψr in
/-- The functor induced by the unit, followed by the functor of the zigzag data, is the
identity. -/
private theorem nonempty_unit_comp_iso_id {h₁ : N ⟶ P}
    (hh₁ : FinBimodCat.Composite.IsInduced (FinBimodCat.Composite.rightUnit N) cP (𝟙 N) η h₁) :
    Nonempty (h₁ ≫ G ≅ 𝟙 N) := by
  let R := zigzagFunctor z
  let J : C.carrier ⥤ MN.carrier := η.toFunctor
  let : J.LeftLinear C.carrier := η.leftLinear
  let : J.RightLinear C.carrier := η.rightLinear
  let G₀ := G
  have ψ₁ : ∀ {n n' : N.carrier} (f : n ⟶ n') (p : MN.carrier),
      G₀.toFunctor.map ((cP.functor.functor.map f).app p) ≫ (ψ n' p).hom =
        (ψ n p).hom ≫ (R.functor.map f).app p := hψ.1
  have ψ₂ : ∀ (n : N.carrier) {p p' : MN.carrier} (g : p ⟶ p'),
      G₀.toFunctor.map ((cP.functor.functor.obj n).map g) ≫ (ψ n p').hom =
        (ψ n p).hom ≫ (R.functor.obj n).map g := hψ.2.1
  have ψ₃ : ∀ (n : N.carrier) (c : C.carrier) (p : MN.carrier),
      G₀.toFunctor.map (cP.functor.balancing n c p).hom ≫ (ψ n (c ⊙ₗ p)).hom =
        (ψ (n ⊙ᵣ c) p).hom ≫ (R.balancing n c p).hom := hψ.2.2
  let τ : ∀ (n : N.carrier) (c : C.carrier),
      (R.functor.obj n).obj (J.obj c) ≅ n ⊙ᵣ c := z.2.2.1
  obtain ⟨e₁, e₁nat, e₁bal, e₁l, e₁r⟩ := hh₁
  obtain ⟨-, -, -, -, -, -, -, tfst', tsnd', tbal', tl', tr'⟩ := z.coherent
  have tfst : ∀ {n n' : N.carrier} (f : n ⟶ n') (c : C.carrier),
      (R.functor.map f).app (J.obj c) ≫ (τ n' c).hom =
        (τ n c).hom ≫ f ⊵ᵣ c := tfst'
  have tsnd : ∀ (n : N.carrier) {c c' : C.carrier} (g : c ⟶ c'),
      (R.functor.obj n).map (J.map g) ≫ (τ n c').hom =
        (τ n c).hom ≫ n ⊴ᵣ g := tsnd'
  have tbal : ∀ (n : N.carrier) (b c : C.carrier),
      (R.balancing n b (J.obj c)).hom ≫
          (R.functor.obj n).map (μₗ J b c) ≫
            (τ n (b ⊗ c)).hom ≫ (αᵣ n b c).hom =
        (τ (n ⊙ᵣ b) c).hom := tbal'
  have tl : ∀ (d : D.carrier) (n : N.carrier) (c : C.carrier),
      δₗ (R.functor.flip.obj (J.obj c)) d n ≫ d ⊴ₗ (τ n c).hom =
        (τ (d ⊙ₗ n) c).hom ≫ (TensorCat.BimoduleCategory.middleAssocIso d n c).hom := by
    intro d n c
    change (z.1.leftIso d n _).inv ≫ d ⊴ₗ (z.2.2.1 n c).hom = _
    erw [Iso.inv_comp_eq, reassoc_of% (tl' d n c), Iso.inv_hom_id]
    exact (Category.comp_id _).symm
  have tr : ∀ (n : N.carrier) (c x : C.carrier),
      δᵣ (R.functor.obj n) (J.obj c) x ≫ (τ n c).hom ⊵ᵣ x =
        (R.functor.obj n).map (μᵣ J c x) ≫
          (τ n (c ⊗ x)).hom ≫ (αᵣ n c x).hom := by
    intro n c x
    change (z.1.rightIso n _ x).inv ≫ (z.2.2.1 n c).hom ⊵ᵣ x = _
    erw [Iso.inv_comp_eq]
    exact (tr' n c x).symm
  let f₁ : ∀ (n : N.carrier) (c : C.carrier),
      h₁.toFunctor.obj (n ⊙ᵣ c) ≅
        (cP.functor.functor.obj n).obj (J.obj c) := e₁
  have f₁nat : ∀ {n n' : N.carrier} {c c' : C.carrier} (f : n ⟶ n') (g : c ⟶ c'),
      h₁.toFunctor.map (f ⊵ᵣ c ≫ n' ⊴ᵣ g) ≫ (f₁ n' c').hom =
        (f₁ n c).hom ≫ (cP.functor.functor.map f).app _ ≫
          (cP.functor.functor.obj n').map (J.map g) :=
    fun f g => e₁nat f g
  have f₁bal : ∀ (n : N.carrier) (b c : C.carrier),
      h₁.toFunctor.map (αᵣ n b c).inv ≫ (f₁ n (b ⊗ c)).hom =
        (f₁ (n ⊙ᵣ b) c).hom ≫
          (cP.functor.balancing n b (J.obj c)).hom ≫
            (cP.functor.functor.obj n).map (μₗ J b c) := by
    intro n b c
    have h : h₁.toFunctor.map (αᵣ n b c).inv ≫ (f₁ n (b ⊗ c)).hom ≫
        (cP.functor.functor.obj n).map (δₗ J b c) =
        (f₁ (n ⊙ᵣ b) c).hom ≫ (cP.functor.functor.map (𝟙 (n ⊙ᵣ b))).app _ ≫
          (cP.functor.balancing n b (J.obj c)).hom :=
      e₁bal n b c
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
    erw [← reassoc_of% h, ← Functor.map_comp, Functor.LeftLinear.δₗ_comp_μₗ,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have f₁l : ∀ (d : D.carrier) (n : N.carrier) (c : C.carrier),
      h₁.toFunctor.map
            (TensorCat.BimoduleCategory.middleAssocIso d n c).hom ≫
          δₗ h₁.toFunctor d (n ⊙ᵣ c) ≫ d ⊴ₗ (f₁ n c).hom =
        (f₁ (d ⊙ₗ n) c).hom ≫
          δₗ (cP.functor.functor.flip.obj (J.obj c)) d n := by
    intro d n c
    refine (e₁l d n c).trans ?_
    change (f₁ (d ⊙ₗ n) c).hom ≫ (cP.functor.functor.map (𝟙 (d ⊙ₗ n))).app _ ≫
      δₗ (cP.functor.functor.flip.obj (J.obj c)) d n = _
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app]
    exact congrArg _ (Category.id_comp _)
  have f₁r : ∀ (n : N.carrier) (c x : C.carrier),
      h₁.toFunctor.map (αᵣ n c x).hom ≫
          δᵣ h₁.toFunctor (n ⊙ᵣ c) x ≫ (f₁ n c).hom ⊵ᵣ x =
        (f₁ n (c ⊗ x)).hom ≫
          (cP.functor.functor.obj n).map (δᵣ J c x) ≫
            δᵣ (cP.functor.functor.obj n) (J.obj c) x :=
    fun n c x => e₁r n c x
  refine nonempty_iso_of_inducedFunctor (c := FinBimodCat.Composite.rightUnit N)
    (c' := FinBimodCat.Composite.rightUnit N) ?_
    (show FinBimodCat.Composite.IsInduced (FinBimodCat.Composite.rightUnit N)
        (FinBimodCat.Composite.rightUnit N) (𝟙 N) (𝟙 (FinBimodCat.regular C)) (𝟙 N) from
      TensorCat.isInducedFunctor_id (FinBimodCat.Composite.rightUnit N).functor)
  refine ⟨fun n (c : C.carrier) => G₀.toFunctor.mapIso (f₁ n c) ≪≫ ψ n _ ≪≫ τ n c,
    fun {n n'} {c c' : C.carrier} f (g : c ⟶ c') => ?_, fun n (b c : C.carrier) => ?_,
    fun d n (c : C.carrier) => ?_, fun n (c x : C.carrier) => ?_⟩
  · change G₀.toFunctor.map (h₁.toFunctor.map (f ⊵ᵣ c ≫ n' ⊴ᵣ g)) ≫
        G₀.toFunctor.map (f₁ n' c').hom ≫ (ψ n' _).hom ≫ (τ n' c').hom =
      (G₀.toFunctor.map (f₁ n c).hom ≫ (ψ n _).hom ≫ (τ n c).hom) ≫
        f ⊵ᵣ c ≫ n' ⊴ᵣ g
    rw [← G₀.toFunctor.map_comp_assoc, f₁nat f g]
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% (ψ₂ n' (J.map g)), reassoc_of% (ψ₁ f _),
      tsnd n' g, reassoc_of% (tfst f c)]
  · change G₀.toFunctor.map (h₁.toFunctor.map (αᵣ n b c).inv) ≫
        (G₀.toFunctor.map (f₁ n (b ⊗ c)).hom ≫ (ψ n _).hom ≫ (τ n (b ⊗ c)).hom) ≫
          n ⊴ᵣ 𝟙 (b ⊗ c) =
      (G₀.toFunctor.map (f₁ (n ⊙ᵣ b) c).hom ≫ (ψ (n ⊙ᵣ b) _).hom ≫
          (τ (n ⊙ᵣ b) c).hom) ≫ 𝟙 (n ⊙ᵣ b) ⊵ᵣ c ≫ (αᵣ n b c).inv
    simp only [MonoidalRightAction.actionHomRight_id, MonoidalRightAction.id_actionHomLeft,
      Category.comp_id, Category.id_comp]
    rw [← G₀.toFunctor.map_comp_assoc, f₁bal, ← cancel_mono (αᵣ n b c).hom]
    simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    erw [reassoc_of% (ψ₂ n (μₗ J b c)), reassoc_of% (ψ₃ n b _),
      tbal n b c]
  · change G₀.toFunctor.map (h₁.toFunctor.map
          (TensorCat.BimoduleCategory.middleAssocIso d n c).hom) ≫
        (G₀.toFunctor.map (δₗ h₁.toFunctor d (n ⊙ᵣ c)) ≫
          δₗ G₀.toFunctor d (h₁.toFunctor.obj (n ⊙ᵣ c))) ≫
        d ⊴ₗ (G₀.toFunctor.map (f₁ n c).hom ≫ (ψ n _).hom ≫ (τ n c).hom) =
      (G₀.toFunctor.map (f₁ (d ⊙ₗ n) c).hom ≫ (ψ (d ⊙ₗ n) _).hom ≫
          (τ (d ⊙ₗ n) c).hom) ≫ 𝟙 (d ⊙ₗ n) ⊵ᵣ c ≫
            (TensorCat.BimoduleCategory.middleAssocIso d n c).hom
    simp only [MonoidalRightAction.id_actionHomLeft, Category.id_comp, Category.assoc,
      MonoidalLeftAction.actionHomRight_comp]
    rw [← δₗ_naturality_right_assoc, ← G₀.toFunctor.map_comp_assoc,
      ← G₀.toFunctor.map_comp_assoc, Category.assoc, f₁l, Functor.map_comp, Category.assoc,
      reassoc_of% (hψl d n _), tl]
  · change G₀.toFunctor.map (h₁.toFunctor.map (αᵣ n c x).hom) ≫
        (G₀.toFunctor.map (δᵣ h₁.toFunctor (n ⊙ᵣ c) x) ≫
          δᵣ G₀.toFunctor (h₁.toFunctor.obj (n ⊙ᵣ c)) x) ≫
        (G₀.toFunctor.map (f₁ n c).hom ≫ (ψ n _).hom ≫ (τ n c).hom) ⊵ᵣ x =
      (G₀.toFunctor.map (f₁ n (c ⊗ x)).hom ≫ (ψ n _).hom ≫ (τ n (c ⊗ x)).hom) ≫
        n ⊴ᵣ 𝟙 (c ⊗ x) ≫ (αᵣ n c x).hom
    simp only [MonoidalRightAction.actionHomRight_id, Category.id_comp, Category.assoc,
      MonoidalRightAction.comp_actionHomLeft]
    rw [← δᵣ_naturality_left_assoc, ← G₀.toFunctor.map_comp_assoc,
      ← G₀.toFunctor.map_comp_assoc, Category.assoc, f₁r]
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% (hψr n _ x), tr, reassoc_of% (ψ₂ n (δᵣ J c x)),
      ← Functor.map_comp_assoc, Functor.RightLinear.δᵣ_comp_μᵣ,
      CategoryTheory.Functor.map_id, Category.id_comp]
    rfl

include hψ hψl hψr in
/-- The associativity equivalence, followed by the functor of the zigzag data, is the functor
induced by the counit. -/
private theorem nonempty_associator_comp_iso_counit {a : Q ⟶ P} {h₂ : Q ⟶ N}
    (ha : TensorCat.IsAssociator cNM.functor cQ.functor cMN.functor cP.functor
      a)
    (hh₂ : FinBimodCat.Composite.IsInduced cQ (FinBimodCat.Composite.leftUnit N) ε (𝟙 N) h₂) :
    Nonempty (a ≫ G ≅ h₂) := by
  let R := zigzagFunctor z
  let E : NM.carrier ⥤ D.carrier := ε.toFunctor
  let : E.LeftLinear D.carrier := ε.leftLinear
  let : E.RightLinear D.carrier := ε.rightLinear
  let G₀ := G
  have ψ₁ : ∀ {n n' : N.carrier} (f : n ⟶ n') (p : MN.carrier),
      G₀.toFunctor.map ((cP.functor.functor.map f).app p) ≫ (ψ n' p).hom =
        (ψ n p).hom ≫ (R.functor.map f).app p := hψ.1
  have ψ₂ : ∀ (n : N.carrier) {p p' : MN.carrier} (g : p ⟶ p'),
      G₀.toFunctor.map ((cP.functor.functor.obj n).map g) ≫ (ψ n p').hom =
        (ψ n p).hom ≫ (R.functor.obj n).map g := hψ.2.1
  have ψ₃ : ∀ (n : N.carrier) (c : C.carrier) (p : MN.carrier),
      G₀.toFunctor.map (cP.functor.balancing n c p).hom ≫ (ψ n (c ⊙ₗ p)).hom =
        (ψ (n ⊙ᵣ c) p).hom ≫ (R.balancing n c p).hom := hψ.2.2
  obtain ⟨-, -, -, -, e, enat, eB, eC, el, er⟩ := ha
  obtain ⟨sfst', smid', slast', sbalC', sbalD', sl', sr', -⟩ := z.coherent
  let σ : ∀ (n' : N.carrier) (m : M.carrier) (n : N.carrier),
      (R.functor.obj n').obj ((cMN.functor.functor.obj m).obj n) ≅
        E.obj ((cNM.functor.functor.obj n').obj m) ⊙ₗ n := z.2.1
  have sfst : ∀ {n₁ n₂ : N.carrier} (f : n₁ ⟶ n₂) (m : M.carrier) (n : N.carrier),
      (R.functor.map f).app ((cMN.functor.functor.obj m).obj n) ≫ (σ n₂ m n).hom =
        (σ n₁ m n).hom ≫
          E.map ((cNM.functor.functor.map f).app m) ⊵ₗ n := sfst'
  have smid : ∀ (n' : N.carrier) {m₁ m₂ : M.carrier} (f : m₁ ⟶ m₂) (n : N.carrier),
      (R.functor.obj n').map ((cMN.functor.functor.map f).app n) ≫ (σ n' m₂ n).hom =
        (σ n' m₁ n).hom ≫
          E.map ((cNM.functor.functor.obj n').map f) ⊵ₗ n := smid'
  have slast : ∀ (n' : N.carrier) (m : M.carrier) {n₁ n₂ : N.carrier} (f : n₁ ⟶ n₂),
      (R.functor.obj n').map ((cMN.functor.functor.obj m).map f) ≫ (σ n' m n₂).hom =
        (σ n' m n₁).hom ≫
          E.obj ((cNM.functor.functor.obj n').obj m) ⊴ₗ f := slast'
  have sbalC : ∀ (n' : N.carrier) (c : C.carrier) (m : M.carrier) (n : N.carrier),
      (R.balancing n' c ((cMN.functor.functor.obj m).obj n)).hom ≫
          (R.functor.obj n').map (μₗ (cMN.functor.functor.flip.obj n) c m) ≫
            (σ n' (c ⊙ₗ m) n).hom =
        (σ (n' ⊙ᵣ c) m n).hom ≫
          E.map (cNM.functor.balancing n' c m).hom ⊵ₗ n :=
    fun n' c m n => (sbalC' n' c m n).symm
  have sbalD : ∀ (n' : N.carrier) (m : M.carrier) (d : D.carrier) (n : N.carrier),
      (R.functor.obj n').map (cMN.functor.balancing m d n).hom ≫ (σ n' m (d ⊙ₗ n)).hom =
        (σ n' (m ⊙ᵣ d) n).hom ≫
          (E.map (δᵣ (cNM.functor.functor.obj n') m d) ≫
            δᵣ E
              ((cNM.functor.functor.obj n').obj m) d) ⊵ₗ n ≫
            (αₗ _ d n).hom := by
    intro n' m d n
    have h : (R.functor.obj n').map (cMN.functor.balancing m d n).hom ≫
        (σ n' m (d ⊙ₗ n)).hom ≫ (αₗ _ d n).inv ≫
          (μᵣ E ((cNM.functor.functor.obj n').obj m) d ≫
            E.map
              (μᵣ (cNM.functor.functor.obj n') m d)) ⊵ₗ n =
        (σ n' (m ⊙ᵣ d) n).hom := sbalD' n' m d n
    rw [← reassoc_of% h, ← MonoidalLeftAction.comp_actionHomLeft_assoc]
    simp [← Functor.map_comp_assoc]
  have sl : ∀ (d : D.carrier) (n' : N.carrier) (m : M.carrier) (n : N.carrier),
      δₗ (R.functor.flip.obj ((cMN.functor.functor.obj m).obj n)) d n' ≫
          d ⊴ₗ (σ n' m n).hom =
        (σ (d ⊙ₗ n') m n).hom ≫
          (E.map (δₗ (cNM.functor.functor.flip.obj m) d n') ≫
            δₗ E d
              ((cNM.functor.functor.obj n').obj m)) ⊵ₗ n ≫
            (αₗ d _ n).hom := by
    intro d n' m n
    have h : d ⊴ₗ (σ n' m n).hom ≫ (αₗ d _ n).inv ≫
        (μₗ E d ((cNM.functor.functor.obj n').obj m) ≫
          E.map
            (μₗ (cNM.functor.functor.flip.obj m) d n')) ⊵ₗ n =
        μₗ (R.functor.flip.obj ((cMN.functor.functor.obj m).obj n)) d n' ≫
          (σ (d ⊙ₗ n') m n).hom :=
      sl' d n' m n
    rw [← cancel_epi (μₗ (R.functor.flip.obj ((cMN.functor.functor.obj m).obj n)) d n'),
      Functor.LeftLinear.μₗ_comp_δₗ_assoc, ← reassoc_of% h,
      ← MonoidalLeftAction.comp_actionHomLeft_assoc]
    simp [← Functor.map_comp_assoc]
  have sr : ∀ (n' : N.carrier) (m : M.carrier) (n : N.carrier) (c : C.carrier),
      (R.functor.obj n').map (δᵣ (cMN.functor.functor.obj m) n c) ≫
          δᵣ (R.functor.obj n') ((cMN.functor.functor.obj m).obj n) c ≫ (σ n' m n).hom ⊵ᵣ c =
        (σ n' m (n ⊙ᵣ c)).hom ≫ (TensorCat.BimoduleCategory.middleAssocIso
          (E.obj ((cNM.functor.functor.obj n').obj m)) n c).inv := by
    intro n' m n c
    rw [← cancel_mono (TensorCat.BimoduleCategory.middleAssocIso
          (E.obj ((cNM.functor.functor.obj n').obj m)) n c).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h : (σ n' m n).hom ⊵ᵣ c ≫ (TensorCat.BimoduleCategory.middleAssocIso
          (E.obj ((cNM.functor.functor.obj n').obj m)) n c).hom =
        μᵣ (R.functor.obj n') ((cMN.functor.functor.obj m).obj n) c ≫
          (R.functor.obj n').map (μᵣ (cMN.functor.functor.obj m) n c) ≫
            (σ n' m (n ⊙ᵣ c)).hom := sr' n' m n c
    rw [h, Functor.RightLinear.δᵣ_comp_μᵣ_assoc, ← Functor.map_comp_assoc]
    simp
  have efst : ∀ {n₁ n₂ : N.carrier} (f : n₁ ⟶ n₂) (m : M.carrier) (n : N.carrier),
      a.toFunctor.map
            ((cQ.functor.functor.map ((cNM.functor.functor.map f).app m)).app n) ≫
          (e n₂ m n).hom =
        (e n₁ m n).hom ≫ (cP.functor.functor.map f).app _ :=
    fun f m n => by simpa using enat f (𝟙 m) (𝟙 n)
  have emid : ∀ (n' : N.carrier) {m₁ m₂ : M.carrier} (f : m₁ ⟶ m₂) (n : N.carrier),
      a.toFunctor.map
            ((cQ.functor.functor.map ((cNM.functor.functor.obj n').map f)).app n) ≫
          (e n' m₂ n).hom =
        (e n' m₁ n).hom ≫
          (cP.functor.functor.obj n').map ((cMN.functor.functor.map f).app n) :=
    fun n' _ _ f n => by simpa using enat (𝟙 n') f (𝟙 n)
  have elast : ∀ (n' : N.carrier) (m : M.carrier) {n₁ n₂ : N.carrier} (f : n₁ ⟶ n₂),
      a.toFunctor.map
            ((cQ.functor.functor.obj ((cNM.functor.functor.obj n').obj m)).map f) ≫
          (e n' m n₂).hom =
        (e n' m n₁).hom ≫
          (cP.functor.functor.obj n').map ((cMN.functor.functor.obj m).map f) :=
    fun n' m _ _ f => by simpa using enat (𝟙 n') (𝟙 m) f
  let H := (a ≫ G)
  let R₂ := PrTensorLemmas.restrictBalanced (FinBimodCat.Composite.leftUnit N).functor
    ε (𝟙 N : N ⟶ N)
  have hR₂ : R₂.IsBimoduleBalanced D.carrier C.carrier :=
    PrTensorLemmas.restrictBalanced_isBimoduleBalanced _ _ _
      (FinBimodCat.Composite.leftUnit N).isBimoduleBalanced
  refine (exists_comparison_of_triples (bP := cNM.functor)
    (bX := cQ.functor) (R := R₂) (H := H.toFunctor) cNM.isRelativeDeligneProduct
    N.isFiniteAbelian.abelian cQ.functor.isRightExactBilinear R₂.isRightExactBilinear
    (a ≫ G).isRightExactLinear
    NM.leftAction_bilinear.1 NM.rightAction_bilinear.1 N.leftAction_bilinear.1
    N.rightAction_bilinear.1 cQ.isBimoduleBalanced.2.1 hR₂.2.1
    (fun n' m n => G₀.toFunctor.mapIso (e n' m n) ≪≫ ψ n' _ ≪≫ σ n' m n)
    (fun {n₁ n₂} f m n => ?_) (fun n' {m₁ m₂} f n => ?_) (fun n' m {n₁ n₂} f => ?_)
    (fun n' c m n => ?_) (fun n' m d n => ?_) (fun d n' m n => ?_) (fun n' m n c => ?_)).elim
    fun e' ⟨hE, _, hEl, hEr⟩ => ?_
  · change G₀.toFunctor.map (a.toFunctor.map
          ((cQ.functor.functor.map ((cNM.functor.functor.map f).app m)).app n)) ≫
        G₀.toFunctor.map (e n₂ m n).hom ≫ (ψ n₂ _).hom ≫ (σ n₂ m n).hom =
      (G₀.toFunctor.map (e n₁ m n).hom ≫ (ψ n₁ _).hom ≫ (σ n₁ m n).hom) ≫
        E.map ((cNM.functor.functor.map f).app m) ⊵ₗ n
    rw [← G₀.toFunctor.map_comp_assoc, efst, Functor.map_comp, Category.assoc,
      reassoc_of% (ψ₁ f _), sfst]
    simp only [Category.assoc]
  · change G₀.toFunctor.map (a.toFunctor.map
          ((cQ.functor.functor.map ((cNM.functor.functor.obj n').map f)).app n)) ≫
        G₀.toFunctor.map (e n' m₂ n).hom ≫ (ψ n' _).hom ≫ (σ n' m₂ n).hom =
      (G₀.toFunctor.map (e n' m₁ n).hom ≫ (ψ n' _).hom ≫ (σ n' m₁ n).hom) ≫
        E.map ((cNM.functor.functor.obj n').map f) ⊵ₗ n
    rw [← G₀.toFunctor.map_comp_assoc, emid, Functor.map_comp, Category.assoc,
      reassoc_of% (ψ₂ n' _), smid]
    simp only [Category.assoc]
  · change G₀.toFunctor.map (a.toFunctor.map
          ((cQ.functor.functor.obj ((cNM.functor.functor.obj n').obj m)).map f)) ≫
        G₀.toFunctor.map (e n' m n₂).hom ≫ (ψ n' _).hom ≫ (σ n' m n₂).hom =
      (G₀.toFunctor.map (e n' m n₁).hom ≫ (ψ n' _).hom ≫ (σ n' m n₁).hom) ≫
        E.obj ((cNM.functor.functor.obj n').obj m) ⊴ₗ f
    rw [← G₀.toFunctor.map_comp_assoc, elast, Functor.map_comp, Category.assoc,
      reassoc_of% (ψ₂ n' _), slast]
    simp only [Category.assoc]
  · change G₀.toFunctor.map (a.toFunctor.map
          ((cQ.functor.functor.map (cNM.functor.balancing n' c m).hom).app n)) ≫
        G₀.toFunctor.map (e n' (c ⊙ₗ m) n).hom ≫ (ψ n' _).hom ≫ (σ n' (c ⊙ₗ m) n).hom =
      (G₀.toFunctor.map (e (n' ⊙ᵣ c) m n).hom ≫ (ψ (n' ⊙ᵣ c) _).hom ≫
          (σ (n' ⊙ᵣ c) m n).hom) ≫
        E.map (cNM.functor.balancing n' c m).hom ⊵ₗ n
    have h : a.toFunctor.map
          ((cQ.functor.functor.map (cNM.functor.balancing n' c m).hom).app n) ≫
          (e n' (c ⊙ₗ m) n).hom =
        (e (n' ⊙ᵣ c) m n).hom ≫ (cP.functor.balancing n' c _).hom ≫
          (cP.functor.functor.obj n').map (μₗ (cMN.functor.functor.flip.obj n) c m) := by
      rw [← reassoc_of% (eB n' c m n), ← Functor.map_comp, Functor.LeftLinear.δₗ_comp_μₗ]
      erw [CategoryTheory.Functor.map_id, Category.comp_id]
    rw [← G₀.toFunctor.map_comp_assoc, h]
    simp only [Functor.map_comp, Category.assoc]
    erw [reassoc_of% (ψ₂ n' (μₗ (cMN.functor.functor.flip.obj n) c m)),
      reassoc_of% (ψ₃ n' c _), sbalC]
  · change G₀.toFunctor.map (a.toFunctor.map
          ((cQ.functor.functor.map (δᵣ (cNM.functor.functor.obj n') m d)).app n ≫
            (cQ.functor.balancing ((cNM.functor.functor.obj n').obj m) d n).hom)) ≫
        G₀.toFunctor.map (e n' m (d ⊙ₗ n)).hom ≫ (ψ n' _).hom ≫ (σ n' m (d ⊙ₗ n)).hom =
      (G₀.toFunctor.map (e n' (m ⊙ᵣ d) n).hom ≫ (ψ n' _).hom ≫ (σ n' (m ⊙ᵣ d) n).hom) ≫
        E.map (δᵣ (cNM.functor.functor.obj n') m d) ⊵ₗ n ≫
          δᵣ E ((cNM.functor.functor.obj n').obj m) d ⊵ₗ n ≫
            (αₗ _ d n).hom ≫ _ ⊴ₗ 𝟙 (d ⊙ₗ n)
    rw [← G₀.toFunctor.map_comp_assoc, eC]
    simp only [Functor.map_comp, Category.assoc, MonoidalLeftAction.actionHomRight_id,
      Category.comp_id]
    rw [reassoc_of% (ψ₂ n' _), sbalD, MonoidalLeftAction.comp_actionHomLeft, Category.assoc]
  · change G₀.toFunctor.map (a.toFunctor.map
          ((cQ.functor.functor.map (δₗ (cNM.functor.functor.flip.obj m) d n')).app n ≫
            δₗ (cQ.functor.functor.flip.obj n) d ((cNM.functor.functor.obj n').obj m))) ≫
        (G₀.toFunctor.map (δₗ a.toFunctor d
            ((cQ.functor.functor.obj ((cNM.functor.functor.obj n').obj m)).obj n)) ≫
          δₗ G₀.toFunctor d _) ≫
        d ⊴ₗ (G₀.toFunctor.map (e n' m n).hom ≫ (ψ n' _).hom ≫ (σ n' m n).hom) =
      (G₀.toFunctor.map (e (d ⊙ₗ n') m n).hom ≫ (ψ (d ⊙ₗ n') _).hom ≫
          (σ (d ⊙ₗ n') m n).hom) ≫
        E.map (δₗ (cNM.functor.functor.flip.obj m) d n') ⊵ₗ n ≫
          δₗ E d ((cNM.functor.functor.obj n').obj m) ⊵ₗ n ≫
            (αₗ d _ n).hom
    simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
    rw [← δₗ_naturality_right_assoc, ← G₀.toFunctor.map_comp_assoc,
      ← G₀.toFunctor.map_comp_assoc, Category.assoc, el, Functor.map_comp, Category.assoc,
      reassoc_of% (hψl d n' _), sl, MonoidalLeftAction.comp_actionHomLeft, Category.assoc]
  · change G₀.toFunctor.map (a.toFunctor.map
          (δᵣ (cQ.functor.functor.obj ((cNM.functor.functor.obj n').obj m)) n c)) ≫
        (G₀.toFunctor.map (δᵣ a.toFunctor _ c) ≫
          δᵣ G₀.toFunctor _ c) ≫
        (G₀.toFunctor.map (e n' m n).hom ≫ (ψ n' _).hom ≫ (σ n' m n).hom) ⊵ᵣ c =
      (G₀.toFunctor.map (e n' m (n ⊙ᵣ c)).hom ≫ (ψ n' _).hom ≫ (σ n' m (n ⊙ᵣ c)).hom) ≫
        E.obj ((cNM.functor.functor.obj n').obj m) ⊴ₗ 𝟙 (n ⊙ᵣ c) ≫
          (TensorCat.BimoduleCategory.middleAssocIso _ n c).inv
    simp only [MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_id,
      Category.id_comp, Category.assoc]
    rw [← δᵣ_naturality_left_assoc, ← G₀.toFunctor.map_comp_assoc,
      ← G₀.toFunctor.map_comp_assoc, Category.assoc, er]
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% (hψr n' _ c), ← sr, reassoc_of% (ψ₂ n' _)]
  · refine nonempty_iso_of_inducedFunctor ?_ hh₂
    exact ⟨e', PrTensorLemmas.isInducedFunctorIso_of_isBalancedComparison hE hEl hEr⟩

include z in
/-- Along the unit, the inverse of associativity and the counit the zigzag on `N` is the
identity. -/
theorem nonempty_right_zigzag (cP : FinBimodCat.Composite N MN P)
    (cQ : FinBimodCat.Composite NM N Q) {h₁ : N ⟶ P} {a : Q ⟶ P} {a' : P ⟶ Q} {h₂ : Q ⟶ N}
    (hh₁ : FinBimodCat.Composite.IsInduced (FinBimodCat.Composite.rightUnit N) cP (𝟙 N) η h₁)
    (ha : TensorCat.IsAssociator cNM.functor cQ.functor cMN.functor cP.functor a)
    (κ : a' ≫ a ≅ 𝟙 P)
    (hh₂ : FinBimodCat.Composite.IsInduced cQ (FinBimodCat.Composite.leftUnit N) ε (𝟙 N) h₂) :
    Nonempty (h₁ ≫ a' ≫ h₂ ≅ 𝟙 N) := by
  obtain ⟨G₀, ψ, hψ, hψl, hψr⟩ :=
    cP.isRelativeDeligneProduct.exists_bimoduleFunctor_isBalancedComparison
      (R := zigzagFunctor z) N.isFiniteAbelian.abelian cP.isBimoduleBalanced
      (isBimoduleBalanced_ofOther (L := N) (R := MN) (Q := N) z.1)
      P.leftAction_bilinear.1 P.rightAction_bilinear.1 N.leftAction_bilinear.1
      N.rightAction_bilinear.1
  let G : P ⟶ N := G₀
  obtain ⟨i₁⟩ := nonempty_unit_comp_iso_id z (P := P) (G := G) hψ hψl hψr hh₁
  obtain ⟨i₂⟩ := nonempty_associator_comp_iso_counit z (P := P) (G := G) hψ hψl hψr ha hh₂
  exact ⟨Bicategory.whiskerLeftIso h₁ (Bicategory.whiskerLeftIso a' i₂.symm ≪≫
    (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso κ G ≪≫
      Bicategory.leftUnitor G) ≪≫ i₁⟩

end Zigzag

end Published3.Links.FiniteAdjunctions
