import Canon.Lemmas.LanglandsSatake.Fibre.TransportReadings
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SlicePullback

/-!
# The transport of a pair from its fibres at two points

Let the family of one object have fibres at two points, carried by products to fibres of the family
of pairs.  An exchange at the first point carrying the classes of the sources, a class of the fibre
of the product with bijective restriction there, and products at the second point give the
transport of the pair with its readings.

## Main results

* `LanglandsSatake.PairingWindows.exists_pairTransport_of_slices`: the transport of a pair with
  its readings.
* `LanglandsSatake.PairingWindows.exists_pairTransport_of_cuts`: the same from fibres whose classes
  are cuts followed by isomorphisms.
-/

noncomputable section

universe t w v v' v'' u u' u''

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory

open scoped TensorProduct

namespace SatakePackage.LanglandsSatake.PairingWindows

open _root_.LanglandsSatake

open SatakePackage

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
  {N : AssociatorSystem E} {U : PointProducts N} {C : Type u''} [Category.{v''} C]
  [MonoidalCategory C] (W : PairingWindows U C) {k : Type t} [Field k] [∀ P, Linear k (M P)]
  [∀ {P Q : V} (f : P ⟶ Q), Functor.Linear k (Φ.pull f)]
  [∀ {P Q : V} (A : M P), Functor.Linear k ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear k ((E.ext P Q).flip.obj B)]
  {F : C ⥤ ModuleCat.{t} k}
  {bottom : ∀ A b, F.obj A →ₗ[k] W.cl k A 0 b} {A B : C} {b c : ℕ}
  {T T₁ WS W₁ : V} {X X' : M T} {X₁ X₁' : M T₁}
  (F₀ : FactorFibre.{t, w} k X X' ((Φ.pull (U.terminal.from (W.space b c))).obj U.O)
    (W.obj A b c)) (F₁ : FactorFibre.{t, w} k X X' X₁ X₁')
  (h₁ : ∀ n, Function.Surjective fun x : Ext.{w} X X' n => x.comp F₁.cls (add_comm n 1))
  (source : F.obj A →ₗ[k] ∀ n, Ext.{w} X₁ X₁' n)
  (P₀ : ProductFibre.{t, w} k (E.ext T (W.space 0 b)) (E.ext (W.space b c) (W.space 0 b)) F₀
    ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O) (W.obj B 0 b))
  (P₁ : ProductFibre.{t, w} k (E.ext T (W.space 0 b)) (E.ext T₁ (W.space 0 b)) F₁
    ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O) (W.obj B 0 b))
  -- the family of the product
  {OL L : M WS} {ON N₁ : M W₁} (L₁ : FactorFibre.{t, w} k OL L ON N₁)
  (i : M (W.space 0 c) ⥤ M WS) [i.Additive] [i.Linear k] [PreservesFiniteLimits i]
  [PreservesFiniteColimits i]
  (γ : Ext.{w} OL (i.obj ((Φ.pull (U.terminal.from (W.space 0 c))).obj U.O)) 1)
  (hγ : ∀ n, Function.Bijective (gysinClass i γ (N := W.obj (A ⊗ B) 0 c) (m := n) rfl))
  (G : M WS ⥤ M ((E.tensor.obj T).obj (W.space 0 b))) [G.Additive] [G.Linear k]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (θ : i ⋙ G ⟶ Φ.pull (W.mult 0 b c) ⋙ P₀.push)
  (Ψ : ∀ n, Ext.{w} (G.obj L) (((E.ext T (W.space 0 b)).obj X').obj (W.obj B 0 b)) n)
  (cls : Ext.{w} L (i.obj (W.obj (A ⊗ B) 0 c)) 1)

set_option maxHeartbeats 800000 in
-- the classes of the two fibres are compared on products
/-- **The transport of a pair from its fibres at two points, with its two readings.** -/
theorem exists_pairTransport_of_slices
    (hθ : ∀ v : ((E.ext (W.space b c) (W.space 0 b)).obj
        ((Φ.pull (U.terminal.from (W.space b c))).obj U.O)).obj
          ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O) ⟶
        (Φ.pull (W.mult 0 b c)).obj ((Φ.pull (U.terminal.from (W.space 0 c))).obj U.O), IsIso v →
      ∃ u : ((E.ext T (W.space 0 b)).obj X).obj ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O) ⟶
          G.obj OL, IsIso u ∧
        ((F₀.γ.mapExactFunctor ((E.ext T (W.space 0 b)).flip.obj _)).comp
            (Ext.mk₀ ((P₀.exchange.app _).app _)) (add_zero 1)).comp
            (Ext.mk₀ (P₀.push.map v)) (add_zero 1) =
          (Ext.mk₀ u).comp ((γ.mapExactFunctor G).comp (Ext.mk₀ (θ.app _)) (add_zero 1))
            (zero_add 1))
    (hΨ : ∀ n, (Ψ n).comp (P₀.cls (W.obj B 0 b)) (add_comm n 1) =
      ((cls.mapExactFunctor G).comp (Ext.mk₀ (θ.app _)) (add_zero 1)).comp
        ((W.psi A B 0 b c n).mapExactFunctor P₀.push) rfl)
    (hcls : Function.Bijective (fibreRestrict k i hγ cls))
    (hiota : IsIso (U.iota (W.space b c) (W.space 0 b)))
    (hcomp : IsIso ((Φ.compMap (W.mult 0 b c) (U.terminal.from (W.space 0 c))
      (U.terminal.from _) (U.terminal.hom_ext _ _)).app U.O))
    (hB : Function.Bijective (bottom B b)) (hAB : Function.Bijective (bottom (A ⊗ B) c))
    (hP₀ : ∀ n, Function.Injective fun x : Ext.{w} (((E.ext _ _).obj X).obj
      ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O))
      (((E.ext _ _).obj X').obj (W.obj B 0 b)) n =>
        x.comp (P₀.cls (W.obj B 0 b)) (add_comm n 1))
    (hP₁ : ∀ n, Function.Injective fun x : Ext.{w} (((E.ext _ _).obj X).obj
      ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O))
      (((E.ext _ _).obj X').obj (W.obj B 0 b)) n =>
        x.comp (P₁.cls (W.obj B 0 b)) (add_comm n 1))
    (hL₁ : Function.Bijective L₁.restrict)
    (kunneth : F.obj A ⊗[k] F.obj B ≃ₗ[k] ∀ n, Ext.{w} ON N₁ n)
    (hmoved : Function.Injective fun x : ∀ n, Ext.{w} OL L n => gradedComp (gradedMap G x) Ψ)
    -- the products at the second point
    {Good : ((∀ n, Ext.{w} ON N₁ n) → F.obj A ⊗[k] F.obj B) → Prop}
    (hproducts : ∀ u : ((E.ext T (W.space 0 b)).obj X).obj
        ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O) ⟶ G.obj OL, IsIso u →
      ∃ φ, Good φ ∧ ∀ ξ z,
        (∀ n, (gradedPre u (gradedComp (gradedMap G ξ) Ψ) n).comp (P₁.cls (W.obj B 0 b))
            (add_comm n 1) =
          gysinClass P₁.push ((F₁.γ.mapExactFunctor ((E.ext T (W.space 0 b)).flip.obj _)).comp
            (Ext.mk₀ ((P₁.exchange.app X₁).app _)) (add_zero 1)) (m := n) rfl (z n)) →
        z = TensorProduct.lift ((productClasses k (E.ext T₁ (W.space 0 b)) X₁ X₁' _ _).compl₂
          (bottom B b)) (source.rTensor (F.obj B) (φ (L₁.restrict ξ)))) :
    ∃ φ, Good φ ∧ ∃ e : F.obj (A ⊗ B) ≃ₗ[k] ∀ n, Ext.{w} OL L n,
      (∀ x, fibreRestrict k i hγ cls (e x) = bottom (A ⊗ B) c x) ∧
      ∃ S : PairTransport (factorTransport k F₀ F₁ h₁ source)
        (W.bottomBox k bottom A B b c) (W.pair k A B 0 b c ∘ₗ bottom (A ⊗ B) c),
        (∀ x, S.res₀ (S.family x) = W.pair k A B 0 b c (bottom (A ⊗ B) c x)) ∧
          ∀ x, S.res₁ (S.family x) =
            S.box₁ (source.rTensor (F.obj B) (φ (L₁.restrict (e x)))) := by
  let v := inv (U.iota (W.space b c) (W.space 0 b)) ≫
    (Φ.compMap (W.mult 0 b c) (U.terminal.from (W.space 0 c))
      (U.terminal.from _) (U.terminal.hom_ext _ _)).app U.O
  obtain ⟨u, hu, huv⟩ := hθ v inferInstance
  obtain ⟨φ, hφ, hprod⟩ := hproducts u hu
  let e := LinearEquiv.ofBijective _ hAB ≪≫ₗ (LinearEquiv.ofBijective _ hcls).symm
  have he : ∀ x, fibreRestrict k i hγ cls (e x) = bottom (A ⊗ B) c x := fun x =>
    (LinearEquiv.ofBijective _ hcls).apply_symm_apply _
  refine ⟨φ, hφ, e, he, ?_⟩
  refine W.exists_pairTransport_readings F₀ F₁ h₁ source P₀ P₁
    { push := i, γ := γ, gysin_bijective := hγ, cls := cls }
    G θ (fun n => bijective_gysinClass_of_precomp _ _ _ u v huv rfl (P₀.gysin_bijective n)) Ψ hΨ
    u v (IsIso.hom_inv_id_assoc _ _) huv hiota hB hP₀ hP₁ e he
    (fun x y hxy => hmoved ?_) L₁.restrict φ (fun ξ => hprod ξ _ fun n => ?_) ?_
  · have h' := congrArg (gradedPre (inv u)) hxy
    simpa [gradedPre_gradedPre, gradedPre_id] using h'
  · exact (gysinClass_fibreRestrict k _ P₁.gysin_bijective (P₁.cls _) _ n).symm
  · exact ((kunneth ≪≫ₗ (LinearEquiv.ofBijective _ hL₁).symm ≪≫ₗ e.symm).finrank_eq).le

section Cuts

variable
  -- the slices of the two families
  {G₀ : M ((E.tensor.obj (W.space b c)).obj (W.space 0 b)) ⥤
    M ((E.tensor.obj T).obj (W.space 0 b))}
  {G₁ : M ((E.tensor.obj T₁).obj (W.space 0 b)) ⥤ M ((E.tensor.obj T).obj (W.space 0 b))}
  {C₀ C₁ : M ((E.tensor.obj T).obj (W.space 0 b)) ⥤ M ((E.tensor.obj T).obj (W.space 0 b))}
  [(G₀ ⋙ C₀).Additive] [(G₀ ⋙ C₀).Linear k] [PreservesFiniteLimits (G₀ ⋙ C₀)]
  [PreservesFiniteColimits (G₀ ⋙ C₀)] [(G₁ ⋙ C₁).Additive] [(G₁ ⋙ C₁).Linear k]
  [PreservesFiniteLimits (G₁ ⋙ C₁)] [PreservesFiniteColimits (G₁ ⋙ C₁)]
  (c₀ : ∀ X, Ext.{w} X (C₀.obj X) 1) (c₁ : ∀ X, Ext.{w} X (C₁.obj X) 1)

omit [(G₀ ⋙ C₀).Linear k] [(G₁ ⋙ C₁).Linear k] in
set_option maxHeartbeats 800000 in
-- the classes of the two fibres are compared on products
/-- **The transport of a pair from fibres whose classes are cuts followed by isomorphisms.** -/
theorem exists_pairTransport_of_cuts
    (hfib₀ : ∃ P : ProductFibre.{t, w} k (E.ext T (W.space 0 b))
        (E.ext (W.space b c) (W.space 0 b)) F₀
        ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O) (W.obj B 0 b),
      P.push = G₀ ⋙ C₀ ∧
      (∀ n, Function.Injective fun x : Ext.{w} (((E.ext _ _).obj X).obj
        ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O))
        (((E.ext _ _).obj X').obj (W.obj B 0 b)) n =>
          x.comp (P.cls (W.obj B 0 b)) (add_comm n 1)) ∧
      (∃ a : ((E.ext T (W.space 0 b)).obj X).obj
          ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O) ⟶
        G₀.obj (((E.ext (W.space b c) (W.space 0 b)).obj
          ((Φ.pull (U.terminal.from (W.space b c))).obj U.O)).obj
            ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O)),
        IsIso a ∧ HEq ((F₀.γ.mapExactFunctor ((E.ext T (W.space 0 b)).flip.obj _)).comp
            (Ext.mk₀ ((P.exchange.app _).app ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O)))
              (add_zero 1))
          ((Ext.mk₀ a).comp (c₀ _) (zero_add 1))) ∧
      ∃ b' : C₀.obj (((E.ext T (W.space 0 b)).obj X').obj (W.obj B 0 b)) ⟶
          (G₀ ⋙ C₀).obj (((E.ext (W.space b c) (W.space 0 b)).obj (W.obj A b c)).obj
            (W.obj B 0 b)),
        IsIso b' ∧ HEq (P.cls (W.obj B 0 b))
          ((c₀ _).comp (Ext.mk₀ b') (add_zero 1)))
    (hfib₁ : ∃ P : ProductFibre.{t, w} k (E.ext T (W.space 0 b))
        (E.ext T₁ (W.space 0 b)) F₁
        ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O) (W.obj B 0 b),
      P.push = G₁ ⋙ C₁ ∧
      (∀ n, Function.Injective fun x : Ext.{w} (((E.ext _ _).obj X).obj
        ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O))
        (((E.ext _ _).obj X').obj (W.obj B 0 b)) n =>
          x.comp (P.cls (W.obj B 0 b)) (add_comm n 1)) ∧
      (∃ a : ((E.ext T (W.space 0 b)).obj X).obj
          ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O) ⟶
        G₁.obj (((E.ext T₁ (W.space 0 b)).obj X₁).obj
            ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O)),
        IsIso a ∧ HEq ((F₁.γ.mapExactFunctor ((E.ext T (W.space 0 b)).flip.obj _)).comp
            (Ext.mk₀ ((P.exchange.app X₁).app ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O)))
              (add_zero 1))
          ((Ext.mk₀ a).comp (c₁ _) (zero_add 1))) ∧
      ∃ b' : C₁.obj (((E.ext T (W.space 0 b)).obj X').obj (W.obj B 0 b)) ⟶
          (G₁ ⋙ C₁).obj (((E.ext T₁ (W.space 0 b)).obj X₁').obj (W.obj B 0 b)),
        IsIso b' ∧ HEq (P.cls (W.obj B 0 b))
          ((c₁ _).comp (Ext.mk₀ b') (add_zero 1)))
    (θ : i ⋙ G ⟶ Φ.pull (W.mult 0 b c) ⋙ G₀ ⋙ C₀)
    (hθ : ∀ (a : ((E.ext T (W.space 0 b)).obj X).obj
          ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O) ⟶
        G₀.obj (((E.ext (W.space b c) (W.space 0 b)).obj
          ((Φ.pull (U.terminal.from (W.space b c))).obj U.O)).obj
            ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O)))
      (v : ((E.ext (W.space b c) (W.space 0 b)).obj
          ((Φ.pull (U.terminal.from (W.space b c))).obj U.O)).obj
            ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O) ⟶
        (Φ.pull (W.mult 0 b c)).obj ((Φ.pull (U.terminal.from (W.space 0 c))).obj U.O)),
      IsIso a → IsIso v →
      ∃ u : ((E.ext T (W.space 0 b)).obj X).obj ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O) ⟶
          G.obj OL, IsIso u ∧
        ((Ext.mk₀ a).comp (c₀ _) (zero_add 1)).comp (Ext.mk₀ ((G₀ ⋙ C₀).map v)) (add_zero 1) =
          (Ext.mk₀ u).comp ((γ.mapExactFunctor G).comp (Ext.mk₀ (θ.app _)) (add_zero 1))
            (zero_add 1))
    {GoodCls : Ext.{w} L (i.obj (W.obj (A ⊗ B) 0 c)) 1 → Prop}
    (hcls : ∀ b' : C₀.obj (((E.ext T (W.space 0 b)).obj X').obj (W.obj B 0 b)) ⟶
        (G₀ ⋙ C₀).obj (((E.ext (W.space b c) (W.space 0 b)).obj (W.obj A b c)).obj
          (W.obj B 0 b)), IsIso b' →
      ∃ cls, GoodCls cls ∧
        (∀ n, (Ψ n).comp ((c₀ _).comp (Ext.mk₀ b') (add_zero 1)) (add_comm n 1) =
          ((cls.mapExactFunctor G).comp (Ext.mk₀ (θ.app _)) (add_zero 1)).comp
            ((W.psi A B 0 b c n).mapExactFunctor (G₀ ⋙ C₀)) rfl) ∧
        Function.Bijective (fibreRestrict k i hγ cls))
    (hiota : IsIso (U.iota (W.space b c) (W.space 0 b)))
    (hcomp : IsIso ((Φ.compMap (W.mult 0 b c) (U.terminal.from (W.space 0 c))
      (U.terminal.from _) (U.terminal.hom_ext _ _)).app U.O))
    (hB : Function.Bijective (bottom B b)) (hAB : Function.Bijective (bottom (A ⊗ B) c))
    (hL₁ : Function.Bijective L₁.restrict)
    (kunneth : F.obj A ⊗[k] F.obj B ≃ₗ[k] ∀ n, Ext.{w} ON N₁ n)
    (hmoved : Function.Injective fun x : ∀ n, Ext.{w} OL L n => gradedComp (gradedMap G x) Ψ)
    {Good : ((∀ n, Ext.{w} ON N₁ n) → F.obj A ⊗[k] F.obj B) → Prop}
    (hproducts : ∀ (u : ((E.ext T (W.space 0 b)).obj X).obj
          ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O) ⟶ G.obj OL)
      (a : ((E.ext T (W.space 0 b)).obj X).obj
          ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O) ⟶
        G₁.obj (((E.ext T₁ (W.space 0 b)).obj X₁).obj
            ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O)))
      (b' : C₁.obj (((E.ext T (W.space 0 b)).obj X').obj (W.obj B 0 b)) ⟶
          (G₁ ⋙ C₁).obj (((E.ext T₁ (W.space 0 b)).obj X₁').obj (W.obj B 0 b))),
      IsIso u → IsIso a → IsIso b' →
      ∃ φ, Good φ ∧ ∀ ξ z,
        (∀ n, (gradedPre u (gradedComp (gradedMap G ξ) Ψ) n).comp
            ((c₁ _).comp (Ext.mk₀ b') (add_zero 1)) (add_comm n 1) =
          gysinClass (G₁ ⋙ C₁) ((Ext.mk₀ a).comp (c₁ _) (zero_add 1)) (m := n) rfl (z n)) →
        z = TensorProduct.lift ((productClasses k (E.ext T₁ (W.space 0 b)) X₁ X₁' _ _).compl₂
          (bottom B b)) (source.rTensor (F.obj B) (φ (L₁.restrict ξ)))) :
    ∃ φ, Good φ ∧ ∃ cls, GoodCls cls ∧ ∃ e : F.obj (A ⊗ B) ≃ₗ[k] ∀ n, Ext.{w} OL L n,
      (∀ x, fibreRestrict k i hγ cls (e x) = bottom (A ⊗ B) c x) ∧
      ∃ S : PairTransport (factorTransport k F₀ F₁ h₁ source)
        (W.bottomBox k bottom A B b c) (W.pair k A B 0 b c ∘ₗ bottom (A ⊗ B) c),
        (∀ x, S.res₀ (S.family x) = W.pair k A B 0 b c (bottom (A ⊗ B) c x)) ∧
          ∀ x, S.res₁ (S.family x) =
            S.box₁ (source.rTensor (F.obj B) (φ (L₁.restrict (e x)))) := by
  obtain ⟨⟨J₀, ex₀, gy₀, cls₀, carry₀, sign₀⟩, hJ₀, hinj₀, ⟨a₀, ha₀, hc₀⟩, b₀, hb₀, he₀⟩ := hfib₀
  obtain ⟨⟨J₁, ex₁, gy₁, cls₁, carry₁, sign₁⟩, hJ₁, hinj₁, ⟨a₁, ha₁, hc₁⟩, b₁, hb₁, he₁⟩ := hfib₁
  dsimp only at hJ₀ hJ₁ hc₀ hc₁ he₀ he₁
  subst hJ₀ hJ₁
  obtain ⟨cls, hgood, hΨ, hbij⟩ := hcls b₀ hb₀
  obtain ⟨φ, hφ, hS⟩ := W.exists_pairTransport_of_slices F₀ F₁ h₁ source
    { push := _, exchange := ex₀, gysin_bijective := gy₀, cls := cls₀, carry := carry₀,
      sign := sign₀ }
    { push := _, exchange := ex₁, gysin_bijective := gy₁, cls := cls₁, carry := carry₁,
      sign := sign₁ }
    L₁ i γ hγ G θ Ψ cls
    (fun v hv => by dsimp only; rw [eq_of_heq hc₀]; exact hθ a₀ v ha₀ hv)
    (fun n => by dsimp only; rw [eq_of_heq he₀]; exact hΨ n) hbij hiota hcomp hB hAB hinj₀ hinj₁ hL₁
        kunneth
    hmoved (Good := Good) fun u hu => by
      dsimp only
      rw [eq_of_heq hc₁, eq_of_heq he₁]
      exact hproducts u a₁ b₁ hu ha₁ hb₁
  exact ⟨φ, hφ, cls, hgood, hS⟩

end Cuts

end SatakePackage.LanglandsSatake.PairingWindows

end
