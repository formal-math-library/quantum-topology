import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageBundled
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Descent
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Multilinear

/-!
# Composites of composites in a collage

In a collage, if composition over `x ≤ y ≤ z`, over `y ≤ z ≤ e` and over `x ≤ z ≤ e` exhibits
relative tensor products, then so does composition over `x ≤ y ≤ e`: relative tensor products are
associative.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Definition 2.2.16.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon.Collage

universe w

variable {k : Type w} [Field k] {P : Type} [Preorder P] (B : Collage k P)

attribute [local instance] monoidal leftAction rightAction bimoduleCategory

section Square

universe v u v' u'

variable {X : Type u} [Category.{v} X] {L : Type u'} [Category.{v'} L] {G H : X ⥤ L}

theorem square_comp {p q r : X} {f : p ⟶ q} {g : q ⟶ r} {t : G.obj p ⟶ H.obj p}
    {t' : G.obj q ⟶ H.obj q} {t'' : G.obj r ⟶ H.obj r}
    (h : G.map f ≫ t' = t ≫ H.map f) (h' : G.map g ≫ t'' = t' ≫ H.map g) :
    G.map (f ≫ g) ≫ t'' = t ≫ H.map (f ≫ g) := by
  rw [G.map_comp, H.map_comp, Category.assoc, h', reassoc_of% h]

theorem square_inv {p q : X} {e : p ≅ q} {t : G.obj p ⟶ H.obj p} {t' : G.obj q ⟶ H.obj q}
    (h : G.map e.hom ≫ t' = t ≫ H.map e.hom) : G.map e.inv ≫ t = t' ≫ H.map e.inv := by
  rw [← cancel_mono (H.map e.hom), Category.assoc, ← h]
  simp

/-- A family carried along an isomorphism. -/
def conjFamily {p q : X} (e : p ≅ q) (t : G.obj q ⟶ H.obj q) : G.obj p ⟶ H.obj p :=
  G.map e.hom ≫ t ≫ H.map e.inv

theorem conjFamily_square {p q : X} (e : p ≅ q) (t : G.obj q ⟶ H.obj q) :
    G.map e.hom ≫ t = conjFamily e t ≫ H.map e.hom := by
  simp [conjFamily]

theorem conjFamily_natural {p q p' q' : X} (e : p ≅ q) (e' : p' ≅ q') {f : p ⟶ p'} {g : q ⟶ q'}
    (hfg : f ≫ e'.hom = e.hom ≫ g) {t : G.obj q ⟶ H.obj q} {t' : G.obj q' ⟶ H.obj q'}
    (h : G.map g ≫ t' = t ≫ H.map g) :
    G.map f ≫ conjFamily e' t' = conjFamily e t ≫ H.map f := by
  have := square_comp (square_comp (conjFamily_square e t) h) (square_inv (conjFamily_square e' t'))
  rwa [← hfg, Category.assoc, e'.hom_inv_id, Category.comp_id] at this

end Square

variable {B} {x y z e : P} {h₁ : x ≤ y} {h₂ : y ≤ z} {h₃ : z ≤ e}

theorem postcomp_faithful_of_through (hμ : (B.balanced h₁ h₂).IsRelativeTensor)
    (hR : (B.balanced (h₁.trans h₂) h₃).IsRelativeTensor) (L : Type w) [Category.{w} L]
    [Abelian L] [Linear k L] :
    ((B.balanced h₁ (h₂.trans h₃)).postcomp L).Faithful where
  map_injective {G H} η θ h := by
    refine ObjectProperty.hom_ext _ (hR.natTrans_ext G.property H.property fun V n ↦ ?_)
    refine hμ.hom_ext ((B.rightExactLinear_right (h₁.trans h₂) h₃ n).comp G.property)
      ((B.rightExactLinear_right (h₁.trans h₂) h₃ n).comp H.property)
      (fun V ↦ η.hom.app (B.mul (h₁.trans h₂) h₃ V n))
      (fun V ↦ θ.hom.app (B.mul (h₁.trans h₂) h₃ V n))
      (fun _ ↦ η.hom.naturality _) (fun _ ↦ θ.hom.naturality _) (fun X W ↦ ?_) V
    have h' := congrArg (fun t ↦ (t.toNatTrans.app X).app (B.mul h₂ h₃ W n)) h
    change η.hom.app (B.mul h₁ (h₂.trans h₃) X (B.mul h₂ h₃ W n)) =
      θ.hom.app (B.mul h₁ (h₂.trans h₃) X (B.mul h₂ h₃ W n)) at h'
    change η.hom.app (B.mul (h₁.trans h₂) h₃ (B.mul h₁ h₂ X W) n) =
      θ.hom.app (B.mul (h₁.trans h₂) h₃ (B.mul h₁ h₂ X W) n)
    rw [← cancel_mono (H.obj.map (B.assoc h₁ h₂ h₃ X W n).hom), ← η.hom.naturality,
      ← θ.hom.naturality, h']

theorem postcomp_full_of_through (hμ : (B.balanced h₁ h₂).IsRelativeTensor)
    (hU : (B.balanced h₂ h₃).IsRelativeTensor)
    (hR : (B.balanced (h₁.trans h₂) h₃).IsRelativeTensor) (L : Type w) [Category.{w} L]
    [Abelian L] [Linear k L] :
    ((B.balanced h₁ (h₂.trans h₃)).postcomp L).Full where
  map_surjective {G H} τ := by
    let h₁₂ := h₁.trans h₂
    let h₂₃ := h₂.trans h₃
    let t (X : B.Cell x y h₁) (Z : B.Cell y e h₂₃) :
        G.obj.obj (B.mul h₁ h₂₃ X Z) ⟶ H.obj.obj (B.mul h₁ h₂₃ X Z) :=
      (τ.toNatTrans.app X).app Z
    have tL : ∀ {X X' : B.Cell x y h₁} (f : X ⟶ X') (Z : B.Cell y e h₂₃),
        G.obj.map (B.mulRight h₁ h₂₃ f Z) ≫ t X' Z = t X Z ≫ H.obj.map (B.mulRight h₁ h₂₃ f Z) :=
      fun f Z ↦ NatTrans.congr_app (τ.toNatTrans.naturality f) Z
    have tR : ∀ (X : B.Cell x y h₁) {Z Z' : B.Cell y e h₂₃} (g : Z ⟶ Z'),
        G.obj.map (B.mulLeft h₁ h₂₃ X g) ≫ t X Z' = t X Z ≫ H.obj.map (B.mulLeft h₁ h₂₃ X g) :=
      fun X _ _ g ↦ (τ.toNatTrans.app X).naturality g
    have tB : ∀ (X : B.Cell x y h₁) (a : B.Cell y y le_rfl) (Z : B.Cell y e h₂₃),
        G.obj.map (B.assoc h₁ le_rfl h₂₃ X a Z).hom ≫ t X (B.mul le_rfl h₂₃ a Z) =
          t (B.mul h₁ le_rfl X a) Z ≫ H.obj.map (B.assoc h₁ le_rfl h₂₃ X a Z).hom :=
      fun X a Z ↦ τ.comm X a Z
    let φ (n : B.Cell z e h₃) (X : B.Cell x y h₁) (W : B.Cell y z h₂) :
        G.obj.obj (B.mul h₁₂ h₃ (B.mul h₁ h₂ X W) n) ⟶
          H.obj.obj (B.mul h₁₂ h₃ (B.mul h₁ h₂ X W) n) :=
      conjFamily (B.assoc h₁ h₂ h₃ X W n) (t X (B.mul h₂ h₃ W n))
    obtain ⟨α, hα⟩ := hμ.exists_familyTrans
      (Φ := (B.comp h₁₂ h₃).flip ⋙ (Functor.whiskeringRight _ _ L).obj G.obj)
      (Ψ := (B.comp h₁₂ h₃).flip ⋙ (Functor.whiskeringRight _ _ L).obj H.obj)
      (fun n ↦ (B.rightExactLinear_right h₁₂ h₃ n).comp G.property)
      (fun n ↦ (B.rightExactLinear_right h₁₂ h₃ n).comp H.property)
      φ
      (fun u X W ↦ conjFamily_natural _ _ (B.assoc_naturality_right h₁ h₂ h₃ X W u)
        (tR X (B.mulLeft h₂ h₃ W u)))
      (fun n _ _ f W ↦ conjFamily_natural _ _ (B.assoc_naturality_left h₁ h₂ h₃ f W n)
        (tL f _))
      (fun n X _ _ g ↦ conjFamily_natural _ _ (B.assoc_naturality_middle h₁ h₂ h₃ X g n)
        (tR X _))
      (fun n X a W ↦ conjFamily_natural (B.assoc (h₁.trans le_rfl) h₂ h₃ (B.mul h₁ le_rfl X a) W n)
        (B.assoc h₁ (le_rfl.trans h₂) h₃ X (B.mul le_rfl h₂ a W) n)
        (g := (B.assoc h₁ le_rfl h₂₃ X a (B.mul h₂ h₃ W n)).hom ≫
          B.mulLeft h₁ h₂₃ X (B.assoc le_rfl h₂ h₃ a W n).inv)
        (by
          change B.mulRight h₁₂ h₃ (B.assoc h₁ le_rfl h₂ X a W).hom n ≫
              (B.assoc h₁ (le_rfl.trans h₂) h₃ X (B.mul le_rfl h₂ a W) n).hom = _
          have p := B.pentagon h₁ le_rfl h₂ h₃ X a W n
          rw [← reassoc_of% p]
          simp [mulLeft])
        (square_comp (tB X a (B.mul h₂ h₃ W n)) (tR X _)))
    let ψ (V : B.Cell x z h₁₂) (n : B.Cell z e h₃) :
        G.obj.obj (B.mul h₁₂ h₃ V n) ⟶ H.obj.obj (B.mul h₁₂ h₃ V n) := (α.app n).app V
    have ψL : ∀ {V V' : B.Cell x z h₁₂} (f : V ⟶ V') (n : B.Cell z e h₃),
        G.obj.map (B.mulRight h₁₂ h₃ f n) ≫ ψ V' n = ψ V n ≫ H.obj.map (B.mulRight h₁₂ h₃ f n) :=
      fun f n ↦ (α.app n).naturality f
    have ψR : ∀ (V : B.Cell x z h₁₂) {n n' : B.Cell z e h₃} (g : n ⟶ n'),
        G.obj.map (B.mulLeft h₁₂ h₃ V g) ≫ ψ V n' = ψ V n ≫ H.obj.map (B.mulLeft h₁₂ h₃ V g) :=
      fun V _ _ g ↦ NatTrans.congr_app (α.naturality g) V
    have hψ : ∀ X W n, G.obj.map (B.assoc h₁ h₂ h₃ X W n).hom ≫ t X (B.mul h₂ h₃ W n) =
        ψ (B.mul h₁ h₂ X W) n ≫ H.obj.map (B.assoc h₁ h₂ h₃ X W n).hom := fun X W n ↦ by
      rw [show ψ (B.mul h₁ h₂ X W) n = φ n X W from hα n X W]
      exact conjFamily_square _ _
    obtain ⟨η, hη⟩ := hR.exists_natTrans G.property H.property ψ (fun f n ↦ ψL f n)
      (fun V _ _ g ↦ ψR V g)
      (fun V c n ↦ by
        change G.obj.map (B.assoc h₁₂ le_rfl h₃ V c n).hom ≫ ψ V (B.mul le_rfl h₃ c n) =
          ψ (B.mul h₁₂ le_rfl V c) n ≫ H.obj.map (B.assoc h₁₂ le_rfl h₃ V c n).hom
        refine hμ.hom_ext
          ((B.rightExactLinear_right h₁₂ le_rfl c).comp
            ((B.rightExactLinear_right (h₁₂.trans le_rfl) h₃ n).comp G.property))
          ((B.rightExactLinear_right h₁₂ h₃ (B.mul le_rfl h₃ c n)).comp H.property)
          (fun V ↦ G.obj.map (B.assoc h₁₂ le_rfl h₃ V c n).hom ≫ ψ V (B.mul le_rfl h₃ c n))
          (fun V ↦ ψ (B.mul h₁₂ le_rfl V c) n ≫ H.obj.map (B.assoc h₁₂ le_rfl h₃ V c n).hom)
          (fun {V V'} f ↦ ?_) (fun {V V'} f ↦ ?_) (fun X W ↦ ?_) V
        · change G.obj.map (B.mulRight _ _ (B.mulRight _ _ f c) n) ≫ _ =
            (_ ≫ _) ≫ H.obj.map (B.mulRight h₁₂ h₃ f _)
          rw [Category.assoc, ← ψL f, ← G.obj.map_comp_assoc, ← G.obj.map_comp_assoc]
          exact congrArg (fun g ↦ G.obj.map g ≫ _) (B.assoc_naturality_left h₁₂ le_rfl h₃ f c n)
        · change G.obj.map (B.mulRight _ _ (B.mulRight _ _ f c) n) ≫ _ ≫ _ =
            (_ ≫ _) ≫ H.obj.map (B.mulRight h₁₂ h₃ f _)
          rw [reassoc_of% (ψL (B.mulRight h₁₂ le_rfl f c) n), Category.assoc, ← H.obj.map_comp,
            ← H.obj.map_comp]
          exact congrArg (fun g ↦ _ ≫ H.obj.map g) (B.assoc_naturality_left h₁₂ le_rfl h₃ f c n)
        · change G.obj.map (B.assoc h₁₂ le_rfl h₃ (B.mul h₁ h₂ X W) c n).hom ≫
              ψ (B.mul h₁ h₂ X W) (B.mul le_rfl h₃ c n) =
            ψ (B.mul h₁₂ le_rfl (B.mul h₁ h₂ X W) c) n ≫
              H.obj.map (B.assoc h₁₂ le_rfl h₃ (B.mul h₁ h₂ X W) c n).hom
          have key := square_comp (square_comp (square_comp
            (ψL (B.assoc h₁ h₂ le_rfl X W c).hom n) (hψ X (B.mul h₂ le_rfl W c) n).symm.symm)
            (tR X (B.assoc h₂ le_rfl h₃ W c n).hom))
            (square_inv (hψ X W (B.mul le_rfl h₃ c n)))
          have p := B.pentagon h₁ h₂ le_rfl h₃ X W c n
          simp only [Category.assoc] at key
          rw [reassoc_of% p, Iso.hom_inv_id, Category.comp_id] at key
          exact key)
    refine ⟨ObjectProperty.homMk η, ?_⟩
    ext X Z
    change η.app (B.mul h₁ h₂₃ X Z) = t X Z
    refine hU.hom_ext ((B.rightExactLinear_left h₁ h₂₃ X).comp G.property)
      ((B.rightExactLinear_left h₁ h₂₃ X).comp H.property)
      (fun Z ↦ η.app (B.mul h₁ h₂₃ X Z)) (fun Z ↦ t X Z)
      (fun g ↦ η.naturality _) (fun g ↦ tR X g) (fun W n ↦ ?_) Z
    change η.app (B.mul h₁ h₂₃ X (B.mul h₂ h₃ W n)) = t X (B.mul h₂ h₃ W n)
    rw [← cancel_epi (G.obj.map (B.assoc h₁ h₂ h₃ X W n).hom), η.naturality, hψ]
    exact congrArg (· ≫ _) (hη (B.mul h₁ h₂ X W) n)

section EssSurj

variable {L : Type w} [Category.{w} L] [Abelian L] [Linear k L] (h₂ h₃)
  (F : BalancedFunctor k (B.Cell y y le_rfl) (B.Cell x y h₁) (B.Cell y e (h₂.trans h₃)) L)

/-- The balancing of `F`, typed by the composition of the collage. -/
def balanceMul (X : B.Cell x y h₁) (a : B.Cell y y le_rfl) (Z : B.Cell y e (h₂.trans h₃)) :
    (F.toFunctor.obj (B.mul h₁ le_rfl X a)).obj Z ≅
      (F.toFunctor.obj X).obj (B.mul le_rfl (h₂.trans h₃) a Z) :=
  F.balance X a Z

theorem balanceMul_left {X X' : B.Cell x y h₁} (f : X ⟶ X') (a : B.Cell y y le_rfl)
    (Z : B.Cell y e (h₂.trans h₃)) :
    (F.toFunctor.map (B.mulRight h₁ le_rfl f a)).app Z ≫ (balanceMul h₂ h₃ F X' a Z).hom =
      (balanceMul h₂ h₃ F X a Z).hom ≫ (F.toFunctor.map f).app (B.mul le_rfl _ a Z) :=
  F.balance_naturality_left f a Z

theorem balanceMul_middle (X : B.Cell x y h₁) {a a' : B.Cell y y le_rfl} (g : a ⟶ a')
    (Z : B.Cell y e (h₂.trans h₃)) :
    (F.toFunctor.map (B.mulLeft h₁ le_rfl X g)).app Z ≫ (balanceMul h₂ h₃ F X a' Z).hom =
      (balanceMul h₂ h₃ F X a Z).hom ≫ (F.toFunctor.obj X).map (B.mulRight le_rfl _ g Z) :=
  F.balance_naturality_middle X g Z

theorem balanceMul_right (X : B.Cell x y h₁) (a : B.Cell y y le_rfl)
    {Z Z' : B.Cell y e (h₂.trans h₃)} (g : Z ⟶ Z') :
    (F.toFunctor.obj (B.mul h₁ le_rfl X a)).map g ≫ (balanceMul h₂ h₃ F X a Z').hom =
      (balanceMul h₂ h₃ F X a Z).hom ≫ (F.toFunctor.obj X).map (B.mulLeft le_rfl _ a g) :=
  F.balance_naturality_right X a g

theorem balanceMul_pentagon (X : B.Cell x y h₁) (a a' : B.Cell y y le_rfl)
    (Z : B.Cell y e (h₂.trans h₃)) :
    (balanceMul h₂ h₃ F X (B.mul le_rfl le_rfl a a') Z).hom ≫
        (F.toFunctor.obj X).map (B.assoc le_rfl le_rfl (h₂.trans h₃) a a' Z).hom =
      (F.toFunctor.map (B.assoc h₁ le_rfl le_rfl X a a').inv).app Z ≫
        (balanceMul h₂ h₃ F (B.mul h₁ le_rfl X a) a' Z).hom ≫
          (balanceMul h₂ h₃ F X a (B.mul le_rfl _ a' Z)).hom :=
  F.pentagon X a a' Z

theorem balanceMul_triangle (X : B.Cell x y h₁) (Z : B.Cell y e (h₂.trans h₃)) :
    (balanceMul h₂ h₃ F X (B.unit y) Z).hom ≫
        (F.toFunctor.obj X).map (B.lu (h₂.trans h₃) Z).hom =
      (F.toFunctor.map (B.ru h₁ X).hom).app Z :=
  F.triangle X Z

/-- A balanced functor restricted to composites with a fixed last factor. -/
def sliceBalanced (n : B.Cell z e h₃) :
    BalancedFunctor k (B.Cell y y le_rfl) (B.Cell x y h₁) (B.Cell y z h₂) L where
  toFunctor := F.toFunctor ⋙
    (Functor.whiskeringLeft _ _ L).obj ((B.comp h₂ h₃).flip.obj n)
  rightExactLinear_left X :=
    (B.rightExactLinear_right h₂ h₃ n).comp (F.rightExactLinear_left X)
  rightExactLinear_right W := F.rightExactLinear_right (B.mul h₂ h₃ W n)
  balance X a W := balanceMul h₂ h₃ F X a (B.mul h₂ h₃ W n) ≪≫
    (F.toFunctor.obj X).mapIso (B.assoc le_rfl h₂ h₃ a W n).symm
  balance_naturality_left {X X'} f a W := by
    change (F.toFunctor.map (B.mulRight h₁ le_rfl f a)).app (B.mul h₂ h₃ W n) ≫
        (balanceMul h₂ h₃ F X' a _).hom ≫
        (F.toFunctor.obj X').map (B.assoc le_rfl h₂ h₃ a W n).inv =
      ((balanceMul h₂ h₃ F X a _).hom ≫ (F.toFunctor.obj X).map (B.assoc le_rfl h₂ h₃ a W n).inv) ≫
        (F.toFunctor.map f).app (B.mul h₂ h₃ (B.mul le_rfl h₂ a W) n)
    erw [reassoc_of% (balanceMul_left h₂ h₃ F f a (B.mul h₂ h₃ W n)), Category.assoc,
      (F.toFunctor.map f).naturality]
  balance_naturality_middle X {a a'} g W := by
    change (F.toFunctor.map (B.mulLeft h₁ le_rfl X g)).app (B.mul h₂ h₃ W n) ≫
        (balanceMul h₂ h₃ F X a' _).hom ≫
        (F.toFunctor.obj X).map (B.assoc le_rfl h₂ h₃ a' W n).inv =
      ((balanceMul h₂ h₃ F X a _).hom ≫ (F.toFunctor.obj X).map (B.assoc le_rfl h₂ h₃ a W n).inv) ≫
        (F.toFunctor.obj X).map (B.mulRight h₂ h₃ (B.mulRight le_rfl h₂ g W) n)
    rw [reassoc_of% (balanceMul_middle h₂ h₃ F X g (B.mul h₂ h₃ W n)), Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (fun q ↦ _ ≫ (F.toFunctor.obj X).map q) ?_
    refine (Iso.eq_inv_comp _).mpr ?_
    refine (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).mpr ?_)
    exact (B.assoc_naturality_left le_rfl h₂ h₃ g W n).symm
  balance_naturality_right X a {W W'} g := by
    change (F.toFunctor.obj (B.mul h₁ le_rfl X a)).map (B.mulRight h₂ h₃ g n) ≫
        (balanceMul h₂ h₃ F X a _).hom ≫
        (F.toFunctor.obj X).map (B.assoc le_rfl h₂ h₃ a W' n).inv =
      ((balanceMul h₂ h₃ F X a _).hom ≫ (F.toFunctor.obj X).map (B.assoc le_rfl h₂ h₃ a W n).inv) ≫
        (F.toFunctor.obj X).map (B.mulRight h₂ h₃ (B.mulLeft le_rfl h₂ a g) n)
    rw [reassoc_of% (balanceMul_right h₂ h₃ F X a (B.mulRight h₂ h₃ g n)), Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (fun q ↦ _ ≫ (F.toFunctor.obj X).map q) ?_
    refine (Iso.eq_inv_comp _).mpr ?_
    refine (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).mpr ?_)
    exact (B.assoc_naturality_middle le_rfl h₂ h₃ a g n).symm
  pentagon X a a' W := by
    let Z := B.mul h₂ h₃ W n
    have p := balanceMul_pentagon h₂ h₃ F X a a' Z
    have q := B.pentagon le_rfl le_rfl h₂ h₃ a a' W n
    have n₁ := balanceMul_right h₂ h₃ F X a (B.assoc le_rfl h₂ h₃ a' W n).inv
    change ((balanceMul h₂ h₃ F X (B.mul le_rfl le_rfl a a') Z).hom ≫
          (F.toFunctor.obj X).map (B.assoc (le_rfl.trans le_rfl) h₂ h₃
              (B.mul le_rfl le_rfl a a') W n).inv) ≫
          (F.toFunctor.obj X).map (B.mulRight h₂ h₃ (B.assoc le_rfl le_rfl h₂ a a' W).hom n) =
      (F.toFunctor.map (B.assoc h₁ le_rfl le_rfl X a a').inv).app Z ≫
        ((balanceMul h₂ h₃ F (B.mul h₁ le_rfl X a) a' Z).hom ≫
            (F.toFunctor.obj (B.mul h₁ le_rfl X a)).map (B.assoc le_rfl h₂ h₃ a' W n).inv) ≫
          (balanceMul h₂ h₃ F X a (B.mul h₂ h₃ (B.mul le_rfl h₂ a' W) n)).hom ≫
            (F.toFunctor.obj X).map (B.assoc le_rfl h₂ h₃ a (B.mul le_rfl h₂ a' W) n).inv
    simp only [Category.assoc]
    erw [reassoc_of% n₁, ← Functor.map_comp, ← Functor.map_comp, ← reassoc_of% p,
      ← Functor.map_comp]
    refine congrArg (fun q ↦ (balanceMul h₂ h₃ F X (B.mul le_rfl le_rfl a a') Z).hom ≫
        (F.toFunctor.obj X).map q) ?_
    refine (Iso.inv_comp_eq _).mpr ?_
    rw [← reassoc_of% q]
    simp [mulLeft]
  triangle X W := by
    change ((balanceMul h₂ h₃ F X (B.unit y) (B.mul h₂ h₃ W n)).hom ≫
          (F.toFunctor.obj X).map (B.assoc le_rfl h₂ h₃ (B.unit y) W n).inv) ≫
          (F.toFunctor.obj X).map (B.mulRight h₂ h₃ (B.lu h₂ W).hom n) =
      (F.toFunctor.map (B.ru h₁ X).hom).app (B.mul h₂ h₃ W n)
    erw [Category.assoc, ← Functor.map_comp, ← B.assoc_lu, Iso.inv_hom_id_assoc]
    exact balanceMul_triangle h₂ h₃ F X (B.mul h₂ h₃ W n)

/-- A balanced functor restricted to composites, as a family balanced on both sides. -/
def sliceFamily : RightBalancedFamily k (B.Cell y y le_rfl) (B.Cell z z le_rfl)
    (B.Cell x y h₁) (B.Cell y z h₂) (B.Cell z e h₃) L where
  toFamily :=
    { obj := sliceBalanced h₂ h₃ F
      map := fun {n n'} u ↦
        { toNatTrans := Functor.whiskerLeft F.toFunctor
            ((Functor.whiskeringLeft _ _ L).map ((B.comp h₂ h₃).flip.map u))
          comm := fun X a W ↦ by
            change ((balanceMul h₂ h₃ F X a _).hom ≫
                (F.toFunctor.obj X).map (B.assoc le_rfl h₂ h₃ a W n).inv) ≫
                (F.toFunctor.obj X).map (B.mulLeft h₂ h₃ (B.mul le_rfl h₂ a W) u) =
              (F.toFunctor.obj (B.mul h₁ le_rfl X a)).map (B.mulLeft h₂ h₃ W u) ≫
                (balanceMul h₂ h₃ F X a _).hom ≫
                  (F.toFunctor.obj X).map (B.assoc le_rfl h₂ h₃ a W n').inv
            rw [reassoc_of% (balanceMul_right h₂ h₃ F X a (B.mulLeft h₂ h₃ W u)), Category.assoc,
              ← Functor.map_comp, ← Functor.map_comp]
            refine congrArg (fun q ↦ _ ≫ (F.toFunctor.obj X).map q) ?_
            refine (Iso.inv_comp_eq _).mpr ?_
            refine Eq.trans ?_ (Category.assoc _ _ _)
            exact (Iso.eq_comp_inv _).mpr (B.assoc_naturality_right le_rfl h₂ h₃ a W u) }
      map_id := fun n ↦ BalancedFunctor.hom_ext (by
        ext X W
        change (F.toFunctor.obj X).map (((B.comp h₂ h₃).obj W).map (𝟙 n)) = 𝟙 _
        simp)
      map_comp := fun u v ↦ BalancedFunctor.hom_ext (by
        ext X W
        change (F.toFunctor.obj X).map (((B.comp h₂ h₃).obj W).map (u ≫ v)) =
          (F.toFunctor.obj X).map _ ≫ (F.toFunctor.obj X).map _
        simp) }
  rightExactLinear X W :=
    (B.rightExactLinear_left h₂ h₃ W).comp (F.rightExactLinear_left X)
  balance X W c n := (F.toFunctor.obj X).mapIso (B.assoc h₂ le_rfl h₃ W c n)
  balance_naturality_left f W c n :=
    ((F.toFunctor.map f).naturality (B.assoc h₂ le_rfl h₃ W c n).hom).symm
  balance_naturality_middle X _ _ g c n := by
    change (F.toFunctor.obj X).map _ ≫ (F.toFunctor.obj X).map _ =
      (F.toFunctor.obj X).map _ ≫ (F.toFunctor.obj X).map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (B.assoc_naturality_left h₂ le_rfl h₃ g c n)
  balance_naturality_acting X W {c c'} g n := by
    change (F.toFunctor.obj X).map _ ≫ (F.toFunctor.obj X).map _ =
      (F.toFunctor.obj X).map _ ≫ (F.toFunctor.obj X).map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (B.assoc_naturality_middle h₂ le_rfl h₃ W g n)
  balance_naturality_right X W c {n n'} u := by
    change (F.toFunctor.obj X).map _ ≫ (F.toFunctor.obj X).map _ =
      (F.toFunctor.obj X).map _ ≫ (F.toFunctor.obj X).map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (B.assoc_naturality_right h₂ le_rfl h₃ W c u)
  balance_balance X a W c n := by
    have q := B.pentagon le_rfl h₂ le_rfl h₃ a W c n
    have m := balanceMul_right h₂ h₃ F X a (B.assoc h₂ le_rfl h₃ W c n).hom
    change (F.toFunctor.obj (B.mul h₁ le_rfl X a)).map (B.assoc h₂ le_rfl h₃ W c n).hom ≫
        (balanceMul h₂ h₃ F X a _).hom ≫
          (F.toFunctor.obj X).map (B.assoc le_rfl h₂ h₃ a W (B.mul le_rfl h₃ c n)).inv =
      ((balanceMul h₂ h₃ F X a _).hom ≫
          (F.toFunctor.obj X).map (B.assoc le_rfl (h₂.trans le_rfl) h₃ a
              (B.mul h₂ le_rfl W c) n).inv) ≫
        (F.toFunctor.obj X).map (B.mulRight h₂ h₃ (B.assoc le_rfl h₂ le_rfl a W c).inv n) ≫
          (F.toFunctor.obj X).map (B.assoc (le_rfl.trans h₂) le_rfl h₃
              (B.mul le_rfl h₂ a W) c n).hom
    erw [reassoc_of% m, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (fun t ↦ (balanceMul h₂ h₃ F X a (B.mul h₂ h₃ (B.mul h₂ le_rfl W c) n)).hom ≫
      (F.toFunctor.obj X).map t) ?_
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, Category.assoc, ← q,
      ← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).symm
  pentagon X W c c' n := by
    have q := B.pentagon h₂ le_rfl le_rfl h₃ W c c' n
    change (F.toFunctor.obj X).map _ ≫ (F.toFunctor.obj X).map _ =
      (F.toFunctor.obj X).map _ ≫ (F.toFunctor.obj X).map _ ≫ (F.toFunctor.obj X).map _
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
    refine congrArg _ ?_
    change (B.assoc h₂ le_rfl h₃ W (B.mul le_rfl le_rfl c c') n).hom ≫
        B.mulLeft h₂ h₃ W (B.assoc le_rfl le_rfl h₃ c c' n).hom =
      B.mulRight h₂ h₃ (B.assoc h₂ le_rfl le_rfl W c c').inv n ≫
        (B.assoc (h₂.trans le_rfl) le_rfl h₃ (B.mul h₂ le_rfl W c) c' n).hom ≫
          (B.assoc h₂ le_rfl h₃ W c (B.mul le_rfl h₃ c' n)).hom
    rw [← q, ← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).symm
  triangle X W n := by
    change (F.toFunctor.obj X).map _ ≫ (F.toFunctor.obj X).map _ = (F.toFunctor.obj X).map _
    rw [← Functor.map_comp]
    exact congrArg _ (B.triangle h₂ h₃ W n)

variable {h₂ h₃}

theorem postcomp_essSurj_of_through (hμ : (B.balanced h₁ h₂).IsRelativeTensor)
    (hU : (B.balanced h₂ h₃).IsRelativeTensor)
    (hR : (B.balanced (h₁.trans h₂) h₃).IsRelativeTensor) :
    ∃ G, Nonempty (((B.balanced h₁ (h₂.trans h₃)).postcomp L).obj G ≅ F) := by
  let h₁₂ := h₁.trans h₂
  let h₂₃ := h₂.trans h₃
  obtain ⟨K⟩ := (sliceFamily h₂ h₃ F).nonempty_descent (B.bimoduleBalanced h₁ h₂) hμ
  let G := hR.lift K.functor
  let li (V : B.Cell x z h₁₂) (n : B.Cell z e h₃) :
      G.obj.obj (B.mul h₁₂ h₃ V n) ≅ (K.functor.toFunctor.obj V).obj n :=
    { hom := ((hR.liftIso K.functor).hom.toNatTrans.app V).app n
      inv := ((hR.liftIso K.functor).inv.toNatTrans.app V).app n
      hom_inv_id := congrArg (fun t ↦ (t.toNatTrans.app V).app n) (hR.liftIso K.functor).hom_inv_id
      inv_hom_id := congrArg (fun t ↦ (t.toNatTrans.app V).app n)
          (hR.liftIso K.functor).inv_hom_id }
  have liL : ∀ {V V' : B.Cell x z h₁₂} (f : V ⟶ V') (n : B.Cell z e h₃),
      G.obj.map (B.mulRight h₁₂ h₃ f n) ≫ (li V' n).hom =
        (li V n).hom ≫ (K.functor.toFunctor.map f).app n :=
    fun f n ↦ NatTrans.congr_app ((hR.liftIso K.functor).hom.toNatTrans.naturality f) n
  have liR : ∀ (V : B.Cell x z h₁₂) {n n' : B.Cell z e h₃} (u : n ⟶ n'),
      G.obj.map (B.mulLeft h₁₂ h₃ V u) ≫ (li V n').hom =
        (li V n).hom ≫ (K.functor.toFunctor.obj V).map u :=
    fun V _ _ u ↦ ((hR.liftIso K.functor).hom.toNatTrans.app V).naturality u
  have liB : ∀ V c n, G.obj.map (B.assoc h₁₂ le_rfl h₃ V c n).hom ≫
      (li V (B.mul le_rfl h₃ c n)).hom =
        (li (B.mul h₁₂ le_rfl V c) n).hom ≫ (K.functor.balance V c n).hom :=
    fun V c n ↦ (hR.liftIso K.functor).hom.comm V c n
  let κ (X : B.Cell x y h₁) (W : B.Cell y z h₂) (n : B.Cell z e h₃) :
      (K.functor.toFunctor.obj (B.mul h₁ h₂ X W)).obj n ≅
        (F.toFunctor.obj X).obj (B.mul h₂ h₃ W n) := K.iso X W n
  let kb (V : B.Cell x z h₁₂) (c : B.Cell z z le_rfl) (n : B.Cell z e h₃) :
      (K.functor.toFunctor.obj (B.mul h₁₂ le_rfl V c)).obj n ≅
        (K.functor.toFunctor.obj V).obj (B.mul le_rfl h₃ c n) := K.functor.balance V c n
  have κL : ∀ {X X' : B.Cell x y h₁} (f : X ⟶ X') W n,
      (K.functor.toFunctor.map (B.mulRight h₁ h₂ f W)).app n ≫ (κ X' W n).hom =
        (κ X W n).hom ≫ (F.toFunctor.map f).app (B.mul h₂ h₃ W n) :=
    fun f W n ↦ K.iso_naturality_left f W n
  have κW : ∀ X {W W' : B.Cell y z h₂} (g : W ⟶ W') n,
      (K.functor.toFunctor.map (B.mulLeft h₁ h₂ X g)).app n ≫ (κ X W' n).hom =
        (κ X W n).hom ≫ (F.toFunctor.obj X).map (B.mulRight h₂ h₃ g n) :=
    fun X _ _ g n ↦ K.iso_naturality_middle X g n
  have κn : ∀ X W {n n' : B.Cell z e h₃} (u : n ⟶ n'),
      (K.functor.toFunctor.obj (B.mul h₁ h₂ X W)).map u ≫ (κ X W n').hom =
        (κ X W n).hom ≫ (F.toFunctor.obj X).map (B.mulLeft h₂ h₃ W u) :=
    fun X W _ _ u ↦ K.iso_naturality_right X W u
  have κC : ∀ X W c n,
      (K.functor.toFunctor.map (B.assoc h₁ h₂ le_rfl X W c).hom).app n ≫
          (κ X (B.mul h₂ le_rfl W c) n).hom ≫
            (F.toFunctor.obj X).map (B.assoc h₂ le_rfl h₃ W c n).hom =
        (kb (B.mul h₁ h₂ X W) c n).hom ≫ (κ X W (B.mul le_rfl h₃ c n)).hom :=
    fun X W c n ↦ K.iso_outerBalance X W c n
  have κA : ∀ X a W n,
      (K.functor.toFunctor.map (B.assoc h₁ le_rfl h₂ X a W).hom).app n ≫
          (κ X (B.mul le_rfl h₂ a W) n).hom =
        (κ (B.mul h₁ le_rfl X a) W n).hom ≫ (balanceMul h₂ h₃ F X a (B.mul h₂ h₃ W n)).hom ≫
          (F.toFunctor.obj X).map (B.assoc le_rfl h₂ h₃ a W n).inv :=
    fun X a W n ↦ K.iso_balance X a W n
  let T (X : B.Cell x y h₁) (W : B.Cell y z h₂) (n : B.Cell z e h₃) :
      G.obj.obj (B.mul h₁ h₂₃ X (B.mul h₂ h₃ W n)) ≅
        (F.toFunctor.obj X).obj (B.mul h₂ h₃ W n) :=
    G.obj.mapIso (B.assoc h₁ h₂ h₃ X W n).symm ≪≫ li (B.mul h₁ h₂ X W) n ≪≫ κ X W n
  have hT : ∀ X W n, G.obj.map (B.assoc h₁ h₂ h₃ X W n).hom ≫ (T X W n).hom =
      (li (B.mul h₁ h₂ X W) n).hom ≫ (κ X W n).hom := fun X W n ↦ by
    simp [T, ← G.obj.map_comp_assoc]
  have hTL : ∀ {X X' : B.Cell x y h₁} (f : X ⟶ X') W n,
      G.obj.map (B.mulRight h₁ h₂₃ f (B.mul h₂ h₃ W n)) ≫ (T X' W n).hom =
        (T X W n).hom ≫ (F.toFunctor.map f).app _ := fun {X X'} f W n ↦ by
    rw [← cancel_epi (G.obj.map (B.assoc h₁ h₂ h₃ X W n).hom), ← G.obj.map_comp_assoc,
      ← B.assoc_naturality_left h₁ h₂ h₃ f W n, G.obj.map_comp_assoc, hT, reassoc_of% (hT X W n),
      reassoc_of% (liL (B.mulRight h₁ h₂ f W) n)]
    rw [κL f W n]
  have hTW : ∀ X {W W' : B.Cell y z h₂} (g : W ⟶ W') n,
      G.obj.map (B.mulLeft h₁ h₂₃ X (B.mulRight h₂ h₃ g n)) ≫ (T X W' n).hom =
        (T X W n).hom ≫ (F.toFunctor.obj X).map (B.mulRight h₂ h₃ g n) := fun X {W W'} g n ↦ by
    rw [← cancel_epi (G.obj.map (B.assoc h₁ h₂ h₃ X W n).hom), ← G.obj.map_comp_assoc,
      ← B.assoc_naturality_middle h₁ h₂ h₃ X g n, G.obj.map_comp_assoc, hT, reassoc_of% (hT X W n),
      reassoc_of% (liL (B.mulLeft h₁ h₂ X g) n)]
    rw [κW X g n]
  have hTn : ∀ X W {n n' : B.Cell z e h₃} (u : n ⟶ n'),
      G.obj.map (B.mulLeft h₁ h₂₃ X (B.mulLeft h₂ h₃ W u)) ≫ (T X W n').hom =
        (T X W n).hom ≫ (F.toFunctor.obj X).map (B.mulLeft h₂ h₃ W u) := fun X W {n n'} u ↦ by
    rw [← cancel_epi (G.obj.map (B.assoc h₁ h₂ h₃ X W n).hom), ← G.obj.map_comp_assoc,
      ← B.assoc_naturality_right h₁ h₂ h₃ X W u, G.obj.map_comp_assoc, hT, reassoc_of% (hT X W n),
      reassoc_of% (liR (B.mul h₁ h₂ X W) u)]
    rw [κn X W u]
  obtain ⟨J, hJ⟩ := hU.exists_familyIso
    (Φ := B.comp h₁ h₂₃ ⋙ (Functor.whiskeringRight _ _ L).obj G.obj) (Ψ := F.toFunctor)
    (fun X ↦ (B.rightExactLinear_left h₁ h₂₃ X).comp G.property) F.rightExactLinear_left T
    (fun f W n ↦ hTL f W n) (fun X _ _ g n ↦ hTW X g n) (fun X W _ _ u ↦ hTn X W u)
    (fun X W c n ↦ by
      change G.obj.map (B.mulLeft h₁ h₂₃ X (B.assoc h₂ le_rfl h₃ W c n).hom) ≫
          (T X W (B.mul le_rfl h₃ c n)).hom =
        (T X (B.mul h₂ le_rfl W c) n).hom ≫
          (F.toFunctor.obj X).map (B.assoc h₂ le_rfl h₃ W c n).hom
      rw [← cancel_epi (G.obj.map (B.assoc h₁ (h₂.trans le_rfl) h₃ X (B.mul h₂ le_rfl W c) n).hom),
        ← cancel_epi (G.obj.map (B.mulRight h₁₂ h₃ (B.assoc h₁ h₂ le_rfl X W c).hom n))]
      simp only [← G.obj.map_comp_assoc]
      rw [B.pentagon h₁ h₂ le_rfl h₃ X W c n]
      simp only [Functor.map_comp, Category.assoc]
      rw [hT, reassoc_of% (hT X (B.mul h₂ le_rfl W c) n), reassoc_of% (show _ = _ ≫
          (kb (B.mul h₁ h₂ X W) c n).hom from liB (B.mul h₁ h₂ X W) c n),
        reassoc_of% (liL (B.assoc h₁ h₂ le_rfl X W c).hom n)]
      rw [κC X W c n])
  have hJ' : ∀ X W n, (J.hom.app X).app (B.mul h₂ h₃ W n) = (T X W n).hom := hJ
  have hJB : ∀ X a Z, G.obj.map (B.assoc h₁ le_rfl h₂₃ X a Z).hom ≫
      (J.hom.app X).app (B.mul le_rfl h₂₃ a Z) =
        (J.hom.app (B.mul h₁ le_rfl X a)).app Z ≫ (balanceMul h₂ h₃ F X a Z).hom := fun X a Z ↦ by
    refine hU.hom_ext ((B.rightExactLinear_left (h₁.trans le_rfl) h₂₃ _).comp G.property)
      ((B.rightExactLinear_left le_rfl h₂₃ a).comp (F.rightExactLinear_left X))
      (fun Z ↦ G.obj.map (B.assoc h₁ le_rfl h₂₃ X a Z).hom ≫
        (J.hom.app X).app (B.mul le_rfl h₂₃ a Z))
      (fun Z ↦ (J.hom.app (B.mul h₁ le_rfl X a)).app Z ≫ (balanceMul h₂ h₃ F X a Z).hom)
      (fun {Z Z'} g ↦ ?_) (fun {Z Z'} g ↦ ?_) (fun W n ↦ ?_) Z
    · change G.obj.map (B.mulLeft _ _ _ g) ≫ _ =
        (_ ≫ _) ≫ (F.toFunctor.obj X).map (B.mulLeft le_rfl h₂₃ a g)
      rw [Category.assoc, ← G.obj.map_comp_assoc, B.assoc_naturality_right h₁ le_rfl h₂₃ X a g,
        G.obj.map_comp_assoc]
      exact congrArg (_ ≫ ·) ((J.hom.app X).naturality (B.mulLeft le_rfl h₂₃ a g))
    · exact (reassoc_of% ((J.hom.app (B.mul h₁ le_rfl X a)).naturality g)) _ |>.trans
        ((congrArg (_ ≫ ·) (balanceMul_right h₂ h₃ F X a g)).trans (Category.assoc _ _ _).symm)
    · change G.obj.map (B.assoc h₁ le_rfl h₂₃ X a (B.mul h₂ h₃ W n)).hom ≫
          (J.hom.app X).app (B.mul le_rfl h₂₃ a (B.mul h₂ h₃ W n)) =
        (J.hom.app (B.mul h₁ le_rfl X a)).app (B.mul h₂ h₃ W n) ≫ (balanceMul h₂ h₃ F X a _).hom
      rw [← cancel_mono ((F.toFunctor.obj X).map (B.assoc le_rfl h₂ h₃ a W n).inv),
        Category.assoc, Category.assoc]
      erw [← (J.hom.app X).naturality (B.assoc le_rfl h₂ h₃ a W n).inv]
      rw [hJ', hJ', ← cancel_epi (G.obj.map
        (B.assoc (h₁.trans le_rfl) h₂ h₃ (B.mul h₁ le_rfl X a) W n).hom), reassoc_of% (hT _ W n)]
      erw [← G.obj.map_comp_assoc, ← G.obj.map_comp_assoc]
      rw [← B.pentagon h₁ le_rfl h₂ h₃ X a W n]
      simp only [Category.assoc, ← Functor.map_comp,
        Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
      rw [Functor.map_comp_assoc, hT, reassoc_of% (liL (B.assoc h₁ le_rfl h₂ X a W).hom n)]
      rw [κA X a W n]
  refine ⟨G, ⟨⟨⟨J.hom, hJB⟩, ⟨J.inv, fun X a Z ↦ ?_⟩, BalancedFunctor.hom_ext J.hom_inv_id,
    BalancedFunctor.hom_ext J.inv_hom_id⟩⟩⟩
  let j (X : B.Cell x y h₁) (Z : B.Cell y e h₂₃) := ((J.app X).app Z)
  change (balanceMul h₂ h₃ F X a Z).hom ≫ (j X _).inv =
    (j _ Z).inv ≫ G.obj.map (B.assoc h₁ le_rfl h₂₃ X a Z).hom
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  exact (hJB X a Z).symm

end EssSurj

/-- Composites of composites: if the compositions over `x ≤ y ≤ z`, `y ≤ z ≤ e` and `x ≤ z ≤ e`
exhibit relative tensor products, so does the one over `x ≤ y ≤ e`. -/
theorem isRelativeTensor_of_through (hμ : (B.balanced h₁ h₂).IsRelativeTensor)
    (hU : (B.balanced h₂ h₃).IsRelativeTensor)
    (hR : (B.balanced (h₁.trans h₂) h₃).IsRelativeTensor) :
    (B.balanced h₁ (h₂.trans h₃)).IsRelativeTensor := fun L _ _ _ ↦
  { faithful := postcomp_faithful_of_through hμ hR L
    full := postcomp_full_of_through hμ hU hR L
    essSurj := { mem_essImage := fun F ↦ postcomp_essSurj_of_through F hμ hU hR } }

end Canon.Collage

end
