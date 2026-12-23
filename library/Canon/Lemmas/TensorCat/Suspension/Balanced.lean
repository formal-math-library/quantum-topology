/-
Crossed pairings of module categories over a braided category as balanced functors.
-/
import Canon.Lemmas.TensorCat.Suspension.Products
import Canon.TensorCat.Suspension

/-!
# Crossed pairings as balanced functors

For a braided `B` a left module category is a right module category over `Bᴹᵒᵖ`. A crossed
pairing `q : X × Y → T` of such is a balanced functor, for the right action of `B` on `X` through
the braiding: the balancing moves `b` out of the first variable and into the second.

## Main definitions and results

* `TensorCat.Suspension.balancedOfPairing q`: the balanced functor.
* `TensorCat.Suspension.slotLeftLinear q`: it commutes with the left actions in the first
  variable, `TensorCat.Suspension.lineator_natural` naturally in the second and
  `TensorCat.Suspension.lineator_balancing` compatibly with the balancing.
* `TensorCat.Suspension.Products.balanced P X Y`: the case of the chosen products.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalOpposite

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.OplaxLeftLinear Functor.OplaxRightLinear

noncomputable section

namespace TensorCat.Suspension

open CategoryTheory.SemisimpleModuleCat

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear k B]

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear
  mopLeftAction

variable {X Y T : CategoryTheory.SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ} (q : Pairing X Y T)

omit [BraidedCategory B] in
/-- The pairing in its second variable is right exact linear. -/
theorem isRightExactLinear_curry_obj (x : X.carrier) :
    IsRightExactLinear k ((Functor.curry.obj q.functor).obj x) :=
  let ⟨h₁, h₂, h₃⟩ := isRightExactLinear_of_map (k := k) (A := Bᴹᵒᵖ) (M := Y) (N := T)
    ((Functor.curry.obj q.functor).obj x) fun {y y'} f g r =>
      q.map_rel (i := (x, y)) (j := (x, y')) (f := (𝟙 x, f)) (g := (𝟙 x, g))
        (h := (𝟙 x, f + r • g)) (Or.inr ⟨rfl, rfl, rfl⟩)
  ⟨h₁, h₂, h₃⟩

omit [BraidedCategory B] in
/-- The pairing in its first variable is right exact linear. -/
theorem isRightExactLinear_curry_flip (y : Y.carrier) :
    IsRightExactLinear k ((Functor.curry.obj q.functor).flip.obj y) :=
  let ⟨h₁, h₂, h₃⟩ := isRightExactLinear_of_map (k := k) (A := Bᴹᵒᵖ) (M := X) (N := T)
    ((Functor.curry.obj q.functor).flip.obj y) fun {x x'} f g r =>
      q.map_rel (i := (x, y)) (j := (x', y)) (f := (f, 𝟙 y)) (g := (g, 𝟙 y))
        (h := (f + r • g, 𝟙 y)) (Or.inl ⟨rfl, rfl, rfl⟩)
  ⟨h₁, h₂, h₃⟩

omit [BraidedCategory B] in
/-- A pairing on a pair of composites. -/
theorem map_pair_comp {x x' x'' : X.carrier} {y y' y'' : Y.carrier} (f : x ⟶ x') (f' : x' ⟶ x'')
    (g : y ⟶ y') (g' : y' ⟶ y'') :
    q.functor.map (X := (x, y)) (Y := (x'', y'')) (f ≫ f', g ≫ g') =
      q.functor.map (X := (x, y)) (Y := (x', y')) (f, g) ≫
        q.functor.map (X := (x', y')) (Y := (x'', y'')) (f', g') :=
  q.functor.map_comp (X := (x, y)) (Y := (x', y')) (Z := (x'', y'')) (f, g) (f', g')

/-- The isomorphism moving `c` from the first variable into the second. -/
def balIso (x : X.carrier) (c : Bᴹᵒᵖ) (y : Y.carrier) :
    q.functor.obj (x ⊙ᵣ c, y) ≅ q.functor.obj (x, y ⊙ᵣ c) :=
  q.lin (.inl ()) (x, y) c ≪≫ (q.lin (.inr ()) (x, y) c).symm

omit [BraidedCategory B] in
theorem balIso_hom (x : X.carrier) (c : Bᴹᵒᵖ) (y : Y.carrier) :
    (balIso q x c y).hom = (q.lin (.inl ()) (x, y) c).hom ≫ (q.lin (.inr ()) (x, y) c).inv := rfl

omit [BraidedCategory B] in
/-- The isomorphism moving `c` is natural in all three variables. -/
theorem balIso_naturality {x x' : X.carrier} {c c' : Bᴹᵒᵖ} {y y' : Y.carrier} (f : x ⟶ x')
    (g : c ⟶ c') (h : y ⟶ y') :
    q.functor.map (X := (x ⊙ᵣ c, y)) (Y := (x' ⊙ᵣ c', y')) (f ⊙ᵣₘ g, h) ≫
        (balIso q x' c' y').hom =
      (balIso q x c y).hom ≫
        q.functor.map (X := (x, y ⊙ᵣ c)) (Y := (x', y' ⊙ᵣ c')) (f, h ⊙ᵣₘ g) := by
  have hl : q.functor.map (X := (x ⊙ᵣ c, y)) (Y := (x' ⊙ᵣ c', y')) (f ⊙ᵣₘ g, h) ≫
      (q.lin (.inl ()) (x', y') c').hom = (q.lin (.inl ()) (x, y) c).hom ≫
        ((q.functor.map (X := (x, y)) (Y := (x', y')) (f, h)) ⊙ᵣₘ g) := by
    have e := map_pair_comp q (f ⊵ᵣ c) (x' ⊴ᵣ g) h (𝟙 y')
    rw [← MonoidalRightAction.actionHom_def, Category.comp_id] at e
    have h₁ := q.lin_naturalA (.inl ()) (x', y') g
    have h₂ := q.lin_natural (.inl ()) (i := (x, y)) (i' := (x', y')) (f, h) c
    erw [e, Category.assoc, h₁, reassoc_of% h₂]
    rw [
      MonoidalRightAction.actionHom_def]
  have hr : q.functor.map (X := (x, y ⊙ᵣ c)) (Y := (x', y' ⊙ᵣ c')) (f, h ⊙ᵣₘ g) ≫
      (q.lin (.inr ()) (x', y') c').hom = (q.lin (.inr ()) (x, y) c).hom ≫
        ((q.functor.map (X := (x, y)) (Y := (x', y')) (f, h)) ⊙ᵣₘ g) := by
    have e := map_pair_comp q f (𝟙 x') (h ⊵ᵣ c) (y' ⊴ᵣ g)
    rw [← MonoidalRightAction.actionHom_def, Category.comp_id] at e
    have h₁ := q.lin_naturalA (.inr ()) (x', y') g
    have h₂ := q.lin_natural (.inr ()) (i := (x, y)) (i' := (x', y')) (f, h) c
    erw [e, Category.assoc, h₁, reassoc_of% h₂]
    rw [
      MonoidalRightAction.actionHom_def]
  rw [← cancel_mono (q.lin (.inr ()) (x', y') c').hom, balIso_hom, balIso_hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hl, hr, Iso.inv_hom_id_assoc]

variable {q} (hq : q.Crossed)

include hq

/-- The first lineator passes the isomorphism moving `d`, up to the exchange in the first
variable. -/
theorem balIso_lin (x : X.carrier) (c d : Bᴹᵒᵖ) (y : Y.carrier) :
    (balIso q (x ⊙ᵣ c) d y).hom ≫ (q.lin (.inl ()) (x, y ⊙ᵣ d) c).hom =
      q.functor.map (X := ((x ⊙ᵣ c) ⊙ᵣ d, y)) (Y := ((x ⊙ᵣ d) ⊙ᵣ c, y))
          ((swap x c d).hom, 𝟙 y) ≫
        (q.lin (.inl ()) (x ⊙ᵣ d, y) c).hom ≫ (balIso q x d y).hom ⊵ᵣ c := by
  have hc : (q.lin (.inr ()) (x ⊙ᵣ c, y) d).hom ≫ (q.lin (.inl ()) (x, y) c).hom ⊵ᵣ d ≫
        (swap (q.functor.obj (x, y)) c d).hom =
      (q.lin (.inl ()) (x, y ⊙ᵣ d) c).hom ≫ (q.lin (.inr ()) (x, y) d).hom ⊵ᵣ c :=
    hq () () x y c d
  have hs : q.functor.map (X := ((x ⊙ᵣ c) ⊙ᵣ d, y)) (Y := ((x ⊙ᵣ d) ⊙ᵣ c, y))
        ((swap x c d).hom, 𝟙 y) ≫
        (q.lin (.inl ()) (x ⊙ᵣ d, y) c).hom ≫ (q.lin (.inl ()) (x, y) d).hom ⊵ᵣ c =
      (q.lin (.inl ()) (x ⊙ᵣ c, y) d).hom ≫ (q.lin (.inl ()) (x, y) c).hom ⊵ᵣ d ≫
        (swap (q.functor.obj (x, y)) c d).hom :=
    map_swap (Multi.toHom (q.left y)) x c d
  rw [← cancel_mono ((q.lin (.inr ()) (x, y) d).hom ⊵ᵣ c), balIso_hom, balIso_hom]
  simp only [Category.assoc, ← hc, Iso.inv_hom_id_assoc, ← MonoidalRightAction.comp_actionHomLeft,
    Iso.inv_hom_id, Category.comp_id]
  exact hs.symm

/-- Moving two acting objects one at a time is moving their product. -/
theorem balIso_pentagon (x : X.carrier) (c c' : Bᴹᵒᵖ) (y : Y.carrier) :
    q.functor.map (X := (x ⊙ᵣ (c' ⊗ c), y)) (Y := ((x ⊙ᵣ c) ⊙ᵣ c', y))
        (x ⊴ᵣ (β_ c' c).hom ≫ (αᵣ x c c').hom, 𝟙 y) ≫
        (balIso q (x ⊙ᵣ c) c' y).hom ≫ (balIso q x c (y ⊙ᵣ c')).hom =
      (balIso q x (c' ⊗ c) y).hom ≫
        q.functor.map (X := (x, y ⊙ᵣ (c' ⊗ c))) (Y := (x, (y ⊙ᵣ c') ⊙ᵣ c))
          (𝟙 x, (αᵣ y c' c).hom) := by
  have hr : (q.lin (.inr ()) (x, y) (c' ⊗ c)).hom ≫ (αᵣ (q.functor.obj (x, y)) c' c).hom =
      q.functor.map (X := (x, y ⊙ᵣ (c' ⊗ c))) (Y := (x, (y ⊙ᵣ c') ⊙ᵣ c))
          (𝟙 x, (αᵣ y c' c).hom) ≫
        (q.lin (.inr ()) (x, y ⊙ᵣ c') c).hom ≫ (q.lin (.inr ()) (x, y) c').hom ⊵ᵣ c :=
    q.lin_assoc (.inr ()) (x, y) c' c
  have hl : (q.lin (.inl ()) (x, y) (c ⊗ c')).hom ≫ (αᵣ (q.functor.obj (x, y)) c c').hom =
      q.functor.map (X := (x ⊙ᵣ (c ⊗ c'), y)) (Y := ((x ⊙ᵣ c) ⊙ᵣ c', y))
          ((αᵣ x c c').hom, 𝟙 y) ≫
        (q.lin (.inl ()) (x ⊙ᵣ c, y) c').hom ≫ (q.lin (.inl ()) (x, y) c).hom ⊵ᵣ c' :=
    q.lin_assoc (.inl ()) (x, y) c c'
  have hn : q.functor.map (X := (x ⊙ᵣ (c' ⊗ c), y)) (Y := (x ⊙ᵣ (c ⊗ c'), y))
        (x ⊴ᵣ (β_ c' c).hom, 𝟙 y) ≫ (q.lin (.inl ()) (x, y) (c ⊗ c')).hom =
      (q.lin (.inl ()) (x, y) (c' ⊗ c)).hom ≫ q.functor.obj (x, y) ⊴ᵣ (β_ c' c).hom :=
    q.lin_naturalA (.inl ()) (x, y) (β_ c' c).hom
  have hc : (q.lin (.inr ()) (x ⊙ᵣ c, y) c').hom ≫ (q.lin (.inl ()) (x, y) c).hom ⊵ᵣ c' ≫
        (swap (q.functor.obj (x, y)) c c').hom =
      (q.lin (.inl ()) (x, y ⊙ᵣ c') c).hom ≫ (q.lin (.inr ()) (x, y) c').hom ⊵ᵣ c :=
    hq () () x y c c'
  have e := map_pair_comp q (x ⊴ᵣ (β_ c' c).hom) (αᵣ x c c').hom (𝟙 y) (𝟙 y)
  rw [Category.id_comp] at e
  rw [← cancel_mono ((q.lin (.inr ()) (x, y ⊙ᵣ c') c).hom ≫
    (q.lin (.inr ()) (x, y) c').hom ⊵ᵣ c), e]
  simp only [balIso_hom, Category.assoc, Iso.inv_hom_id_assoc, ← hr, ← hc]
  rw [← reassoc_of% hl, reassoc_of% hn]
  simp only [swap_hom, Iso.hom_inv_id_assoc]
  simp [← MonoidalRightAction.actionHomRight_comp_assoc]

variable (q) in
/-- A crossed pairing as a balanced functor, for the right action through the braiding. -/
def balancedOfPairing :
    letI := braidedRightAction B X.carrier
    BalancedFunctor k B X.carrier Y.carrier T.carrier :=
  letI := braidedRightAction B X.carrier
  { functor := Functor.curry.obj q.functor
    isRightExactBilinear :=
      ⟨isRightExactLinear_curry_obj q, isRightExactLinear_curry_flip q⟩
    balancing := fun x b y => balIso q x (mop b) y
    balancing_naturality := fun {x x' b b' y y'} f g h => by
      have hn := balIso_naturality q f g.mop h
      change q.functor.map (X := (x ⊙ᵣ mop b, y)) (Y := (x' ⊙ᵣ mop b', y))
          (f ⊵ᵣ mop b ≫ x' ⊴ᵣ g.mop, 𝟙 y) ≫
        q.functor.map (X := (x' ⊙ᵣ mop b', y)) (Y := (x' ⊙ᵣ mop b', y')) (𝟙 _, h) ≫
          (balIso q x' (mop b') y').hom =
        (balIso q x (mop b) y).hom ≫
          q.functor.map (X := (x, y ⊙ᵣ mop b)) (Y := (x', y ⊙ᵣ mop b)) (f, 𝟙 _) ≫
            q.functor.map (X := (x', y ⊙ᵣ mop b)) (Y := (x', y' ⊙ᵣ mop b'))
              (𝟙 x', h ⊙ᵣₘ g.mop)
      rw [← Functor.map_comp_assoc, ← Functor.map_comp]
      refine Eq.trans (congrArg (fun t => q.functor.map t ≫ _) (Prod.ext ?_ ?_))
        (hn.trans (congrArg (fun t => _ ≫ q.functor.map t) (Prod.ext ?_ ?_)))
      · exact (Category.comp_id _).trans (MonoidalRightAction.actionHom_def f g.mop).symm
      · exact Category.id_comp h
      · exact (Category.comp_id f).symm
      · exact (Category.id_comp _).symm
    pentagon := fun x b b' y => balIso_pentagon hq x (mop b) (mop b') y
    triangle := fun x y => by
      have hl : (q.lin (.inl ()) (x, y) (𝟙_ Bᴹᵒᵖ)).hom ≫ (ρᵣ (q.functor.obj (x, y))).hom =
          q.functor.map (X := (x ⊙ᵣ 𝟙_ Bᴹᵒᵖ, y)) (Y := (x, y)) ((ρᵣ x).hom, 𝟙 y) :=
        q.lin_unit (.inl ()) (x, y)
      have hr : (q.lin (.inr ()) (x, y) (𝟙_ Bᴹᵒᵖ)).hom ≫ (ρᵣ (q.functor.obj (x, y))).hom =
          q.functor.map (X := (x, y ⊙ᵣ 𝟙_ Bᴹᵒᵖ)) (Y := (x, y)) (𝟙 x, (ρᵣ y).hom) :=
        q.lin_unit (.inr ()) (x, y)
      change (balIso q x (𝟙_ Bᴹᵒᵖ) y).hom ≫
          q.functor.map (X := (x, y ⊙ᵣ 𝟙_ Bᴹᵒᵖ)) (Y := (x, y)) (𝟙 x, (ρᵣ y).hom) =
        q.functor.map (X := (x ⊙ᵣ 𝟙_ Bᴹᵒᵖ, y)) (Y := (x, y)) ((ρᵣ x).hom, 𝟙 y)
      rw [balIso_hom, ← hl, ← hr, Category.assoc, Iso.inv_hom_id_assoc] }

variable (q) in
/-- The balanced functor of a crossed pairing commutes with the left actions in the first
variable. -/
@[reducible]
def slotLeftLinear (y : Y.carrier) :
    letI := braidedRightAction B X.carrier
    ((balancedOfPairing q hq).functor.flip.obj y).LeftLinear B :=
  letI := braidedRightAction B X.carrier
  leftLinearOfLineator ((balancedOfPairing q hq).functor.flip.obj y)
    (fun b x => q.lin (.inl ()) (x, y) (mop b))
    (fun f x => q.lin_naturalA (.inl ()) (x, y) f.mop)
    (fun b {x x'} f => q.lin_natural (.inl ()) (i := (x, y)) (i' := (x', y)) (f, 𝟙 y) (mop b))
    (fun b b' x => q.lin_assoc (.inl ()) (x, y) (mop b') (mop b))
    (fun x => q.lin_unit (.inl ()) (x, y))

/-- The lineators are natural in the second variable. -/
theorem lineator_natural (a : B) (x : X.carrier) {y y' : Y.carrier} (g : y ⟶ y') :
    letI := braidedRightAction B X.carrier
    letI := slotLeftLinear q hq
    ((balancedOfPairing q hq).functor.obj (a ⊙ₗ x)).map g ≫
        δₗ ((balancedOfPairing q hq).functor.flip.obj y') a x =
      δₗ ((balancedOfPairing q hq).functor.flip.obj y) a x ≫
        a ⊴ₗ ((balancedOfPairing q hq).functor.obj x).map g := by
  have h := q.lin_natural (.inl ()) (i := (x, y)) (i' := (x, y')) (𝟙 x, g) (mop a)
  refine Eq.trans (congrArg (fun t => q.functor.map (X := (x ⊙ᵣ mop a, y))
    (Y := (x ⊙ᵣ mop a, y')) t ≫ _) ?_) h
  exact Prod.ext (MonoidalRightAction.id_actionHomLeft (mop a) x).symm rfl

/-- The lineators commute with the balancing up to the middle associator. -/
theorem lineator_balancing (a : B) (x : X.carrier) (b : B) (y : Y.carrier) :
    letI := braidedRightAction B X.carrier
    letI := braidedBimoduleCategory B X.carrier
    letI := slotLeftLinear q hq
    ((balancedOfPairing q hq).balancing (a ⊙ₗ x) b y).hom ≫
        δₗ ((balancedOfPairing q hq).functor.flip.obj (b ⊙ₗ y)) a x =
      ((balancedOfPairing q hq).functor.map
          (BimoduleCategory.middleAssocIso a x b).hom).app y ≫
        δₗ ((balancedOfPairing q hq).functor.flip.obj y) a (x ⊙ᵣ b) ≫
          a ⊴ₗ ((balancedOfPairing q hq).balancing x b y).hom :=
  balIso_lin hq x (mop a) (mop b) y

omit hq

namespace Products

variable (P : Products.{w, v, u} k Bᴹᵒᵖ) (X Y : CategoryTheory.SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ)

/-- The chosen product as a balanced functor. -/
def balanced :
    letI := braidedRightAction B X.carrier
    BalancedFunctor k B X.carrier Y.carrier (P.obj X Y).carrier :=
  balancedOfPairing (P.pairing X Y) (P.isUniversal X Y).crossed

/-- The chosen product commutes with the left actions in the first variable. -/
@[reducible]
def balancedLeftLinear (y : Y.carrier) :
    letI := braidedRightAction B X.carrier
    ((P.balanced X Y).functor.flip.obj y).LeftLinear B :=
  slotLeftLinear _ (P.isUniversal X Y).crossed y

end Products

end TensorCat.Suspension

end
