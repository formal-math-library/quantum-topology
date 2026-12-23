/-
Products of module categories read through the reversed braiding in the other order.
-/
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.Data

/-!
# Exchanging the factors of a product of module categories

For module categories over a braided category, the bimodule categories of the reversed braiding
are those of the braiding with the two sides exchanged. A balanced functor `M × N ⟶ L` read as a
functor `N × M ⟶ L` is balanced for the reversed braiding, by the inverse balancing. So a product
of `M` and `N` is one of `N` and `M` through the reversed braiding.

* `TensorCat.SemisimpleModuleCat.swapBalanced`, `swapBalancedEquivalence`: balanced functors.
* `TensorCat.SemisimpleModuleCat.swapComposite`: products, `isModuleComposite_swapComposite`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

namespace CrossedGlue

section Reversed

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]
  {X Y L : Type u} [Category.{v} X] [Category.{v} Y] [Category.{v} L]
  [MonoidalLeftAction A X] [MonoidalLeftAction A Y] {F : X ⥤ Y ⥤ L}
  (e : ∀ (x : X) (c : A) (y : Y), (F.obj (c ⊙ₗ x)).obj y ≅ (F.obj x).obj (c ⊙ₗ y))

/-- The inverse of a natural balancing, read in the other order, is natural. -/
theorem inv_balancing_naturality
    (he : ∀ {x x' : X} {c c' : A} {y y' : Y} (h : x ⟶ x') (g : c ⟶ c') (f : y ⟶ y'),
      (F.map ((c ⊴ₗ h) ≫ g ⊵ₗ x')).app y ≫ (F.obj (c' ⊙ₗ x')).map f ≫ (e x' c' y').hom =
        (e x c y).hom ≫ (F.map h).app (c ⊙ₗ y) ≫ (F.obj x').map (g ⊙ₗₘ f))
    {x x' : X} {c c' : A} {y y' : Y} (f : y ⟶ y') (g : c ⟶ c') (h : x ⟶ x') :
    (F.obj x).map ((c ⊴ₗ f) ≫ g ⊵ₗ y') ≫ (F.map h).app (c' ⊙ₗ y') ≫ (e x' c' y').inv =
      (e x c y).inv ≫ (F.obj (c ⊙ₗ x)).map f ≫ (F.map (g ⊙ₗₘ h)).app y' := by
  rw [← cancel_epi (e x c y).hom, Iso.hom_inv_id_assoc, ← cancel_mono (e x' c' y').hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [MonoidalLeftAction.actionHom_def' g h, NatTrans.naturality, NatTrans.naturality_assoc, he,
    MonoidalLeftAction.actionHom_def' g f]

/-- The inverse of a balancing satisfies the triangle. -/
theorem inv_balancing_triangle (x : X) (y : Y)
    (ht : (e x (𝟙_ A) y).hom ≫ (F.obj x).map (λₗ y).hom = (F.map (λₗ x).hom).app y) :
    (e x (𝟙_ A) y).inv ≫ (F.map (λₗ x).hom).app y = (F.obj x).map (λₗ y).hom := by
  rw [Iso.inv_comp_eq, ht]

/-- A transformation compatible with balancings is compatible with their inverses. -/
theorem inv_balancing_comm {F' : X ⥤ Y ⥤ L}
    (e' : ∀ (x : X) (c : A) (y : Y), (F'.obj (c ⊙ₗ x)).obj y ≅ (F'.obj x).obj (c ⊙ₗ y))
    (θ : F ⟶ F') (x : X) (c : A) (y : Y)
    (h : (e x c y).hom ≫ (θ.app x).app (c ⊙ₗ y) = (θ.app (c ⊙ₗ x)).app y ≫ (e' x c y).hom) :
    (e x c y).inv ≫ (θ.app (c ⊙ₗ x)).app y = (θ.app x).app (c ⊙ₗ y) ≫ (e' x c y).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, h]

variable [BraidedCategory A]

/-- The inverse of a balancing satisfies the pentagon of the reversed braiding. -/
theorem inv_balancing_pentagon
    (he : ∀ {c c' : A} (x : X) (g : c ⟶ c') (y : Y),
      (F.map (g ⊵ₗ x)).app y ≫ (e x c' y).hom = (e x c y).hom ≫ (F.obj x).map (g ⊵ₗ y))
    (hp : ∀ (x : X) (c c' : A) (y : Y),
      (F.map ((β_ c c').hom ⊵ₗ x ≫ (αₗ c' c x).hom)).app y ≫ (e (c ⊙ₗ x) c' y).hom ≫
          (e x c (c' ⊙ₗ y)).hom =
        (e x (c ⊗ c') y).hom ≫ (F.obj x).map (αₗ c c' y).hom)
    (y : Y) (c c' : A) (x : X) :
    (F.obj x).map ((β_ c' c).inv ⊵ₗ y ≫ (αₗ c' c y).hom) ≫ (e x c' (c ⊙ₗ y)).inv ≫
        (e (c' ⊙ₗ x) c y).inv =
      (e x (c ⊗ c') y).inv ≫ (F.map (αₗ c c' x).hom).app y := by
  rw [← cancel_mono (e (c' ⊙ₗ x) c y).hom, ← cancel_mono (e x c' (c ⊙ₗ y)).hom,
    ← cancel_epi (e x (c ⊗ c') y).hom, ← cancel_epi ((F.map ((β_ c' c).hom ⊵ₗ x)).app y)]
  have h := hp x c' c y
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, Iso.hom_inv_id_assoc,
    Iso.inv_hom_id, Category.comp_id] at h ⊢
  rw [h, reassoc_of% he x (β_ c' c).hom y, ← Functor.map_comp_assoc,
    MonoidalLeftAction.hom_inv_actionHomLeft]
  simp

/-- The associativity of lineators for the braided right actions gives that for the left
actions. -/
theorem lineator_assoc_of_braided {F : X ⥤ Y}
    (δ : ∀ (c : A) (x : X), F.obj (c ⊙ₗ x) ⟶ c ⊙ₗ F.obj x)
    (hn : ∀ {c c' : A} (g : c ⟶ c') (x : X),
      F.map (g ⊵ₗ x) ≫ δ c' x = δ c x ≫ g ⊵ₗ F.obj x)
    (c c' : A) (x : X)
    (h : δ (c' ⊗ c) x ≫ (β_ c' c).hom ⊵ₗ F.obj x ≫ (αₗ c c' (F.obj x)).hom =
      F.map ((β_ c' c).hom ⊵ₗ x ≫ (αₗ c c' x).hom) ≫ δ c (c' ⊙ₗ x) ≫ c ⊴ₗ δ c' x) :
    δ (c ⊗ c') x ≫ (αₗ c c' (F.obj x)).hom =
      F.map (αₗ c c' x).hom ≫ δ c (c' ⊙ₗ x) ≫ c ⊴ₗ δ c' x := by
  rw [← cancel_epi (F.map ((β_ c' c).hom ⊵ₗ x)), reassoc_of% hn, h, Functor.map_comp,
    Category.assoc]

/-- The middle associator of the braided bimodule category. -/
abbrev braidedMiddle (a : A) (x : X) (c : A) : c ⊙ₗ a ⊙ₗ x ≅ a ⊙ₗ c ⊙ₗ x :=
  (αₗ c a x).symm ≪≫ ((MonoidalLeftAction.curriedAction A X).flip.obj x).mapIso (β_ a c).symm ≪≫
    αₗ a c x

variable [MonoidalLeftAction A L]
  (ℓ : ∀ (a : A) (x : X) (y : Y), (F.obj (a ⊙ₗ x)).obj y ⟶ a ⊙ₗ (F.obj x).obj y)
  (r : ∀ (x : X) (y : Y) (a : A), (F.obj x).obj (a ⊙ₗ y) ⟶ a ⊙ₗ (F.obj x).obj y)

/-- The middle associator of the reversed braiding is the inverse one. -/
theorem braidedMiddle_reverse (a : A) (x : X) (c : A) :
    @braidedMiddle A _ _ X _ _ (reverseBraiding A) a x c = (braidedMiddle c x a).symm := by
  apply Iso.ext
  change (αₗ c a x).inv ≫ (β_ c a).hom ⊵ₗ x ≫ (αₗ a c x).hom =
    ((αₗ c a x).inv ≫ (β_ c a).hom ⊵ₗ x) ≫ (αₗ a c x).hom
  rw [Category.assoc]

/-- The two lineators, exchanged, commute up to the middle associator of the reversed braiding. -/
theorem lineator_comm_reversed
    (h : ∀ a x y c, ℓ a x (c ⊙ₗ y) ≫ a ⊴ₗ r x y c =
      r (a ⊙ₗ x) y c ≫ c ⊴ₗ ℓ a x y ≫ (braidedMiddle a ((F.obj x).obj y) c).hom)
    (a : A) (y : Y) (x : X) (c : A) :
    r (c ⊙ₗ x) y a ≫ a ⊴ₗ ℓ c x y =
      ℓ c x (a ⊙ₗ y) ≫ c ⊴ₗ r x y a ≫
        (@braidedMiddle A _ _ L _ _ (reverseBraiding A) a ((F.obj x).obj y) c).hom := by
  rw [reassoc_of% h c x y a, braidedMiddle_reverse, Iso.symm_hom, Iso.hom_inv_id,
    Category.comp_id]

/-- The exchanged left lineators commute with the inverse balancing. -/
theorem lineator_balancing_left_reversed
    (h : ∀ x b y c, (e x b (c ⊙ₗ y)).hom ≫ (F.obj x).map (braidedMiddle b y c).inv ≫
      r x (b ⊙ₗ y) c = r (b ⊙ₗ x) y c ≫ c ⊴ₗ (e x b y).hom)
    (a : A) (y : Y) (b : A) (x : X) :
    (e x b (a ⊙ₗ y)).inv ≫ r (b ⊙ₗ x) y a =
      (F.obj x).map (@braidedMiddle A _ _ Y _ _ (reverseBraiding A) a y b).hom ≫
        r x (b ⊙ₗ y) a ≫ a ⊴ₗ (e x b y).inv := by
  rw [braidedMiddle_reverse, Iso.symm_hom, Iso.inv_comp_eq, reassoc_of% h,
    MonoidalLeftAction.actionHomRight_hom_inv, Category.comp_id]

/-- The exchanged right lineators commute with the inverse balancing. -/
theorem lineator_balancing_right_reversed
    (h : ∀ a x b y, (e (a ⊙ₗ x) b y).hom ≫ ℓ a x (b ⊙ₗ y) =
      (F.map (braidedMiddle a x b).hom).app y ≫ ℓ a (b ⊙ₗ x) y ≫ a ⊴ₗ (e x b y).hom)
    (y : Y) (b : A) (x : X) (a : A) :
    (e (a ⊙ₗ x) b y).inv ≫
        (F.map (@braidedMiddle A _ _ X _ _ (reverseBraiding A) b x a).inv).app y ≫
          ℓ a (b ⊙ₗ x) y =
      ℓ a x (b ⊙ₗ y) ≫ a ⊴ₗ (e x b y).inv := by
  rw [braidedMiddle_reverse, Iso.symm_inv, Iso.inv_comp_eq, reassoc_of% h,
    MonoidalLeftAction.actionHomRight_hom_inv, Category.comp_id]

end Reversed

end CrossedGlue

open CrossedGlue

namespace SemisimpleModuleCat

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  {M N P : SemisimpleModuleCat k C}

section Balanced

variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- A balanced functor `M × N ⟶ L` as one `N × M ⟶ L` for the reversed braiding. -/
def swapBalanced (F : BalancedFunctor k C.carrier M.toBimod.carrier N.toBimod.carrier L) :
    BalancedFunctor k C.carrier N.revBimod.carrier M.revBimod.carrier L where
  functor := F.functor.flip
  isRightExactBilinear :=
    ⟨fun n => F.isRightExactBilinear.2 n, fun m => F.isRightExactBilinear.1 m⟩
  balancing n c m := (F.balancing m c n).symm
  balancing_naturality {n n' : N.carrier} {c c' : C.carrier} {m m' : M.carrier} f g h :=
    inv_balancing_naturality (X := M.toBimod.carrier) (Y := N.toBimod.carrier) (F := F.functor)
      (fun x c y => F.balancing x c y) (fun h g f => F.balancing_naturality h g f) f g h
  pentagon (n : N.carrier) (c c' : C.carrier) (m : M.carrier) :=
    inv_balancing_pentagon (X := M.toBimod.carrier) (Y := N.toBimod.carrier) (F := F.functor)
      (fun x c y => F.balancing x c y)
      (fun x g y => by
        have e := F.balancing_naturality (𝟙 x) g (𝟙 y)
        simp only [MonoidalRightAction.id_actionHom, MonoidalLeftAction.actionHom_id] at e
        erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
          Category.id_comp] at e
        exact e)
      (fun x c c' y => F.pentagon x c c' y) n c c' m
  triangle (n : N.carrier) (m : M.carrier) :=
    inv_balancing_triangle (X := M.toBimod.carrier) (Y := N.toBimod.carrier) (F := F.functor)
      (fun x c y => F.balancing x c y) m n (F.triangle m n)

variable (k C L M N) in
/-- Exchanging the factors, as a functor. -/
def swapBalancedFunctor :
    BalancedFunctor k C.carrier M.toBimod.carrier N.toBimod.carrier L ⥤
      BalancedFunctor k C.carrier N.revBimod.carrier M.revBimod.carrier L where
  obj := swapBalanced
  map {F F'} θ :=
    { natTrans := (flipFunctor M.carrier N.carrier L).map θ.natTrans
      comm := fun (n : N.carrier) c (m : M.carrier) =>
        inv_balancing_comm (X := M.toBimod.carrier) (Y := N.toBimod.carrier)
          (fun x c y => F.balancing x c y)
          (fun x c y => F'.balancing x c y) θ.natTrans m c n (θ.comm m c n) }
  map_id _ := rfl
  map_comp _ _ := rfl

variable (k C L M N) in
/-- Exchanging the factors is an equivalence. -/
def swapBalancedEquivalence :
    BalancedFunctor k C.carrier M.toBimod.carrier N.toBimod.carrier L ≌
      BalancedFunctor k C.carrier N.revBimod.carrier M.revBimod.carrier L where
  functor := swapBalancedFunctor k C M N L
  inverse := @swapBalancedFunctor k _ C (reverseBraiding C.carrier) N M L _ _ _
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := by
    erw [Category.id_comp]
    rfl

/-- The exchange of a universal balanced functor is universal. -/
theorem isRelativeDeligneProduct_swapBalanced
    {F : BalancedFunctor k C.carrier M.toBimod.carrier N.toBimod.carrier L}
    (hF : IsRelativeDeligneProduct k F) : IsRelativeDeligneProduct k (swapBalanced F) where
  abelian := hF.abelian
  isEquivalence L' _ _ _ := by
    have := hF.isEquivalence L'
    have : (swapBalancedFunctor k C M N L').IsEquivalence :=
      (swapBalancedEquivalence k C M N L').isEquivalence_functor
    exact inferInstanceAs (F.postcompFunctor L' ⋙ swapBalancedFunctor k C M N L').IsEquivalence

end Balanced

section Linear

variable {F : M.carrier ⥤ N.carrier}

/-- A right linear functor for the braided actions is left linear. -/
@[reducible]
def leftLinearOfRight
    (hF : letI := braidedRightAction C.carrier M.carrier
      letI := braidedRightAction C.carrier N.carrier
      F.RightLinear C.carrier) : F.LeftLinear C.carrier :=
  letI := braidedRightAction C.carrier M.carrier
  letI := braidedRightAction C.carrier N.carrier
  letI := hF
  leftLinearOfLineator F (fun c m => (Functor.RightLinear.μᵣIso F m c).symm)
    (fun f m => δᵣ_naturality_right F m f) (fun c _ _ f => δᵣ_naturality_left F f c)
    (fun c c' m => lineator_assoc_of_braided (F := F) (fun c m => δᵣ F m c)
      (fun g x => δᵣ_naturality_right F x g) c c' m (δᵣ_associativity F m c' c))
    fun m => δᵣ_unitality_hom F m

/-- A left linear functor is right linear for the braided actions. -/
@[reducible]
def rightLinearOfLeft (hF : F.LeftLinear C.carrier) :
    letI := braidedRightAction C.carrier M.carrier
    letI := braidedRightAction C.carrier N.carrier
    F.RightLinear C.carrier :=
  letI := braidedRightAction C.carrier M.carrier
  letI := braidedRightAction C.carrier N.carrier
  letI := hF
  rightLinearOfLineator F (fun m x => (Functor.LeftLinear.μₗIso F x m).symm)
    (fun m _ _ f => δₗ_naturality_left F f m)
    (fun f c => δₗ_naturality_right F c f)
    (fun m c c' => by
      change δₗ F (c ⊗ c') m ≫ (β_ c c').hom ⊵ₗ F.obj m ≫ (αₗ c' c (F.obj m)).hom =
        F.map ((β_ c c').hom ⊵ₗ m ≫ (αₗ c' c m).hom) ≫ δₗ F c' (c ⊙ₗ m) ≫ c' ⊴ₗ δₗ F c m
      rw [Functor.map_comp, Category.assoc, ← δₗ_associativity, δₗ_naturality_left_assoc])
    fun m => δₗ_unitality_hom F m

end Linear

/-- A product of `M` and `N` as one of `N` and `M` through the reversed braiding. -/
def swapComposite (c : FinBimodCat.Composite M.toBimod N.toBimod P.toBimod) :
    FinBimodCat.Composite N.revBimod M.revBimod P.revBimod where
  functor := swapBalanced c.functor
  isRelativeDeligneProduct := isRelativeDeligneProduct_swapBalanced c.isRelativeDeligneProduct
  leftLinear (m : M.carrier) := leftLinearOfRight (M := N) (N := P) (c.rightLinear m)
  rightLinear (n : N.carrier) := @rightLinearOfLeft k _ C (reverseBraiding C.carrier) M P
    (c.functor.functor.flip.obj n) (c.leftLinear n)
  isBimoduleBalanced := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := c.isBimoduleBalanced
    refine ⟨fun (a : C.carrier) (n : N.carrier) {m m' : M.carrier} f => ?_,
      fun {n n' : N.carrier} f (m : M.carrier) (a : C.carrier) => ?_,
      fun (a : C.carrier) (n : N.carrier) (m : M.carrier) (a' : C.carrier) => ?_,
      fun (a : C.carrier) (n : N.carrier) (β : C.carrier) (m : M.carrier) => ?_,
      fun (n : N.carrier) (β : C.carrier) (m : M.carrier) (a : C.carrier) => ?_⟩
    · exact h2 f n a
    · exact h1 a m f
    · exact lineator_comm_reversed (A := C.carrier) (X := M.toBimod.carrier)
        (Y := N.toBimod.carrier) (L := P.toBimod.carrier) (F := c.functor.functor)
        (fun a x y => δₗ (c.functor.functor.flip.obj y) a x)
        (fun x y a => δᵣ (c.functor.functor.obj x) y a) h3 a n m a'
    · exact lineator_balancing_left_reversed (A := C.carrier) (X := M.toBimod.carrier)
        (Y := N.toBimod.carrier) (L := P.toBimod.carrier) (F := c.functor.functor)
        (fun x a y => c.functor.balancing x a y)
        (fun x y a => δᵣ (c.functor.functor.obj x) y a) h5 a n β m
    · exact lineator_balancing_right_reversed (A := C.carrier) (X := M.toBimod.carrier)
        (Y := N.toBimod.carrier) (L := P.toBimod.carrier) (F := c.functor.functor)
        (fun x a y => c.functor.balancing x a y)
        (fun a x y => δₗ (c.functor.functor.flip.obj y) a x) h4 n β m a

/-- The exchanged product is one of module categories. -/
theorem isModuleComposite_swapComposite {c : FinBimodCat.Composite M.toBimod N.toBimod P.toBimod}
    (hc : IsModuleComposite c) :
    @IsModuleComposite k _ C (reverseBraiding C.carrier) _ _ _ (swapComposite c) :=
  fun (n : N.toBimod.carrier) x (m : M.toBimod.carrier) =>
    ((Iso.eq_inv_comp (c.functor.balancing m x n)).1 (hc m x n)).symm

end SemisimpleModuleCat

end TensorCat

end
