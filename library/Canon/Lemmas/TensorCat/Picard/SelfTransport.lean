/-
The transport of a braided category on itself, and products followed by equivalences.
-/
import Canon.Lemmas.TensorCat.CompositePostcomp
import Canon.Lemmas.TensorCat.Picard.AlphaFunctors
import Canon.Lemmas.TensorCat.Picard.MonodromyTwist

/-!
# The unit of the relative product and products followed by equivalences

On the braided category `C` itself the inverse double braiding `x ⊗ m ≅ x ⊗ m` is a transport
of the inverse monodromy twist, and a product of module categories followed by an equivalence of
module categories is again a product.

* `TensorCat.SemisimpleModuleCat.exists_transportIso_self`: the transport on `C`.
* `TensorCat.SemisimpleModuleCat.nonempty_product_of_isEquivalent`: products followed by
  equivalences.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory BraidedCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear Functor.LaxMonoidal

universe w v u

section Coherence

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]

/-- The inverse double braiding with a third object, of a tensor product. -/
theorem doubleBraidingInv_tensor (x y z : A) :
    (α_ x y z).inv ≫ (β_ z (x ⊗ y)).inv ≫ (β_ (x ⊗ y) z).inv =
      ((β_ (y ⊗ z) x).inv ≫ (β_ x (y ⊗ z)).inv) ≫
        x ◁ ((β_ z y).inv ≫ (β_ y z).inv) ≫ (α_ x y z).inv ≫
          ((β_ x y).hom ≫ (β_ y x).hom) ▷ z := by
  have n₁ : ((β_ x y).hom ≫ (β_ y x).hom) ▷ z ≫ (β_ (x ⊗ y) z).hom ≫ (β_ z (x ⊗ y)).hom =
      (β_ (x ⊗ y) z).hom ≫ (β_ z (x ⊗ y)).hom ≫ ((β_ x y).hom ≫ (β_ y x).hom) ▷ z := by
    rw [braiding_naturality_left_assoc, braiding_naturality_right]
  have n₂ : x ◁ ((β_ z y).inv ≫ (β_ y z).inv) ≫ (β_ x (y ⊗ z)).hom ≫ (β_ (y ⊗ z) x).hom =
      (β_ x (y ⊗ z)).hom ≫ (β_ (y ⊗ z) x).hom ≫ x ◁ ((β_ z y).inv ≫ (β_ y z).inv) := by
    rw [braiding_naturality_right_assoc, braiding_naturality_left]
  rw [← cancel_mono ((β_ (x ⊗ y) z).hom ≫ (β_ z (x ⊗ y)).hom)]
  simp only [Category.assoc, n₁, doubleBraiding_tensor, Iso.inv_hom_id_assoc, reassoc_of% n₂]
  simp

end Coherence

namespace SemisimpleModuleCat

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]

/-- A transport from its components. -/
theorem exists_transportIso_θ_hom_eq {M : SemisimpleModuleCat k C}
    {L : C.carrier ⥤ C.carrier} [L.LaxMonoidal]
    (t : ∀ (x : C.carrier) (m : M.carrier), x ⊙ₗ m ≅ L.obj x ⊙ₗ m)
    (hr : ∀ (x : C.carrier) {m m' : M.carrier} (f : m ⟶ m'),
      x ⊴ₗ f ≫ (t x m').hom = (t x m).hom ≫ L.obj x ⊴ₗ f)
    (hl : ∀ {x y : C.carrier} (g : x ⟶ y) (m : M.carrier),
      g ⊵ₗ m ≫ (t y m).hom = (t x m).hom ≫ L.map g ⊵ₗ m)
    (ha : ∀ (x a : C.carrier) (m : M.carrier),
      ((αₗ x a m).inv ≫ (β_ a x).inv ⊵ₗ m ≫ (αₗ a x m).hom) ≫ a ⊴ₗ (t x m).hom =
        (t x (a ⊙ₗ m)).hom ≫
          (αₗ (L.obj x) a m).inv ≫ (β_ (L.obj x) a).hom ⊵ₗ m ≫ (αₗ a (L.obj x) m).hom)
    (hu : ∀ m : M.carrier,
      (λₗ m).inv ≫ (t (𝟙_ C.carrier) m).hom = (λₗ m).inv ≫ ε L ⊵ₗ m)
    (ht : ∀ (x y : C.carrier) (m : M.carrier),
      (αₗ x y m).inv ≫ (t (x ⊗ y) m).hom =
        (t x (y ⊙ₗ m)).hom ≫ L.obj x ⊴ₗ (t y m).hom ≫
          (αₗ (L.obj x) (L.obj y) m).inv ≫ μ L x y ⊵ₗ m) :
    ∃ e : M.TransportIso L, ∀ (x : C.carrier) (m : M.carrier), (e.θ x m).hom = (t x m).hom := by
  let i : M.alphaPlus ≅ L ⋙ M.alphaMinus :=
    NatIso.ofComponents
      (fun x => ModuleEnd.isoMk (NatIso.ofComponents (t x) fun f => hr x f) fun a m => ha x a m)
      fun g => ModuleEnd.hom_ext fun m => hl g m
  refine ⟨⟨i, ⟨ModuleEnd.hom_ext fun m => ?_, fun x y => ModuleEnd.hom_ext fun m => ?_⟩⟩,
    fun _ _ => rfl⟩
  · change (𝟙 _ ≫ (λₗ m).inv) ≫ (t (𝟙_ C.carrier) m).hom =
      (𝟙 _ ≫ (λₗ m).inv) ≫ ε L ⊵ₗ m
    rw [Category.id_comp]
    exact hu m
  · change (𝟙 (x ⊙ₗ y ⊙ₗ m) ≫ (αₗ x y m).inv) ≫ (t (x ⊗ y) m).hom =
      ((t x (y ⊙ₗ m)).hom ≫ L.obj x ⊴ₗ (t y m).hom) ≫
        (𝟙 (L.obj x ⊙ₗ L.obj y ⊙ₗ m) ≫ (αₗ (L.obj x) (L.obj y) m).inv) ≫ μ L x y ⊵ₗ m
    rw [Category.id_comp, Category.id_comp, Category.assoc]
    exact ht x y m

/-- **The inverse monodromy twist has a transport on `C` itself.** -/
theorem exists_transportIso_self [IsSemisimple C.carrier] :
    Nonempty ((self C).TransportIso (monodromyUntwist C.carrier)) := by
  refine Exists.nonempty (exists_transportIso_θ_hom_eq
    (fun (x m : C.carrier) => (β_ m x).symm ≪≫ (β_ x m).symm)
    (fun (x : C.carrier) {m m' : C.carrier} f => ?_)
    (fun {x y} g (m : C.carrier) => ?_) (fun x a (m : C.carrier) => ?_)
    (fun (m : C.carrier) => ?_) fun x y (m : C.carrier) => ?_)
  · change x ◁ f ≫ (β_ m' x).inv ≫ (β_ x m').inv = ((β_ m x).inv ≫ (β_ x m).inv) ≫ x ◁ f
    simp
  · change g ▷ m ≫ (β_ m y).inv ≫ (β_ y m).inv = ((β_ m x).inv ≫ (β_ x m).inv) ≫ g ▷ m
    simp
  · change ((α_ x a m).inv ≫ (β_ a x).inv ▷ m ≫ (α_ a x m).hom) ≫
        a ◁ ((β_ m x).inv ≫ (β_ x m).inv) =
      ((β_ (a ⊗ m) x).inv ≫ (β_ x (a ⊗ m)).inv) ≫
        (α_ x a m).inv ≫ (β_ x a).hom ▷ m ≫ (α_ a x m).hom
    simp [braiding_tensor_left_inv, braiding_tensor_right_inv]
  · change (λ_ m).inv ≫ (β_ m (𝟙_ C.carrier)).inv ≫ (β_ (𝟙_ C.carrier) m).inv =
      (λ_ m).inv ≫ (𝟙 (𝟙_ C.carrier) ≫ 𝟙 (𝟙_ C.carrier)) ▷ m
    simp
  · change (α_ x y m).inv ≫ (β_ m (x ⊗ y)).inv ≫ (β_ (x ⊗ y) m).inv =
      ((β_ (y ⊗ m) x).inv ≫ (β_ x (y ⊗ m)).inv) ≫ x ◁ ((β_ m y).inv ≫ (β_ y m).inv) ≫
        (α_ x y m).inv ≫ ((β_ x y).hom ≫ (β_ y x).hom) ▷ m
    exact doubleBraidingInv_tensor x y m

variable {M N P Q : SemisimpleModuleCat k C}

/-- A product followed by a module equivalence is a product of module categories. -/
theorem isModuleComposite_postcomp {c : FinBimodCat.Composite M.toBimod N.toBimod P.toBimod}
    (hc : IsModuleComposite c) {G : P.toBimod ⟶ Q.toBimod} (hG : IsModuleFunctor G)
    (hGe : G.toFunctor.IsEquivalence) : IsModuleComposite (c.postcomp G hGe) := by
  intro m x n
  change G.toFunctor.map (δᵣ (c.functor.functor.obj m) n x) ≫
      δᵣ G.toFunctor ((c.functor.functor.obj m).obj n) x =
    G.toFunctor.map (c.functor.balancing m x n).inv ≫
      G.toFunctor.map (δₗ (c.functor.functor.flip.obj n) x m) ≫
        δₗ G.toFunctor x ((c.functor.functor.obj m).obj n)
  have h := (congrArg G.toFunctor.map (hc m x n)).trans (G.toFunctor.map_comp _ _)
  exact ((congrArg (· ≫ δᵣ G.toFunctor _ x) h).trans (Category.assoc _ _ _)).trans
    (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (hG _ x)))

/-- **A product followed by an equivalence of module categories is a product.** -/
theorem nonempty_product_of_isEquivalent (c : Product M N P) (h : P.IsEquivalent Q) :
    Nonempty (Product M N Q) := by
  obtain ⟨G, hG, hGe⟩ := h
  exact ⟨⟨c.1.postcomp G hGe, isModuleComposite_postcomp c.2 hG hGe⟩⟩

end SemisimpleModuleCat

end TensorCat

end
