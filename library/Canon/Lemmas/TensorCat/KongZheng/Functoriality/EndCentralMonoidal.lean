/-
The comparison of the outer centres with the product of endofunctor categories is monoidal.
-/
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndCentralIso
import Canon.TensorCat.CentralBimoduleProduct

/-!
# The central isomorphism of a product of endofunctor categories is monoidal

For a composite `c` presenting `P` as `M ⊠_B N`:

* `TensorCat.FinBimodCat.Composite.outerLineator`: the two outer lineators of the composite,
  together.
* `TensorCat.FinBimodCat.Composite.isMonoidal_endCentralIso`: the central isomorphism is monoidal.
* `TensorCat.FinBimodCat.Composite.endCentralHom_tensor`,
  `TensorCat.FinBimodCat.Composite.endCentralHom_unit`: the comparison commutes with the
  tensorators and with the unit constraints.
-/

noncomputable section

namespace TensorCat.FinBimodCat.Composite

open CategoryTheory MonoidalCategory BalancedFunctor

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v

section Auxiliary

variable {D : Type*} [Category* D]

/-- The diagram chase for the tensorator of the central comparison. -/
private theorem tensor_aux {H G : D ⥤ D} (κ : H ⟶ G) {o o' r T U V X : D} {a : o ⟶ o'}
    {e : H.obj o' ≅ T} {p : T ⟶ G.obj o'} (u : o' ⟶ r) {t : G.obj r ⟶ X}
    (w : U ≅ T) {i₁ : T ⟶ V} {i₂ : V ⟶ X} (hκ : κ.app o' = e.hom ≫ p)
    (h : i₁ ≫ i₂ = p ≫ G.map u ≫ t) :
    (H.map a ≫ e.hom ≫ w.inv) ≫ (w.hom ≫ i₁) ≫ i₂ = H.map (a ≫ u) ≫ κ.app r ≫ t := by
  simp only [Functor.map_comp, Category.assoc]
  rw [κ.naturality_assoc, hκ]
  simp [h]

end Auxiliary

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, v, v} k} {M : FinBimodCat k A B}
  {N : FinBimodCat k B C} {P : FinBimodCat k A C} (c : Composite M N P)

/-- The outer lineators of the composite, together. -/
def outerLineator (x : A.carrier) (y : C.carrier) (m : M.carrier) (n : N.carrier) :
    (c.functor.functor.obj (x ⊙ₗ m)).obj (n ⊙ᵣ y) ⟶
      (x ⊙ₗ (c.functor.functor.obj m).obj n : P.carrier) ⊙ᵣ y :=
  δᵣ (c.functor.functor.obj (x ⊙ₗ m)) n y ≫ δₗ (c.functor.functor.flip.obj n) x m ⊵ᵣ y

/-- The outer lineators are natural in both variables. -/
theorem outerLineator_natural (x : A.carrier) (y : C.carrier) {m m' : M.carrier}
    {n n' : N.carrier} (f : m ⟶ m') (g : n ⟶ n') :
    (c.functor.functor.map (x ⊴ₗ f)).app (n ⊙ᵣ y) ≫
        (c.functor.functor.obj (x ⊙ₗ m')).map (g ⊵ᵣ y) ≫ c.outerLineator x y m' n' =
      c.outerLineator x y m n ≫
        (x ⊴ₗ ((c.functor.functor.map f).app n ≫ (c.functor.functor.obj m').map g)) ⊵ᵣ y := by
  obtain ⟨h1, h2, -, -, -⟩ := c.isBimoduleBalanced
  have e : (c.functor.functor.map (x ⊴ₗ f)).app n ≫ δₗ (c.functor.functor.flip.obj n) x m' =
      δₗ (c.functor.functor.flip.obj n) x m ≫ x ⊴ₗ (c.functor.functor.map f).app n :=
    δₗ_naturality_right (c.functor.functor.flip.obj n) x f
  simp only [outerLineator, Category.assoc]
  rw [δᵣ_naturality_left_assoc, reassoc_of% h2, ← MonoidalRightAction.comp_actionHomLeft,
    ← MonoidalRightAction.comp_actionHomLeft, h1, reassoc_of% e,
    MonoidalRightAction.comp_actionHomLeft, ← MonoidalLeftAction.actionHomRight_comp]

/-- Two left lineators inside two right translations. -/
private theorem lineator_aux {x x' : A.carrier} {y y' w : C.carrier} (σ : y' ⊗ y ⟶ w)
    {R S T : P.carrier} (v : R ⟶ x ⊙ₗ S) (u : S ⟶ x' ⊙ₗ T) (l : R ⟶ (x ⊗ x') ⊙ₗ T)
    (hl : v ≫ x ⊴ₗ u ≫ (αₗ x x' T).inv = l) :
    (v ⊵ᵣ y' ≫ (BimoduleCategory.middleAssocIso x S y').hom) ⊵ᵣ y ≫
        (x ⊴ₗ (u ⊵ᵣ y')) ⊵ᵣ y ≫
          (BimoduleCategory.middleAssocIso x (x' ⊙ₗ T : P.carrier) y').inv ⊵ᵣ y ≫
            ((αₗ x x' T).inv ⊵ᵣ y') ⊵ᵣ y ≫ (αᵣ ((x ⊗ x') ⊙ₗ T : P.carrier) y' y).inv ≫
              ((x ⊗ x') ⊙ₗ T : P.carrier) ⊴ᵣ σ =
      (αᵣ R y' y).inv ≫ R ⊴ᵣ σ ≫ l ⊵ᵣ w := by
  have hm : x ⊴ₗ (u ⊵ᵣ y') ≫ (BimoduleCategory.middleAssocIso x (x' ⊙ₗ T : P.carrier) y').inv =
      (BimoduleCategory.middleAssocIso x S y').inv ≫ (x ⊴ₗ u) ⊵ᵣ y' := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    have h := BimoduleCategory.middleAssocIso_hom_naturality (𝟙 x) u (𝟙 y')
    simpa using h.symm
  have hn : ∀ {p q r : P.carrier} (f : p ⟶ q) (g : q ⊙ᵣ (y' ⊗ y) ⟶ r),
      (f ⊵ᵣ y') ⊵ᵣ y ≫ (αᵣ q y' y).inv ≫ g = (αᵣ p y' y).inv ≫ f ⊵ᵣ (y' ⊗ y) ≫ g := by
    intros; simp
  rw [← MonoidalRightAction.comp_actionHomLeft_assoc (z := y) (x ⊴ₗ (u ⊵ᵣ y')), hm]
  simp only [Category.assoc, MonoidalRightAction.comp_actionHomLeft,
    MonoidalRightAction.hom_inv_actionHomLeft_assoc]
  rw [MonoidalRightAction.action_exchange, ← hl]
  simp only [← MonoidalRightAction.comp_actionHomLeft_assoc,
    ← MonoidalRightAction.comp_actionHomLeft]
  rw [hn]

/-- The outer lineators of a product are the products of the outer lineators. -/
theorem outerLineator_tensor (x x' : A.carrier) {y y' w : C.carrier} (σ : y' ⊗ y ⟶ w)
    (m : M.carrier) (n : N.carrier) :
    c.outerLineator x y (x' ⊙ₗ m) (n ⊙ᵣ y') ≫ (x ⊴ₗ c.outerLineator x' y' m n) ⊵ᵣ y ≫
        (BimoduleCategory.middleAssocIso x (x' ⊙ₗ (c.functor.functor.obj m).obj n) y').inv ⊵ᵣ y ≫
          ((αₗ x x' ((c.functor.functor.obj m).obj n)).inv ⊵ᵣ y') ⊵ᵣ y ≫
            (αᵣ ((x ⊗ x') ⊙ₗ (c.functor.functor.obj m).obj n : P.carrier) y' y).inv ≫
              ((x ⊗ x') ⊙ₗ (c.functor.functor.obj m).obj n : P.carrier) ⊴ᵣ σ =
      (c.functor.functor.map (αₗ x x' m).inv).app ((n ⊙ᵣ y') ⊙ᵣ y) ≫
        (c.functor.functor.obj ((x ⊗ x') ⊙ₗ m)).map ((αᵣ n y' y).inv ≫ n ⊴ᵣ σ) ≫
          c.outerLineator (x ⊗ x') w m n := by
  obtain ⟨-, h2, h3, -, -⟩ := c.isBimoduleBalanced
  have hl : δₗ (c.functor.functor.flip.obj n) x (x' ⊙ₗ m) ≫
      x ⊴ₗ δₗ (c.functor.functor.flip.obj n) x' m ≫
        (αₗ x x' ((c.functor.functor.obj m).obj n)).inv =
      (c.functor.functor.map (αₗ x x' m).inv).app n ≫
        δₗ (c.functor.functor.flip.obj n) (x ⊗ x') m :=
    δₗ_associativity_inv (c.functor.functor.flip.obj n) x x' m
  simp only [outerLineator, Category.assoc, MonoidalLeftAction.actionHomRight_comp,
    MonoidalRightAction.comp_actionHomLeft]
  rw [← MonoidalRightAction.comp_actionHomLeft_assoc, h3]
  simp only [Category.assoc, MonoidalRightAction.comp_actionHomLeft]
  have hk := lineator_aux (R := (c.functor.functor.obj (x ⊙ₗ x' ⊙ₗ m)).obj n)
    (S := (c.functor.functor.obj (x' ⊙ₗ m)).obj n) (T := (c.functor.functor.obj m).obj n)
    (y := y) σ _ _ _ hl
  simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc] at hk
  refine (congrArg (δᵣ (c.functor.functor.obj (x ⊙ₗ x' ⊙ₗ m)) (n ⊙ᵣ y') y ≫
    δᵣ (c.functor.functor.obj (x ⊙ₗ x' ⊙ₗ m)) n y' ⊵ᵣ y ≫ ·) hk).trans ?_
  rw [reassoc_of% (δᵣ_associativity_inv (c.functor.functor.obj (x ⊙ₗ x' ⊙ₗ m)) n y' y)]
  simp only [Functor.map_comp, Category.assoc]
  rw [← δᵣ_naturality_right_assoc, ← reassoc_of% h2]
  simp only [NatTrans.naturality_assoc]

variable {a a' : Center A.carrier} {z z' : Center C.carrier}

/-- The comparison at `m ⊠ n`, through the outer lineators. -/
theorem endCentralHom_app' (m : M.carrier) (n : N.carrier) :
    (c.endCentralHom a z).1.app ((c.functor.functor.obj m).obj n) =
      (c.endProdIso (leftFactor M a) (rightFactor N z) m n).hom ≫
        (c.functor.functor.map (ρᵣ (a.1 ⊙ₗ m : M.carrier)).hom).app
            ((rightFactor N z).toFunctor.obj n) ≫
          (c.functor.functor.obj (a.1 ⊙ₗ m)).map
              ((λₗ n : 𝟙_ B.carrier ⊙ₗ n ≅ n).hom ⊵ᵣ z.1) ≫ c.outerLineator a.1 z.1 m n :=
  c.endCentralHom_app a z m n

/-- The family behind `endCentralHom_tensor`. -/
private theorem tensor_family {x x' : A.carrier} {y y' w : C.carrier} (σ : y' ⊗ y ⟶ w)
    (m : M.carrier) (n : N.carrier) {X : M.carrier} {Z : N.carrier} {p : M.carrier} {q : N.carrier}
    {φ : (x ⊙ₗ p : M.carrier) ⊙ᵣ 𝟙_ B.carrier ⟶ X}
    {ψ : (𝟙_ B.carrier ⊙ₗ q : N.carrier) ⊙ᵣ y ⟶ Z}
    {r' : p ⟶ x' ⊙ₗ m} {s' : q ⟶ n ⊙ᵣ y'} {r : X ⟶ (x ⊗ x') ⊙ₗ m} {s : Z ⟶ n ⊙ᵣ w}
    {Q : P.carrier} (e : Q ≅ (c.functor.functor.obj X).obj Z)
    (hm : φ ≫ r = (ρᵣ (x ⊙ₗ p : M.carrier)).hom ≫ x ⊴ₗ r' ≫ (αₗ x x' m).inv)
    (hn : ψ ≫ s = (λₗ q : 𝟙_ B.carrier ⊙ₗ q ≅ q).hom ⊵ᵣ y ≫ s' ⊵ᵣ y ≫ (αᵣ n y' y).inv ≫
      n ⊴ᵣ σ) :
    ((c.functor.functor.map φ).app _ ≫ (c.functor.functor.obj X).map ψ ≫ e.inv) ≫
        e.hom ≫ (c.functor.functor.map r).app Z ≫
          (c.functor.functor.obj ((x ⊗ x') ⊙ₗ m)).map s ≫ c.outerLineator (x ⊗ x') w m n =
      ((c.functor.functor.map (ρᵣ (x ⊙ₗ p : M.carrier)).hom).app _ ≫
          (c.functor.functor.obj (x ⊙ₗ p)).map
            ((λₗ q : 𝟙_ B.carrier ⊙ₗ q ≅ q).hom ⊵ᵣ y) ≫ c.outerLineator x y p q) ≫
        (x ⊴ₗ ((c.functor.functor.map r').app q ≫ (c.functor.functor.obj (x' ⊙ₗ m)).map s' ≫
          c.outerLineator x' y' m n)) ⊵ᵣ y ≫
        (BimoduleCategory.middleAssocIso x (x' ⊙ₗ (c.functor.functor.obj m).obj n) y').inv ⊵ᵣ y ≫
          ((αₗ x x' ((c.functor.functor.obj m).obj n)).inv ⊵ᵣ y') ⊵ᵣ y ≫
            (αᵣ ((x ⊗ x') ⊙ₗ (c.functor.functor.obj m).obj n : P.carrier) y' y).inv ≫
              ((x ⊗ x') ⊙ₗ (c.functor.functor.obj m).obj n : P.carrier) ⊴ᵣ σ := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc ((c.functor.functor.map r').app q), MonoidalLeftAction.actionHomRight_comp,
    MonoidalRightAction.comp_actionHomLeft, Category.assoc,
    ← reassoc_of% (c.outerLineator_natural x y r' s'), c.outerLineator_tensor x x' σ m n]
  simp only [NatTrans.naturality_assoc, ← Functor.map_comp_assoc, ← NatTrans.comp_app_assoc,
    ← Functor.map_comp, hm, hn]

/-- The family behind `endCentralHom_unit`. -/
private theorem unit_family (m : M.carrier) (n : N.carrier) {X : M.carrier} {Z : N.carrier}
    {U Q : P.carrier} (e₀ : U ≅ (c.functor.functor.obj m).obj n)
    (e : Q ≅ (c.functor.functor.obj X).obj Z) {φ : m ⟶ X} {ψ : n ⟶ Z}
    {r : X ⟶ 𝟙_ A.carrier ⊙ₗ m} {s : Z ⟶ n ⊙ᵣ 𝟙_ C.carrier}
    (hm : φ ≫ r = (λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).inv) (hn : ψ ≫ s = (ρᵣ n).inv) :
    e₀.inv ≫ (e₀.hom ≫ (c.functor.functor.map φ).app n ≫ (c.functor.functor.obj X).map ψ ≫
        e.inv) ≫ e.hom ≫ (c.functor.functor.map r).app Z ≫
          (c.functor.functor.obj (𝟙_ A.carrier ⊙ₗ m)).map s ≫
            c.outerLineator (𝟙_ A.carrier) (𝟙_ C.carrier) m n =
      (λₗ ((c.functor.functor.obj m).obj n) : 𝟙_ A.carrier ⊙ₗ _ ≅ _).inv ≫
        (ρᵣ (𝟙_ A.carrier ⊙ₗ (c.functor.functor.obj m).obj n : P.carrier)).inv := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc, NatTrans.naturality_assoc,
    ← Functor.map_comp_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp, hm, hn, outerLineator]
  have e : δₗ (c.functor.functor.flip.obj n) (𝟙_ A.carrier) m =
      (c.functor.functor.map (λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom).app n ≫
        (λₗ ((c.functor.functor.obj m).obj n) : 𝟙_ A.carrier ⊙ₗ _ ≅ _).inv := by
    rw [Iso.eq_comp_inv]
    exact δₗ_unitality_hom (c.functor.functor.flip.obj n) m
  rw [e]
  simp

/-- The tensorator of left translations, after the unitors, is the associator of the left action. -/
private theorem tensorator_left_aux (x x' : A.carrier) (m : M.carrier) :
    ((BimoduleCategory.middleAssocIso x (x' ⊙ₗ m : M.carrier) (𝟙_ B.carrier)).inv ⊵ᵣ
          𝟙_ B.carrier ≫
        ((αₗ x x' m).inv ⊵ᵣ 𝟙_ B.carrier) ⊵ᵣ 𝟙_ B.carrier ≫
          (αᵣ ((x ⊗ x') ⊙ₗ m : M.carrier) (𝟙_ B.carrier) (𝟙_ B.carrier)).inv ≫
            ((x ⊗ x') ⊙ₗ m : M.carrier) ⊴ᵣ ((ρ_ (𝟙_ B.carrier)).hom ≫ (λ_ (𝟙_ B.carrier)).inv)) ≫
        ((x ⊗ x') ⊙ₗ m : M.carrier) ⊴ᵣ (λ_ (𝟙_ B.carrier)).hom ≫
          (ρᵣ ((x ⊗ x') ⊙ₗ m : M.carrier)).hom =
      (ρᵣ (x ⊙ₗ ((x' ⊙ₗ m) ⊙ᵣ 𝟙_ B.carrier) : M.carrier)).hom ≫
        x ⊴ₗ (ρᵣ (x' ⊙ₗ m : M.carrier)).hom ≫ (αₗ x x' m).inv := by
  have h := BimoduleCategory.triangle_right (C := A.carrier) (D := B.carrier)
    (M := (M.carrier : Type v)) x (x' ⊙ₗ m : M.carrier)
  have hh : (BimoduleCategory.middleAssocIso x (x' ⊙ₗ m : M.carrier) (𝟙_ B.carrier)).inv ≫
      (ρᵣ (x ⊙ₗ (x' ⊙ₗ m) : M.carrier)).hom = x ⊴ₗ (ρᵣ (x' ⊙ₗ m : M.carrier)).hom := by
    rw [Iso.inv_comp_eq, h]
  have hx : ((x ⊗ x') ⊙ₗ m : M.carrier) ⊴ᵣ (λ_ (𝟙_ B.carrier)).inv ≫
      (αᵣ ((x ⊗ x') ⊙ₗ m : M.carrier) (𝟙_ B.carrier) (𝟙_ B.carrier)).hom ≫
        (ρᵣ (((x ⊗ x') ⊙ₗ m : M.carrier) ⊙ᵣ 𝟙_ B.carrier)).hom = 𝟙 _ := by
    rw [← MonoidalRightAction.actionHom_rightUnitor, ← MonoidalRightAction.actionHomRight_comp]
    simp [unitors_inv_equal]
  rw [← reassoc_of% hh]
  simp [unitors_equal, reassoc_of% hx]

/-- The tensorator of right translations, after the unitors, is the associator with the exchange
`σ`. -/
private theorem tensorator_right_aux {y y' w : C.carrier} (σ : y' ⊗ y ⟶ w) (n : N.carrier) :
    ((BimoduleCategory.middleAssocIso (𝟙_ B.carrier) (𝟙_ B.carrier ⊙ₗ n : N.carrier) y').inv ⊵ᵣ y ≫
        ((αₗ (𝟙_ B.carrier) (𝟙_ B.carrier) n).inv ⊵ᵣ y') ⊵ᵣ y ≫
          (αᵣ ((𝟙_ B.carrier ⊗ 𝟙_ B.carrier) ⊙ₗ n : N.carrier) y' y).inv ≫
            ((𝟙_ B.carrier ⊗ 𝟙_ B.carrier) ⊙ₗ n : N.carrier) ⊴ᵣ σ) ≫
        ((λ_ (𝟙_ B.carrier)).hom ⊵ₗ n) ⊵ᵣ w ≫ (λₗ n : 𝟙_ B.carrier ⊙ₗ n ≅ n).hom ⊵ᵣ w =
      (λₗ ((𝟙_ B.carrier ⊙ₗ n : N.carrier) ⊙ᵣ y')).hom ⊵ᵣ y ≫
        ((λₗ n : 𝟙_ B.carrier ⊙ₗ n ≅ n).hom ⊵ᵣ y') ⊵ᵣ y ≫ (αᵣ n y' y).inv ≫ n ⊴ᵣ σ := by
  have h := BimoduleCategory.triangle_left (C := B.carrier) (D := C.carrier)
    (M := (N.carrier : Type v)) (𝟙_ B.carrier ⊙ₗ n : N.carrier) y'
  have hl : (λₗ ((𝟙_ B.carrier ⊙ₗ n : N.carrier) ⊙ᵣ y')).hom =
      (BimoduleCategory.middleAssocIso (𝟙_ B.carrier) (𝟙_ B.carrier ⊙ₗ n : N.carrier) y').inv ≫
        (λₗ (𝟙_ B.carrier ⊙ₗ n : N.carrier)).hom ⊵ᵣ y' := by
    rw [← h, Iso.inv_hom_id_assoc]
  have hα : (αₗ (𝟙_ B.carrier) (𝟙_ B.carrier) n).inv ≫ (λ_ (𝟙_ B.carrier)).hom ⊵ₗ n =
      (λₗ (𝟙_ B.carrier ⊙ₗ n : N.carrier)).hom := by
    rw [MonoidalLeftAction.leftUnitor_actionHom, Iso.inv_hom_id_assoc]
  simp only [hl, ← hα, MonoidalRightAction.comp_actionHomLeft, Category.assoc]
  have ex : ∀ {p q : N.carrier} (f : p ⟶ q),
      p ⊴ᵣ σ ≫ f ⊵ᵣ w = f ⊵ᵣ (y' ⊗ y) ≫ q ⊴ᵣ σ := fun f =>
    MonoidalRightAction.action_exchange _ _
  rw [← MonoidalRightAction.comp_actionHomLeft, ex]
  simp

/-- The unit constraint of left translations followed by the right unitor is the left unitor. -/
private theorem unit_cancel_left (m : M.carrier) :
    ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).inv ≫ (ρᵣ (𝟙_ A.carrier ⊙ₗ m : M.carrier) :
        _ ⊙ᵣ 𝟙_ B.carrier ≅ _).inv) ≫ (ρᵣ (𝟙_ A.carrier ⊙ₗ m : M.carrier)).hom =
      (λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).inv := by
  simp

/-- The unit constraint of right translations followed by the left unitor is the right unitor. -/
private theorem unit_cancel_right (n : N.carrier) :
    ((λₗ n : 𝟙_ B.carrier ⊙ₗ n ≅ n).inv ≫ (ρᵣ (𝟙_ B.carrier ⊙ₗ n : N.carrier) :
        _ ⊙ᵣ 𝟙_ C.carrier ≅ _).inv) ≫ (λₗ n : 𝟙_ B.carrier ⊙ₗ n ≅ n).hom ⊵ᵣ 𝟙_ C.carrier =
      (ρᵣ n).inv := by
  simp

variable (a a' z z') in
/-- The comparison commutes with the tensorators. -/
theorem endCentralHom_tensor
    (φ : leftFactor M a' ≫ leftFactor M a ⟶ leftFactor M (a ⊗ a'))
    (hφ : ∀ m, φ.1.app m =
      ((BimoduleCategory.middleAssocIso a.1 (a'.1 ⊙ₗ m : M.carrier) (𝟙_ B.carrier)).inv ⊵ᵣ
          𝟙_ B.carrier ≫
        ((αₗ a.1 a'.1 m).inv ⊵ᵣ 𝟙_ B.carrier) ⊵ᵣ 𝟙_ B.carrier ≫
          (αᵣ ((a.1 ⊗ a'.1) ⊙ₗ m : M.carrier) (𝟙_ B.carrier) (𝟙_ B.carrier)).inv ≫
            ((a.1 ⊗ a'.1) ⊙ₗ m : M.carrier) ⊴ᵣ
              ((ρ_ (𝟙_ B.carrier)).hom ≫ (λ_ (𝟙_ B.carrier)).inv)) ≫
        ((a.1 ⊗ a'.1) ⊙ₗ m : M.carrier) ⊴ᵣ (λ_ (𝟙_ B.carrier)).hom)
    (ψ : rightFactor N z' ≫ rightFactor N z ⟶ rightFactor N (z ⊗ z'))
    (hψ : ∀ n, ψ.1.app n =
      ((BimoduleCategory.middleAssocIso (𝟙_ B.carrier) (𝟙_ B.carrier ⊙ₗ n : N.carrier)
            z'.1).inv ⊵ᵣ z.1 ≫
        ((αₗ (𝟙_ B.carrier) (𝟙_ B.carrier) n).inv ⊵ᵣ z'.1) ⊵ᵣ z.1 ≫
          (αᵣ ((𝟙_ B.carrier ⊗ 𝟙_ B.carrier) ⊙ₗ n : N.carrier) z'.1 z.1).inv ≫
            ((𝟙_ B.carrier ⊗ 𝟙_ B.carrier) ⊙ₗ n : N.carrier) ⊴ᵣ (z.2.β z'.1).inv) ≫
        ((λ_ (𝟙_ B.carrier)).hom ⊵ₗ n) ⊵ᵣ (z.1 ⊗ z'.1))
    (θ : (P.actCenterObj a' ≫ P.actCenterRightObj z') ≫ P.actCenterObj a ≫ P.actCenterRightObj z ⟶
      P.actCenterObj (a ⊗ a') ≫ P.actCenterRightObj (z ⊗ z'))
    (hθ : ∀ o, θ.1.app o =
      (BimoduleCategory.middleAssocIso a.1 (a'.1 ⊙ₗ o : P.carrier) z'.1).inv ⊵ᵣ z.1 ≫
        ((αₗ a.1 a'.1 o).inv ⊵ᵣ z'.1) ⊵ᵣ z.1 ≫
          (αᵣ ((a.1 ⊗ a'.1) ⊙ₗ o : P.carrier) z'.1 z.1).inv ≫
            ((a.1 ⊗ a'.1) ⊙ₗ o : P.carrier) ⊴ᵣ (z.2.β z'.1).inv) :
    (c.endProdTensor (leftFactor M a) (leftFactor M a') (rightFactor N z)
        (rightFactor N z')).hom ≫
      c.endProdMap φ ψ ≫ c.endCentralHom (a ⊗ a') (z ⊗ z') =
    Bicategory.whiskerRight (c.endCentralHom a' z')
        (c.endProd (leftFactor M a) (rightFactor N z)) ≫
      Bicategory.whiskerLeft (P.actCenterObj a' ≫ P.actCenterRightObj z') (c.endCentralHom a z) ≫
        θ :=
  c.endHom_ext fun m n => by
    have hm : φ.1.app m ≫ (ρᵣ ((a.1 ⊗ a'.1) ⊙ₗ m : M.carrier)).hom =
        (ρᵣ (a.1 ⊙ₗ ((a'.1 ⊙ₗ m) ⊙ᵣ 𝟙_ B.carrier) : M.carrier)).hom ≫
          a.1 ⊴ₗ (ρᵣ (a'.1 ⊙ₗ m : M.carrier)).hom ≫ (αₗ a.1 a'.1 m).inv :=
      (congrArg (· ≫ _) (hφ m)).trans
        ((Category.assoc _ _ _).trans (tensorator_left_aux a.1 a'.1 m))
    have hn : ψ.1.app n ≫ (λₗ n : 𝟙_ B.carrier ⊙ₗ n ≅ n).hom ⊵ᵣ (z.1 ⊗ z'.1) =
        (λₗ ((𝟙_ B.carrier ⊙ₗ n : N.carrier) ⊙ᵣ z'.1)).hom ⊵ᵣ z.1 ≫
          ((λₗ n : 𝟙_ B.carrier ⊙ₗ n ≅ n).hom ⊵ᵣ z'.1) ⊵ᵣ z.1 ≫ (αᵣ n z'.1 z.1).inv ≫
            n ⊴ᵣ (z.2.β z'.1).inv :=
      (congrArg (· ≫ _) (hψ n)).trans
        ((Category.assoc _ _ _).trans (tensorator_right_aux (z.2.β z'.1).inv n))
    simp only [comp₂_val_app, whiskerLeft_val_app, whiskerRight_val_app, endProdTensor_hom_app,
      endProdMap_app, endCentralHom_app', hθ]
    exact tensor_aux (c.endCentralHom a z).1 _ _ (c.endCentralHom_app' _ _)
      (c.tensor_family (z.2.β z'.1).inv m n
        (c.endProdIso (leftFactor M (a ⊗ a')) (rightFactor N (z ⊗ z')) m n) hm hn)

/-- The comparison commutes with the unit constraints. -/
theorem endCentralHom_unit (φ : 𝟙 M ⟶ leftFactor M (𝟙_ (Center A.carrier)))
    (hφ : ∀ m, φ.1.app m =
      (λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).inv ≫ (ρᵣ (𝟙_ A.carrier ⊙ₗ m : M.carrier)).inv)
    (ψ : 𝟙 N ⟶ rightFactor N (𝟙_ (Center C.carrier)))
    (hψ : ∀ n, ψ.1.app n =
      (λₗ n : 𝟙_ B.carrier ⊙ₗ n ≅ n).inv ≫ (ρᵣ (𝟙_ B.carrier ⊙ₗ n : N.carrier)).inv)
    (θ : 𝟙 P ⟶ P.actCenterObj (𝟙_ (Center A.carrier)) ≫ P.actCenterRightObj (𝟙_ (Center C.carrier)))
    (hθ : ∀ o, θ.1.app o =
      (λₗ o : 𝟙_ A.carrier ⊙ₗ o ≅ o).inv ≫ (ρᵣ (𝟙_ A.carrier ⊙ₗ o : P.carrier)).inv) :
    c.endProdUnit.hom ≫ c.endProdMap φ ψ ≫ c.endCentralHom (𝟙_ _) (𝟙_ _) = θ :=
  c.endHom_ext fun m n => by
    have hm : φ.1.app m ≫ (ρᵣ (𝟙_ A.carrier ⊙ₗ m : M.carrier)).hom =
        (λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).inv :=
      (congrArg (· ≫ _) (hφ m)).trans (unit_cancel_left m)
    have hn : ψ.1.app n ≫ (λₗ n : 𝟙_ B.carrier ⊙ₗ n ≅ n).hom ⊵ᵣ 𝟙_ C.carrier = (ρᵣ n).inv :=
      (congrArg (· ≫ _) (hψ n)).trans (unit_cancel_right n)
    simp only [comp₂_val_app, endProdUnit_hom_app, endProdMap_app, endCentralHom_app', hθ]
    exact c.unit_family m n _ _ hm hn

attribute [local instance] sectLUnitMonoidal sectRUnitMonoidal endofunctorMonoidalCategory
  CentralBimodule.leftAction CentralBimodule.rightAction

open Functor.LaxMonoidal

/-- Whiskering by an identity on both sides changes nothing. -/
private theorem id_whisker_comp_left {x : A.carrier} (m : M.carrier) (d : B.carrier) {r : M.carrier}
    (g : (x ⊙ₗ m : M.carrier) ⊙ᵣ d ⟶ r) : (𝟙 x ⊵ₗ m) ⊵ᵣ d ≫ g = g := by
  simp

/-- The two whiskerings of identities compose to the identity. -/
private theorem whisker_id_id (x : A.carrier) (m : M.carrier) (d : B.carrier) :
    (𝟙 x ⊵ₗ m) ⊵ᵣ d ≫ (x ⊙ₗ m : M.carrier) ⊴ᵣ 𝟙 d = 𝟙 _ := by
  simp

/-- The functor `a ↦ (a ⊙ₗ -) ⊙ᵣ 𝟙`. -/
abbrev leftCentral (M : FinBimodCat k A B) : DrinfeldCenter A.carrier ⥤ M.endCat :=
  (Prod.sectL (DrinfeldCenter A.carrier) (𝟙_ (DrinfeldCenter B.carrier)) ⋙ M.endCentreFunctor) ⋙
    DrinfeldCenter.forget M.endCat

/-- The functor `z ↦ (𝟙 ⊙ₗ -) ⊙ᵣ z`. -/
abbrev rightCentral (N : FinBimodCat k B C) : DrinfeldCenter C.carrier ⥤ N.endCat :=
  (Prod.sectR (𝟙_ (DrinfeldCenter B.carrier)) (DrinfeldCenter C.carrier) ⋙ N.endCentreFunctor) ⋙
    DrinfeldCenter.forget N.endCat

/-- The tensorator of the left central functor, componentwise. -/
private theorem μ_leftCentral_app (a a' : DrinfeldCenter A.carrier) (m : M.carrier) :
    ((endCat.toHom M).map (μ (leftCentral M) a a')).1.app m =
      ((BimoduleCategory.middleAssocIso a.1 (a'.1 ⊙ₗ m : M.carrier) (𝟙_ B.carrier)).inv ⊵ᵣ
          𝟙_ B.carrier ≫
        ((αₗ a.1 a'.1 m).inv ⊵ᵣ 𝟙_ B.carrier) ⊵ᵣ 𝟙_ B.carrier ≫
          (αᵣ ((a.1 ⊗ a'.1) ⊙ₗ m : M.carrier) (𝟙_ B.carrier) (𝟙_ B.carrier)).inv ≫
            ((a.1 ⊗ a'.1) ⊙ₗ m : M.carrier) ⊴ᵣ
              ((ρ_ (𝟙_ B.carrier)).hom ≫ (λ_ (𝟙_ B.carrier)).inv)) ≫
        ((a.1 ⊗ a'.1) ⊙ₗ m : M.carrier) ⊴ᵣ (λ_ (𝟙_ B.carrier)).hom := by
  change 𝟙 _ ≫ ((endCat.toHom M).map ((DrinfeldCenter.forget M.endCat).map
      (μ M.endCentreFunctor (a, 𝟙_ _) (a', 𝟙_ _) ≫ M.endCentreFunctor.map
        (Prod.mkHom (𝟙 (a ⊗ a')) (λ_ (𝟙_ (DrinfeldCenter B.carrier))).hom)))).1.app m = _
  exact (Category.id_comp _).trans (congrArg₂ (· ≫ ·) (μ_endCentreFunctor_app ..)
    ((endCentreFunctor_map_app ..).trans (id_whisker_comp_left _ _ _)))

/-- The tensorator of the right central functor, componentwise. -/
private theorem μ_rightCentral_app (z z' : DrinfeldCenter C.carrier) (n : N.carrier) :
    ((endCat.toHom N).map (μ (rightCentral N) z z')).1.app n =
      ((BimoduleCategory.middleAssocIso (𝟙_ B.carrier) (𝟙_ B.carrier ⊙ₗ n : N.carrier)
            z'.1).inv ⊵ᵣ z.1 ≫
        ((αₗ (𝟙_ B.carrier) (𝟙_ B.carrier) n).inv ⊵ᵣ z'.1) ⊵ᵣ z.1 ≫
          (αᵣ ((𝟙_ B.carrier ⊗ 𝟙_ B.carrier) ⊙ₗ n : N.carrier) z'.1 z.1).inv ≫
            ((𝟙_ B.carrier ⊗ 𝟙_ B.carrier) ⊙ₗ n : N.carrier) ⊴ᵣ (z.2.β z'.1).inv) ≫
        ((λ_ (𝟙_ B.carrier)).hom ⊵ₗ n) ⊵ᵣ (z.1 ⊗ z'.1) := by
  change 𝟙 _ ≫ ((endCat.toHom N).map ((DrinfeldCenter.forget N.endCat).map
      (μ N.endCentreFunctor (𝟙_ _, z) (𝟙_ _, z') ≫ N.endCentreFunctor.map
        (Prod.mkHom (λ_ (𝟙_ (DrinfeldCenter B.carrier))).hom (𝟙 (z ⊗ z')))))).1.app n = _
  exact (Category.id_comp _).trans (congrArg₂ (· ≫ ·) (μ_endCentreFunctor_app ..)
    ((endCentreFunctor_map_app ..).trans
      ((congrArg (_ ≫ ·) (MonoidalRightAction.actionHomRight_id _ _)).trans (Category.comp_id _))))

/-- The unit constraint of the left central functor, componentwise. -/
private theorem ε_leftCentral_app (m : M.carrier) :
    ((endCat.toHom M).map (ε (leftCentral M))).1.app m =
      (λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).inv ≫ (ρᵣ (𝟙_ A.carrier ⊙ₗ m : M.carrier)).inv := by
  change 𝟙 _ ≫ ((endCat.toHom M).map ((DrinfeldCenter.forget M.endCat).map
      (ε M.endCentreFunctor ≫ M.endCentreFunctor.map (X := 𝟙_ _) (Y := 𝟙_ _) (Prod.mkHom
        (𝟙 (𝟙_ (DrinfeldCenter A.carrier))) (𝟙 (𝟙_ (DrinfeldCenter B.carrier))))))).1.app m = _
  exact (Category.id_comp _).trans ((congrArg₂ (· ≫ ·) (ε_endCentreFunctor_app ..)
    ((endCentreFunctor_map_app ..).trans (whisker_id_id _ _ _))).trans (Category.comp_id _))

/-- The unit constraint of the right central functor, componentwise. -/
private theorem ε_rightCentral_app (n : N.carrier) :
    ((endCat.toHom N).map (ε (rightCentral N))).1.app n =
      (λₗ n : 𝟙_ B.carrier ⊙ₗ n ≅ n).inv ≫ (ρᵣ (𝟙_ B.carrier ⊙ₗ n : N.carrier)).inv := by
  change 𝟙 _ ≫ ((endCat.toHom N).map ((DrinfeldCenter.forget N.endCat).map
      (ε N.endCentreFunctor ≫ N.endCentreFunctor.map (X := 𝟙_ _) (Y := 𝟙_ _) (Prod.mkHom
        (𝟙 (𝟙_ (DrinfeldCenter B.carrier))) (𝟙 (𝟙_ (DrinfeldCenter C.carrier))))))).1.app n = _
  exact (Category.id_comp _).trans ((congrArg₂ (· ≫ ·) (ε_endCentreFunctor_app ..)
    ((endCentreFunctor_map_app ..).trans (whisker_id_id _ _ _))).trans (Category.comp_id _))

/-- The tensorator of the functor on pairs of central objects, componentwise. -/
private theorem μ_centre_app (p q : DrinfeldCenter A.carrier × DrinfeldCenter C.carrier)
    (o : P.carrier) :
    ((endCat.toHom P).map (μ (P.endCentreFunctor ⋙ DrinfeldCenter.forget P.endCat) p q)).1.app o =
      (BimoduleCategory.middleAssocIso p.1.1 (q.1.1 ⊙ₗ o : P.carrier) q.2.1).inv ⊵ᵣ p.2.1 ≫
        ((αₗ p.1.1 q.1.1 o).inv ⊵ᵣ q.2.1) ⊵ᵣ p.2.1 ≫
          (αᵣ ((p.1.1 ⊗ q.1.1) ⊙ₗ o : P.carrier) q.2.1 p.2.1).inv ≫
            ((p.1.1 ⊗ q.1.1) ⊙ₗ o : P.carrier) ⊴ᵣ (p.2.2.β q.2.1).inv :=
  (Category.id_comp _).trans (μ_endCentreFunctor_app P p.1 q.1 p.2 q.2 o)

/-- The unit constraint of the functor on pairs of central objects, componentwise. -/
private theorem ε_centre_app (o : P.carrier) :
    ((endCat.toHom P).map (ε (P.endCentreFunctor ⋙ DrinfeldCenter.forget P.endCat))).1.app o =
      (λₗ o : 𝟙_ A.carrier ⊙ₗ o ≅ o).inv ≫ (ρᵣ (𝟙_ A.carrier ⊙ₗ o : P.carrier)).inv :=
  (Category.id_comp _).trans (ε_endCentreFunctor_app P o)

/-- The central isomorphism is monoidal. -/
theorem isMonoidal_endCentralIso :
    letI := c.endProdMonoidal
    NatTrans.IsMonoidal c.endCentralIso.hom := by
  let := c.endProdMonoidal
  constructor
  · have key := congrArg (mopFunctor (EndMonoidal P)).map (c.endCentralHom_unit
      ((ε (leftCentral M)).unmop) ε_leftCentral_app ((ε (rightCentral N)).unmop) ε_rightCentral_app
      ((ε (P.endCentreFunctor ⋙ DrinfeldCenter.forget P.endCat)).unmop) ε_centre_app)
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (congrArg (· ≫ _) (c.uncurry_endProdFunctor_map _)))).trans ?_
    exact key
  · intro p q
    have key := congrArg (mopFunctor (EndMonoidal P)).map (c.endCentralHom_tensor
      p.1 q.1 p.2 q.2
      ((μ (leftCentral M) p.1 q.1).unmop) (μ_leftCentral_app p.1 q.1)
      ((μ (rightCentral N) p.2 q.2).unmop) (μ_rightCentral_app p.2 q.2)
      ((μ (P.endCentreFunctor ⋙ DrinfeldCenter.forget P.endCat) p q).unmop) (μ_centre_app p q))
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (congrArg (· ≫ _) (c.uncurry_endProdFunctor_map _)))).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact key

end TensorCat.FinBimodCat.Composite
