/-
The balancing of the product of endofunctor categories is compatible with composition.
-/
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndBalancing
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndProductMonoidal

/-!
# Balancing and composition

* `TensorCat.FinBimodCat.Composite.endBalancing_tensor_left`,
  `TensorCat.FinBimodCat.Composite.endBalancing_tensor_right`: the balancing of a factor of a
  composite of induced endofunctors is the balancing of the composite, through the commutation
  of the other factor with the acting object.
-/

noncomputable section

namespace TensorCat.FinBimodCat.Composite

open CategoryTheory MonoidalCategory BalancedFunctor

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v

section Auxiliary

variable {D : Type*} [Category D]

/-- The diagram chase for the compatibility with composition on the left. -/
private theorem left_aux {H H₁ : D ⥤ D} (θ : H ⟶ H₁) {o o' R S₁ S₂ R'' T T' E Z : D}
    (u : o ⟶ o') {e : H.obj o' ⟶ R} (e₁ : H₁.obj o' ≅ R'') {p₁ : R ⟶ S₁} {p₂ : S₁ ⟶ S₂}
    {p₃ : S₂ ⟶ R''} {R₁ R₂ R₃ : D} {A' : R ⟶ R₁} {i₁ : R₁ ⟶ R₁} (hi₁ : i₁ = 𝟙 R₁)
    {l₁ : R₁ ⟶ R₂} {l₂ : R₂ ⟶ R₃} {l₃ : R₃ ⟶ R''} {i₂ i₃ : R'' ⟶ R''}
    (hi₂ : i₂ = 𝟙 R'') (hi₃ : i₃ = 𝟙 R'') (w : T ≅ R) (w' : T' ≅ R₁) (w'' : E ≅ R'') (z : R'' ⟶ Z)
    (hθ : θ.app o' = e ≫ p₁ ≫ p₂ ≫ p₃ ≫ e₁.inv)
    (h : p₁ ≫ p₂ ≫ p₃ = A' ≫ l₁ ≫ l₂ ≫ l₃) :
    θ.app o ≫ H₁.map u ≫ e₁.hom ≫ z =
      (H.map u ≫ e ≫ w.inv) ≫ (w.hom ≫ A' ≫ i₁ ≫ w'.inv) ≫
        (w'.hom ≫ l₁ ≫ l₂ ≫ l₃ ≫ w''.inv) ≫ w''.hom ≫ i₂ ≫ i₃ ≫ z := by
  subst hi₁ hi₂ hi₃
  rw [← θ.naturality_assoc, hθ]
  simp [reassoc_of% h]

/-- The diagram chase for the compatibility with composition on the right. -/
private theorem right_aux (H : D ⥤ D) {o X X₁ X₂ Y W R R₂ R₃ R₄ U T T' E Z : D} {a : o ⟶ X}
    {p₁ : X ⟶ X₁} {p₂ : X₁ ⟶ X₂} {p₃ : X₂ ⟶ Y} (e' : W ≅ Y) {f : H.obj Y ⟶ U}
    {e : H.obj X ⟶ R} {A' i₁ : R ⟶ R} (hA : A' = 𝟙 R) (hi₁ : i₁ = 𝟙 R) {l₁ : R ⟶ R₂}
    {l₂ : R₂ ⟶ R₃} {l₃ : R₃ ⟶ R₄} {i₂ : R₄ ⟶ R₄} (hi₂ : i₂ = 𝟙 R₄) {ψ : R₄ ⟶ U}
    (w : T ≅ R) (w' : T' ≅ R) (w'' : E ≅ R₄) (z : U ⟶ Z)
    (h : H.map (p₁ ≫ p₂ ≫ p₃) ≫ f = e ≫ l₁ ≫ l₂ ≫ l₃ ≫ ψ) :
    H.map (a ≫ p₁ ≫ p₂ ≫ p₃ ≫ e'.inv) ≫ H.map e'.hom ≫ f ≫ z =
      (H.map a ≫ e ≫ w.inv) ≫ (w.hom ≫ A' ≫ i₁ ≫ w'.inv) ≫
        (w'.hom ≫ l₁ ≫ l₂ ≫ l₃ ≫ w''.inv) ≫ w''.hom ≫ i₂ ≫ ψ ≫ z := by
  subst hA hi₁ hi₂
  simp [← reassoc_of% h]

end Auxiliary

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, v, v} k} {M : FinBimodCat k A B}
  {N : FinBimodCat k B C} {P : FinBimodCat k A C} (c : Composite M N P)

/-- The balancing behind an endofunctor `x₂`, on `M`. -/
theorem left_square (x₁ x₂ : M ⟶ M) (m : M.carrier) (d : B.carrier) :
    x₁.toFunctor.map (μₗ x₂.toFunctor (𝟙_ A.carrier) m ⊵ᵣ d ≫
          μᵣ x₂.toFunctor (𝟙_ A.carrier ⊙ₗ m) d) ≫
        (x₂ ≫ x₁).toFunctor.map ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ d) ≫
          δᵣ (x₂ ≫ x₁).toFunctor m d =
      x₁.toFunctor.map ((λₗ (x₂.toFunctor.obj m) :
          𝟙_ A.carrier ⊙ₗ x₂.toFunctor.obj m ≅ x₂.toFunctor.obj m).hom ⊵ᵣ d) ≫
        δᵣ x₁.toFunctor (x₂.toFunctor.obj m) d := by
  change _ ≫ x₁.toFunctor.map (x₂.toFunctor.map _) ≫
      x₁.toFunctor.map (δᵣ x₂.toFunctor m d) ≫ δᵣ x₁.toFunctor (x₂.toFunctor.obj m) d = _
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  congr 2
  simp [← μᵣ_naturality_left, ← MonoidalRightAction.comp_actionHomLeft]

/-- The balancing behind an endofunctor `x₂`, in the composite. -/
theorem left_square_app (x₁ x₂ : M ⟶ M) (m : M.carrier) (d : B.carrier) {z W : N.carrier}
    (r : d ⊙ₗ z ⟶ W) :
    (c.functor.functor.map (x₁.toFunctor.map ((λₗ (x₂.toFunctor.obj m) :
          𝟙_ A.carrier ⊙ₗ x₂.toFunctor.obj m ≅ x₂.toFunctor.obj m).hom ⊵ᵣ d) ≫
        δᵣ x₁.toFunctor (x₂.toFunctor.obj m) d)).app z ≫
        (c.functor.balancing (x₁.toFunctor.obj (x₂.toFunctor.obj m)) d z).hom ≫
          (c.functor.functor.obj (x₁.toFunctor.obj (x₂.toFunctor.obj m))).map r =
      (c.functor.functor.map (x₁.toFunctor.map (μₗ x₂.toFunctor (𝟙_ A.carrier) m ⊵ᵣ d ≫
          μᵣ x₂.toFunctor (𝟙_ A.carrier ⊙ₗ m) d))).app z ≫
        (c.functor.functor.map ((x₂ ≫ x₁).toFunctor.map
            ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ d) ≫ δᵣ (x₂ ≫ x₁).toFunctor m d)).app z ≫
          (c.functor.balancing (x₁.toFunctor.obj (x₂.toFunctor.obj m)) d z).hom ≫
            (c.functor.functor.obj (x₁.toFunctor.obj (x₂.toFunctor.obj m))).map r := by
  exact (congrArg (fun t => (c.functor.functor.map t).app z ≫
      (c.functor.balancing (x₁.toFunctor.obj (x₂.toFunctor.obj m)) d z).hom ≫
        (c.functor.functor.obj (x₁.toFunctor.obj (x₂.toFunctor.obj m))).map r)
      (left_square x₁ x₂ m d).symm).trans
    ((congrArg (fun t => NatTrans.app t z ≫ _) (Functor.map_comp c.functor.functor _ _)).trans
      (Category.assoc _ _ _))

/-- The balancing in front of an endofunctor `y₁`, on `N`. -/
theorem right_unit_square (y₁ : N ⟶ N) (d : B.carrier) (p : N.carrier) :
    μₗ y₁.toFunctor d p ≫ y₁.toFunctor.map (ρᵣ (d ⊙ₗ p)).inv =
      (ρᵣ (d ⊙ₗ y₁.toFunctor.obj p)).inv ≫ μₗ y₁.toFunctor d p ⊵ᵣ 𝟙_ C.carrier ≫
        μᵣ y₁.toFunctor (d ⊙ₗ p) (𝟙_ C.carrier) := by
  simp

/-- The balancing behind an endofunctor of `P`. -/
theorem right_square (x₁ x₂ : M ⟶ M) (y₁ : N ⟶ N) (m : M.carrier) (d : B.carrier)
    (p : N.carrier) :
    (c.endProd x₁ y₁).toFunctor.map
          ((c.functor.functor.map (x₂.toFunctor.map
              ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ d) ≫ δᵣ x₂.toFunctor m d)).app p ≫
            (c.functor.balancing (x₂.toFunctor.obj m) d p).hom ≫
              (c.functor.functor.obj (x₂.toFunctor.obj m)).map (ρᵣ (d ⊙ₗ p)).inv) ≫
        (c.endProdIso x₁ y₁ (x₂.toFunctor.obj m) ((d ⊙ₗ p) ⊙ᵣ 𝟙_ C.carrier)).hom =
      (c.endProdIso x₁ y₁ (x₂.toFunctor.obj ((𝟙_ A.carrier ⊙ₗ m) ⊙ᵣ d)) p).hom ≫
        (c.functor.functor.map ((x₂ ≫ x₁).toFunctor.map
            ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ d) ≫ δᵣ (x₂ ≫ x₁).toFunctor m d)).app
            (y₁.toFunctor.obj p) ≫
          (c.functor.balancing (x₁.toFunctor.obj (x₂.toFunctor.obj m)) d
              (y₁.toFunctor.obj p)).hom ≫
            (c.functor.functor.obj (x₁.toFunctor.obj (x₂.toFunctor.obj m))).map
                (ρᵣ (d ⊙ₗ y₁.toFunctor.obj p)).inv ≫
              (c.functor.functor.obj (x₁.toFunctor.obj (x₂.toFunctor.obj m))).map
                (μₗ y₁.toFunctor d p ⊵ᵣ 𝟙_ C.carrier ≫
                  μᵣ y₁.toFunctor (d ⊙ₗ p) (𝟙_ C.carrier)) := by
  obtain ⟨hn, hb, -, -⟩ := c.isInducedIso_endProdIso x₁ y₁
  have h₁ : ∀ {a a' : M.carrier} (f : a ⟶ a') (q : N.carrier),
      (c.endProd x₁ y₁).toFunctor.map ((c.functor.functor.map f).app q) ≫
          (c.endProdIso x₁ y₁ a' q).hom =
        (c.endProdIso x₁ y₁ a q).hom ≫
          (c.functor.functor.map (x₁.toFunctor.map f)).app (y₁.toFunctor.obj q) := by
    intro a a' f q
    simpa using hn f (𝟙 q)
  have h₂ : ∀ (a : M.carrier) {q q' : N.carrier} (g : q ⟶ q'),
      (c.endProd x₁ y₁).toFunctor.map ((c.functor.functor.obj a).map g) ≫
          (c.endProdIso x₁ y₁ a q').hom =
        (c.endProdIso x₁ y₁ a q).hom ≫
          (c.functor.functor.obj (x₁.toFunctor.obj a)).map (y₁.toFunctor.map g) := by
    intro a q q' g
    simpa using hn (𝟙 a) g
  have h₃ : ∀ (a : M.carrier) (q : N.carrier),
      (c.endProd x₁ y₁).toFunctor.map (c.functor.balancing a d q).hom ≫
          (c.endProdIso x₁ y₁ a (d ⊙ₗ q)).hom =
        (c.endProdIso x₁ y₁ (a ⊙ᵣ d) q).hom ≫
          (c.functor.functor.map (δᵣ x₁.toFunctor a d)).app (y₁.toFunctor.obj q) ≫
            (c.functor.balancing (x₁.toFunctor.obj a) d (y₁.toFunctor.obj q)).hom ≫
              (c.functor.functor.obj (x₁.toFunctor.obj a)).map (μₗ y₁.toFunctor d q) := by
    intro a q
    rw [← reassoc_of% (hb a d q), ← Functor.map_comp (c.functor.functor.obj _),
      Functor.LeftLinear.δₗ_comp_μₗ, CategoryTheory.Functor.map_id, Category.comp_id]
  change _ = _ ≫ (c.functor.functor.map (x₁.toFunctor.map (x₂.toFunctor.map _) ≫
    x₁.toFunctor.map (δᵣ x₂.toFunctor m d) ≫
      δᵣ x₁.toFunctor (x₂.toFunctor.obj m) d)).app _ ≫ _
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [h₂, reassoc_of% (h₃ (x₂.toFunctor.obj m) p), reassoc_of% (h₁ (δᵣ x₂.toFunctor m d) p),
    reassoc_of% (h₁ (x₂.toFunctor.map ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ d)) p),
    ← Functor.map_comp (c.functor.functor.obj _) (μₗ y₁.toFunctor d p), right_unit_square]
  simp only [Functor.map_comp]
  exact congrArg (_ ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

/-- The balancing commutes with composition by a product of endofunctors on the left. -/
theorem endBalancing_tensor_left (x₁ x₂ : M ⟶ M) (b : Center B.carrier) (y₁ y₂ : N ⟶ N)
    (ξ : x₂ ≫ rightFactor M b ≫ x₁ ⟶ rightFactor M b ≫ x₂ ≫ x₁)
    (hξ : ∀ m, ξ.1.app m = x₁.toFunctor.map (μₗ x₂.toFunctor (𝟙_ A.carrier) m ⊵ᵣ b.1 ≫
      μᵣ x₂.toFunctor (𝟙_ A.carrier ⊙ₗ m) b.1))
    (ζ : (y₂ ≫ y₁) ≫ leftFactor N b ⟶ y₂ ≫ y₁ ≫ leftFactor N b)
    (hζ : ∀ n, ζ.1.app n = 𝟙 _) :
    Bicategory.whiskerLeft (c.endProd x₂ y₂) (c.endBalancing x₁ b y₁).hom ≫
        (c.endProdTensor x₁ x₂ (y₁ ≫ leftFactor N b) y₂).hom =
      (c.endProdTensor (rightFactor M b ≫ x₁) x₂ y₁ y₂).hom ≫ c.endProdMap ξ (𝟙 _) ≫
        (c.endBalancing (x₂ ≫ x₁) b (y₂ ≫ y₁)).hom ≫ c.endProdMap (𝟙 _) ζ :=
  c.endHom_ext fun m n => by
    simp only [comp₂_val_app, whiskerLeft_val_app, endProdTensor_hom_app, endProdMap_app,
      endBalancing, asIso_hom, endBalancingHom_app]
    exact left_aux (c.endBalancingHom x₁ b y₁).1 _
      (c.endProdIso x₁ (y₁ ≫ leftFactor N b) (x₂.toFunctor.obj m) (y₂.toFunctor.obj n))
      (CategoryTheory.Functor.map_id _ _)
      (congrArg (fun t => NatTrans.app t _) (CategoryTheory.Functor.map_id c.functor.functor _))
      ((congrArg _ (hζ n)).trans (CategoryTheory.Functor.map_id _ _))
      (c.endProdIso ((x₂ ≫ rightFactor M b ≫ x₁)) (y₂ ≫ y₁) m n)
      (c.endProdIso (rightFactor M b ≫ x₂ ≫ x₁) (y₂ ≫ y₁) m n)
      (c.endProdIso (x₂ ≫ x₁) ((y₂ ≫ y₁) ≫ leftFactor N b) m n) _
      (c.endBalancingHom_app x₁ b y₁ _ _)
      (by
        rw [hξ]
        exact c.left_square_app x₁ x₂ m b.1 _)

/-- The balancing commutes with composition by a product of endofunctors on the right. -/
theorem endBalancing_tensor_right (x₁ x₂ : M ⟶ M) (b : Center B.carrier) (y₁ y₂ : N ⟶ N)
    (ξ : (rightFactor M b ≫ x₂) ≫ x₁ ⟶ rightFactor M b ≫ x₂ ≫ x₁)
    (hξ : ∀ m, ξ.1.app m = 𝟙 _)
    (ζ : (y₂ ≫ y₁) ≫ leftFactor N b ⟶ (y₂ ≫ leftFactor N b) ≫ y₁)
    (hζ : ∀ n, ζ.1.app n = μₗ y₁.toFunctor b.1 (y₂.toFunctor.obj n) ⊵ᵣ 𝟙_ C.carrier ≫
      μᵣ y₁.toFunctor (b.1 ⊙ₗ y₂.toFunctor.obj n) (𝟙_ C.carrier)) :
    Bicategory.whiskerRight (c.endBalancing x₂ b y₂).hom (c.endProd x₁ y₁) ≫
        (c.endProdTensor x₁ x₂ y₁ (y₂ ≫ leftFactor N b)).hom =
      (c.endProdTensor x₁ (rightFactor M b ≫ x₂) y₁ y₂).hom ≫ c.endProdMap ξ (𝟙 _) ≫
        (c.endBalancing (x₂ ≫ x₁) b (y₂ ≫ y₁)).hom ≫ c.endProdMap (𝟙 _) ζ :=
  c.endHom_ext fun m n => by
    simp only [comp₂_val_app, whiskerRight_val_app, endProdTensor_hom_app, endProdMap_app,
      endBalancing, asIso_hom, endBalancingHom_app]
    exact right_aux (c.endProd x₁ y₁).toFunctor
      (c.endProdIso x₂ (y₂ ≫ leftFactor N b) m n)
      ((congrArg (fun t => (c.functor.functor.map t).app _) (hξ m)).trans
        (congrArg (fun t => NatTrans.app t _) (CategoryTheory.Functor.map_id c.functor.functor _)))
      (CategoryTheory.Functor.map_id _ _)
      (congrArg (fun t => NatTrans.app t _) (CategoryTheory.Functor.map_id c.functor.functor _))
      (c.endProdIso ((rightFactor M b ≫ x₂) ≫ x₁) (y₂ ≫ y₁) m n)
      (c.endProdIso (rightFactor M b ≫ x₂ ≫ x₁) (y₂ ≫ y₁) m n)
      (c.endProdIso (x₂ ≫ x₁) ((y₂ ≫ y₁) ≫ leftFactor N b) m n) _
      (by
        rw [hζ]
        exact c.right_square x₁ x₂ y₁ m b.1 (y₂.toFunctor.obj n))

end TensorCat.FinBimodCat.Composite
