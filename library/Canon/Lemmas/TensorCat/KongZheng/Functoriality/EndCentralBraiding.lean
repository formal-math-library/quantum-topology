/-
The half-braidings of the outer centres on a composite are pairs of half-braidings.
-/
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndCentralMonoidal

/-!
# The half-braidings of the central isomorphism

For a composite `c` presenting `P` as `M ⊠_B N`:

* `TensorCat.FinBimodCat.Composite.endProdTensor_inv_app`: the inverse of the comparison of a
  composite of induced endofunctors, at `m ⊠ n`.
* `TensorCat.FinBimodCat.Composite.outerLineator_induced`: an induced endofunctor `F ⊠ G` commutes
  with the outer lineators through the lineators of `F` and of `G`.
* `TensorCat.FinBimodCat.Composite.endCentralIso_halfBraiding`: under the central isomorphism,
  the half-braiding of the image of `(a, z)` at `x ⊠ y` is the pair of the half-braidings at `x`
  and at `y`.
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

/-- A morphism whose composite with the map of an isomorphism is the identity is its inverse. -/
private theorem inv_app_aux {X Y : D} {a : X ⟶ Y} {b : Y ⟶ X} (e : Y ≅ X) (h : a ≫ b = 𝟙 X)
    (hb : b = e.hom) : a = e.inv := by
  subst hb
  rw [← Category.id_comp e.inv, ← h]
  simp

/-- The diagram chase that moves a natural transformation past the comparisons of a braiding. -/
private theorem braiding_aux {E G : D ⥤ D} (κ : E ⟶ G) (H : D ⥤ D) {o o' T V W₀ X' W : D}
    (eH : o ≅ o') {e : E.obj o' ≅ T} {p : T ⟶ G.obj o'} {U U' : D} (w : U ≅ T) {Y : D} {j₁ : T ⟶ Y}
    {j₂ : Y ⟶ V}
    (w' : U' ≅ V) (f : H.obj X' ≅ V) (eL : W₀ ≅ X') {r : X' ⟶ W} {t : G.obj o ⟶ H.obj W}
    (hκ : κ.app o' = e.hom ≫ p) (h : p ≫ G.map eH.inv ≫ t = (j₁ ≫ j₂) ≫ f.inv ≫ H.map r) :
    κ.app o ≫ t =
      (E.map eH.hom ≫ e.hom ≫ w.inv) ≫ (w.hom ≫ j₁ ≫ j₂ ≫ w'.inv) ≫
        (w'.hom ≫ f.inv ≫ H.map eL.inv) ≫ H.map (eL.hom ≫ r) := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp, Iso.map_inv_hom_id_assoc,
    ]
  rw [Category.assoc] at h
  rw [← h]
  rw [← reassoc_of% hκ, κ.naturality_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

end Auxiliary

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, v, v} k} {M : FinBimodCat k A B}
  {N : FinBimodCat k B C} {P : FinBimodCat k A C} (c : Composite M N P)

/-- The inverse of the comparison of a composite of induced endofunctors, at `m ⊠ n`. -/
theorem endProdTensor_inv_app (F F' : M ⟶ M) (G G' : N ⟶ N) (m : M.carrier) (n : N.carrier) :
    (c.endProdTensor F F' G G').inv.1.app ((c.functor.functor.obj m).obj n) =
      (c.endProdIso (F' ≫ F) (G' ≫ G) m n).hom ≫
        (c.endProdIso F G (F'.toFunctor.obj m) (G'.toFunctor.obj n)).inv ≫
          (c.endProd F G).toFunctor.map (c.endProdIso F' G' m n).inv := by
  refine (inv_app_aux ((c.endProd F G).toFunctor.mapIso (c.endProdIso F' G' m n) ≪≫
    c.endProdIso F G (F'.toFunctor.obj m) (G'.toFunctor.obj n) ≪≫
      (c.endProdIso (F' ≫ F) (G' ≫ G) m n).symm)
    (congrArg (fun t => t.1.app ((c.functor.functor.obj m).obj n))
      (c.endProdTensor F F' G G').inv_hom_id)
    (c.endProdTensor_hom_app F F' G G' m n)).trans ?_
  exact Category.assoc _ _ _

variable (x : M ⟶ M) (y : N ⟶ N)

/-- An induced endofunctor commutes with the outer lineators. -/
theorem outerLineator_induced (u : A.carrier) (d : C.carrier) (m : M.carrier) (n : N.carrier) :
    c.outerLineator u d (x.toFunctor.obj m) (y.toFunctor.obj n) ≫
        (u ⊴ₗ (c.endProdIso x y m n).inv) ⊵ᵣ d ≫
          μₗ (c.endProd x y).toFunctor u ((c.functor.functor.obj m).obj n) ⊵ᵣ d ≫
            μᵣ (c.endProd x y).toFunctor (u ⊙ₗ (c.functor.functor.obj m).obj n) d =
      ((c.functor.functor.map (μₗ x.toFunctor u m)).app (y.toFunctor.obj n ⊙ᵣ d) ≫
        (c.functor.functor.obj (x.toFunctor.obj (u ⊙ₗ m))).map (μᵣ y.toFunctor n d)) ≫
          (c.endProdIso x y (u ⊙ₗ m) (n ⊙ᵣ d)).inv ≫
            (c.endProd x y).toFunctor.map (c.outerLineator u d m n) := by
  obtain ⟨-, -, hl, hr⟩ := c.isInducedIso_endProdIso x y
  obtain ⟨-, h2, -, -, -⟩ := c.isBimoduleBalanced
  have e₁ : δₗ (c.functor.functor.flip.obj (y.toFunctor.obj n)) u (x.toFunctor.obj m) ≫
      u ⊴ₗ (c.endProdIso x y m n).inv ≫
        μₗ (c.endProd x y).toFunctor u ((c.functor.functor.obj m).obj n) =
      (c.functor.functor.map (μₗ x.toFunctor u m)).app (y.toFunctor.obj n) ≫
        (c.endProdIso x y (u ⊙ₗ m) n).inv ≫
          (c.endProd x y).toFunctor.map (δₗ (c.functor.functor.flip.obj n) u m) := by
    have hc : (c.functor.functor.map (μₗ x.toFunctor u m)).app (y.toFunctor.obj n) ≫
        (c.functor.functor.map (δₗ x.toFunctor u m)).app (y.toFunctor.obj n) = 𝟙 _ := by
      rw [← NatTrans.comp_app, ← Functor.map_comp, Functor.LeftLinear.μₗ_comp_δₗ]
      simp
    have ha : μₗ (c.endProd x y).toFunctor u ((c.functor.functor.obj m).obj n) ≫
        δₗ (c.endProd x y).toFunctor u ((c.functor.functor.obj m).obj n) = 𝟙 _ :=
      Functor.LeftLinear.μₗ_comp_δₗ _ _ _
    have : IsIso (δₗ (c.endProd x y).toFunctor u ((c.functor.functor.obj m).obj n) ≫
        u ⊴ₗ (c.endProdIso x y m n).hom) := inferInstance
    rw [← cancel_mono (δₗ (c.endProd x y).toFunctor u ((c.functor.functor.obj m).obj n) ≫
      u ⊴ₗ (c.endProdIso x y m n).hom)]
    simp only [Category.assoc]
    rw [reassoc_of% ha, ← MonoidalLeftAction.actionHomRight_comp, Iso.inv_hom_id, hl u m n,
      Iso.inv_hom_id_assoc, reassoc_of% hc]
    simp
  have e₂ : ∀ p : M.carrier, δᵣ (c.functor.functor.obj (x.toFunctor.obj p)) (y.toFunctor.obj n) d ≫
      (c.endProdIso x y p n).inv ⊵ᵣ d ≫
        μᵣ (c.endProd x y).toFunctor ((c.functor.functor.obj p).obj n) d =
      (c.functor.functor.obj (x.toFunctor.obj p)).map (μᵣ y.toFunctor n d) ≫
        (c.endProdIso x y p (n ⊙ᵣ d)).inv ≫
          (c.endProd x y).toFunctor.map (δᵣ (c.functor.functor.obj p) n d) := by
    intro p
    have hc : (c.functor.functor.obj (x.toFunctor.obj p)).map (μᵣ y.toFunctor n d) ≫
        (c.functor.functor.obj (x.toFunctor.obj p)).map (δᵣ y.toFunctor n d) = 𝟙 _ := by
      rw [← Functor.map_comp, Functor.RightLinear.μᵣ_comp_δᵣ]
      simp
    rw [← cancel_mono (δᵣ (c.endProd x y).toFunctor ((c.functor.functor.obj p).obj n) d ≫
      (c.endProdIso x y p n).hom ⊵ᵣ d)]
    simp only [Category.assoc]
    rw [Functor.RightLinear.μᵣ_comp_δᵣ_assoc, ← MonoidalRightAction.comp_actionHomLeft,
      Iso.inv_hom_id, hr p n d, Iso.inv_hom_id_assoc, reassoc_of% hc]
    simp
  have e₃ := congrArg (fun t => t ⊵ᵣ d) e₁
  simp only [MonoidalRightAction.comp_actionHomLeft] at e₃
  simp only [outerLineator, Functor.map_comp, Category.assoc]
  have hμ : (c.endProd x y).toFunctor.map (δₗ (c.functor.functor.flip.obj n) u m) ⊵ᵣ d ≫
      μᵣ (c.endProd x y).toFunctor (u ⊙ₗ (c.functor.functor.obj m).obj n) d = _ :=
    μᵣ_naturality_left _ _ _
  rw [reassoc_of% e₃, hμ, ← reassoc_of% h2]
  have e₄ := congrArg (· ≫ (c.endProd x y).toFunctor.map
    (δₗ (c.functor.functor.flip.obj n) u m ⊵ᵣ d)) (e₂ (u ⊙ₗ m))
  simp only [Category.assoc] at e₄
  exact congrArg (_ ≫ ·) e₄

/-- The family behind `endCentralHom_halfBraiding`. -/
private theorem braiding_family (u : A.carrier) (d : C.carrier) (m : M.carrier) (n : N.carrier)
    {p : M.carrier} {q : N.carrier} {r : p ⟶ u ⊙ₗ m} {s : q ⟶ n ⊙ᵣ d}
    {R : M.carrier} {S : N.carrier} {φ : R ⟶ x.toFunctor.obj p} {ψ : S ⟶ y.toFunctor.obj q}
    {r' : R ⟶ u ⊙ₗ x.toFunctor.obj m} {s' : S ⟶ y.toFunctor.obj n ⊙ᵣ d}
    (hm : φ ≫ x.toFunctor.map r = r' ≫ μₗ x.toFunctor u m)
    (hn : ψ ≫ y.toFunctor.map s = s' ≫ μᵣ y.toFunctor n d) :
    ((c.functor.functor.map r').app S ≫
        (c.functor.functor.obj (u ⊙ₗ x.toFunctor.obj m)).map s' ≫
          c.outerLineator u d (x.toFunctor.obj m) (y.toFunctor.obj n)) ≫
        (u ⊴ₗ (c.endProdIso x y m n).inv) ⊵ᵣ d ≫
          μₗ (c.endProd x y).toFunctor u ((c.functor.functor.obj m).obj n) ⊵ᵣ d ≫
            μᵣ (c.endProd x y).toFunctor (u ⊙ₗ (c.functor.functor.obj m).obj n) d =
      ((c.functor.functor.map φ).app S ≫ (c.functor.functor.obj (x.toFunctor.obj p)).map ψ) ≫
        (c.endProdIso x y p q).inv ≫ (c.endProd x y).toFunctor.map
          ((c.functor.functor.map r).app q ≫ (c.functor.functor.obj (u ⊙ₗ m)).map s ≫
            c.outerLineator u d m n) := by
  obtain ⟨hN, -, -, -⟩ := c.isInducedIso_endProdIso x y
  have e : (c.endProdIso x y p q).inv ≫ (c.endProd x y).toFunctor.map
      ((c.functor.functor.map r).app q ≫ (c.functor.functor.obj (u ⊙ₗ m)).map s) =
      ((c.functor.functor.map (x.toFunctor.map r)).app (y.toFunctor.obj q) ≫
        (c.functor.functor.obj (x.toFunctor.obj (u ⊙ₗ m))).map (y.toFunctor.map s)) ≫
          (c.endProdIso x y (u ⊙ₗ m) (n ⊙ᵣ d)).inv := by
    rw [Iso.inv_comp_eq, ← cancel_mono (c.endProdIso x y (u ⊙ₗ m) (n ⊙ᵣ d)).hom, hN]
    simp
  rw [← Category.assoc ((c.functor.functor.map r).app q), Functor.map_comp
    ((c.endProd x y).toFunctor), reassoc_of% e]
  simp only [Category.assoc]
  rw [c.outerLineator_induced x y u d m n]
  simp only [Category.assoc]
  simp only [NatTrans.naturality_assoc, ← Functor.map_comp_assoc, ← NatTrans.comp_app_assoc,
    ← Functor.map_comp, hm, hn]

/-- The left lineator followed by the right unitor is the left lineator alone. -/
private theorem braiding_left_aux (u : A.carrier) (m : M.carrier) :
    (μₗ x.toFunctor u m ⊵ᵣ 𝟙_ B.carrier ≫ μᵣ x.toFunctor (u ⊙ₗ m) (𝟙_ B.carrier)) ≫
        x.toFunctor.map (ρᵣ (u ⊙ₗ m : M.carrier)).hom =
      (ρᵣ (u ⊙ₗ x.toFunctor.obj m : M.carrier)).hom ≫ μₗ x.toFunctor u m := by
  simp

/-- The right lineator at the unit followed by the left unitor is the right lineator alone. -/
private theorem braiding_right_aux (d : C.carrier) (n : N.carrier) :
    (μₗ y.toFunctor (𝟙_ B.carrier) n ⊵ᵣ d ≫ μᵣ y.toFunctor (𝟙_ B.carrier ⊙ₗ n) d) ≫
        y.toFunctor.map ((λₗ n : 𝟙_ B.carrier ⊙ₗ n ≅ n).hom ⊵ᵣ d) =
      (λₗ (y.toFunctor.obj n) : 𝟙_ B.carrier ⊙ₗ _ ≅ _).hom ⊵ᵣ d ≫ μᵣ y.toFunctor n d := by
  rw [Category.assoc, ← μᵣ_naturality_left, ← MonoidalRightAction.comp_actionHomLeft_assoc]
  simp

/-- The half-braiding of the outer centres at an induced endofunctor. -/
theorem endCentralHom_halfBraiding (a : Center A.carrier) (z : Center C.carrier)
    (φ : x ≫ leftFactor M a ⟶ leftFactor M a ≫ x)
    (hφ : ∀ m, φ.1.app m =
      μₗ x.toFunctor a.1 m ⊵ᵣ 𝟙_ B.carrier ≫ μᵣ x.toFunctor (a.1 ⊙ₗ m) (𝟙_ B.carrier))
    (ψ : y ≫ rightFactor N z ⟶ rightFactor N z ≫ y)
    (hψ : ∀ n, ψ.1.app n =
      μₗ y.toFunctor (𝟙_ B.carrier) n ⊵ᵣ z.1 ≫ μᵣ y.toFunctor (𝟙_ B.carrier ⊙ₗ n) z.1)
    (θ : c.endProd x y ≫ P.actCenterObj a ≫ P.actCenterRightObj z ⟶
      (P.actCenterObj a ≫ P.actCenterRightObj z) ≫ c.endProd x y)
    (hθ : ∀ o, θ.1.app o = μₗ (c.endProd x y).toFunctor a.1 o ⊵ᵣ z.1 ≫
      μᵣ (c.endProd x y).toFunctor (a.1 ⊙ₗ o) z.1) :
    Bicategory.whiskerLeft (c.endProd x y) (c.endCentralHom a z) ≫ θ =
      (c.endProdTensor (leftFactor M a) x (rightFactor N z) y).hom ≫ c.endProdMap φ ψ ≫
        (c.endProdTensor x (leftFactor M a) y (rightFactor N z)).inv ≫
          Bicategory.whiskerRight (c.endCentralHom a z) (c.endProd x y) :=
  c.endHom_ext fun m n => by
    simp only [comp₂_val_app, whiskerLeft_val_app, whiskerRight_val_app, endProdTensor_hom_app,
      endProdTensor_inv_app, endProdMap_app, endCentralHom_app', hθ]
    exact braiding_aux (c.endCentralHom a z).1 (c.endProd x y).toFunctor
      (c.endProdIso x y m n) _ _ (c.endProdIso x y _ _)
      (c.endProdIso (leftFactor M a) (rightFactor N z) m n)
      (c.endCentralHom_app' _ _)
      (c.braiding_family x y a.1 z.1 m n
        ((congrArg (· ≫ _) (hφ m)).trans (braiding_left_aux x a.1 m))
        ((congrArg (· ≫ _) (hψ n)).trans (braiding_right_aux y z.1 n)))

attribute [local instance] sectLUnitMonoidal sectRUnitMonoidal endofunctorMonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- Under the central isomorphism the half-braiding of the image of a pair at `x ⊠ y` is the pair
of half-braidings. -/
theorem endCentralIso_halfBraiding (p : DrinfeldCenter A.carrier × DrinfeldCenter C.carrier)
    (X : M.endCat) (Y : N.endCat) :
    letI := c.endProdMonoidal
    c.endCentralIso.hom.app p ▷ (Functor.uncurry.obj c.endProdFunctor).obj (X, Y) ≫
        (DrinfeldCenter.halfBraiding (P.endCentreFunctor.obj p)
          ((Functor.uncurry.obj c.endProdFunctor).obj (X, Y))).hom =
      μ (Functor.uncurry.obj c.endProdFunctor) ((leftCentral M).obj p.1, (rightCentral N).obj p.2)
          (X, Y) ≫
        (Functor.uncurry.obj c.endProdFunctor).map
          (Prod.mkHom (DrinfeldCenter.halfBraiding (M.endCentreFunctor.obj (p.1, 𝟙_ _)) X).hom
            (DrinfeldCenter.halfBraiding (N.endCentreFunctor.obj (𝟙_ _, p.2)) Y).hom) ≫
          δ (Functor.uncurry.obj c.endProdFunctor) (X, Y)
            ((leftCentral M).obj p.1, (rightCentral N).obj p.2) ≫
            (Functor.uncurry.obj c.endProdFunctor).obj (X, Y) ◁ c.endCentralIso.hom.app p := by
  let := c.endProdMonoidal
  have key := congrArg (mopFunctor (EndMonoidal P)).map (c.endCentralHom_halfBraiding
    X.unmop Y.unmop p.1 p.2
    ((DrinfeldCenter.halfBraiding (M.endCentreFunctor.obj (p.1, 𝟙_ _)) X).hom.unmop)
    (endCentreFunctor_halfBraiding_app M p.1 (𝟙_ _) X)
    ((DrinfeldCenter.halfBraiding (N.endCentreFunctor.obj (𝟙_ _, p.2)) Y).hom.unmop)
    (endCentreFunctor_halfBraiding_app N (𝟙_ _) p.2 Y)
    ((DrinfeldCenter.halfBraiding (P.endCentreFunctor.obj p)
      ((Functor.uncurry.obj c.endProdFunctor).obj (X, Y))).hom.unmop)
    (endCentreFunctor_halfBraiding_app P p.1 p.2 _))
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (congrArg (· ≫ _)
    (c.uncurry_endProdFunctor_map _))).symm
  exact key

end TensorCat.FinBimodCat.Composite
