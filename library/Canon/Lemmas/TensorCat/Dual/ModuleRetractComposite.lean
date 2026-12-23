/-
Objects of a composite of finite bimodule categories over a module category that is a
retract of the acting category.
-/
import Canon.Lemmas.TensorCat.Dual.BracketingLeftLinear
import Canon.Lemmas.TensorCat.Dual.ModuleRetract
import Canon.Lemmas.TensorCat.InducedTransformationExistence

/-!
# Composites over a module category that is a retract of the acting category

Let `c` present `Z` as the composite of finite bimodule categories `I` and `J`, the relative
Deligne tensor product `(i, j) ↦ i ⊠ j` over the middle category `W`, and let `R` exhibit the
left module category `J` as a retract of `W` (`TensorCat.LeftModuleRetract`), by a right exact
linear functor `R.functor : J ⥤ W` and an object `R.point` of `J`. Then every object of `Z`
is a retract of an object `i ⊠ R.point`.

The functor `(i, j) ↦ i ⊙ᵣ R.functor j` is balanced, so it induces a functor `G₁ : Z ⥤ I` with
`G₁ (i ⊠ j) ≅ i ⊙ᵣ R.functor j`. The morphisms
`i ⊠ j ⟶ i ⊠ (R.functor j ⊙ₗ R.point) ≅ (i ⊙ᵣ R.functor j) ⊠ R.point ≅ G₁ (i ⊠ j) ⊠ R.point`
made of the inclusions of `R` and the balancing of `c`, and the morphisms back made of the
retractions of `R`, are natural and compatible with the balancing, because the inclusions and
the retractions of `R` commute with the actions. They are therefore the components of two
natural transformations between the identity functor of `Z` and the functor
`ζ ↦ G₁ ζ ⊠ R.point`, whose composite is the identity because it is so at the objects `i ⊠ j`.

## Main results

* `TensorCat.FinBimodCat.Composite.exists_retract_of_leftModuleRetract`: every object of the
  composite is a retract of an object `i ⊠ R.point`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

universe w

variable {k : Type w} [Field k]

namespace FinBimodCat

/-- **Composites over a retract of the acting category.** Let `c` present `Z` as the composite
`(i, j) ↦ i ⊠ j` of finite bimodule categories `I` and `J` over `W`, and let `R` exhibit the
left `W`-module category `J` as a retract of `W`, with a right exact linear functor
`R.functor`. Then every object `ζ` of `Z` is a retract of an object `i ⊠ R.point`. -/
theorem Composite.exists_retract_of_leftModuleRetract {A W B : FinTensorCat.{w, w, w + 1} k}
    {I : FinBimodCat k A W} {J : FinBimodCat k W B} {Z : FinBimodCat k A B}
    (c : Composite I J Z) (R : LeftModuleRetract W.carrier J.carrier)
    (hR : IsRightExactLinear k R.functor) (ζ : Z.carrier) :
    ∃ (i : I.carrier) (s : ζ ⟶ (c.functor.functor.obj i).obj R.point)
      (r : (c.functor.functor.obj i).obj R.point ⟶ ζ), s ≫ r = 𝟙 ζ := by
  obtain ⟨G₁, hG₁, e, e₁, e₂, e₃⟩ : ∃ (G₁ : Z.carrier ⥤ I.carrier)
      (_ : IsRightExactLinear k G₁)
      (e : ∀ (i : I.carrier) (j : J.carrier),
        G₁.obj ((c.functor.functor.obj i).obj j) ≅ i ⊙ᵣ R.functor.obj j),
      (∀ {i i' : I.carrier} (f : i ⟶ i') (j : J.carrier),
        G₁.map ((c.functor.functor.map f).app j) ≫ (e i' j).hom =
          (e i j).hom ≫ f ⊵ᵣ R.functor.obj j) ∧
      (∀ (i : I.carrier) {j j' : J.carrier} (g : j ⟶ j'),
        G₁.map ((c.functor.functor.obj i).map g) ≫ (e i j').hom =
          (e i j).hom ≫ i ⊴ᵣ R.functor.map g) ∧
      ∀ (i : I.carrier) (w : W.carrier) (j : J.carrier),
        G₁.map (c.functor.balancing i w j).hom ≫ (e i (w ⊙ₗ j)).hom =
          (e (i ⊙ᵣ w) j).hom ≫ (αᵣ i w (R.functor.obj j)).inv ≫ i ⊴ᵣ μₗ R.functor w j := by
    have hI := I.isFiniteAbelian.abelian
    let T := (BalancedFunctor.ofRightAction k W.carrier I.carrier
      I.rightAction_bilinear).restrictRight R.functor hR
    -- balanced functors to an abelian category factor through the composite
    have lift : ∀ (L : Type (w + 1)) [Category.{w} L] [p : Preadditive L] [Linear k L]
        (_ : ∃ a : Abelian L, a.toPreadditive = p)
        (T : BalancedFunctor k W.carrier I.carrier J.carrier L),
        ∃ (G : Z.carrier ⥤ L) (_ : IsRightExactLinear k G)
          (e : ∀ (i : I.carrier) (j : J.carrier),
            G.obj ((c.functor.functor.obj i).obj j) ≅ (T.functor.obj i).obj j),
          (∀ {i i' : I.carrier} (f : i ⟶ i') (j : J.carrier),
            G.map ((c.functor.functor.map f).app j) ≫ (e i' j).hom =
              (e i j).hom ≫ (T.functor.map f).app j) ∧
          (∀ (i : I.carrier) {j j' : J.carrier} (g : j ⟶ j'),
            G.map ((c.functor.functor.obj i).map g) ≫ (e i j').hom =
              (e i j).hom ≫ (T.functor.obj i).map g) ∧
          ∀ (i : I.carrier) (w : W.carrier) (j : J.carrier),
            G.map (c.functor.balancing i w j).hom ≫ (e i (w ⊙ₗ j)).hom =
              (e (i ⊙ᵣ w) j).hom ≫ (T.balancing i w j).hom := by
      intro L _ p _ hL T
      obtain ⟨a, ha⟩ := hL
      subst ha
      obtain ⟨-, h⟩ := c.isRelativeDeligneProduct
      haveI := h L
      obtain ⟨⟨G, hG⟩, ⟨φ⟩⟩ : ∃ X, Nonempty ((c.functor.postcompFunctor L).obj X ≅ T) :=
        ⟨_, ⟨(c.functor.postcompFunctor L).objObjPreimageIso T⟩⟩
      refine ⟨G, hG, fun i j =>
        { hom := (φ.hom.1.app i).app j
          inv := (φ.inv.1.app i).app j
          hom_inv_id := by
            have h := congrArg (fun t => (t.1.app i).app j) φ.hom_inv_id
            exact h
          inv_hom_id := by
            have h := congrArg (fun t => (t.1.app i).app j) φ.inv_hom_id
            exact h }, ?_, ?_, ?_⟩
      · intro i i' f j
        have h := congrArg (fun t => t.app j) (φ.hom.1.naturality f)
        exact h
      · intro i j j' g
        have h := (φ.hom.1.app i).naturality g
        exact h
      · intro i w j
        have h := φ.hom.2 i w j
        exact h
    exact lift I.carrier hI T
  -- naturality of the balancing of `c` in each variable
  have hb₁ : ∀ {i i' : I.carrier} (f : i ⟶ i') (w : W.carrier) (j : J.carrier),
      (c.functor.functor.map (f ⊵ᵣ w)).app j ≫ (c.functor.balancing i' w j).hom =
        (c.functor.balancing i w j).hom ≫ (c.functor.functor.map f).app (w ⊙ₗ j) := by
    intro i i' f w j
    have h := c.functor.balancing_naturality f (𝟙 w) (𝟙 j)
    simpa using h
  have hb₂ : ∀ (i : I.carrier) {w w' : W.carrier} (g : w ⟶ w') (j : J.carrier),
      (c.functor.functor.map (i ⊴ᵣ g)).app j ≫ (c.functor.balancing i w' j).hom =
        (c.functor.balancing i w j).hom ≫ (c.functor.functor.obj i).map (g ⊵ₗ j) := by
    intro i w w' g j
    have h := c.functor.balancing_naturality (𝟙 i) g (𝟙 j)
    simpa using h
  have hb₃ : ∀ (i : I.carrier) (w : W.carrier) {j j' : J.carrier} (h : j ⟶ j'),
      (c.functor.functor.obj (i ⊙ᵣ w)).map h ≫ (c.functor.balancing i w j').hom =
        (c.functor.balancing i w j).hom ≫ (c.functor.functor.obj i).map (w ⊴ₗ h) := by
    intro i w j j' h
    have h' := c.functor.balancing_naturality (𝟙 i) (𝟙 w) h
    simpa using h'
  have hb₁' : ∀ {i i' : I.carrier} (f : i ⟶ i') (w : W.carrier) (j : J.carrier),
      (c.functor.functor.map f).app (w ⊙ₗ j) ≫ (c.functor.balancing i' w j).inv =
        (c.functor.balancing i w j).inv ≫ (c.functor.functor.map (f ⊵ᵣ w)).app j := by
    intro i i' f w j
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (hb₁ f w j).symm
  have hb₂' : ∀ (i : I.carrier) {w w' : W.carrier} (g : w ⟶ w') (j : J.carrier),
      (c.functor.functor.obj i).map (g ⊵ₗ j) ≫ (c.functor.balancing i w' j).inv =
        (c.functor.balancing i w j).inv ≫ (c.functor.functor.map (i ⊴ᵣ g)).app j := by
    intro i w w' g j
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (hb₂ i g j).symm
  -- the pentagon of the balancing
  have hp : ∀ (i : I.carrier) (w x : W.carrier) (j : J.carrier),
      (c.functor.balancing i (w ⊙ₗ x) j).hom ≫ (c.functor.functor.obj i).map (αₗ w x j).hom =
        (c.functor.functor.map (αᵣ i w x).hom).app j ≫ (c.functor.balancing (i ⊙ᵣ w) x j).hom ≫
          (c.functor.balancing i w (x ⊙ₗ j)).hom := fun i w x j =>
    (c.functor.pentagon i w x j).symm
  -- the comparison isomorphisms in both variables at once, and at the balancing
  have key₁ : ∀ {i i' : I.carrier} {j j' : J.carrier} (f : i ⟶ i') (g : j ⟶ j'),
      f ⊵ᵣ R.functor.obj j ≫ i' ⊴ᵣ R.functor.map g ≫ (e i' j').inv =
        (e i j).inv ≫
          G₁.map ((c.functor.functor.map f).app j ≫ (c.functor.functor.obj i').map g) := by
    intro i i' j j' f g
    rw [← cancel_mono (e i' j').hom, ← cancel_epi (e i j).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc,
      Functor.map_comp]
    rw [e₂, reassoc_of% (e₁ f j)]
  have key₁' : ∀ {i i' : I.carrier} {j j' : J.carrier} (f : i ⟶ i') (g : j ⟶ j'),
      G₁.map ((c.functor.functor.map f).app j ≫ (c.functor.functor.obj i').map g) ≫
          (e i' j').hom =
        (e i j).hom ≫ f ⊵ᵣ R.functor.obj j ≫ i' ⊴ᵣ R.functor.map g := by
    intro i i' j j' f g
    rw [Functor.map_comp, Category.assoc, e₂, reassoc_of% (e₁ f j)]
  have key₃ : ∀ (i : I.carrier) (w : W.carrier) (j : J.carrier),
      (e (i ⊙ᵣ w) j).inv ≫ G₁.map (c.functor.balancing i w j).hom =
        (αᵣ i w (R.functor.obj j)).inv ≫ i ⊴ᵣ μₗ R.functor w j ≫ (e i (w ⊙ₗ j)).inv := by
    intro i w j
    rw [← cancel_mono (e i (w ⊙ₗ j)).hom, ← cancel_epi (e (i ⊙ᵣ w) j).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]
    exact e₃ i w j
  -- the inclusion and the retraction at an object acted on
  have hincl : ∀ (w : W.carrier) (j : J.carrier), R.incl (w ⊙ₗ j) =
      w ⊴ₗ R.incl j ≫ (αₗ w (R.functor.obj j) R.point).inv ≫ μₗ R.functor w j ⊵ₗ R.point := by
    intro w j
    rw [← R.incl_linear w j]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← MonoidalLeftAction.comp_actionHomLeft, Functor.LeftLinear.δₗ_comp_μₗ,
      MonoidalLeftAction.id_actionHomLeft, Category.comp_id]
  have hretr : ∀ (w : W.carrier) (j : J.carrier),
      μₗ R.functor w j ⊵ₗ R.point ≫ R.retr (w ⊙ₗ j) =
        (αₗ w (R.functor.obj j) R.point).hom ≫ w ⊴ₗ R.retr j := by
    intro w j
    rw [← R.retr_linear w j, ← MonoidalLeftAction.comp_actionHomLeft_assoc,
      Functor.LeftLinear.μₗ_comp_δₗ, MonoidalLeftAction.id_actionHomLeft, Category.id_comp]
  -- the two functors
  let G₂ : I.carrier ⥤ Z.carrier := c.functor.functor.flip.obj R.point
  have hG₂ : IsRightExactLinear k G₂ := c.functor.isRightExactBilinear.2 R.point
  have hZ := Z.isFiniteAbelian.abelian
  -- the transformation from the identity
  obtain ⟨ι, hι⟩ := c.isRelativeDeligneProduct.exists_natTrans hZ
    (H := 𝟭 Z.carrier) (H' := G₁ ⋙ G₂) isRightExactLinear_id (hG₁.comp hG₂)
    (fun i j => (c.functor.functor.obj i).map (R.incl j) ≫
      (c.functor.balancing i (R.functor.obj j) R.point).inv ≫
        (c.functor.functor.map (e i j).inv).app R.point)
    (fun {i i' j j'} f g => by
      change ((c.functor.functor.map f).app j ≫ (c.functor.functor.obj i').map g) ≫
          (c.functor.functor.obj i').map (R.incl j') ≫
            (c.functor.balancing i' (R.functor.obj j') R.point).inv ≫
              (c.functor.functor.map (e i' j').inv).app R.point =
        ((c.functor.functor.obj i).map (R.incl j) ≫
          (c.functor.balancing i (R.functor.obj j) R.point).inv ≫
            (c.functor.functor.map (e i j).inv).app R.point) ≫
          (c.functor.functor.map (G₁.map ((c.functor.functor.map f).app j ≫
            (c.functor.functor.obj i').map g))).app R.point
      have s1 : (c.functor.functor.obj i').map g ≫ (c.functor.functor.obj i').map (R.incl j') =
          (c.functor.functor.obj i').map (R.incl j) ≫
            (c.functor.functor.obj i').map (R.functor.map g ⊵ₗ R.point) := by
        rw [← Functor.map_comp, ← Functor.map_comp, R.incl_naturality]
      have s3 := (c.functor.functor.map f).naturality (R.incl j)
      have s5 : (c.functor.functor.map (e i j).inv).app R.point ≫
          (c.functor.functor.map (G₁.map ((c.functor.functor.map f).app j ≫
            (c.functor.functor.obj i').map g))).app R.point =
          (c.functor.functor.map (f ⊵ᵣ R.functor.obj j)).app R.point ≫
            (c.functor.functor.map (i' ⊴ᵣ R.functor.map g)).app R.point ≫
              (c.functor.functor.map (e i' j').inv).app R.point := by
        rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp,
          ← Functor.map_comp, ← Functor.map_comp, key₁ f g]
      simp only [Category.assoc]
      rw [s5, reassoc_of% s1, reassoc_of% (hb₂' i' (R.functor.map g) R.point),
        ← reassoc_of% s3, reassoc_of% (hb₁' f (R.functor.obj j) R.point)])
    (fun i w j => by
      change (c.functor.balancing i w j).hom ≫
          (c.functor.functor.obj i).map (R.incl (w ⊙ₗ j)) ≫
            (c.functor.balancing i (R.functor.obj (w ⊙ₗ j)) R.point).inv ≫
              (c.functor.functor.map (e i (w ⊙ₗ j)).inv).app R.point =
        ((c.functor.functor.obj (i ⊙ᵣ w)).map (R.incl j) ≫
          (c.functor.balancing (i ⊙ᵣ w) (R.functor.obj j) R.point).inv ≫
            (c.functor.functor.map (e (i ⊙ᵣ w) j).inv).app R.point) ≫
          (c.functor.functor.map (G₁.map (c.functor.balancing i w j).hom)).app R.point
      have t5 : (c.functor.functor.map (e (i ⊙ᵣ w) j).inv).app R.point ≫
          (c.functor.functor.map (G₁.map (c.functor.balancing i w j).hom)).app R.point =
          (c.functor.functor.map (αᵣ i w (R.functor.obj j)).inv).app R.point ≫
            (c.functor.functor.map (i ⊴ᵣ μₗ R.functor w j)).app R.point ≫
              (c.functor.functor.map (e i (w ⊙ₗ j)).inv).app R.point := by
        rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp,
          ← Functor.map_comp, ← Functor.map_comp, key₃ i w j]
      have t3 : (c.functor.balancing i w (R.functor.obj j ⊙ₗ R.point)).hom ≫
          (c.functor.functor.obj i).map (αₗ w (R.functor.obj j) R.point).inv =
          (c.functor.balancing (i ⊙ᵣ w) (R.functor.obj j) R.point).inv ≫
            (c.functor.functor.map (αᵣ i w (R.functor.obj j)).inv).app R.point ≫
              (c.functor.balancing i (w ⊙ₗ R.functor.obj j) R.point).hom := by
        rw [← cancel_mono ((c.functor.functor.obj i).map (αₗ w (R.functor.obj j) R.point).hom)]
        simp only [Category.assoc]
        rw [hp i w (R.functor.obj j) R.point, ← Functor.map_comp, Iso.inv_hom_id,
          CategoryTheory.Functor.map_id, Category.comp_id, ← NatTrans.comp_app_assoc,
          ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
          Category.id_comp, Iso.inv_hom_id_assoc]
      have t4 : (c.functor.balancing i (w ⊙ₗ R.functor.obj j) R.point).hom ≫
          (c.functor.functor.obj i).map (μₗ R.functor w j ⊵ₗ R.point) ≫
            (c.functor.balancing i (R.functor.obj (w ⊙ₗ j)) R.point).inv =
          (c.functor.functor.map (i ⊴ᵣ μₗ R.functor w j)).app R.point := by
        rw [← Category.assoc, Iso.comp_inv_eq]
        exact (hb₂ i (μₗ R.functor w j) R.point).symm
      simp only [Category.assoc]
      rw [t5, hincl w j]
      simp only [Functor.map_comp, Category.assoc]
      rw [← reassoc_of% (hb₃ i w (R.incl j)), reassoc_of% t3, reassoc_of% t4])
  -- the transformation to the identity
  obtain ⟨ρ, hρ⟩ := c.isRelativeDeligneProduct.exists_natTrans hZ
    (H := G₁ ⋙ G₂) (H' := 𝟭 Z.carrier) (hG₁.comp hG₂) isRightExactLinear_id
    (fun i j => (c.functor.functor.map (e i j).hom).app R.point ≫
      (c.functor.balancing i (R.functor.obj j) R.point).hom ≫
        (c.functor.functor.obj i).map (R.retr j))
    (fun {i i' j j'} f g => by
      change (c.functor.functor.map (G₁.map ((c.functor.functor.map f).app j ≫
            (c.functor.functor.obj i').map g))).app R.point ≫
          (c.functor.functor.map (e i' j').hom).app R.point ≫
            (c.functor.balancing i' (R.functor.obj j') R.point).hom ≫
              (c.functor.functor.obj i').map (R.retr j') =
        ((c.functor.functor.map (e i j).hom).app R.point ≫
          (c.functor.balancing i (R.functor.obj j) R.point).hom ≫
            (c.functor.functor.obj i).map (R.retr j)) ≫
          (c.functor.functor.map f).app j ≫ (c.functor.functor.obj i').map g
      have r5 : (c.functor.functor.map (G₁.map ((c.functor.functor.map f).app j ≫
            (c.functor.functor.obj i').map g))).app R.point ≫
          (c.functor.functor.map (e i' j').hom).app R.point =
          (c.functor.functor.map (e i j).hom).app R.point ≫
            (c.functor.functor.map (f ⊵ᵣ R.functor.obj j)).app R.point ≫
              (c.functor.functor.map (i' ⊴ᵣ R.functor.map g)).app R.point := by
        rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp,
          ← Functor.map_comp, ← Functor.map_comp, key₁' f g]
      have r1 : (c.functor.functor.obj i').map (R.functor.map g ⊵ₗ R.point) ≫
          (c.functor.functor.obj i').map (R.retr j') =
          (c.functor.functor.obj i').map (R.retr j) ≫ (c.functor.functor.obj i').map g := by
        rw [← Functor.map_comp, ← Functor.map_comp, R.retr_naturality]
      have r3 := (c.functor.functor.map f).naturality (R.retr j)
      simp only [Category.assoc]
      rw [reassoc_of% r5, reassoc_of% (hb₂ i' (R.functor.map g) R.point), r1,
        reassoc_of% (hb₁ f (R.functor.obj j) R.point), ← reassoc_of% r3])
    (fun i w j => by
      change (c.functor.functor.map (G₁.map (c.functor.balancing i w j).hom)).app R.point ≫
          (c.functor.functor.map (e i (w ⊙ₗ j)).hom).app R.point ≫
            (c.functor.balancing i (R.functor.obj (w ⊙ₗ j)) R.point).hom ≫
              (c.functor.functor.obj i).map (R.retr (w ⊙ₗ j)) =
        ((c.functor.functor.map (e (i ⊙ᵣ w) j).hom).app R.point ≫
          (c.functor.balancing (i ⊙ᵣ w) (R.functor.obj j) R.point).hom ≫
            (c.functor.functor.obj (i ⊙ᵣ w)).map (R.retr j)) ≫
          (c.functor.balancing i w j).hom
      have u5 : (c.functor.functor.map (G₁.map (c.functor.balancing i w j).hom)).app R.point ≫
          (c.functor.functor.map (e i (w ⊙ₗ j)).hom).app R.point =
          (c.functor.functor.map (e (i ⊙ᵣ w) j).hom).app R.point ≫
            (c.functor.functor.map (αᵣ i w (R.functor.obj j)).inv).app R.point ≫
              (c.functor.functor.map (i ⊴ᵣ μₗ R.functor w j)).app R.point := by
        rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp,
          ← Functor.map_comp, ← Functor.map_comp, e₃ i w j]
      have u2 : (c.functor.functor.obj i).map (μₗ R.functor w j ⊵ₗ R.point) ≫
          (c.functor.functor.obj i).map (R.retr (w ⊙ₗ j)) =
          (c.functor.functor.obj i).map (αₗ w (R.functor.obj j) R.point).hom ≫
            (c.functor.functor.obj i).map (w ⊴ₗ R.retr j) := by
        rw [← Functor.map_comp, ← Functor.map_comp, hretr w j]
      have u3 : (c.functor.functor.map (αᵣ i w (R.functor.obj j)).inv).app R.point ≫
          (c.functor.balancing i (w ⊙ₗ R.functor.obj j) R.point).hom ≫
            (c.functor.functor.obj i).map (αₗ w (R.functor.obj j) R.point).hom =
          (c.functor.balancing (i ⊙ᵣ w) (R.functor.obj j) R.point).hom ≫
            (c.functor.balancing i w (R.functor.obj j ⊙ₗ R.point)).hom := by
        rw [hp i w (R.functor.obj j) R.point, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
          Iso.inv_hom_id, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
      simp only [Category.assoc]
      rw [reassoc_of% u5, reassoc_of% (hb₂ i (μₗ R.functor w j) R.point), u2,
        reassoc_of% u3, ← hb₃ i w (R.retr j)])
  -- the composite of the two transformations is the identity
  have hιρ : ι ≫ ρ = 𝟙 (𝟭 Z.carrier) := by
    refine c.isRelativeDeligneProduct.natTrans_ext hZ isRightExactLinear_id
      isRightExactLinear_id fun i j => ?_
    rw [NatTrans.comp_app, hι, hρ, NatTrans.id_app]
    simp only [Category.assoc]
    rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Iso.inv_hom_id_assoc,
      ← Functor.map_comp, R.incl_retr, CategoryTheory.Functor.map_id]
    rfl
  exact ⟨G₁.obj ζ, ι.app ζ, ρ.app ζ, congrArg (fun t => t.app ζ) hιρ⟩

end FinBimodCat

end TensorCat
