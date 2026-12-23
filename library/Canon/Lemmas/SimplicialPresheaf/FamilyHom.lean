import Canon.AlgebraicTopology.TQFT.Local.PointEvaluation
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Spaces of families of maps, and the powering and internal hom on `Cart × Γ`

For `p : J ⥤ C`, a simplicial presheaf `B` on `J` and `Y` on `J × L`, the spaces of families
`(c, l) ↦ Map(B × Hom(c, p), Y(-, l))` are right adjoint to the product with `B` after pulling back
along `p`: by the Yoneda lemma the maps `Z(c, l) × B(j) × Hom(c, p(j)) → Y(j, l)` are the maps
`B(j) × Z(p(j), l) → Y(j, l)`.

## Main definitions

* `CategoryTheory.cartPoweringAdjunction`: the powering `Map(X, -)` on `Cart × Γ` is right adjoint
  to the tensoring `X ⊗ -`.
* `CategoryTheory.cartGammaInternalHomAdjunction`: the internal hom `Fun⊗(X, -)` on `Cart × Γ` is
  right adjoint to the Day convolution with `X`.
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

noncomputable section

namespace CategoryTheory

attribute [local instance] Enriched.FunctorCategory.enrichedOrdinaryCategory

namespace SimplicialPresheaf

variable {J : Type} [SmallCategory J] {P : SSet.{0}} {A T : J ⥤ SSet.{0}}

/-- The map to a space of maps given by families of maps with parameters in `P`, natural in the
object. -/
def liftFamilies (e : ∀ j, (A.obj j).HomObj (T.obj j) P)
    (he : ∀ ⦃j j' : J⦄ (u : j ⟶ j') (n : SimplexCategoryᵒᵖ) (p : P.obj n),
      (A.map u).app n ≫ (e j').app n p = (e j).app n p ≫ (T.map u).app n) :
    P ⟶ mappingSpace A T :=
  end_.lift (fun j => (Functor.functorHomEquiv _ _ _).symm (e j)) fun j j' u => by
    ext n p
    apply Functor.functorHom_ext
    intro m f
    exact (he u m (P.map f p)).symm

/-- The map given by families of maps evaluates to the families. -/
theorem mappingSpaceEval_liftFamilies (e : ∀ j, (A.obj j).HomObj (T.obj j) P)
    (he : ∀ ⦃j j' : J⦄ (u : j ⟶ j') (n : SimplexCategoryᵒᵖ) (p : P.obj n),
      (A.map u).app n ≫ (e j').app n p = (e j).app n p ≫ (T.map u).app n)
    {n : SimplexCategoryᵒᵖ} (p : P.obj n) (j : J) :
    mappingSpaceEval A T ((liftFamilies e he).app n p) j = (e j).app n p := by
  have h : liftFamilies e he ≫ Enriched.FunctorCategory.enrichedHomπ SSet.{0} A T j =
    (Functor.functorHomEquiv _ _ _).symm (e j) := end_.lift_π _ _ _
  refine (Functor.HomObj.congr_app (ConcreteCategory.congr_hom
    (congrArg (fun g => NatTrans.app g n) h) p) n (𝟙 _)).trans ?_
  exact congrArg ((e j).app n) (P.map_id_apply n p)

/-- Maps to a space of maps with the same values are equal. -/
theorem mappingSpace_hom_ext {f g : P ⟶ mappingSpace A T}
    (h : ∀ (n : SimplexCategoryᵒᵖ) (p : P.obj n) (j : J),
      mappingSpaceEval A T (f.app n p) j = mappingSpaceEval A T (g.app n p) j) : f = g := by
  refine end_.hom_ext fun j => ?_
  ext n p
  apply Functor.functorHom_ext
  intro m θ
  have key : ∀ k : P ⟶ mappingSpace A T, mappingSpaceEval A T (k.app m (P.map θ p)) j =
      ((k ≫ Enriched.FunctorCategory.enrichedHomπ SSet.{0} A T j).app n p).app m θ := fun k => by
    refine (Functor.HomObj.congr_app (ConcreteCategory.congr_hom
      ((k ≫ Enriched.FunctorCategory.enrichedHomπ SSet.{0} A T j).naturality θ) p) m (𝟙 _)).trans ?_
    exact congrArg _ (Category.comp_id θ)
  exact (key f).symm.trans ((h m (P.map θ p) j).trans (key g))

/-- A pair of maps acts on a space of maps by composition on both sides. -/
theorem mappingSpaceEval_uncurry_map {p q : (J ⥤ SSet.{0})ᵒᵖ × (J ⥤ SSet.{0})} (u : p ⟶ q)
    {n : SimplexCategoryᵒᵖ} (σ : (mappingSpace p.1.unop p.2).obj n) (j : J) :
    mappingSpaceEval q.1.unop q.2
        (((Functor.uncurry.obj (eHomFunctor SSet.{0} (J ⥤ SSet.{0}))).map u).app n σ) j =
      (u.1.unop.app j).app n ≫ mappingSpaceEval p.1.unop p.2 σ j ≫ (u.2.app j).app n := by
  have h : (Functor.uncurry.obj (eHomFunctor SSet.{0} (J ⥤ SSet.{0}))).map u ≫
      Enriched.FunctorCategory.enrichedHomπ SSet.{0} q.1.unop q.2 j = _ :=
    eHom_map_π u.1.unop u.2 j
  exact Functor.HomObj.congr_app (ConcreteCategory.congr_hom
    (congrArg (fun g => NatTrans.app g n) h) σ) n (𝟙 _)

/-! ### Spaces of families -/

variable {C L : Type} [SmallCategory C] [SmallCategory L]

/-- `Y ↦ ((c, l) ↦ Map(B × Hom(c, p), Y(-, l)))`: the spaces of families of maps out of `B`. -/
def familyHom (p : J ⥤ C) (B : J ⥤ SSet.{0}) : (J × L ⥤ SSet.{0}) ⥤ C × L ⥤ SSet.{0} :=
  Functor.curry.obj (Functor.prod'
    (Prod.snd _ _ ⋙ Prod.fst _ _ ⋙ (discreteCoreprFunctor C ⋙
      (Functor.whiskeringLeft _ _ _).obj p ⋙ tensorLeft B).rightOp)
    (Functor.prod' (Prod.fst _ _) (Prod.snd _ _ ⋙ Prod.snd _ _) ⋙
      Functor.uncurry.obj ((Functor.whiskeringLeft _ _ _).obj (Prod.swap _ _) ⋙ Functor.curry)) ⋙
    Functor.uncurry.obj (eHomFunctor SSet.{0} (J ⥤ SSet.{0})))

variable {p : J ⥤ C} {B : J ⥤ SSet.{0}} {Y Y' : J × L ⥤ SSet.{0}} {Z : C × L ⥤ SSet.{0}}

/-- A simplex of `B(j)` and a map `c ⟶ p(j)`, as a simplex of the source of a family. -/
abbrev familyElt {c : C} {n : SimplexCategoryᵒᵖ} {j : J} (b : (B.obj j).obj n) (h : c ⟶ p.obj j) :
    ((B ⊗ (p ⋙ discreteCorepr c)).obj j).obj n :=
  (b, h)

variable (p B) in
/-- A family evaluated at a simplex of `B(j)` and a map `c ⟶ p(j)`. -/
def familyEval {x : C × L} {n : SimplexCategoryᵒᵖ} (σ : (((familyHom p B).obj Y).obj x).obj n)
    (j : J) (b : (B.obj j).obj n) (h : x.1 ⟶ p.obj j) : (Y.obj (j, x.2)).obj n :=
  mappingSpaceEval (B ⊗ (p ⋙ discreteCorepr x.1)) (Prod.sectL J x.2 ⋙ Y) σ j (familyElt b h)

/-- The values of a family commute with the simplicial operators. -/
theorem familyEval_simplicial {x : C × L} {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (σ : (((familyHom p B).obj Y).obj x).obj n) (j : J) (b : (B.obj j).obj n)
    (h : x.1 ⟶ p.obj j) :
    familyEval p B ((((familyHom p B).obj Y).obj x).map θ σ) j ((B.obj j).map θ b) h =
      (Y.obj (j, x.2)).map θ (familyEval p B σ j b h) :=
  ConcreteCategory.congr_hom (mappingSpaceEval_map (B ⊗ (p ⋙ discreteCorepr x.1))
    (Prod.sectL J x.2 ⋙ Y) θ σ j) (familyElt b h)

/-- The values of a family are natural in `j`. -/
theorem familyEval_natural {x : C × L} {n : SimplexCategoryᵒᵖ}
    (σ : (((familyHom p B).obj Y).obj x).obj n) {j j' : J} (g : j ⟶ j') (b : (B.obj j).obj n)
    (h : x.1 ⟶ p.obj j) :
    familyEval p B σ j' ((B.map g).app n b) (h ≫ p.map g) =
      (Y.map (Prod.mkHom g (𝟙 x.2) : (j, x.2) ⟶ (j', x.2))).app n (familyEval p B σ j b h) :=
  ConcreteCategory.congr_hom (mappingSpaceEval_naturality (B ⊗ (p ⋙ discreteCorepr x.1))
    (Prod.sectL J x.2 ⋙ Y) σ g) (familyElt b h)

/-- A map of `C × L` acts on a family by composition. -/
theorem familyEval_map {x x' : C × L} {n : SimplexCategoryᵒᵖ} (u : x ⟶ x')
    (σ : (((familyHom p B).obj Y).obj x).obj n) (j : J) (b : (B.obj j).obj n)
    (h : x'.1 ⟶ p.obj j) :
    familyEval p B ((((familyHom p B).obj Y).map u).app n σ) j b h =
      (Y.map (Prod.mkHom (𝟙 j) u.2 : (j, x.2) ⟶ (j, x'.2))).app n
        (familyEval p B σ j b (u.1 ≫ h)) :=
  ConcreteCategory.congr_hom (mappingSpaceEval_uncurry_map
    (p := (op (B ⊗ (p ⋙ discreteCorepr x.1)), Prod.sectL J x.2 ⋙ Y))
    (q := (op (B ⊗ (p ⋙ discreteCorepr x'.1)), Prod.sectL J x'.2 ⋙ Y))
    (Prod.mkHom (B ◁ Functor.whiskerLeft p ((discreteCoreprFunctor C).map u.1.op)).op
      ((Functor.uncurry.obj ((Functor.whiskeringLeft _ _ SSet.{0}).obj (Prod.swap L J) ⋙
        Functor.curry)).map (Prod.mkHom (𝟙 Y) u.2))) σ j) (familyElt b h)

/-- A map of targets acts on a family by composition. -/
theorem familyEval_postcomp (g : Y ⟶ Y') {x : C × L} {n : SimplexCategoryᵒᵖ}
    (σ : (((familyHom p B).obj Y).obj x).obj n) (j : J) (b : (B.obj j).obj n)
    (h : x.1 ⟶ p.obj j) :
    familyEval p B ((((familyHom p B).map g).app x).app n σ) j b h =
      (g.app (j, x.2)).app n (familyEval p B σ j b h) := by
  have h₁ := ConcreteCategory.congr_hom (mappingSpaceEval_uncurry_map
    (p := (op (B ⊗ (p ⋙ discreteCorepr x.1)), Prod.sectL J x.2 ⋙ Y))
    (q := (op (B ⊗ (p ⋙ discreteCorepr x.1)), Prod.sectL J x.2 ⋙ Y'))
    (Prod.mkHom (B ◁ Functor.whiskerLeft p ((discreteCoreprFunctor C).map (𝟙 x.1).op)).op
      ((Functor.uncurry.obj ((Functor.whiskeringLeft _ _ SSet.{0}).obj (Prod.swap L J) ⋙
        Functor.curry)).map (Prod.mkHom g (𝟙 x.2)))) σ j) (familyElt b h)
  refine h₁.trans (((Y' ⋙ (evaluation _ _).obj n).map_id_apply (j, x.2) _).trans ?_)
  exact congrArg (fun k => (g.app (j, x.2)).app n (familyEval p B σ j b k)) (Category.id_comp h)

/-- Two maps to a space of families with the same values are equal. -/
theorem familyHom_ext {x : C × L} {f g : P ⟶ ((familyHom p B).obj Y).obj x}
    (h : ∀ (n : SimplexCategoryᵒᵖ) (r : P.obj n) (j : J) (b : (B.obj j).obj n)
      (k : x.1 ⟶ p.obj j), familyEval p B (f.app n r) j b k = familyEval p B (g.app n r) j b k) :
    f = g :=
  mappingSpace_hom_ext (A := B ⊗ (p ⋙ discreteCorepr x.1)) (T := Prod.sectL J x.2 ⋙ Y)
    fun n r j => ConcreteCategory.hom_ext _ _ fun q => h n r j q.1 q.2

/-! ### Pairings -/

/-- `(j, l) ↦ B(j) × Z(p(j), l)`. -/
abbrev familyPairs (p : J ⥤ C) (B : J ⥤ SSet.{0}) (Z : C × L ⥤ SSet.{0}) : J × L ⥤ SSet.{0} :=
  (Prod.fst J L ⋙ B) ⊗ (p.prod (𝟭 L) ⋙ Z)

/-- A simplex of `B(j)` and one of `Z(p(j), l)`, as a simplex of the pairs. -/
abbrev pairElt {j : J} {l : L} {n : SimplexCategoryᵒᵖ} (b : (B.obj j).obj n)
    (ζ : (Z.obj (p.obj j, l)).obj n) : ((familyPairs p B Z).obj (j, l)).obj n :=
  (b, ζ)

/-- A pairing applied to a simplex of `B(j)` and one of `Z(p(j), l)`. -/
def pairingValue (β : familyPairs p B Z ⟶ Y) {j : J} {l : L} {n : SimplexCategoryᵒᵖ}
    (b : (B.obj j).obj n) (ζ : (Z.obj (p.obj j, l)).obj n) : (Y.obj (j, l)).obj n :=
  (β.app (j, l)).app n (pairElt b ζ)

/-- A pairing commutes with the simplicial operators. -/
theorem pairingValue_simplicial (β : familyPairs p B Z ⟶ Y) {j : J} {l : L}
    {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (b : (B.obj j).obj n)
    (ζ : (Z.obj (p.obj j, l)).obj n) :
    pairingValue β ((B.obj j).map θ b) ((Z.obj (p.obj j, l)).map θ ζ) =
      (Y.obj (j, l)).map θ (pairingValue β b ζ) :=
  ConcreteCategory.congr_hom ((β.app (j, l)).naturality θ) (pairElt b ζ)

/-- A pairing is natural in `j` and `l`. -/
theorem pairingValue_natural (β : familyPairs p B Z ⟶ Y) {j j' : J} {l l' : L} (g : j ⟶ j')
    (a : l ⟶ l') {n : SimplexCategoryᵒᵖ} (b : (B.obj j).obj n) (ζ : (Z.obj (p.obj j, l)).obj n) :
    pairingValue β ((B.map g).app n b)
        ((Z.map (Prod.mkHom (p.map g) a : (p.obj j, l) ⟶ (p.obj j', l'))).app n ζ) =
      (Y.map (Prod.mkHom g a : (j, l) ⟶ (j', l'))).app n (pairingValue β b ζ) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (β.naturality (Prod.mkHom g a : (j, l) ⟶ (j', l'))) n) (pairElt b ζ)

/-- The families of a pairing: a simplex `ζ` goes to `(b, h) ↦ β(b, Z(h) ζ)`. -/
def curryPairingApp (β : familyPairs p B Z ⟶ Y) (x : C × L) :
    Z.obj x ⟶ ((familyHom p B).obj Y).obj x :=
  liftFamilies (A := B ⊗ (p ⋙ discreteCorepr x.1)) (T := Prod.sectL J x.2 ⋙ Y)
    (fun j =>
      { app := fun n ζ => ↾fun q : (B.obj j).obj n × (x.1 ⟶ p.obj j) =>
          pairingValue β q.1 ((Z.map (Prod.mkHom q.2 (𝟙 x.2))).app n ζ)
        naturality := fun {n m} θ ζ => by
          ext q
          refine Eq.trans ?_ (pairingValue_simplicial β θ _ _)
          exact congrArg (pairingValue β _)
            (ConcreteCategory.congr_hom ((Z.map (Prod.mkHom q.2 (𝟙 x.2))).naturality θ) ζ) })
    fun j j' g n ζ => by
      ext q
      refine Eq.trans ?_ (pairingValue_natural β g (𝟙 x.2) _ _)
      refine congrArg (pairingValue β _) (Eq.trans ?_ ((Z ⋙ (evaluation _ _).obj n).map_comp_apply
        (Prod.mkHom q.2 (𝟙 x.2) : x ⟶ (p.obj j, x.2)) (Prod.mkHom (p.map g) (𝟙 x.2)) ζ))
      exact congrArg (fun a => (Z.map a).app n ζ) (Prod.hom_ext rfl (Category.comp_id (𝟙 x.2)).symm)

/-- The values of the families of a pairing. -/
theorem familyEval_curryPairingApp (β : familyPairs p B Z ⟶ Y) (x : C × L) {n : SimplexCategoryᵒᵖ}
    (ζ : (Z.obj x).obj n) (j : J) (b : (B.obj j).obj n) (h : x.1 ⟶ p.obj j) :
    familyEval p B ((curryPairingApp β x).app n ζ) j b h =
      pairingValue β b ((Z.map (Prod.mkHom h (𝟙 x.2))).app n ζ) :=
  ConcreteCategory.congr_hom (mappingSpaceEval_liftFamilies (A := B ⊗ (p ⋙ discreteCorepr x.1))
    (T := Prod.sectL J x.2 ⋙ Y) _ _ ζ j) (familyElt b h)

/-- The map to the spaces of families of a pairing. -/
def curryPairing (β : familyPairs p B Z ⟶ Y) : Z ⟶ (familyHom p B).obj Y where
  app := curryPairingApp β
  naturality x x' u := familyHom_ext fun n ζ j b h => by
    refine (familyEval_curryPairingApp β x' _ j b h).trans (Eq.trans ?_
      (familyEval_map u ((curryPairingApp β x).app n ζ) j b h).symm)
    rw [familyEval_curryPairingApp, ← pairingValue_natural]
    refine congrArg₂ (pairingValue β) ((B ⋙ (evaluation _ _).obj n).map_id_apply j b).symm ?_
    refine ((Z ⋙ (evaluation _ _).obj n).map_comp_apply u (Prod.mkHom h (𝟙 x'.2)) ζ).symm.trans
      (Eq.trans ?_ ((Z ⋙ (evaluation _ _).obj n).map_comp_apply
        (Prod.mkHom (u.1 ≫ h) (𝟙 x.2)) (Prod.mkHom (p.map (𝟙 j)) u.2) ζ))
    exact congrArg (fun a => (Z.map a).app n ζ) (Prod.hom_ext (by simp) (by simp))

/-- A map to the spaces of families evaluated at a simplex of `B(j)` and one of `Z(p(j), l)`. -/
def homValue (η : Z ⟶ (familyHom p B).obj Y) {j : J} {l : L} {n : SimplexCategoryᵒᵖ}
    (b : (B.obj j).obj n) (ζ : (Z.obj (p.obj j, l)).obj n) : (Y.obj (j, l)).obj n :=
  familyEval p B (x := (p.obj j, l)) ((η.app (p.obj j, l)).app n ζ) j b (𝟙 (p.obj j))

/-- The evaluation commutes with the simplicial operators. -/
theorem homValue_simplicial (η : Z ⟶ (familyHom p B).obj Y) {j : J} {l : L}
    {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (b : (B.obj j).obj n)
    (ζ : (Z.obj (p.obj j, l)).obj n) :
    homValue η ((B.obj j).map θ b) ((Z.obj (p.obj j, l)).map θ ζ) =
      (Y.obj (j, l)).map θ (homValue η b ζ) := by
  refine Eq.trans ?_ (familyEval_simplicial (x := (p.obj j, l)) θ _ j b (𝟙 (p.obj j)))
  exact congrArg (fun σ => familyEval p B (x := (p.obj j, l)) σ j _ (𝟙 _))
    (ConcreteCategory.congr_hom ((η.app (p.obj j, l)).naturality θ) ζ)

/-- The families of a moved simplex. -/
theorem familyEval_app_map (η : Z ⟶ (familyHom p B).obj Y) {x x' : C × L} (u : x ⟶ x')
    {n : SimplexCategoryᵒᵖ} (ζ : (Z.obj x).obj n) (j : J) (b : (B.obj j).obj n)
    (h : x'.1 ⟶ p.obj j) :
    familyEval p B ((η.app x').app n ((Z.map u).app n ζ)) j b h =
      (Y.map (Prod.mkHom (𝟙 j) u.2 : (j, x.2) ⟶ (j, x'.2))).app n
        (familyEval p B ((η.app x).app n ζ) j b (u.1 ≫ h)) := by
  refine Eq.trans ?_ (familyEval_map u ((η.app x).app n ζ) j b h)
  exact congrArg (fun σ => familyEval p B σ j b h)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (η.naturality u) n) ζ)

/-- The evaluation is natural in `j` and `l`. -/
theorem homValue_natural (η : Z ⟶ (familyHom p B).obj Y) {j j' : J} {l l' : L} (g : j ⟶ j')
    (a : l ⟶ l') {n : SimplexCategoryᵒᵖ} (b : (B.obj j).obj n) (ζ : (Z.obj (p.obj j, l)).obj n) :
    homValue η ((B.map g).app n b)
        ((Z.map (Prod.mkHom (p.map g) a : (p.obj j, l) ⟶ (p.obj j', l'))).app n ζ) =
      (Y.map (Prod.mkHom g a : (j, l) ⟶ (j', l'))).app n (homValue η b ζ) := by
  refine (familyEval_app_map η (Prod.mkHom (p.map g) a : (p.obj j, l) ⟶ (p.obj j', l')) ζ j' _
    (𝟙 (p.obj j'))).trans ?_
  have h₂ : familyEval p B (x := (p.obj j, l)) ((η.app (p.obj j, l)).app n ζ) j'
      ((B.map g).app n b) (p.map g ≫ 𝟙 (p.obj j')) =
        (Y.map (Prod.mkHom g (𝟙 l) : (j, l) ⟶ (j', l))).app n (homValue η b ζ) := by
    rw [Category.comp_id, ← Category.id_comp (p.map g)]
    exact familyEval_natural (x := (p.obj j, l)) _ g b (𝟙 (p.obj j))
  refine (congrArg _ h₂).trans (((Y ⋙ (evaluation _ _).obj n).map_comp_apply
    (Prod.mkHom g (𝟙 l) : (j, l) ⟶ (j', l)) (Prod.mkHom (𝟙 j') a) _).symm.trans ?_)
  exact congrArg (fun a => (Y.map a).app n _)
    (Prod.hom_ext (Category.comp_id g) (Category.id_comp a))

/-- The pairing of a map to the spaces of families. -/
def uncurryPairing (η : Z ⟶ (familyHom p B).obj Y) : familyPairs p B Z ⟶ Y where
  app q :=
    { app := fun n => ↾fun bζ : (B.obj q.1).obj n × (Z.obj (p.obj q.1, q.2)).obj n =>
        homValue η bζ.1 bζ.2
      naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun bζ =>
        homValue_simplicial η θ bζ.1 bζ.2 }
  naturality _ _ u := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun bζ =>
    homValue_natural η u.1 u.2 bζ.1 bζ.2)

/-- The pairings `B(j) × Z(p(j), l) → Y(j, l)` are the maps from `Z` to the spaces of families. -/
def familyHomEquiv (p : J ⥤ C) (B : J ⥤ SSet.{0}) (Z : C × L ⥤ SSet.{0}) (Y : J × L ⥤ SSet.{0}) :
    (familyPairs p B Z ⟶ Y) ≃ (Z ⟶ (familyHom p B).obj Y) where
  toFun := curryPairing
  invFun := uncurryPairing
  left_inv β := by
    refine NatTrans.ext (funext fun q => NatTrans.ext (funext fun n =>
      ConcreteCategory.hom_ext _ _ fun bζ => ?_))
    refine (familyEval_curryPairingApp β (p.obj q.1, q.2) bζ.2 q.1 bζ.1 (𝟙 _)).trans ?_
    exact congrArg (pairingValue β bζ.1) ((Z ⋙ (evaluation _ _).obj n).map_id_apply _ bζ.2)
  right_inv η := by
    refine NatTrans.ext (funext fun x => familyHom_ext fun n ζ j b h => ?_)
    refine (familyEval_curryPairingApp _ x ζ j b h).trans ?_
    refine (familyEval_app_map η (Prod.mkHom h (𝟙 x.2) : x ⟶ (p.obj j, x.2)) ζ j b
      (𝟙 (p.obj j))).trans ?_
    refine ((Y ⋙ (evaluation _ _).obj n).map_id_apply (j, x.2) _).trans ?_
    exact congrArg (familyEval p B _ j b) (Category.comp_id h)

/-- The product with `B` after pulling back along `p` is left adjoint to the spaces of families. -/
def familyHomAdjunction (p : J ⥤ C) (B : J ⥤ SSet.{0}) :
    (Functor.whiskeringLeft _ _ SSet.{0}).obj (p.prod (𝟭 L)) ⋙ tensorLeft (Prod.fst J L ⋙ B) ⊣
      familyHom p B :=
  Adjunction.mkOfHomEquiv
    { homEquiv := familyHomEquiv p B
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun β g => by
        refine NatTrans.ext (funext fun x => familyHom_ext fun n ζ j b h => ?_)
        refine (familyEval_curryPairingApp (β ≫ g) x ζ j b h).trans (Eq.trans ?_
          (familyEval_postcomp g ((curryPairingApp β x).app n ζ) j b h).symm)
        exact congrArg ((g.app (j, x.2)).app n) (familyEval_curryPairingApp β x ζ j b h).symm }

end SimplicialPresheaf

/-! ### The powering and the internal hom on `Cart × Γ` -/

open SimplicialPresheaf

/-- The powering consists of spaces of families over `Cart`. -/
def cartPoweringIso (X : CartesianSpaceᵒᵖ ⥤ SSet.{0}) :
    familyHom (L := FinPointed) (𝟭 CartesianSpaceᵒᵖ) X ≅ cartPowering X :=
  Functor.curry.mapIso (Functor.isoWhiskerRight ((prodFunctorToFunctorProd _ _ _).mapIso
    (Iso.prod (Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ (NatIso.ofComponents
      (fun V => (β_ (discreteCorepr V) X).op)
      fun u => Quiver.Hom.unop_inj (BraidedCategory.braiding_naturality_left
        ((discreteCoreprFunctor CartesianSpaceᵒᵖ).map u.op) X)))) (Iso.refl _))) _)

/-- The powering by `X` is right adjoint to the tensoring `(X ⊗ Z)(V, ⟨ℓ⟩) = X(V) × Z(V, ⟨ℓ⟩)`. -/
def cartPoweringAdjunction (X : CartesianSpaceᵒᵖ ⥤ SSet.{0}) :
    tensorLeft (Prod.fst CartesianSpaceᵒᵖ FinPointed ⋙ X) ⊣ cartPowering X :=
  (familyHomAdjunction (L := FinPointed) (𝟭 CartesianSpaceᵒᵖ) X).ofNatIsoRight (cartPoweringIso X)

/-- The powering by the point is the identity. -/
def cartPoweringUnitIso : cartPowering (𝟙_ (CartesianSpaceᵒᵖ ⥤ SSet.{0})) ≅ 𝟭 _ :=
  ((cartPoweringAdjunction (𝟙_ _)).ofNatIsoLeft (leftUnitorNatIso _)).rightAdjointUniq
    Adjunction.id

/-- `((V, ⟨m⟩), ⟨ℓ⟩) ↦ (V, ⟨m⟩ ∧ ⟨ℓ⟩)`. -/
abbrev cartSmash : (CartesianSpaceᵒᵖ × FinPointed) × FinPointed ⥤ CartesianSpaceᵒᵖ × FinPointed :=
  Functor.prod' (Prod.fst _ _ ⋙ Prod.fst _ _)
    (Functor.prod' (Prod.fst _ _ ⋙ Prod.snd _ _) (Prod.snd _ _) ⋙ FinPointed.smash)

/-- The internal hom consists of spaces of families over `Cart` with values in the smash shift. -/
def cartGammaInternalHomIso (X : CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0}) :
    (Functor.whiskeringLeft _ _ SSet.{0}).obj cartSmash ⋙
      familyHom (L := FinPointed) (Prod.fst CartesianSpaceᵒᵖ FinPointed) X ≅
        cartGammaInternalHom X :=
  Iso.refl _

/-- The internal hom is right adjoint to the Day convolution with `X`, the left Kan extension of
`X(V, ⟨m⟩) × Z(V, ⟨ℓ⟩)` along `(V, ⟨m⟩, ⟨ℓ⟩) ↦ (V, ⟨m⟩ ∧ ⟨ℓ⟩)`. -/
def cartGammaInternalHomAdjunction (X : CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0}) :
    ((Functor.whiskeringLeft _ _ SSet.{0}).obj ((Prod.fst _ _).prod (𝟭 FinPointed)) ⋙
      tensorLeft (Prod.fst _ _ ⋙ X)) ⋙ cartSmash.lan ⊣ cartGammaInternalHom X :=
  ((familyHomAdjunction (L := FinPointed) (Prod.fst CartesianSpaceᵒᵖ FinPointed) X).comp
    (cartSmash.lanAdjunction SSet.{0})).ofNatIsoRight (cartGammaInternalHomIso X)

end CategoryTheory
