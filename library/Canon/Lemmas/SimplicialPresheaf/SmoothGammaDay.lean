import Canon.AlgebraicTopology.SimplicialSpace.SmoothDCategory.Globular

/-!
# The internal hom of the Day convolution on `A × Γ × Q`

Maps out of the Day convolution `B ⊗ X` are the families `B(c, i, q) × X(c, j, q) → C(c, i ∧ j, q)`,
natural in `(c, (i, j), q)`, and these are the maps from `X` to the internal hom of `B` and `C`.
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

noncomputable section

namespace CategoryTheory.SmoothGammaPresheaf

attribute [local instance] Enriched.FunctorCategory.enrichedOrdinaryCategory

/-- Precomposition of enriched homs of functors is computed at each object. -/
theorem whiskerRight_π {J : Type} [SmallCategory J] {X X' : J ⥤ SSet.{0}} (g : X' ⟶ X)
    (Y : J ⥤ SSet.{0}) (j : J) :
    eHomWhiskerRight SSet.{0} g Y ≫ Enriched.FunctorCategory.enrichedHomπ SSet.{0} X' Y j =
      Enriched.FunctorCategory.enrichedHomπ SSet.{0} X Y j ≫
        eHomWhiskerRight SSet.{0} (g.app j) (Y.obj j) := by
  change ((λ_ _).inv ≫ Enriched.FunctorCategory.homEquiv SSet.{0} g ▷ _ ≫
    Enriched.FunctorCategory.enrichedComp SSet.{0} X' X Y) ≫
      Enriched.FunctorCategory.enrichedHomπ SSet.{0} X' Y j = _
  rw [Category.assoc, Category.assoc]
  erw [Enriched.FunctorCategory.enrichedComp_π]
  erw [MonoidalCategory.whiskerRight_comp_tensorHom_assoc]
  erw [Enriched.FunctorCategory.homEquiv_apply_π]
  erw [MonoidalCategory.tensorHom_def'_assoc, leftUnitor_inv_naturality_assoc]
  rfl

/-- Postcomposition of enriched homs of functors is computed at each object. -/
theorem whiskerLeft_π {J : Type} [SmallCategory J] (X : J ⥤ SSet.{0}) {Y Y' : J ⥤ SSet.{0}}
    (g : Y ⟶ Y') (j : J) :
    eHomWhiskerLeft SSet.{0} X g ≫ Enriched.FunctorCategory.enrichedHomπ SSet.{0} X Y' j =
      Enriched.FunctorCategory.enrichedHomπ SSet.{0} X Y j ≫
        eHomWhiskerLeft SSet.{0} (X.obj j) (g.app j) := by
  change ((ρ_ _).inv ≫ _ ◁ Enriched.FunctorCategory.homEquiv SSet.{0} g ≫
    Enriched.FunctorCategory.enrichedComp SSet.{0} X Y Y') ≫
      Enriched.FunctorCategory.enrichedHomπ SSet.{0} X Y' j = _
  rw [Category.assoc, Category.assoc]
  erw [Enriched.FunctorCategory.enrichedComp_π]
  erw [MonoidalCategory.whiskerLeft_comp_tensorHom_assoc]
  erw [Enriched.FunctorCategory.homEquiv_apply_π]
  erw [MonoidalCategory.tensorHom_def_assoc, rightUnitor_inv_naturality_assoc]
  rfl

variable {A : Type} [SmallCategory A] {Q : Type} [SmallCategory Q]

/-- The only map of pointed sets out of `⟨0⟩`. -/
def fromZero (i : FinPointed) : FinPointed.of 0 ⟶ i := FinPointed.ofPartial fun a => a.elim0

instance (i : FinPointed) : Subsingleton (FinPointed.of 0 ⟶ i) :=
  ⟨fun f g => InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => by
    rcases o with _ | a
    · exact f.hom.map_point.trans g.hom.map_point.symm
    · exact a.elim0))⟩

/-- The parameter and shape of `x`, with the trivial pointed set. -/
abbrev base (x : (A × FinPointed) × Q) : (A × FinPointed) × Q :=
  ((x.1.1, FinPointed.of 0), x.2)

/-- The action of a map on the trivialised object `base x`. -/
abbrev baseMap {x x' : (A × FinPointed) × Q} (u : x ⟶ x') : base x ⟶ base x' :=
  Prod.mkHom (Prod.mkHom u.1.1 (𝟙 _)) u.2

/-- A map out of `base x` moves `x` to the parameter and shape of its target. -/
abbrev moved {x y : (A × FinPointed) × Q} (h : base x ⟶ y) :
    x ⟶ ((y.1.1, x.1.2), y.2) :=
  Prod.mkHom (Prod.mkHom h.1.1 (𝟙 _)) h.2

/-- The map `base x ⟶ (c, i, q)` over the identities of `c` and `q`. -/
abbrev baseInto (c : A) (i j : FinPointed) (q : Q) :
    base ((c, j), q) ⟶ ((c, i), q) :=
  Prod.mkHom (Prod.mkHom (𝟙 c) (fromZero i)) (𝟙 q)

/-- Two maps out of `base x` agree when their cartesian and shape parts do. -/
theorem base_hom_ext {x y : (A × FinPointed) × Q} {h h' : base x ⟶ y}
    (h₁ : h.1.1 = h'.1.1) (h₂ : h.2 = h'.2) : h = h' :=
  _root_.Prod.ext (_root_.Prod.ext h₁ (Subsingleton.elim _ _)) h₂

/-- The functor of which maps out of the Day convolution are the cocones. -/
abbrev pairs (B X : (A × FinPointed) × Q ⥤ SSet.{0}) :
    (A × (FinPointed × FinPointed)) × Q ⥤ SSet.{0} :=
  diagonalPairs Q ⋙
    Functor.uncurry.obj (((externalProductBifunctorCurried _ _ SSet.{0}).obj B).obj X)

/-- The source of the enriched homs computing the internal hom at `x`. -/
abbrev restricted (B : (A × FinPointed) × Q ⥤ SSet.{0})
    (x : (A × FinPointed) × Q) : (A × FinPointed) × Q ⥤ SSet.{0} :=
  B ⊗ discreteCorepr (base x)

/-- The target of the enriched homs computing the internal hom at `x`. -/
abbrev shifted (C : (A × FinPointed) × Q ⥤ SSet.{0})
    (x : (A × FinPointed) × Q) : (A × FinPointed) × Q ⥤ SSet.{0} :=
  Prod.sectR x _ ⋙ smashAction Q ⋙ C

variable {B X C : (A × FinPointed) × Q ⥤ SSet.{0}}

/-- A simplex of `B(c, i, q)` and one of `X(c, j, q)`, as a simplex of the pairs. -/
abbrev pairElt (c : A) (i j : FinPointed) (q : Q) {m : SimplexCategoryᵒᵖ}
    (b : (B.obj ((c, i), q)).obj m) (ξ : (X.obj ((c, j), q)).obj m) :
    ((pairs B X).obj ((c, (i, j)), q)).obj m :=
  ⟨b, ξ⟩

/-- A simplex of `B(y)` and a map `base x ⟶ y`, as a simplex of the restriction of `B`. -/
abbrev restrictedElt {x y : (A × FinPointed) × Q} {m : SimplexCategoryᵒᵖ}
    (b : (B.obj y).obj m) (h : base x ⟶ y) : ((restricted B x).obj y).obj m :=
  ⟨b, h⟩

/-- A pairing applied to a simplex of `B(c, i, q)` and one of `X(c, j, q)`. -/
def pairValue (β : pairs B X ⟶ smashPairs Q ⋙ C) (c : A) (i j : FinPointed)
    (q : Q) {m : SimplexCategoryᵒᵖ} (b : (B.obj ((c, i), q)).obj m)
    (ξ : (X.obj ((c, j), q)).obj m) : (C.obj ((c, FinPointed.smash.obj (i, j)), q)).obj m :=
  (β.app ((c, (i, j)), q)).app m (pairElt c i j q b ξ)

/-- A pairing commutes with the simplicial operators. -/
theorem pairValue_simplicial (β : pairs B X ⟶ smashPairs Q ⋙ C) (c : A)
    (i j : FinPointed) (q : Q) {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m')
    (b : (B.obj ((c, i), q)).obj m) (ξ : (X.obj ((c, j), q)).obj m) :
    pairValue β c i j q ((B.obj _).map g b) ((X.obj _).map g ξ) =
      (C.obj _).map g (pairValue β c i j q b ξ) :=
  ConcreteCategory.congr_hom ((β.app ((c, (i, j)), q)).naturality g) (pairElt c i j q b ξ)

/-- A pairing is natural in the parameter, the two pointed sets and the shape. -/
theorem pairValue_natural (β : pairs B X ⟶ smashPairs Q ⋙ C) {c c' : A}
    {i i' j j' : FinPointed} {q q' : Q} (γ : c ⟶ c') (φ : i ⟶ i') (ψ : j ⟶ j') (σ : q ⟶ q')
    {m : SimplexCategoryᵒᵖ} (b : (B.obj ((c, i), q)).obj m) (ξ : (X.obj ((c, j), q)).obj m) :
    pairValue β c' i' j' q' ((B.map (Prod.mkHom (Prod.mkHom γ φ) σ)).app m b)
        ((X.map (Prod.mkHom (Prod.mkHom γ ψ) σ)).app m ξ) =
      (C.map (Prod.mkHom (Prod.mkHom γ (FinPointed.smash.map (Prod.mkHom φ ψ))) σ)).app m
        (pairValue β c i j q b ξ) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (β.naturality
    (show ((c, (i, j)), q) ⟶ ((c', (i', j')), q') from
      Prod.mkHom (Prod.mkHom γ (Prod.mkHom φ ψ)) σ)) m) (pairElt c i j q b ξ)

/-- A pairing gives, at `x` and `y`, a simplicial family of maps from `B(y)` and the maps from
`base x` to `y`. -/
def curryComponent (β : pairs B X ⟶ smashPairs Q ⋙ C)
    (x y : (A × FinPointed) × Q) :
    X.obj x ⟶ EnrichedCategory.Hom (V := SSet.{0}) ((restricted B x).obj y)
      ((shifted C x).obj y) where
  app n := ↾fun ξ =>
    { app := fun m f => ↾fun bh =>
        pairValue β y.1.1 y.1.2 x.1.2 y.2 bh.1 ((X.map (moved bh.2)).app m ((X.obj x).map f ξ))
      naturality := fun {m m'} g f => by
        ext ⟨b, h⟩
        refine Eq.trans ?_ (pairValue_simplicial β _ _ _ _ g b _)
        dsimp
        erw [← NatTrans.naturality_apply]
        erw [← Functor.map_comp_apply]
        rfl }
  naturality {n n'} g := by
    ext ξ
    refine Functor.HomObj.ext (funext fun m => funext fun f => ?_)
    ext ⟨b, h⟩
    change pairValue β _ _ _ _ b ((X.map (moved h)).app m ((X.obj x).map f ((X.obj x).map g ξ))) =
      pairValue β _ _ _ _ b ((X.map (moved h)).app m ((X.obj x).map (g ≫ f) ξ))
    rw [Functor.map_comp_apply]

/-- The components of a map to the internal hom. -/
def component (η : X ⟶ ((internalHom Q).obj (op B)).obj C)
    (x y : (A × FinPointed) × Q) :
    X.obj x ⟶ EnrichedCategory.Hom (V := SSet.{0}) ((restricted B x).obj y)
      ((shifted C x).obj y) :=
  η.app x ≫ Enriched.FunctorCategory.enrichedHomπ SSet.{0} (restricted B x) (shifted C x) y

/-- A map to the internal hom evaluated on a simplex of `B(y)` and a map `base x ⟶ y`. -/
def homValue (η : X ⟶ ((internalHom Q).obj (op B)).obj C)
    (x y : (A × FinPointed) × Q) {n m : SimplexCategoryᵒᵖ} (ξ : (X.obj x).obj n)
    (f : n ⟶ m) (b : (B.obj y).obj m) (h : base x ⟶ y) :
    (C.obj ((smashAction Q).obj (x, y))).obj m :=
  ((component η x y).app n ξ).app m f (restrictedElt b h)

/-- Evaluating a restricted simplex is evaluating at the composite operator. -/
theorem homValue_restrict (η : X ⟶ ((internalHom Q).obj (op B)).obj C)
    (x y : (A × FinPointed) × Q) {n m : SimplexCategoryᵒᵖ} (ξ : (X.obj x).obj n)
    (f : n ⟶ m) (b : (B.obj y).obj m) (h : base x ⟶ y) :
    homValue η x y ((X.obj x).map f ξ) (𝟙 m) b h = homValue η x y ξ f b h := by
  have h₁ := ConcreteCategory.congr_hom
    (congrArg (fun σ => Functor.HomObj.app σ m (𝟙 m))
      (ConcreteCategory.congr_hom ((component η x y).naturality f) ξ)) (restrictedElt b h)
  refine h₁.trans ?_
  change (((component η x y).app n ξ).app m (f ≫ 𝟙 m)) (restrictedElt b h) = _
  rw [Category.comp_id]
  rfl

/-- The evaluations commute with the simplicial operators. -/
theorem homValue_simplicial (η : X ⟶ ((internalHom Q).obj (op B)).obj C)
    (x y : (A × FinPointed) × Q) {n m m' : SimplexCategoryᵒᵖ}
    (ξ : (X.obj x).obj n) (f : n ⟶ m) (g : m ⟶ m') (b : (B.obj y).obj m) (h : base x ⟶ y) :
    homValue η x y ξ (f ≫ g) ((B.obj y).map g b) h =
      (C.obj _).map g (homValue η x y ξ f b h) :=
  ConcreteCategory.congr_hom (((component η x y).app n ξ).naturality g f) (restrictedElt b h)

/-- The evaluations are natural in `y`. -/
theorem homValue_right (η : X ⟶ ((internalHom Q).obj (op B)).obj C)
    (x : (A × FinPointed) × Q) {y y' : (A × FinPointed) × Q}
    (g : y ⟶ y') {n m : SimplexCategoryᵒᵖ} (ξ : (X.obj x).obj n) (f : n ⟶ m)
    (b : (B.obj y).obj m) (h : base x ⟶ y) :
    homValue η x y' ξ f ((B.map g).app m b) (h ≫ g) =
      (C.map ((smashAction Q).map (Prod.mkHom (𝟙 x) g))).app m (homValue η x y ξ f b h) := by
  have hc : component η x y ≫ eHomWhiskerLeft SSet.{0} _ ((shifted C x).map g) =
      component η x y' ≫ eHomWhiskerRight SSet.{0} ((restricted B x).map g) _ := by
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (η.app x ≫ ·) (Enriched.FunctorCategory.enrichedHom_condition' SSet.{0}
      (restricted B x) (shifted C x) g)
  have h₁ := ConcreteCategory.congr_hom (congrArg (fun σ => Functor.HomObj.app σ m f)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hc n) ξ)) (restrictedElt b h)
  exact h₁.symm

/-- The shift of the target along a map `x ⟶ x'`. -/
abbrev shiftedMap {x x' : (A × FinPointed) × Q} (u : x ⟶ x') :
    shifted C x ⟶ shifted C x' :=
  Functor.whiskerRight (((Functor.curry.obj (smashAction Q)).map u)) C

/-- The action of the internal hom on a map is computed at each `y`. -/
theorem internalHom_map_π {x x' : (A × FinPointed) × Q} (u : x ⟶ x')
    (y : (A × FinPointed) × Q) :
    (((internalHom Q).obj (op B)).obj C).map u ≫
        Enriched.FunctorCategory.enrichedHomπ SSet.{0} (restricted B x') (shifted C x') y =
      Enriched.FunctorCategory.enrichedHomπ SSet.{0} (restricted B x) (shifted C x) y ≫
        eHomWhiskerRight SSet.{0} (B.obj y ◁ (Functor.whiskerRight (coyoneda.map (baseMap u).op)
          (Functor.const SimplexCategoryᵒᵖ)).app y) _ ≫
        eHomWhiskerLeft SSet.{0} _ (C.map ((smashAction Q).map (Prod.mkHom u (𝟙 y)))) := by
  change (eHomWhiskerRight SSet.{0}
      (B ◁ Functor.whiskerRight (coyoneda.map (baseMap u).op) (Functor.const SimplexCategoryᵒᵖ))
      (shifted C x) ≫ eHomWhiskerLeft SSet.{0} (restricted B x') (shiftedMap u)) ≫
    Enriched.FunctorCategory.enrichedHomπ SSet.{0} (restricted B x') (shifted C x') y = _
  rw [Category.assoc, whiskerLeft_π]
  erw [reassoc_of% whiskerRight_π]
  rfl

/-- The evaluations are natural in `x`. -/
theorem homValue_left (η : X ⟶ ((internalHom Q).obj (op B)).obj C)
    {x x' : (A × FinPointed) × Q} (u : x ⟶ x')
    (y : (A × FinPointed) × Q) {n m : SimplexCategoryᵒᵖ} (ξ : (X.obj x).obj n)
    (f : n ⟶ m) (b : (B.obj y).obj m) (h : base x' ⟶ y) :
    homValue η x' y ((X.map u).app n ξ) f b h =
      (C.map ((smashAction Q).map (Prod.mkHom u (𝟙 y)))).app m
        (homValue η x y ξ f b (baseMap u ≫ h)) := by
  have hc : X.map u ≫ component η x' y = component η x y ≫
      eHomWhiskerRight SSet.{0} (B.obj y ◁ (Functor.whiskerRight (coyoneda.map (baseMap u).op)
        (Functor.const SimplexCategoryᵒᵖ)).app y) _ ≫
      eHomWhiskerLeft SSet.{0} _ (C.map ((smashAction Q).map (Prod.mkHom u (𝟙 y)))) := by
    refine ((Category.assoc _ _ _).symm.trans (congrArg
      (· ≫ Enriched.FunctorCategory.enrichedHomπ SSet.{0} (restricted B x') (shifted C x') y)
      (η.naturality u))).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (η.app x ≫ ·) (internalHom_map_π u y)).trans ?_
    exact (Category.assoc _ _ _).symm
  exact ConcreteCategory.congr_hom (congrArg (fun σ => Functor.HomObj.app σ m f)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hc n) ξ)) (restrictedElt b h)

/-- The components of a pairing form a wedge. -/
theorem curryComponent_wedge (β : pairs B X ⟶ smashPairs Q ⋙ C)
    (x : (A × FinPointed) × Q) {y y' : (A × FinPointed) × Q}
    (g : y ⟶ y') :
    curryComponent β x y ≫ eHomWhiskerLeft SSet.{0} _ ((shifted C x).map g) =
      curryComponent β x y' ≫ eHomWhiskerRight SSet.{0} ((restricted B x).map g) _ := by
  ext n ξ
  refine Functor.HomObj.ext (funext fun m => funext fun f => ?_)
  ext ⟨b, h⟩
  refine Eq.trans (pairValue_natural β g.1.1 g.1.2 (𝟙 x.1.2) g.2 b
    ((X.map (moved h)).app m ((X.obj x).map f ξ))).symm ?_
  dsimp [curryComponent]
  rw [← NatTrans.comp_app_apply, ← Functor.map_comp]
  congr 4

/-- The components of a pairing are natural in `x`. -/
theorem curryComponent_natural (β : pairs B X ⟶ smashPairs Q ⋙ C)
    {x x' : (A × FinPointed) × Q} (u : x ⟶ x')
    (y : (A × FinPointed) × Q) :
    X.map u ≫ curryComponent β x' y = curryComponent β x y ≫
      eHomWhiskerRight SSet.{0} (B.obj y ◁ (Functor.whiskerRight (coyoneda.map (baseMap u).op)
        (Functor.const SimplexCategoryᵒᵖ)).app y) _ ≫
      eHomWhiskerLeft SSet.{0} _ (C.map ((smashAction Q).map (Prod.mkHom u (𝟙 y)))) := by
  ext n ξ
  refine Functor.HomObj.ext (funext fun m => funext fun f => ?_)
  ext ⟨b, h⟩
  refine Eq.trans ?_ (pairValue_natural β (𝟙 y.1.1) (𝟙 y.1.2) u.1.2 (𝟙 y.2) b
    ((X.map (moved (baseMap u ≫ h))).app m ((X.obj x).map f ξ)))
  change pairValue β _ _ _ _ b ((X.map (moved h)).app m ((X.obj x').map f ((X.map u).app n ξ))) = _
  rw [← NatTrans.naturality_apply]
  congr 1
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (B.map_id y) m) b).symm
  · simp only [← NatTrans.comp_app_apply, ← Functor.map_comp]
    congr 4
    ext <;> simp

/-- The map to the internal hom of a pairing. -/
def curry (β : pairs B X ⟶ smashPairs Q ⋙ C) :
    X ⟶ ((internalHom Q).obj (op B)).obj C where
  app x := end_.lift (curryComponent β x) fun y y' g => curryComponent_wedge β x g
  naturality {x x'} u := by
    refine end_.hom_ext fun y => ?_
    have h₁ : end_.lift (curryComponent β x') (fun y y' g => curryComponent_wedge β x' g) ≫
        Enriched.FunctorCategory.enrichedHomπ SSet.{0} (restricted B x') (shifted C x') y =
      curryComponent β x' y := end_.lift_π _ _ _
    have h₂ : end_.lift (curryComponent β x) (fun y y' g => curryComponent_wedge β x g) ≫
        Enriched.FunctorCategory.enrichedHomπ SSet.{0} (restricted B x) (shifted C x) y =
      curryComponent β x y := end_.lift_π _ _ _
    refine (Category.assoc _ _ _).trans ((congrArg (X.map u ≫ ·) h₁).trans ?_)
    refine (curryComponent_natural β u y).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (internalHom_map_π u y)).symm
    exact (congrArg (· ≫ _) h₂.symm).trans (Category.assoc _ _ _)

/-- The evaluation of a map to the internal hom at `(c, i, q)` and `(c, j, q)`. -/
def uncurry (η : X ⟶ ((internalHom Q).obj (op B)).obj C) : pairs B X ⟶ smashPairs Q ⋙ C where
  app p :=
    { app := fun m => ↾fun bξ =>
        homValue η ((p.1.1, p.1.2.2), p.2) ((p.1.1, p.1.2.1), p.2) bξ.2 (𝟙 m) bξ.1
          (baseInto p.1.1 p.1.2.1 p.1.2.2 p.2)
      naturality := fun m m' g => by
        ext ⟨b, ξ⟩
        refine Eq.trans ?_ (homValue_simplicial η _ _ ξ (𝟙 m) g b _)
        rw [Category.id_comp]
        exact homValue_restrict η _ _ ξ g _ _ }
  naturality p p' s := by
    ext m ⟨b, ξ⟩
    let x : (A × FinPointed) × Q := ((p.1.1, p.1.2.2), p.2)
    let x' : (A × FinPointed) × Q := ((p'.1.1, p'.1.2.2), p'.2)
    let y : (A × FinPointed) × Q := ((p.1.1, p.1.2.1), p.2)
    let y' : (A × FinPointed) × Q := ((p'.1.1, p'.1.2.1), p'.2)
    let u : x ⟶ x' := Prod.mkHom (Prod.mkHom s.1.1 s.1.2.2) s.2
    let g : y ⟶ y' := Prod.mkHom (Prod.mkHom s.1.1 s.1.2.1) s.2
    change homValue η x' y' ((X.map u).app m ξ) (𝟙 m) ((B.map g).app m b) (baseInto _ _ _ _) =
      (C.map ((smashPairs Q).map s)).app m
        (homValue η x y ξ (𝟙 m) b (baseInto p.1.1 p.1.2.1 p.1.2.2 p.2))
    refine (homValue_left η u y' ξ _ _ _).trans ?_
    rw [show baseMap u ≫ baseInto p'.1.1 p'.1.2.1 p'.1.2.2 p'.2 =
      baseInto p.1.1 p.1.2.1 p.1.2.2 p.2 ≫ g from
        base_hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm)]
    refine (congrArg _ (homValue_right η x g ξ (𝟙 m) b _)).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app ((C.map_comp _ _).symm.trans
      (congrArg C.map ?_)) m) _)
    refine (((smashAction Q).map_comp _ _).symm).trans ?_
    ext <;> simp [smashAction, smashPairs, u, g]

/-- The components of a curried pairing. -/
theorem component_curry (β : pairs B X ⟶ smashPairs Q ⋙ C)
    (x y : (A × FinPointed) × Q) :
    component (curry β) x y = curryComponent β x y := by
  have h₁ : end_.lift (curryComponent β x) (fun y y' g => curryComponent_wedge β x g) ≫
      Enriched.FunctorCategory.enrichedHomπ SSet.{0} (restricted B x) (shifted C x) y =
    curryComponent β x y := end_.lift_π _ _ _
  exact h₁

/-- A curried pairing evaluates as the pairing. -/
theorem homValue_curry (β : pairs B X ⟶ smashPairs Q ⋙ C)
    (x y : (A × FinPointed) × Q) {n m : SimplexCategoryᵒᵖ} (ξ : (X.obj x).obj n)
    (f : n ⟶ m) (b : (B.obj y).obj m) (h : base x ⟶ y) :
    homValue (curry β) x y ξ f b h =
      pairValue β y.1.1 y.1.2 x.1.2 y.2 b ((X.map (moved h)).app m ((X.obj x).map f ξ)) := by
  simp only [homValue, component_curry]
  rfl

/-- Pairings are the maps to the internal hom. -/
def pairingEquiv : (pairs B X ⟶ smashPairs Q ⋙ C) ≃ (X ⟶ ((internalHom Q).obj (op B)).obj C) where
  toFun := curry
  invFun := uncurry
  left_inv β := by
    ext p m ⟨b, ξ⟩
    refine (homValue_curry β _ _ ξ (𝟙 m) b _).trans ?_
    rw [Functor.map_id_apply]
    exact congrArg (pairValue β _ _ _ _ b)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_id _) m) ξ)
  right_inv η := by
    ext x : 2
    refine end_.hom_ext fun y => ?_
    change component (curry (uncurry η)) x y = component η x y
    rw [component_curry]
    ext n ξ
    refine Functor.HomObj.ext (funext fun m => funext fun f => ?_)
    ext ⟨b, h⟩
    change homValue η ((y.1.1, x.1.2), y.2) y ((X.map (moved h)).app m ((X.obj x).map f ξ)) (𝟙 m) b
      (baseInto _ _ _ _) = homValue η x y ξ f b h
    rw [homValue_left, show baseMap (moved h) ≫ baseInto y.1.1 y.1.2 x.1.2 y.2 = h from
      base_hom_ext (by simp) (by simp), homValue_restrict]
    have : (smashAction Q).map (Prod.mkHom (moved h) (𝟙 y)) = 𝟙 _ := by
      simp [smashAction]
    rw [this]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (C.map_id _) m) _

/-- The Day convolution with `B` is left adjoint to the internal hom out of `B`. -/
def dayHomEquiv :
    ((((dayTensor Q).obj B).obj X) ⟶ C) ≃ (X ⟶ ((internalHom Q).obj (op B)).obj C) :=
  (((smashPairs Q).lanAdjunction SSet.{0}).homEquiv _ C).trans pairingEquiv

/-- Uncurrying is natural in the source. -/
theorem uncurry_comp_left {X' : (A × FinPointed) × Q ⥤ SSet.{0}} (g : X' ⟶ X)
    (η : X ⟶ ((internalHom Q).obj (op B)).obj C) :
    uncurry (g ≫ η) = Functor.whiskerLeft (diagonalPairs Q) (Functor.uncurry.map
      (((externalProductBifunctorCurried _ _ SSet.{0}).obj B).map g)) ≫ uncurry η := by
  ext p m ⟨b, ξ⟩
  rfl

/-- Uncurrying is natural in the target. -/
theorem uncurry_comp_right {C' : (A × FinPointed) × Q ⥤ SSet.{0}} (g : C ⟶ C')
    (η : X ⟶ ((internalHom Q).obj (op B)).obj C) :
    uncurry (η ≫ ((internalHom Q).obj (op B)).map g) =
      uncurry η ≫ Functor.whiskerLeft (smashPairs Q) g := by
  have hc : ∀ x y, component (η ≫ ((internalHom Q).obj (op B)).map g) x y =
      component η x y ≫ eHomWhiskerLeft SSet.{0} _ (g.app ((smashAction Q).obj (x, y))) := by
    intro x y
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (η.app x ≫ ·) ?_
    have h₁ : ((((internalHom Q).obj (op B)).map g).app x) =
        eHomWhiskerLeft SSet.{0} (restricted B x)
          (Functor.whiskerLeft (Prod.sectR x _ ⋙ smashAction Q) g) := by
      dsimp [internalHom]
      simp
      rw [show Prod.mkHom (Prod.mkHom (𝟙 x.1.1) (𝟙 (FinPointed.of 0))) (𝟙 x.2) = 𝟙 (base x) from rfl]
      erw [op_id, coyoneda.map_id]
      simp
      refine (Category.id_comp _).trans ?_
      exact congrArg (eHomWhiskerLeft SSet.{0} (restricted B x)) (NatTrans.ext (funext fun _ => rfl))
    rw [h₁]
    exact whiskerLeft_π _ _ y
  ext p m ⟨b, ξ⟩
  change ((component _ _ _).app m ξ).app m (𝟙 m) _ = _
  rw [hc]
  rfl

/-- The Day convolution with `B` is left adjoint to the internal hom out of `B`. -/
def dayAdjunction (B : (A × FinPointed) × Q ⥤ SSet.{0}) :
    (dayTensor Q).obj B ⊣ (internalHom Q).obj (op B) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ => dayHomEquiv
      homEquiv_naturality_left_symm := fun {X' X C} g η => by
        change (((smashPairs Q).lanAdjunction SSet.{0}).homEquiv _ C).symm (uncurry (g ≫ η)) = _
        rw [uncurry_comp_left]
        exact ((smashPairs Q).lanAdjunction SSet.{0}).homEquiv_naturality_left_symm _ _
      homEquiv_naturality_right := fun {X C C'} f g => by
        refine pairingEquiv.symm.injective ?_
        change pairingEquiv.symm (pairingEquiv _) = uncurry (pairingEquiv _ ≫ _)
        rw [uncurry_comp_right]
        change pairingEquiv.symm (pairingEquiv _) = pairingEquiv.symm (pairingEquiv _) ≫ _
        simp only [Equiv.symm_apply_apply]
        exact ((smashPairs Q).lanAdjunction SSet.{0}).homEquiv_naturality_right _ _ }

end CategoryTheory.SmoothGammaPresheaf
