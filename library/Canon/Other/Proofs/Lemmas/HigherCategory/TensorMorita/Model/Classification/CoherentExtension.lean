import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.InjectiveReplacement
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.ConstantExtension

/-!
# Canonical maps from powers into replaced rows

A family of maps, constant along the simplices, into a diagram of simplicial spaces extends
canonically to the powers by the simplices once the target is replaced: on a string of indices the
prism of a power is its restriction along the path of first vertices. So it gives a map into the
vertices of the replaced rows, natural in both diagrams.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon.SimplicialSpace

variable {J : Type} [SmallCategory J] {X X' : J ⥤ SSet.{u}} {M M' : J ⥤ SimplicialSpace.{u}}

/-- The replacement of a diagram of simplicial spaces along the simplices and the indices
together. -/
noncomputable def replacedRows (M : J ⥤ SimplicialSpace.{u}) : J ⥤ SimplicialSpace.{u} :=
  (Functor.curry.obj (InjectiveReplacement.obj (Functor.uncurry.obj M.flip))).flip

/-- The map of replaced rows given by a map of diagrams of simplicial spaces. -/
noncomputable def replacedRowsMap (G : M ⟶ M') : replacedRows M ⟶ replacedRows M' :=
  (flipFunctor _ _ _).map (Functor.curry.map
    (InjectiveReplacement.map (Functor.uncurry.map ((flipFunctor _ _ _).map G))))

/-- The constant families into the replaced rows. -/
noncomputable def replacedRowsUnit (M : J ⥤ SimplicialSpace.{u}) : M ⟶ replacedRows M where
  app k :=
    { app := fun p ↦ (InjectiveReplacement.unit (Functor.uncurry.obj M.flip)).app (p, k)
      naturality := fun p p' g ↦ by
        have h := (InjectiveReplacement.unit (Functor.uncurry.obj M.flip)).naturality
          (X := (p, k)) (Y := (p', k)) (Prod.mkHom g (𝟙 k))
        have e : (Functor.uncurry.obj M.flip).map (X := (p, k)) (Y := (p', k))
            (Prod.mkHom g (𝟙 k)) = (M.obj k).map g := by simp
        rw [e] at h
        exact h }
  naturality k k' g := NatTrans.ext (funext fun p ↦ by
    have h := (InjectiveReplacement.unit (Functor.uncurry.obj M.flip)).naturality
      (X := (p, k)) (Y := (p, k')) (Prod.mkHom (𝟙 p) g)
    have e : (Functor.uncurry.obj M.flip).map (X := (p, k)) (Y := (p, k'))
        (Prod.mkHom (𝟙 p) g) = (M.map g).app p := by simp
    rw [e] at h
    exact h)

/-- The constant families into the replaced rows are weak equivalences. -/
theorem isLevelwiseWeakEquivalence_replacedRowsUnit (k : J) :
    IsLevelwiseWeakEquivalence ((replacedRowsUnit M).app k) := fun p ↦
  InjectiveReplacement.isLevelwiseWeakEquivalence_unit (Functor.uncurry.obj M.flip) (p, k)

/-- The replaced rows of a diagram of Kan complexes are injectively fibrant. -/
theorem isInjectivelyFibrant_replacedRows (hM : ∀ k p, SSet.KanComplex ((M.obj k).obj p)) :
    IsInjectivelyFibrant (Functor.uncurry.obj (replacedRows M).flip) :=
  (InjectiveReplacement.isInjectivelyFibrant (Y := Functor.uncurry.obj M.flip)
    fun q ↦ hM q.2 q.1).of_diagramIso (Functor.currying.counitIso.app _).symm

/-- The path of first vertices of a string of simplices under a simplex. -/
def firstVertices {q : SimplexCategoryᵒᵖ × J} {m : ℕ}
    (σ : ComposableArrows (SimplexCategoryᵒᵖ × J) m) (a : q ⟶ σ.left) :
    (⦋m⦌ : SimplexCategory) ⟶ q.1.unop :=
  SimplexCategory.Hom.mk ⟨fun i ↦ (a ≫ σ.map (homOfLE (Fin.zero_le i))).1.unop.toOrderHom 0,
    fun i j h ↦ by
      refine le_of_le_of_eq (b := (a ≫ σ.map (homOfLE (Fin.zero_le i))).1.unop.toOrderHom
        ((σ.map (homOfLE h)).1.unop.toOrderHom 0))
        ((a ≫ σ.map (homOfLE (Fin.zero_le i))).1.unop.toOrderHom.monotone (Fin.zero_le _)) ?_
      exact congrArg (fun f : q ⟶ σ.obj j ↦ f.1.unop.toOrderHom 0)
        ((Category.assoc a _ _).trans (congrArg (a ≫ ·) (σ.map_comp _ _).symm))⟩

/-- Restricting a string restricts its path of first vertices. -/
theorem firstVertices_restrict {q : SimplexCategoryᵒᵖ × J} {m N : ℕ}
    (σ : ComposableArrows (SimplexCategoryᵒᵖ × J) N) (a : q ⟶ σ.left)
    (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌) :
    θ ≫ firstVertices σ a =
      firstVertices (InjectiveReplacement.restrict σ θ)
        (a ≫ InjectiveReplacement.firstMap σ θ) := by
  ext i : 3
  refine congrArg (fun f : q ⟶ σ.obj (θ.toOrderHom i) ↦ f.1.unop.toOrderHom 0)
    (a₁ := a ≫ σ.map (homOfLE (Fin.zero_le (θ.toOrderHom i))))
    (a₂ := (a ≫ InjectiveReplacement.firstMap σ θ) ≫
      (InjectiveReplacement.restrict σ θ).map (homOfLE (Fin.zero_le i))) ?_
  exact (congrArg (a ≫ ·) (σ.map_comp _ _)).trans (Category.assoc a _ _).symm

/-- A map of indices before a string moves its path of first vertices. -/
theorem firstVertices_comp {q q' : SimplexCategoryᵒᵖ × J} (b : q ⟶ q') {m : ℕ}
    (σ : ComposableArrows (SimplexCategoryᵒᵖ × J) m) (a : q' ⟶ σ.left) :
    firstVertices σ (b ≫ a) = firstVertices σ a ≫ b.1.unop := by
  ext i : 3
  refine (congrArg (fun f : q ⟶ _ ↦ f.1.unop.toOrderHom 0) (Category.assoc b a _)).trans ?_
  rfl

/-- A map out of a product read through a map into its first factor, with the factors swapped. -/
noncomputable abbrev prismThrough {A C D K : SSet.{u}} (v : D ⟶ A) (y : A ⊗ C ⟶ K) : C ⊗ D ⟶ K :=
  lift (snd _ _ ≫ v) (fst _ _) ≫ y

theorem prismThrough_shape {A A' C D K : SSet.{u}} (v : D ⟶ A) (g : A ⟶ A') (y : A' ⊗ C ⟶ K) :
    prismThrough v (g ▷ C ≫ y) = prismThrough (v ≫ g) y := by
  rw [prismThrough, prismThrough, ← Category.assoc]
  simp

theorem prismThrough_param {A C C' D K : SSet.{u}} (v : D ⟶ A) (h : C' ⟶ C) (y : A ⊗ C ⟶ K) :
    prismThrough v (A ◁ h ≫ y) = h ▷ D ≫ prismThrough v y := by
  rw [prismThrough, prismThrough, ← Category.assoc, ← Category.assoc]
  simp

theorem prismThrough_comp {A C D D' K : SSet.{u}} (w : D' ⟶ D) (v : D ⟶ A) (y : A ⊗ C ⟶ K) :
    C ◁ w ≫ prismThrough v y = prismThrough (w ≫ v) y := by
  rw [prismThrough, prismThrough, ← Category.assoc]
  simp

theorem prismThrough_snd {A C D K : SSet.{u}} (v : D ⟶ A) (x : C ⟶ K) :
    prismThrough v (snd A C ≫ x) = fst C D ≫ x := by
  rw [prismThrough, CartesianMonoidalCategory.lift_snd_assoc]

variable (δ : X ⋙ Functor.const SimplexCategoryᵒᵖ ⟶ M)

/-- The prism of a power on a string. -/
noncomputable def powerPrism {q : SimplexCategoryᵒᵖ × J} {C : SSet.{u}}
    (y : SSet.stdSimplex.obj q.1.unop ⊗ C ⟶ X.obj q.2) {m : ℕ}
    (σ : ComposableArrows (SimplexCategoryᵒᵖ × J) m) (a : q ⟶ σ.left) :
    C ⊗ (Δ[m] : SSet.{u}) ⟶ (Functor.uncurry.obj M.flip).obj σ.right :=
  prismThrough (SSet.stdSimplex.map (firstVertices σ a)) y ≫
    X.map (a ≫ σ.map (homOfLE (Fin.zero_le (Fin.last m)))).2 ≫ (δ.app σ.right.2).app σ.right.1

theorem app_naturality {q q' : SimplexCategoryᵒᵖ × J} (b : q ⟶ q') :
    (δ.app q.2).app q.1 ≫ (Functor.uncurry.obj M.flip).map b =
      X.map b.2 ≫ (δ.app q'.2).app q'.1 := by
  have h₁ : (δ.app q.2).app q.1 ≫ (M.obj q.2).map b.1 = (δ.app q.2).app q'.1 :=
    ((δ.app q.2).naturality b.1).symm.trans (Category.id_comp _)
  have h₂ : X.map b.2 ≫ (δ.app q'.2).app q'.1 = (δ.app q.2).app q'.1 ≫ (M.map b.2).app q'.1 :=
    NatTrans.congr_app (δ.naturality b.2) q'.1
  rw [h₂, ← h₁, Category.assoc]
  rfl

/-- The prisms of a power are compatible with maps of ordinals. -/
theorem powerPrism_restrict {q : SimplexCategoryᵒᵖ × J} {C : SSet.{u}}
    (y : SSet.stdSimplex.obj q.1.unop ⊗ C ⟶ X.obj q.2) {m N : ℕ}
    (σ : ComposableArrows (SimplexCategoryᵒᵖ × J) N) (a : q ⟶ σ.left)
    (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌) :
    C ◁ SSet.stdSimplex.map θ ≫ powerPrism δ y σ a =
      powerPrism δ y (InjectiveReplacement.restrict σ θ)
          (a ≫ InjectiveReplacement.firstMap σ θ) ≫
        (Functor.uncurry.obj M.flip).map (InjectiveReplacement.lastMap σ θ) := by
  have e : SSet.stdSimplex.map θ ≫ SSet.stdSimplex.map (firstVertices σ a) =
      SSet.stdSimplex.map (firstVertices (InjectiveReplacement.restrict σ θ)
        (a ≫ InjectiveReplacement.firstMap σ θ)) :=
    (SSet.stdSimplex.map_comp _ _).symm.trans
      (congrArg SSet.stdSimplex.map (firstVertices_restrict σ a θ))
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    ((prismThrough_comp _ _ y).trans (congrArg (prismThrough · y) e)))).trans ?_
  refine Eq.trans (congrArg (prismThrough _ y ≫ ·) ?_) (Category.assoc _ _ _).symm
  rw [Category.assoc, app_naturality, ← X.map_comp_assoc]
  refine congrArg (fun f ↦ X.map f ≫ _) ?_
  refine congrArg Prod.snd (?_ : a ≫ σ.map (homOfLE (Fin.zero_le (Fin.last N))) =
    ((a ≫ InjectiveReplacement.firstMap σ θ) ≫ (InjectiveReplacement.restrict σ θ).map
      (homOfLE (Fin.zero_le (Fin.last m)))) ≫ InjectiveReplacement.lastMap σ θ)
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm
  exact congrArg (a ≫ ·) ((σ.map_comp _ _).trans (congrArg (_ ≫ ·) (σ.map_comp _ _)))

/-- The family of prisms of a power. -/
noncomputable def powerFamilyOf {q : SimplexCategoryᵒᵖ × J} {C : SSet.{u}}
    (y : SSet.stdSimplex.obj q.1.unop ⊗ C ⟶ X.obj q.2) :
    InjectiveReplacement.Family (Functor.uncurry.obj M.flip) q C :=
  ⟨fun _ σ a ↦ powerPrism δ y σ a, fun _ _ σ a θ ↦ powerPrism_restrict δ y σ a θ⟩

/-- The powers at an index into the replaced rows. -/
noncomputable def coherentPowersApp (q : SimplexCategoryᵒᵖ × J) :
    (ihom (SSet.stdSimplex.obj q.1.unop)).obj (X.obj q.2) ⟶
      (InjectiveReplacement.obj (Functor.uncurry.obj M.flip)).obj q where
  app l := ↾fun y ↦ powerFamilyOf δ (uncurry ((SSet.yonedaEquiv (n := l.unop)).symm y))
  naturality l l' g := ConcreteCategory.hom_ext _ _ fun y ↦
    InjectiveReplacement.Family.ext' fun m σ a ↦ by
      change powerPrism δ (uncurry (SSet.yonedaEquiv.symm
          (((ihom (SSet.stdSimplex.obj q.1.unop)).obj (X.obj q.2)).map g y))) σ a =
        SSet.stdSimplex.map g.unop ▷ _ ≫ powerPrism δ (uncurry (SSet.yonedaEquiv.symm y)) σ a
      refine (congrArg (fun t ↦ powerPrism δ (uncurry t) σ a)
        (SSet.yonedaEquiv_symm_naturality_left g.unop y).symm).trans ?_
      refine Eq.trans (congrArg (· ≫ _)
        ((congrArg (prismThrough _) (uncurry_natural_left _ _)).trans
        (prismThrough_param _ _ _))) (Category.assoc _ _ _)

/-- The powers into the replaced rows at each index, natural in the simplices and the index. -/
noncomputable def coherentPowers : X ⋙ simplexPowersFunctor ⟶ replacedRows M where
  app k :=
    { app := fun p ↦ coherentPowersApp δ (p, k)
      naturality := fun p p' f ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦
        InjectiveReplacement.Family.ext' fun m σ a ↦ by
          change powerPrism δ (q := (p', k)) (uncurry (SSet.yonedaEquiv.symm
            (((MonoidalClosed.pre (SSet.stdSimplex.map f.unop)).app (X.obj k)).app l y))) σ a =
            powerPrism δ (q := (p, k)) (uncurry (SSet.yonedaEquiv.symm y)) σ
              (Prod.mkHom f (𝟙 k) ≫ a)
          refine congrArg₂ (· ≫ ·) ?_ (congrArg (fun f ↦ X.map f ≫ _) ?_)
          · refine (congrArg (prismThrough _) ((congrArg uncurry
              (SSet.yonedaEquiv_symm_comp y _).symm).trans (uncurry_pre_app _ _ _))).trans
              ((prismThrough_shape _ (SSet.stdSimplex.map f.unop) _).trans
                (congrArg (prismThrough · _) ?_))
            exact ((SSet.stdSimplex.map_comp _ _).symm.trans
                (congrArg SSet.stdSimplex.map (firstVertices_comp (Prod.mkHom f (𝟙 k)) σ a).symm))
          · exact ((congrArg Prod.snd (Category.assoc (Prod.mkHom f (𝟙 k)) a _)).trans
              (Category.id_comp _)).symm }
  naturality k k' g := NatTrans.ext (funext fun p ↦ SSet.hom_ext fun l ↦
    ConcreteCategory.hom_ext _ _ fun y ↦ InjectiveReplacement.Family.ext' fun m σ a ↦ by
      change powerPrism δ (q := (p, k')) (uncurry (SSet.yonedaEquiv.symm
        (((ihom (SSet.stdSimplex.obj p.unop)).map (X.map g)).app l y))) σ a =
        powerPrism δ (q := (p, k)) (uncurry (SSet.yonedaEquiv.symm y)) σ (Prod.mkHom (𝟙 p) g ≫ a)
      refine Eq.trans (congrArg (· ≫ _) (congrArg (prismThrough _) ((congrArg uncurry
        (SSet.yonedaEquiv_symm_comp y _).symm).trans (uncurry_natural_right _ _)))) ?_
      refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine congrArg₂ (· ≫ ·) ?_ (congrArg (_ ≫ ·) ?_)
      · refine congrArg (fun t ↦ lift (snd _ _ ≫ SSet.stdSimplex.map t) (fst _ _)) ?_
        exact ((firstVertices_comp (Prod.mkHom (𝟙 p) g) σ a).trans (Category.comp_id _)).symm
      · refine (X.map_comp_assoc _ _ _).symm.trans (congrArg (fun f ↦ X.map f ≫ _) ?_)
        exact (congrArg Prod.snd (Category.assoc (Prod.mkHom (𝟙 p) g) a _)).symm)

/-- On constant powers the map is the constant families of the given maps. -/
theorem constantFamilyMaps_coherentPowers (k : J) (p : SimplexCategoryᵒᵖ) :
    constantFamilyMaps (SSet.stdSimplex.obj p.unop) (X.obj k) ≫
        ((coherentPowers δ).app k).app p =
      (δ.app k).app p ≫ ((replacedRowsUnit M).app k).app p := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    InjectiveReplacement.Family.ext' fun m σ a ↦ ?_
  change powerPrism δ (q := (p, k)) (uncurry (SSet.yonedaEquiv.symm
      ((constantFamilyMaps (SSet.stdSimplex.obj p.unop) (X.obj k)).app l x))) σ a =
    fst _ _ ≫ SSet.yonedaEquiv.symm (((δ.app k).app p).app l x) ≫
      (Functor.uncurry.obj M.flip).map (a ≫ σ.map (homOfLE (Fin.zero_le (Fin.last m))))
  refine (congrArg (· ≫ _) (congrArg (prismThrough _) ((congrArg uncurry
    (SSet.yonedaEquiv_symm_comp x _).symm).trans ((uncurry_natural_left _ _).trans
      ((congrArg (_ ◁ _ ≫ ·) (uncurry_curry _)).trans
        (CartesianMonoidalCategory.whiskerLeft_snd _ _)))))).trans ?_
  refine ((congrArg (· ≫ _) (prismThrough_snd _ _)).trans (Category.assoc _ _ _)).trans ?_
  refine congrArg (fst _ _ ≫ ·) ?_
  exact ((congrArg (_ ≫ ·) (app_naturality δ _).symm).trans (Category.assoc _ _ _).symm).trans
    (congrArg (· ≫ _) (SSet.yonedaEquiv_symm_comp x _))

/-- The map into the replaced rows is natural in both diagrams. -/
theorem coherentPowers_naturality {δ' : X' ⋙ Functor.const SimplexCategoryᵒᵖ ⟶ M'} {F : X ⟶ X'}
    {G : M ⟶ M'} (h : δ ≫ G = Functor.whiskerRight F _ ≫ δ') :
    coherentPowers δ ≫ replacedRowsMap G =
      Functor.whiskerRight F simplexPowersFunctor ≫ coherentPowers δ' := by
  refine NatTrans.ext (funext fun k ↦ NatTrans.ext (funext fun p ↦ SSet.hom_ext fun l ↦
    ConcreteCategory.hom_ext _ _ fun y ↦ InjectiveReplacement.Family.ext' fun m σ a ↦ ?_))
  change powerPrism δ (q := (p, k)) (uncurry (SSet.yonedaEquiv.symm y)) σ a ≫
      (G.app σ.right.2).app σ.right.1 =
    powerPrism δ' (q := (p, k)) (uncurry (SSet.yonedaEquiv.symm
      (((ihom (SSet.stdSimplex.obj p.unop)).map (F.app k)).app l y))) σ a
  refine Eq.trans ?_ (congrArg (· ≫ _) (congrArg (prismThrough _) ((congrArg uncurry
    (SSet.yonedaEquiv_symm_comp y _).symm).trans (uncurry_natural_right _ _)))).symm
  have h' : (δ.app σ.right.2).app σ.right.1 ≫ (G.app σ.right.2).app σ.right.1 =
      F.app σ.right.2 ≫ (δ'.app σ.right.2).app σ.right.1 :=
    NatTrans.congr_app (NatTrans.congr_app h σ.right.2) σ.right.1
  rw [powerPrism, prismThrough, prismThrough]
  simp only [Category.assoc]
  refine congrArg (fun f ↦ _ ≫ _ ≫ f) ?_
  rw [h', ← F.naturality_assoc]
  rfl

end Canon.SimplicialSpace
