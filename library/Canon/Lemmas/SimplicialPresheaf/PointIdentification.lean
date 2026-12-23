import Canon.Lemmas.SimplicialPresheaf.FamilyHom

/-!
# The internal hom out of `j(U, ⟨1⟩)` is the powering by `U`

Restriction to `⟨1⟩` identifies the internal hom `Fun⊗(j(U, ⟨1⟩), Y)` on `Cart × Γ` with the
powering `Map(U, Y)`: a family is determined by its values at `⟨1⟩`, and every family of values
there extends along the maps `⟨1⟩ → ⟨m⟩`.
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

noncomputable section

namespace CategoryTheory.SmoothMultisimplicialPresheaf

open SimplicialPresheaf

attribute [local instance] Enriched.FunctorCategory.enrichedOrdinaryCategory

/-- A restricted simplex evaluates by composition. -/
theorem mappingSpaceEval_mappingSpacePullback {J J' : Type} [SmallCategory J] [SmallCategory J']
    (F : J' ⥤ J) {A X : J ⥤ SSet.{0}} {A' X' : J' ⥤ SSet.{0}} (ψ : A' ⟶ F ⋙ A) (φ : F ⋙ X ⟶ X')
    {n : SimplexCategoryᵒᵖ} (σ : (mappingSpace A X).obj n) (j : J') :
    mappingSpaceEval A' X' ((mappingSpacePullback F ψ φ).app n σ) j =
      (ψ.app j).app n ≫ mappingSpaceEval A X σ (F.obj j) ≫ (φ.app j).app n := by
  exact Functor.HomObj.congr_app (ConcreteCategory.congr_hom
    (congrArg (fun g => NatTrans.app g n) (mappingSpacePullback_π F ψ φ j)) σ) n (𝟙 _)

variable (U : CartesianSpace) (Y : CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0})
  (y : CartesianSpaceᵒᵖ × FinPointed)

/-- The source `j(U, ⟨1⟩) × j(V)` of the internal hom at `y = (V, ⟨ℓ⟩)`. -/
abbrev pointSource : CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0} :=
  discreteCorepr ((op U, FinPointed.of 1) : CartesianSpaceᵒᵖ × FinPointed) ⊗
    (Prod.fst _ _ ⋙ discreteCorepr y.1)

/-- The target `Y(-, - ∧ ⟨ℓ⟩)` of the internal hom at `y = (V, ⟨ℓ⟩)`. -/
abbrev pointTarget : CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0} :=
  ((GammaObject.cartSmashShift SSet.{0}).obj Y).obj y.2

/-- `⟨ℓ⟩ = ⟨1⟩ ∧ ⟨ℓ⟩ → ⟨m⟩ ∧ ⟨ℓ⟩` for a map `⟨1⟩ → ⟨m⟩`. -/
abbrev smashPoint (l : FinPointed) {m : FinPointed} (a : FinPointed.of 1 ⟶ m) :
    l ⟶ FinPointed.smash.obj (m, l) :=
  FinPointed.smashOneLeft.inv.app l ≫ FinPointed.smash.map (Prod.mkHom a (𝟙 l))

/-- The maps `⟨ℓ⟩ → ⟨m⟩ ∧ ⟨ℓ⟩` are natural in `⟨m⟩`. -/
theorem smashPoint_comp (l : FinPointed) {m m' : FinPointed} (a : FinPointed.of 1 ⟶ m)
    (b : m ⟶ m') :
    smashPoint l (a ≫ b) = smashPoint l a ≫ FinPointed.smash.map (Prod.mkHom b (𝟙 l)) := by
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (FinPointed.smashOneLeft.inv.app l ≫ ·) (Eq.trans (congrArg FinPointed.smash.map
    (Prod.hom_ext rfl (Category.comp_id (𝟙 l)).symm)) (FinPointed.smash.map_comp
      (Prod.mkHom a (𝟙 l)) (Prod.mkHom b (𝟙 l))))

/-- A pair of maps as a simplex of `j(V) × j(U)`. -/
abbrev coreprElt {V V' W : CartesianSpaceᵒᵖ} (g : V ⟶ W) (f : V' ⟶ W) (n : SimplexCategoryᵒᵖ) :
    ((discreteCorepr V ⊗ discreteCorepr V').obj W).obj n :=
  (g, f)

variable {U Y y} in
/-- The value of a simplex of the powering at `V → W` and `(U, ⟨1⟩) → (W, ⟨m⟩)`. -/
def extendedValue {n : SimplexCategoryᵒᵖ}
    (σ : (((cartPowering (discreteCorepr (op U))).obj Y).obj y).obj n)
    (z : CartesianSpaceᵒᵖ × FinPointed) (φ : (op U, FinPointed.of 1) ⟶ z) (g : y.1 ⟶ z.1) :
    (Y.obj (z.1, FinPointed.smash.obj (z.2, y.2))).obj n :=
  (Y.map (Prod.mkHom (𝟙 z.1) (smashPoint y.2 φ.2) : (z.1, y.2) ⟶
      (z.1, FinPointed.smash.obj (z.2, y.2)))).app n
    (mappingSpaceEval (discreteCorepr y.1 ⊗ discreteCorepr (op U)) (Prod.sectL _ y.2 ⋙ Y) σ z.1
      (coreprElt g φ.1 n))

/-- The values commute with the simplicial operators. -/
theorem extendedValue_simplicial {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (σ : (((cartPowering (discreteCorepr (op U))).obj Y).obj y).obj n)
    (z : CartesianSpaceᵒᵖ × FinPointed) (φ : (op U, FinPointed.of 1) ⟶ z) (g : y.1 ⟶ z.1) :
    extendedValue ((((cartPowering (discreteCorepr (op U))).obj Y).obj y).map θ σ) z φ g =
      (Y.obj _).map θ (extendedValue σ z φ g) := by
  refine Eq.trans ?_ (ConcreteCategory.congr_hom ((Y.map (Prod.mkHom (𝟙 z.1) (smashPoint y.2 φ.2) :
    (z.1, y.2) ⟶ (z.1, FinPointed.smash.obj (z.2, y.2)))).naturality θ) _)
  exact congrArg _ (ConcreteCategory.congr_hom (mappingSpaceEval_map (discreteCorepr y.1 ⊗
    discreteCorepr (op U)) (Prod.sectL _ y.2 ⋙ Y) θ σ z.1) (coreprElt g φ.1 n))

/-- The values are natural in `(W, ⟨m⟩)`. -/
theorem extendedValue_natural {n : SimplexCategoryᵒᵖ}
    (σ : (((cartPowering (discreteCorepr (op U))).obj Y).obj y).obj n)
    {z z' : CartesianSpaceᵒᵖ × FinPointed} (a : z ⟶ z') (φ : (op U, FinPointed.of 1) ⟶ z)
    (g : y.1 ⟶ z.1) :
    extendedValue σ z' (φ ≫ a) (g ≫ a.1) =
      ((pointTarget Y y).map a).app n (extendedValue σ z φ g) := by
  have h₁ : mappingSpaceEval (discreteCorepr y.1 ⊗ discreteCorepr (op U)) (Prod.sectL _ y.2 ⋙ Y) σ
      z'.1 (coreprElt (g ≫ a.1) (φ.1 ≫ a.1) n) =
        (Y.map (Prod.mkHom a.1 (𝟙 y.2) : (z.1, y.2) ⟶ (z'.1, y.2))).app n
          (mappingSpaceEval (discreteCorepr y.1 ⊗ discreteCorepr (op U)) (Prod.sectL _ y.2 ⋙ Y) σ
            z.1 (coreprElt g φ.1 n)) :=
    ConcreteCategory.congr_hom (mappingSpaceEval_naturality (discreteCorepr y.1 ⊗
      discreteCorepr (op U)) (Prod.sectL _ y.2 ⋙ Y) σ a.1) (coreprElt g φ.1 n)
  refine (congrArg _ h₁).trans (((Y ⋙ (evaluation _ _).obj n).map_comp_apply _ _ _).symm.trans
    (Eq.trans ?_ ((Y ⋙ (evaluation _ _).obj n).map_comp_apply _ _ _)))
  refine congrArg (fun k => (Y.map k).app n _) (Prod.hom_ext ?_ ?_)
  · exact (Category.comp_id a.1).trans (Category.id_comp a.1).symm
  · exact (Category.id_comp _).trans (smashPoint_comp y.2 φ.2 a.2)

/-- The simplex of the internal hom with given values at `⟨1⟩`. -/
def pointExtension : ((cartPowering (discreteCorepr (op U))).obj Y).obj y ⟶
    mappingSpace (pointSource U y) (pointTarget Y y) :=
  liftFamilies (fun z =>
    { app := fun n σ => ↾fun q : ((pointSource U y).obj z).obj n => extendedValue σ z q.1 q.2
      naturality := fun θ σ => ConcreteCategory.hom_ext _ _ fun q =>
        extendedValue_simplicial U Y y θ σ z q.1 q.2 })
    fun _ _ g _ σ => ConcreteCategory.hom_ext _ _ fun q =>
      extendedValue_natural U Y y σ g q.1 q.2

/-- A pair of maps as a simplex of the source of the internal hom. -/
abbrev pointElt {U : CartesianSpace} {y z : CartesianSpaceᵒᵖ × FinPointed}
    (φ : (op U, FinPointed.of 1) ⟶ z) (g : y.1 ⟶ z.1) (n : SimplexCategoryᵒᵖ) :
    ((pointSource U y).obj z).obj n :=
  (φ, g)

/-- The values of an extended simplex. -/
theorem mappingSpaceEval_pointExtension {n : SimplexCategoryᵒᵖ}
    (σ : (((cartPowering (discreteCorepr (op U))).obj Y).obj y).obj n)
    (z : CartesianSpaceᵒᵖ × FinPointed) (φ : (op U, FinPointed.of 1) ⟶ z) (g : y.1 ⟶ z.1) :
    mappingSpaceEval (pointSource U y) (pointTarget Y y) ((pointExtension U Y y).app n σ) z
      (pointElt φ g n) = extendedValue σ z φ g :=
  ConcreteCategory.congr_hom (mappingSpaceEval_liftFamilies (A := pointSource U y)
    (T := pointTarget Y y) _ _ σ z) (pointElt φ g n)

/-- The values of a simplex restricted to `⟨1⟩`. -/
theorem mappingSpaceEval_pointIdentification {n : SimplexCategoryᵒᵖ}
    (σ : (mappingSpace (pointSource U y) (pointTarget Y y)).obj n) (W : CartesianSpaceᵒᵖ)
    (g : y.1 ⟶ W) (f : op U ⟶ W) :
    mappingSpaceEval (discreteCorepr y.1 ⊗ discreteCorepr (op U)) (Prod.sectL _ y.2 ⋙ Y)
        (((pointIdentification U Y).app y).app n σ) W (coreprElt g f n) =
      (Y.map ((sliceUnit y.2).app W)).app n (mappingSpaceEval (pointSource U y) (pointTarget Y y) σ
        (W, FinPointed.of 1) (pointElt (Prod.mkHom f (𝟙 _)) g n)) :=
  ConcreteCategory.congr_hom (mappingSpaceEval_mappingSpacePullback
    (Prod.sectL CartesianSpaceᵒᵖ (FinPointed.of 1)) (A := pointSource U y) (X := pointTarget Y y)
    (A' := discreteCorepr y.1 ⊗ discreteCorepr (op U)) (X' := Prod.sectL _ y.2 ⋙ Y) _ _ σ W)
    (coreprElt g f n)

/-- The internal hom out of `j(U, ⟨1⟩)` is the powering by `U`. -/
theorem isIso_pointIdentification : IsIso (pointIdentification U Y) := by
  rw [NatTrans.isIso_iff_isIso_app]
  refine fun y => ⟨pointExtension U Y y, ?_, ?_⟩
  · refine mappingSpace_hom_ext (A := pointSource U y) (T := pointTarget Y y) fun n σ z =>
      ConcreteCategory.hom_ext _ _ fun q => ?_
    refine (mappingSpaceEval_pointExtension U Y y _ z q.1 q.2).trans ?_
    refine (congrArg _ (mappingSpaceEval_pointIdentification U Y y σ z.1 q.2 q.1.1)).trans ?_
    let a : ((z.1, FinPointed.of 1) : CartesianSpaceᵒᵖ × FinPointed) ⟶ z := Prod.mkHom (𝟙 z.1) q.1.2
    refine ((Y ⋙ (evaluation _ _).obj n).map_comp_apply ((sliceUnit y.2).app z.1)
      (Prod.mkHom (𝟙 z.1) (smashPoint y.2 q.1.2)) _).symm.trans ?_
    have h : (sliceUnit y.2).app z.1 ≫ Prod.mkHom (𝟙 z.1) (smashPoint y.2 q.1.2) =
        Prod.mkHom (𝟙 z.1) (FinPointed.smash.map (Prod.mkHom q.1.2 (𝟙 y.2))) :=
      Prod.hom_ext (Category.comp_id (𝟙 z.1)) (FinPointed.smashOneLeft.hom_inv_id_app_assoc y.2 _)
    refine (congrArg (fun k => (Y.map k).app n _) h).trans ?_
    refine (ConcreteCategory.congr_hom (mappingSpaceEval_naturality (pointSource U y)
      (pointTarget Y y) σ a) (pointElt (Prod.mkHom q.1.1 (𝟙 _)) q.2 n)).symm.trans ?_
    refine congrArg (mappingSpaceEval (pointSource U y) (pointTarget Y y) σ z) ?_
    exact Prod.ext (Prod.hom_ext (Category.comp_id _) (Category.id_comp _))
      (Category.comp_id (show y.1 ⟶ z.1 from q.2))
  · refine mappingSpace_hom_ext (A := discreteCorepr y.1 ⊗ discreteCorepr (op U))
      (T := Prod.sectL _ y.2 ⋙ Y) fun n σ W => ConcreteCategory.hom_ext _ _ fun q => ?_
    refine (mappingSpaceEval_pointIdentification U Y y _ W q.1 q.2).trans ?_
    refine (congrArg _ (mappingSpaceEval_pointExtension U Y y σ (W, .of 1) _ q.1)).trans ?_
    refine ((Y ⋙ (evaluation _ _).obj n).map_comp_apply (Prod.mkHom (𝟙 W)
      (smashPoint y.2 (𝟙 (FinPointed.of 1)))) ((sliceUnit y.2).app W) _).symm.trans ?_
    have h : (Prod.mkHom (𝟙 W) (smashPoint y.2 (𝟙 (FinPointed.of 1))) : (W, y.2) ⟶ _) ≫
        (sliceUnit y.2).app W = 𝟙 (W, y.2) := by
      refine Prod.hom_ext (Category.comp_id (𝟙 W)) ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (FinPointed.smashOneLeft.inv.app y.2 ≫ ·) ?_).trans
        (FinPointed.smashOneLeft.inv_hom_id_app y.2)
      exact (congrArg (· ≫ FinPointed.smashOneLeft.hom.app y.2)
        (FinPointed.smash.map_id (FinPointed.of 1, y.2))).trans (Category.id_comp _)
    exact (congrArg (fun k => (Y.map k).app n _) h).trans
      ((Y ⋙ (evaluation _ _).obj n).map_id_apply (W, y.2) _)

end CategoryTheory.SmoothMultisimplicialPresheaf
