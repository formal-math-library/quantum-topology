import Canon.CategoryTheory.Monoidal.CategoricalGroup.Extension
import Canon.Lemmas.SharedLemmasB.Proofs.CrossedCategories
import Canon.Lemmas.SharedLemmasB.Proofs.GroupActions
import Canon.Lemmas.TensorCat.Grading
import Canon.TensorCat.GCrossed

/-!
# The homogeneous objects of a braided crossed category

In a braided `G`-crossed category (`TensorCat.BraidedGCrossed`) every object is a direct sum of
homogeneous ones. A braided `G`-crossed structure over a monoidal functor `d : D ⥤ G`
(`CategoryTheory.MonoidalCategory.BraidedGCrossedStructure`) gives a degree to every object of `D`.
The homogeneous objects of the first, each with its degree, form a category of the second kind, with
the same action and the same crossed braiding; and the first is determined by the second.

* `Homogeneous γ`, `degree γ`: the monoidal category of homogeneous objects and their degree.
* `homogeneousStructure S`: its braided crossed structure; `homogeneousStructure_act_obj`,
  `homogeneousStructure_braiding`: the values are those of `S`.
* `existsUnique_braidedGCrossed`: for a grading and a linear action that respects it, every braided
  crossed structure on the homogeneous objects comes from exactly one braided crossed category.
-/

noncomputable section

namespace SharedLemmasB.CrossedHomogeneous

open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal Functor.OplaxMonoidal TensorCat
open GroupActions (ofGroupAction map_eq_eqToHom natIso_eqToHom)
open CrossedCategories (hexagon_right_iff hexagon_left_iff braiding_act_iff braidedGCrossed_ext)

universe w w' v u v₂ u₂

section Homogeneous

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] (γ : TensorCat.Grading G C)

/-- The pairs of a degree and an object of that degree. -/
def isHomogeneous : ObjectProperty (Discrete G × C) := fun x => γ.component x.1.as x.2

/-- The unit has degree one, and degrees multiply. -/
instance isHomogeneous_isMonoidal : (isHomogeneous γ).IsMonoidal where
  prop_unit := γ.unit_mem
  prop_tensor _ _ hX hY := γ.tensor_mem hX hY

/-- The monoidal category of homogeneous objects, each with its degree; between objects of different
degrees there are no morphisms. -/
abbrev Homogeneous : Type _ := (isHomogeneous γ).FullSubcategory

variable {γ}

/-- The degree of a homogeneous object. -/
abbrev deg (X : Homogeneous γ) : G := X.obj.1.as

/-- The object of `C`. -/
abbrev ob (X : Homogeneous γ) : C := X.obj.2

/-- The morphism of `C`. -/
abbrev mor {X Y : Homogeneous γ} (f : X ⟶ Y) : ob X ⟶ ob Y := f.hom.2

/-- Morphisms of homogeneous objects are equal if they are equal in `C`. -/
theorem hom_ext {X Y : Homogeneous γ} {f f' : X ⟶ Y} (h : mor f = mor f') : f = f' :=
  ObjectProperty.hom_ext _ (Prod.ext (Subsingleton.elim _ _) h)

/-- The morphism of `C` under a composite that ends with an identification. -/
theorem mor_comp_comp_eqToHom {X Y Z Z' : Homogeneous γ} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z = Z') :
    mor (f ≫ g ≫ eqToHom h) = mor f ≫ mor g ≫ eqToHom (congrArg ob h) := by
  subst h
  rfl

/-- The morphism of `C` under a composite with an identification in the middle. -/
theorem mor_comp_eqToHom_comp {X Y Y' Z : Homogeneous γ} (f : X ⟶ Y) (h : Y = Y') (g : Y' ⟶ Z) :
    mor (f ≫ eqToHom h ≫ g) = (mor f ≫ eqToHom (congrArg ob h)) ≫ mor g := by
  subst h
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- A morphism between objects of one degree. -/
def mk {X Y : Homogeneous γ} (h : deg X = deg Y) (f : ob X ⟶ ob Y) : X ⟶ Y :=
  ObjectProperty.homMk (Discrete.eqToHom h, f)

/-- An isomorphism between objects of one degree. -/
def isoMk {X Y : Homogeneous γ} (h : deg X = deg Y) (e : ob X ≅ ob Y) : X ≅ Y where
  hom := mk h e.hom
  inv := mk h.symm e.inv
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

variable (γ)

/-- The degree, as a monoidal functor. -/
def degree : GradingFunctor G (Homogeneous γ) where
  toFunctor := (isHomogeneous γ).ι ⋙ CategoryTheory.Prod.fst (Discrete G) C
  monoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => Subsingleton.elim _ _
      μIso_hom_natural_right := fun _ _ => Subsingleton.elim _ _
      associativity := fun _ _ _ => Subsingleton.elim _ _
      left_unitality := fun _ => Subsingleton.elim _ _
      right_unitality := fun _ => Subsingleton.elim _ _ }

end Homogeneous

section Action

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] {γ : TensorCat.Grading G C} (T : GroupAction G C)
  (hT : ∀ (g h : G) (X : C), γ.component h X → γ.component (g * h * g⁻¹) ((T.F g).obj X))

/-- An element of the group acts on homogeneous objects. -/
def actFunctor (g : G) : Homogeneous γ ⥤ Homogeneous γ where
  obj X := ⟨(⟨g * deg X * g⁻¹⟩, (T.F g).obj (ob X)), hT g _ _ X.property⟩
  map f := mk (congrArg (fun h => g * h * g⁻¹) (Discrete.eq_of_hom f.hom.1)) ((T.F g).map (mor f))
  map_id _ := hom_ext ((T.F g).map_id _)
  map_comp _ _ := hom_ext ((T.F g).map_comp _ _)

/-- The tensor structure of the functor of an element of the group. -/
instance actFunctorMonoidal (g : G) : (actFunctor T hT g).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := isoMk (show 1 = g * 1 * g⁻¹ by group) (Functor.Monoidal.εIso (T.F g))
      μIso := fun X Y => isoMk (show g * deg X * g⁻¹ * (g * deg Y * g⁻¹) =
        g * (deg X * deg Y) * g⁻¹ by group) (Functor.Monoidal.μIso (T.F g) (ob X) (ob Y))
      μIso_hom_natural_left := fun f X => hom_ext (μ_natural_left (T.F g) (mor f) (ob X))
      μIso_hom_natural_right := fun X f => hom_ext (μ_natural_right (T.F g) (ob X) (mor f))
      associativity := fun X Y Z => hom_ext (associativity (T.F g) (ob X) (ob Y) (ob Z))
      left_unitality := fun X => hom_ext (left_unitality (T.F g) (ob X))
      right_unitality := fun X => hom_ext (right_unitality (T.F g) (ob X)) }

/-- An element of the group acts by an equivalence. -/
instance actFunctor_isEquivalence (g : G) : (actFunctor T hT g).IsEquivalence where
  faithful := ⟨fun h => hom_ext ((T.F g).map_injective (congrArg mor h))⟩
  full := ⟨fun {X Y} f => ⟨mk (by
    have h : g * deg X * g⁻¹ = g * deg Y * g⁻¹ := Discrete.eq_of_hom f.hom.1
    exact mul_left_cancel (mul_right_cancel h)) ((T.F g).preimage (mor f)),
      hom_ext ((T.F g).map_preimage _)⟩⟩
  essSurj := ⟨fun Y => ⟨(actFunctor T hT g⁻¹).obj Y,
    ⟨isoMk (show g * (g⁻¹ * deg Y * g⁻¹⁻¹) * g⁻¹ = deg Y by group)
      ((T.invCompIso g).app (ob Y))⟩⟩⟩

/-- The composition isomorphisms on homogeneous objects. -/
def actComp (g h : G) : actFunctor T hT h ⋙ actFunctor T hT g ≅ actFunctor T hT (g * h) :=
  NatIso.ofComponents (fun X => isoMk (show g * (h * deg X * h⁻¹) * g⁻¹ =
    g * h * deg X * (g * h)⁻¹ by group) ((T.γ g h).app (ob X)))
    fun f => hom_ext ((T.γ g h).hom.naturality (mor f))

/-- The action on the homogeneous objects. -/
def act : GroupAction G (Homogeneous γ) where
  F := actFunctor T hT
  monoidal := actFunctorMonoidal T hT
  isEquivalence := actFunctor_isEquivalence T hT
  γ := actComp T hT
  γ_monoidal g h :=
    { unit := hom_ext (NatTrans.IsMonoidal.unit (τ := (T.γ g h).hom))
      tensor := fun X Y => hom_ext (NatTrans.IsMonoidal.tensor (τ := (T.γ g h).hom) (ob X) (ob Y)) }
  assoc g h l X := hom_ext <| by
    have h1 := mor_comp_comp_eqToHom ((actFunctor T hT g).map ((actComp T hT h l).hom.app X))
      ((actComp T hT g (h * l)).hom.app X)
      (congrArg (fun m => (actFunctor T hT m).obj X) (mul_assoc g h l).symm)
    exact (T.assoc g h l (ob X)).trans h1.symm

end Action

section Values

open MonoidalAutGroupoid

variable {G : Type w'} [Group G]

/-- The components of the transformation between the autoequivalences of two equal elements. -/
theorem natTrans_map_app {D : Type u} [Category.{v} D] [MonoidalCategory D]
    (a : MonoidalCategoryAction G D) {p q : Discrete G} (f : p ⟶ q) (Y : D) :
    (natTrans (a.functor.map f)).app Y =
      eqToHom (congrArg (fun m => (a.functor.obj m).of.obj.obj Y)
        (Discrete.ext (Discrete.eq_of_hom f))) := by
  rw [map_eq_eqToHom]
  exact natIso_eqToHom _ Y

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  {γ : TensorCat.Grading G C} (T : GroupAction G C)
  (hT : ∀ (g h : G) (X : C), γ.component h X → γ.component (g * h * g⁻¹) ((T.F g).obj X))

/-- The composition isomorphism at the degrees of two objects. -/
theorem natTrans_μ_app (X X' Y : Homogeneous γ) :
    (natTrans (μ (ofGroupAction (act T hT)).functor ((degree γ).obj X) ((degree γ).obj X') ≫
      (ofGroupAction (act T hT)).functor.map (μ (degree γ).toFunctor X X'))).app Y =
        (actComp T hT (deg X) (deg X')).hom.app Y :=
  (congrArg ((actComp T hT (deg X) (deg X')).hom.app Y ≫ ·) (natTrans_map_app _ _ Y)).trans
    (Category.comp_id _)

/-- The comparison of the two ways to act by `g` and the degree of an object. -/
theorem mor_natTrans_conj_app (g : G) (X Y : Homogeneous γ) :
    mor ((natTrans (μ (ofGroupAction (act T hT)).functor ⟨g * deg X * g⁻¹⟩ ⟨g⟩ ≫
      (ofGroupAction (act T hT)).functor.map
        (Discrete.eqToHom (inv_mul_cancel_right (g * deg X) g)) ≫
          δ (ofGroupAction (act T hT)).functor ⟨g⟩ ⟨deg X⟩)).app Y) =
      ((T.γ (g * deg X * g⁻¹) g).hom.app (ob Y) ≫
        eqToHom (congrArg (fun m => (T.F m).obj (ob Y)) (inv_mul_cancel_right (g * deg X) g))) ≫
          (T.γ g (deg X)).inv.app (ob Y) := by
  have h : (natTrans (μ (ofGroupAction (act T hT)).functor ⟨g * deg X * g⁻¹⟩ ⟨g⟩ ≫
      (ofGroupAction (act T hT)).functor.map
        (Discrete.eqToHom (inv_mul_cancel_right (g * deg X) g)) ≫
          δ (ofGroupAction (act T hT)).functor ⟨g⟩ ⟨deg X⟩)).app Y =
        (actComp T hT (g * deg X * g⁻¹) g).hom.app Y ≫
          eqToHom (congrArg (fun m => (actFunctor T hT m).obj Y)
            (inv_mul_cancel_right (g * deg X) g)) ≫ (actComp T hT g (deg X)).inv.app Y :=
    congrArg (fun t => (actComp T hT (g * deg X * g⁻¹) g).hom.app Y ≫ t ≫
      (actComp T hT g (deg X)).inv.app Y) (natTrans_map_app _ _ Y)
  exact (congrArg mor h).trans (mor_comp_eqToHom_comp _ _ _)

end Values

section Crossed

open MonoidalAutGroupoid

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)

/-- The crossed braiding of homogeneous objects. -/
def braiding (X Y : Homogeneous S.grading) :
    X ⊗ Y ≅ (actFunctor S.action S.map_component (deg X)).obj Y ⊗ X :=
  isoMk (show deg X * deg Y = deg X * deg Y * (deg X)⁻¹ * deg X by group)
    (S.braiding (deg X) (ob X) X.property (ob Y))

/-- The homogeneous objects of a braided crossed category, with their degrees, the action and the
crossed braiding. -/
def homogeneousStructure : BraidedGCrossedStructure (degree S.grading) where
  action := ofGroupAction (act S.action S.map_component)
  braiding := braiding S
  naturality_left {X X'} f Y := by
    obtain ⟨⟨⟨x⟩, X⟩, hX⟩ := X
    obtain ⟨⟨⟨x'⟩, X'⟩, hX'⟩ := X'
    obtain rfl : x = x' := Discrete.eq_of_hom f.hom.1
    refine hom_ext ((S.braiding_naturality_left x hX hX' (mor f) (ob Y)).trans ?_)
    rw [natTrans_map_app]
    exact congrArg ((S.braiding x X hX (ob Y)).hom ≫ ·) (id_tensorHom _ (mor f)).symm
  naturality_right X {Y Y'} f := hom_ext
    (S.braiding_naturality_right (deg X) (ob X) X.property (mor f))
  hexagon_right X Y Z := hom_ext ((hexagon_right_iff (S.action.F (deg X)) _ _ _).2
    (S.hexagon_forward (deg X) (ob X) X.property (ob Y) (ob Z)))
  hexagon_left X X' Y := by
    refine hom_ext (((hexagon_left_iff ((S.action.γ (deg X) (deg X')).app (ob Y)) _ _ _).2
      (S.hexagon_reverse _ _ _ _ X.property X'.property (ob Y))).trans ?_)
    rw [natTrans_μ_app]
    rfl
  component_act g X := rfl
  braiding_act g X Y := by
    refine hom_ext (((braiding_act_iff (S.action.F g) ((S.action.γ g (deg X)).app (ob Y)) _ _ _).2
      (S.braiding_action g (deg X) (ob X) X.property (ob Y))).trans ?_)
    exact congrArg (fun t => (S.braiding (g * deg X * g⁻¹) ((S.action.F g).obj (ob X))
      (S.map_component g (deg X) (ob X) X.property) ((S.action.F g).obj (ob Y))).hom ≫
        t ▷ (S.action.F g).obj (ob X) ≫ μ (S.action.F g) ((S.action.F (deg X)).obj (ob Y)) (ob X))
          (mor_natTrans_conj_app S.action S.map_component g X Y).symm

/-- The group acts on homogeneous objects as in `S`. -/
theorem homogeneousStructure_act_obj (g : G) (Y : Homogeneous S.grading) :
    ob (((homogeneousStructure S).action.act g).obj Y) = (S.action.F g).obj (ob Y) :=
  rfl

/-- The crossed braiding of homogeneous objects is that of `S`. -/
theorem homogeneousStructure_braiding (X Y : Homogeneous S.grading) :
    mor ((homogeneousStructure S).braiding X Y).hom =
      (S.braiding (deg X) (ob X) X.property (ob Y)).hom :=
  rfl

end Crossed

section Extension

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] (γ : TensorCat.Grading G C) {D : Type u₂} [Category.{v₂} D] [Preadditive D]

/-- Every object has a finite partition of its identity through homogeneous objects. -/
theorem exists_partition (Y : C) : ∃ (n : ℕ) (g : Fin n → G) (Z : Fin n → C)
    (p : ∀ i, Y ⟶ Z i) (q : ∀ i, Z i ⟶ Y), (∀ i, γ.component (g i) (Z i)) ∧
      ∑ i, p i ≫ q i = 𝟙 Y := by
  obtain ⟨n, g, Z, b, hZ, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition Y
  refine ⟨n, g, Z, fun i => e.hom ≫ b.π i, fun i => b.ι i ≫ e.inv, hZ, ?_⟩
  have h := IsBilimit.total hb
  calc _ = e.hom ≫ (∑ i, b.π i ≫ b.ι i) ≫ e.inv := by
        simp [Preadditive.comp_sum, Preadditive.sum_comp]
    _ = 𝟙 Y := by simp [h]

/-- Morphisms out of a value of an additive functor agree if they agree on homogeneous objects. -/
theorem map_ext (P : C ⥤ D) [P.Additive] {Y : C} {Z : D} {f f' : P.obj Y ⟶ Z}
    (h : ∀ (g : G) (Y' : C), γ.component g Y' → ∀ i : Y' ⟶ Y, P.map i ≫ f = P.map i ≫ f') :
    f = f' := by
  obtain ⟨n, g, W, p, q, hW, hpq⟩ := exists_partition γ Y
  have key : ∀ t : P.obj Y ⟶ Z, t = ∑ i, P.map (p i) ≫ P.map (q i) ≫ t := fun t => by
    conv_lhs => rw [← Category.id_comp t, ← P.map_id, ← hpq, P.map_sum, Preadditive.sum_comp]
    simp
  rw [key f, key f']
  exact Finset.sum_congr rfl fun i _ => by rw [h (g i) (W i) (hW i) (q i)]

/-- A natural family of morphisms between the values of two additive functors at homogeneous objects
extends to all objects. -/
theorem exists_natTrans (P Q : C ⥤ D) [P.Additive] [Q.Additive]
    (c : ∀ (g : G) (Y : C), γ.component g Y → (P.obj Y ⟶ Q.obj Y))
    (hc : ∀ (g : G) (Y Y' : C) (hY : γ.component g Y) (hY' : γ.component g Y') (f : Y ⟶ Y'),
      P.map f ≫ c g Y' hY' = c g Y hY ≫ Q.map f) :
    ∃ t : P ⟶ Q, ∀ (g : G) (Y : C) (hY : γ.component g Y), t.app Y = c g Y hY := by
  choose n g W p q hW hpq using exists_partition γ
  have nat : ∀ {a b : G} {Y Y' : C} (hY : γ.component a Y) (hY' : γ.component b Y') (f : Y ⟶ Y'),
      P.map f ≫ c b Y' hY' = c a Y hY ≫ Q.map f := fun {a b Y Y'} hY hY' f => by
    by_cases hab : a = b
    · subst hab
      exact hc a Y Y' hY hY' f
    · rw [γ.eq_zero_of_ne hab hY hY' f, P.map_zero, Q.map_zero, zero_comp, comp_zero]
  let s : ∀ Y, P.obj Y ⟶ Q.obj Y := fun Y => ∑ i, P.map (p Y i) ≫ c _ _ (hW Y i) ≫ Q.map (q Y i)
  have key : ∀ {a : G} {Z Y : C} (hZ : γ.component a Z) (j : Z ⟶ Y),
      P.map j ≫ s Y = c a Z hZ ≫ Q.map j := fun {a Z Y} hZ j => by
    calc P.map j ≫ s Y = ∑ i, c a Z hZ ≫ Q.map (j ≫ p Y i) ≫ Q.map (q Y i) := by
          rw [Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← P.map_comp_assoc, reassoc_of% nat hZ (hW Y i) (j ≫ p Y i)]
      _ = c a Z hZ ≫ Q.map (j ≫ ∑ i, p Y i ≫ q Y i) := by
          rw [Preadditive.comp_sum, Q.map_sum, Preadditive.comp_sum]
          simp
      _ = _ := by rw [hpq, Category.comp_id]
  refine ⟨{ app := s, naturality := fun Y Y' f => map_ext γ P fun a Z hZ j => ?_ },
    fun a Y hY => ?_⟩
  · rw [← P.map_comp_assoc, key hZ, reassoc_of% key hZ j, Q.map_comp]
  · have h := key hY (𝟙 Y)
    rwa [P.map_id, Q.map_id, Category.id_comp, Category.comp_id] at h

end Extension

section Naturality

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (F : C ⥤ C) [F.Monoidal]

/-- The hexagon for a product on the right is natural in the first factor of the product. -/
theorem hexagon_right_natural_left {X Y Y' Z : C} (j : Y' ⟶ Y) (a : X ⊗ Y ⟶ F.obj Y ⊗ X)
    (a' : X ⊗ Y' ⟶ F.obj Y' ⊗ X) (b : X ⊗ Z ⟶ F.obj Z ⊗ X) (h : X ◁ j ≫ a = a' ≫ F.map j ▷ X) :
    X ◁ (j ▷ Z) ≫ (α_ X Y Z).inv ≫ a ▷ Z ≫ (α_ _ X Z).hom ≫ F.obj Y ◁ b ≫ (α_ _ _ X).inv ≫
        μ F Y Z ▷ X =
      ((α_ X Y' Z).inv ≫ a' ▷ Z ≫ (α_ _ X Z).hom ≫ F.obj Y' ◁ b ≫ (α_ _ _ X).inv ≫
        μ F Y' Z ▷ X) ≫ F.map (j ▷ Z) ▷ X := by
  simp only [Category.assoc]
  rw [← comp_whiskerRight, ← μ_natural_left, comp_whiskerRight,
    ← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc, ← h,
    comp_whiskerRight_assoc, associator_inv_naturality_middle_assoc]

/-- The hexagon for a product on the right is natural in the second factor of the product. -/
theorem hexagon_right_natural_right {X Y Z Z' : C} (j : Z' ⟶ Z) (a : X ⊗ Y ⟶ F.obj Y ⊗ X)
    (b : X ⊗ Z ⟶ F.obj Z ⊗ X) (b' : X ⊗ Z' ⟶ F.obj Z' ⊗ X) (h : X ◁ j ≫ b = b' ≫ F.map j ▷ X) :
    X ◁ (Y ◁ j) ≫ (α_ X Y Z).inv ≫ a ▷ Z ≫ (α_ _ X Z).hom ≫ F.obj Y ◁ b ≫ (α_ _ _ X).inv ≫
        μ F Y Z ▷ X =
      ((α_ X Y Z').inv ≫ a ▷ Z' ≫ (α_ _ X Z').hom ≫ F.obj Y ◁ b' ≫ (α_ _ _ X).inv ≫
        μ F Y Z' ▷ X) ≫ F.map (Y ◁ j) ▷ X := by
  simp only [Category.assoc]
  rw [← comp_whiskerRight, ← μ_natural_right, comp_whiskerRight,
    ← associator_inv_naturality_middle_assoc, ← whiskerLeft_comp_assoc, ← h, whiskerLeft_comp_assoc,
    ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_right_assoc]

/-- The hexagon for a product on the left is natural in the object on the right. -/
theorem hexagon_left_natural {X Y : C} {A B D : C ⥤ C} (e : A ⟶ B) {Z Z' : C} (j : Z' ⟶ Z)
    (a : Y ⊗ Z ⟶ D.obj Z ⊗ Y) (a' : Y ⊗ Z' ⟶ D.obj Z' ⊗ Y) (ha : Y ◁ j ≫ a = a' ≫ D.map j ▷ Y)
    (b : X ⊗ D.obj Z ⟶ A.obj Z ⊗ X) (b' : X ⊗ D.obj Z' ⟶ A.obj Z' ⊗ X)
    (hb : X ◁ D.map j ≫ b = b' ≫ A.map j ▷ X) :
    (X ⊗ Y) ◁ j ≫ (α_ X Y Z).hom ≫ X ◁ a ≫ (α_ X _ Y).inv ≫ b ▷ Y ≫ (α_ _ X Y).hom ≫
        e.app Z ▷ (X ⊗ Y) =
      ((α_ X Y Z').hom ≫ X ◁ a' ≫ (α_ X _ Y).inv ≫ b' ▷ Y ≫ (α_ _ X Y).hom ≫
        e.app Z' ▷ (X ⊗ Y)) ≫ B.map j ▷ (X ⊗ Y) := by
  simp only [Category.assoc]
  rw [← comp_whiskerRight, ← e.naturality, comp_whiskerRight, ← associator_naturality_left_assoc,
    ← comp_whiskerRight_assoc, ← hb, comp_whiskerRight_assoc,
    ← associator_inv_naturality_middle_assoc, ← whiskerLeft_comp_assoc, ← ha,
    whiskerLeft_comp_assoc, associator_naturality_right_assoc]

/-- The two sides of the compatibility with the action are natural. -/
theorem braiding_act_natural {X : C} {H K : C ⥤ C} (r : F ⋙ K ⟶ H ⋙ F) {Y Y' : C} (j : Y' ⟶ Y)
    (c : X ⊗ Y ⟶ H.obj Y ⊗ X) (c' : X ⊗ Y' ⟶ H.obj Y' ⊗ X) (hc : X ◁ j ≫ c = c' ≫ H.map j ▷ X)
    (d : F.obj X ⊗ F.obj Y ⟶ K.obj (F.obj Y) ⊗ F.obj X)
    (d' : F.obj X ⊗ F.obj Y' ⟶ K.obj (F.obj Y') ⊗ F.obj X)
    (hd : F.obj X ◁ F.map j ≫ d = d' ≫ K.map (F.map j) ▷ F.obj X)
    (h : μ F X Y' ≫ F.map c' = d' ≫ r.app Y' ▷ F.obj X ≫ μ F (H.obj Y') X) :
    F.obj X ◁ F.map j ≫ μ F X Y ≫ F.map c =
      F.obj X ◁ F.map j ≫ d ≫ r.app Y ▷ F.obj X ≫ μ F (H.obj Y) X := by
  have hr : K.map (F.map j) ≫ r.app Y = r.app Y' ≫ F.map (H.map j) := r.naturality j
  rw [μ_natural_right_assoc, ← F.map_comp, hc, F.map_comp, reassoc_of% h, reassoc_of% hd,
    ← comp_whiskerRight_assoc, hr, comp_whiskerRight_assoc, μ_natural_left]

end Naturality

section Converse

open MonoidalAutGroupoid

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] {γ : TensorCat.Grading G C}

/-- A natural family of isomorphisms between the values of two additive functors at homogeneous
objects extends to all objects. -/
theorem exists_natIso {D : Type u₂} [Category.{v₂} D] [Preadditive D] (P Q : C ⥤ D) [P.Additive]
    [Q.Additive] (c : ∀ (g : G) (Y : C), γ.component g Y → (P.obj Y ≅ Q.obj Y))
    (hc : ∀ (g : G) (Y Y' : C) (hY : γ.component g Y) (hY' : γ.component g Y') (f : Y ⟶ Y'),
      P.map f ≫ (c g Y' hY').hom = (c g Y hY).hom ≫ Q.map f) :
    ∃ t : P ≅ Q, ∀ (g : G) (Y : C) (hY : γ.component g Y), t.hom.app Y = (c g Y hY).hom := by
  obtain ⟨t, ht⟩ := exists_natTrans γ P Q (fun g Y hY => (c g Y hY).hom) hc
  obtain ⟨s, hs⟩ := exists_natTrans γ Q P (fun g Y hY => (c g Y hY).inv) fun g Y Y' hY hY' f => by
    rw [Iso.eq_inv_comp, ← reassoc_of% hc g Y Y' hY hY' f, Iso.hom_inv_id, Category.comp_id]
  refine ⟨⟨t, s, ?_, ?_⟩, ht⟩
  · ext Y
    refine map_ext γ P fun g Z hZ i => ?_
    rw [NatTrans.comp_app, t.naturality_assoc, s.naturality, ht g Z hZ, hs g Z hZ,
      Iso.hom_inv_id_assoc, NatTrans.id_app, Category.comp_id]
  · ext Y
    refine map_ext γ Q fun g Z hZ i => ?_
    rw [NatTrans.comp_app, s.naturality_assoc, t.naturality, ht g Z hZ, hs g Z hZ,
      Iso.inv_hom_id_assoc, NatTrans.id_app, Category.comp_id]

/-- The isomorphism of `C` under one of homogeneous objects. -/
def morIso {X Y : Homogeneous γ} (e : X ≅ Y) : ob X ≅ ob Y where
  hom := mor e.hom
  inv := mor e.inv
  hom_inv_id := congrArg mor e.hom_inv_id
  inv_hom_id := congrArg mor e.inv_hom_id

variable {k : Type w} [Field k] [Linear k C] (T : GroupAction G C)
  (hT : ∀ (g h : G) (X : C), γ.component h X → γ.component (g * h * g⁻¹) ((T.F g).obj X))
  (hL : ∀ g, LaxMonoidalFunctor.isLinear k C (LaxMonoidalFunctor.of (T.F g)))

include hL in
/-- A natural crossed braiding with homogeneous objects extends to all objects. -/
theorem exists_extension
    (c : ∀ X Y : Homogeneous γ, X ⊗ Y ≅ ((ofGroupAction (act T hT)).act (deg X)).obj Y ⊗ X)
    (h : ∀ (X : Homogeneous γ) {Y Y' : Homogeneous γ} (f : Y ⟶ Y'), X ◁ f ≫ (c X Y').hom =
      (c X Y).hom ≫ ((ofGroupAction (act T hT)).act (deg X)).map f ▷ X) (X : Homogeneous γ) :
    ∃ t : tensorLeft (ob X) ≅ T.F (deg X) ⋙ tensorRight (ob X), ∀ Y : Homogeneous γ,
      t.hom.app (ob Y) = mor (c X Y).hom := by
  have := γ.monoidalPreadditive
  obtain ⟨_, _⟩ := hL (deg X)
  have : (T.F (deg X)).Additive := ‹(LaxMonoidalFunctor.of (T.F (deg X))).toFunctor.Additive›
  obtain ⟨t, ht⟩ := exists_natIso (γ := γ) (tensorLeft (ob X)) (T.F (deg X) ⋙ tensorRight (ob X))
    (fun g Y hY => morIso (c X ⟨(⟨g⟩, Y), hY⟩)) fun g Y Y' hY hY' f =>
      congrArg mor (h X (Y := ⟨(⟨g⟩, Y), hY⟩) (Y' := ⟨(⟨g⟩, Y'), hY'⟩) (mk rfl f))
  exact ⟨t, fun Y => ht (deg Y) (ob Y) Y.property⟩

omit [Preadditive C] in
/-- Braided crossed structures with the same action and crossed braiding are equal. -/
theorem crossedStructure_ext {d : GradingFunctor G C} {E E' : BraidedGCrossedStructure d}
    (h₁ : E.action = E'.action) (h₂ : E.braiding ≍ E'.braiding) : E = E' := by
  obtain ⟨⟨a, c, _, _, _, _⟩, _, _⟩ := E
  obtain ⟨⟨a', c', _, _, _, _⟩, _, _⟩ := E'
  obtain rfl : a = a' := h₁
  obtain rfl : c = c' := eq_of_heq h₂
  rfl

include hL in
/-- Every braided crossed structure on the homogeneous objects, over the restricted action, is that
of a braided crossed category. -/
theorem exists_braidedGCrossed (E : BraidedGCrossedStructure (degree γ))
    (hE : E.action = ofGroupAction (act T hT)) :
    ∃ S : BraidedGCrossed k G C, S.grading = γ ∧ S.action = T ∧ homogeneousStructure S ≍ E := by
  obtain ⟨⟨a, c, nl, nr, hr, hl⟩, ca, ba⟩ := E
  obtain rfl : a = _ := hE
  choose t ht using exists_extension T hT hL c nr
  have hp := γ.monoidalPreadditive
  have hA : ∀ g, (T.F g).Additive := fun g => (hL g).1
  have nat : ∀ (X : Homogeneous γ) {Y Y' : C} (f : Y ⟶ Y'), ob X ◁ f ≫ (t X).hom.app Y' =
      (t X).hom.app Y ≫ (T.F (deg X)).map f ▷ ob X := fun X _ _ f => (t X).hom.naturality f
  refine ⟨{ grading := γ
            action := T
            braiding := fun g X hX Y => (t ⟨(⟨g⟩, X), hX⟩).app Y
            map_add := fun g X Y f f' => (T.F g).map_add
            map_smul := fun g a X Y f => (hL g).2.map_smul f a
            map_component := hT
            braiding_naturality_left := ?_
            braiding_naturality_right := fun g X hX Y Y' f => nat ⟨(⟨g⟩, X), hX⟩ f
            hexagon_forward := ?_
            hexagon_reverse := ?_
            braiding_action := ?_ }, rfl, rfl, ?_⟩
  · intro g X X' hX hX' f Y
    let A : Homogeneous γ := ⟨(⟨g⟩, X), hX⟩
    let A' : Homogeneous γ := ⟨(⟨g⟩, X'), hX'⟩
    refine map_ext γ (tensorLeft X) fun h Z hZ j => ?_
    have h₁ : f ▷ Z ≫ (t A').hom.app Z = (t A).hom.app Z ≫ (T.F g).obj Z ◁ f := by
      have h₂ := nl (X := A) (X' := A') (mk rfl f) ⟨(⟨h⟩, Z), hZ⟩
      rw [natTrans_map_app] at h₂
      rw [show (t A').hom.app Z = mor (c A' ⟨(⟨h⟩, Z), hZ⟩).hom from ht A' ⟨(⟨h⟩, Z), hZ⟩,
        show (t A).hom.app Z = mor (c A ⟨(⟨h⟩, Z), hZ⟩).hom from ht A ⟨(⟨h⟩, Z), hZ⟩]
      exact (congrArg mor h₂).trans
        (congrArg (mor (c A ⟨(⟨h⟩, Z), hZ⟩).hom ≫ ·) (id_tensorHom _ f))
    change X ◁ j ≫ f ▷ Y ≫ (t A').hom.app Y = X ◁ j ≫ (t A).hom.app Y ≫ (T.F g).obj Y ◁ f
    have h₂ := nat A' j
    have h₃ := nat A j
    change X' ◁ j ≫ _ = _ ≫ (T.F g).map j ▷ X' at h₂
    change X ◁ j ≫ _ = _ ≫ (T.F g).map j ▷ X at h₃
    rw [whisker_exchange_assoc, h₂, reassoc_of% h₁, reassoc_of% h₃, whisker_exchange]
  · intro g X hX Y Z
    let A : Homogeneous γ := ⟨(⟨g⟩, X), hX⟩
    refine (hexagon_right_iff (T.F g) _ _ _).1 ?_
    refine map_ext γ (tensorRight Z ⋙ tensorLeft X) fun a Y' hY' j => ?_
    refine Eq.trans ?_ (hexagon_right_natural_left (T.F g) j ((t A).hom.app Y) ((t A).hom.app Y')
      ((t A).hom.app Z) (nat A j)).symm
    refine (nat A (j ▷ Z)).trans (congrArg (· ≫ (T.F g).map (j ▷ Z) ▷ X) ?_)
    refine map_ext γ (tensorLeft Y' ⋙ tensorLeft X) fun b Z' hZ' j' => ?_
    refine Eq.trans ?_ (hexagon_right_natural_right (T.F g) j' ((t A).hom.app Y') ((t A).hom.app Z)
      ((t A).hom.app Z') (nat A j')).symm
    refine (nat A (Y' ◁ j')).trans (congrArg (· ≫ (T.F g).map (Y' ◁ j') ▷ X) ?_)
    refine (ht A (⟨(⟨a⟩, Y'), hY'⟩ ⊗ ⟨(⟨b⟩, Z'), hZ'⟩)).trans ((congrArg mor (hr A _ _)).trans ?_)
    rw [show (t A).hom.app Y' = mor (c A ⟨(⟨a⟩, Y'), hY'⟩).hom from ht A ⟨(⟨a⟩, Y'), hY'⟩,
      show (t A).hom.app Z' = mor (c A ⟨(⟨b⟩, Z'), hZ'⟩).hom from ht A ⟨(⟨b⟩, Z'), hZ'⟩]
    rfl
  · intro g h X Y hX hY Z
    let A : Homogeneous γ := ⟨(⟨g⟩, X), hX⟩
    let B : Homogeneous γ := ⟨(⟨h⟩, Y), hY⟩
    refine (hexagon_left_iff ((T.γ g h).app Z) _ _ _).1 ?_
    refine map_ext γ (tensorLeft (X ⊗ Y)) fun a Z' hZ' j => ?_
    refine Eq.trans ?_ (hexagon_left_natural (T.γ g h).hom j ((t B).hom.app Z) ((t B).hom.app Z')
      (nat B j) ((t A).hom.app ((T.F h).obj Z)) ((t A).hom.app ((T.F h).obj Z'))
      (nat A ((T.F h).map j))).symm
    refine (nat (A ⊗ B) j).trans (congrArg (· ≫ (T.F (g * h)).map j ▷ (X ⊗ Y)) ?_)
    refine (ht (A ⊗ B) ⟨(⟨a⟩, Z'), hZ'⟩).trans ((congrArg mor (hl A B _)).trans ?_)
    rw [natTrans_μ_app, show (t B).hom.app Z' = mor (c B ⟨(⟨a⟩, Z'), hZ'⟩).hom from
      ht B ⟨(⟨a⟩, Z'), hZ'⟩, show (t A).hom.app ((T.F h).obj Z') =
        mor (c A ((actFunctor T hT h).obj ⟨(⟨a⟩, Z'), hZ'⟩)).hom from
          ht A ((actFunctor T hT h).obj ⟨(⟨a⟩, Z'), hZ'⟩)]
    rfl
  · intro g h X hX Y
    let A : Homogeneous γ := ⟨(⟨h⟩, X), hX⟩
    let A' : Homogeneous γ := ⟨(⟨g * h * g⁻¹⟩, (T.F g).obj X), hT g h X hX⟩
    refine (braiding_act_iff (T.F g) ((T.γ g h).app Y) _ _ _).1 ?_
    refine map_ext γ (T.F g ⋙ tensorLeft ((T.F g).obj X)) fun a Y' hY' j => ?_
    refine (braiding_act_natural (T.F g) ((T.γ (g * h * g⁻¹) g).hom ≫
      (T.congrIso (inv_mul_cancel_right (g * h) g)).hom ≫ (T.γ g h).inv) j ((t A).hom.app Y)
      ((t A).hom.app Y') (nat A j) ((t A').hom.app ((T.F g).obj Y))
      ((t A').hom.app ((T.F g).obj Y')) (nat A' ((T.F g).map j)) ?_).trans ?_
    · have h₁ := congrArg mor (ba g A ⟨(⟨a⟩, Y'), hY'⟩)
      rw [show (t A).hom.app Y' = mor (c A ⟨(⟨a⟩, Y'), hY'⟩).hom from ht A ⟨(⟨a⟩, Y'), hY'⟩,
        show (t A').hom.app ((T.F g).obj Y') = mor (c A' ((actFunctor T hT g).obj
          ⟨(⟨a⟩, Y'), hY'⟩)).hom from ht A' ((actFunctor T hT g).obj ⟨(⟨a⟩, Y'), hY'⟩)]
      refine h₁.trans ((congrArg (fun t => mor (c A' ((actFunctor T hT g).obj
        ⟨(⟨a⟩, Y'), hY'⟩)).hom ≫ t ▷ (T.F g).obj X ≫ μ (T.F g) ((T.F h).obj Y') X)
          (mor_natTrans_conj_app T hT g A ⟨(⟨a⟩, Y'), hY'⟩)).trans ?_)
      rw [NatTrans.comp_app, NatTrans.comp_app, GroupAction.congrIso_hom_app, Category.assoc]
      rfl
    · rw [NatTrans.comp_app, NatTrans.comp_app, GroupAction.congrIso_hom_app, Category.assoc]
      rfl
  · exact heq_of_eq (crossedStructure_ext rfl (heq_of_eq (funext fun X => funext fun Y =>
      Iso.ext (hom_ext (ht X Y)))))

/-- A braided crossed category is determined by its grading, its action and the crossed braiding of
homogeneous objects. -/
theorem homogeneousStructure_injective {S S' : BraidedGCrossed k G C} (h₁ : S.grading = S'.grading)
    (h₂ : S.action = S'.action) (h₃ : homogeneousStructure S ≍ homogeneousStructure S') :
    S = S' := by
  obtain ⟨γ, T, c, _, _, _, _, nr, _, _, _⟩ := S
  obtain ⟨γ', T', c', _, _, _, _, nr', _, _, _⟩ := S'
  obtain rfl : γ = γ' := h₁
  obtain rfl : T = T' := h₂
  have hp := γ.monoidalPreadditive
  refine braidedGCrossed_ext rfl rfl (heq_of_eq ?_)
  funext g X hX Y
  refine Iso.ext (map_ext γ (tensorLeft X) fun h Z hZ j => ?_)
  have h₄ := congrFun₂ (eq_of_heq (congr_arg_heq (fun E => E.braiding) (eq_of_heq h₃)))
    ⟨(⟨g⟩, X), hX⟩ ⟨(⟨h⟩, Z), hZ⟩
  exact (nr g X hX j).trans ((congrArg (fun e => mor e.hom ≫ (T.F g).map j ▷ X) h₄).trans
    (nr' g X hX j).symm)

include hL in
/-- **A braided crossed category is a braided crossed structure on its homogeneous objects.** -/
theorem existsUnique_braidedGCrossed (E : BraidedGCrossedStructure (degree γ))
    (hE : E.action = ofGroupAction (act T hT)) :
    ∃! S : BraidedGCrossed k G C,
      S.grading = γ ∧ S.action = T ∧ homogeneousStructure S ≍ E := by
  obtain ⟨S, h₁, h₂, h₃⟩ := exists_braidedGCrossed T hT hL E hE
  exact ⟨S, ⟨h₁, h₂, h₃⟩, fun S' h => homogeneousStructure_injective (h.1.trans h₁.symm)
    (h.2.1.trans h₂.symm) (h.2.2.trans h₃.symm)⟩

end Converse

end SharedLemmasB.CrossedHomogeneous
