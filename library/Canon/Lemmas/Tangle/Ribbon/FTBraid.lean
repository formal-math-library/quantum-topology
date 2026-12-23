import Canon.Lemmas.Tangle.Ribbon.FTFunctor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The braids of the category of framed tangles

The classes `TangleB.FT.braid p v w` of the braids in which the strands of a word cross the
strands of another word are carried by the inverse of the class functor to the braiding of the
presented ribbon category, for `p = true`, and to its reverse braiding, for `p = false`.  Hence
they satisfy the laws of a braiding: `braid p v w` and `braid (!p) w v` are inverse to each
other, they are natural in both words, and they satisfy the two hexagon identities.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace CategoryTheory

section

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type*} [Category D] [MonoidalCategory D] (F : D ⥤ C) [F.Monoidal]

/-- A morphism `b : u ⊗ w ⟶ w ⊗ u` is carried by the monoidal functor `F` to the braiding of the
images of `u` and `w`. -/
def Functor.MapsToBraiding {u w : D} (b : u ⊗ w ⟶ w ⊗ u) : Prop :=
  μ F u w ≫ F.map b = (β_ (F.obj u) (F.obj w)).hom ≫ μ F w u

variable {F}

/-- A monoidal functor carries the unitors `𝟙 ⊗ w ⟶ w ⟶ w ⊗ 𝟙` to the braiding of the images of
the unit object and of `w`. -/
theorem Functor.mapsToBraiding_unit_left (w : D) :
    F.MapsToBraiding ((λ_ w).hom ≫ (ρ_ w).inv) := by
  have h1 : μ F (𝟙_ D) w ≫ F.map (λ_ w).hom = Functor.OplaxMonoidal.η F ▷ F.obj w ≫ (λ_ (F.obj w)).hom := by
    rw [Functor.Monoidal.map_leftUnitor, Functor.Monoidal.μ_δ_assoc]
  have h2 : (β_ (F.obj (𝟙_ D)) (F.obj w)).hom =
      Functor.OplaxMonoidal.η F ▷ F.obj w ≫ (β_ (𝟙_ C) (F.obj w)).hom ≫ F.obj w ◁ ε F := by
    rw [← BraidedCategory.braiding_naturality_left, Functor.Monoidal.whiskerRight_η_ε_assoc]
  unfold Functor.MapsToBraiding
  rw [Functor.map_comp, reassoc_of% h1, h2, braiding_tensorUnit_left,
    Functor.Monoidal.map_rightUnitor_inv]
  simp only [Category.assoc]

/-- A monoidal functor carries the unitors `v ⊗ 𝟙 ⟶ v ⟶ 𝟙 ⊗ v` to the braiding of the images of
`v` and of the unit object. -/
theorem Functor.mapsToBraiding_unit_right (v : D) :
    F.MapsToBraiding ((ρ_ v).hom ≫ (λ_ v).inv) := by
  have h1 : μ F v (𝟙_ D) ≫ F.map (ρ_ v).hom = F.obj v ◁ Functor.OplaxMonoidal.η F ≫ (ρ_ (F.obj v)).hom := by
    rw [Functor.Monoidal.map_rightUnitor, Functor.Monoidal.μ_δ_assoc]
  have h2 : (β_ (F.obj v) (F.obj (𝟙_ D))).hom =
      F.obj v ◁ Functor.OplaxMonoidal.η F ≫ (β_ (F.obj v) (𝟙_ C)).hom ≫ ε F ▷ F.obj v := by
    rw [← BraidedCategory.braiding_naturality_right, Functor.Monoidal.whiskerLeft_η_ε_assoc]
  unfold Functor.MapsToBraiding
  rw [Functor.map_comp, reassoc_of% h1, h2, braiding_tensorUnit_right,
    Functor.Monoidal.map_leftUnitor_inv]
  simp only [Category.assoc]

/-- If a monoidal functor carries `a` and `b` to the braidings of `u` and of `v` with `w`, then it
carries the composite of `b` and `a` given by the first hexagon identity to the braiding of `u ⊗
v` with `w`. -/
theorem Functor.MapsToBraiding.tensor_left {u v w : D} {a : u ⊗ w ⟶ w ⊗ u}
    {b : v ⊗ w ⟶ w ⊗ v} (hu : F.MapsToBraiding a) (hv : F.MapsToBraiding b) :
    F.MapsToBraiding ((α_ u v w).hom ≫ u ◁ b ≫ (α_ u w v).inv ≫ a ▷ v ≫ (α_ w u v).hom) := by
  unfold Functor.MapsToBraiding at hu hv ⊢
  rw [← cancel_epi (μ F u v ▷ F.obj w)]
  calc μ F u v ▷ F.obj w ≫ μ F (u ⊗ v) w ≫
        F.map ((α_ u v w).hom ≫ u ◁ b ≫ (α_ u w v).inv ≫ a ▷ v ≫ (α_ w u v).hom)
      = (α_ (F.obj u) (F.obj v) (F.obj w)).hom ≫ F.obj u ◁ (μ F v w ≫ F.map b) ≫
          μ F u (w ⊗ v) ≫ F.map (α_ u w v).inv ≫ F.map (a ▷ v) ≫ F.map (α_ w u v).hom := by
        simp only [Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
          associativity_assoc, μ_natural_right_assoc]
    _ = (α_ (F.obj u) (F.obj v) (F.obj w)).hom ≫ F.obj u ◁ (β_ (F.obj v) (F.obj w)).hom ≫
          (α_ (F.obj u) (F.obj w) (F.obj v)).inv ≫ (μ F u w ≫ F.map a) ▷ F.obj v ≫
          μ F (w ⊗ u) v ≫ F.map (α_ w u v).hom := by
        rw [hv]
        simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
          associativity_inv_assoc, μ_natural_left_assoc]
    _ = (β_ (F.obj u ⊗ F.obj v) (F.obj w)).hom ≫ F.obj w ◁ μ F u v ≫ μ F w (u ⊗ v) := by
        rw [hu, BraidedCategory.braiding_tensor_left_hom]
        simp only [comp_whiskerRight, Category.assoc, associativity]
    _ = μ F u v ▷ F.obj w ≫ (β_ (F.obj (u ⊗ v)) (F.obj w)).hom ≫ μ F w (u ⊗ v) := by
        rw [BraidedCategory.braiding_naturality_left_assoc]

/-- If a monoidal functor carries `a` and `b` to the braidings of `v` with `w` and with `w'`, then
it carries the composite of `a` and `b` given by the second hexagon identity to the braiding of
`v` with `w ⊗ w'`. -/
theorem Functor.MapsToBraiding.tensor_right {v w w' : D} {a : v ⊗ w ⟶ w ⊗ v}
    {b : v ⊗ w' ⟶ w' ⊗ v} (hw : F.MapsToBraiding a) (hw' : F.MapsToBraiding b) :
    F.MapsToBraiding ((α_ v w w').inv ≫ a ▷ w' ≫ (α_ w v w').hom ≫ w ◁ b ≫ (α_ w w' v).inv) := by
  unfold Functor.MapsToBraiding at hw hw' ⊢
  rw [← cancel_epi (F.obj v ◁ μ F w w')]
  calc F.obj v ◁ μ F w w' ≫ μ F v (w ⊗ w') ≫
        F.map ((α_ v w w').inv ≫ a ▷ w' ≫ (α_ w v w').hom ≫ w ◁ b ≫ (α_ w w' v).inv)
      = (α_ (F.obj v) (F.obj w) (F.obj w')).inv ≫ (μ F v w ≫ F.map a) ▷ F.obj w' ≫
          μ F (w ⊗ v) w' ≫ F.map (α_ w v w').hom ≫ F.map (w ◁ b) ≫ F.map (α_ w w' v).inv := by
        simp only [Functor.map_comp, comp_whiskerRight, Category.assoc,
          associativity_inv_assoc, μ_natural_left_assoc]
    _ = (α_ (F.obj v) (F.obj w) (F.obj w')).inv ≫ (β_ (F.obj v) (F.obj w)).hom ▷ F.obj w' ≫
          (α_ (F.obj w) (F.obj v) (F.obj w')).hom ≫ F.obj w ◁ (μ F v w' ≫ F.map b) ≫
          μ F w (w' ⊗ v) ≫ F.map (α_ w w' v).inv := by
        rw [hw]
        simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
          associativity_assoc, μ_natural_right_assoc]
    _ = (β_ (F.obj v) (F.obj w ⊗ F.obj w')).hom ≫ μ F w w' ▷ F.obj v ≫ μ F (w ⊗ w') v := by
        rw [hw', BraidedCategory.braiding_tensor_right_hom]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, associativity_inv]
    _ = F.obj v ◁ μ F w w' ≫ (β_ (F.obj v) (F.obj (w ⊗ w'))).hom ≫ μ F (w ⊗ w') v := by
        rw [BraidedCategory.braiding_naturality_right_assoc]

end

end CategoryTheory

namespace TangleB

namespace FT

open RibbonCat

/-! ### The structure morphisms of the inverse functor are identities -/

/-- A morphism between the images of two tensor products under the inverse functor, between its
identity structure morphisms. -/
theorem μ_comp_eq_comp_μ_iff {u v u' v' : FT} (f : u ⊗ v ⟶ u' ⊗ v')
    (g : wordFunctor.obj u ⊗ wordFunctor.obj v ⟶ wordFunctor.obj u' ⊗ wordFunctor.obj v') :
    μ wordFunctor u v ≫ wordFunctor.map f = g ≫ μ wordFunctor u' v' ↔
      classFunctor.map g = f := by
  have h : μ wordFunctor u v ≫ wordFunctor.map f = g ≫ μ wordFunctor u' v' ↔
      wordFunctor.map f = g :=
    Eq.congr (Category.id_comp _) (Category.comp_id _)
  rw [h]
  constructor
  · intro e
    exact (congrArg classFunctor.map e).symm.trans (classFunctor_map_wordFunctor_map f)
  · intro e
    exact classFunctor_map_injective ((classFunctor_map_wordFunctor_map f).trans e.symm)

/-! ### The crossings -/

/-- The inverse of the class functor carries the class of the crossing in which the strand from
the bottom left is in front to the braiding of two strands of the presented ribbon category. -/
theorem mapsToBraiding_crossing_true (s t : Bool) :
    wordFunctor.MapsToBraiding
      (show of [s] ⊗ of [t] ⟶ of [t] ⊗ of [s] from FramedHom.crossing true s t) :=
  (μ_comp_eq_comp_μ_iff _ _).2
    ((congrArg (fun e : pt s ⊗ pt t ≅ pt t ⊗ pt s => classFunctor.map e.hom)
      (braiding_pt_pt s t)).trans (FramedHom.stacking.real_X_hom s t))

/-- The inverse of the class functor carries the class of the crossing in which the strand from
the bottom left is behind to the reverse braiding of two strands of the presented ribbon category.
-/
theorem mapsToBraiding_crossing_false (s t : Bool) :
    @Functor.MapsToBraiding RibbonCat _ _ (reverseBraiding RibbonCat) FT _ _ wordFunctor _
      (of [s]) (of [t]) (FramedHom.crossing false s t) :=
  (μ_comp_eq_comp_μ_iff _ _).2
    ((congrArg (fun e : pt t ⊗ pt s ≅ pt s ⊗ pt t => classFunctor.map e.inv)
      (braiding_pt_pt t s)).trans (FramedHom.stacking.real_X_inv t s))

/-! ### The braids -/

/-- The inverse of the class functor carries the braids built from crossings which it carries
to a braiding of the presented ribbon category to this braiding. -/
theorem mapsToBraiding_braid (B : BraidedCategory RibbonCat) (p : Bool)
    (h : ∀ s t : Bool, @Functor.MapsToBraiding RibbonCat _ _ B FT _ _ wordFunctor _
      (of [s]) (of [t]) (FramedHom.crossing p s t)) (v w : List Bool) :
    @Functor.MapsToBraiding RibbonCat _ _ B FT _ _ wordFunctor _ (of v) (of w) (braid p v w) := by
  have hs : ∀ (s : Bool) (w : List Bool),
      @Functor.MapsToBraiding RibbonCat _ _ B FT _ _ wordFunctor _ (of [s]) (of w)
        (strandBraid p s w) := by
    intro s w
    induction w with
    | nil => exact @Functor.mapsToBraiding_unit_right RibbonCat _ _ B FT _ _ wordFunctor _ (of [s])
    | cons t w ih =>
      exact @Functor.MapsToBraiding.tensor_right RibbonCat _ _ B FT _ _ wordFunctor _ (of [s])
        (of [t]) (of w) _ _ (h s t) ih
  induction v with
  | nil => exact @Functor.mapsToBraiding_unit_left RibbonCat _ _ B FT _ _ wordFunctor _ (of w)
  | cons s v ih =>
    exact @Functor.MapsToBraiding.tensor_left RibbonCat _ _ B FT _ _ wordFunctor _ (of [s])
      (of v) (of w) _ _ (hs s w) ih

/-- The inverse of the class functor carries the braid in which the strands of `v` cross in
front of the strands of `w` to the braiding of the presented ribbon category. -/
theorem mapsToBraiding_braid_true (v w : List Bool) :
    wordFunctor.MapsToBraiding (braid true v w) :=
  mapsToBraiding_braid _ true mapsToBraiding_crossing_true v w

/-- The inverse of the class functor carries the braid in which the strands of `v` cross behind
the strands of `w` to the inverse of the braiding of the presented ribbon category. -/
theorem μ_comp_map_braid_false (v w : List Bool) :
    μ wordFunctor (of v) (of w) ≫ wordFunctor.map (braid false v w) =
      (β_ (wordFunctor.obj (of w)) (wordFunctor.obj (of v))).inv ≫ μ wordFunctor (of w) (of v) :=
  mapsToBraiding_braid (reverseBraiding RibbonCat) false mapsToBraiding_crossing_false v w

/-! ### The laws of a braiding -/

/-- The braid in which the strands of `v` cross the strands of `w` on one side, followed by the
braid in which the strands of `w` cross the strands of `v` on the other side, is the identity. -/
theorem braid_comp_braid_not (p : Bool) (v w : List Bool) :
    braid p v w ≫ braid (!p) w v = 𝟙 (of v ⊗ of w) := by
  have h1 : μ wordFunctor (of v) (of w) ≫ wordFunctor.map (braid true v w) =
      (β_ (wordFunctor.obj (of v)) (wordFunctor.obj (of w))).hom ≫ μ wordFunctor (of w) (of v) :=
    mapsToBraiding_braid_true v w
  have h2 : μ wordFunctor (of w) (of v) ≫ wordFunctor.map (braid true w v) =
      (β_ (wordFunctor.obj (of w)) (wordFunctor.obj (of v))).hom ≫ μ wordFunctor (of v) (of w) :=
    mapsToBraiding_braid_true w v
  apply wordFunctor.map_injective
  refine (cancel_epi (μ wordFunctor (of v) (of w))).1 ?_
  cases p
  · change μ wordFunctor (of v) (of w) ≫
        wordFunctor.map (braid false v w ≫ braid true w v) = _
    rw [Functor.map_comp, reassoc_of% (μ_comp_map_braid_false v w), h2, Iso.inv_hom_id_assoc,
      CategoryTheory.Functor.map_id, Category.comp_id]
  · change μ wordFunctor (of v) (of w) ≫
        wordFunctor.map (braid true v w ≫ braid false w v) = _
    rw [Functor.map_comp, reassoc_of% h1, μ_comp_map_braid_false w v, Iso.hom_inv_id_assoc,
      CategoryTheory.Functor.map_id, Category.comp_id]

/-- The braids with crossing sign `p` are a braiding of the category of framed tangles. -/
@[instance_reducible]
noncomputable def braidedOf : Bool → BraidedCategory FT
  | true => BraidedCategory.ofFaithful wordFunctor
      (fun v w => ⟨braid true v w, braid false w v, braid_comp_braid_not true v w,
        braid_comp_braid_not false w v⟩)
      (fun v w => mapsToBraiding_braid_true v w)
  | false => @BraidedCategory.ofFaithful FT RibbonCat _ _ _ _ wordFunctor _ _
      (reverseBraiding RibbonCat)
      (fun v w => ⟨braid false v w, braid true w v, braid_comp_braid_not false v w,
        braid_comp_braid_not true w v⟩)
      (fun v w => μ_comp_map_braid_false v w)

/-- The braiding `braidedOf p` is made of the braids `braid p v w`. -/
theorem braidedOf_braiding_hom (p : Bool) (v w : FT) :
    ((braidedOf p).braiding v w).hom = braid p v w := by
  cases p <;> rfl

/-- The braids are natural in the second word. -/
theorem braid_naturality_right (p : Bool) (v : FT) {w w' : FT} (f : w ⟶ w') :
    v ◁ f ≫ braid p v w' = braid p v w ≫ f ▷ v := by
  have h := (braidedOf p).braiding_naturality_right v f
  rwa [braidedOf_braiding_hom, braidedOf_braiding_hom] at h

/-- The braids are natural in the first word. -/
theorem braid_naturality_left (p : Bool) {v v' : FT} (f : v ⟶ v') (w : FT) :
    f ▷ w ≫ braid p v' w = braid p v w ≫ w ◁ f := by
  have h := (braidedOf p).braiding_naturality_left f w
  rwa [braidedOf_braiding_hom, braidedOf_braiding_hom] at h

/-- The first hexagon identity for the braids. -/
theorem braid_hexagon_forward (p : Bool) (u v w : FT) :
    (α_ u v w).hom ≫ braid p u (v ⊗ w : FT) ≫ (α_ v w u).hom =
      braid p u v ▷ w ≫ (α_ v u w).hom ≫ v ◁ braid p u w := by
  have h := (braidedOf p).hexagon_forward u v w
  rwa [braidedOf_braiding_hom, braidedOf_braiding_hom, braidedOf_braiding_hom] at h

/-- The second hexagon identity for the braids. -/
theorem braid_hexagon_reverse (p : Bool) (u v w : FT) :
    (α_ u v w).inv ≫ braid p (u ⊗ v : FT) w ≫ (α_ w u v).inv =
      u ◁ braid p v w ≫ (α_ u w v).inv ≫ braid p u w ▷ v := by
  have h := (braidedOf p).hexagon_reverse u v w
  rwa [braidedOf_braiding_hom, braidedOf_braiding_hom, braidedOf_braiding_hom] at h

end FT

end TangleB
